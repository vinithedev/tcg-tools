"""TCG Tools: Magic and One Piece helpers in a single file.

/ is the home page, with a button for each of the others.

On this computer (python tcg_tools.py):
    /op-top-decks   OP Top Decks: One Piece decks that topped Large Official tournaments, by leader
    /store-search   Store search (BR Only): price and stock of a card list across online stores

On the website (GitHub Pages, made by --build-site):
    /mtgo-meta      MTGO Meta: win rates of the archetypes in MTGO Challenges
    /mtg-want-gen   MTG Want Gen: one picture of the cards you are looking for, to send

Both menus have the four pages. In the place where a page does not work, a preview is shown
instead: a notice of where to use it and a screenshot (from the screenshots folder).

Usage:
    python tcg_tools.py                    # opens the page in the browser
    python tcg_tools.py --port 9000 --no-browser
    python tcg_tools.py --site-pages       # the website's pages working here, to try changes to them
    python tcg_tools.py --build-site _site # the website, with the metagame data as files

The program starts a local server (reachable only from this machine) that serves the
pages and does what a website cannot: read the stores and Egman Events.

Dependencies: pip install -r requirements.txt (OP Top Decks also needs Chrome or Edge)
"""

from __future__ import annotations

import argparse
import json
import mimetypes
import os
import re
import shutil
import sys
import threading
import time
import unicodedata
import webbrowser
from dataclasses import asdict, dataclass
from datetime import date, datetime, timedelta, timezone
from html import escape
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urljoin, urlsplit

import requests
from bs4 import BeautifulSoup, Tag
from protego import Protego

# =============================================================================
# Challenge metagame (Videre Project API)
# =============================================================================
#
# Match data comes from the Videre Project public API, which reads results from
# the MTGO client. Downloads are kept per format in data/metagame/<format>.json
# and only what is missing is fetched:
#   - the most recent day already downloaded in the period is checked again,
#     and anything new from it is added. So is any day that was downloaded
#     before it was over (on that day or the next), since it may be incomplete;
#   - then only the days not downloaded yet are fetched.
# Decklists are fetched only when a deck page asks for one, and kept too.

VIDERE_API = "https://api.videreproject.com"
VIDERE_USER_AGENT = "tcg-tools/0.1 (+personal use)"
VIDERE_DELAY = 0.2  # seconds between API requests
VIDERE_PAGE_SIZE = 500  # the API's maximum
# Also the order of the format list on the page; formats the API adds later go at the end.
VIDERE_FORMATS = ["Pauper", "Modern", "Premodern", "Legacy", "Standard", "Vintage", "Pioneer"]
HIDDEN_FORMATS = {"Extended", "Classic"}  # formats the API has that are not offered
METAGAME_DIR = Path(__file__).resolve().parent / "data" / "metagame"
PERIOD_OPTIONS = [30, 60, 90]  # days; keep in step with the period buttons on the page
MAX_PERIOD_DAYS = max(PERIOD_OPTIONS)  # older data is deleted before each download

# Columns of a stored match row (compact lists keep the files small).
M_ID, M_ROUND, M_PLAYER, M_OPPONENT, M_RESULT, M_RECORD, M_BYE, M_DECK, M_DECK_ID, M_OPP_DECK, M_GAMES = range(11)
GAME_CODES = {"win": "W", "loss": "L"}  # anything else (a draw) is "D"
RESULT_CODES = {"win": 1, "loss": 0}  # anything else (a draw) is 2


class VidereClient:
    """Small client for the Videre API: paginates, retries and spaces out requests."""

    def __init__(self) -> None:
        self.session = requests.Session()
        self.session.headers["User-Agent"] = VIDERE_USER_AGENT
        self._lock = threading.Lock()  # one request at a time, also across threads
        self._last_request = 0.0
        self._formats: list[str] | None = None

    def _get(self, route: str, params: dict) -> dict:
        url = f"{VIDERE_API}{route}"
        with self._lock:
            for attempt in range(1, 5):
                wait = VIDERE_DELAY - (time.monotonic() - self._last_request)
                if wait > 0:
                    time.sleep(wait)
                self._last_request = time.monotonic()
                try:
                    resp = self.session.get(url, params=params, timeout=60)
                    if resp.ok:
                        return resp.json()
                    problem = f"HTTP {resp.status_code}"
                except requests.RequestException as e:
                    problem = str(e)
                if attempt == 4:
                    raise RuntimeError(f"The Videre API failed ({problem}) at {url}")
                time.sleep(2 * attempt)
        raise AssertionError("unreachable")

    def fetch_all(self, route: str, params: dict) -> list[dict]:
        rows: list[dict] = []
        offset = 0
        for _ in range(400):
            body = self._get(route, {**params, "limit": VIDERE_PAGE_SIZE, "offset": offset})
            rows.extend(body.get("data") or [])
            meta = body.get("meta") or {}
            if not meta.get("has_more"):
                break
            offset = meta["next_offset"]
        return rows

    def formats(self) -> list[str]:
        """Formats the API knows, read from its OpenAPI document (fixed list as a fallback)."""
        if self._formats is None:
            try:
                doc = self._get("/openapi.json", {})
                params = doc["paths"]["/events/{format}"]["get"]["parameters"]
                enum = next(p["schema"]["enum"] for p in params if p.get("name") == "format")
                known = [str(f) for f in enum if str(f) not in HIDDEN_FORMATS]
                order = {f: i for i, f in enumerate(VIDERE_FORMATS)}
                self._formats = sorted(known, key=lambda f: order.get(f, len(order))) or VIDERE_FORMATS
            except (RuntimeError, KeyError, StopIteration, TypeError, ValueError):
                return VIDERE_FORMATS
        return self._formats


def day_range(start: date, end: date) -> list[str]:
    return [(start + timedelta(days=i)).isoformat() for i in range((end - start).days + 1)]


def replace_file(tmp: Path, path: Path) -> None:
    """os.replace, tried again for a few seconds: on Windows another program (an antivirus,
    a file indexer) can hold the file for a moment, and the replace is then denied."""
    for attempt in range(10):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:
            if attempt == 9:
                raise
            time.sleep(0.25 * (attempt + 1))


def period_bounds(days: int) -> tuple[date, date]:
    """The last `days` days, ending today (local date)."""
    end = date.today()
    return end - timedelta(days=days - 1), end


class MetagameCache:
    """Downloaded Challenge data of one format, saved in data/metagame/<format>.json."""

    def __init__(self, fmt: str) -> None:
        self.format = fmt
        self.path = METAGAME_DIR / f"{fmt.lower()}.json"
        self.data = {"format": fmt, "fetched_days": {}, "events": {}, "matches": {}, "decklists": {}}
        if self.path.exists():
            try:
                self.data.update(json.loads(self.path.read_text(encoding="utf-8")))
            except (OSError, ValueError):
                pass  # unreadable file: start over (it is only a cache)

    def save(self) -> None:
        METAGAME_DIR.mkdir(parents=True, exist_ok=True)
        tmp = self.path.with_suffix(".tmp")
        tmp.write_text(json.dumps(self.data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        replace_file(tmp, self.path)  # never leaves a half-written file behind

    @property
    def fetched_days(self) -> dict[str, str]:
        return self.data["fetched_days"]

    def add_event(self, event: dict, matches: list[dict]) -> int:
        """Store an event and its matches; returns how many match rows are new."""
        key = str(event["id"])
        self.data["events"][key] = {
            "date": str(event["date"])[:10],
            "name": event.get("name", ""),
            "players": event.get("players", 0),
            "rounds": event.get("rounds", 0),
        }
        old = self.data["matches"].get(key, [])
        rows = [
            [
                m["id"], m.get("round", 0), m.get("player", ""), m.get("opponent") or "",
                RESULT_CODES.get(m.get("result"), 2), m.get("record") or "0-0-0", 1 if m.get("isbye") else 0,
                m.get("player_deck_name") or "", m.get("player_deck_id"), m.get("opponent_deck_name") or "",
                # Each game's result in order, for the player: "LWL" lost game 1, won game 2, lost game 3.
                "".join(GAME_CODES.get(g.get("result"), "D") for g in m.get("games") or []),
            ]
            for m in matches
        ]
        self.data["matches"][key] = rows
        return max(0, len(rows) - len(old))

    def prune_before(self, first_day: str) -> int:
        """Delete everything dated before first_day; returns how many days were removed."""
        old_days = {d for d in self.fetched_days if d < first_day}
        old_events = [k for k, e in self.data["events"].items() if e["date"] < first_day]
        old_days.update(self.data["events"][k]["date"] for k in old_events)
        for d in old_days:
            self.fetched_days.pop(d, None)
        old_ids = set()
        for k in old_events:
            del self.data["events"][k]
            self.data["matches"].pop(k, None)
            old_ids.add(int(k))
        self.data["decklists"] = {
            k: v for k, v in self.data["decklists"].items() if v.get("event_id") not in old_ids
        }
        return len(old_days)

    def events_without_game_order(self) -> list[dict]:
        """Events saved before the order of the games was kept, as /events would give them."""
        return [
            {"id": int(k), **e}
            for k, e in sorted(self.data["events"].items(), key=lambda item: item[1]["date"], reverse=True)
            if any(len(m) <= M_GAMES for m in self.data["matches"].get(k, []))
        ]

    def events_on(self, day: str) -> list[str]:
        return [k for k, e in self.data["events"].items() if e["date"] == day]

    def recheck_days(self, start: date, end: date) -> list[str]:
        """Downloaded days in the period that may have gained data since."""
        fetched = [d for d in day_range(start, end) if d in self.fetched_days]
        if not fetched:
            return []
        early = {
            d for d in fetched
            if date.fromisoformat(self.fetched_days[d][:10]) <= date.fromisoformat(d) + timedelta(days=1)
        }
        return sorted(early | {fetched[-1]})

    def coverage(self, start: date, end: date) -> dict:
        days = day_range(start, end)
        fetched = [d for d in days if d in self.fetched_days]
        return {
            "from": days[0],
            "to": days[-1],
            "days": len(days),
            "fetched": len(fetched),
            "missing": [d for d in days if d not in self.fetched_days],
            "latest_fetched": max(fetched) if fetched else None,
            "latest_checked_at": self.fetched_days.get(max(fetched)) if fetched else None,
        }

    def merge(self, other: dict) -> None:
        """Add the data of another copy of this file; for each day, the copy fetched last wins."""
        mine, theirs = self.fetched_days, other.get("fetched_days") or {}
        their_matches = other.get("matches") or {}
        for key, event in (other.get("events") or {}).items():
            day = event.get("date", "")
            if key not in self.data["events"] or theirs.get(day, "") > mine.get(day, ""):
                self.data["events"][key] = event
                if key in their_matches:
                    self.data["matches"][key] = their_matches[key]
        for day, when in theirs.items():
            if when > mine.get(day, ""):
                mine[day] = when
        for key, deck in (other.get("decklists") or {}).items():
            self.data["decklists"].setdefault(key, deck)


videre = VidereClient()
metagame_lock = threading.RLock()  # protects the caches below
metagame_caches: dict[str, MetagameCache] = {}


def metagame_cache(fmt: str) -> MetagameCache:
    with metagame_lock:
        if fmt not in metagame_caches:
            metagame_caches[fmt] = MetagameCache(fmt)
        return metagame_caches[fmt]


def _score(record: str) -> tuple[int, int]:
    parts = [int(n) if n.isdigit() else 0 for n in str(record or "0-0-0").split("-")]
    parts += [0, 0]
    return parts[0], parts[1]


def build_metagame(cache: MetagameCache, start: date, end: date) -> dict:
    """Compact data for the page, for the Challenges in the period.

    events:     [id, date, size (16/32/64), players, Swiss rounds]
    archetypes: names (Videre's deck_name field)
    decks:      [event, archetype, player, wins, losses, made Top 8, deck id]
    matches:    [event, round, archetype A, archetype B, result for A (1 win, 0 loss, 2 draw),
                 games won by A, games won by B, each game for A in order ("WLW"; null if not saved)];
                -1 = unknown deck
    """
    first, last = start.isoformat(), end.isoformat()
    events = sorted(
        ((int(k), e) for k, e in cache.data["events"].items() if first <= e["date"] <= last),
        key=lambda item: (item[1]["date"], item[0]),
    )
    event_list, event_index = [], {}
    for i, (event_id, e) in enumerate(events):
        event_index[event_id] = i
        size = re.search(r"\b(\d+)\s*$", e["name"])
        event_list.append([event_id, e["date"], int(size.group(1)) if size else 0, e["players"], e["rounds"]])

    archetypes: list[str] = []
    archetype_index: dict[str, int] = {}

    def archetype(name: str) -> int:
        if not name:
            return -1
        if name not in archetype_index:
            archetype_index[name] = len(archetypes)
            archetypes.append(name)
        return archetype_index[name]

    records: dict[tuple[int, str], dict] = {}
    match_list = []
    for event_id, e in events:
        ei = event_index[event_id]
        seen = set()
        for m in cache.data["matches"].get(str(event_id), []):
            r = records.setdefault((ei, m[M_PLAYER]), {"a": -1, "deck_id": None, "wins": 0, "losses": 0, "top8": False})
            if m[M_DECK]:
                r["a"] = archetype(m[M_DECK])
                r["deck_id"] = m[M_DECK_ID]
            if m[M_RESULT] == 1:
                r["wins"] += 1
            elif m[M_RESULT] == 0:
                r["losses"] += 1
            if m[M_ROUND] > e["rounds"]:
                r["top8"] = True
            # Each match comes twice (once per player): count it once.
            if m[M_BYE] or not m[M_OPPONENT] or m[M_ID] in seen:
                continue
            seen.add(m[M_ID])
            won, lost = _score(m[M_RECORD])
            games = m[M_GAMES] if len(m) > M_GAMES else None
            match_list.append([ei, m[M_ROUND], archetype(m[M_DECK]), archetype(m[M_OPP_DECK]), m[M_RESULT], won, lost, games])

    decks = [
        [ei, r["a"], player, r["wins"], r["losses"], 1 if r["top8"] else 0, r["deck_id"]]
        for (ei, player), r in records.items()
        if r["a"] >= 0
    ]
    return {
        "format": cache.format,
        "window": {"from": first, "to": last},
        "coverage": cache.coverage(start, end),
        "events": event_list,
        "archetypes": archetypes,
        "decks": decks,
        "matches": match_list,
    }


class MetagameDownload:
    """Background download of a format's missing days, with progress for the page."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._stop = threading.Event()
        self.state: dict = {"status": "idle"}
        self._log_seq = 0
        self.echo = False  # also print the log (when building the website)

    def snapshot(self, since: int = 0) -> dict:
        with self._lock:
            state = dict(self.state)
            state["log"] = [line for line in self.state.get("log", []) if line["n"] > since]
            return state

    def _update(self, **changes) -> None:
        with self._lock:
            self.state.update(changes)

    def _log(self, text: str, kind: str = "info") -> None:
        with self._lock:
            self._log_seq += 1
            log = self.state.setdefault("log", [])
            log.append({"n": self._log_seq, "text": text, "kind": kind})
            del log[:-300]
        if self.echo:
            print(f"  {text}", flush=True)

    def start(self, fmt: str, days: int, check_only: bool) -> bool:
        with self._lock:
            if self.state.get("status") == "running":
                return False
            self._stop.clear()
            self.state = {"status": "running", "format": fmt, "days": days, "done": 0, "total": 0,
                          "step": "Starting…", "log": [], "error": None}
        threading.Thread(target=self._run, args=(fmt, days, check_only), daemon=True).start()
        return True

    def stop(self) -> None:
        self._stop.set()

    def run_now(self, fmt: str, days: int) -> None:
        """Download a format's missing days in this thread, printing the log (for --build-site)."""
        self._stop.clear()
        self.state = {"status": "running", "format": fmt, "days": days, "done": 0, "total": 0,
                      "step": "", "log": [], "error": None}
        self.echo = True
        self._download(fmt, days, False)

    def _run(self, fmt: str, days: int, check_only: bool) -> None:
        try:
            self._download(fmt, days, check_only)
        except Exception as e:  # report any failure on the page instead of losing it
            self._log(f"Error: {e}", "error")
            self._update(status="error", error=str(e), step="Stopped by an error. What was downloaded is kept.")

    def _fetch_event(self, cache: MetagameCache, event: dict) -> int:
        matches = videre.fetch_all(f"/matches/{fmt_path(cache.format)}", {"event_id": event["id"]})
        with metagame_lock:
            new_rows = cache.add_event(event, matches)
            cache.save()
        return new_rows

    def _mark_fetched(self, cache: MetagameCache, day: str) -> None:
        with metagame_lock:
            cache.fetched_days[day] = datetime.now().isoformat(timespec="seconds")
            cache.save()

    def _download(self, fmt: str, days: int, check_only: bool) -> None:
        cache = metagame_cache(fmt)
        start, end = period_bounds(days)

        # 0. Delete data older than the longest period, so the file does not keep growing.
        oldest_kept = period_bounds(MAX_PERIOD_DAYS)[0].isoformat()
        with metagame_lock:
            removed = cache.prune_before(oldest_kept)
            if removed:
                cache.save()
        if removed:
            self._log(f"Deleted {removed} day(s) older than {MAX_PERIOD_DAYS} days (before {oldest_kept}).")

        with metagame_lock:
            coverage = cache.coverage(start, end)
            rechecks = cache.recheck_days(start, end)
        recheck = coverage["latest_fetched"]
        missing = [] if check_only else coverage["missing"]
        route = f"/events/{fmt_path(fmt)}"

        # 1. The most recent downloaded day (and days downloaded before they were over): add anything new.
        for day in rechecks:
            if self._stop.is_set():
                break
            self._update(step=f"Checking {day} for new data…", done=0, total=0)
            events = videre.fetch_all(route, {"kind": "Challenge", "min_date": day, "max_date": day})
            with metagame_lock:
                known = set(cache.events_on(day))
            self._update(total=len(events))
            new_events = new_rows = 0
            for i, event in enumerate(events, 1):
                if self._stop.is_set():
                    break
                self._update(step=f"Checking {day}: {event.get('name', 'event')} ({i}/{len(events)})")
                if str(event["id"]) not in known:
                    new_events += 1
                new_rows += self._fetch_event(cache, event)
                self._update(done=i)
            if self._stop.is_set():
                break
            self._mark_fetched(cache, day)
            if new_events or new_rows:
                self._log(f"{day}: added {new_events} new Challenge(s) and {new_rows} new match row(s).", "ok")
            else:
                self._log(f"{day}: no new data.")

        # 1b. Challenges saved before the order of the games was kept: download their matches again.
        with metagame_lock:
            backfill = cache.events_without_game_order()
        if backfill and not self._stop.is_set():
            self._update(step=f"Adding the order of the games to {len(backfill)} saved Challenge(s)…",
                         done=0, total=len(backfill))
            done = 0
            for event in backfill:
                if self._stop.is_set():
                    break
                self._update(step=f"Adding the order of the games: {event['date']} {event.get('name', 'event')} "
                                  f"({done + 1}/{len(backfill)})")
                self._fetch_event(cache, event)
                done += 1
                self._update(done=done)
            self._log(f"Added the order of the games to {done} saved Challenge(s).", "ok")

        # 2. Days not downloaded yet: newer ones first in order, then older ones backwards.
        if missing and not self._stop.is_set():
            newer = [d for d in missing if recheck and d > recheck]
            older = sorted((d for d in missing if not recheck or d < recheck), reverse=True)
            order = newer + older
            self._update(step=f"Listing the Challenges of {len(order)} day(s)…", done=0, total=0)
            by_day: dict[str, list[dict]] = {d: [] for d in order}
            for first, last in _contiguous(sorted(order)):
                for event in videre.fetch_all(route, {"kind": "Challenge", "min_date": first, "max_date": last}):
                    day = str(event["date"])[:10]
                    if day in by_day:
                        by_day[day].append(event)
            total = sum(len(v) for v in by_day.values())
            self._update(total=total, done=0)
            done = 0
            for day in order:
                if self._stop.is_set():
                    break
                events = by_day[day]
                rows = 0
                for event in events:
                    if self._stop.is_set():
                        break
                    self._update(step=f"Downloading {day}: {event.get('name', 'event')} ({done + 1}/{total})")
                    rows += self._fetch_event(cache, event)
                    done += 1
                    self._update(done=done)
                if self._stop.is_set():
                    break
                self._mark_fetched(cache, day)
                if events:
                    self._log(f"{day}: {len(events)} Challenge(s), {rows} match row(s).", "ok")
                else:
                    self._log(f"{day}: no Challenges.")

        if self._stop.is_set():
            self._log("Stopped. The days already downloaded are kept.")
            self._update(status="stopped", step="Stopped.")
        else:
            self._update(status="done", step="Done.")


def fmt_path(fmt: str) -> str:
    return requests.utils.quote(fmt, safe="")


def _contiguous(days: list[str]) -> list[tuple[str, str]]:
    """Group sorted ISO days into (first, last) runs of consecutive days."""
    runs: list[tuple[str, str]] = []
    for d in days:
        if runs and date.fromisoformat(d) - date.fromisoformat(runs[-1][1]) == timedelta(days=1):
            runs[-1] = (runs[-1][0], d)
        else:
            runs.append((d, d))
    return runs


def fetch_decklist(fmt: str, event_id: int, deck_id: int | None, player: str) -> dict | None:
    """A decklist from the cache, or fetched with the rest of its event's decklists."""
    cache = metagame_cache(fmt)
    with metagame_lock:
        if deck_id:
            stored = cache.data["decklists"].get(str(deck_id))
        else:  # no deck id: the player's list in that event, if its decklists were downloaded
            stored = next((d for d in cache.data["decklists"].values()
                           if d.get("event_id") == event_id and d.get("player") == player), None)
    if stored:
        return stored
    rows = videre.fetch_all(f"/decks/{fmt_path(fmt)}", {"event_id": event_id})

    def cards(entries) -> list:
        out = []
        for c in entries or []:
            if isinstance(c, dict):
                out.append([int(c.get("quantity") or 0), c.get("name", "")])
            else:  # older text format: (card id,"name",quantity)
                m = re.match(r'^\((\d+),(?:"((?:[^"]|"")*)"|([^,]*)),(\d+)\)$', str(c))
                if not m:
                    out.append([0, str(c)])
                    continue
                name = m.group(2).replace('""', '"') if m.group(2) is not None else m.group(3)
                out.append([int(m.group(4)), name])
        return out

    found = None
    with metagame_lock:
        for row in rows:
            entry = {"player": row.get("player", ""), "event_id": event_id,
                     "main": cards(row.get("mainboard")), "side": cards(row.get("sideboard"))}
            cache.data["decklists"][str(row.get("id"))] = entry
            if (deck_id and row.get("id") == deck_id) or (not found and row.get("player") == player):
                found = entry
        cache.save()
    return found


metagame_download = MetagameDownload()


# ---- Card types (Scryfall), to group decklists like MTGGoldfish ---------------------

SCRYFALL_COLLECTION = "https://api.scryfall.com/cards/collection"
SCRYFALL_NAMED = "https://api.scryfall.com/cards/named"
SCRYFALL_BATCH = 75  # Scryfall's maximum per request
SCRYFALL_DELAY = 0.1  # Scryfall asks for 50-100 ms between requests
CARDS_PATH = Path(__file__).resolve().parent / "data" / "cards.json"
CARD_GROUPS = [  # a card goes in the first group its type matches: a land creature counts as a land
    ("Lands", "Land"), ("Creatures", "Creature"), ("Planeswalkers", "Planeswalker"), ("Battles", "Battle"),
    ("Sorceries", "Sorcery"), ("Instants", "Instant"), ("Artifacts", "Artifact"), ("Enchantments", "Enchantment"),
]
# Basic lands always show the same printing: the full-art basics of Theros Beyond Death
# (Wastes, not in that set, from Oath of the Gatewatch), and the snow basics of Modern
# Horizons (Snow-Covered Wastes from Modern Horizons 3).
BASIC_PRINTS = {
    "Plains": ("thb", "250"), "Island": ("thb", "251"), "Swamp": ("thb", "252"),
    "Mountain": ("thb", "253"), "Forest": ("thb", "254"), "Wastes": ("ogw", "183"),
    "Snow-Covered Plains": ("mh1", "250"), "Snow-Covered Island": ("mh1", "251"),
    "Snow-Covered Swamp": ("mh1", "252"), "Snow-Covered Mountain": ("mh1", "253"),
    "Snow-Covered Forest": ("mh1", "254"), "Snow-Covered Wastes": ("mh3", "309"),
}
CARD_INFO_VERSION = 3  # entries saved by an older version are looked up again
cards_lock = threading.Lock()
cards_cache: dict[str, dict] | None = None


def card_group(type_line: str) -> str:
    front = type_line.split(" // ")[0]  # double-faced and adventure cards: the front face
    return next((group for group, word in CARD_GROUPS if word in front), "Other")


def _card_entry(card: dict) -> dict:
    face = (card.get("card_faces") or [{}])[0]
    type_line = card.get("type_line") or face.get("type_line") or ""
    # Split cards show both costs ("{1}{R} // {1}{U}"); adventure and double-faced cards the front one.
    mana_cost = card.get("mana_cost") if card.get("layout") == "split" else None
    if mana_cost is None:
        mana_cost = face.get("mana_cost") if card.get("card_faces") else card.get("mana_cost")
    mana_cost = mana_cost or ""
    image = _card_picture(card)
    return {"type": type_line, "group": card_group(type_line), "cost": mana_cost, "mv": card.get("cmc") or 0,
            "id": card.get("id", ""), "img": image, "name": card.get("name", ""), "v": CARD_INFO_VERSION}


def _card_picture(card: dict) -> str:
    face = (card.get("card_faces") or [{}])[0]
    return (card.get("image_uris") or face.get("image_uris") or {}).get("normal", "")  # double-faced: the front


def _scryfall_session() -> requests.Session:
    session = requests.Session()
    session.headers.update({"User-Agent": VIDERE_USER_AGENT, "Accept": "application/json"})
    return session


def _load_cards() -> None:
    """Read the card cache from disk the first time; call with cards_lock held."""
    global cards_cache
    if cards_cache is None:
        try:
            cards_cache = json.loads(CARDS_PATH.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            cards_cache = {}


def _save_cards() -> None:
    """Write the card cache; call with cards_lock held."""
    CARDS_PATH.parent.mkdir(parents=True, exist_ok=True)
    tmp = CARDS_PATH.with_suffix(".tmp")
    tmp.write_text(json.dumps(cards_cache, ensure_ascii=False, indent=0, sort_keys=True), encoding="utf-8")
    replace_file(tmp, CARDS_PATH)


def merge_cards(other: dict) -> None:
    """Add the entries of another copy of data/cards.json that are better than ours."""
    def good(entry: dict | None) -> bool:
        return bool(entry) and "not_found" not in entry and entry.get("v") == CARD_INFO_VERSION

    with cards_lock:
        _load_cards()
        changed = False
        for name, entry in other.items():
            if isinstance(entry, dict) and (name not in cards_cache or (good(entry) and not good(cards_cache[name]))):
                cards_cache[name] = entry
                changed = True
        if changed:
            _save_cards()


def card_info(names: list[str]) -> dict[str, dict]:
    """Type, group and mana cost of each card name; looked up on Scryfall once, then cached."""
    with cards_lock:
        _load_cards()
        today = date.today().isoformat()
        missing = sorted({
            n for n in names
            if n and (n not in cards_cache or cards_cache[n].get("not_found", today) < today
                      or ("not_found" not in cards_cache[n] and cards_cache[n].get("v") != CARD_INFO_VERSION))
        })
        session = _scryfall_session()
        full_art: list[str] = []  # names whose default printing is full art
        not_found: list[str] = []
        for i in range(0, len(missing), SCRYFALL_BATCH):
            batch = missing[i:i + SCRYFALL_BATCH]
            if i:
                time.sleep(SCRYFALL_DELAY)
            # Scryfall finds split cards ("Fire // Ice", "Fire/Ice") only by the front name,
            # and names with quotes only with straight ones ("Ach! Hans, Run!").
            asked = {n: re.split(r"\s*/+\s*", _straight(n))[0] for n in batch}
            identifiers = [
                {"set": BASIC_PRINTS[a][0], "collector_number": BASIC_PRINTS[a][1]} if a in BASIC_PRINTS else {"name": a}
                for a in asked.values()
            ]
            resp = session.post(SCRYFALL_COLLECTION, json={"identifiers": identifiers}, timeout=30)
            resp.raise_for_status()
            body = resp.json()
            # Scryfall does not keep the order: match each answer to the requested names,
            # by full name or by a face name.
            wanted: dict[str, list[str]] = {}
            for n, a in asked.items():
                wanted.setdefault(a.casefold(), []).append(n)
            for card in body.get("data", []):
                keys = [card.get("name", "")] + [f.get("name", "") for f in card.get("card_faces") or []]
                keys += card.get("name", "").split(" // ")
                for key in keys:
                    for name in wanted.pop(key.casefold(), []):
                        cards_cache[name] = _card_entry(card)
                        if card.get("full_art") and name not in BASIC_PRINTS:
                            full_art.append(name)
            for names_left in wanted.values():
                not_found.extend(names_left)
        for name in not_found:
            card = _find_card(session, name)
            if card:
                cards_cache[name] = _card_entry(card)
            else:  # not found (a brand-new card, say): noted for today, asked again from tomorrow
                cards_cache[name] = {"type": "", "group": "Other", "cost": "", "mv": 0, "not_found": today}
        if full_art:
            _use_regular_art(session, full_art)
        if missing:
            _save_cards()
        return {n: cards_cache[n] for n in names if n in cards_cache}


SCRYFALL_SEARCH = "https://api.scryfall.com/cards/search"
REGULAR_ART_BATCH = 15  # card names per search
QUOTES = str.maketrans({"\u201c": '"', "\u201d": '"', "\u201e": '"', "\u201f": '"', "\u2033": '"',
                        "\u2018": "'", "\u2019": "'", "\u201a": "'", "\u201b": "'", "\u2032": "'"})


def _straight(name: str) -> str:
    """Curly quotes as straight ones, as Scryfall writes card names."""
    return name.translate(QUOTES)


def _loose(name: str) -> str:
    """A card name for comparing: no accents, straight quotes, no Arena "A-" prefix, any case."""
    name = unicodedata.normalize("NFKD", _straight(name).strip())
    name = "".join(ch for ch in name if not unicodedata.combining(ch))
    return re.sub(r"\s+", " ", re.sub(r"^A-", "", name)).casefold()


def _find_card(session: requests.Session, name: str) -> dict | None:
    """A card the name lookup did not find, or None.

    Covers names written without accents ("Lorien Revealed"), Arena's rebalanced cards
    ("A-Minsc & Boo, Timeless Heroes"), MTGO's other names (Through the Omenpaths:
    "Wonderweave Aerialist" is "Skyward Spider") and other languages ("Minsc & Boo, Heróis
    Atemporais"): Scryfall's fuzzy search, then the exact name in any language. An answer
    counts only when one of the card's names is the one asked, accents and quotes aside.
    """
    asked = re.sub(r"^A-", "", re.split(r"\s*/+\s*", _straight(name))[0].strip())
    want = _loose(asked)

    def same(card: dict) -> bool:
        names = [card.get("name", ""), card.get("printed_name", "")] + card.get("name", "").split(" // ")
        names += [f.get(k, "") for f in card.get("card_faces") or [] for k in ("name", "printed_name")]
        return card.get("object") == "card" and any(n and _loose(n) == want for n in names)

    time.sleep(SCRYFALL_DELAY)
    resp = session.get(SCRYFALL_NAMED, params={"fuzzy": asked}, timeout=30)
    if resp.ok and same(resp.json()):
        return resp.json()
    if '"' in asked:  # cannot go inside the exact-name search
        return None
    time.sleep(SCRYFALL_DELAY)
    resp = session.get(SCRYFALL_SEARCH, timeout=30,
                       params={"q": f'!"{asked}" lang:any', "include_multilingual": "true"})
    return next((c for c in resp.json().get("data", []) if same(c)), None) if resp.ok else None


def _use_regular_art(session: requests.Session, names: list[str]) -> None:
    """For cards whose default printing is full art, show the newest printing that is not.

    Call with cards_lock held. A card printed only in full art keeps its default printing.
    """
    by_card: dict[str, list[str]] = {}
    for n in names:
        by_card.setdefault(cards_cache[n]["name"], []).append(n)
    searchable = [n for n in by_card if '"' not in n]
    for i in range(0, len(searchable), REGULAR_ART_BATCH):
        batch = searchable[i:i + REGULAR_ART_BATCH]
        query = "-is:full -is:digital (" + " or ".join(f'!"{n}"' for n in batch) + ")"
        time.sleep(SCRYFALL_DELAY)
        resp = session.get(SCRYFALL_SEARCH, timeout=30,
                           params={"q": query, "unique": "prints", "order": "released", "dir": "desc"})
        if resp.status_code == 404:  # no regular printing of any of them
            continue
        resp.raise_for_status()
        done = set()
        for card in resp.json().get("data", []):  # newest first: keep the first printing of each card
            name = card.get("name", "")
            if name in by_card and name not in done and _card_picture(card):
                done.add(name)
                for n in by_card[name]:
                    cards_cache[n].update(id=card["id"], img=_card_picture(card))


# ---- Card images (Scryfall), shown when pointing at a card name ---------------------
# Kept in a folder next to the program, out of git. Downloaded only for the decks that
# are opened, and each image only once.

CARD_IMAGES_DIR = Path(__file__).resolve().parent / "card-images"
CARD_ID_RE = re.compile(r"^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$")
image_locks: dict[str, threading.Lock] = {}
image_locks_guard = threading.Lock()


def card_image(card_id: str, session: requests.Session | None = None) -> Path | None:
    """The picture of a card (by Scryfall id) on disk, downloaded the first time it is needed."""
    path = CARD_IMAGES_DIR / f"{card_id}.jpg"
    if path.exists():
        return path
    with cards_lock:
        _load_cards()
        url = next((c.get("img") for c in cards_cache.values() if c.get("id") == card_id), None)
    if not url:
        return None
    with image_locks_guard:
        lock = image_locks.setdefault(card_id, threading.Lock())
    with lock:  # the same picture asked twice at once is downloaded once
        if not path.exists():
            resp = (session or requests).get(url, headers={"User-Agent": VIDERE_USER_AGENT}, timeout=30)
            resp.raise_for_status()
            CARD_IMAGES_DIR.mkdir(exist_ok=True)
            tmp = path.with_suffix(".part")
            tmp.write_bytes(resp.content)
            os.replace(tmp, path)
    return path


def prefetch_card_images(card_ids: list[str]) -> None:
    """Download, in the background, the pictures of a deck's cards that are not on disk yet."""
    ids = sorted({i for i in card_ids if i and not (CARD_IMAGES_DIR / f"{i}.jpg").exists()})
    if not ids:
        return

    def run() -> None:
        session = requests.Session()  # one connection for the whole deck
        for card_id in ids:
            try:
                card_image(card_id, session)
            except (requests.RequestException, OSError):
                pass  # asked again when the card is pointed at
            time.sleep(SCRYFALL_DELAY)

    threading.Thread(target=run, daemon=True).start()


# =============================================================================
# One Piece top decks (Egman Events)
# =============================================================================
#
# Egman Events' data is only available to its own page, so the program opens that page in
# a hidden Chrome or Edge and keeps the tournaments it loads in data/op-top-decks.json.
# That happens once a day, or with the page's "Update now" button; the filters use the
# saved data.

OP_TOURNAMENTS_PAGE = "https://deckbuilder.egmanevents.com/optcg/tournaments"
OP_TOURNAMENTS_DATA = "/api/tournaments/optcg"  # requested by the page itself
OP_CARDS_DATA = "/api/cards/optcg"
OP_EVENT_TYPE = "Large Official Event"
OP_TIMEOUT = 30_000  # milliseconds
OP_DATA_PATH = Path(__file__).resolve().parent / "data" / "op-top-decks.json"  # out of git


class OpDownloadError(RuntimeError):
    """The tournaments could not be downloaded."""


def launch_browser(p):
    from playwright.sync_api import Error as PlaywrightError

    for channel in ("chrome", "msedge"):
        try:
            return p.chromium.launch(channel=channel, headless=True)
        except PlaywrightError:
            continue
    raise OpDownloadError("Could not start Chrome or Edge. One of them must be installed.")


def fetch_op_tournaments() -> tuple[list[dict], list[dict]]:
    """Open the tournaments page in a hidden browser and return the (tournaments, cards) it loads."""
    # Imported here because only this page needs it: the rest, and the website, work without it.
    try:
        from playwright.sync_api import Error as PlaywrightError
        from playwright.sync_api import sync_playwright
    except ImportError as e:
        raise OpDownloadError("Playwright is missing. Run: pip install -r requirements.txt") from e

    try:
        with sync_playwright() as p:
            browser = launch_browser(p)
            try:
                page = browser.new_page(locale="en-US")
                with (
                    page.expect_response(lambda r: urlsplit(r.url).path == OP_TOURNAMENTS_DATA, timeout=OP_TIMEOUT) as tournaments,
                    page.expect_response(lambda r: urlsplit(r.url).path == OP_CARDS_DATA, timeout=OP_TIMEOUT) as cards,
                ):
                    page.goto(OP_TOURNAMENTS_PAGE, wait_until="domcontentloaded", timeout=OP_TIMEOUT)
                for response in (tournaments.value, cards.value):
                    if not response.ok:
                        raise OpDownloadError(f"Egman Events answered with HTTP {response.status}.")
                return tournaments.value.json(), cards.value.json()
            finally:
                browser.close()
    except PlaywrightError as e:
        raise OpDownloadError(str(e).splitlines()[0]) from e


def op_leader_label(code: str, names: dict[str, str]) -> str:
    """"OP09-042" -> "OP09 Buggy", as the site shows it."""
    return f"{code.split('-')[0]} {names[code]}" if code in names else code


def op_format_number(name: str) -> int:
    m = re.fullmatch(r"OP(\d+)", name)
    return int(m[1]) if m else -1


def build_op_data(tournaments: list[dict], cards: list[dict]) -> dict:
    """Keep only what the page needs: the placed decks of the latest format's Large Official tournaments."""
    names = {c["card_code"]: c["name"] for c in cards if c.get("category") == "Leader"}
    decks = []
    for t in tournaments:
        if t.get("event_type") != OP_EVENT_TYPE or not t.get("start_date"):
            continue
        for r in t.get("tournament_results") or []:
            if r.get("placement") is None or not r.get("deck_type"):
                continue
            decks.append({
                "place": r["placement"],
                "player": r.get("player_name") or "",
                "code": r["deck_type"],
                "deck": op_leader_label(r["deck_type"], names),
                "event": t["tournament_name"].strip(),
                "format": t.get("set_group") or "",
                "date": t["start_date"][:10],
                "players": t.get("player_count"),  # not every event has it
                "link": next(iter(r.get("deck_list_url") or []), ""),
            })
    if not decks:
        raise OpDownloadError("Egman Events returned no Large Official decks. Its data may have changed.")
    latest = max((d["format"] for d in decks), key=op_format_number)
    decks = [d for d in decks if d["format"] == latest]
    return {
        "updated": datetime.now().isoformat(timespec="seconds"),
        "format": latest,
        "leaders": sorted({op_leader_label(code, names) for code in names}),
        "decks": decks,
    }


def read_op_data() -> dict | None:
    try:
        data = json.loads(OP_DATA_PATH.read_text(encoding="utf-8"))
        return data if data["updated"] and data["format"] and data["decks"] else None
    except (OSError, ValueError, KeyError, TypeError):
        return None  # missing or damaged: download again


op_data_lock = threading.Lock()  # one download at a time


def op_top_decks_data(refresh: bool = False) -> dict:
    """The saved data, downloaded again if it is not from today. If the download fails, older
    data is returned with the reason in "problem"."""
    with op_data_lock:
        saved = read_op_data()
        if saved and not refresh and saved["updated"][:10] == datetime.now().date().isoformat():
            return saved
        try:
            data = build_op_data(*fetch_op_tournaments())
        except (OpDownloadError, KeyError, TypeError, AttributeError) as e:
            reason = str(e) if isinstance(e, OpDownloadError) else \
                f"Egman Events' data is not in the expected format ({type(e).__name__}: {e})."
            if not saved:
                raise OpDownloadError(reason) from e
            return {**saved, "problem": reason}
        OP_DATA_PATH.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        return data


# =============================================================================
# Store search
# =============================================================================
#
# The price and stock of a card list across online stores, compared with the Liga minimum
# (LigaMagic). Made for players in Brazil, to avoid paying for shipping: search the stores
# near you and see whether it pays to buy there, a bit more expensive but without shipping,
# or to buy on LigaMagic, cheaper but paying for shipping.
#
# A browser alone cannot read the store pages because of CORS, so Python does that part.
# Supported stores share the same card game e-commerce platform (``?view=ecom/itens`` and
# ``?view=ecom/item`` pages).

STORE_USER_AGENT = "scrape-tcg/0.1 (+personal use)"
STORE_TIMEOUT = 30
REQUEST_DELAY = 1.0  # seconds between requests to the same site (0 to disable)
MAX_ITEMS_PER_SEARCH = 10  # how many card pages to open when a search returns a list
RATE_LIMIT_RETRIES = 2  # retries after the store answers 429 (Too Many Requests)
RATE_LIMIT_WAIT = 20  # seconds to wait after a 429 when the store does not say how long
RATE_LIMIT_DELAY = 3.0  # per-site delay used from then on for a store that sent a 429


class BlockedError(RuntimeError):
    """The site (Cloudflare) refused access."""


class UnsupportedPlatformError(RuntimeError):
    """The site does not use the supported store platform."""


class RateLimitedError(RuntimeError):
    """The store kept answering 429 (Too Many Requests)."""


@dataclass
class Offer:
    card: str
    store: str
    link: str
    edition: str
    language: str
    condition: str
    extras: str
    price: float
    quantity: int


def site_origin(url: str) -> str:
    """'https://www.store.com.br/?view=ecom/home' -> 'https://www.store.com.br'."""
    if "://" not in url:
        url = "https://" + url
    parts = urlsplit(url.strip())
    return f"{parts.scheme}://{parts.netloc}"


def store_name(url: str) -> str:
    host = urlsplit(site_origin(url)).netloc
    return host.removeprefix("www.")


class SiteClient:
    """Fetches pages while respecting robots.txt and a short per-site delay."""

    def __init__(self, user_agent: str = STORE_USER_AGENT, delay: float = REQUEST_DELAY) -> None:
        self.session = requests.Session()
        self.session.headers.update({"User-Agent": user_agent, "Accept-Language": "pt-BR,pt;q=0.9"})
        self.delay = delay
        self._robots: dict[str, Protego] = {}
        self._last_request: dict[str, float] = {}
        self._site_delay: dict[str, float] = {}  # slower delay for stores that sent a 429

    def _robots_for(self, origin: str) -> Protego:
        if origin not in self._robots:
            try:
                resp = self.session.get(urljoin(origin, "/robots.txt"), timeout=STORE_TIMEOUT)
                text = resp.text if resp.ok else ""
            except requests.RequestException:
                text = ""
            self._robots[origin] = Protego.parse(text)
        return self._robots[origin]

    def _wait_turn(self, origin: str) -> None:
        delay = self._site_delay.get(origin, self.delay)
        remaining = delay - (time.monotonic() - self._last_request.get(origin, 0))
        if remaining > 0:
            time.sleep(remaining)
        self._last_request[origin] = time.monotonic()

    def get(self, url: str, params: dict | None = None) -> tuple[BeautifulSoup, str]:
        """Download the page and return (html, final url after redirects)."""
        origin = site_origin(url)
        full_url = requests.Request("GET", url, params=params).prepare().url
        if not self._robots_for(origin).can_fetch(full_url, self.session.headers["User-Agent"]):
            raise PermissionError(f"robots.txt does not allow access to {full_url}")

        for attempt in range(RATE_LIMIT_RETRIES + 1):
            self._wait_turn(origin)
            resp = self.session.get(url, params=params, timeout=STORE_TIMEOUT)
            if resp.status_code != 429:
                break
            # Too many requests: slow down for this store and wait before retrying.
            self._site_delay[origin] = max(RATE_LIMIT_DELAY, self._site_delay.get(origin, self.delay))
            if attempt == RATE_LIMIT_RETRIES:
                raise RateLimitedError(
                    f"{store_name(origin)} is limiting requests (HTTP 429). Wait a few minutes and try again."
                )
            retry_after = resp.headers.get("Retry-After", "")
            time.sleep(min(int(retry_after), 60) if retry_after.isdigit() else RATE_LIMIT_WAIT)

        if resp.status_code in (403, 503) and "cloudflare" in resp.headers.get("server", "").lower():
            raise BlockedError(
                f"Cloudflare blocked access to {origin} (HTTP {resp.status_code}). "
                "The site does not accept automated clients on this page."
            )
        resp.raise_for_status()
        if not resp.encoding or resp.encoding.lower() == "iso-8859-1":
            resp.encoding = resp.apparent_encoding or "utf-8"
        return BeautifulSoup(resp.text, "html.parser"), resp.url


# --- store page parsing --------------------------------------------------------
# The column labels ("preço", "estoque", "edição"...) and the search parameters
# ("busca", "txt_estoque"...) come from the stores' own pages, so they stay in
# Portuguese.

def _cell_text(cell: Tag) -> str:
    """Cell text without the mobile label and the tooltip."""
    copy = BeautifulSoup(str(cell), "html.parser")
    for extra in copy.select(".title-mobile, .tooltip"):
        extra.decompose()
    return copy.get_text(" ", strip=True)


def _cell_label(cell: Tag) -> str:
    label = cell.find("div", class_="title-mobile")
    return label.get_text(strip=True).lower() if label else ""


def _parse_price(text: str) -> float | None:
    values = re.findall(r"R\$\s*([\d.]+,\d{2})", text)
    if not values:
        return None
    return float(values[-1].replace(".", "").replace(",", "."))


def _parse_quantity(text: str) -> int:
    number = re.search(r"\d+", text)
    return int(number.group()) if number else 0


def is_card_page(soup: BeautifulSoup) -> bool:
    return soup.select_one(".nome_en_cards, .table-cards-row") is not None


def parse_card_page(soup: BeautifulSoup, link: str) -> list[Offer]:
    """Extract every in-stock row from a card page's table."""
    name_en = soup.select_one(".nome_en_cards")
    name_pt = soup.select_one(".nome_pt_cards")
    card = (name_en or name_pt).get_text(strip=True) if (name_en or name_pt) else "(no name)"
    store = store_name(link)

    offers: list[Offer] = []
    for row in soup.select(".table-cards-row"):
        cells = {}
        for cell in row.find_all("div", class_="table-cards-body-cell", recursive=False):
            cells[_cell_label(cell)] = cell
        if "preço" not in cells or "estoque" not in cells:
            continue

        quantity = _parse_quantity(_cell_text(cells["estoque"]))
        price = _parse_price(_cell_text(cells["preço"]))
        if quantity <= 0 or price is None:
            continue

        def field(label: str) -> str:
            if label not in cells:
                return ""
            text = _cell_text(cells[label])
            if not text:  # edition and language sometimes appear only in the tooltip
                tooltip = cells[label].find("div", class_="tooltip")
                text = tooltip.get_text(" ", strip=True) if tooltip else ""
            return "" if text == "-" else text

        offers.append(
            Offer(
                card=card,
                store=store,
                link=link,
                edition=field("edição"),
                language=field("idioma"),
                condition=field("qualidade"),
                extras=field("extras"),
                price=price,
                quantity=quantity,
            )
        )
    return offers


@dataclass
class SearchResult:
    offers: list[Offer]
    match: str  # "exact", "partial", "out_of_stock" (card exists, no stock) or "none"
    matches_found: int  # in-stock cards the store matched
    matches_opened: int  # card pages actually opened (capped by MAX_ITEMS_PER_SEARCH)


def _search_page(client: SiteClient, site: str, name: str, exact: bool, in_stock: bool) -> tuple[BeautifulSoup, str]:
    """Run the store search and return (page, final url)."""
    params = {
        "view": "ecom/itens",
        "busca": name,
        "searchExactMatch": "1" if exact else "",
        "txt_estoque": "1" if in_stock else "",
        "txt_order": "1",
        "txt_limit": "120",
        "btFiltrar": "Filtrar",
    }
    soup, final_url = client.get(site_origin(site) + "/", params=params)
    if not is_card_page(soup) and soup.select_one("input[name=txt_estoque], .cards") is None:
        raise UnsupportedPlatformError(f"{store_name(site)} does not seem to use the supported store platform.")
    return soup, final_url


def _result_links(soup: BeautifulSoup, final_url: str) -> list[str]:
    """Card page links in a search result (the page itself if the store redirected to it)."""
    if is_card_page(soup):
        return [final_url]
    links: list[str] = []
    for a in soup.select(".card-item .title a[href]"):
        link = urljoin(final_url, a["href"])
        if link not in links:
            links.append(link)
    return links


def _collect_offers(client: SiteClient, soup: BeautifulSoup, final_url: str, match: str) -> SearchResult:
    """Read the offers of every card in the result, opening at most MAX_ITEMS_PER_SEARCH pages."""
    if is_card_page(soup):  # already downloaded, no need to open it again
        return SearchResult(parse_card_page(soup, final_url), match, 1, 1)
    links = _result_links(soup, final_url)
    opened = links[:MAX_ITEMS_PER_SEARCH]
    offers: list[Offer] = []
    for link in opened:
        page, card_url = client.get(link)
        offers.extend(parse_card_page(page, card_url))
    return SearchResult(offers, match, len(links), len(opened))


def search_card(client: SiteClient, site: str, name: str) -> SearchResult:
    """Search the store for the card and return its in-stock offers.

    1. Exact name, in stock only.
    2. If nothing: exact name ignoring stock, only to tell "out of stock" apart
       from "not found" (no card page is opened).
    3. If the card does not exist: partial name, in stock only
       (e.g. "OP07-085" finds "Stussy (#OP07-085)").
    """
    soup, final_url = _search_page(client, site, name, exact=True, in_stock=True)
    if _result_links(soup, final_url):
        return _collect_offers(client, soup, final_url, "exact")

    soup, final_url = _search_page(client, site, name, exact=True, in_stock=False)
    if _result_links(soup, final_url):
        return SearchResult([], "out_of_stock", 0, 0)

    soup, final_url = _search_page(client, site, name, exact=False, in_stock=True)
    if _result_links(soup, final_url):
        return _collect_offers(client, soup, final_url, "partial")
    return SearchResult([], "none", 0, 0)


store_client = SiteClient()
store_search_lock = threading.Lock()  # one search at a time, to avoid overloading the stores

# Each user's own store and card lists, out of git.

LISTS_PATH = Path(__file__).resolve().parent / "data" / "saved-lists.json"
DEFAULT_LISTS = {
    "sites": [
        "https://www.epicone.com.br",
        "https://www.epicgamesantos.com.br",
        "https://www.bolovogames.com.br",
        "https://www.arenageektcg.com.br",
    ],
    "cards": ["counterspell", "dispel"],
}


def clean_lists(data: object) -> dict[str, list[str]]:
    """Check the lists and drop blank and repeated lines; raises ValueError if malformed."""
    lists = {}
    for key in DEFAULT_LISTS:
        values = data.get(key) if isinstance(data, dict) else None
        if not isinstance(values, list) or not all(isinstance(v, str) for v in values):
            raise ValueError(f'"{key}" must be a list of texts')
        lists[key] = list(dict.fromkeys(v.strip() for v in values if v.strip()))
    return lists


def save_lists(lists: dict[str, list[str]]) -> None:
    LISTS_PATH.write_text(json.dumps(lists, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_lists() -> tuple[dict[str, list[str]], str]:
    """The saved lists (the defaults if there is no file) and a message if the file is unusable."""
    try:
        return clean_lists(json.loads(LISTS_PATH.read_text(encoding="utf-8-sig"))), ""
    except FileNotFoundError:
        return DEFAULT_LISTS, ""
    except (OSError, ValueError) as e:
        return DEFAULT_LISTS, f"Could not read {LISTS_PATH.name}, showing the default lists: {e}"


def fill_lists(page: str) -> str:
    """Put the saved lists in the Store search page."""
    lists, problem = load_lists()
    values = {
        "SITES": "\n".join(lists["sites"]),
        "CARDS": "\n".join(lists["cards"]),
        "LISTS_PROBLEM": problem,
    }
    # One pass, so that text inside a list is never taken for a placeholder.
    return re.sub(r"<!--(SITES|CARDS|LISTS_PROBLEM)-->", lambda m: escape(values[m[1]]), page)


# =============================================================================
# Pages (HTML, CSS and JavaScript)
# =============================================================================

# Style shared by every page. All pages are always dark.
SHARED_CSS = r'''
  :root {
    color-scheme: dark;
    --background: #15171c; --card: #1f2229; --text: #e6e8ec; --muted: #9aa1ad;
    --border: #353a45; --accent: #7397ff; --accent-text: #0d1020; --error: #ff6b5e;
    --good: #4cc38a; --hover: #262a33; --field: #171a20;
  }
  * { box-sizing: border-box; }
  body { margin: 0; font: 15px/1.45 system-ui, -apple-system, "Segoe UI", sans-serif; background: var(--background); color: var(--text); }
  .topbar { position: sticky; top: 0; z-index: 10; display: flex; align-items: center; gap: 24px; padding: 0 24px;
            background: var(--card); border-bottom: 1px solid var(--border); }
  .topbar .brand { font-weight: 700; padding: 14px 0; color: var(--text); text-decoration: none; }
  .topbar nav { display: flex; gap: 4px; }
  .topbar nav a { color: var(--muted); text-decoration: none; padding: 14px 12px; border-bottom: 2px solid transparent; }
  .topbar nav a:hover { color: var(--text); }
  .topbar nav a.active { color: var(--text); border-bottom-color: var(--accent); }
  main { max-width: 1200px; margin: 0 auto; padding: 24px; }
  h1 { font-size: 22px; margin: 0 0 16px; }
  h2 { font-size: 17px; margin: 0 0 10px; }
  .panel { background: var(--card); border: 1px solid var(--border); border-radius: 8px; padding: 16px; margin-bottom: 16px; }
  label { display: block; font-weight: 600; margin-bottom: 6px; }
  .hint { font-weight: 400; color: var(--muted); font-size: 13px; }
  textarea, input, select { background: var(--field); color: var(--text); border: 1px solid var(--border); border-radius: 6px; }
  textarea { width: 100%; min-height: 140px; padding: 10px; font: 14px/1.5 ui-monospace, Consolas, monospace; resize: vertical; }
  select { padding: 6px 8px; font: inherit; }
  button { background: var(--accent); color: var(--accent-text); border: 0; border-radius: 6px; padding: 9px 18px; font: inherit; font-weight: 600; cursor: pointer; }
  button:disabled { opacity: .55; cursor: default; }
  button.secondary { background: transparent; color: var(--accent); border: 1px solid var(--accent); }
  a { color: var(--accent); }
  .hidden { display: none; }
'''

APP_NAME = "TCG Tools"
# The menu and the home page's buttons, in this order, on a computer and on the website.
NAV_LINKS = [
    ("/mtgo-meta", "MTGO Meta"),
    ("/mtg-want-gen", "MTG Want Gen"),
    ("/store-search", "Store search (BR Only)"),
    ("/op-top-decks", "OP Top Decks"),
]
# Where each page works. In the other place it is a preview (see preview_page).
LOCAL_PAGES = {"/op-top-decks", "/store-search"}
SITE_PAGES = {"/mtgo-meta", "/mtg-want-gen"}
ACTIVE_LINK = ' class="active"'
# The website's pages as files. Links between them are relative, because the site lives in
# a folder (https://user.github.io/tcg-tools/).
SITE_FILES = {
    "/": "./",  # index.html
    "/mtgo-meta": "mtgo-meta.html",
    "/mtg-want-gen": "mtg-want-gen.html",
    "/op-top-decks": "op-top-decks.html",
    "/store-search": "store-search.html",
}
# What search engines (and link previews in messaging apps) show for each page of the website.
SITE_META = {
    "/": ("TCG Tools: free helpers for Magic and One Piece card game players",
          "MTGO Challenge win rates, pictures of your want list, One Piece decks that topped large "
          "tournaments, and card prices across Brazilian stores."),
    "/mtgo-meta": ("MTGO Challenge metagame: win rates of every deck",
          "Win rates, play rates and matchups of the decks in the MTGO Challenges of FORMATS, "
          "over the last 30, 60 or 90 days, with sample decklists. Updated every day."),
    "/mtg-want-gen": ("MTG Want Gen: your Magic card list as one picture",
                   "Paste the Magic: The Gathering cards you are looking for and get one picture of them, "
                   "with how many of each, to send in messaging apps instead of a list in text."),
    "/op-top-decks": ("OP Top Decks: One Piece decks that topped large tournaments",
                      "Preview of a free program for your computer that lists the One Piece Card Game decks "
                      "that topped Large Official tournaments, by leader."),
    "/store-search": ("Store search (BR Only): card prices across Brazilian stores",
                      "Preview of a free program for your computer that compares the price and stock of a "
                      "card list across online stores in Brazil."),
}


REPOSITORY = os.environ.get("GITHUB_REPOSITORY", "vinithedev/tcg-tools")


def site_url(path: str) -> str:
    """The address of a page of the website: https://<owner>.github.io/<repository>/<file>."""
    owner, _, repo = REPOSITORY.partition("/")
    return f"https://{owner.lower()}.github.io/{repo}/{SITE_FILES[path].removeprefix('./')}"


def site_meta(path: str, formats: list[str]) -> str:
    """The <head> tags of a page of the website: description, address and link preview."""
    def attr(v: str) -> str:
        return v.replace("&", "&amp;").replace('"', "&quot;").replace("<", "&lt;")

    title, description = SITE_META[path]
    names = ", ".join(formats[:-1]) + f" and {formats[-1]}" if len(formats) > 1 else "".join(formats)
    description = description.replace("FORMATS", names or "every format")
    url = site_url(path)
    return "".join(f"{tag}\n" for tag in (
        f'<meta name="description" content="{attr(description)}">',
        f'<link rel="canonical" href="{url}">',
        '<meta property="og:type" content="website">',
        f'<meta property="og:site_name" content="{APP_NAME}">',
        f'<meta property="og:title" content="{attr(title)}">',
        f'<meta property="og:description" content="{attr(description)}">',
        f'<meta property="og:url" content="{url}">',
        '<meta name="twitter:card" content="summary">',
    ))


# Card pictures seen once stay on the computer (see SERVICE_WORKER).
SW_REGISTER = ("<script>if ('serviceWorker' in navigator) "
               "navigator.serviceWorker.register('sw.js').catch(() => {});</script>\n")


def render_page(html: str, path: str, static: bool = False, meta: str = "") -> str:
    """Fill in the shared style and the top menu, marking the current page.

    The app name is added to the end of every page title ("MTG Want Gen | TCG Tools").
    static: the website's copy, with links between files and the metagame reading files.
    meta: tags added after the title (the website's search engine metadata).
    """
    def href(p: str) -> str:
        return SITE_FILES[p] if static else p

    links = "".join(
        f'<a href="{href(p)}"{ACTIVE_LINK if p == path else ""}>{label}</a>' for p, label in NAV_LINKS
    )
    nav = f'<header class="topbar"><a class="brand" href="{href("/")}">{APP_NAME}</a><nav>{links}</nav></header>'
    if static:
        for p in SITE_FILES:
            html = html.replace(f'href="{p}"', f'href="{href(p)}"')
        html = html.replace("const STATIC = false;", "const STATIC = true;")
    return (
        html.replace("/*SHARED_CSS*/", SHARED_CSS)
        .replace("<!--NAV-->", nav)
        .replace("</title>", f" | {APP_NAME}</title>\n{meta}", 1)
        .replace("</body>", SW_REGISTER + "</body>", 1)
    )


# MTG Want Gen: turns a want list into one picture of the cards (from Scryfall,
# which allows browser access) with the quantity of each, to send instead of a text list.
WANT_LIST_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>MTG Want Gen</title>
<style>
/*SHARED_CSS*/
  main { max-width: 1280px; }
  .bar { display: flex; gap: 12px; flex-wrap: wrap; align-items: end; margin-top: 12px; }
  .bar label { margin-bottom: 4px; }
  textarea { min-height: 180px; }
  #status { margin: 12px 0 0; color: var(--muted); }
  .lede { color: var(--muted); margin: -6px 0 16px; }
  .frame { overflow: auto; }
  #out { display: block; max-width: 100%; height: auto; }
</style>
</head>
<body>
<!--NAV-->
<main>
  <h1>MTG Want Gen</h1>
  <p class="lede">Paste the cards you are looking for and get one picture of them, with how many of each, ready to send in messaging apps or anywhere else instead of a list in text.</p>
  <section class="panel">
    <label for="list">List <span class="hint">one card per line, quantity first (e.g. "4 Counterspell"); Magic only, English names</span></label>
    <textarea id="list" spellcheck="false">1 Demolition Field
1 Lavaspur Boots
1 Portable Hole</textarea>
    <div class="bar">
      <div>
        <label for="cols">Cards per row</label>
        <select id="cols">
          <option value="auto" selected>Automatic</option>
          <option value="all">All in one row</option>
          <option>3</option><option>4</option><option>5</option><option>6</option><option>8</option><option>10</option>
        </select>
      </div>
      <button id="go" type="button">Build image</button>
      <button id="dl" type="button" class="secondary" disabled>Download</button>
    </div>
    <p id="status" role="status"></p>
  </section>
  <div class="frame"><canvas id="out" hidden></canvas></div>
</main>

<script>
(() => {
  const $ = (id) => document.getElementById(id);
  const statusEl = $("status"), canvas = $("out");

  // Reads the list: optional quantity ("4", "4x"), name, optional "(SET) number".
  function parse(text) {
    const out = [];
    for (const raw of text.split(/\r?\n/)) {
      let line = raw.replace(/\t+/g, " ").trim();
      if (!line || /^(\/\/|#)/.test(line) || /^(deck|sideboard|commander|companion|maybeboard)\s*:?$/i.test(line)) continue;
      line = line.split("|")[0].trim();
      const qtyMatch = line.match(/^(\d+)\s*x?\s+/i);
      const qty = qtyMatch ? parseInt(qtyMatch[1], 10) : 1;
      line = line.replace(/^\d+\s*x?\s+/i, "");
      line = line.replace(/\s+\*[A-Z]\*$/i, "").trim();  // foil marker
      const m = line.match(/^(.*?)\s+\(([A-Za-z0-9]{2,6})\)(?:\s+(\S+))?$/);
      if (m) out.push({ raw: raw.trim(), qty, name: m[1].trim(), set: m[2].toLowerCase(), num: m[3] || null });
      else out.push({ raw: raw.trim(), qty, name: line, set: null, num: null });
    }
    return out;
  }

  // Curly quotes as straight ones, as Scryfall writes card names ("Ach! Hans, Run!").
  const straight = (s) => s.replace(/[\u201c\u201d\u201e\u201f\u2033]/g, '"').replace(/[\u2018\u2019\u201a\u201b\u2032]/g, "'");
  const norm = (s) => straight(s).toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, "").replace(/\s+/g, " ").trim();
  // Scryfall finds split cards ("Fire // Ice", "Fire/Ice") only by the front name.
  const front = (name) => straight(name).split(/\s*\/+\s*/)[0].trim();
  const ident = (e) => e.set && e.num ? { set: e.set, collector_number: e.num } : e.set ? { name: front(e.name), set: e.set } : { name: front(e.name) };
  const matches = (c, e) => e.set && e.num
    ? c.set === e.set && String(c.collector_number).toLowerCase() === e.num.toLowerCase()
    : [c.name, ...c.name.split(" // ")].some((n) => norm(n) === norm(e.name) || norm(n) === norm(front(e.name)));

  const imgUrl = (c) => { const u = c.image_uris || (c.card_faces && c.card_faces[0].image_uris); return u ? (u.large || u.normal) : null; };

  // Cards found before are kept in this browser (the address of their picture), so the
  // same card is not asked to Scryfall again. An entry is asked again after 30 days.
  const CARDS_KEY = "wantlist.cards", MAX_AGE = 30 * 864e5;
  const readCards = () => { try { return JSON.parse(localStorage.getItem(CARDS_KEY)) || {}; } catch { return {}; } };
  const saveCards = (c) => { try { localStorage.setItem(CARDS_KEY, JSON.stringify(c)); } catch {} };
  const cardKey = (e) => e.set && e.num ? `${e.set}#${e.num.toLowerCase()}` : `${norm(e.name)}#${e.set || ""}`;

  async function fetchCards(entries) {
    const saved = readCards(), now = Date.now();
    const ask = new Map(); // card key -> the lines that want that card
    for (const e of entries) {
      const k = cardKey(e), c = saved[k];
      if (c && c.img && now - c.t < MAX_AGE) e.card = c;
      else ask.set(k, [...(ask.get(k) || []), e]);
    }
    const keys = [...ask.keys()];
    for (let i = 0; i < keys.length; i += 75) {
      const chunk = keys.slice(i, i + 75);
      statusEl.textContent = `Searching Scryfall (${Math.min(i + 75, keys.length)}/${keys.length})…`;
      const res = await fetch("https://api.scryfall.com/cards/collection", {
        method: "POST",
        headers: { "Content-Type": "application/json", "Accept": "application/json" },
        body: JSON.stringify({ identifiers: chunk.map((k) => ident(ask.get(k)[0])) }),
      });
      if (!res.ok) throw new Error(`Scryfall answered with error ${res.status}`);
      const pool = [...((await res.json()).data || [])];
      for (const k of chunk) {
        const j = pool.findIndex((c) => matches(c, ask.get(k)[0]));
        if (j < 0) continue;
        const card = { img: imgUrl(pool[j]), t: now };
        pool.splice(j, 1);
        if (card.img) saved[k] = card;
        for (const e of ask.get(k)) e.card = card;
      }
      if (i + 75 < keys.length) await new Promise((r) => setTimeout(r, 120));
    }
    // Names the list lookup does not know, one by one.
    const left = keys.filter((k) => !ask.get(k)[0].card);
    for (const [n, k] of left.entries()) {
      statusEl.textContent = `Searching Scryfall for names written another way (${n + 1}/${left.length})…`;
      const c = await findCard(ask.get(k)[0]);
      if (!c) continue;
      const card = { img: imgUrl(c), t: now };
      if (card.img) saved[k] = card;
      for (const e of ask.get(k)) e.card = card;
    }
    if (keys.length) saveCards(saved);
  }

  // Written without accents ("Lorien Revealed"), Arena's rebalanced cards ("A-Minsc & Boo,
  // Timeless Heroes"), other languages ("Minsc & Boo, Heróis Atemporais"): Scryfall's fuzzy
  // search, then the exact name in any language. An answer counts only when one of the
  // card's names is the one asked, accents and quotes aside.
  async function findCard(e) {
    const asked = front(e.name).replace(/^A-/, "");
    const want = norm(asked);
    const same = (c) => c && c.object === "card" && [c.name, c.printed_name, ...c.name.split(" // "),
      ...(c.card_faces || []).flatMap((f) => [f.name, f.printed_name])].some((n) => n && norm(n).replace(/^a-/, "") === want);
    const get = async (url) => {
      await new Promise((r) => setTimeout(r, 120));
      try { const r = await fetch(url, { headers: { Accept: "application/json" } }); return r.ok ? await r.json() : null; } catch { return null; }
    };
    const fuzzy = await get("https://api.scryfall.com/cards/named?fuzzy=" + encodeURIComponent(asked));
    if (same(fuzzy)) return fuzzy;
    if (asked.includes('"')) return null; // cannot go inside the exact-name search
    const found = await get("https://api.scryfall.com/cards/search?include_multilingual=true&q=" + encodeURIComponent(`!"${asked}" lang:any`));
    return ((found && found.data) || []).find(same) || null;
  }
  const load = (url) => new Promise((ok, ko) => { const i = new Image(); i.crossOrigin = "anonymous"; i.onload = () => ok(i); i.onerror = ko; i.src = url; });

  // White box with the quantity in black, centered on the card's left edge.
  function drawQuantity(ctx, qty, x, y, w, h) {
    const size = Math.max(25, Math.round(w * 0.275));  // 2.5x the original 0.11
    const text = String(qty);
    ctx.font = `700 ${size}px "Segoe UI", Arial, sans-serif`;
    const padX = size * 0.4, padY = size * 0.25;
    const bw = Math.max(ctx.measureText(text).width + padX * 2, size * 1.2);
    const bh = size + padY * 2;
    const bx = x + w * 0.035, by = y + h / 2 - bh / 2;
    ctx.beginPath();
    if (ctx.roundRect) ctx.roundRect(bx, by, bw, bh, size * 0.2); else ctx.rect(bx, by, bw, bh);
    ctx.fillStyle = "#fff";
    ctx.fill();
    ctx.lineWidth = Math.max(1, size * 0.06);
    ctx.strokeStyle = "#000";
    ctx.stroke();
    ctx.fillStyle = "#000";
    ctx.textAlign = "center";
    ctx.textBaseline = "middle";
    ctx.fillText(text, bx + bw / 2, by + bh / 2 + size * 0.04);
  }

  function draw(items, colsOpt) {
    const n = items.length;
    let cols = colsOpt === "all" ? n : colsOpt === "auto" ? Math.ceil(Math.sqrt(n * 1.4)) : parseInt(colsOpt, 10);
    cols = Math.max(1, Math.min(cols, n));
    const rows = Math.ceil(n / cols);
    const CW = 672, CH = 936;
    const W = cols * CW, H = rows * CH;
    const s = Math.min(1, 16000 / W, 16000 / H, Math.sqrt(120e6 / (W * H)));
    const cw = Math.floor(CW * s), ch = Math.floor(CH * s);
    canvas.width = cols * cw; canvas.height = rows * ch;
    const ctx = canvas.getContext("2d");
    items.forEach(({ img, qty }, i) => {
      const x = (i % cols) * cw, y = Math.floor(i / cols) * ch;
      ctx.drawImage(img, x, y, cw, ch);
      drawQuantity(ctx, qty, x, y, cw, ch);
    });
  }

  $("go").addEventListener("click", async () => {
    $("go").disabled = true; $("dl").disabled = true;
    try {
      const entries = parse($("list").value);
      if (!entries.length) { statusEl.textContent = "The list is empty."; return; }
      await fetchCards(entries);
      statusEl.textContent = "Loading images…";
      const items = [], missing = [];
      for (const e of entries) {
        const url = e.card && e.card.img;
        if (!url) { missing.push(e.raw); continue; }
        try { items.push({ img: await load(url), qty: e.qty }); } catch { missing.push(e.raw); }
      }
      if (!items.length) { statusEl.textContent = "No cards found. Check that the names are in English."; return; }
      draw(items, $("cols").value);
      canvas.hidden = false; $("dl").disabled = false;
      statusEl.textContent = `Done: ${items.length} cards.` + (missing.length ? ` Not found: ${missing.join("; ")}.` : "");
    } catch (err) {
      statusEl.textContent = `Error: ${err.message || err}. Check the connection and try again.`;
    } finally {
      $("go").disabled = false;
    }
  });

  // Final file size limit: 15 MB (15,000,000 bytes, to fit any definition of "MB").
  const MAX_BYTES = 15000000;
  const toBlob = (cv, type, q) => new Promise((r) => cv.toBlob(r, type, q));
  const fmtMB = (b) => (b / 1e6).toFixed(1) + " MB";

  async function finalBlob() {
    // 1) Lossless PNG, if it fits.
    let blob = await toBlob(canvas, "image/png");
    if (blob && blob.size <= MAX_BYTES) return { blob, ext: "png" };
    // 2) JPEG with lower quality, then lower resolution, until it fits.
    let src = canvas, scale = 1;
    while (true) {
      for (const q of [0.92, 0.85, 0.78, 0.7]) {
        blob = await toBlob(src, "image/jpeg", q);
        if (blob && blob.size <= MAX_BYTES) return { blob, ext: "jpg" };
      }
      scale *= 0.85;
      const tmp = document.createElement("canvas");
      tmp.width = Math.max(1, Math.round(canvas.width * scale));
      tmp.height = Math.max(1, Math.round(canvas.height * scale));
      const t = tmp.getContext("2d");
      t.imageSmoothingQuality = "high";
      t.drawImage(canvas, 0, 0, tmp.width, tmp.height);
      src = tmp;
    }
  }

  $("dl").addEventListener("click", async () => {
    $("dl").disabled = true;
    const prev = statusEl.textContent.replace(/ File downloaded.*$/, "");
    statusEl.textContent = "Preparing the file…";
    try {
      const { blob, ext } = await finalBlob();
      const a = document.createElement("a");
      a.href = URL.createObjectURL(blob); a.download = "want-list." + ext;
      document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(a.href), 5000);
      statusEl.textContent = `${prev} File downloaded: want-list.${ext}, ${fmtMB(blob.size)}.`;
    } catch (err) {
      statusEl.textContent = `Could not build the file: ${err.message || err}.`;
    } finally {
      $("dl").disabled = false;
    }
  });
})();
</script>
</body>
</html>
'''


# Challenge metagame: non-mirror win rate of each archetype in MTGO Challenges.
# Python downloads and stores the data; the page does the math, like the original
# Pauper Challenge Lab.
METAGAME_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>MTGO Challenge Metagame</title>
<style>
/*SHARED_CSS*/
  main { max-width: 1280px; }
  .controls { display: flex; flex-wrap: wrap; gap: 14px 22px; align-items: end; }
  .controls .lbl { display: block; font-weight: 600; margin-bottom: 6px; }
  .seg { display: inline-flex; border: 1px solid var(--border); border-radius: 6px; overflow: hidden; }
  .seg button { background: none; color: var(--muted); border-radius: 0; padding: 7px 12px; font-weight: 500; }
  .seg button[aria-pressed=true] { background: var(--accent); color: var(--accent-text); font-weight: 600; }
  .dlbar { display: flex; flex-wrap: wrap; gap: 10px 14px; align-items: center; margin-top: 14px; padding-top: 14px; border-top: 1px solid var(--border); }
  #coverage { color: var(--muted); }
  #coverage b { color: var(--text); }
  #progress-box { margin-top: 12px; }
  #progress-box progress { width: 260px; height: 10px; vertical-align: middle; }
  #ptext { margin-left: 10px; color: var(--muted); }
  #plog { margin: 8px 0 0; padding-left: 18px; font-size: 13px; color: var(--muted); max-height: 160px; overflow: auto; }
  #plog .ok { color: var(--text); }
  #plog .error { color: var(--error); }
  .mg { display: grid; grid-template-columns: 280px minmax(0, 1fr); gap: 16px; align-items: start; }
  @media (max-width: 900px) { .mg { grid-template-columns: minmax(0, 1fr); } }
  aside.panel { padding: 12px; }
  aside input { width: 100%; padding: 8px 10px; font: inherit; }
  .sort { display: flex; gap: 6px; margin: 10px 0; }
  .sort button { flex: 1 1 auto; white-space: nowrap; background: none; color: var(--muted); border: 1px solid var(--border); padding: 6px 4px; font-weight: 500; font-size: 13px; }
  .sort button[aria-pressed=true] { color: var(--text); border-color: var(--accent); font-weight: 600; }
  .dl { list-style: none; margin: 0; padding: 0; max-height: 70vh; overflow: auto; }
  .dl a { display: grid; grid-template-columns: minmax(0, 1fr) auto; gap: 2px 8px; padding: 8px; border-radius: 6px; text-decoration: none; color: var(--text); }
  .dl a:hover, .dl a[aria-current=true] { background: var(--hover); }
  .dl b { font-weight: 600; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
  .dl small { color: var(--muted); font-size: 13px; grid-column: 1; }
  .dl .wr { font-weight: 600; text-align: right; }
  .dl .lo { opacity: .55; }
  .dl .rng { grid-column: 2; text-align: right; color: var(--muted); font-size: 12px; white-space: nowrap; }
  .dl .grp { display: flex; justify-content: space-between; gap: 8px; padding: 12px 8px 4px; font-size: 13px; font-weight: 600; border-bottom: 1px solid var(--border); }
  .dl .grp span { color: var(--muted); font-weight: 400; }
  #srtnote { margin: 0 0 8px; }
  .field { margin: 0 0 18px; padding: 12px 14px; border: 1px solid var(--border); border-radius: 8px; }
  .field p { margin: 0 0 8px; }
  .field .ci { margin: 4px 0 10px; }
  #view { min-width: 0; }
  .lead { font-size: clamp(22px, 3vw, 32px); margin: 0 0 10px; line-height: 1.15; }
  .intro { color: var(--muted); margin: 0 0 16px; }
  .kpi { display: grid; grid-template-columns: repeat(auto-fit, minmax(150px, 1fr)); gap: 1px; background: var(--border); border: 1px solid var(--border); border-radius: 8px; overflow: hidden; margin: 0 0 18px; }
  .kpi div { background: var(--card); padding: 12px 14px; }
  .kpi .num { font-size: 26px; font-weight: 600; display: block; line-height: 1.1; }
  .kpi small { display: block; color: var(--muted); font-size: 13px; margin-top: 4px; }
  #sc { width: 100%; height: 420px; display: block; }
  @media (max-width: 600px) { #sc { height: 340px; } }
  #sc text { font: 12px system-ui, sans-serif; fill: var(--muted); }
  #sc .lab { fill: var(--text); font-weight: 500; cursor: pointer; }
  #sc.hot { cursor: pointer; }
  .chart { position: relative; }
  .tip { position: absolute; z-index: 2; pointer-events: none; max-width: 300px; padding: 8px 12px; background: var(--card); border: 1px solid var(--border); border-radius: 8px; box-shadow: 0 6px 18px rgba(0, 0, 0, .45); font-size: 14px; line-height: 1.4; }
  .tip b { display: block; font-size: 15px; margin-bottom: 2px; }
  .tip span { display: block; color: var(--muted); }
  .key { display: flex; flex-wrap: wrap; gap: 14px; font-size: 13px; color: var(--muted); margin-top: 6px; }
  .key i { display: inline-block; width: 10px; height: 10px; border-radius: 50%; margin-right: 6px; vertical-align: -1px; }
  .scroll { overflow-x: auto; }
  table { border-collapse: collapse; width: 100%; font-size: 14px; }
  th, td { text-align: left; padding: 7px 9px; border-bottom: 1px solid var(--border); vertical-align: middle; }
  th { font-size: 13px; color: var(--muted); font-weight: 500; }
  td.n, th.n { text-align: right; font-variant-numeric: tabular-nums; white-space: nowrap; }
  tr:hover td { background: var(--hover); }
  .ci { position: relative; height: 14px; min-width: 120px; background: linear-gradient(90deg, transparent calc(50% - 1px), var(--border) calc(50% - 1px), var(--border) calc(50% + 1px), transparent calc(50% + 1px)); }
  .ci s { position: absolute; top: 5px; height: 4px; border-radius: 2px; text-decoration: none; }
  .ci u { position: absolute; top: 2px; width: 10px; height: 10px; border-radius: 50%; margin-left: -5px; }
  .up { color: var(--accent); } .down { color: var(--error); } .even { color: var(--muted); }
  .verdict { font-size: 17px; margin: 0 0 18px; }
  h2.sec { font-size: 19px; margin: 26px 0 10px; }
  details.fold > summary { list-style: none; cursor: pointer; display: flex; align-items: center; gap: 8px; margin: 26px 0 10px; width: fit-content; }
  details.fold > summary::-webkit-details-marker { display: none; }
  details.fold > summary::before { content: "\25B8"; color: var(--muted); font-size: 15px; transition: transform .15s; }
  details.fold[open] > summary::before { transform: rotate(90deg); }
  details.fold > summary h2.sec { margin: 0; }
  details.fold > summary:hover h2.sec { color: var(--accent); }
  .res li { margin: 0 0 6px; }
  .cols { display: grid; grid-template-columns: repeat(auto-fit, minmax(230px, 1fr)); gap: 4px 30px; }
  .cols h3 { font-size: 15px; margin: 0 0 6px; }
  .cols ul { list-style: none; padding: 0; margin: 0; }
  .cols li { display: flex; gap: 10px; padding: 3px 0; border-bottom: 1px dotted var(--border); }
  .cols li b { min-width: 1.6em; text-align: right; font-variant-numeric: tabular-nums; }
  small.muted { color: var(--muted); font-size: 12px; }
  .deck-actions { display: flex; flex-wrap: wrap; gap: 8px; margin: 2px 0 14px; }
  .deck { columns: 2 300px; column-gap: 44px; margin-top: 6px; }
  .deck section { break-inside: avoid; margin: 0 0 16px; }
  .deck h3 { font-size: 17px; margin: 0 0 10px; break-after: avoid; }
  .deck h4 { font-size: 15px; margin: 0 0 4px; }
  .deck h4 span { color: var(--muted); font-weight: 400; }
  .deck ul { list-style: none; padding: 0; margin: 0; }
  .deck li { display: grid; grid-template-columns: 1.7em minmax(0, 1fr) auto; gap: 10px; align-items: center; padding: 2px 0 2px 6px; max-width: 440px; }
  .deck li b { text-align: right; font-weight: 500; font-variant-numeric: tabular-nums; }
  .deck .nm { color: var(--accent); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; cursor: default; }
  .cardimg { position: fixed; z-index: 50; width: 250px; height: 348px; border-radius: 12px; pointer-events: none;
             background: var(--card); box-shadow: 0 8px 28px rgba(0, 0, 0, .55); }
  .deck .cost { white-space: nowrap; line-height: 0; }
  .ms { width: 16px; height: 16px; margin-left: 2px; vertical-align: middle; }
  .ms-sep { color: var(--muted); margin: 0 2px 0 4px; font-size: 12px; vertical-align: middle; }
  .deck .total { font-weight: 600; font-size: 16px; margin: 4px 0 0; break-inside: avoid; }
  .small { font-size: 13px; color: var(--muted); }
  .empty-state { color: var(--muted); }
  footer.panel { display: grid; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); gap: 16px 36px; font-size: 14px; color: var(--muted); margin-top: 16px; }
  footer h3 { font-size: 15px; color: var(--text); margin: 0 0 6px; }
  footer p { margin: 0 0 8px; }
</style>
</head>
<body>
<!--NAV-->
<main>
  <h1>MTGO Challenge Metagame</h1>

  <section class="panel">
    <div class="controls">
      <div>
        <label for="format">Format</label>
        <select id="format"></select>
      </div>
      <div>
        <span class="lbl">Period</span>
        <div class="seg" id="per">
          <button data-v="30">30 days</button><button data-v="60">60 days</button><button data-v="90">90 days</button>
        </div>
      </div>
      <div>
        <span class="lbl">Rounds</span>
        <div class="seg" id="t8"><button data-v="all">With Top 8</button><button data-v="swiss">Swiss only</button><button data-v="top8">Top 8 only</button></div>
      </div>
      <div>
        <label for="min">Minimum sample</label>
        <select id="min">
          <option value="10">10+ matches</option><option value="20">20+ matches</option><option value="50">50+ matches</option><option value="100">100+ matches</option>
        </select>
      </div>
    </div>
    <div class="dlbar">
      <span id="coverage">Loading…</span>
      <button id="download" class="hidden"></button>
      <button id="check" class="secondary hidden">Check for new data</button>
      <button id="stop" class="secondary hidden">Stop</button>
    </div>
    <div id="progress-box" class="hidden">
      <progress id="bar" value="0" max="1"></progress><span id="ptext"></span>
      <ol id="plog"></ol>
    </div>
  </section>

  <div class="mg">
    <aside class="panel">
      <label class="hidden" for="q">Search decks</label>
      <input id="q" type="search" placeholder="Search decks" autocomplete="off">
      <div class="sort" id="srt"><button data-v="share">Most played</button><button data-v="wr">Win rate</button><button data-v="field">Vs. field</button></div>
      <p class="small hidden" id="srtnote">Expected match win rate at a Challenge of the top 40 decks, each as common as its share of decklists. Under each number, its 95% interval.</p>
      <ul class="dl" id="list"></ul>
    </aside>
    <section id="view" class="panel"><p class="empty-state">Loading…</p></section>
  </div>

  <footer class="panel">
    <div>
      <h3>How the numbers are calculated</h3>
      <p>Every Challenge match counts once. Mirrors (the same archetype on both sides) and byes are excluded. Matches against players without a published decklist are excluded too, because there is no way to tell whether they were mirrors: MTGO only publishes the Top 32 decklists.</p>
      <p>Intervals are 95% (Wilson method). Blue: the whole interval is above 50%. Red: the whole interval is below 50%. Gray: it could be 50%.</p>
      <p>Vs. field: the expected match win rate at a Challenge where the opponents are the top 40 decks, each as often as its share of decklists. Each matchup gets 10 extra matches at 50% (a Beta posterior), so matchups with few matches count close to even; the mirror counts as 50%. The interval adds up the variance of every matchup. Method from <a href="https://fmssn.github.io/Pauper-Research/#methods" target="_blank" rel="noopener">Pauper Meta Lab</a>.</p>
      <p>Game 1 vs. games 2 and 3: game win rate before and after sideboarding, from the order of each match's games. Drawn games are left out. Game 3 is only played when games 1 and 2 split, so it is not a random sample of post-board games. The change has a 95% interval for the difference of two proportions. MTGO does not publish which cards were sideboarded in or out.</p>
    </div>
    <div>
      <h3>Where the data comes from</h3>
      <p>Round-by-round matches and decklists: the <a href="https://api.videreproject.com" target="_blank" rel="noopener">Videre Project public API</a>, which reads results straight from the MTGO client. Archetype names: Videre's <code>deck_name</code> field. Card types and mana costs: <a href="https://scryfall.com" target="_blank" rel="noopener">Scryfall</a>. <span id="kept">Downloads are kept in the program's <code>data</code> folder.</span></p>
    </div>
    <div>
      <h3>Disclaimer</h3>
      <p>Unofficial Fan Content permitted under the Fan Content Policy. Not approved/endorsed by Wizards. Portions of the materials used are property of Wizards of the Coast. ©Wizards of the Coast LLC.</p>
    </div>
  </footer>
</main>

<script>
{
const $ = (s) => document.querySelector(s);
const esc = (v) => String(v ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const pct = (x, d = 1) => (100 * x).toFixed(d) + '%';
const slug = (s) => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '');
// Every view has its own address, to send to someone: #pauper is the Pauper overview,
// #pauper/ruby-storm a deck of it.
let FORMATS = [];
const overviewHref = () => `#${slug(S.format)}`;
const deckHref = (s) => `${overviewHref()}/${s}`;
function hashDeck() {
  const m = decodeURIComponent(location.hash.slice(1)).match(/^([a-z0-9-]+)(?:\/([a-z0-9-]+))?$/);
  const format = m && FORMATS.find((f) => slug(f) === m[1]);
  return format ? { format, deck: m[2] || '' } : { format: null, deck: '' };
}
// The format named in the address, when it is not the one shown: show it.
function formatFromHash() {
  const f = hashDeck().format;
  if (!f || f === S.format) return false;
  S.format = f; savePref('format', f); $('#format').value = f;
  return true;
}
// Dates are always shown as year-month-day: "2025-12-25".
const fmtDate = (iso) => String(iso).slice(0, 10);
// The website (GitHub Pages) has no program behind it: it reads files remade every day.
const STATIC = false;

function wilson(w, n) {
  if (!n) return [0, 1];
  const z = 1.96, p = w / n, z2 = z * z;
  const c = (p + z2 / (2 * n)) / (1 + z2 / n);
  const h = (z * Math.sqrt((p * (1 - p)) / n + z2 / (4 * n * n))) / (1 + z2 / n);
  return [Math.max(0, c - h), Math.min(1, c + h)];
}
const cls = (lo, hi) => (lo > 0.5 ? 'up' : hi < 0.5 ? 'down' : 'even');
// "49.8–57%": whole percents, unless rounding would put a bound on the wrong side of 50%.
const bound = (x) => { const r = Math.round(100 * x); return (x < 0.5 && r >= 50) || (x > 0.5 && r <= 50) ? (100 * x).toFixed(1) : String(r); };
const range = (lo, hi) => `${bound(lo)}–${bound(hi)}%`;

// ---- vs. field (method from Pauper Meta Lab) -----------------------------------
// Expected match win rate against the top FIELD_SIZE decks, each weighted by its
// share of decklists. Each matchup is a Beta posterior with PRIOR extra matches at
// 50%; the mirror counts as 50% with no variance.
const FIELD_SIZE = 40, PRIOR = 10, Z = 1.959964;
function vsField(o, field) {
  const opp = field.includes(o) ? field : field.concat(o);
  const total = opp.reduce((s, b) => s + b.share, 0);
  if (!total) return null;
  let e = 0, v = 0, real = 0, others = 0, cost = null;
  for (const b of opp) {
    const s = b.share / total;
    if (b === o) { e += s * 0.5; continue; }
    const r = o.vs.get(b.i) || { w: 0, l: 0 }, n = r.w + r.l;
    const al = r.w + PRIOR / 2, be = n - r.w + PRIOR / 2, p = al / (al + be);
    e += s * p;
    v += s * s * (al * be) / ((al + be) ** 2 * (al + be + 1));
    real += s * n / (n + PRIOR); others += s;
    const lost = s * (0.5 - p); // expected match wins lost to this deck
    if (lost > 0 && (!cost || lost > cost.lost)) cost = { b, lost, wr: r.w / n, n };
  }
  const h = Z * Math.sqrt(v);
  return { e, lo: Math.max(0, e - h), hi: Math.min(1, e + h), real: others ? real / others : 0, cost };
}
const fieldName = () => (C.field.length < FIELD_SIZE ? `all ${C.field.length} decks` : `the top ${FIELD_SIZE} decks`);

const COLORS = { up: 'var(--accent)', down: 'var(--error)', even: 'var(--muted)' };

const readPref = (k, def) => { try { return localStorage.getItem('metagame.' + k) ?? def; } catch { return def; } };
const savePref = (k, v) => { try { localStorage.setItem('metagame.' + k, v); } catch {} };
const PERIODS = [...document.querySelectorAll('#per button')].map((b) => +b.dataset.v);
const savedDays = +readPref('days', 30);
const ROUNDS = ['all', 'swiss', 'top8'];
const savedRounds = readPref('rounds', readPref('top8', '1') === '1' ? 'all' : 'swiss'); // 'top8' was the older on/off setting
const S = { format: readPref('format', 'Pauper'), days: PERIODS.includes(savedDays) ? savedDays : 30,
            rounds: ROUNDS.includes(savedRounds) ? savedRounds : 'all',
            min: +readPref('min', 100), sort: readPref('sort', 'share'), q: '' };

let D = null;      // data of the selected format and period, from /api/metagame/data
let C = null;      // totals computed from D
const decklists = new Map();

// ---- totals ------------------------------------------------------------------
function compute() {
  const nA = D.archetypes.length;
  const arch = Array.from({ length: nA }, (_, i) => ({ i, name: D.archetypes[i], slug: slug(D.archetypes[i]), decks: 0, w: 0, l: 0, gw: 0, gl: 0, vs: new Map(), mir: 0, ...noGames() }));
  let total = 0, known = 0, mirrors = 0, unknown = 0, noOrder = 0;
  for (const [e, r, a, b, res, ga, gb, games] of D.matches) {
    const playoff = r > D.events[e][4]; // rounds after the Swiss are the Top 8
    if ((S.rounds === 'swiss' && playoff) || (S.rounds === 'top8' && !playoff)) continue;
    total++;
    if (a < 0 || b < 0) { unknown++; continue; }
    if (a === b) { mirrors++; arch[a].mir++; continue; }
    if (res === 2) continue;
    known++;
    const [wa, wb] = res === 1 ? [1, 0] : [0, 1];
    if (games == null) noOrder++;
    const flipped = games && [...games].map((g) => FLIP[g]).join('');
    for (const [x, y, w, gx, gy, seq] of [[a, b, wa, ga, gb, games], [b, a, wb, gb, ga, flipped]]) {
      const o = arch[x];
      o.w += w; o.l += 1 - w; o.gw += gx; o.gl += gy;
      const v = o.vs.get(y) || { w: 0, l: 0, ...noGames() };
      v.w += w; v.l += 1 - w; o.vs.set(y, v);
      if (seq) { addGames(o, seq); addGames(v, seq); }
    }
  }
  // Top 8 only: the share of decklists is among the decks that made the Top 8.
  const decks = S.rounds === 'top8' ? D.decks.filter((d) => d[5]) : D.decks;
  for (const d of decks) arch[d[1]].decks++;
  const nDecks = decks.length;
  for (const o of arch) {
    o.n = o.w + o.l; o.wr = o.n ? o.w / o.n : 0;
    [o.lo, o.hi] = wilson(o.w, o.n);
    o.share = nDecks ? o.decks / nDecks : 0;
    o.gwr = o.gw + o.gl ? o.gw / (o.gw + o.gl) : 0;
  }
  const field = arch.filter((o) => o.decks > 0).sort((a, b) => b.decks - a.decks).slice(0, FIELD_SIZE);
  for (const o of arch) o.field = o.n ? vsField(o, field) : null;
  C = { arch, field, total, known, mirrors, unknown, noOrder, nDecks, nEvents: D.events.length };
}

// ---- game 1 vs. games 2 and 3 (after sideboarding) -------------------------------
// Each match keeps its games in order for player A ("LWL"); drawn games are left out.
const FLIP = { W: 'L', L: 'W', D: 'D' };
const noGames = () => ({ g1w: 0, g1n: 0, pbw: 0, pbn: 0 });
function addGames(t, seq) {
  if (seq[0] !== 'D') { t.g1n++; if (seq[0] === 'W') t.g1w++; }
  for (const g of seq.slice(1)) if (g !== 'D') { t.pbn++; if (g === 'W') t.pbw++; }
}
// Post-board minus game 1, with a 95% interval for the difference of two proportions.
function sideboardChange(t) {
  if (!t.g1n || !t.pbn) return null;
  const a = t.g1w / t.g1n, b = t.pbw / t.pbn;
  const se = Math.sqrt((a * (1 - a)) / t.g1n + (b * (1 - b)) / t.pbn);
  return { g1: a, pb: b, d: b - a, lo: b - a - Z * se, hi: b - a + Z * se };
}
// Percentage points with a sign: "+6", "−3", "0".
const pts = (x) => { const r = Math.round(100 * x); return `${r > 0 ? '+' : r < 0 ? '−' : ''}${Math.abs(r)}`; };
function gameCell(w, n) {
  return n ? `${pct(w / n, 0)} <small class="muted">${n}</small>` : '<small class="muted">–</small>';
}

// ---- side list ---------------------------------------------------------------
function sideList() {
  const q = S.q.trim().toLowerCase();
  const rows = C ? C.arch.filter((o) => o.decks > 0 && (!q || o.name.toLowerCase().includes(q))) : [];
  const current = hashDeck().deck;
  const byField = S.sort === 'field';
  const row = (o) => {
    const f = o.field, ok = o.n >= S.min;
    const val = byField ? (f ? pct(f.e, 0) : '–') : (o.n ? pct(o.wr, 0) : '–');
    const c = !ok ? 'even' : byField ? (f ? cls(f.lo, f.hi) : 'even') : cls(o.lo, o.hi);
    return `<li><a href="${deckHref(o.slug)}" ${o.slug === current ? 'aria-current="true"' : ''} class="${ok ? '' : 'lo'}">
    <b>${esc(o.name)}</b><span class="wr ${c}">${val}</span>
    <small>${pct(o.share)} of decklists · ${o.n} matches</small>${byField && f ? `<span class="rng">${range(f.lo, f.hi)}</span>` : ''}</a></li>`;
  };
  let html;
  if (byField) {
    const ok = rows.filter((o) => o.n >= S.min && o.field).sort((a, b) => b.field.e - a.field.e);
    const few = rows.filter((o) => !(o.n >= S.min && o.field)).sort((a, b) => (b.field?.e ?? 0) - (a.field?.e ?? 0) || b.decks - a.decks);
    const groups = [
      ['Favored against the field', 'up', ok.filter((o) => cls(o.field.lo, o.field.hi) === 'up')],
      ['Could be even', 'even', ok.filter((o) => cls(o.field.lo, o.field.hi) === 'even')],
      ['Behind against the field', 'down', ok.filter((o) => cls(o.field.lo, o.field.hi) === 'down')],
      [`Fewer than ${S.min} matches`, 'even', few],
    ];
    html = groups.filter((g) => g[2].length).map(([title, c, list]) =>
      `<li class="grp ${c}">${title}<span>${list.length} deck${list.length === 1 ? '' : 's'}</span></li>` + list.map(row).join('')).join('');
  } else {
    rows.sort(S.sort === 'wr' ? (a, b) => (b.n >= S.min) - (a.n >= S.min) || b.wr - a.wr : (a, b) => b.decks - a.decks);
    html = rows.map(row).join('');
  }
  $('#list').innerHTML = html || '<li class="small">No decks.</li>';
  $('#srtnote').classList.toggle('hidden', !byField);
  if (C) $('#srtnote').textContent = `Expected match win rate at a Challenge of ${fieldName()}, each as common as its share of decklists. Under each number, its 95% interval.`;
  document.querySelectorAll('#srt button').forEach((b) => b.setAttribute('aria-pressed', b.dataset.v === S.sort));
}

function ciBar(o) {
  const L = 0.2, R = 0.8, x = (v) => (100 * (Math.min(R, Math.max(L, v)) - L)) / (R - L);
  const c = COLORS[cls(o.lo, o.hi)];
  return `<div class="ci" title="${pct(o.lo)} to ${pct(o.hi)}"><s style="left:${x(o.lo)}%;width:${x(o.hi) - x(o.lo)}%;background:${c}"></s><u style="left:${x(o.wr)}%;background:${c}"></u></div>`;
}

// ---- overview ----------------------------------------------------------------
function overview() {
  const el = C.arch.filter((o) => o.n >= S.min).sort((a, b) => b.decks - a.decks);
  const leader = [...el].sort((a, b) => b.lo - a.lo)[0];
  const mostPlayed = el[0];
  const coverage = C.total ? C.known / C.total : 0;
  let headline = 'Not enough data for this period';
  if (leader && mostPlayed) {
    headline = leader === mostPlayed
      ? `${mostPlayed.name} is both the most played and the strongest deck`
      : `${leader.name} leads in win rate; ${mostPlayed.name}, the most played deck, wins ${pct(mostPlayed.wr, 0)}`;
  }
  $('#view').innerHTML = `
    <h2 class="lead">${esc(headline)}</h2>
    <p class="intro">${esc(D.format)} Challenges from ${fmtDate(D.window.from)} to ${fmtDate(D.window.to)}${{ all: ', including the Top 8', swiss: ', Swiss rounds only', top8: ', Top 8 rounds only (shares among the Top 8 decklists)' }[S.rounds]}. Match win rate excluding mirrors, for decks with ${S.min}+ matches.</p>
    <div class="kpi">
      <div><span class="num">${C.nEvents}</span><small>Challenges</small></div>
      <div><span class="num">${C.known.toLocaleString('en-US')}</span><small>matches analyzed</small></div>
      <div><span class="num">${pct(coverage, 0)}</span><small>of matches with both decks known</small></div>
      <div><span class="num">${C.mirrors.toLocaleString('en-US')}</span><small>mirrors excluded</small></div>
    </div>
    <h2 class="sec">Meta share × win rate</h2>
    <p class="small">Each dot is an archetype with ${S.min}+ matches. The vertical line is the 95% interval. Point at a dot for its numbers; click it or its name to open the deck.</p>
    <div class="chart"><svg id="sc" role="img" aria-label="Chart of meta share against win rate"></svg><div id="tip" class="tip hidden" role="tooltip"></div></div>
    <div class="key"><span><i style="background:var(--accent)"></i>Clearly above 50%</span><span><i style="background:var(--error)"></i>Clearly below 50%</span><span><i style="background:var(--muted)"></i>Could be 50%</span></div>
    <h2 class="sec">All decks</h2>
    <div class="scroll"><table><thead><tr><th>Deck</th><th class="n">Share</th><th class="n">Matches</th><th class="n">W-L</th><th class="n">Win rate</th><th style="width:30%">95% interval</th><th class="n" title="Expected match win rate against ${fieldName()}">Vs. field</th></tr></thead>
    <tbody>${el.map((o) => `<tr><td><a href="${deckHref(o.slug)}">${esc(o.name)}</a></td><td class="n">${pct(o.share)}</td><td class="n">${o.n}</td><td class="n">${o.w}-${o.l}</td><td class="n ${cls(o.lo, o.hi)}"><b>${pct(o.wr)}</b></td><td>${ciBar(o)}</td><td class="n ${cls(o.field.lo, o.field.hi)}" title="95% interval ${range(o.field.lo, o.field.hi)}">${pct(o.field.e)}</td></tr>`).join('') || `<tr><td colspan="7" class="small">No deck reached ${S.min} matches. Try a lower minimum sample or a longer period.</td></tr>`}</tbody></table></div>
    <p class="small">${C.unknown.toLocaleString('en-US')} matches were left out because at least one player had no published decklist.</p>`;
  draw(el);
}

let points = [];
function draw(el) {
  points = el;
  dots = [];
  const svg = $('#sc');
  if (!svg || !el.length) return;
  const W = svg.clientWidth || 600, H = svg.clientHeight || 420, m = { l: 44, r: 16, t: 12, b: 46 };
  const xs = el.map((o) => o.share).filter((v) => v > 0);
  // The axis starts below the smallest share, however small (a long period has rare decks).
  const x0 = Math.log(Math.min(...xs, 0.01) * 0.8), x1 = Math.log(Math.max(...xs, 0.05) * 1.25);
  const ys = el.flatMap((o) => [o.lo, o.hi]);
  const y0 = Math.min(0.35, Math.floor(Math.min(...ys, 0.45) * 20) / 20), y1 = Math.max(0.65, Math.ceil(Math.max(...ys, 0.55) * 20) / 20);
  const X = (v) => m.l + ((Math.log(Math.max(v, 1e-4)) - x0) / (x1 - x0)) * (W - m.l - m.r);
  const Y = (v) => m.t + ((y1 - v) / (y1 - y0)) * (H - m.t - m.b);
  let g = '';
  for (let y = y0; y <= y1 + 1e-9; y += 0.05) g += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y(y)}" y2="${Y(y)}" stroke="var(--border)" ${Math.abs(y - 0.5) < 1e-9 ? 'stroke-width="2"' : ''}/><text x="${m.l - 6}" y="${Y(y) + 4}" text-anchor="end">${Math.round(y * 100)}%</text>`;
  for (const t of [0.001, 0.002, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5]) if (Math.log(t) >= x0 && Math.log(t) <= x1) g += `<text x="${X(t)}" y="${H - 26}" text-anchor="middle">${String(t * 100)}%</text>`;
  g += `<text x="${W - m.r}" y="${H - 4}" text-anchor="end">share of decklists (log scale)</text>`;
  const ord = [...el].sort((a, b) => b.decks - a.decks);
  const nLabels = W < 560 ? 5 : 12;
  const labeled = new Set(ord.slice(0, nLabels).concat(W < 560 ? [] : el.filter((o) => o.lo > 0.5 || o.hi < 0.5)).map((o) => o.i));
  const boxes = [];
  for (const o of el) {
    const c = COLORS[cls(o.lo, o.hi)], cx = X(o.share), cy = Y(o.wr);
    g += `<line id="wl${dots.length}" x1="${cx}" x2="${cx}" y1="${Y(o.lo)}" y2="${Y(o.hi)}" stroke="${c}" stroke-opacity=".5" stroke-width="2"/><circle cx="${cx}" cy="${cy}" r="5" fill="${c}"/>`;
    dots.push({ o, x: cx, y: cy, top: Y(o.hi), bottom: Y(o.lo), k: dots.length });
  }
  // Labels go right of the dot, else left, a line up or down if needed; one that would
  // overlap another label is left out (pointing at the dot still shows the name).
  for (const o of ord) {
    if (!labeled.has(o.i)) continue;
    const cx = X(o.share), cy = Y(o.wr), w = o.name.length * 6.6 + 4;
    const free = (bx, ly) => bx >= m.l && bx + w <= W - m.r && ly - 10 >= m.t && ly <= H - m.b
      && !boxes.some((b) => bx < b[0] + b[2] && bx + w > b[0] && Math.abs(ly - b[1]) < 16);
    let spot = null;
    for (const dy of [4, -10, 18, -24, 32]) {
      for (const [lx, anchor, bx] of [[cx + 8, 'start', cx + 8], [cx - 8, 'end', cx - 8 - w]]) {
        if (!spot && free(bx, cy + dy)) spot = { lx, ly: cy + dy, anchor, bx };
      }
    }
    if (!spot) continue;
    boxes.push([spot.bx, spot.ly, w]);
    g += `<a href="${deckHref(o.slug)}"><text class="lab" x="${spot.lx}" y="${spot.ly}" text-anchor="${spot.anchor}">${esc(o.name)}</text></a>`;
  }
  g += '<circle id="hl" r="8" fill="none" stroke="var(--text)" stroke-width="2" visibility="hidden"/>';
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.innerHTML = g;
  hideTip();
  if (!svg.dataset.bound) {
    svg.dataset.bound = '1';
    svg.addEventListener('pointermove', (ev) => { const d = nearestDot(ev); d ? showTip(d) : hideTip(); });
    svg.addEventListener('pointerleave', hideTip);
    svg.addEventListener('click', (ev) => { if (ev.target.closest('a')) return; const d = nearestDot(ev); if (d) location.hash = deckHref(d.o.slug); });
  }
}

// ---- chart tooltip: point at a dot or its interval line for its numbers, click to open the deck ----
let dots = [], hotLine = null;
function nearestDot(ev) {
  const svg = $('#sc'), r = svg.getBoundingClientRect(), vb = svg.viewBox.baseVal;
  const sx = vb.width / r.width, sy = vb.height / r.height;
  const mx = (ev.clientX - r.left) * sx, my = (ev.clientY - r.top) * sy;
  let best = null, bestD = Infinity;
  for (const d of dots) {
    // Within 14 screen pixels of the dot, or 6 pixels to the side of the interval line.
    const toDot = Math.hypot((d.x - mx) / sx, (d.y - my) / sy);
    const toLine = my >= d.top && my <= d.bottom ? Math.abs(d.x - mx) / sx : Infinity;
    // Lines of decks with the same share overlap: then the dot nearest the pointer wins.
    const onDot = toDot < 14 ? toDot : Infinity, onLine = toLine <= 6 ? toLine + toDot * 1e-3 : Infinity;
    const dist = Math.min(onDot, onLine);
    if (dist < bestD) { best = d; bestD = dist; best.tipY = onDot <= onLine ? d.y : my; }
  }
  return best;
}
function showTip(d) {
  const svg = $('#sc'), tip = $('#tip'), hl = $('#hl'), o = d.o, f = o.field;
  hl.setAttribute('cx', d.x); hl.setAttribute('cy', d.y); hl.setAttribute('visibility', 'visible');
  if (hotLine) hotLine.setAttribute('stroke-opacity', '.5');
  hotLine = $('#wl' + d.k);
  if (hotLine) hotLine.setAttribute('stroke-opacity', '1');
  svg.classList.add('hot');
  const verdict = { up: 'clearly above 50%', down: 'clearly below 50%', even: 'could be 50%' }[cls(o.lo, o.hi)];
  tip.innerHTML = `<b>${esc(o.name)}</b>${pct(o.wr, 0)} win rate (${range(o.lo, o.hi)}), ${verdict}`
    + `<span>${pct(o.share)} of decklists, ${o.n.toLocaleString('en-US')} matches</span>`
    + (f ? `<span>Vs. field ${pct(f.e, 0)} (${range(f.lo, f.hi)})</span>` : '');
  tip.classList.remove('hidden');
  // Place it above and to the right of the pointed spot, flipped when it would leave the chart.
  const r = svg.getBoundingClientRect(), vb = svg.viewBox.baseVal;
  const px = d.x * r.width / vb.width, py = (d.tipY ?? d.y) * r.height / vb.height;
  const w = tip.offsetWidth, h = tip.offsetHeight;
  let left = px + 14, top = py - h - 10;
  if (left + w > r.width) left = Math.max(0, px - 14 - w);
  if (top < 0) top = py + 14;
  tip.style.left = left + 'px'; tip.style.top = top + 'px';
}
function hideTip() {
  $('#tip')?.classList.add('hidden');
  $('#hl')?.setAttribute('visibility', 'hidden');
  if (hotLine) { hotLine.setAttribute('stroke-opacity', '.5'); hotLine = null; }
  $('#sc')?.classList.remove('hot');
}
const resizeObserver = new ResizeObserver(() => points.length && $('#sc') && draw(points));

// ---- deck page ---------------------------------------------------------------
function deckPage(s) {
  const o = C.arch.find((a) => a.slug === s);
  if (!o) { $('#view').innerHTML = '<p>This deck has no data in the selected format and period. <a href="${overviewHref()}">Back to the overview</a>.</p>'; return; }
  const vs = [...o.vs.entries()].map(([j, v]) => { const n = v.w + v.l, [lo, hi] = wilson(v.w, n); return { ...v, name: C.arch[j].name, slug: C.arch[j].slug, n, wr: v.w / n, lo, hi }; }).sort((a, b) => b.n - a.n || b.wr - a.wr);
  const ahead = vs.filter((v) => v.lo > 0.5), behind = vs.filter((v) => v.hi < 0.5);
  const worst = vs.filter((v) => v.n >= 8).sort((a, b) => a.wr - b.wr)[0];
  const lowSample = o.n < S.min;
  const verdictText = !o.n ? 'No matches against known decks in this period.'
    : `${o.lo > 0.5 ? 'Clearly above 50%' : o.hi < 0.5 ? 'Clearly below 50%' : 'Could be 50%'}: ${pct(o.wr)} over ${o.n} matches, with an interval of ${pct(o.lo)} to ${pct(o.hi)}.`
      + (lowSample ? ` The sample is below the ${S.min}-match minimum, so read it with care.` : '')
      + (ahead.length || behind.length ? ` Clearly ahead against ${ahead.length} deck${ahead.length === 1 ? '' : 's'} and clearly behind against ${behind.length}.` : '')
      + (worst ? ` Worst matchup with 8+ matches: ${worst.name} (${pct(worst.wr, 0)} over ${worst.n}).` : '');
  const f = o.field;
  let fieldHtml = '';
  if (f) {
    const c = cls(f.lo, f.hi);
    const head = c === 'up' ? 'Favored against the field.' : c === 'down' ? 'Behind against the field.'
      : f.e >= 0.5 ? 'Leans favored against the field, could be even.' : 'Leans behind against the field, could be even.';
    const k = f.cost;
    fieldHtml = `<div class="field">
      <p><b class="${c}">${head}</b> Expected match win rate <b>${pct(f.e, 0)}</b>, 95% interval ${range(f.lo, f.hi)}, against ${fieldName()}, each weighted by its share of decklists, the mirror included.${f.real < 0.5 ? ' Less than half of this field has real matches behind it, so the estimate leans towards 50%.' : ''}</p>
      ${ciBar({ wr: f.e, lo: f.lo, hi: f.hi })}
      ${k ? `<p class="small">Costliest matchup: <a href="${deckHref(k.b.slug)}">${esc(k.b.name)}</a> (${pct(k.b.share)} of decklists, ${pct(k.wr, 0)} in ${k.n} match${k.n === 1 ? '' : 'es'}).</p>` : ''}
      <p class="small">Matchups with few matches count close to even: each gets 10 extra matches at 50%.</p>
    </div>`;
  }
  const sb = sideboardChange(o);
  let sbHtml = '';
  if (o.g1n) {
    const [g1lo, g1hi] = wilson(o.g1w, o.g1n), [pblo, pbhi] = wilson(o.pbw, o.pbn);
    const head = !sb ? 'No games after sideboarding in this period.'
      : sb.lo > 0 ? 'Better after sideboarding.' : sb.hi < 0 ? 'Worse after sideboarding.' : 'No clear change after sideboarding.';
    sbHtml = `<div class="field">
      <p><b class="${sb ? cls(0.5 + sb.lo, 0.5 + sb.hi) : 'even'}">${head}</b>
        Game 1: <b>${pct(o.g1w / o.g1n, 0)}</b> (${range(g1lo, g1hi)}, ${o.g1n} games).
        ${o.pbn ? `Games 2 and 3: <b>${pct(o.pbw / o.pbn, 0)}</b> (${range(pblo, pbhi)}, ${o.pbn} games).` : ''}
        ${sb ? `Change: <b>${pts(sb.d)} points</b>, 95% interval ${pts(sb.lo)} to ${pts(sb.hi)}.` : ''}</p>
      <p class="small">Non-mirror games against known decks, draws left out. Game 3 is only played when games 1 and 2 split.${C.noOrder ? ` ${C.noOrder} match${C.noOrder === 1 ? '' : 'es'} in this period ${C.noOrder === 1 ? 'was' : 'were'} saved before the order of the games was kept and ${C.noOrder === 1 ? 'is' : 'are'} not counted here: "Check for new data" adds ${C.noOrder === 1 ? 'it' : 'them'}.` : ''}</p>
    </div>`;
  } else if (o.n && C.noOrder) {
    sbHtml = `<p class="small">Game 1 vs. games 2 and 3: the matches of this period were saved before the order of the games was kept. "Check for new data" adds it.</p>`;
  }
  const mine = D.decks.filter((d) => d[1] === o.i);
  const finishes = [...mine].sort((a, b) => b[5] - a[5] || (b[3] - b[4]) - (a[3] - a[4]) || b[0] - a[0]).slice(0, 8);
  // Sample decklist: the best run in the period (most recent on a tie).
  const best = [...mine].sort((a, b) => (b[3] - b[4] + b[5] * 0.5) - (a[3] - a[4] + a[5] * 0.5) || b[0] - a[0])[0];
  $('#view').innerHTML = `
    <p class="small"><a href="${overviewHref()}">Overview</a> / ${esc(o.name)}</p>
    <h2 class="lead">${esc(o.name)}</h2>
    <div class="kpi">
      <div><span class="num ${lowSample ? 'even' : cls(o.lo, o.hi)}">${o.n ? pct(o.wr) : '–'}</span><small>non-mirror win rate</small></div>
      <div><span class="num">${o.w}-${o.l}</span><small>wins and losses</small></div>
      <div><span class="num">${pct(o.share)}</span><small>of decklists (${o.decks})</small></div>
      <div><span class="num">${o.gw + o.gl ? pct(o.gwr) : '–'}</span><small>game win rate</small></div>
    </div>
    ${fieldHtml}
    ${sbHtml}
    <p class="verdict">${esc(verdictText)}</p>
    ${fold('matchups', 'Matchups', `<div class="scroll"><table><thead><tr><th>Opponent</th><th class="n">Matches</th><th class="n">W-L</th><th class="n">Win rate</th><th>95% interval</th><th class="n" title="Game win rate in game 1, and how many games">Game 1</th><th class="n" title="Game win rate in games 2 and 3, after sideboarding, and how many games">Games 2–3</th></tr></thead>
    <tbody>${vs.map((v) => `<tr><td><a href="${deckHref(v.slug)}">${esc(v.name)}</a></td><td class="n">${v.n}</td><td class="n">${v.w}-${v.l}</td><td class="n ${cls(v.lo, v.hi)}">${pct(v.wr, 0)}</td><td>${ciBar(v)}</td><td class="n">${gameCell(v.g1w, v.g1n)}</td><td class="n">${gameCell(v.pbw, v.pbn)}</td></tr>`).join('') || '<tr><td colspan="7">No matchups in this period.</td></tr>'}</tbody></table></div>
    <p class="small">Mirrors in this period: ${o.mir}. Matchups with few matches have wide intervals: a 3-0 does not mean much.</p>`)}
    ${fold('finishes', 'Best finishes', `<ul class="res">${finishes.map((d) => { const e = D.events[d[0]]; return `<li><b>${esc(d[2])}</b>: ${d[3]}-${d[4]}${d[5] ? ', Top 8' : ''} in the Challenge ${e[2]} on ${fmtDate(e[1])}</li>`; }).join('') || '<li>None in this period.</li>'}</ul>`)}
    ${best ? fold('decklist', 'Sample decklist', '<div id="decklist"></div>') : ''}`;
  if (best) showDecklist(o, best);
}

// A section of the deck page the user can collapse; open or closed is remembered for every deck.
function fold(key, title, body) {
  const open = readPref('open.' + key, '1') === '1';
  return `<details class="fold" data-fold="${key}"${open ? ' open' : ''}><summary><h2 class="sec">${title}</h2></summary>${body}</details>`;
}
document.addEventListener('toggle', (ev) => {
  const f = ev.target.closest?.('details[data-fold]');
  if (f === ev.target) savePref('open.' + f.dataset.fold, f.open ? '1' : '0');
}, true); // "toggle" does not bubble: listen while it goes down

// ---- decklist, grouped by card type like MTGGoldfish ---------------------------------
const GROUP_ORDER = ['Creatures', 'Planeswalkers', 'Battles', 'Sorceries', 'Instants', 'Artifacts', 'Enchantments', 'Lands', 'Other'];
const count = (arr) => arr.reduce((s, c) => s + c[0], 0);
// The picture of a card: from Scryfall on the website, from the program's folder locally.
const cardPic = (c) => (STATIC ? c.img || '' : c.id ? `/card-image/${c.id}.jpg` : '');

// Mana symbols from Scryfall's icons: {W/U} is WU.svg, {2/W} 2W.svg, {G/P} GP.svg.
function manaHtml(cost) {
  if (!cost) return '';
  return cost.split(' // ').map((part) => (part.match(/\{[^}]+\}/g) || []).map((s) =>
    `<img class="ms" src="https://svgs.scryfall.io/card-symbols/${encodeURIComponent(s.slice(1, -1).replace(/\//g, ''))}.svg" alt="${esc(s)}" title="${esc(s)}">`
  ).join('')).join('<span class="ms-sep">//</span>');
}

function groupedDeck(L) {
  const info = (n) => L.cards[n] || { group: 'Other', cost: '', mv: 0 };
  // The same card can come in more than one line: add them up. Then by mana value and name.
  const merge = (arr) => {
    const m = new Map();
    for (const [q, n] of arr) m.set(n, (m.get(n) || 0) + q);
    return [...m].map(([n, q]) => [q, n]).sort((a, b) => info(a[1]).mv - info(b[1]).mv || a[1].localeCompare(b[1]));
  };
  const rows = (arr) => `<ul>${arr.map(([q, n]) => `<li><b>${q}</b><span class="nm"${cardPic(info(n)) ? ` data-img="${esc(cardPic(info(n)))}"` : ''}>${esc(n)}</span><span class="cost">${manaHtml(info(n).cost)}</span></li>`).join('')}</ul>`;
  const main = merge(L.main), side = merge(L.side);
  const groups = GROUP_ORDER.map((g) => [g, main.filter((c) => info(c[1]).group === g)]).filter(([, cs]) => cs.length);
  return `<div class="deck">
    <h3>Maindeck (${count(main)})</h3>
    ${groups.map(([g, cs]) => `<section><h4>${g} <span>(${count(cs)})</span></h4>${rows(cs)}</section>`).join('')}
    ${side.length ? `<section><h3>Sideboard (${count(side)})</h3>${rows(side)}</section>` : ''}
    <p class="total">${count(main) + count(side)} Cards Total</p>
  </div>`;
}

// Pointing at a card name shows its picture beside the pointer, like MTGGoldfish.
const CARD_W = 250, CARD_H = 348;
function cardTip() {
  let img = $('#cardimg');
  if (!img) {
    img = document.createElement('img');
    img.id = 'cardimg';
    img.className = 'cardimg hidden';
    img.alt = '';
    img.addEventListener('error', () => img.classList.add('hidden'));
    document.body.append(img);
  }
  return img;
}
function placeCardTip(img, ev) {
  const gap = 18;
  let x = ev.clientX + gap, y = ev.clientY - CARD_H / 2;
  if (x + CARD_W > innerWidth - 8) x = ev.clientX - gap - CARD_W; // no room on the right: the left
  y = Math.max(8, Math.min(y, innerHeight - CARD_H - 8));
  img.style.left = `${x}px`;
  img.style.top = `${y}px`;
}
document.addEventListener('pointerover', (ev) => {
  const nm = ev.target.closest?.('.deck .nm[data-img]');
  const img = cardTip();
  if (!nm) { img.classList.add('hidden'); return; }
  if (img.getAttribute('src') !== nm.dataset.img) {
    img.style.visibility = 'hidden'; // not the previous card while the new one loads
    img.onload = () => { img.style.visibility = ''; };
    img.src = nm.dataset.img;
  }
  img.classList.remove('hidden');
  placeCardTip(img, ev);
});
document.addEventListener('pointermove', (ev) => {
  const img = $('#cardimg');
  if (img && !img.classList.contains('hidden')) placeCardTip(img, ev);
});
window.addEventListener('scroll', () => $('#cardimg')?.classList.add('hidden'), { passive: true });

// Without card types (Scryfall unreachable): the main deck and sideboard as they come.
function plainDeck(L) {
  const lst = (arr) => `<ul>${arr.map(([q, n]) => `<li><b>${q}</b><span>${esc(n)}</span></li>`).join('')}</ul>`;
  return `<div class="cols"><div><h3>Main (${count(L.main)})</h3>${lst(L.main)}</div><div><h3>Sideboard (${count(L.side)})</h3>${lst(L.side)}</div></div>`;
}

async function showDecklist(o, d) {
  const e = D.events[d[0]];
  const box = $('#decklist');
  const header = `<p class="small">${esc(d[2])}, ${d[3]}-${d[4]} in the Challenge ${e[2]} on ${fmtDate(e[1])} (the archetype's best run in the period).</p>`;
  const key = `${D.format}|${e[0]}|${d[6]}|${d[2]}`;
  if (!decklists.has(key)) {
    box.innerHTML = header + '<p class="small">Loading decklist…</p>';
    try {
      if (STATIC) {
        // The website keeps each archetype's sample decklist in the period's file.
        const L = D.samples && D.samples[`${e[0]}|${d[6] ?? ''}|${d[2]}`];
        decklists.set(key, L ? { ...L, cards: D.cards } : { error: 'this decklist was not saved' });
      } else {
        const params = new URLSearchParams({ format: D.format, event_id: e[0], deck_id: d[6] ?? '', player: d[2] });
        const r = await (await fetch('/api/metagame/decklist?' + params)).json();
        decklists.set(key, r.decklist ? { ...r.decklist, cards: r.cards } : { error: r.error || 'Decklist not found.' });
      }
    } catch (err) {
      decklists.set(key, { error: err.message });
    }
  }
  const target = $('#decklist');
  if (!target || hashDeck().deck !== o.slug) return; // the user moved on
  const L = decklists.get(key);
  if (L.error) { target.innerHTML = header + `<p class="small">Could not load the decklist: ${esc(L.error)}</p>`; decklists.delete(key); return; }
  target.innerHTML = header + '<div class="deck-actions"><button class="secondary" id="cp">Copy decklist</button><button class="secondary" id="savetxt">Download .txt</button></div>'
    + (L.cards ? groupedDeck(L) : plainDeck(L));
  // MTGO's text format: the main deck, a blank line, then the sideboard.
  const txt = L.main.map(([q, n]) => `${q} ${n}`).join('\n') + '\n\n' + L.side.map(([q, n]) => `${q} ${n}`).join('\n');
  $('#cp').addEventListener('click', async (ev) => {
    try { await navigator.clipboard.writeText(txt); ev.target.textContent = 'Copied'; } catch { ev.target.textContent = 'Could not copy'; }
  });
  $('#savetxt').addEventListener('click', () => {
    const a = document.createElement('a');
    a.href = URL.createObjectURL(new Blob([txt.replace(/\n/g, '\r\n') + '\r\n'], { type: 'text/plain' }));
    a.download = `${o.name} - ${d[2]}.txt`.replace(/[\\/:*?"<>|]+/g, '_');
    document.body.append(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  });
}

// ---- rendering -----------------------------------------------------------------
function render() {
  document.querySelectorAll('#per button').forEach((b) => b.setAttribute('aria-pressed', +b.dataset.v === S.days));
  document.querySelectorAll('#t8 button').forEach((b) => b.setAttribute('aria-pressed', b.dataset.v === S.rounds));
  $('#min').value = String(S.min);
  points = [];
  if (!D) { sideList(); return; }
  if (!D.events.length) {
    C = null;
    sideList();
    const cov = D.coverage;
    $('#view').innerHTML = cov.fetched
      ? `<p class="empty-state">No ${esc(D.format)} Challenges in the downloaded days of this period.</p>`
      : `<p class="empty-state">Nothing downloaded yet for ${esc(D.format)} in this period.${STATIC ? '' : ' Use the download button above.'}</p>`;
    return;
  }
  compute();
  sideList();
  const { deck } = hashDeck();
  const address = deck ? deckHref(deck) : overviewHref();
  if (location.hash !== address) history.replaceState(null, '', address); // the page itself, or an unknown address
  if (deck) deckPage(deck); else overview();
  const sc = $('#sc'); if (sc) resizeObserver.observe(sc);
}

function renderCoverage() {
  const running = job && job.status === 'running';
  if (!D) return;
  if (STATIC) {
    const n = D.events.length, up = D.updated ? ` · updated ${esc(D.updated.replace('T', ' ').slice(0, 16))} UTC` : '';
    $('#coverage').innerHTML = `<b>${esc(D.format)}</b>, ${fmtDate(D.window.from)} to ${fmtDate(D.window.to)}: <b>${n}</b> Challenge${n === 1 ? '' : 's'}${up}. New Challenges are added every day.`;
    return;
  }
  const cov = D.coverage;
  const missing = cov.missing.length;
  let text = `<b>${esc(D.format)}</b>, ${fmtDate(cov.from)} to ${fmtDate(cov.to)}: <b>${cov.fetched} of ${cov.days}</b> days downloaded`;
  if (cov.latest_checked_at) text += ` · last checked ${esc(cov.latest_checked_at.replace('T', ' ').slice(0, 16))}`;
  $('#coverage').innerHTML = text + '.';
  $('#download').textContent = `Download ${missing} missing day${missing === 1 ? '' : 's'}`;
  $('#download').classList.toggle('hidden', running || !missing);
  $('#check').classList.toggle('hidden', running || !!missing || !cov.fetched);
  $('#stop').classList.toggle('hidden', !running);
  const busyElsewhere = running && (job.format !== S.format);
  $('#download').disabled = $('#check').disabled = !!busyElsewhere;
}

let loadSeq = 0;
async function loadData() {
  const seq = ++loadSeq;
  try {
    const r = await fetch(STATIC ? `data/${encodeURIComponent(S.format.toLowerCase())}-${S.days}.json`
      : `/api/metagame/data?format=${encodeURIComponent(S.format)}&days=${S.days}`);
    if (STATIC && !r.ok) throw new Error(`HTTP ${r.status}`);
    const d = await r.json();
    if (seq !== loadSeq) return; // a newer request replaced this one
    if (d.error) throw new Error(d.error);
    D = d;
  } catch (err) {
    $('#view').innerHTML = `<p class="error">Could not load the data (${esc(err.message)}).</p>`;
    return;
  }
  if (D.coverage.fetched) { const opt = $('#format').selectedOptions[0]; if (opt) opt.textContent = D.format; }
  renderCoverage();
  render();
}

// ---- download and progress -------------------------------------------------------
let job = null, logSeen = 0, polling = false;

function addLog(lines) {
  const log = $('#plog');
  const atBottom = log.scrollHeight - log.scrollTop - log.clientHeight < 5;
  for (const line of lines) {
    const li = document.createElement('li');
    li.className = line.kind;
    li.textContent = line.text;
    log.appendChild(li);
    logSeen = Math.max(logSeen, line.n);
  }
  if (atBottom) log.scrollTop = log.scrollHeight; // scrolls only inside the log box, never the page
}

function showJob(state) {
  job = state;
  if (!state || state.status === 'idle') return;
  $('#progress-box').classList.remove('hidden');
  $('#bar').max = Math.max(1, state.total || 0);
  $('#bar').value = state.done || 0;
  if (state.status === 'running' && !state.total) $('#bar').removeAttribute('value'); // still listing: indeterminate
  const who = state.format && state.format !== S.format ? `${state.format}: ` : '';
  $('#ptext').textContent = who + (state.step || '');
  if (state.log && state.log.length) addLog(state.log);
  renderCoverage();
}

async function poll() {
  if (polling) return;
  polling = true;
  try {
    while (true) {
      const state = await (await fetch(`/api/metagame/progress?since=${logSeen}`)).json();
      showJob(state);
      if (state.status !== 'running') break;
      await new Promise((r) => setTimeout(r, 500));
    }
  } catch (err) {
    $('#ptext').textContent = `Lost contact with the program (${err.message}).`;
  } finally {
    polling = false;
  }
  loadData();
}

async function startDownload(checkOnly) {
  $('#plog').innerHTML = '';
  logSeen = 0;
  const r = await fetch('/api/metagame/download', {
    method: 'POST', headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ format: S.format, days: S.days, check_only: checkOnly }),
  });
  const state = await r.json();
  if (state.error) { $('#ptext').textContent = state.error; return; }
  if (!state.started) $('#ptext').textContent = 'Another download is already running.';
  showJob(state);
  poll();
}

// ---- controls ------------------------------------------------------------------
$('#download').addEventListener('click', () => startDownload(false));
$('#check').addEventListener('click', () => startDownload(true));
$('#stop').addEventListener('click', () => { fetch('/api/metagame/stop', { method: 'POST' }); $('#ptext').textContent = 'Stopping after the current event…'; });
$('#format').addEventListener('change', (e) => {
  S.format = e.target.value; savePref('format', S.format); D = null;
  // The overview of the new format (Back in the browser returns to what was shown before).
  history.pushState(null, '', overviewHref());
  loadData();
});
$('#per').addEventListener('click', (e) => { const v = e.target.dataset?.v; if (v) { S.days = +v; savePref('days', v); render(); loadData(); } });
$('#t8').addEventListener('click', (e) => { const v = e.target.dataset?.v; if (ROUNDS.includes(v)) { S.rounds = v; savePref('rounds', v); render(); } });
$('#min').addEventListener('change', (e) => { S.min = +e.target.value; savePref('min', e.target.value); render(); });
$('#srt').addEventListener('click', (e) => { const v = e.target.dataset?.v; if (v) { S.sort = v; savePref('sort', v); sideList(); } });
$('#q').addEventListener('input', (e) => { S.q = e.target.value; sideList(); });
// Opening a deck or the overview is a click by the user, so it starts at the top of the page.
addEventListener('hashchange', () => {
  window.scrollTo({ top: 0 });
  if (formatFromHash()) { D = null; loadData(); } else render();
});

(async () => {
  try {
    if (STATIC) $('#kept').textContent = 'The website adds the new Challenges once a day.';
    const f = await (await fetch(STATIC ? 'data/formats.json' : '/api/metagame/formats')).json();
    FORMATS = f.formats;
    if (!f.formats.includes(S.format)) S.format = f.formats.includes('Pauper') ? 'Pauper' : f.formats[0];
    const linked = hashDeck().format; // a link to a deck of another format
    if (linked) { S.format = linked; savePref('format', linked); }
    $('#format').innerHTML = f.formats.map((x) => `<option value="${esc(x)}"${x === S.format ? ' selected' : ''}>${esc(x)}${f.downloaded.includes(x) ? '' : ' (not downloaded)'}</option>`).join('');
  } catch (err) {
    $('#coverage').textContent = `Could not load the formats (${err.message}).`;
    return;
  }
  render();
  await loadData();
  if (STATIC) return;
  // A download may be running already (for example, after reloading the page).
  const state = await (await fetch('/api/metagame/progress')).json();
  if (state.status === 'running') { showJob(state); poll(); }
})();
}
</script>
</body>
</html>
'''

OP_TOP_DECKS_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>OP Top Decks</title>
<style>
/*SHARED_CSS*/
  .wide { width: 100%; padding: 9px 10px; font: inherit; }
  .filters { display: flex; flex-wrap: wrap; gap: 16px; margin-top: 14px; }
  .filters input { width: 110px; padding: 6px 9px; font: inherit; }
  .actions { display: flex; align-items: center; gap: 12px; margin-top: 14px; flex-wrap: wrap; }
  .scroll { overflow-x: auto; }
  table { width: 100%; border-collapse: collapse; font-size: 14px; }
  th, td { text-align: left; padding: 7px 8px; border-bottom: 1px solid var(--border); vertical-align: top; }
  th { font-weight: 600; color: var(--muted); white-space: nowrap; }
  th.sortable { cursor: pointer; user-select: none; }
  th.sortable:hover { color: var(--text); }
  td.num, th.num { text-align: right; font-variant-numeric: tabular-nums; }
  td.nowrap { white-space: nowrap; }
  tr:hover td { background: var(--hover); }
  .error { color: var(--error); }
  .empty { color: var(--muted); font-style: italic; }
</style>
</head>
<body>
<!--NAV-->
<main>
  <h1>One Piece decks that topped Large Official tournaments</h1>

  <section class="panel">
    <label for="leaders">Leaders <span class="hint">separated by commas: "OP09 Buggy", "Buggy" (every set) or "OP09-042". Empty shows all.</span></label>
    <input id="leaders" class="wide" spellcheck="false" autocomplete="off">
    <div class="filters">
      <div><label for="place">Place, up to</label><input id="place" type="number" min="1" placeholder="any"></div>
      <div><label for="days">Last days</label><input id="days" type="number" min="0" placeholder="any"></div>
      <div><label for="players">Min. players</label><input id="players" type="number" min="0" placeholder="any"></div>
    </div>
    <div class="actions">
      <button id="update" class="secondary">Update now</button>
      <button id="csv" class="secondary" disabled>Download CSV</button>
      <span id="status" class="hint" role="status"></span>
    </div>
  </section>

  <section class="panel">
    <p id="matched" class="hint"></p>
    <p id="unknown" class="error hidden"></p>
    <div class="scroll"><table>
      <thead><tr>
        <th class="sortable num" data-field="place">Place</th>
        <th class="sortable" data-field="player">Player</th>
        <th class="sortable" data-field="deck">Leader</th>
        <th class="sortable" data-field="event">Event</th>
        <th class="sortable" data-field="date">Date</th>
        <th class="sortable num" data-field="players">Players</th>
        <th class="sortable num" data-field="top" title="Place divided by the number of players: lower is better">Top %</th>
        <th></th>
      </tr></thead>
      <tbody id="results"></tbody>
    </table></div>
    <p class="hint">Data from <a href="https://deckbuilder.egmanevents.com/optcg/tournaments" target="_blank" rel="noopener">Egman Events</a>.</p>
  </section>
</main>

<script>
const $ = (id) => document.getElementById(id);
const DEFAULTS = { leaders: "OP09 Buggy, EB05 Nico Robin", place: "8", days: "30", players: "" };

let data = { decks: [], leaders: [], format: "" };
let visible = [];
let sortOrder = { field: "date", asc: false };

function escapeHtml(value) {
  return String(value ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
}

// "Monkey.D.Luffy" -> ["monkey", "d", "luffy"]; "OP09-042" stays in one piece.
function words(text) {
  return text.normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase().split(/[^\p{L}\p{N}-]+/u).filter(Boolean);
}

// Every word typed must start a word of the leader's name, set or code.
function leaderMatches(typed, name) {
  return typed.every((t) => name.some((w) => w.startsWith(t)));
}

function daysAgo(isoDate) {
  const now = new Date();
  return Math.max(0, Math.round((Date.UTC(now.getFullYear(), now.getMonth(), now.getDate()) - Date.parse(isoDate)) / 86400000));
}

function ageText(isoDate) {
  const days = daysAgo(isoDate);
  return days === 0 ? "today" : `${days} day${days === 1 ? "" : "s"} ago`;
}

function limit(id, whenEmpty) {
  return $(id).value === "" ? whenEmpty : Number($(id).value);
}

function compare(a, b, field) {
  if (field === "place") return a.place - b.place;
  if (field === "players" || field === "top") return a[field] - b[field];
  return a[field].localeCompare(b[field], "en", { numeric: true, sensitivity: "base" });
}

function render() {
  const typed = $("leaders").value.split(",").map((t) => t.trim()).filter((t) => words(t).length);
  const maxPlace = limit("place", Infinity), maxDays = limit("days", Infinity), minPlayers = limit("players", 0);
  const terms = typed.map(words);

  visible = data.decks.filter((d) =>
    (!terms.length || terms.some((t) => leaderMatches(t, d.words)))
    && d.place <= maxPlace && daysAgo(d.date) <= maxDays
    && (!minPlayers || (d.players ?? 0) >= minPlayers));
  // Events without a player count go last in both directions.
  const missing = (d) => (d[sortOrder.field] == null ? 1 : 0);
  visible.sort((a, b) => missing(a) - missing(b)
    || (missing(a) ? 0 : (sortOrder.asc ? 1 : -1) * compare(a, b, sortOrder.field))
    || b.date.localeCompare(a.date) || a.event.localeCompare(b.event) || a.place - b.place);

  $("results").innerHTML = visible.map((d) => `
    <tr>
      <td class="num">${escapeHtml(d.place)}</td>
      <td>${escapeHtml(d.player)}</td>
      <td class="nowrap" title="${escapeHtml(d.code)}">${escapeHtml(d.deck)}</td>
      <td>${escapeHtml(d.event)}</td>
      <td class="nowrap">${escapeHtml(d.date)} <span class="hint">(${ageText(d.date)})</span></td>
      <td class="num">${d.players ?? '<span class="hint">unknown</span>'}</td>
      <td class="num">${d.top == null ? '<span class="hint">unknown</span>' : `${d.top.toFixed(2)}%`}</td>
      <td class="nowrap">${d.link.startsWith("https://") ? `<a href="${escapeHtml(d.link)}" target="_blank" rel="noopener">View deck</a>` : ""}</td>
    </tr>`).join("") || `<tr><td colspan="8" class="empty">${data.decks.length ? "No decks with these filters." : "No data yet."}</td></tr>`;

  $("matched").textContent = data.decks.length ? `${visible.length} deck${visible.length === 1 ? "" : "s"} in ${data.format}` : "";
  const unknown = data.decks.length ? typed.filter((t) => !data.leaderWords.some((l) => leaderMatches(words(t), l))) : [];
  $("unknown").textContent = `No leader found for: ${unknown.join(", ")}`;
  $("unknown").classList.toggle("hidden", !unknown.length);
  $("csv").disabled = !visible.length;
  document.querySelectorAll("th.sortable").forEach((th) => {
    const arrow = th.dataset.field === sortOrder.field ? (sortOrder.asc ? " ▲" : " ▼") : "";
    th.textContent = th.textContent.replace(/ [▲▼]$/, "") + arrow;
  });
}

function useData(received) {
  data = received;
  data.decks.forEach((d) => {
    d.words = words(`${d.code} ${d.deck}`);
    d.top = d.players ? (d.place / d.players) * 100 : null;
  });
  data.leaderWords = [...data.leaders.map(words), ...data.decks.map((d) => d.words)];
}

async function load(refresh) {
  $("update").disabled = true;
  $("status").className = "hint";
  $("status").textContent = refresh ? "Downloading the tournaments…" : "Loading the tournaments…";
  try {
    const resp = await fetch(refresh ? "/api/op-top-decks/update" : "/api/op-top-decks",
      refresh ? { method: "POST", headers: { "Content-Type": "application/json" }, body: "{}" } : {});
    const received = await resp.json();
    if (received.error) throw new Error(received.error);
    useData(received);
    const updated = `Updated ${new Date(data.updated).toLocaleString("en-GB", { dateStyle: "medium", timeStyle: "short" })}.`;
    $("status").textContent = data.problem ? `Could not update: ${data.problem} Showing older data. ${updated}` : updated;
    if (data.problem) $("status").className = "error";
  } catch (e) {
    $("status").textContent = `Could not load the tournaments: ${e.message}`;
    $("status").className = "error";
  }
  $("update").disabled = false;
  render();
}

function downloadCsv() {
  const columns = { Place: "place", Player: "player", Leader: "deck", Event: "event", Date: "date", Players: "players", "Top %": "top", "View deck": "link" };
  const cell = (v) => {
    let text = String(v ?? "");
    if (typeof v === "string" && /^[=+\-@]/.test(text)) text = `'${text}`;  // so Excel does not run a name as a formula
    return `"${text.replace(/"/g, '""')}"`;
  };
  const lines = [Object.keys(columns), ...visible.map((d) => Object.values(columns).map((f) => (f === "top" ? d.top?.toFixed(2) : d[f])))];
  const url = URL.createObjectURL(new Blob(["\ufeff" + lines.map((l) => l.map(cell).join(",")).join("\r\n")], { type: "text/csv" }));
  Object.assign(document.createElement("a"), { href: url, download: "op-top-decks.csv" }).click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}

for (const [id, value] of Object.entries(DEFAULTS)) {
  $(id).value = localStorage.getItem(`opTopDecks.${id}`) ?? value;
  $(id).addEventListener("input", () => { localStorage.setItem(`opTopDecks.${id}`, $(id).value); render(); });
}
$("update").addEventListener("click", () => load(true));
$("csv").addEventListener("click", downloadCsv);
document.querySelectorAll("th.sortable").forEach((th) => th.addEventListener("click", () => {
  const field = th.dataset.field;
  sortOrder = { field, asc: sortOrder.field === field ? !sortOrder.asc : true };
  render();
}));
load(false);
</script>
</body>
</html>
'''
STORE_SEARCH_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Store search (BR Only)</title>
<style>
/*SHARED_CSS*/
  .inputs { display: grid; grid-template-columns: 1fr 1fr; gap: 16px; }
  @media (max-width: 720px) { .inputs { grid-template-columns: 1fr; } }
  .actions { display: flex; align-items: center; gap: 12px; margin-top: 12px; flex-wrap: wrap; }
  progress { width: 220px; height: 10px; }
  #status { color: var(--muted); }
  table { width: 100%; border-collapse: collapse; font-size: 14px; }
  th, td { text-align: left; padding: 7px 8px; border-bottom: 1px solid var(--border); vertical-align: top; }
  th { font-weight: 600; color: var(--muted); white-space: nowrap; }
  th.sortable { cursor: pointer; user-select: none; }
  th.sortable:hover { color: var(--text); }
  td.num, th.num { text-align: right; font-variant-numeric: tabular-nums; }
  tr:hover td { background: var(--hover); }
  .error { color: var(--error); }
  .empty { color: var(--muted); font-style: italic; }
  .filter { display: flex; gap: 12px; align-items: center; margin-bottom: 10px; flex-wrap: wrap; }
  .filter input { padding: 6px 9px; font: inherit; min-width: 220px; }
  #log { margin: 0; padding-left: 18px; font-size: 13px; color: var(--muted); max-height: 180px; overflow: auto; }
  .liga-min { width: 90px; padding: 4px 7px; font: inherit; text-align: right; }
  .liga-game { padding: 3px 4px; font-size: 13px; }
  .cheaper { color: var(--good); }
  .pricier { color: var(--error); }
  td.nowrap { white-space: nowrap; }
</style>
</head>
<body>
<!--NAV-->
<main>
  <h1>Card search across stores</h1>

  <section class="panel">
    <div class="inputs">
      <div>
        <label for="sites">Sites <span class="hint">one per line</span></label>
        <textarea id="sites" spellcheck="false" autocomplete="off"><!--SITES--></textarea>
      </div>
      <div>
        <label for="cards">Cards <span class="hint">one per line, full or partial name</span></label>
        <textarea id="cards" spellcheck="false" autocomplete="off"><!--CARDS--></textarea>
      </div>
    </div>
    <div class="actions">
      <button id="search">Search</button>
      <button id="stop" class="secondary hidden">Stop</button>
      <button id="save-lists" class="secondary" title="Keep these sites and cards for the next time">Save lists</button>
      <span id="save-status" class="hint"><!--LISTS_PROBLEM--></span>
      <progress id="progress" class="hidden" value="0" max="1"></progress>
      <span id="status"></span>
    </div>
  </section>

  <section id="summary-section" class="panel hidden">
    <h2>Lowest price per card</h2>
    <p class="hint">Type the Liga minimum by hand (check it with the Liga link). Values are kept in this browser.</p>
    <table>
      <thead><tr><th>Card</th><th>Store</th><th>Condition</th><th class="num">Price</th><th class="num">Qty.</th><th></th>
        <th>Liga</th><th class="num">Liga min.</th><th class="num">Store vs Liga</th></tr></thead>
      <tbody id="summary"></tbody>
    </table>
  </section>

  <section id="results-section" class="panel hidden">
    <h2>All in-stock offers</h2>
    <div class="filter">
      <input id="filter" type="search" placeholder="Filter (card, store, edition, condition...)">
      <span id="count" class="hint"></span>
    </div>
    <table>
      <thead>
        <tr>
          <th class="sortable" data-field="card">Card</th>
          <th class="sortable" data-field="store">Store</th>
          <th class="sortable" data-field="edition">Edition</th>
          <th class="sortable" data-field="language">Language</th>
          <th class="sortable" data-field="condition">Condition</th>
          <th class="sortable" data-field="extras">Extras</th>
          <th class="sortable num" data-field="price">Price</th>
          <th class="sortable num" data-field="quantity">Qty.</th>
          <th></th>
        </tr>
      </thead>
      <tbody id="results"></tbody>
    </table>
  </section>

  <section id="log-section" class="panel hidden">
    <h2>Progress</h2>
    <ol id="log"></ol>
  </section>
</main>

<script>
const $ = (id) => document.getElementById(id);
const currency = new Intl.NumberFormat("pt-BR", { style: "currency", currency: "BRL" });
const CONDITION_ORDER = { M: 0, NM: 1, SP: 2, MP: 3, HP: 4, D: 5 };

let offers = [];
let sortOrder = { field: "price", asc: true };
let stopRequested = false;

function uniqueLines(text) {
  return [...new Set(text.split("\n").map((l) => l.trim()).filter(Boolean))];
}

function escapeHtml(value) {
  return String(value ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
}

function logLine(html) {
  const li = document.createElement("li");
  li.innerHTML = html;
  // Scroll only inside the log box, never the page itself.
  const log = $("log");
  const atBottom = log.scrollHeight - log.scrollTop - log.clientHeight < 5;
  log.appendChild(li);
  if (atBottom) log.scrollTop = log.scrollHeight;
}

function compare(a, b, field) {
  if (field === "price" || field === "quantity") return a[field] - b[field];
  if (field === "condition") return (CONDITION_ORDER[a.condition] ?? 9) - (CONDITION_ORDER[b.condition] ?? 9);
  return String(a[field]).localeCompare(String(b[field]), "pt-BR", { sensitivity: "base" });
}

function storeLink(o) {
  return `<a href="${escapeHtml(o.link)}" target="_blank" rel="noopener">open</a>`;
}

function renderResults() {
  const term = $("filter").value.trim().toLowerCase();
  const visible = offers
    .filter((o) => !term || [o.card, o.store, o.edition, o.language, o.condition, o.extras].join(" ").toLowerCase().includes(term))
    .sort((a, b) => (sortOrder.asc ? 1 : -1) * compare(a, b, sortOrder.field) || a.price - b.price);

  $("results").innerHTML = visible.map((o) => `
    <tr>
      <td>${escapeHtml(o.card)}</td>
      <td>${escapeHtml(o.store)}</td>
      <td>${escapeHtml(o.edition)}</td>
      <td>${escapeHtml(o.language)}</td>
      <td>${escapeHtml(o.condition)}</td>
      <td>${escapeHtml(o.extras)}</td>
      <td class="num">${currency.format(o.price)}</td>
      <td class="num">${o.quantity}</td>
      <td>${storeLink(o)}</td>
    </tr>`).join("") || `<tr><td colspan="9" class="empty">No offers.</td></tr>`;

  $("count").textContent = `${visible.length} of ${offers.length} offers`;
  document.querySelectorAll("th.sortable").forEach((th) => {
    const arrow = th.dataset.field === sortOrder.field ? (sortOrder.asc ? " ▲" : " ▼") : "";
    th.textContent = th.textContent.replace(/ [▲▼]$/, "") + arrow;
  });
}

// Liga marketplaces. The Liga sites block automated access, so the program only
// links to them; the user checks the minimum price there and types it in.
const LIGA_SITES = {
  magic: { label: "Magic", base: "https://www.ligamagic.com.br/" },
  onepiece: { label: "One Piece", base: "https://www.ligaonepiece.com.br/" },
  riftbound: { label: "Riftbound", base: "https://www.ligariftbound.com.br/" },
  pokemon: { label: "Pokémon", base: "https://www.ligapokemon.com.br/" },
};
const ONE_PIECE_CODE = /\b(?:OP|ST|EB|PRB)\d{2}-\d{3}\b|\bP-\d{3}\b/i;

function storageKey(kind, query) {
  return `liga.${kind}.${query.toLowerCase()}`;
}

function ligaGame(query, cardName) {
  const saved = localStorage.getItem(storageKey("game", query));
  if (saved && LIGA_SITES[saved]) return saved;
  return ONE_PIECE_CODE.test(query) || ONE_PIECE_CODE.test(cardName || "") ? "onepiece" : "magic";
}

function ligaUrl(game, query) {
  return `${LIGA_SITES[game].base}?view=cards%2Fsearch&card=${encodeURIComponent(query)}&tipo=1`;
}

function parseMoney(text) {
  // Accepts "9,98", "9.98", "R$ 1.234,56" and "1234.56".
  let t = String(text).replace(/[^\d.,]/g, "");
  if (!t) return NaN;
  if (t.includes(",")) t = t.replace(/\./g, "").replace(",", ".");
  return parseFloat(t);
}

function comparisonHtml(storePrice, ligaText) {
  const liga = parseMoney(ligaText);
  if (storePrice == null || !(liga > 0)) return "";
  const diff = storePrice - liga;
  const pct = Math.round((diff / liga) * 100);
  if (Math.abs(diff) < 0.005) return `<span class="cheaper">same price</span>`;
  const cls = diff < 0 ? "cheaper" : "pricier";
  const word = diff < 0 ? "cheaper" : "more";
  return `<span class="${cls}">${currency.format(Math.abs(diff))} ${word} (${pct > 0 ? "+" : ""}${pct}%)</span>`;
}

function ligaCells(query, cardName, storePrice) {
  const game = ligaGame(query, cardName);
  const ligaText = localStorage.getItem(storageKey("min", query)) || "";
  const options = Object.entries(LIGA_SITES)
    .map(([key, site]) => `<option value="${key}"${key === game ? " selected" : ""}>${site.label}</option>`).join("");
  return `
      <td class="nowrap"><select class="liga-game" data-query="${escapeHtml(query)}">${options}</select>
        <a class="liga-link" href="${escapeHtml(ligaUrl(game, query))}" target="_blank" rel="noopener">check</a></td>
      <td class="num"><input class="liga-min" inputmode="decimal" placeholder="R$" data-query="${escapeHtml(query)}"
        data-price="${storePrice ?? ""}" value="${escapeHtml(ligaText)}"></td>
      <td class="num nowrap liga-diff">${comparisonHtml(storePrice, ligaText)}</td>`;
}

function renderSummary(requestedCards) {
  $("summary").innerHTML = requestedCards.map((requested) => {
    const cardOffers = offers.filter((o) => o.query === requested);
    if (!cardOffers.length) {
      return `<tr><td>${escapeHtml(requested)}</td><td colspan="5" class="empty">not found or out of stock in the searched stores</td>
      ${ligaCells(requested, "", null)}</tr>`;
    }
    const best = cardOffers.reduce((a, b) => (b.price < a.price ? b : a));
    return `<tr>
      <td>${escapeHtml(best.card)}</td>
      <td>${escapeHtml(best.store)}</td>
      <td>${escapeHtml(best.condition)}</td>
      <td class="num">${currency.format(best.price)}</td>
      <td class="num">${best.quantity}</td>
      <td>${storeLink(best)}</td>
      ${ligaCells(requested, best.card, best.price)}
    </tr>`;
  }).join("");
}

// Typing a Liga minimum updates only its own row, so the field keeps focus.
$("summary").addEventListener("input", (e) => {
  if (!e.target.classList.contains("liga-min")) return;
  const query = e.target.dataset.query;
  const text = e.target.value.trim();
  if (text) localStorage.setItem(storageKey("min", query), text);
  else localStorage.removeItem(storageKey("min", query));
  const price = e.target.dataset.price === "" ? null : Number(e.target.dataset.price);
  e.target.closest("tr").querySelector(".liga-diff").innerHTML = comparisonHtml(price, text);
});

$("summary").addEventListener("change", (e) => {
  if (!e.target.classList.contains("liga-game")) return;
  const query = e.target.dataset.query;
  localStorage.setItem(storageKey("game", query), e.target.value);
  e.target.closest("td").querySelector(".liga-link").href = ligaUrl(e.target.value, query);
});

function describeResult(r) {
  if (r.match === "none") return "not found";
  if (r.match === "out_of_stock") return "out of stock";
  const n = r.offers.length;
  let text = n ? `${n} offer(s)` : "out of stock";
  if (r.match === "partial") text += " · partial match";
  if (r.matches_found > 1) text += ` · ${r.matches_found} cards matched`;
  if (r.matches_opened < r.matches_found) text += ` · only the first ${r.matches_opened} were checked`;
  return text;
}

async function searchOne(site, card) {
  const resp = await fetch("/api/search", {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ site, card }),
  });
  if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
  return resp.json();
}

async function searchAll() {
  const sites = uniqueLines($("sites").value);
  const cards = uniqueLines($("cards").value);
  if (!sites.length || !cards.length) {
    $("status").textContent = "Enter at least one site and one card.";
    return;
  }

  offers = [];
  stopRequested = false;
  $("log").innerHTML = "";
  ["summary-section", "results-section", "log-section"].forEach((id) => $(id).classList.remove("hidden"));
  $("search").disabled = true;
  $("stop").classList.remove("hidden");
  $("progress").classList.remove("hidden");

  const total = sites.length * cards.length;
  let done = 0;
  $("progress").max = total;
  $("progress").value = 0;

  for (const site of sites) {
    for (const card of cards) {
      if (stopRequested) break;
      $("status").textContent = `Searching "${card}" on ${site}…`;
      try {
        const r = await searchOne(site, card);
        if (r.error) {
          logLine(`<span class="error">${escapeHtml(r.store)} · ${escapeHtml(card)}: ${escapeHtml(r.error)}</span>`);
        } else {
          r.offers.forEach((o) => offers.push({ ...o, query: card }));
          logLine(`${escapeHtml(r.store)} · ${escapeHtml(card)}: ${describeResult(r)}`);
        }
      } catch (e) {
        logLine(`<span class="error">${escapeHtml(site)} · ${escapeHtml(card)}: ${escapeHtml(e.message)}</span>`);
      }
      $("progress").value = ++done;
      renderSummary(cards);
      renderResults();
    }
    if (stopRequested) break;
  }

  $("status").textContent = stopRequested
    ? `Stopped: ${done} of ${total} searches done.`
    : `Done: ${offers.length} offers in ${total} searches.`;
  $("search").disabled = false;
  $("stop").classList.add("hidden");
  $("progress").classList.add("hidden");
}

async function saveLists() {
  const lists = { sites: uniqueLines($("sites").value), cards: uniqueLines($("cards").value) };
  $("save-lists").disabled = true;
  try {
    const resp = await fetch("/api/lists", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify(lists),
    });
    const r = await resp.json();
    $("save-status").textContent = r.error ? `Not saved: ${r.error}` : "Lists saved.";
  } catch (e) {
    $("save-status").textContent = `Not saved: ${e.message}`;
  }
  $("save-lists").disabled = false;
}

$("search").addEventListener("click", searchAll);
$("save-lists").addEventListener("click", saveLists);
["sites", "cards"].forEach((id) => $(id).addEventListener("input", () => { $("save-status").textContent = ""; }));
$("stop").addEventListener("click", () => { stopRequested = true; $("status").textContent = "Stopping after the current search…"; });
$("filter").addEventListener("input", renderResults);
document.querySelectorAll("th.sortable").forEach((th) => th.addEventListener("click", () => {
  const field = th.dataset.field;
  sortOrder = { field, asc: sortOrder.field === field ? !sortOrder.asc : true };
  renderResults();
}));
</script>
</body>
</html>
'''

# Keeps Scryfall's card pictures and mana symbols on the visitor's computer, so a card
# seen once is not downloaded again (the browser's own cache may drop it sooner). It also
# asks for the current version of each page: GitHub Pages lets browsers reuse a page for 10
# minutes, which right after a change mixed old and new pages (menus with missing links).
SERVICE_WORKER = r'''// Card pictures and mana symbols from Scryfall, kept on this computer.
const CACHE = 'scryfall-v1';
const HOSTS = ['cards.scryfall.io', 'svgs.scryfall.io'];
const MAX_ENTRIES = 3000; // about 300 MB of card pictures at most

self.addEventListener('install', () => self.skipWaiting());
self.addEventListener('activate', (ev) => ev.waitUntil(self.clients.claim()));
self.addEventListener('fetch', (ev) => {
  const req = ev.request;
  if (req.mode === 'navigate') {
    ev.respondWith(fetch(new Request(req, { cache: 'no-cache' })).catch(() => fetch(req)));
    return;
  }
  if (req.method !== 'GET' || !HOSTS.includes(new URL(req.url).hostname)) return;
  ev.respondWith(fromCache(req));
});

async function fromCache(req) {
  const cache = await caches.open(CACHE);
  const hit = await cache.match(req.url);
  if (hit) return hit;
  let resp;
  try {
    // Scryfall allows CORS: a CORS answer can be kept, and serves both <img> and canvas use.
    resp = await fetch(req.url, { mode: 'cors', credentials: 'omit' });
  } catch {
    return fetch(req);
  }
  if (resp.ok) {
    await cache.put(req.url, resp.clone());
    if (Math.random() < 0.05) trim(cache);
  }
  return resp;
}

async function trim(cache) {
  const keys = await cache.keys(); // oldest first
  for (const k of keys.slice(0, Math.max(0, keys.length - MAX_ENTRIES))) await cache.delete(k);
}
'''

PAGES = {
    "/mtgo-meta": METAGAME_PAGE,
    "/mtg-want-gen": WANT_LIST_PAGE,
    "/op-top-decks": OP_TOP_DECKS_PAGE,
    "/store-search": STORE_SEARCH_PAGE,
}
PAGE_ALIASES = {"/index.html": "/"}

HOME_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Magic and One Piece card game tools</title>
<style>
/*SHARED_CSS*/
  .tiles { display: grid; grid-template-columns: repeat(4, 1fr); gap: 16px; }
  @media (max-width: 860px) { .tiles { grid-template-columns: 1fr 1fr; } }
  .tile { display: flex; flex-direction: column; overflow: hidden; background: var(--card); color: var(--text);
          border: 1px solid var(--border); border-radius: 12px; text-decoration: none; transition: border-color .15s, transform .15s; }
  .tile:hover, .tile:focus-visible { border-color: var(--accent); transform: translateY(-3px); }
  .tile:focus-visible { outline: 2px solid var(--accent); outline-offset: 2px; }
  .tile img { display: block; width: 100%; height: auto; aspect-ratio: 16 / 9; object-fit: cover; }
  .tile span { padding: 0 12px 12px; color: var(--muted); font-size: 13px; }
  .tile b { padding: 10px 12px 2px; font-size: 15px; }
  @media (prefers-reduced-motion: reduce) { .tile { transition: none; } .tile:hover, .tile:focus-visible { transform: none; } }
</style>
<script>
// The metagame used to be here: its older addresses (#pauper, #pauper/ruby-storm) still work.
function openMetagame() {
  if (location.hash.length > 1) location.replace("<!--META-->" + location.hash);
}
openMetagame();
addEventListener("hashchange", openMetagame);
</script>
</head>
<body>
<!--NAV-->
<main>
  <h1>Choose a tool</h1>
  <div class="tiles"><!--TILES--></div>
</main>
</body>
</html>
'''
# The picture of each button is home-images/<page>.<any image extension>, such as
# home-images/mtgo-meta.svg. To change one, replace the file (keep only one per page).
HOME_IMAGES_DIR = Path(__file__).resolve().parent / "home-images"
HOME_TEXT = {
    "/mtgo-meta": "Win rates and matchups of every deck in the MTGO Challenges",
    "/mtg-want-gen": "Turn the list of cards you want into one picture to send",
    "/op-top-decks": "One Piece decks that topped large tournaments, by leader",
    "/store-search": "Compare card prices and stock across Brazilian stores",
}


def home_image(path: str) -> str:
    """The file name of a page's picture on the home page ("" if there is none)."""
    return next((p.name for p in sorted(HOME_IMAGES_DIR.glob(f"{path[1:]}.*"))), "")


def home_page(static: bool = False) -> str:
    tiles = []
    for path, label in NAV_LINKS:
        name = home_image(path)
        image = f'<img src="home-images/{name}" alt="" width="640" height="360">' if name else ""
        tiles.append(f'\n    <a class="tile" href="{path}">{image}<b>{label}</b><span>{HOME_TEXT[path]}</span></a>')
    return (HOME_PAGE.replace("<!--TILES-->", "".join(tiles) + "\n  ")
            .replace("<!--META-->", SITE_FILES["/mtgo-meta"] if static else "/mtgo-meta"))


# Shown where a page does not work: a notice and a screenshot of it.
PREVIEW_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title><!--LABEL--></title>
<style>
/*SHARED_CSS*/
  .notice { border-left: 4px solid var(--accent); }
  .notice p { margin: 0 0 6px; }
  .notice p:last-child { margin: 0; }
  .shot { display: block; width: 100%; height: auto; border: 1px solid var(--border); border-radius: 8px; }
  figure { margin: 0; }
  figcaption { margin-bottom: 8px; }
</style>
</head>
<body>
<!--NAV-->
<main>
  <section class="panel notice" role="note"><!--NOTICE--></section>
  <figure>
    <figcaption class="hint">Example of the page (an image, not the page itself).<!--CREDIT--></figcaption>
    <img class="shot" src="screenshots/<!--IMAGE-->" alt="Screenshot of the <!--LABEL--> page">
  </figure>
</main>
</body>
</html>
'''
SCREENSHOTS_DIR = Path(__file__).resolve().parent / "screenshots"
# Each screenshot's file, and the README section on how to use the pages that need a computer.
SCREENSHOTS = {
    "/mtgo-meta": "mtgo-meta.png",
    "/mtg-want-gen": "mtg-want-gen.png",
    "/op-top-decks": "op-top-decks.png",
    "/store-search": "store-search.png",
}
README_SECTIONS = {"/op-top-decks": "op-top-decks-one-piece", "/store-search": "store-search-br-only"}


def preview_page(path: str) -> str:
    """The preview of a page, for the place where it does not work."""
    label = dict(NAV_LINKS)[path]
    if path in README_SECTIONS:
        guide = f"https://github.com/{REPOSITORY}#{README_SECTIONS[path]}"
        notice = (f"<p><b>This is only a preview.</b> {label} does not work on this website: it only works "
                  "after you download the program and run it on your own computer.</p>"
                  f'<p><a href="{guide}">How to download and run it</a></p>')
    else:
        notice = (f"<p><b>This is only a preview.</b> {label} works on the website, not in this program.</p>"
                  f'<p><a href="{site_url(path)}" target="_blank" rel="noopener">Open {label} online</a></p>')
    credit = (f' Data from <a href="{OP_TOURNAMENTS_PAGE}" target="_blank" rel="noopener">Egman Events</a>.'
              if path == "/op-top-decks" else "")
    return (PREVIEW_PAGE.replace("<!--CREDIT-->", credit).replace("<!--LABEL-->", label).replace("<!--NOTICE-->", notice)
            .replace("<!--IMAGE-->", SCREENSHOTS[path]))


# =============================================================================
# Local server
# =============================================================================


class Handler(BaseHTTPRequestHandler):
    previews = SITE_PAGES  # --site-pages changes it

    def _respond(self, status: int, body: bytes, content_type: str) -> None:
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _json(self, status: int, data: dict) -> None:
        self._respond(status, json.dumps(data, ensure_ascii=False).encode("utf-8"), "application/json; charset=utf-8")

    def do_GET(self) -> None:
        parts = urlsplit(self.path)
        path, query = parts.path, {k: v[-1] for k, v in parse_qs(parts.query).items()}
        path = PAGE_ALIASES.get(path, path)
        if path == "/":
            self._respond(200, render_page(home_page(), path).encode("utf-8"), "text/html; charset=utf-8")
        elif path in PAGES:
            preview = path in self.previews
            html = render_page(preview_page(path) if preview else PAGES[path], path)
            if path == "/store-search" and not preview:
                html = fill_lists(html)
            self._respond(200, html.encode("utf-8"), "text/html; charset=utf-8")
        elif path == "/sw.js":
            self._respond(200, SERVICE_WORKER.encode("utf-8"), "text/javascript; charset=utf-8")
        elif path.removeprefix("/screenshots/") in SCREENSHOTS.values():
            self._image(SCREENSHOTS_DIR / path.removeprefix("/screenshots/"))
        elif path.startswith("/home-images/") and path.removeprefix("/home-images/") in map(home_image, PAGES):
            self._image(HOME_IMAGES_DIR / path.removeprefix("/home-images/"))
        elif path.startswith("/api/metagame/"):
            self._metagame_get(path.removeprefix("/api/metagame/"), query)
        elif path == "/api/op-top-decks":
            self._op_top_decks(refresh=False)
        elif path.startswith("/card-image/"):
            self._card_image(path.removeprefix("/card-image/").removesuffix(".jpg"))
        else:
            self._respond(404, b"Not found", "text/plain")

    def _image(self, file: Path) -> None:
        try:
            self._respond(200, file.read_bytes(), mimetypes.guess_type(file.name)[0] or "application/octet-stream")
        except OSError:
            self._respond(404, b"Not found", "text/plain")

    def _card_image(self, card_id: str) -> None:
        if not CARD_ID_RE.match(card_id):
            self._respond(404, b"Not found", "text/plain")
            return
        try:
            path = card_image(card_id)
        except (requests.RequestException, OSError):
            self._respond(502, b"Could not download the card image", "text/plain")
            return
        if not path:
            self._respond(404, b"Not found", "text/plain")
            return
        body = path.read_bytes()
        self.send_response(200)
        self.send_header("Content-Type", "image/jpeg")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "max-age=604800")
        self.end_headers()
        self.wfile.write(body)

    def _op_top_decks(self, refresh: bool) -> None:
        try:
            data = op_top_decks_data(refresh)
        except (OpDownloadError, OSError) as e:
            self._json(502, {"error": str(e)})
        else:
            self._json(200, data)

    # ---- Store search API ------------------------------------------------------

    def _save_lists(self) -> None:
        # Other websites cannot send JSON here (CORS), so they cannot change the lists.
        if self.headers.get_content_type() != "application/json":
            self._json(415, {"error": "Send the lists as application/json."})
            return
        try:
            save_lists(clean_lists(self._read_json()))
        except ValueError as e:
            self._json(400, {"error": f"Invalid lists: {e}"})
        except OSError as e:
            self._json(500, {"error": f"Could not write {LISTS_PATH.name}: {e}"})
        else:
            self._json(200, {"error": None})

    def _search_store(self) -> None:
        try:
            request = self._read_json()
            site, card = request["site"].strip(), request["card"].strip()
        except (ValueError, KeyError, AttributeError):
            self._json(400, {"error": "Invalid request: send 'site' and 'card'."})
            return

        store = store_name(site)
        try:
            with store_search_lock:
                result = search_card(store_client, site, card)
        except (BlockedError, UnsupportedPlatformError, RateLimitedError, PermissionError) as e:
            self._json(200, {"store": store, "offers": [], "error": str(e)})
        except requests.RequestException as e:
            self._json(200, {"store": store, "offers": [], "error": f"Failed to access {store}: {e}"})
        else:
            self._json(200, {"store": store, "error": None, **asdict(result)})

    # ---- Challenge metagame API ------------------------------------------------

    def _metagame_params(self, query: dict) -> tuple[str, int] | None:
        fmt = query.get("format", "")
        try:
            days = int(query.get("days", 0))
        except (TypeError, ValueError):
            days = 0
        if fmt not in videre.formats() or days not in PERIOD_OPTIONS:
            self._json(400, {"error": f"Send a known 'format' and 'days' in {PERIOD_OPTIONS}."})
            return None
        return fmt, days

    def _metagame_get(self, action: str, query: dict) -> None:
        if action == "formats":
            downloaded = [f for f in videre.formats() if (METAGAME_DIR / f"{f.lower()}.json").exists()]
            self._json(200, {"formats": videre.formats(), "downloaded": downloaded})
        elif action == "progress":
            try:
                since = int(query.get("since", 0))
            except ValueError:
                since = 0
            self._json(200, metagame_download.snapshot(since))
        elif action == "data":
            params = self._metagame_params(query)
            if params:
                fmt, days = params
                start, end = period_bounds(days)
                cache = metagame_cache(fmt)
                with metagame_lock:
                    data = build_metagame(cache, start, end)
                self._json(200, data)
        elif action == "decklist":
            fmt = query.get("format", "")
            try:
                event_id = int(query.get("event_id", ""))
                deck_id = int(query["deck_id"]) if query.get("deck_id") else None
            except ValueError:
                event_id = 0
            if fmt not in videre.formats() or not event_id:
                self._json(400, {"error": "Send 'format' and 'event_id'."})
                return
            try:
                decklist = fetch_decklist(fmt, event_id, deck_id, query.get("player", ""))
            except RuntimeError as e:
                self._json(200, {"decklist": None, "error": str(e)})
            else:
                # Card types group the list; without them the page shows a plain main/sideboard list.
                cards = None
                if decklist:
                    names = [n for _, n in decklist["main"] + decklist["side"]]
                    try:
                        cards = card_info(names)
                    except (requests.RequestException, ValueError):
                        cards = None
                    if cards:
                        prefetch_card_images([c.get("id", "") for c in cards.values()])
                self._json(200, {"decklist": decklist, "cards": cards, "error": None if decklist else "Decklist not found."})
        else:
            self._respond(404, b"Not found", "text/plain")

    def _read_json(self) -> dict:
        length = int(self.headers.get("Content-Length", 0))
        return json.loads(self.rfile.read(length) or b"{}")

    def do_POST(self) -> None:
        if self.path == "/api/metagame/download":
            try:
                request = self._read_json()
            except ValueError:
                request = {}
            params = self._metagame_params({"format": request.get("format", ""), "days": request.get("days", 0)})
            if params:
                started = metagame_download.start(*params, check_only=bool(request.get("check_only")))
                self._json(200, {"started": started, **metagame_download.snapshot()})
            return
        if self.path == "/api/metagame/stop":
            metagame_download.stop()
            self._json(200, {"stopping": True})
            return
        # Other websites cannot send JSON here (CORS), so they cannot start downloads.
        if self.path == "/api/op-top-decks/update" and self.headers.get_content_type() == "application/json":
            self.rfile.read(int(self.headers.get("Content-Length", 0)))
            self._op_top_decks(refresh=True)
            return
        if self.path == "/api/lists":
            self._save_lists()
            return
        if self.path == "/api/search":
            self._search_store()
            return
        self._respond(404, b"Not found", "text/plain")

    def log_message(self, format: str, *args) -> None:  # silence the default request log
        pass


class ExclusiveServer(ThreadingHTTPServer):
    # On Windows, address reuse lets two programs bind the same port.
    allow_reuse_address = False

    def handle_error(self, request, client_address) -> None:
        # The browser closed the connection before the answer was sent: it no longer wants it
        # (pointing at another card while a picture downloads, leaving the page). Nothing to report.
        if isinstance(sys.exc_info()[1], (ConnectionAbortedError, ConnectionResetError, BrokenPipeError)):
            return
        super().handle_error(request, client_address)


# =============================================================================
# Website (GitHub Pages)
# =============================================================================
# `python tcg_tools.py --build-site _site` downloads what is new for every format, then
# writes the pages (the home page, MTGO Meta, MTG Want Gen, and previews of the others) and
# the metagame data as plain files. A GitHub workflow runs it every day
# (.github/workflows/metagame.yml).

def best_runs(data: dict) -> list[list]:
    """Each archetype's sample decklist: its best run in the period, picked as the page does."""
    best: dict[int, tuple] = {}
    for d in data["decks"]:  # in the page's order: of equal runs, the first wins
        score = (d[3] - d[4] + d[5] * 0.5, d[0])
        if d[1] not in best or score > best[d[1]][0]:
            best[d[1]] = (score, d)
    return [d for _, d in best.values()]


def _write_json(path: Path, data: dict) -> None:
    path.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")


def merge_saved_data(folder: Path) -> None:
    """Add the data saved in another copy of the data folder (the website's last run)."""
    for path in sorted((folder / "metagame").glob("*.json")):
        try:
            other = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not other.get("format"):
            continue
        cache = metagame_cache(other["format"])
        with metagame_lock:
            cache.merge(other)
            cache.save()
        print(f"Added the saved data of {other['format']} from {path}.", flush=True)
    cards = folder / "cards.json"
    if cards.exists():
        try:
            merge_cards(json.loads(cards.read_text(encoding="utf-8")))
        except (OSError, ValueError):
            pass


def build_site(out: Path, update: bool = True) -> int:
    """Write the website to `out`; with update, download what is new for every format first."""
    stamp = datetime.now(timezone.utc).isoformat(timespec="seconds")
    formats = videre.formats()
    problems: list[str] = []
    if update:
        for fmt in formats:
            print(f"{fmt}: downloading what is new", flush=True)
            try:
                metagame_download.run_now(fmt, MAX_PERIOD_DAYS)
            except Exception as e:  # keep the other formats and what was downloaded
                problems.append(f"{fmt}: {e}")
                print(f"  Error: {e}", flush=True)

    data_dir = out / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    shown = []
    for fmt in formats:
        cache = metagame_cache(fmt)
        if not cache.data["events"]:
            continue
        shown.append(fmt)
        for days in PERIOD_OPTIONS:
            start, end = period_bounds(days)
            with metagame_lock:
                data = build_metagame(cache, start, end)
            samples = {}
            for d in best_runs(data):
                event_id = data["events"][d[0]][0]
                try:
                    deck = fetch_decklist(fmt, event_id, d[6], d[2])
                except RuntimeError as e:
                    problems.append(f"{fmt}: decklist of {d[2]} in event {event_id}: {e}")
                    deck = None
                if deck:
                    key = f"{event_id}|{'' if d[6] is None else d[6]}|{d[2]}"
                    samples[key] = {"main": deck["main"], "side": deck["side"]}
            names = sorted({n for s in samples.values() for _, n in s["main"] + s["side"]})
            try:
                info = card_info(names)
            except (requests.RequestException, ValueError) as e:
                problems.append(f"{fmt}: card types from Scryfall: {e}")
                info = {}
            data["samples"] = samples
            data["cards"] = {n: {k: c[k] for k in ("group", "cost", "mv", "img") if k in c} for n, c in info.items()}
            data["updated"] = stamp
            _write_json(data_dir / f"{fmt.lower()}-{days}.json", data)
        print(f"{fmt}: website data written", flush=True)
    _write_json(data_dir / "formats.json", {"formats": shown, "downloaded": shown, "updated": stamp})

    (out / "screenshots").mkdir(exist_ok=True)
    (out / "home-images").mkdir(exist_ok=True)
    for page, file in SITE_FILES.items():
        if page != "/" and home_image(page):
            shutil.copy(HOME_IMAGES_DIR / home_image(page), out / "home-images")
        html = home_page(static=True) if page == "/" else PAGES[page]
        if page in LOCAL_PAGES:
            html = preview_page(page)
            shutil.copy(SCREENSHOTS_DIR / SCREENSHOTS[page], out / "screenshots")
        name = "index.html" if file == "./" else file
        (out / name).write_text(render_page(html, page, static=True, meta=site_meta(page, shown)), encoding="utf-8")
    # The list of pages for search engines (give its address in Google Search Console).
    # The views inside MTGO Meta (#pauper, #pauper/ruby-storm) are one page to them.
    urls = "".join(f"  <url><loc>{site_url(p)}</loc>"
                   f"<lastmod>{stamp[:10]}</lastmod></url>\n" for p in SITE_FILES)
    (out / "sitemap.xml").write_text('<?xml version="1.0" encoding="UTF-8"?>\n'
                                     '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
                                     f"{urls}</urlset>\n", encoding="utf-8")
    (out / "sw.js").write_text(SERVICE_WORKER, encoding="utf-8")
    (out / ".nojekyll").write_text("", encoding="utf-8")  # plain files, no Jekyll

    size = sum(p.stat().st_size for p in out.rglob("*") if p.is_file())
    print(f"Website written to {out} ({size / 1e6:.1f} MB), formats: {', '.join(shown) or 'none'}.", flush=True)
    for p in problems:
        print(f"Problem: {p}", flush=True)
    return 0


def main() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=f"{APP_NAME}: the program, or the website's files")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--no-browser", action="store_true", help="do not open the browser")
    parser.add_argument("--site-pages", action="store_true",
                        help="make the website's pages (MTGO Meta and MTG Want Gen) work here, not the local ones")
    parser.add_argument("--build-site", metavar="DIR",
                        help="download what is new for every format, then write the website to DIR")
    parser.add_argument("--no-update", action="store_true",
                        help="with --build-site: use only the data already saved")
    parser.add_argument("--merge-from", metavar="DIR",
                        help="with --build-site: first add the data saved in DIR (a copy of the data folder)")
    args = parser.parse_args()
    if args.build_site:
        if args.merge_from:
            merge_saved_data(Path(args.merge_from))
        sys.exit(build_site(Path(args.build_site), update=not args.no_update))

    if args.site_pages:
        Handler.previews = LOCAL_PAGES

    url = f"http://localhost:{args.port}"
    try:
        server = ExclusiveServer(("127.0.0.1", args.port), Handler)
    except OSError:
        # Already running on this port: just show its page.
        print(f"The program is already running at {url}.")
        if not args.no_browser:
            webbrowser.open(url)
        return

    if not LISTS_PATH.exists():  # so that it can also be edited by hand
        try:
            save_lists(DEFAULT_LISTS)
        except OSError as e:
            print(f"Could not create {LISTS_PATH.name}: {e}")

    print(APP_NAME)
    print(f"The page opens in the browser at {url}")
    print("To quit, close this window (or press Ctrl+C).")
    if not args.no_browser:
        threading.Timer(0.5, webbrowser.open, args=(url,)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")


if __name__ == "__main__":
    main()
