"""TCG Tools: card game helpers in a single file.

Pages:
    /               home, choose a tool
    /store-search   search card prices and stock across online stores
    /showcase       build one image with the pictures of a card list

Usage:
    python tcg_tools.py                    # opens the page in the browser
    python tcg_tools.py --port 9000 --no-browser

The program starts a local server (reachable only from this machine) that
serves the pages and runs the store searches. A browser alone cannot read the
store pages because of CORS, so Python does that part.

Supported stores share the same card game e-commerce platform
(``?view=ecom/itens`` and ``?view=ecom/item`` pages).

Dependencies: pip install requests beautifulsoup4 protego
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import threading
import time
import webbrowser
from dataclasses import asdict, dataclass
from datetime import date, datetime, timedelta
from pathlib import Path
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urljoin, urlsplit

import requests
from bs4 import BeautifulSoup, Tag
from protego import Protego

# =============================================================================
# Store search
# =============================================================================

USER_AGENT = "scrape-tcg/0.1 (+personal use)"
TIMEOUT = 30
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

    def __init__(self, user_agent: str = USER_AGENT, delay: float = REQUEST_DELAY) -> None:
        self.session = requests.Session()
        self.session.headers.update({"User-Agent": user_agent, "Accept-Language": "pt-BR,pt;q=0.9"})
        self.delay = delay
        self._robots: dict[str, Protego] = {}
        self._last_request: dict[str, float] = {}
        self._site_delay: dict[str, float] = {}  # slower delay for stores that sent a 429

    def _robots_for(self, origin: str) -> Protego:
        if origin not in self._robots:
            try:
                resp = self.session.get(urljoin(origin, "/robots.txt"), timeout=TIMEOUT)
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
            resp = self.session.get(url, params=params, timeout=TIMEOUT)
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
M_ID, M_ROUND, M_PLAYER, M_OPPONENT, M_RESULT, M_RECORD, M_BYE, M_DECK, M_DECK_ID, M_OPP_DECK = range(10)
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
        os.replace(tmp, self.path)  # never leaves a half-written file behind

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
                 games won by A, games won by B]; -1 = unknown deck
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
            match_list.append([ei, m[M_ROUND], archetype(m[M_DECK]), archetype(m[M_OPP_DECK]), m[M_RESULT], won, lost])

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
        stored = cache.data["decklists"].get(str(deck_id)) if deck_id else None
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
NAV_LINKS = [("/store-search", "Store search"), ("/showcase", "Showcase"), ("/metagame", "Metagame")]


def render_page(html: str, path: str) -> str:
    """Fill in the shared style and the top menu, marking the current page.

    The app name is added to the end of every page title ("Card search | TCG Tools").
    """
    links = "".join(
        f'<a href="{href}"{" class=\"active\"" if href == path else ""}>{label}</a>' for href, label in NAV_LINKS
    )
    nav = f'<header class="topbar"><a class="brand" href="/">{APP_NAME}</a><nav>{links}</nav></header>'
    return (
        html.replace("/*SHARED_CSS*/", SHARED_CSS)
        .replace("<!--NAV-->", nav)
        .replace("</title>", f" | {APP_NAME}</title>", 1)
    )


HOME_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Home</title>
<style>
/*SHARED_CSS*/
  .tools { display: grid; grid-template-columns: repeat(auto-fill, minmax(280px, 1fr)); gap: 16px; }
  .tool { display: block; background: var(--card); border: 1px solid var(--border); border-radius: 8px; padding: 20px;
          color: var(--text); text-decoration: none; }
  .tool:hover { border-color: var(--accent); background: var(--hover); }
  .tool h2 { color: var(--accent); }
  .tool p { margin: 0; color: var(--muted); }
</style>
</head>
<body>
<!--NAV-->
<main>
  <h1>TCG Tools</h1>
  <p class="hint">Choose a tool.</p>
  <div class="tools">
    <a class="tool" href="/store-search">
      <h2>Store search</h2>
      <p>Search the price and stock of a card list across online stores, and compare with the Liga minimum.</p>
    </a>
    <a class="tool" href="/showcase">
      <h2>Showcase</h2>
      <p>Build one image with the pictures and quantities of a card list, ready to share as a want list.</p>
    </a>
    <a class="tool" href="/metagame">
      <h2>Metagame</h2>
      <p>Non-mirror win rate of each archetype in MTGO Challenges of any format, over the period you pick.</p>
    </a>
  </div>
</main>
</body>
</html>
'''



SEARCH_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Card search</title>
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
        <textarea id="sites" spellcheck="false">https://www.epicone.com.br
https://www.epicgamesantos.com.br
https://www.bolovogames.com.br
https://www.arenageektcg.com.br</textarea>
      </div>
      <div>
        <label for="cards">Cards <span class="hint">one per line, full or partial name</span></label>
        <textarea id="cards" spellcheck="false">counterspell
dispel</textarea>
      </div>
    </div>
    <div class="actions">
      <button id="search">Search</button>
      <button id="stop" class="secondary hidden">Stop</button>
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

$("search").addEventListener("click", searchAll);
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


# Showcase: builds one image with the pictures of a Magic card list (from
# Scryfall, which allows browser access) and the quantity of each card.
SHOWCASE_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Card showcase</title>
<style>
/*SHARED_CSS*/
  main { max-width: 1280px; }
  .bar { display: flex; gap: 12px; flex-wrap: wrap; align-items: end; margin-top: 12px; }
  .bar label { margin-bottom: 4px; }
  textarea { min-height: 180px; }
  #status { margin: 12px 0 0; color: var(--muted); }
  .frame { overflow: auto; }
  #out { display: block; max-width: 100%; height: auto; }
</style>
</head>
<body>
<!--NAV-->
<main>
  <h1>Card showcase</h1>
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

  const norm = (s) => s.toLowerCase().normalize("NFD").replace(/[\u0300-\u036f]/g, "").replace(/\s+/g, " ").trim();
  const ident = (e) => e.set && e.num ? { set: e.set, collector_number: e.num } : e.set ? { name: e.name, set: e.set } : { name: e.name };
  const matches = (c, e) => e.set && e.num
    ? c.set === e.set && String(c.collector_number).toLowerCase() === e.num.toLowerCase()
    : [c.name, ...c.name.split(" // ")].some((n) => norm(n) === norm(e.name));

  async function fetchCards(entries) {
    for (let i = 0; i < entries.length; i += 75) {
      const chunk = entries.slice(i, i + 75);
      statusEl.textContent = `Searching Scryfall (${Math.min(i + 75, entries.length)}/${entries.length})…`;
      const res = await fetch("https://api.scryfall.com/cards/collection", {
        method: "POST",
        headers: { "Content-Type": "application/json", "Accept": "application/json" },
        body: JSON.stringify({ identifiers: chunk.map(ident) }),
      });
      if (!res.ok) throw new Error(`Scryfall answered with error ${res.status}`);
      const pool = [...((await res.json()).data || [])];
      for (const e of chunk) {
        const k = pool.findIndex((c) => matches(c, e));
        if (k >= 0) { e.card = pool[k]; pool.splice(k, 1); }
      }
      if (i + 75 < entries.length) await new Promise((r) => setTimeout(r, 120));
    }
  }

  const imgUrl = (c) => { const u = c.image_uris || (c.card_faces && c.card_faces[0].image_uris); return u ? (u.large || u.normal) : null; };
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
        const url = e.card && imgUrl(e.card);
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
      a.href = URL.createObjectURL(blob); a.download = "cards." + ext;
      document.body.appendChild(a); a.click(); a.remove();
      setTimeout(() => URL.revokeObjectURL(a.href), 5000);
      statusEl.textContent = `${prev} File downloaded: cards.${ext}, ${fmtMB(blob.size)}.`;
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
<title>Challenge metagame</title>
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
  .res li { margin: 0 0 6px; }
  .cols { display: grid; grid-template-columns: repeat(auto-fit, minmax(230px, 1fr)); gap: 4px 30px; }
  .cols h3 { font-size: 15px; margin: 0 0 6px; }
  .cols ul { list-style: none; padding: 0; margin: 0; }
  .cols li { display: flex; gap: 10px; padding: 3px 0; border-bottom: 1px dotted var(--border); }
  .cols li b { min-width: 1.6em; text-align: right; font-variant-numeric: tabular-nums; }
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
  <h1>Challenge metagame</h1>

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
        <div class="seg" id="t8"><button data-v="1">With Top 8</button><button data-v="0">Swiss only</button></div>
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
    </div>
    <div>
      <h3>Where the data comes from</h3>
      <p>Round-by-round matches and decklists: the <a href="https://api.videreproject.com" target="_blank" rel="noopener">Videre Project public API</a>, which reads results straight from the MTGO client. Archetype names: Videre's <code>deck_name</code> field. Downloads are kept in the program's <code>data/metagame</code> folder.</p>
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
const MONTHS = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
const fmtDate = (iso) => { const [y, m, d] = iso.split('-'); return `${MONTHS[+m - 1]} ${+d}, ${y}`; };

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
const S = { format: readPref('format', 'Pauper'), days: PERIODS.includes(savedDays) ? savedDays : 30, top8: readPref('top8', '1') === '1',
            min: +readPref('min', 20), sort: readPref('sort', 'share'), q: '' };

let D = null;      // data of the selected format and period, from /api/metagame/data
let C = null;      // totals computed from D
const decklists = new Map();

// ---- totals ------------------------------------------------------------------
function compute() {
  const nA = D.archetypes.length;
  const arch = Array.from({ length: nA }, (_, i) => ({ i, name: D.archetypes[i], slug: slug(D.archetypes[i]), decks: 0, w: 0, l: 0, gw: 0, gl: 0, vs: new Map(), mir: 0 }));
  let total = 0, known = 0, mirrors = 0, unknown = 0;
  for (const [e, r, a, b, res, ga, gb] of D.matches) {
    if (!S.top8 && r > D.events[e][4]) continue;
    total++;
    if (a < 0 || b < 0) { unknown++; continue; }
    if (a === b) { mirrors++; arch[a].mir++; continue; }
    if (res === 2) continue;
    known++;
    const [wa, wb] = res === 1 ? [1, 0] : [0, 1];
    for (const [x, y, w, gx, gy] of [[a, b, wa, ga, gb], [b, a, wb, gb, ga]]) {
      const o = arch[x];
      o.w += w; o.l += 1 - w; o.gw += gx; o.gl += gy;
      const v = o.vs.get(y) || { w: 0, l: 0 };
      v.w += w; v.l += 1 - w; o.vs.set(y, v);
    }
  }
  for (const d of D.decks) arch[d[1]].decks++;
  const nDecks = D.decks.length;
  for (const o of arch) {
    o.n = o.w + o.l; o.wr = o.n ? o.w / o.n : 0;
    [o.lo, o.hi] = wilson(o.w, o.n);
    o.share = nDecks ? o.decks / nDecks : 0;
    o.gwr = o.gw + o.gl ? o.gw / (o.gw + o.gl) : 0;
  }
  const field = arch.filter((o) => o.decks > 0).sort((a, b) => b.decks - a.decks).slice(0, FIELD_SIZE);
  for (const o of arch) o.field = o.n ? vsField(o, field) : null;
  C = { arch, field, total, known, mirrors, unknown, nDecks, nEvents: D.events.length };
}

// ---- side list ---------------------------------------------------------------
function sideList() {
  const q = S.q.trim().toLowerCase();
  const rows = C ? C.arch.filter((o) => o.decks > 0 && (!q || o.name.toLowerCase().includes(q))) : [];
  const current = location.hash.slice(3);
  const byField = S.sort === 'field';
  const row = (o) => {
    const f = o.field, ok = o.n >= S.min;
    const val = byField ? (f ? pct(f.e, 0) : '–') : (o.n ? pct(o.wr, 0) : '–');
    const c = !ok ? 'even' : byField ? (f ? cls(f.lo, f.hi) : 'even') : cls(o.lo, o.hi);
    return `<li><a href="#d-${o.slug}" ${o.slug === current ? 'aria-current="true"' : ''} class="${ok ? '' : 'lo'}">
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
    <p class="intro">${esc(D.format)} Challenges from ${fmtDate(D.window.from)} to ${fmtDate(D.window.to)}${S.top8 ? ', including the Top 8' : ', Swiss rounds only'}. Match win rate excluding mirrors, for decks with ${S.min}+ matches.</p>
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
    <tbody>${el.map((o) => `<tr><td><a href="#d-${o.slug}">${esc(o.name)}</a></td><td class="n">${pct(o.share)}</td><td class="n">${o.n}</td><td class="n">${o.w}-${o.l}</td><td class="n ${cls(o.lo, o.hi)}"><b>${pct(o.wr)}</b></td><td>${ciBar(o)}</td><td class="n ${cls(o.field.lo, o.field.hi)}" title="95% interval ${range(o.field.lo, o.field.hi)}">${pct(o.field.e)}</td></tr>`).join('') || `<tr><td colspan="7" class="small">No deck reached ${S.min} matches. Try a lower minimum sample or a longer period.</td></tr>`}</tbody></table></div>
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
  const x0 = Math.log(Math.max(0.003, Math.min(...xs, 0.01) * 0.8)), x1 = Math.log(Math.max(...xs, 0.05) * 1.25);
  const ys = el.flatMap((o) => [o.lo, o.hi]);
  const y0 = Math.min(0.35, Math.floor(Math.min(...ys, 0.45) * 20) / 20), y1 = Math.max(0.65, Math.ceil(Math.max(...ys, 0.55) * 20) / 20);
  const X = (v) => m.l + ((Math.log(Math.max(v, 1e-4)) - x0) / (x1 - x0)) * (W - m.l - m.r);
  const Y = (v) => m.t + ((y1 - v) / (y1 - y0)) * (H - m.t - m.b);
  let g = '';
  for (let y = y0; y <= y1 + 1e-9; y += 0.05) g += `<line x1="${m.l}" x2="${W - m.r}" y1="${Y(y)}" y2="${Y(y)}" stroke="var(--border)" ${Math.abs(y - 0.5) < 1e-9 ? 'stroke-width="2"' : ''}/><text x="${m.l - 6}" y="${Y(y) + 4}" text-anchor="end">${Math.round(y * 100)}%</text>`;
  for (const t of [0.005, 0.01, 0.02, 0.05, 0.1, 0.2]) if (Math.log(t) >= x0 && Math.log(t) <= x1) g += `<text x="${X(t)}" y="${H - 26}" text-anchor="middle">${String(t * 100)}%</text>`;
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
  for (const o of ord) {
    if (!labeled.has(o.i)) continue;
    const cx = X(o.share), cy = Y(o.wr), w = o.name.length * 6.6 + 4;
    let lx = cx + 8, anchor = 'start';
    if (lx + w > W - m.r) { lx = cx - 8; anchor = 'end'; }
    const bx = anchor === 'start' ? lx : lx - w;
    let ly = cy + 4;
    for (let k = 0; k < 6 && boxes.some((b) => bx < b[0] + b[2] && bx + w > b[0] && Math.abs(ly - b[1]) < 14); k++) ly += k % 2 ? -14 * (k + 1) : 14 * (k + 1);
    boxes.push([bx, ly, w]);
    g += `<a href="#d-${o.slug}"><text class="lab" x="${lx}" y="${ly}" text-anchor="${anchor}">${esc(o.name)}</text></a>`;
  }
  g += '<circle id="hl" r="8" fill="none" stroke="var(--text)" stroke-width="2" visibility="hidden"/>';
  svg.setAttribute('viewBox', `0 0 ${W} ${H}`);
  svg.innerHTML = g;
  hideTip();
  if (!svg.dataset.bound) {
    svg.dataset.bound = '1';
    svg.addEventListener('pointermove', (ev) => { const d = nearestDot(ev); d ? showTip(d) : hideTip(); });
    svg.addEventListener('pointerleave', hideTip);
    svg.addEventListener('click', (ev) => { if (ev.target.closest('a')) return; const d = nearestDot(ev); if (d) location.hash = '#d-' + d.o.slug; });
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
  if (!o) { $('#view').innerHTML = '<p>This deck has no data in the selected format and period. <a href="#">Back to the overview</a>.</p>'; return; }
  const vs = [...o.vs.entries()].map(([j, v]) => { const n = v.w + v.l, [lo, hi] = wilson(v.w, n); return { name: C.arch[j].name, slug: C.arch[j].slug, w: v.w, l: v.l, n, wr: v.w / n, lo, hi }; }).sort((a, b) => b.n - a.n || b.wr - a.wr);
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
      ${k ? `<p class="small">Costliest matchup: <a href="#d-${k.b.slug}">${esc(k.b.name)}</a> (${pct(k.b.share)} of decklists, ${pct(k.wr, 0)} in ${k.n} match${k.n === 1 ? '' : 'es'}).</p>` : ''}
      <p class="small">Matchups with few matches count close to even: each gets 10 extra matches at 50%.</p>
    </div>`;
  }
  const mine = D.decks.filter((d) => d[1] === o.i);
  const finishes = [...mine].sort((a, b) => b[5] - a[5] || (b[3] - b[4]) - (a[3] - a[4]) || b[0] - a[0]).slice(0, 8);
  // Sample decklist: the best run in the period (most recent on a tie).
  const best = [...mine].sort((a, b) => (b[3] - b[4] + b[5] * 0.5) - (a[3] - a[4] + a[5] * 0.5) || b[0] - a[0])[0];
  $('#view').innerHTML = `
    <p class="small"><a href="#">Overview</a> / ${esc(o.name)}</p>
    <h2 class="lead">${esc(o.name)}</h2>
    <div class="kpi">
      <div><span class="num ${lowSample ? 'even' : cls(o.lo, o.hi)}">${o.n ? pct(o.wr) : '–'}</span><small>non-mirror win rate</small></div>
      <div><span class="num">${o.w}-${o.l}</span><small>wins and losses</small></div>
      <div><span class="num">${pct(o.share)}</span><small>of decklists (${o.decks})</small></div>
      <div><span class="num">${o.gw + o.gl ? pct(o.gwr) : '–'}</span><small>game win rate</small></div>
    </div>
    ${fieldHtml}
    <p class="verdict">${esc(verdictText)}</p>
    <h2 class="sec">Matchups</h2>
    <div class="scroll"><table><thead><tr><th>Opponent</th><th class="n">Matches</th><th class="n">W-L</th><th class="n">Win rate</th><th>95% interval</th></tr></thead>
    <tbody>${vs.map((v) => `<tr><td><a href="#d-${v.slug}">${esc(v.name)}</a></td><td class="n">${v.n}</td><td class="n">${v.w}-${v.l}</td><td class="n ${cls(v.lo, v.hi)}">${pct(v.wr, 0)}</td><td>${ciBar(v)}</td></tr>`).join('') || '<tr><td colspan="5">No matchups in this period.</td></tr>'}</tbody></table></div>
    <p class="small">Mirrors in this period: ${o.mir}. Matchups with few matches have wide intervals: a 3-0 does not mean much.</p>
    <h2 class="sec">Best finishes</h2>
    <ul class="res">${finishes.map((d) => { const e = D.events[d[0]]; return `<li><b>${esc(d[2])}</b>: ${d[3]}-${d[4]}${d[5] ? ', Top 8' : ''} in the Challenge ${e[2]} on ${fmtDate(e[1])}</li>`; }).join('') || '<li>None in this period.</li>'}</ul>
    <div id="decklist"></div>`;
  if (best) showDecklist(o, best);
}

async function showDecklist(o, d) {
  const e = D.events[d[0]];
  const box = $('#decklist');
  const header = `<h2 class="sec">Sample decklist</h2>
    <p class="small">${esc(d[2])}, ${d[3]}-${d[4]} in the Challenge ${e[2]} on ${fmtDate(e[1])} (the archetype's best run in the period).</p>`;
  const key = `${D.format}|${e[0]}|${d[6]}|${d[2]}`;
  if (!decklists.has(key)) {
    box.innerHTML = header + '<p class="small">Loading decklist…</p>';
    try {
      const params = new URLSearchParams({ format: D.format, event_id: e[0], deck_id: d[6] ?? '', player: d[2] });
      const r = await (await fetch('/api/metagame/decklist?' + params)).json();
      decklists.set(key, r.decklist ? r.decklist : { error: r.error || 'Decklist not found.' });
    } catch (err) {
      decklists.set(key, { error: err.message });
    }
  }
  const target = $('#decklist');
  if (!target || location.hash.slice(3) !== o.slug) return; // the user moved on
  const L = decklists.get(key);
  if (L.error) { target.innerHTML = header + `<p class="small">Could not load the decklist: ${esc(L.error)}</p>`; decklists.delete(key); return; }
  const lst = (arr) => `<ul>${arr.map(([q, n]) => `<li><b>${q}</b><span>${esc(n)}</span></li>`).join('')}</ul>`;
  target.innerHTML = header.replace('</p>', ' <button class="secondary" id="cp">Copy decklist</button></p>')
    + `<div class="cols"><div><h3>Main (${L.main.reduce((s, c) => s + c[0], 0)})</h3>${lst(L.main)}</div><div><h3>Sideboard (${L.side.reduce((s, c) => s + c[0], 0)})</h3>${lst(L.side)}</div></div>`;
  $('#cp').addEventListener('click', async (ev) => {
    const txt = L.main.map(([q, n]) => `${q} ${n}`).join('\n') + '\n\n' + L.side.map(([q, n]) => `${q} ${n}`).join('\n');
    try { await navigator.clipboard.writeText(txt); ev.target.textContent = 'Copied'; } catch { ev.target.textContent = 'Could not copy'; }
  });
}

// ---- rendering -----------------------------------------------------------------
function render() {
  document.querySelectorAll('#per button').forEach((b) => b.setAttribute('aria-pressed', +b.dataset.v === S.days));
  document.querySelectorAll('#t8 button').forEach((b) => b.setAttribute('aria-pressed', (b.dataset.v === '1') === S.top8));
  $('#min').value = String(S.min);
  points = [];
  if (!D) { sideList(); return; }
  if (!D.events.length) {
    C = null;
    sideList();
    const cov = D.coverage;
    $('#view').innerHTML = cov.fetched
      ? `<p class="empty-state">No ${esc(D.format)} Challenges in the downloaded days of this period.</p>`
      : `<p class="empty-state">Nothing downloaded yet for ${esc(D.format)} in this period. Use the download button above.</p>`;
    return;
  }
  compute();
  sideList();
  const h = location.hash;
  if (h.startsWith('#d-')) deckPage(h.slice(3)); else overview();
  const sc = $('#sc'); if (sc) resizeObserver.observe(sc);
}

function renderCoverage() {
  const running = job && job.status === 'running';
  if (!D) return;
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
    const r = await fetch(`/api/metagame/data?format=${encodeURIComponent(S.format)}&days=${S.days}`);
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
$('#format').addEventListener('change', (e) => { S.format = e.target.value; savePref('format', S.format); D = null; loadData(); });
$('#per').addEventListener('click', (e) => { const v = e.target.dataset?.v; if (v) { S.days = +v; savePref('days', v); render(); loadData(); } });
$('#t8').addEventListener('click', (e) => { const v = e.target.dataset?.v; if (v) { S.top8 = v === '1'; savePref('top8', v); render(); } });
$('#min').addEventListener('change', (e) => { S.min = +e.target.value; savePref('min', e.target.value); render(); });
$('#srt').addEventListener('click', (e) => { const v = e.target.dataset?.v; if (v) { S.sort = v; savePref('sort', v); sideList(); } });
$('#q').addEventListener('input', (e) => { S.q = e.target.value; sideList(); });
// Opening a deck or the overview is a click by the user, so it starts at the top of the page.
addEventListener('hashchange', () => { render(); window.scrollTo({ top: 0 }); });

(async () => {
  try {
    const f = await (await fetch('/api/metagame/formats')).json();
    if (!f.formats.includes(S.format)) S.format = f.formats.includes('Pauper') ? 'Pauper' : f.formats[0];
    $('#format').innerHTML = f.formats.map((x) => `<option value="${esc(x)}"${x === S.format ? ' selected' : ''}>${esc(x)}${f.downloaded.includes(x) ? '' : ' (not downloaded)'}</option>`).join('');
  } catch (err) {
    $('#coverage').textContent = `Could not load the formats (${err.message}).`;
    return;
  }
  render();
  await loadData();
  // A download may be running already (for example, after reloading the page).
  const state = await (await fetch('/api/metagame/progress')).json();
  if (state.status === 'running') { showJob(state); poll(); }
})();
}
</script>
</body>
</html>
'''

# =============================================================================
# Local server
# =============================================================================

client = SiteClient()
search_lock = threading.Lock()  # one search at a time, to avoid overloading the stores


class Handler(BaseHTTPRequestHandler):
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
        pages = {"/": HOME_PAGE, "/index.html": HOME_PAGE, "/store-search": SEARCH_PAGE,
                 "/showcase": SHOWCASE_PAGE, "/metagame": METAGAME_PAGE}
        if path in pages:
            html = render_page(pages[path], path)
            self._respond(200, html.encode("utf-8"), "text/html; charset=utf-8")
        elif path.startswith("/api/metagame/"):
            self._metagame_get(path.removeprefix("/api/metagame/"), query)
        else:
            self._respond(404, b"Not found", "text/plain")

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
                self._json(200, {"decklist": decklist, "error": None if decklist else "Decklist not found."})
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
        if self.path != "/api/search":
            self._respond(404, b"Not found", "text/plain")
            return
        try:
            request = self._read_json()
            site, card = request["site"].strip(), request["card"].strip()
        except (ValueError, KeyError, AttributeError):
            self._json(400, {"error": "Invalid request: send 'site' and 'card'."})
            return

        store = store_name(site)
        try:
            with search_lock:
                result = search_card(client, site, card)
        except (BlockedError, UnsupportedPlatformError, RateLimitedError, PermissionError) as e:
            self._json(200, {"store": store, "offers": [], "error": str(e)})
        except requests.RequestException as e:
            self._json(200, {"store": store, "offers": [], "error": f"Failed to access {store}: {e}"})
        else:
            self._json(200, {"store": store, "error": None, **asdict(result)})

    def log_message(self, format: str, *args) -> None:  # silence the default request log
        pass


class ExclusiveServer(ThreadingHTTPServer):
    # On Windows, address reuse lets two programs bind the same port.
    allow_reuse_address = False


def main() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description="Card search page")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--no-browser", action="store_true", help="do not open the browser")
    args = parser.parse_args()

    url = f"http://localhost:{args.port}"
    try:
        server = ExclusiveServer(("127.0.0.1", args.port), Handler)
    except OSError:
        # Already running on this port: just show its page.
        print(f"The program is already running at {url}.")
        if not args.no_browser:
            webbrowser.open(url)
        return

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
