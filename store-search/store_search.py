"""Store search: the price and stock of a card list across online stores, compared with
the Liga minimum (LigaMagic).

Made for players in Brazil, to avoid paying for shipping: search the stores near you and
see whether it pays to buy there, a bit more expensive but without shipping, or to buy
on LigaMagic, cheaper but paying for shipping.

Usage:
    python store_search.py                    # opens the page in the browser
    python store_search.py --port 9000 --no-browser

The program starts a local server (reachable only from this machine) that serves the page
and runs the searches. A browser alone cannot read the store pages because of CORS, so
Python does that part.

The store and card lists are kept in saved-lists.json, next to this file. Change them with
the "Save lists" button on the page or by editing the file; delete it to go back to the
default lists.

Supported stores share the same card game e-commerce platform
(``?view=ecom/itens`` and ``?view=ecom/item`` pages).

Dependencies: pip install requests beautifulsoup4 protego
"""

from __future__ import annotations

import argparse
import html
import json
import re
import sys
import threading
import time
import webbrowser
from dataclasses import asdict, dataclass
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urljoin, urlsplit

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
# Page (HTML, CSS and JavaScript)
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

APP_NAME = "Store search"

# =============================================================================
# Saved lists
# =============================================================================
# Each user's own store and card lists, out of git.

LISTS_FILE = Path(__file__).resolve().parent / "saved-lists.json"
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
    LISTS_FILE.write_text(json.dumps(lists, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def load_lists() -> tuple[dict[str, list[str]], str]:
    """The saved lists (the defaults if there is no file) and a message if the file is unusable."""
    try:
        return clean_lists(json.loads(LISTS_FILE.read_text(encoding="utf-8-sig"))), ""
    except FileNotFoundError:
        return DEFAULT_LISTS, ""
    except (OSError, ValueError) as e:
        return DEFAULT_LISTS, f"Could not read {LISTS_FILE.name}, showing the default lists: {e}"


def render_page(page: str) -> str:
    """Fill in the shared style, the top bar and the saved lists."""
    nav = f'<header class="topbar"><a class="brand" href="/">{APP_NAME}</a></header>'
    lists, problem = load_lists()
    page = page.replace("/*SHARED_CSS*/", SHARED_CSS).replace("<!--NAV-->", nav)
    values = {
        "SITES": "\n".join(lists["sites"]),
        "CARDS": "\n".join(lists["cards"]),
        "LISTS_PROBLEM": problem,
    }
    # One pass, so that text inside a list is never taken for a placeholder.
    return re.sub(r"<!--(SITES|CARDS|LISTS_PROBLEM)-->", lambda m: html.escape(values[m[1]]), page)


SEARCH_PAGE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Store search</title>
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
        if urlsplit(self.path).path in ("/", "/index.html", "/store-search"):  # older address still works
            self._respond(200, render_page(SEARCH_PAGE).encode("utf-8"), "text/html; charset=utf-8")
        else:
            self._respond(404, b"Not found", "text/plain")

    def _save_lists(self) -> None:
        # Other websites cannot send JSON here (CORS), so they cannot change the lists.
        if self.headers.get_content_type() != "application/json":
            self._json(415, {"error": "Send the lists as application/json."})
            return
        try:
            length = int(self.headers.get("Content-Length", 0))
            save_lists(clean_lists(json.loads(self.rfile.read(length))))
        except ValueError as e:
            self._json(400, {"error": f"Invalid lists: {e}"})
        except OSError as e:
            self._json(500, {"error": f"Could not write {LISTS_FILE.name}: {e}"})
        else:
            self._json(200, {"error": None})

    def do_POST(self) -> None:
        if self.path == "/api/lists":
            self._save_lists()
            return
        if self.path != "/api/search":
            self._respond(404, b"Not found", "text/plain")
            return
        try:
            length = int(self.headers.get("Content-Length", 0))
            request = json.loads(self.rfile.read(length) or b"{}")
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

    def handle_error(self, request, client_address) -> None:
        # The browser closed the connection before the answer was sent. Nothing to report.
        if isinstance(sys.exc_info()[1], (ConnectionAbortedError, ConnectionResetError, BrokenPipeError)):
            return
        super().handle_error(request, client_address)


def main() -> None:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=f"{APP_NAME}: card prices and stock across online stores")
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

    if not LISTS_FILE.exists():  # so that it can also be edited by hand
        try:
            save_lists(DEFAULT_LISTS)
        except OSError as e:
            print(f"Could not create {LISTS_FILE.name}: {e}")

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
