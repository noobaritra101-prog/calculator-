"""
christmas.py — Christmas 🎄 event for Anime Nexus
=================================================
Imports ONLY from config (never from deck.py / handlers.py) so both of
those files can import this one without a circular import.

What it adds
  • Cakes 🎂                  — event currency. Earned from the daily quests (/advent),
                               /cheer (cakes/treats), /stocking (shards/rare cake), and mini-games.
  • Christmas edition cards  — any global card with "🎄" in its name, or
                               event == "christmas". Flex / inline captions get the
                               "This is a christmas (🎄) edition card !" line.
  • Login event              — ONE 7-night event, claimed in christmas.html by watching ads
                               (Adsgram): night 1 = 1 ad -> 1,000 shards ... night 7 = 4 ads ->
                               random Christmas card + 3,000 shards (see LOGIN_EVENT).
                               Missed exactly ONE night? You can catch up: the next time you log in you
                               complete the missed night AND tonight together (ads of both nights).
                               /xmlogin shows the calendar and tonight's ad progress.
  • /advent                  — 5 daily quests (auto-assigned to everyone at 00:00 UTC) + advent-day progress (cake income for /xmstore).
  • /cheer                   — COMMUNITY command (group chats). Reply to a player's message with /cheer to
                               give them a random bag of 1-2 treats 🎂🍭🍫🍪🥛🧁 (2 is rare, see
                               TREAT_DOUBLE_CHANCE). Each giver can use it 3 times per 12h window. Limits: no self-treats, no bots, a receiver can get 3 treats per 12h
                               window, and the same person can't be treated twice by one giver within 12h.
                               🎂 is the main currency; 🍭🍫🍪🥛🧁 convert to 🎂 at /cakes (cakes -> shards only in /xmstore).
  • /stocking                — COMMUNITY command (group chats), twice a day (12h interval): Stocking Shelf game, pick 1 of 5 stockings;
                               2 coal (nothing), 2 Nexus Shards 💠, 1 rare cake 1-3 🎂. /cheer and /stocking have separate limits. Nothing is ever taken away.
                               (/xmasinfo explains the two commands.)
  • /xmstore, /cakes         — spend cakes (/candies alias also works). The Mystery Christmas Card is the last item.
  • Extra games (/xmgames lists them; admins: /xmgames on|off):
        group:  /snowball (reply, instant outcomes + Golden Snowball + Snow Truce),
                random CAROLS that drop in groups (type the phrase first)
        solo:   /chimney (5-house push-your-luck run, 24h cooldown, 2 soot strikes bust),
                /snowman (8-stage decoration collection via Search Snow + passive game drops),
                /cookies (30s/60s/120s gingerbread ovens with upfront dough cost & burn penalty),
                /fireplace (double or nothing with confirmation)
        They only run while the event is on; their data is stored under user["xg"] so /xmwipe removes it.
  • /xmcommands (/xmhelp)    — interactive categorized command guide
  • /christmas               — for EVERYONE: event clock, total cakes, Advent & Cakes buttons + Mini App button (admin controls are /stxm)
  • Web API                  — get_router() returns a FastAPI router used by christmas.html:
                               POST /christmas/state | /christmas/login | /christmas/buy | /christmas/quest
                               mount once:  app.include_router(christmas.get_router(), prefix="/api")
  • /christmas_lbd (/xmlbd)  — leaderboard with the event image; tabs: Top Cakes / Treats Given /
                               Treats Received / Advent Days / Login Nights.
  • Admin controls  /stxm    (owner + admins only; /christmas is the player command)
        /stxm on [days]          start everything (login + advent) — or resume if paused
        /stxm login on|off [d]   turn the 7-night login event on / off on its own
        /stxm advent on|off [d]  turn /advent quests + the Quests tab on / off on its own
                                      ("on" with no event running starts the event with ONLY that part)
        /stxm tot on|off         turn /cheer + /stocking on / off (they also need the event running)
        /stxm extend <days>      add days to the running event
        /stxm decrease [days]    remove days from the running event (default 1)
        /stxm pause              freeze the event; remaining time is kept
        /stxm status             state, day number, login/advent/tot/games switches, card counts
        /stxm off                end the event now
        /xcard on <db-id> [login|store|both]  mark an existing card as a Christmas card (+ reward pool)
        /xcard pool <db-id> login|store|both   move a Christmas card to the Login / Store pool
        /xcard off <db-id>       remove the mark
        /xcard list              list all Christmas cards
        /xpool                   button menu: choose Login / Store pool -> Add / Remove / List cards
  • Christmas cards can be sold, bought, traded and gifted, but can't be burned
    (see xm_locked(), now used for burn only).
  • Marking: upload the card as usual (/add_card), then /xcard on <db-id>.

Hooks (small edits in deck.py / handlers.py):
  christmas_flex_line(global_card)        -> caption suffix
  maybe_christmas_drop(db, pool, rarity)  -> kept as a no-op: drops are NOT boosted any more
  award_seize_candies(db, user, card)     -> kept as a no-op (returns 0): /seize gives no cakes
  xm_locked(db, card_id) / xm_lock_text(action) -> blocks burn only
  quest_progress(user_id, key, amount=1, db=None)  -> bump a daily quest
      keys: shards, versus_play, versus_win, guess, scramble, seize, mines,
            airdrop, roll, throw, burn, trade, store_buy, match, spin
  importing this module registers the commands on main_router.
"""
import asyncio
import hashlib
import hmac
import json
import random
import time
from datetime import datetime, timedelta, timezone
from html import escape as _esc
from urllib.parse import parse_qsl

from aiogram import BaseMiddleware, F
from aiogram.enums import ParseMode
from aiogram.filters import Command, CommandObject
from aiogram.types import (
    BufferedInputFile, CallbackQuery, InlineKeyboardButton, InlineKeyboardMarkup, InlineQueryResultPhoto,
    InputMediaPhoto, Message,
)

from config import (
    bot, main_router, ADMIN_IDS, SUPREME_OWNER_ID, ensure_user, load_db, save_db,
    format_rarity, is_ghost_banned, is_shadow_banned,
)

HTML = ParseMode.HTML


# ==========================================
# SETTINGS
# ==========================================
XM_EMOJI = "🎄"
XM_EVENT_KEY = "christmas"
DEFAULT_EVENT_DAYS = 9          # event length in UTC days (day 1 = the day it is started)

CANDY = "🎂"

# Cake & treat types: (emoji, name, value in 🎂, drop weight).
#   🎂 Cake is the MAIN currency: the store only spends 🎂. A 🎂 piece is worth exactly 1 🎂 and goes straight to the balance.
#   🍭🍫🍪🥛🧁 are collectible items kept in the player's treat bag; they can be converted to 🎂 at /cakes.
#   Turning 🎂 into Nexus Shards is only possible in the store (/xmstore exchange item).
# Average piece ~ 6 🎂 once converted, so a /cheer bag (1-2 pieces) is worth ~7 🎂 (quests add ~207/day, games fill the rest of the 350 cap).
CANDY_TYPES = [
    ("🎂", "Cake",        1, 40),
    ("🍭", "Candy Cane",  6, 25),
    ("🍫", "Chocolate",   8, 16),
    ("🍪", "Gingerbread", 10, 10),
    ("🥛", "Eggnog",      20, 6),
    ("🧁", "Cupcake",     30, 3),
]

# The ONE login event: 7 nights, each claimed in christmas.html after watching `ads` rewarded ads.
#   "shards": Nexus Shards   "card": random NON-Christmas card of that rarity
#   "xmcard": random Christmas card (from the Christmas pool; locked series are fine)
LOGIN_EVENT = (
    {"ads": 1, "shards": 1000},
    {"ads": 1, "card": "Basic 🃏"},
    {"ads": 2, "shards": 1500},
    {"ads": 2, "card": "Elite ⚓"},
    {"ads": 2, "shards": 2000},
    {"ads": 3, "card": "Divine ❄️"},
    {"ads": 4, "shards": 3000, "xmcard": ("Divine ❄️",)},
)
# The night(s) that pay a Christmas card (xmcard) can only be claimed on this UTC date (year, month, day).
# LOGIN_XMCARD_ONLY_ON_DAY = True  -> claimable ONLY on that day (a player who is not on that night by then loses it)
#                            False -> claimable from that day onward
LOGIN_XMCARD_DATE = (2026, 12, 25)
LOGIN_XMCARD_ONLY_ON_DAY = True
# Adsgram reward postback (create a rewarded block in the Adsgram dashboard and set its reward URL to):
#   https://<your-worker>/api/christmas/ads/reward?userid=[userId]&secret=<XM_AD_SECRET>   (&key=... also works)
XM_AD_SECRET = "Q3U2TToRyQ5kr_EY1BPVkf8pXnEzzlEb"   # same secret as ADSGRAM_REWARD_SECRET in deck.py
# Catch-up (see _catchup_open): once a player can no longer finish all nights at one night per day, they may
# claim the missed nights one after another on the same day, in order. Progress is never reset to night 1.

# /cheer (reply to a player, 3 uses per giver per 12h) and /stocking (2/day, 12h apart) — community (group chat) commands
TOT_COMMUNITY_ONLY = True        # False = also allow them in private chats
TREAT_WINDOW_HOURS = 12          # /cheer limits reset every N hours (12h windows from 00:00 UTC)
TREAT_DAILY_USES = 3             # /cheer: uses per giver per window
TREAT_RECEIVE_DAILY_MAX = 3      # /cheer: max treats one player can RECEIVE per window
TREAT_SAME_USER_HOURS = 12       # /cheer: a giver can't treat the same person again within N hours
TREAT_DOUBLE_CHANCE = 0.15       # /cheer: chance (0-1) that the bag holds 2 pieces instead of 1 (each rolled separately)
TRICK_SHARD_RANGE = (200, 500)   # /stocking: shards when you win, rounded to steps of 50
TRICK_COAL = 2                   # /stocking game board: stockings that hold coal (nothing)
TRICK_SHARD_STOCKINGS = 2        # ...stockings that hold Nexus Shards
TRICK_CANDY_STOCKINGS = 1        # ...stockings that hold the rare cake 🎂
TRICK_CANDY_RANGE = (1, 3)       # rare cake: 1-3 🎂 only
TRICK_DAILY_USES = 2             # /stocking: games per UTC day
TRICK_INTERVAL_HOURS = 12        # /stocking: wait between two games
COLLECTOR_BONUS = 100            # one-time bonus cakes for collecting every treat type at least once

# HIDDEN daily earning target (never shown to players). Quests are always paid in full; every other cake source
# (carols, snowball, search, chimney, cookies, snowman, stocking, fireplace, treats) shares what is left of a
# per-player, per-UTC-day ceiling of DAY_EARN_MAX (fixed, no random roll). Once it is used up, game rewards turn into
# Nexus Shards at OVERFLOW_SHARDS_PER_CAKE (same rate as the store exchange, so there is no arbitrage). 0 = pay nothing.
DAY_EARN_MAX = 350               # most cakes a player can earn per UTC day (quests + games)
DAY_EXTRA_FLOOR = 15             # games always keep at least this many cakes of room, even after a max quest roll
OVERFLOW_SHARDS_PER_CAKE = 5
# Smart pacing: game payouts are scaled so a player who plays through the day lands ON the cap at the end of the
# UTC day instead of burning it in the first hour (or ending far below it). Ahead of schedule -> smaller payouts,
# behind schedule -> bigger payouts (never above the remaining room, so the cap is never broken).
PACE_START_SHARE = 0.25          # share of the game budget that counts as "on schedule" from 00:00 UTC (no early penalty)
PACE_FULL_AT = 0.92              # fraction of the UTC day at which the on-schedule share reaches 100% (~22:00 UTC)
PACE_MIN_MULT = 0.60             # lowest payout multiplier (far ahead of schedule)
PACE_MAX_MULT = 1.25             # highest payout multiplier (far behind schedule)
PACE_AHEAD_SLOPE = 0.80          # how hard payouts shrink per 100% ahead of schedule
PACE_BEHIND_SLOPE = 0.50         # how much payouts grow per 100% behind schedule

# Mini App (christmas.html)
XM_WEBAPP_URL = ""               # https URL where christmas.html is hosted (optional)
XM_MINIAPP_LINK = "https://t.me/Animenx_bot/Christmas"   # direct Mini App link (works in groups and private chats)
XM_REQUIRE_INITDATA = True       # verify Telegram initData on every web API call

# Pricing is tuned to the 350/day cap (quests ~207 + games ~143).
# Store: key -> (label, price in cakes, per-user limit, kind, value)
#   kind: "shards" | "card" (value = rarity or None) | "xmcard" (value = rarity tuple)
STORE_ITEMS = {
    "sh500":  ("💠 500 Nexus Shards (exchange)",      100,  5, "shards", 500),                 # cakes -> shards
    "elite":  ("⚓ Random Elite Card",                 450,  3, "card",   "Elite ⚓"),          # unlocked-series, non-Christmas only
    "divine": ("❄️ Random Divine Card",               1800,  1, "card",   "Divine ❄️"),         # non-Christmas; ~5 full cap days (350/day)
    "xmcard": ("🎁 Mystery Christmas Card (🎄)",      2800,  1, "xmcard", ("Divine ❄️",)),     # ~8 full cap days (350/day); max 1; always last
}
# Items that stay locked until the player has enough advent days (see /advent).
STORE_REQ_ADVENT_DAYS = {}
# Items that can't be bought before a given UTC date: key -> (year, month, day).
STORE_AVAILABLE_FROM = {"xmcard": (2026, 12, 25)}

TREAT_LINES = [
    "A sweet treat, fresh from Santa's workshop.",
    "Someone left cookies out for Santa.",
    "A little holiday cheer, just for you.",
    "Straight from the Christmas stocking.",
]
TRICK_LINES = [
    "The stockings are hung with care.",
    "Something rustles by the fireplace.",
    "Santa is watching. Choose carefully.",
]
TRICK_WIN_LINES = [
    "The stocking is stuffed with shiny shards!",
    "A reindeer dropped something shiny.",
    "Santa smiled on you this time.",
]
TRICK_LOSE_LINES = [
    "Coal! Santa says try being nicer.",
    "Empty. Just a lump of coal.",
    "Naughty list! The coal stays with you.",
]


# ==========================================
# HELPERS (importable from deck.py / handlers.py)
# ==========================================
def is_christmas_card(global_card: dict) -> bool:
    if not isinstance(global_card, dict):
        return False
    return global_card.get("event") == XM_EVENT_KEY or XM_EMOJI in str(global_card.get("name", ""))


def christmas_flex_line(global_card: dict) -> str:
    """Caption suffix for flex/inline captions ('' for normal cards)."""
    if is_christmas_card(global_card):
        return f"\n\n<b><i>This is a christmas ({XM_EMOJI}) edition card !</i></b>"
    return ""


def _state(db: dict) -> dict:
    return db.setdefault("settings", {}).setdefault(XM_EVENT_KEY, {})


def event_seconds_left(db: dict) -> int:
    st = _state(db)
    ends = st.get("ends_at", 0)
    if not st.get("active") or not ends:
        return 0
    left = int(ends - time.time())
    if left <= 0:
        st["active"] = False
        st.pop("ends_at", None)
        save_db()
        return 0
    return left


def event_active(db: dict) -> bool:
    return event_seconds_left(db) > 0


def xm_locked(db: dict, card_id) -> bool:
    """True if this card is a Christmas card (can't be burned; sell/buy/trade/gift are allowed)."""
    return is_christmas_card(db.get("global_cards", {}).get(card_id))


def xm_lock_text(action: str) -> str:
    return f"{XM_EMOJI} <b>Christmas cards cannot be {action}.</b>"


def event_day(db: dict):
    """(current day number, total days) of the running event, or None. Paused time doesn't count."""
    st = _state(db)
    sd, total = st.get("start_date"), st.get("days")
    if not (sd and total):
        return None
    try:
        d0 = datetime.strptime(sd, "%Y-%m-%d").replace(tzinfo=timezone.utc).timestamp()
    except ValueError:
        return None
    ref = st.get("paused_at") or time.time()
    n = int((ref - d0 - st.get("paused_total", 0)) // 86400) + 1
    return max(1, min(n, int(total))), int(total)


def advent_day(db: dict):
    """(day, total) for the ADVENT part. It counts from the day advent was switched on, so an advent
    turned on a day after login starts at Day 1 (and ends together with the event)."""
    dn = event_day(db)
    if not dn:
        return None
    off = int(_state(db).get("advent_offset", 0) or 0)
    total = max(1, dn[1] - off)
    return max(1, min(dn[0] - off, total)), total


def _mark_advent_start(db: dict) -> None:
    """Remember which event day advent was switched on (0 = from the first day)."""
    dn = event_day(db)
    _state(db)["advent_offset"] = (dn[0] - 1) if dn else 0


def _christmas_pool(db: dict, rarity: str | None = None) -> dict:
    out = {}
    for cid, c in db.get("global_cards", {}).items():
        if not is_christmas_card(c):
            continue
        if rarity and format_rarity(c.get("rarity", "")) != rarity:
            continue
        out[cid] = c
    return out


def maybe_christmas_drop(db: dict, pool: dict, target_rarity: str) -> dict:
    """Kept so the hook in trigger_drop keeps working. Drops are NOT boosted any more:
    the pool is returned unchanged."""
    return pool


def _fmt_left(sec: int) -> str:
    d, r = divmod(sec, 86400)
    h, r = divmod(r, 3600)
    m = r // 60
    return f"{d}d {h}h {m}m" if d else f"{h}h {m}m"


def _ev_on(db: dict, uid=None) -> bool:
    """True while the Christmas event is running."""
    return event_active(db)


def _add_shards(user: dict, n: int) -> None:
    """Give Nexus Shards."""
    user["nexus_shards"] = user.get("nexus_shards", 0) + int(n)


def _feature_on(db: dict, key: str, uid=None) -> bool:
    """Event running AND the part switched on. The owner can always use both parts while the event runs."""
    if not event_active(db):
        return False
    if SUPREME_OWNER_ID and uid is not None and str(uid) == str(SUPREME_OWNER_ID):
        return True
    return bool(_state(db).get(key, True))


def login_enabled(db: dict, uid=None) -> bool:
    """Login part on (/stxm login on|off); the owner bypasses the switch."""
    return _feature_on(db, "login_on", uid)


def advent_enabled(db: dict, uid=None) -> bool:
    """Advent part (quests) on (/stxm advent on|off); the owner bypasses the switch."""
    return _feature_on(db, "advent_on", uid)


# Backwards-compatible alias in case external code imports quest_enabled / quest_day
quest_enabled = advent_enabled
quest_day = advent_day


def tot_enabled(db: dict, uid=None) -> bool:
    """/cheer + /stocking only work while the Christmas event is running (event off, paused or ended =
    off for everyone). On top of that an admin can switch them off with /stxm tot off. The advent and
    login switches don't affect them."""
    return _feature_on(db, "tot_on", uid)


def _is_admin_id(uid: int) -> bool:
    """True if uid is the configured owner or in ADMIN_IDS."""
    return (SUPREME_OWNER_ID != 0 and uid == SUPREME_OWNER_ID) or uid in ADMIN_IDS


def _is_admin(message: Message) -> bool:
    """The owner and the admins can use the admin commands."""
    return bool(message.from_user) and _is_admin_id(message.from_user.id)


# ==========================================
# ADMIN COMMANDS
# ==========================================
def _xm_status_text(db: dict) -> str:
    """Grouped status card for /stxm. Bold only, no emojis."""
    st = _state(db)
    left = event_seconds_left(db)
    dn = event_day(db)
    if st.get("paused_at"):
        rem = max(0, int(st.get("ends_at", 0) - st["paused_at"]))
        state = f"PAUSED ({_fmt_left(rem)} left when resumed)"
    elif left:
        state = f"ON ({_fmt_left(left)} left)" + (f" - Day {dn[0]}/{dn[1]}" if dn else "")
    else:
        state = "OFF"
    pool = _christmas_pool(db)
    divines = sum(1 for c in pool.values() if format_rarity(c.get("rarity", "")) == ADVENT_REWARD_RARITY)
    sw = lambda k: "ON" if st.get(k, True) else "OFF"
    g_sw = "ON" if db.get("settings", {}).get("xm_games_on", True) else "OFF"
    lines = [
        "「 CHRISTMAS EVENT 」", "━━━━━━━━━━━━━━━━━",
        "[ EVENT ]",
        f"Status : {state}",
        "",
        "[ FEATURES ]",
        f"Login : {sw('login_on')}",
        f"Advent : {sw('advent_on')}",
        f"Cheer / Stocking : {sw('tot_on')}",
        f"Games : {g_sw}",
        "",
        "[ CARDS ]",
        f"Christmas cards : {len(pool)}",
        f"Divine cards : {divines}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _btn(text: str, style: str | None = None, **kw) -> InlineKeyboardButton:
    """Inline button with an optional Telegram colour style ("primary" | "success" | "danger").
    Falls back to a plain button if this aiogram version rejects the style field."""
    if style:
        try:
            return InlineKeyboardButton(text=text, style=style, **kw)
        except Exception:
            pass
    return InlineKeyboardButton(text=text, **kw)


_IMG_FILE_IDS: dict = {}          # image url -> Telegram file_id cached after the first successful upload


async def _reply_image(message: Message, url: str, cap: str, kb: InlineKeyboardMarkup) -> None:
    """Reply with a photo + caption (cached file_id first); text only if the image is unavailable."""
    for src in [s for s in (_IMG_FILE_IDS.get(url), url) if s]:
        try:
            sent = await message.reply_photo(photo=src, caption=cap, reply_markup=kb, parse_mode=ParseMode.HTML)
            if sent.photo and src == url:
                _IMG_FILE_IDS[url] = sent.photo[-1].file_id
            return
        except Exception as e:
            print(f"[christmas] photo failed ({src[:30]}...): {e}")
            if src == _IMG_FILE_IDS.get(url):
                _IMG_FILE_IDS.pop(url, None)
    await message.reply(cap, reply_markup=kb, parse_mode=ParseMode.HTML)


async def _safe_answer(cq: CallbackQuery, text: str | None = None, show_alert: bool = False) -> None:
    try:
        await cq.answer(text, show_alert=show_alert)
    except Exception:
        pass


async def _edit_card(cq: CallbackQuery, cap: str, kb: InlineKeyboardMarkup | None) -> None:
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=cap, reply_markup=kb, parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(cap, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        pass   # "message is not modified"


async def _swap_card(cq: CallbackQuery, url: str, cap: str, kb: InlineKeyboardMarkup | None) -> None:
    """Edit the SAME message: new picture + caption + buttons (text-only edit if the message has no photo)."""
    if cq.message.photo:
        for src in [x for x in (_IMG_FILE_IDS.get(url), url) if x]:
            try:
                res = await cq.message.edit_media(
                    media=InputMediaPhoto(media=src, caption=cap, parse_mode=ParseMode.HTML), reply_markup=kb)
                if src == url and getattr(res, "photo", None):
                    _IMG_FILE_IDS[url] = res.photo[-1].file_id
                return
            except Exception as e:
                if "not modified" in str(e).lower():
                    return
                print(f"[christmas] edit_media failed ({src[:30]}...): {e}")
                if src == _IMG_FILE_IDS.get(url):
                    _IMG_FILE_IDS.pop(url, None)
    await _edit_card(cq, cap, kb)


def _from_home(cq: CallbackQuery) -> bool:
    """True if this message was opened from the /christmas card (it carries a Back-to-/christmas button)."""
    mk = cq.message.reply_markup
    for row in (mk.inline_keyboard if mk else []):
        for b in row:
            cd = b.callback_data or ""
            if cd.startswith("xmgo_back_") or cd.endswith("_backh"):
                return True
    return False


def _home_row(owner: str) -> list:
    return [_btn("Back", callback_data=f"xmgo_back_{owner}")]


def _miniapp_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(
        text="Open Christmas Mini App", url=XM_MINIAPP_LINK)]])


def _start_text(days: int, last_day: str, login: bool, advent: bool) -> str:
    live = []
    if login:
        live.append("<code>/xmlogin</code> 7-night login event")
    if advent:
        live.append("<code>/advent</code> daily quests")
    live += ["<code>/christmas</code>", "<code>/cheer</code> + <code>/stocking</code> (group)", "<code>/xmstore</code>",
             "<code>/christmas_lbd</code> leaderboard"]
    what = ("login + advent" if login and advent else "login only" if login else "advent only")
    tail = (f"Clear your daily quests to earn cakes: ~6 days for a Divine, ~7 days for a Christmas card.\n\n"
            if advent else "\n")
    return (f"<b>Christmas event started</b> ({what})! <b>{days}</b> days. Today is Day 1, "
            f"last day is <b>{last_day}</b> (UTC).\n"
            f"Players: " + ", ".join(live) + ".\n" + tail +
            f"Mini app: {XM_MINIAPP_LINK}")


_XM_USAGE = (
    "<b>「 /stxm CONTROLS 」\n"
    "━━━━━━━━━━━━━━━━━\n"
    "[ EVENT ]</b>\n"
    "<code>/stxm on [days]</code> - start login + advent (resumes if paused)\n"
    "<code>/stxm pause</code> - freeze the event, remaining time is kept\n"
    "<code>/stxm off</code> - end the event now\n"
    "<code>/stxm status</code> - show the current state\n\n"
    "<b>[ DURATION ]</b>\n"
    "<code>/stxm extend &lt;days&gt;</code> - add days\n"
    "<code>/stxm decrease [days]</code> - remove days (default 1)\n\n"
    "<b>[ FEATURES ]</b>\n"
    "<code>/stxm login on|off [days]</code> - 7-night login event\n"
    "<code>/stxm advent on|off [days]</code> - daily quests\n"
    "<code>/stxm tot on|off</code> - /cheer + /stocking\n\n"
    "<b>[ LOGIN REPAIR ]</b>\n"
    "<code>/stxm fixlogin</code> - restore wiped nights, forgive missed nights\n"
    "<code>/stxm setlogin &lt;user_id&gt; &lt;nights&gt;</code> - set one player's night"
)


def _fix_login_all(db: dict) -> tuple:
    """Restore login progress that a reset wiped, and un-stick players whose missed nights would reset them.
    Returns (restored from snapshot, forgiven)."""
    eid = _state(db).get("event_id", 0)
    today = _today()
    yest = (datetime.now(timezone.utc) - timedelta(days=1)).strftime("%Y-%m-%d")
    total, restored, forgiven = len(LOGIN_EVENT), 0, 0
    for u in db.get("users", {}).values():
        if not isinstance(u, dict):
            continue
        cur = u.get("xm_login")
        cur_n = int(cur.get("streak", 0) or 0) if isinstance(cur, dict) and cur.get("event") == eid else 0
        prev = u.get("xm_login_prev")
        prev_n = int(prev.get("streak", 0) or 0) if isinstance(prev, dict) and time.time() - float(prev.get("at", 0)) < 14 * 86400 else 0
        if prev_n > cur_n:
            u["xm_login"] = {"event": eid, "streak": min(prev_n, total), "last": yest}
            u.pop("xm_login_prev", None)
            restored += 1
        elif 0 < cur_n < total and cur.get("last") and cur["last"] != today and _gap(cur["last"], today) > 1:
            cur["last"] = yest                    # would show "missed a night": forgive it
            forgiven += 1
    save_db()
    return restored, forgiven


@main_router.message(Command("stxm"))
async def stxm_cmd(message: Message, command: CommandObject):
    """/stxm on [days] | login on|off [days] | advent on|off [days] | pause | extend <days> | decrease [days] | status | off
    Owner + admins only."""
    if not _is_admin(message):
        return
    parts = (command.args or "").split()
    sub = parts[0].lower() if parts else "status"
    db = load_db()
    st = _state(db)

    if sub in ("help", "?"):
        await message.reply(_XM_USAGE, parse_mode=ParseMode.HTML)
        return

    if sub == "status":
        await message.reply(f"{_xm_status_text(db)}\n\nMini app: {XM_MINIAPP_LINK}\n"
                            f"Leaderboard: /christmas_lbd",
                            reply_markup=_miniapp_kb(), parse_mode=ParseMode.HTML)
        return

    if sub == "pause":
        _ok, msg = _ev_pause(db)
        await message.reply(msg, parse_mode=ParseMode.HTML)
        return

    if sub in ("off", "stop", "end"):
        _ok, msg = _ev_stop(db)
        await message.reply(msg, parse_mode=ParseMode.HTML)
        return

    if sub == "extend":
        n = int(parts[1]) if len(parts) > 1 and parts[1].isdigit() else 0
        if n <= 0:
            await message.reply("Usage: <code>/stxm extend &lt;days&gt;</code>", parse_mode=ParseMode.HTML)
            return
        _ok, msg = _ev_extend(db, n)
        await message.reply(f"{msg}\n\n{_xm_status_text(db)}" if _ok else msg, parse_mode=ParseMode.HTML)
        return

    if sub in ("decrease", "decr", "reduce", "shorten"):
        n = 1                                                      # /stxm decrease  ==  /stxm decrease 1
        if len(parts) > 1:
            if not parts[1].isdigit() or int(parts[1]) <= 0:
                await message.reply("Usage: <code>/stxm decrease [days]</code>  (e.g. <code>/stxm decrease 1</code>)",
                                    parse_mode=ParseMode.HTML)
                return
            n = int(parts[1])
        _ok, msg = _ev_decrease(db, n)
        await message.reply(f"{msg}\n\n{_xm_status_text(db)}" if _ok else msg, parse_mode=ParseMode.HTML)
        return

    # ---- login repair ----
    if sub == "fixlogin":
        n_rest, n_resc = _fix_login_all(db)
        await message.reply(f"<b>Login repaired.</b>\nRestored from snapshot: <b>{n_rest}</b>\n"
                            f"Un-stuck (missed nights forgiven): <b>{n_resc}</b>", parse_mode=ParseMode.HTML)
        return

    if sub == "setlogin":
        if len(parts) < 3 or not parts[1].isdigit() or not parts[2].isdigit() or not 0 <= int(parts[2]) <= len(LOGIN_EVENT):
            await message.reply(f"Usage: <code>/stxm setlogin &lt;user_id&gt; &lt;nights 0-{len(LOGIN_EVENT)}&gt;</code>",
                                parse_mode=ParseMode.HTML)
            return
        u = db.get("users", {}).get(parts[1])
        if not u:
            await message.reply("Unknown user.")
            return
        nights = int(parts[2])
        yest = (datetime.now(timezone.utc) - timedelta(days=1)).strftime("%Y-%m-%d")
        u["xm_login"] = {"event": st.get("event_id", 0), "streak": nights, "last": yest}
        save_db()
        tail = "all nights completed." if nights >= len(LOGIN_EVENT) else "can claim tonight."
        await message.reply(f"User <code>{parts[1]}</code> set to <b>{nights}</b> night(s) — {tail}",
                            parse_mode=ParseMode.HTML)
        return

    # ---- tot: /cheer + /stocking on or off (they also need the event running) ----
    if sub in ("tot", "treat", "trick"):
        sw = parts[1].lower() if len(parts) > 1 else ""
        if sw not in ("on", "off"):
            await message.reply("Usage: <code>/stxm tot on|off</code>  (/cheer + /stocking)", parse_mode=ParseMode.HTML)
            return
        st["tot_on"] = (sw == "on")
        save_db()
        await message.reply(f"<b>/cheer + /stocking are now {sw.upper()}.</b>\n\n"
                            f"{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
        return

    # ---- login / advent: switch ONE part on or off ----
    if sub in ("login", "advent"):
        sw = parts[1].lower() if len(parts) > 1 else ""
        if sw not in ("on", "off"):
            await message.reply(f"Usage: <code>/stxm {sub} on|off [days]</code>", parse_mode=ParseMode.HTML)
            return
        key = f"{sub}_on"
        name = "Login event" if sub == "login" else "Advent (quests)"
        running = bool(event_active(db) or st.get("paused_at"))

        if sw == "off":
            if not running:
                await message.reply("The event isn't running, nothing to turn off.", parse_mode=ParseMode.HTML)
                return
            st[key] = False
            save_db()
            await message.reply(f"<b>{name} is now OFF.</b> Players can't use it until you turn it on again.\n\n"
                                f"{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
            return

        if st.get("paused_at"):                                   # resume, then switch the part on
            _ok, msg = _ev_resume(db)
            ensure_midnight_task()
            if sub == "advent" and not st.get("advent_on", True):
                _mark_advent_start(db)
            st[key] = True
            save_db()
            if sub == "advent":
                assign_quests_all(db)
            await message.reply(f"{msg}\n<b>{name} is ON.</b>\n\n{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
            return
        if event_active(db):
            if st.get(key, True):
                await message.reply(f"{name} is already ON.\n\n{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
                return
            if sub == "advent":
                _mark_advent_start(db)
            st[key] = True
            save_db()
            if sub == "advent":
                assign_quests_all(db)
            await message.reply(f"<b>{name} is now ON.</b>\n\n{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
            return
        days = DEFAULT_EVENT_DAYS                                  # no event yet: start it with ONLY this part
        if len(parts) > 2 and parts[2].isdigit():
            days = max(1, min(60, int(parts[2])))
        _day0, last_day = _ev_start(db, days, login=(sub == "login"), advent=(sub == "advent"))
        ensure_midnight_task()
        if sub == "advent":
            assign_quests_all(db)
        await message.reply(_start_text(days, last_day, sub == "login", sub == "advent"),
                            reply_markup=_miniapp_kb(), parse_mode=ParseMode.HTML)
        return

    if sub == "on":
        if st.get("paused_at"):                                   # resume
            _ok, msg = _ev_resume(db)
            ensure_midnight_task()
            await message.reply(f"{msg}\n\n{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
            return
        if event_active(db):
            await message.reply(f"Already running.\n\n{_xm_status_text(db)}", parse_mode=ParseMode.HTML)
            return
        days = DEFAULT_EVENT_DAYS
        if len(parts) > 1 and parts[1].isdigit():
            days = max(1, min(60, int(parts[1])))
        _day0, last_day = _ev_start(db, days)
        ensure_midnight_task()
        assign_quests_all(db)
        await message.reply(_start_text(days, last_day, True, True),
                            reply_markup=_miniapp_kb(), parse_mode=ParseMode.HTML)
        return

    await message.reply(_XM_USAGE, parse_mode=ParseMode.HTML)


XM_MAIN_IMAGE = "https://i.postimg.cc/5tHf1MfG/file-0000000024148246a8563dadfaef5ee5.png"


def _christmas_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Advent", "primary", callback_data=f"xmgo_advent_{owner}"),
         _btn("Cakes", "success", callback_data=f"xmgo_candies_{owner}")],
        [_btn(f"Open Christmas {XM_EMOJI} App", "danger", url=XM_MINIAPP_LINK)],
    ])


def _christmas_text(db: dict, u: dict, uid) -> str:
    """The /christmas card. Bold only (the whole text is one bold block)."""
    st = _state(db)
    left, dn = event_seconds_left(db), event_day(db)
    if st.get("paused_at"):
        day, tl = (f"Day {dn[0]}/{dn[1]}" if dn else "Paused"), "Paused"
    elif left:
        day = f"Day {dn[0]}/{dn[1]}" if dn else "Running"
        tl = f"{_fmt_left(left)} left"
    else:
        day, tl = "Not running", "Event ended"
    # Show the REAL switch state. The owner bypass is for using a part, not for displaying it as running.
    login_on, advent_on = login_enabled(db), advent_enabled(db)
    hd = advent_day(db)
    advent_day_txt = f"Day {hd[0]}/{hd[1]}" if (hd and (left or st.get("paused_at"))) else day
    lines = [
        f"「 {XM_EMOJI} CHRISTMAS 」", "━━━━━━━━━━━━━━━━━",
        f"[ Login Event ] : {day if login_on else 'Switched off'}",
        f"[ Login Event Time left ] : {tl if login_on else '-'}",
        f"[ Total cakes {CANDY} ] : {candies_of(u):,}",
        "",
        f"[ Advent Event ] : {advent_day_txt if advent_on else 'Switched off'}",
        f"[ Advent Event Time left ] : {tl if advent_on else '-'}",
    ]
    return ("<b>" + "\n".join(lines) + "</b>\n\n"
            "<blockquote><b>Open the Mini App for the login calendar, quests and the cake store</b></blockquote>")


@main_router.message(Command("christmas"))
async def christmas_cmd(message: Message):
    """/christmas — for EVERYONE: event clock, total cakes, Advent / Cakes buttons + the Mini App."""
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return
    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    u = db["users"][user_id]
    await _reply_image(message, XM_MAIN_IMAGE, _christmas_text(db, u, uid_int), _christmas_kb(user_id))


@main_router.callback_query(F.data.startswith("xmgo_"))
async def xmgo_cb(cq: CallbackQuery):
    """/christmas buttons: Advent / Cakes / Back all edit the SAME message (no new messages)."""
    _, which, owner = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "Open your own with /christmas.", show_alert=True)
        return
    uid_int = cq.from_user.id
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    user = db["users"][owner]
    if which == "back":
        await _safe_answer(cq)
        await _swap_card(cq, XM_MAIN_IMAGE, _christmas_text(db, user, uid_int), _christmas_kb(owner))
        return
    if which == "candies":
        await _safe_answer(cq)
        await _swap_card(cq, XM_CANDIES_IMAGE, candies_text(user), candies_kb(owner, True))
        return
    if not _ev_on(db, uid_int):
        await _safe_answer(cq, "The Christmas event isn't running right now.", show_alert=True)
        return
    if not advent_enabled(db, uid_int):
        await _safe_answer(cq, "Advent is switched off right now.", show_alert=True)
        return
    await _safe_answer(cq)
    ensure_midnight_task()
    _roll_quests(user)
    _advent(db, user)
    save_db()
    await _swap_card(cq, XM_ADVENT_IMAGE, _advent_text(db, user, uid_int), _advent_kb(user, owner, True))


_HELP_CATS = (
    ("event", "Event"),
    ("cakes", "Cakes & Store"),
    ("group", "Group Games"),
    ("solo",  "Solo Games"),
    ("info",  "Info"),
)


def _xmhelp_text(cat: str) -> str:
    if cat == "cakes":
        body = [
            "[ CAKES & STORE ]",
            "",
            "• /cakes — View your cake balance and convert collected treats (🍭🍫🍪🥛🧁) into cakes.",
            "• /xmstore — Spend cakes on Nexus Shards, Elite/Divine cards, and the Mystery Christmas Card.",
            f"• /redeem {XM_CODE} — Claim the special holiday promo code (from 25 Dec).",
        ]
    elif cat == "group":
        body = [
            "[ GROUP GAMES ]",
            "",
            f"• /cheer — Reply to a player to gift 1–2 treats ({TREAT_DAILY_USES} per {TREAT_WINDOW_HOURS}h, max {TREAT_RECEIVE_DAILY_MAX} received).",
            f"• /stocking — Pick a stocking for {TRICK_SHARD_RANGE[0]}–{TRICK_SHARD_RANGE[1]} 💠, rare {CANDY}, or coal ({TRICK_DAILY_USES}/day, {TRICK_INTERVAL_HOURS}h apart).",
            f"• /snowball — Reply to a player to throw a snowball ({SNOWBALL_LIMIT} per {SNOWBALL_HOURS}h, {SNOWBALL_SAME_USER_HOURS}h per target, max {SNOWBALL_RECV_MAX} received). Steal {CANDY}, trigger a Snow Truce, or hit a Golden Snowball (+3 {CANDY} & +50 💠)!",
            f"• 🎶 Carols — Drop randomly in group chats; first {len(CAROL_REWARDS)} to type the phrase win {'/'.join(str(x) for x in CAROL_REWARDS)} {CANDY}.",
        ]
    elif cat == "solo":
        body = [
            "[ SOLO GAMES ] (bot DM only)",
            "",
            f"• /snowman — Collect {len(SNOWMAN_PARTS)} decorations via Search Snow ({SNOWMAN_SEARCHES_PER_DAY}/day) & game drops (max {SNOWMAN_DROP_DAILY_MAX}/day), equip to earn {SNOWMAN_DONE_CANDIES} {CANDY} + {SNOWMAN_DONE_SHARDS} 💠.",
            f"• /cookies — Pay dough ({', '.join(str(v[0]) for v in COOKIE_OVENS.values())} {CANDY}) and pull the tray out on time ({COOKIE_BAKES_PER_DAY}/day). Raw or burnt loses dough!",
            f"• /fireplace — Bet {', '.join(str(b) for b in FIRE_BETS)} {CANDY} for a {int(FIRE_WIN_CHANCE * 100)}% chance to double or {100 - int(FIRE_WIN_CHANCE * 100)}% chance to burn ({FIRE_USES_PER_DAY}/day).",
            f"• /chimney — Drop gifts down {CHIMNEY_HOUSES} houses ({CHIMNEY_COOLDOWN_HOURS}h cooldown). {CHIMNEY_MAX_STRIKES} soot hits bust the pot; clear all {CHIMNEY_HOUSES} with {CHIMNEY_BONUS_AT}+ {CANDY} for +{CHIMNEY_BONUS_SHARDS} 💠.",
        ]
    elif cat == "info":
        body = [
            "[ INFO ]",
            "",
            "• /xmasinfo — Details on /cheer and /stocking rules.",
            "• /xmgames — Quick list of all mini-games.",
            "• /xmhelp — This interactive guide.",
        ]
    else:
        body = [
            "[ EVENT & PROGRESS ]",
            "",
            "• /christmas — Event hub, live countdown, your total cakes, and quick buttons.",
            f"• /xmlogin — {len(LOGIN_EVENT)}-night login event for Nexus Shards, normal cards, and a Christmas card.",
            f"• /advent — {DAILY_QUEST_COUNT} daily quests (+{ALL_DONE_BONUS} {CANDY} bonus when all {DAILY_QUEST_COUNT} are done).",
            "• /xmlbd — Event leaderboard (Top Cakes, Treats Given/Received, Advent, Login).",
        ]
    lines = [f"「 {XM_EMOJI} CHRISTMAS GUIDE 」", "━━━━━━━━━━━━━━━━━", ""] + body
    return "<b>" + "\n".join(lines) + "</b>"


def _xmhelp_kb(current: str, owner: str) -> InlineKeyboardMarkup:
    btns = [
        _btn(label, "primary" if key == current else None, callback_data=f"xmhp_{key}_{owner}")
        for key, label in _HELP_CATS
    ]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    rows.append([_btn("Close", "danger", callback_data=f"xmclose_{owner}")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


@main_router.message(Command("xmcommands", "xmhelp"))
async def xmcommands_cmd(message: Message):
    """Interactive categorized command guide for all players."""
    uid = message.from_user.id
    if is_ghost_banned(uid) or is_shadow_banned(uid):
        return
    owner = str(uid)
    await message.reply(_xmhelp_text("event"), reply_markup=_xmhelp_kb("event", owner), parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("xmhp_"))
async def xmhelp_cb(cq: CallbackQuery):
    _, cat, owner = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "Open your own guide with /xmhelp.", show_alert=True)
        return
    if cat not in {k for k, _ in _HELP_CATS}:
        await _safe_answer(cq, "Unknown category.", show_alert=True)
        return
    await _safe_answer(cq)
    await _edit_card(cq, _xmhelp_text(cat), _xmhelp_kb(cat, owner))


def _xm_stats_text(db: dict) -> str:
    """Event-wide numbers for /xmstats. Bold only."""
    eid = _state(db).get("event_id", 0)
    players = ads_total = ads_today = 0
    balance = earned = spent = bag = 0
    bought_n: dict = {k: 0 for k in STORE_ITEMS}
    buyers: dict = {k: 0 for k in STORE_ITEMS}
    login_users = login_done = nights = advent_users = advent_days = collectors = 0
    t_given = t_givers = t_recv = 0
    trick_plays = trick_wins = trick_users = 0
    today = _today()
    for u in (db.get("users", {}) or {}).values():
        if not isinstance(u, dict):
            continue
        if not any(u.get(k) for k in XM_USER_KEYS):
            continue
        players += 1
        ads_total += int(u.get("xm_ads_total", 0) or 0)
        d = u.get("xm_ads_day")
        if isinstance(d, dict) and d.get("date") == today:
            ads_today += int(d.get("n", 0) or 0)
        balance += candies_of(u)
        earned += _earned_of(u)
        spent += _spent_of(u)
        bag += stock_value(u)
        if u.get("xm_collector"):
            collectors += 1
        for k, n in (u.get("xm_bought", {}) or {}).items():
            if k in bought_n and int(n or 0) > 0:
                bought_n[k] += int(n)
                buyers[k] += 1
        lg = u.get("xm_login")
        if isinstance(lg, dict) and lg.get("event") == eid and int(lg.get("streak", 0) or 0) > 0:
            login_users += 1
            nights += int(lg["streak"])
            if int(lg["streak"]) >= len(LOGIN_EVENT):
                login_done += 1
        h = u.get("xm_advent")
        if isinstance(h, dict) and h.get("event") == eid and h.get("days"):
            advent_users += 1
            advent_days += len(h["days"])
        g = int(u.get("xm_treat_given", 0) or 0)
        t_given += g
        t_givers += 1 if g else 0
        t_recv += 1 if int(u.get("xm_treat_got", 0) or 0) else 0
        tc = int(u.get("xm_trick_count", 0) or 0)
        trick_plays += tc
        trick_users += 1 if tc else 0
        trick_wins += int(u.get("xm_trick_wins", 0) or 0)

    left, dn = event_seconds_left(db), event_day(db)
    if _state(db).get("paused_at"):
        ev = "Paused"
    elif left:
        ev = (f"Day {dn[0]}/{dn[1]} · " if dn else "") + f"{_fmt_left(left)} left"
    else:
        ev = "Not running"
    items_total = sum(bought_n.values())
    lines = [
        f"「 {XM_EMOJI} CHRISTMAS STATS 」", "━━━━━━━━━━━━━━━━━",
        f"[ Event ] : {ev}",
        f"[ Players ] : {players:,}",
        "",
        f"[ Total Ads Watched ] : {ads_total:,}",
        f"[ Ads Watched Today ] : {ads_today:,}",
        "",
        f"[ Total Cakes in Economy ] : {balance:,} {CANDY}",
        f"[ Cakes Earned (all time) ] : {earned:,} {CANDY}",
        f"[ Cakes Spent in Store ] : {spent:,} {CANDY}",
        f"[ Treat Bags (unconverted) ] : {bag:,} {CANDY}",
        f"[ Treat Collectors ] : {collectors:,}",
        "",
        f"[ Items Bought from Store ] : {items_total:,}",
    ]
    for k, v in STORE_ITEMS.items():
        lines.append(f"- {_esc(v[0])} : {bought_n[k]:,} bought · {buyers[k]:,} buyers · {bought_n[k] * v[1]:,} {CANDY}")
    lines += [
        "",
        f"[ Login Event ] : {login_users:,} started · {login_done:,} completed all {len(LOGIN_EVENT)} nights · {nights:,} nights claimed",
        f"[ Advent ] : {advent_users:,} players · {advent_days:,} advent days",
        f"[ Treats ] : {t_given:,} given · {t_givers:,} givers · {t_recv:,} receivers",
        f"[ Stockings ] : {trick_plays:,} played · {trick_users:,} players · {trick_wins:,} wins"
        + (f" ({trick_wins * 100 // trick_plays}%)" if trick_plays else ""),
        "",
        "[ NOTE ] : Ad counts start from the day /xmstats was added.",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


@main_router.message(Command("xmstats"))
async def xmstats_cmd(message: Message):
    """/xmstats — owner + admins: ads, cake economy, store sales and every other event number."""
    if not _is_admin(message):
        return
    await message.reply(_xm_stats_text(load_db()), parse_mode=ParseMode.HTML)


@main_router.message(Command("xcard"))
async def xcard_cmd(message: Message, command: CommandObject):
    """/xcard on <db-id> | off <db-id> | list — manage Christmas cards."""
    if not _is_admin(message):
        return
    parts = (command.args or "").split()
    sub = parts[0].lower() if parts else ""
    db = load_db()
    gc = db.get("global_cards", {})

    if sub == "list":
        cards = sorted(((cid, c) for cid, c in gc.items() if is_christmas_card(c)),
                       key=lambda kv: (str(kv[1].get("rarity", "")), str(kv[1].get("name", "")).lower()))
        if not cards:
            await message.reply(f"{XM_EMOJI} No Christmas cards yet.\nMark one with <code>/xcard on DB-XXXXXX</code>.",
                                parse_mode=ParseMode.HTML)
            return
        divines = sum(1 for _, c in cards if format_rarity(c.get("rarity", "")) == ADVENT_REWARD_RARITY)
        n_login = sum(1 for _, c in cards if xm_card_pool(c) == "login")
        n_store = sum(1 for _, c in cards if xm_card_pool(c) == "store")
        n_both = sum(1 for _, c in cards if xm_card_pool(c) == "both")
        chunks, cur = [], (f"<b>「 {XM_EMOJI} CHRISTMAS CARDS 」</b> — {len(cards)} total, {divines} Divine\n"
                           f"Login pool: {n_login} • Store pool: {n_store} • Both: {n_both}\n━━━━━━━━━━━━━━━━━\n")
        for cid, c in cards:
            line = (f"<code>{_esc(str(cid))}</code> — {_esc(str(c.get('name', '?')))} "
                    f"[{_esc(format_rarity(c.get('rarity', '')))}] ({xm_card_pool(c)})\n")
            if len(cur) + len(line) > 3800:
                chunks.append(cur)
                cur = ""
            cur += line
        chunks.append(cur)
        for chunk in chunks:
            await message.reply(chunk, parse_mode=ParseMode.HTML)
        return

    pool_only = False
    if sub == "pool" and len(parts) >= 3:
        sub, pool_only = "on", True   # /xcard pool <id> login|store|both is the same as /xcard on <id> <pool>
        parts = ["on", parts[1], parts[2]]
    if sub in ("on", "off") and len(parts) >= 2:
        raw_cid = parts[1].strip()
        cid = raw_cid.upper()
        card = gc.get(cid) or gc.get(raw_cid)
        if not card:
            for k, v in gc.items():
                if str(k).upper() == cid:
                    cid, card = k, v
                    break
        if not card:
            await message.reply(f"Card <code>{_esc(cid)}</code> not found.", parse_mode=ParseMode.HTML)
            return
        name = _esc(str(card.get("name", cid)))
        pool_arg = parts[2].lower() if len(parts) >= 3 else ""
        if pool_arg and pool_arg not in XM_POOLS + ("both",):
            await message.reply("Pool must be <code>login</code>, <code>store</code> or <code>both</code>.", parse_mode=ParseMode.HTML)
            return
        if sub == "on":
            if is_christmas_card(card):
                if pool_arg:   # already Christmas: just move it to the given pool
                    card["xm_pool"] = pool_arg if pool_arg in XM_POOLS else None
                    if card["xm_pool"] is None:
                        card.pop("xm_pool", None)
                    save_db()
                    await message.reply(f"{XM_EMOJI} <b>{name}</b> is now in the <b>{pool_arg}</b> pool.", parse_mode=ParseMode.HTML)
                else:
                    await message.reply(f"{XM_EMOJI} <b>{name}</b> is already a Christmas card.", parse_mode=ParseMode.HTML)
                return
            if pool_only:
                await message.reply(f"<b>{name}</b> isn't a Christmas card yet. Use <code>/xcard on {_esc(str(cid))} {pool_arg}</code> first.", parse_mode=ParseMode.HTML)
                return
            card["event"] = XM_EVENT_KEY
            if pool_arg in XM_POOLS:
                card["xm_pool"] = pool_arg
            save_db()
            owners = sum(1 for u in db.get("users", {}).values()
                         if (u.get("cards", {}).get(cid) or {}).get("amount", 0) > 0)
            note = (f"\n⚠️ <b>{owners}</b> player(s) already own it and can no longer burn it."
                    if owners else "")
            await message.reply(
                f"{XM_EMOJI} <b>{name}</b> [{_esc(format_rarity(card.get('rarity', '')))}] is now a Christmas card "
                f"(<b>{xm_card_pool(card)}</b> pool).\n"
                f"<i>Tradable and giftable, but cannot be burned.</i>{note}",
                parse_mode=ParseMode.HTML)
        else:
            if card.get("event") != XM_EVENT_KEY and XM_EMOJI not in str(card.get("name", "")):
                await message.reply(f"<b>{name}</b> isn't a Christmas card.", parse_mode=ParseMode.HTML)
                return
            card.pop("event", None)
            card.pop("xm_pool", None)
            save_db()
            extra = (f"\n⚠️ The name still contains {XM_EMOJI}, so it still counts as Christmas — "
                     f"rename it with /edit_card too." if XM_EMOJI in str(card.get("name", "")) else "")
            await message.reply(f"✅ Christmas mark removed from <b>{name}</b>.{extra}", parse_mode=ParseMode.HTML)
        return

    await message.reply(
        "<b>Usage:</b>\n<code>/xcard on DB-XXXXXX [login|store|both]</code> — mark as Christmas card (optionally into the Login or Store reward pool)\n"
        "<code>/xcard pool DB-XXXXXX login|store|both</code> — change a card's pool\n"
        "<code>/xcard off DB-XXXXXX</code> — remove the mark\n<code>/xcard list</code> — all Christmas cards",
        parse_mode=ParseMode.HTML)


# ==========================================
# /xpool — button menu for the LOGIN and STORE reward pools (owner + admins)
#   /xpool -> [Login] [Store] -> [Add] [Remove] / [List]; Add/Remove ask for a DB id or the exact card name.
# ==========================================
_XPOOL_WAIT: dict = {}           # admin user id -> {"pool", "action", "chat", "t"} while the bot waits for ids/names
_XPOOL_WAIT_SECS = 300
_XPOOL_LABEL = {"login": "🎁 Login", "store": "🛒 Store"}


def _xpool_cards(db: dict, pool: str) -> list:
    """Christmas cards that can come out of `pool` (its own cards + shared/untagged ones)."""
    out = [(cid, c) for cid, c in db.get("global_cards", {}).items()
           if is_christmas_card(c) and xm_card_pool(c) in (pool, "both")]
    out.sort(key=lambda kv: (str(kv[1].get("rarity", "")), str(kv[1].get("name", "")).lower()))
    return out


def _xpool_line(cid, c) -> str:
    return (f"<code>{_esc(str(cid))}</code> — {_esc(str(c.get('name', '?')))} "
            f"[{_esc(format_rarity(c.get('rarity', '')))}]")


def _xpool_home_text(db: dict) -> str:
    cards = [c for c in db.get("global_cards", {}).values() if is_christmas_card(c)]
    n = {k: sum(1 for c in cards if xm_card_pool(c) == k) for k in ("login", "store", "both", "none")}
    return (
        f"<b>「 {XM_EMOJI} REWARD POOLS 」</b>\n━━━━━━━━━━━━━━━━━\n"
        f"🎁 Login pool: {n['login']} cards\n"
        f"🛒 Store pool: {n['store']} cards\n"
        f"🔀 Shared (untagged): {n['both']} • Unassigned: {n['none']}\n\n"
        "<b>Choose pool</b>"
    )


def _xpool_home_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        _btn("Login", "primary", callback_data="xpl_login"),
        _btn("Store", "primary", callback_data="xpl_store"),
    ]])


def _xpool_menu_text(db: dict, pool: str) -> str:
    own = sum(1 for c in db.get("global_cards", {}).values() if is_christmas_card(c) and xm_card_pool(c) == pool)
    shared = sum(1 for c in db.get("global_cards", {}).values() if is_christmas_card(c) and xm_card_pool(c) == "both")
    what = "night 7 Christmas card" if pool == "login" else "Mystery Christmas Card in /xmstore"
    return (f"<b>「 {_XPOOL_LABEL[pool].upper()} POOL 」</b>\n━━━━━━━━━━━━━━━━━\n"
            f"Feeds: {what}\n"
            f"Cards: {own} in this pool + {shared} shared")


def _xpool_menu_kb(pool: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Add", "success", callback_data=f"xpl_{pool}_add"),
         _btn("Remove", "danger", callback_data=f"xpl_{pool}_rem")],
        [_btn("List", "primary", callback_data=f"xpl_{pool}_list")],
        [_btn("Back", callback_data="xpl_home")],
    ])


def _xpool_resolve(gc: dict, token: str):
    """DB id (case-insensitive) or EXACT card name (case-insensitive) -> list of (id, card)."""
    token = token.strip()
    if not token:
        return []
    if token in gc:
        return [(token, gc[token])]
    up = token.upper()
    for k, v in gc.items():
        if str(k).upper() == up:
            return [(k, v)]
    low = token.lower()
    return [(k, v) for k, v in gc.items() if str(v.get("name", "")).strip().lower() == low]


def _xpool_tokens(text: str) -> list:
    """One entry per line / comma. A line of space-separated DB ids is split into several ids."""
    out = []
    for chunk in text.replace(",", "\n").split("\n"):
        chunk = chunk.strip()
        if not chunk:
            continue
        words = chunk.split()
        if len(words) > 1 and all(w.upper().startswith("DB-") for w in words):
            out += words
        else:
            out.append(chunk)
    return out


async def _xpool_show(cq: CallbackQuery, text: str, kb: InlineKeyboardMarkup) -> None:
    try:
        await cq.message.edit_text(text, parse_mode=HTML, reply_markup=kb)
    except Exception:
        pass   # "message is not modified" etc.


@main_router.message(Command("xpool"))
async def xpool_cmd(message: Message):
    if not _is_admin(message):
        return
    _XPOOL_WAIT.pop(message.from_user.id, None)
    await message.reply(_xpool_home_text(load_db()), parse_mode=HTML, reply_markup=_xpool_home_kb())


@main_router.callback_query(F.data.startswith("xpl_"))
async def xpool_cb(cq: CallbackQuery):
    if not _is_admin_id(cq.from_user.id):
        await _safe_answer(cq, "Only the owner and admins can use this.", show_alert=True)
        return
    parts = cq.data.split("_")            # xpl_home | xpl_<pool> | xpl_<pool>_<add|rem|list>
    key = parts[1] if len(parts) > 1 else "home"
    act = parts[2] if len(parts) > 2 else ""
    await _safe_answer(cq)
    _XPOOL_WAIT.pop(cq.from_user.id, None)
    db = load_db()

    if key == "home":
        await _xpool_show(cq, _xpool_home_text(db), _xpool_home_kb())
        return
    if key not in XM_POOLS:
        return
    if not act:
        await _xpool_show(cq, _xpool_menu_text(db, key), _xpool_menu_kb(key))
        return

    if act in ("add", "rem"):
        _XPOOL_WAIT[cq.from_user.id] = {"pool": key, "action": act, "chat": cq.message.chat.id, "t": time.time()}
        verb = "add to" if act == "add" else "remove from"
        await _xpool_show(
            cq,
            f"<b>{_XPOOL_LABEL[key]} pool — {'Add' if act == 'add' else 'Remove'}</b>\n\n"
            f"Send the <b>DB id</b> or the <b>exact card name</b> to {verb} the {key} pool.\n"
            "You can send several: one per line (or DB ids separated by spaces).",
            InlineKeyboardMarkup(inline_keyboard=[[_btn("Cancel", "danger", callback_data=f"xpl_{key}")]]),
        )
        return

    if act == "list":
        cards = _xpool_cards(db, key)
        head = f"<b>「 {_XPOOL_LABEL[key].upper()} POOL 」</b> — {len(cards)} cards\n━━━━━━━━━━━━━━━━━\n"
        if not cards:
            body = "Empty. Use ➕ Add."
        else:
            body = "\n".join(_xpool_line(cid, c) + (" <i>(shared)</i>" if xm_card_pool(c) == "both" else "")
                             for cid, c in cards)
        text = head + body
        back = InlineKeyboardMarkup(inline_keyboard=[[_btn("Back", callback_data=f"xpl_{key}")]])
        if len(text) <= 3900:
            await _xpool_show(cq, text, back)
        else:   # long pool: send in pieces, keep the menu on the last one
            chunks, cur = [], head
            for line in body.split("\n"):
                if len(cur) + len(line) > 3800:
                    chunks.append(cur)
                    cur = ""
                cur += line + "\n"
            chunks.append(cur)
            for i, ch in enumerate(chunks):
                await cq.message.answer(ch, parse_mode=HTML, reply_markup=back if i == len(chunks) - 1 else None)


def _xpool_waiting(message: Message) -> bool:
    if not message.from_user or not message.text or message.text.startswith("/"):
        return False
    w = _XPOOL_WAIT.get(message.from_user.id)
    if not w:
        return False
    if time.time() - w["t"] > _XPOOL_WAIT_SECS:
        _XPOOL_WAIT.pop(message.from_user.id, None)
        return False
    return w["chat"] == message.chat.id


@main_router.message(F.text, _xpool_waiting)
async def xpool_input(message: Message):
    w = _XPOOL_WAIT.pop(message.from_user.id, None)
    if not w:
        return
    pool, act = w["pool"], w["action"]
    other = "store" if pool == "login" else "login"
    db = load_db()
    gc = db.get("global_cards", {})
    done, notes, missing, seen = [], [], [], set()
    for token in _xpool_tokens(message.text):
        found = _xpool_resolve(gc, token)
        if not found:
            missing.append(token)
            continue
        if len(found) > 1:
            ids = ", ".join(f"<code>{_esc(str(k))}</code>" for k, _ in found[:6])
            notes.append(f"“{_esc(token)}” matches {len(found)} cards — send the DB id instead: {ids}")
            continue
        cid, card = found[0]
        if cid in seen:
            continue
        seen.add(cid)
        name = _esc(str(card.get("name", cid)))
        cur = xm_card_pool(card)
        if act == "add":
            if not is_christmas_card(card):
                card["event"] = XM_EVENT_KEY
                notes.append(f"{name} was marked as a Christmas card.")
            if cur == other:
                notes.append(f"{name} moved from the {other} pool.")
            card["xm_pool"] = pool
            done.append(f"{name}  <code>{_esc(str(cid))}</code>")
        else:
            if not is_christmas_card(card) or cur not in (pool, "both"):
                notes.append(f"{name} is not in the {pool} pool.")
                continue
            card["xm_pool"] = other if cur == "both" else "none"   # shared -> keep only the other pool
            done.append(f"{name}  <code>{_esc(str(cid))}</code>")
    save_db()

    lines = []
    if done:
        verb = "Added to" if act == "add" else "Removed from"
        lines.append(f"{XM_EMOJI} <b>{verb} {pool} pool:</b>\n• " + "\n• ".join(done))
    if notes:
        lines.append("\n".join(notes))
    if missing:
        lines.append("<b>Not found:</b> " + ", ".join(f"<code>{_esc(m)}</code>" for m in missing)
                     + "\n<i>Send a DB id or the exact card name.</i>")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Add more" if act == "add" else "Remove more", "primary", callback_data=f"xpl_{pool}_{act}")],
        [_btn("List", callback_data=f"xpl_{pool}_list"), _btn("Back", callback_data=f"xpl_{pool}")],
    ])
    await message.reply("\n\n".join(lines) or "Nothing changed.", parse_mode=HTML, reply_markup=kb)


# ==========================================
# PLAYER DATA KEYS
# ==========================================
# Every Christmas field stored on a player.
XM_USER_KEYS = (
    "xm_candies", "xm_candies_earned", "xm_candy_stock", "xm_candy_box", "xm_collector",
    "xm_quests", "xm_advent", "xm_login", "xm_login_ads", "xm_bought",
    "xm_treat_day", "xm_treat_to", "xm_treat_recv", "xm_treat_given", "xm_treat_got",
    "xm_trick_date", "xm_trick_count", "xm_trick_wins", "xm_trick_game", "xm_trick_day", "xm_trick_last", "xm_ads_total", "xm_ads_day",
    "xm_day", "xg",
)


# ==========================================
# CAKE + CARD HELPERS
# ==========================================
def candies_of(user: dict) -> int:
    return int(user.get("xm_candies", 0) or 0)


def roll_candy_bag(user: dict) -> tuple:
    """Roll a treat bag of 1 (usually) or 2 (rarely) cakes/treats. Returns (pieces, direct_cakes, collector_bonus).
    🎂 pieces add straight to the balance; other types go into user['xm_candy_stock'] (convertible).
    user['xm_candy_box'] is the lifetime 'found' log used for the Treat Collector bonus."""
    weights = [t[3] for t in CANDY_TYPES]
    k = 2 if random.random() < TREAT_DOUBLE_CHANCE else 1      # 1 piece, rarely 2
    picks = random.choices(CANDY_TYPES, weights=weights, k=k)
    pieces = [(e, n, v) for e, n, v, _ in picks]
    box = user.setdefault("xm_candy_box", {})
    stock = user.setdefault("xm_candy_stock", {})
    direct = 0
    for e, _, v in pieces:
        box[e] = box.get(e, 0) + 1
        if e == CANDY:
            direct += v
        else:
            stock[e] = stock.get(e, 0) + 1
    bonus = 0
    if not user.get("xm_collector") and all(box.get(t[0], 0) > 0 for t in CANDY_TYPES):
        user["xm_collector"] = True
        bonus = COLLECTOR_BONUS
    add_candies(user, direct + bonus)
    _day_rec(user)["x"] += sum(v for _e, _n, v in pieces) + bonus     # treats use up today's room (never blocked)
    return pieces, direct, bonus


def _candy_value(emoji: str) -> int:
    return next((t[2] for t in CANDY_TYPES if t[0] == emoji), 0)


def stock_value(user: dict) -> int:
    return sum(_candy_value(e) * n for e, n in (user.get("xm_candy_stock", {}) or {}).items())


CANDY_LABELS = {"🍭": "Candy Canes", "🍫": "Choco Bars", "🍪": "Gingerbread", "🥛": "Eggnog", "🧁": "Cupcake"}
# Same names as /cakes, singular form for "+ 1 ..." reward lines
CANDY_LABELS_ONE = {CANDY: "Cake", "🍭": "Candy Cane", "🍫": "Choco Bar", "🍪": "Gingerbread", "🥛": "Eggnog", "🧁": "Cupcake"}
CANDY_LABELS_MANY = {CANDY: "Cakes", **CANDY_LABELS}


def _reward_name(emoji: str, n: int) -> str:
    return (CANDY_LABELS_ONE if n == 1 else CANDY_LABELS_MANY).get(emoji, "Cake")


def _bag(user: dict) -> list:
    """[(emoji, label, count, value each in 🎂)] for the convertible treats the player holds."""
    stock = user.get("xm_candy_stock", {}) or {}
    return [(e, CANDY_LABELS.get(e, nm), int(stock.get(e, 0) or 0), v)
            for e, nm, v, _w in CANDY_TYPES[1:] if int(stock.get(e, 0) or 0) > 0]


def candies_text(user: dict) -> str:
    """The /cakes card. Bold only."""
    stock = user.get("xm_candy_stock", {}) or {}
    lines = [f"Total Cakes : {candies_of(user)} cakes {CANDY}", "", "Current Treats -"]
    for e, nm, _v, _w in CANDY_TYPES[1:]:
        lines.append(f"[{e} {CANDY_LABELS.get(e, nm)} ] - {int(stock.get(e, 0) or 0)}")
    lines += ["", f"[NOTE] : Cake {CANDY} is used to buy items from ( /xmstore )"]
    return "<b>" + "\n".join(lines) + "</b>"


def candies_kb(owner: str, home: bool = False) -> InlineKeyboardMarkup:
    rows = [[_btn("Convert", "primary", callback_data=f"xmcm_{owner}_open{'h' if home else ''}")]]
    if home:
        rows.append(_home_row(owner))
    return InlineKeyboardMarkup(inline_keyboard=rows)


def convert_text(user: dict, result: str = "") -> str:
    """The convert screen: every treat with its value in 🎂. Bold only."""
    bag = _bag(user)
    lines = [f"「 {XM_EMOJI} CONVERT 」", "━━━━━━━━━━━━━━━━━", ""]
    if bag:
        for e, nm, n, v in bag:
            lines += [f"[{e} {nm} ] - x{n}",
                      f"[VALUE] - {v} {CANDY} each",
                      f"[EXCHANGE] - {n * v} {CANDY}", ""]
        tot = sum(n * v for _e, _nm, n, v in bag)
        lines.append(f"[TOTAL] : {tot} {CANDY}")
    else:
        lines.append("[BAG] : Empty. Collect treats with /cheer to convert them here.")
    lines += [f"[BALANCE] : {candies_of(user)} {CANDY}",
              "", "[NOTE] : Converting is instant and cannot be undone.",
              "[NOTE] : Cake to Shards is only available in ( /xmstore )"]
    if result:
        lines += ["", f"[DONE] : {result}"]
    return "<b>" + "\n".join(lines) + "</b>"


def convert_kb(owner: str, user: dict, home: bool = False) -> InlineKeyboardMarkup:
    rows, bag = [], _bag(user)
    for i, (e, _nm, n, v) in enumerate(CANDY_TYPES):
        if i == 0:
            continue
        hit = next((b for b in bag if b[0] == e), None)
        if not hit:
            continue
        n, v = hit[2], hit[3]
        rows.append([_btn(f"{e}×{n} → {n * v}{CANDY}", "success", callback_data=f"xmcv_{owner}_{i}_c")])
    if bag:
        val = sum(n * v for _e, _nm, n, v in bag)
        rows.append([_btn(f"All → {val}{CANDY}", "success", callback_data=f"xmcv_{owner}_a_c")])
    rows.append([_btn("Back", callback_data=f"xmcm_{owner}_back{'h' if home else ''}")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def _spent_of(user: dict) -> int:
    """Cakes spent in the store (derived from purchases, so it works for old accounts too)."""
    bought = user.get("xm_bought", {}) or {}
    return sum(int(bought.get(k, 0) or 0) * v[1] for k, v in STORE_ITEMS.items())


def _earned_of(user: dict) -> int:
    """Lifetime cakes earned this event (leaderboard stat). Accounts from before tracking = balance + spent."""
    if "xm_candies_earned" in user:
        return int(user["xm_candies_earned"] or 0)
    return candies_of(user) + _spent_of(user)


def add_candies(user: dict, n: int) -> None:
    n = int(n)
    user["xm_candies_earned"] = _earned_of(user) + max(0, n)   # read BEFORE the balance changes
    user["xm_candies"] = candies_of(user) + n


def _quest_day_total(user: dict) -> int:
    """Cakes today's quest set can pay in total (rewards + all-done bonus). 0 if the player has no quests today."""
    q = user.get("xm_quests")
    if not isinstance(q, dict) or q.get("date") != _today():
        return 0
    return sum(int(i.get("r", 0) or 0) for i in q.get("items", [])) + ALL_DONE_BONUS


def _day_rec(user: dict) -> dict:
    rec = user.get("xm_day")
    if not isinstance(rec, dict) or rec.get("d") != _today():
        rec = {"d": _today(), "x": 0}
        user["xm_day"] = rec
    return rec


def game_budget(user: dict) -> int:
    """Cakes the NON-quest sources may pay today. Quests keep their own share: 350 - (today's quest total).
    Rolls the quest set first, so a player who has none yet can never get the quests' share as extra game room."""
    _roll_quests(user)
    return max(DAY_EXTRA_FLOOR, DAY_EARN_MAX - _quest_day_total(user))


def game_room(user: dict) -> int:
    """Cakes the player can still earn from NON-quest sources today."""
    return max(0, game_budget(user) - int(_day_rec(user)["x"]))


def pace_mult(user: dict) -> float:
    """Payout multiplier from how far the player is ahead / behind the day's schedule (1.0 = on schedule)."""
    budget = game_budget(user)
    if budget <= 0:
        return 1.0
    frac_day = (time.time() % 86400) / 86400
    sched = max(PACE_START_SHARE, min(1.0, frac_day / PACE_FULL_AT))
    spent = int(_day_rec(user)["x"]) / budget
    gap = spent - sched                       # > 0 ahead of schedule, < 0 behind
    if gap > 0:
        m = 1 - PACE_AHEAD_SLOPE * gap
    else:
        m = 1 + PACE_BEHIND_SLOPE * (-gap)
    return max(PACE_MIN_MULT, min(PACE_MAX_MULT, m))


def game_pay(user: dict, n: int) -> tuple:
    """Pay `n` cakes from a game (scaled by pace_mult). Returns (cakes_paid, shards_paid);
    what does not fit today's room becomes shards."""
    n = max(0, int(n))
    if n:
        x = n * pace_mult(user)
        n = int(x) + (1 if random.random() < x - int(x) else 0)   # unbiased rounding
        n = max(1, n)
    take = min(n, game_room(user))
    if take:
        add_candies(user, take)
        _day_rec(user)["x"] += take
    over = n - take
    sh = over * OVERFLOW_SHARDS_PER_CAKE
    if sh:
        _add_shards(user, sh)
    return take, sh


def _gtxt(c: int, sh: int) -> str:
    parts = []
    if c:
        parts.append(f"+{c} {CANDY}")
    if sh:
        parts.append(f"+{sh:,} 💠")
    return "  &  ".join(parts) or "nothing"


def award_seize_candies(db: dict, user: dict, global_card: dict) -> int:
    """Kept so the hook in seize_cmd keeps working. /seize gives no cakes any more
    (the 'seize' quest still counts through quest_progress)."""
    return 0


def _grant_card(user: dict, cid: str, card: dict) -> None:
    cards = user.setdefault("cards", {})
    entry = cards.setdefault(cid, {
        "name": card.get("name", "Card"),
        "rarity": card.get("rarity", "Basic 🃏"),
        "amount": 0,
    })
    entry["amount"] = entry.get("amount", 0) + 1


def _locked_series(db: dict) -> set:
    """Anime series locked with /lock_drop (settings['locked_animes']), lower-cased."""
    return {str(a).lower().strip() for a in db.get("settings", {}).get("locked_animes", []) or []}


XM_POOLS = ("login", "store")    # separate Christmas-card reward pools (a card with no pool tag feeds both)


def xm_card_pool(card: dict) -> str:
    """'login', 'store' or 'both' (untagged) for a Christmas card."""
    p = str((card or {}).get("xm_pool", "") or "").lower()
    if p == "none":      # removed from both pools via /xpool
        return "none"
    return p if p in XM_POOLS else "both"


def _pick_card(db: dict, rarities, christmas: bool, pool: str | None = None):
    """Random global card in one of `rarities`.
      christmas=True  -> ONLY cards marked Christmas (is_christmas_card). The series lock is ignored,
                         because Christmas series are normally kept locked so they never drop.
                         `pool` ('login' / 'store') limits it to cards of that reward pool (+ untagged 'both' cards).
      christmas=False -> ONLY non-Christmas cards from UNLOCKED series (not in /lock_drop)."""
    if isinstance(rarities, str):
        rarities = (rarities,)
    locked = set() if christmas else _locked_series(db)
    pool_cards = {
        cid: c for cid, c in db.get("global_cards", {}).items()
        if format_rarity(c.get("rarity", "")) in rarities
        and is_christmas_card(c) == christmas
        and str(c.get("anime", "")).lower().strip() not in locked
        and not (christmas and pool and xm_card_pool(c) not in (pool, "both"))
    }
    pool = pool_cards
    if not pool:
        return None, None
    cid = random.choice(list(pool))
    return cid, pool[cid]


# ==========================================
# PLAYER COMMANDS: /cheer (treats for a replied-to player) and /stocking (shards)
# ==========================================
async def _tot_guard(message: Message, date_key: str, cmd: str, done_text: str):
    """Shared checks for /cheer and /stocking. Returns (db, user, user_id, today) or None (already replied)."""
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return None
    if TOT_COMMUNITY_ONLY and message.chat.type not in ("group", "supergroup"):
        await message.reply(f"{XM_EMOJI} <code>/{cmd}</code> is a <b>community command</b> — "
                            f"use it in the group chat.", parse_mode=ParseMode.HTML)
        return None
    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    if not tot_enabled(db, user_id):
        await message.reply(f"{XM_EMOJI} <code>/{cmd}</code> is not available right now. The Christmas event is off.", parse_mode=ParseMode.HTML)
        return None
    user = db["users"][user_id]
    today = _today()
    if date_key and user.get(date_key) == today:
        await message.reply(done_text, parse_mode=ParseMode.HTML)
        return None
    return db, user, user_id, today


def _treat_window() -> str:
    """Id of the current /cheer limit window (resets every TREAT_WINDOW_HOURS, aligned to 00:00 UTC)."""
    return str(int(time.time() // (TREAT_WINDOW_HOURS * 3600)))


def _treat_reset_in() -> int:
    span = TREAT_WINDOW_HOURS * 3600
    return int(span - time.time() % span)


def _mention(u) -> str:
    return f'<a href="tg://user?id={u.id}">{_esc(u.first_name or "Player")}</a>'


@main_router.message(Command("cheer"))
async def treat_cmd(message: Message):
    """Reply to a player's message with /cheer to give them one random cake/treat.
    Giver: TREAT_DAILY_USES per 12h window. Receiver: up to TREAT_RECEIVE_DAILY_MAX per 12h window."""
    giver_tg = message.from_user
    if is_ghost_banned(giver_tg.id) or is_shadow_banned(giver_tg.id):
        return
    if message.chat.type not in ("group", "supergroup"):
        await message.reply("<b>/cheer</b> works in group chats. Reply to someone's message with /cheer.",
                            parse_mode=ParseMode.HTML)
        return
    target = message.reply_to_message.from_user if message.reply_to_message else None
    if not target:
        await message.reply("Reply to a player's message with <b>/cheer</b> to give them cakes.",
                            parse_mode=ParseMode.HTML)
        return
    if target.is_bot:
        await message.reply("Bots don't eat cake.", parse_mode=ParseMode.HTML)
        return
    if target.id == giver_tg.id:
        await message.reply("You can't send cheer to yourself. Reply to someone else.", parse_mode=ParseMode.HTML)
        return
    if is_ghost_banned(target.id) or is_shadow_banned(target.id):
        return

    gid, tid = str(giver_tg.id), str(target.id)
    db = ensure_user(gid, giver_tg.first_name, giver_tg.username)
    if not tot_enabled(db, gid):
        await message.reply(f"{XM_EMOJI} <code>/cheer</code> is not available right now. The Christmas event is off.", parse_mode=ParseMode.HTML)
        return
    giver = db["users"][gid]
    now = time.time()

    # giver daily limit
    gd = giver.get("xm_treat_day")
    if not isinstance(gd, dict) or gd.get("date") != _treat_window():
        gd = {"date": _treat_window(), "n": 0}
    if gd["n"] >= TREAT_DAILY_USES:
        await message.reply(f"You've used all {TREAT_DAILY_USES} treats for now. They refill in "
                            f"<b>{_fmt_left(_treat_reset_in())}</b>.", parse_mode=ParseMode.HTML)
        return
    # same person twice
    recent = {k: v for k, v in (giver.get("xm_treat_to", {}) or {}).items()
              if now - float(v) < TREAT_SAME_USER_HOURS * 3600}
    if tid in recent:
        left = int(TREAT_SAME_USER_HOURS * 3600 - (now - float(recent[tid])))
        await message.reply(f"You already treated {_mention(target)}. Try someone else, "
                            f"or wait <b>{_fmt_left(left)}</b>.", parse_mode=ParseMode.HTML)
        return

    db = ensure_user(tid, target.first_name, target.username)
    receiver = db["users"][tid]
    giver = db["users"][gid]
    win = _treat_window()
    rec = receiver.get("xm_treat_recv")
    if not isinstance(rec, dict) or rec.get("date") != win:
        rec = {"date": win, "n": 0}
    if rec["n"] >= TREAT_RECEIVE_DAILY_MAX:
        await message.reply(f"{_mention(target)} has had enough treats for now. Try again in {_fmt_left(_treat_reset_in())}.",
                            parse_mode=ParseMode.HTML)
        return

    pieces, direct, bonus = roll_candy_bag(receiver)
    rec["n"] += 1
    receiver["xm_treat_recv"] = rec
    recent[tid] = now
    giver["xm_treat_to"] = recent
    gd["n"] += 1
    giver["xm_treat_day"] = gd
    giver["xm_treat_given"] = int(giver.get("xm_treat_given", 0) or 0) + 1
    receiver["xm_treat_got"] = int(receiver.get("xm_treat_got", 0) or 0) + 1
    save_db()

    # reward lines: one per treat type, named like in /cakes
    got = {}
    for e, _, _ in pieces:
        got[e] = got.get(e, 0) + 1
    lines = [
        f"<b>Cheer for {_mention(target)}</b>",
        f"<blockquote><i>{random.choice(TREAT_LINES)}</i></blockquote>",
        f"~ {_mention(giver_tg)}",
        "",
        "<b>[ REWARD ] : </b>",
    ]
    for e, n in got.items():
        lines.append(f"+ {n} {_reward_name(e, n)} {e}")
    if bonus:
        lines.append(f"+ {bonus} Collector Bonus {CANDY}")
    await message.reply("\n".join(lines), parse_mode=ParseMode.HTML)


_TRICK_ICON = {"g": "🪨", "s": "💠", "c": CANDY}


def _trick_text(game: dict, who: str, result: str = "") -> str:
    """The /stocking Stocking Shelf card. Bold only."""
    lines = ["「 🧦 STOCKING SHELF 」", "━━━━━━━━━━━━━━━━━"]
    if not result:
        lines += [f"Pick a stocking {who}"]
    else:
        lines += [who, "", result]
    return "<b>" + "\n".join(lines) + "</b>\n<blockquote><i>" + _esc(game["quote"]) + "</i></blockquote>"


def _trick_kb(owner: str, game: dict) -> InlineKeyboardMarkup:
    done = bool(game.get("done"))
    row, rows = [], []
    for i, c in enumerate(game["cells"]):
        if done:
            e = _TRICK_ICON.get(c, "🪨")
            row.append(_btn(f"[ {e} ]" if i == game.get("pick") else e,
                            "danger" if c == "g" else "success", callback_data=f"xmtk_{owner}_x"))
        else:
            row.append(_btn("🧦", "primary", callback_data=f"xmtk_{owner}_{i}"))
        if len(row) == 3:
            rows.append(row)
            row = []
    if row:
        rows.append(row)
    return InlineKeyboardMarkup(inline_keyboard=rows)


@main_router.message(Command("stocking"))
async def trick_cmd(message: Message):
    g = await _tot_guard(message, None, "stocking", "")
    if not g:
        return
    db, user, user_id, today = g
    game = user.get("xm_trick_game")
    pending = isinstance(game, dict) and not game.get("done")
    if not pending:
        now = time.time()
        day = user.get("xm_trick_day")
        if not isinstance(day, dict) or day.get("date") != today:
            day = {"date": today, "n": 0}
        cd_left = int(float(user.get("xm_trick_last", 0) or 0) + TRICK_INTERVAL_HOURS * 3600 - now)
        if day["n"] >= TRICK_DAILY_USES:
            left = max(int(86400 - now % 86400), cd_left)
            await message.reply(f"<b>{XM_EMOJI} You've used all {TRICK_DAILY_USES} stockings today. "
                                f"Next one in {_fmt_left(left)}.</b>", parse_mode=ParseMode.HTML)
            return
        if cd_left > 0:
            await message.reply(f"<b>{XM_EMOJI} The shelf is resting. Next stocking in {_fmt_left(cd_left)}.</b>",
                                parse_mode=ParseMode.HTML)
            return
        cells = ["g"] * TRICK_COAL + ["s"] * TRICK_SHARD_STOCKINGS + ["c"] * TRICK_CANDY_STOCKINGS
        random.shuffle(cells)
        lo, hi = TRICK_SHARD_RANGE
        game = {"date": today, "cells": cells,
                "shards": random.randint(lo // 50, hi // 50) * 50,
                "candy": random.randint(*TRICK_CANDY_RANGE),
                "quote": random.choice(TRICK_LINES), "done": False}
        user["xm_trick_game"] = game
        save_db()
    await message.reply(_trick_text(game, _mention(message.from_user)),
                        reply_markup=_trick_kb(user_id, game), parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("xmtk_"))
async def xmtk_cb(cq: CallbackQuery):
    _, owner, pick = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "This isn't your stocking shelf. Use /stocking.", show_alert=True)
        return
    if pick == "x":
        await _safe_answer(cq)
        return
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    user = db["users"][owner]
    if not tot_enabled(db, owner):
        await _safe_answer(cq, "/stocking is not available right now. The Christmas event is off.", show_alert=True)
        return
    game = user.get("xm_trick_game")
    if not isinstance(game, dict) or game.get("done"):
        await _safe_answer(cq, "This game is over. Use /stocking for a new one.", show_alert=True)
        try:
            await cq.message.edit_reply_markup(reply_markup=None)
        except Exception:
            pass
        return
    try:
        idx = int(pick)
        kind = game["cells"][idx]
    except (ValueError, IndexError):
        await _safe_answer(cq, "Unknown stocking.", show_alert=True)
        return
    today = _today()
    game["done"], game["pick"] = True, idx
    day = user.get("xm_trick_day")
    if not isinstance(day, dict) or day.get("date") != today:
        day = {"date": today, "n": 0}
    day["n"] += 1
    user["xm_trick_day"] = day
    user["xm_trick_date"] = today
    user["xm_trick_last"] = time.time()
    user["xm_trick_count"] = int(user.get("xm_trick_count", 0) or 0) + 1
    if kind == "s":
        _add_shards(user, int(game["shards"]))
        user["xm_trick_wins"] = int(user.get("xm_trick_wins", 0) or 0) + 1
        result = (f"[ REWARD ] : + {game['shards']} Nexus Shards 💠\n"
                  f"[ SHARDS ] : {int(user.get('nexus_shards', 0) or 0):,} 💠")
        quote, toast = random.choice(TRICK_WIN_LINES), f"+{game['shards']} shards!"
    elif kind == "c":
        c, sh = game_pay(user, int(game["candy"]))
        user["xm_trick_wins"] = int(user.get("xm_trick_wins", 0) or 0) + 1
        result = (f"[ REWARD ] : {_gtxt(c, sh)} Rare Cake\n"
                  f"[ CAKES ] : {candies_of(user):,} {CANDY}")
        quote, toast = "A rare cake, tucked at the bottom of the stocking.", f"{_gtxt(c, sh).replace('  &  ', ' ')} rare cake!"
    else:
        result = "[ REWARD ] : None. A lump of coal 🪨 was hiding here."
        quote, toast = random.choice(TRICK_LOSE_LINES), "Coal! Nothing this time."
    game["quote"] = quote
    drop = _drop_snowman_item(user) if kind != "g" else ""
    save_db()
    await _edit_card(cq, _trick_text(game, _mention(cq.from_user), result) + drop, _trick_kb(owner, game))
    await _safe_answer(cq, toast)


@main_router.message(Command("xmasinfo"))
async def xmasinfo_info_cmd(message: Message):
    if is_ghost_banned(message.from_user.id) or is_shadow_banned(message.from_user.id):
        return
    await message.reply(
        f"<b>「 {XM_EMOJI} CHRISTMAS CHEER 」\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"[ /cheer ] {CANDY}\n"
        f"Reply to a player to give them 1-2 cakes.\n"
        f"[ LIMIT ] : {TREAT_DAILY_USES} times every {TREAT_WINDOW_HOURS}h\n\n"
        f"[ /stocking ] 🧦\n"
        f"Pick a stocking: shards 💠, a rare cake {CANDY} or coal.\n"
        f"[ LIMIT ] : {TRICK_DAILY_USES} times a day, {TRICK_INTERVAL_HOURS}h apart\n\n"
        f"[ NOTE ] : Both work in the group chat. Convert treats at /cakes.</b>",
        parse_mode=ParseMode.HTML)


XM_CANDIES_IMAGE = ""   # TODO: paste your Christmas image URL (empty = text only)


@main_router.message(Command("cakes", "candies"))
async def candies_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return
    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    u = db["users"][user_id]
    await _reply_image(message, XM_CANDIES_IMAGE, candies_text(u), candies_kb(user_id))


# ==========================================
# CAKE STORE: /xmstore
# ==========================================
def _store_date_gate(user: dict, key: str):
    """'This item can be purchased from 25 December 2026' while the item's start date hasn't arrived, else None."""
    when = STORE_AVAILABLE_FROM.get(key)
    if not when:
        return None
    start = datetime(*when, tzinfo=timezone.utc)
    if datetime.now(timezone.utc) >= start:
        return None
    return f"This item can be purchased from {start.day} {start.strftime('%B %Y')}"


def _store_gate(db: dict, user: dict, key: str):
    """Reason text if this store item is still locked for the player, else None."""
    date_gate = _store_date_gate(user, key)
    if date_gate:
        return date_gate
    need = STORE_REQ_ADVENT_DAYS.get(key)
    if need:
        have = len(_advent(db, user)["days"])
        if have < need:
            return f"Locked — finish {need} advent days first ({have}/{need}). See /advent."
    return None


XM_STORE_IMAGE = ""   # TODO: paste your Christmas image URL (empty = text only)

# Clean, emoji-free names for the store UI (STORE_ITEMS labels stay untouched for the web API).
STORE_NAMES = {
    "sh500":  "500 Nexus Shards",
    "elite":  "Random Elite Card",
    "divine": "Random Divine Card",
    "xmcard": "Mystery Christmas Card",
}
STORE_BTN_NAMES = {
    "sh500":  "500 Shards",
    "elite":  "Elite Card",
    "divine": "Divine Card",
    "xmcard": "Christmas Card",
}


def _store_name(key: str) -> str:
    item = STORE_ITEMS.get(key)
    return STORE_NAMES.get(key) or (item[0] if item else key)


def _store_text(db: dict, user: dict, note: str = "") -> str:
    """The /xmstore card. Bold only on the title and item names."""
    bought = user.get("xm_bought", {})
    lines = [f"<b>「 {XM_EMOJI} CAKE STORE 」</b>", "━━━━━━━━━━━━━━━━━"]
    for n, (key, (_label, price, limit, _k, _v)) in enumerate(STORE_ITEMS.items(), 1):
        have = bought.get(key, 0)
        date_gate = _store_date_gate(user, key)
        if have >= limit:
            status = "Sold out"
        elif date_gate:
            status = f"{have}/{limit} bought"
        elif _store_gate(db, user, key):
            status = "Locked"
        else:
            status = f"{have}/{limit} bought"
        lines += [f"<b>[ {n}. {_store_name(key)} ]</b>", f"Price : {'????' if date_gate else format(price, ',')} {CANDY}  |  {status}"]
        if date_gate and have < limit:
            lines.append(date_gate)
        lines.append("")
    if note:
        lines += [note, ""]
    lines.append(f"• Your Cakes : {candies_of(user):,} {CANDY}")
    return ("\n".join(lines) + "\n\n<blockquote>[ NOTE ] : Earn cakes from /advent quests and /cheer. "
            "The Mystery Christmas Card is limited to 1 per player</blockquote>")


def _store_kb(user_id: str) -> InlineKeyboardMarkup:
    nums = [_btn(str(n), "primary", callback_data=f"xmbuy_{user_id}_{key}")
            for n, key in enumerate(STORE_ITEMS, 1)]
    return InlineKeyboardMarkup(inline_keyboard=[
        nums,
        [_btn("Close", "danger", callback_data=f"xmclose_{user_id}")],
    ])


def _purchase(db: dict, user: dict, key: str):
    """Validate, charge and grant one store item (used by the bot and the web API).
    Returns (error_text | None, result dict)."""
    item = STORE_ITEMS.get(key)
    if not item:
        return "Item not found.", None
    if not event_active(db):
        return "The store is closed.", None
    label, price, limit, kind, value = item
    bought = user.setdefault("xm_bought", {})
    if bought.get(key, 0) >= limit:
        return "You've reached the limit for this item.", None
    gate = _store_gate(db, user, key)
    if gate:
        return gate, None
    if candies_of(user) < price:
        return f"Not enough cakes — you need {price - candies_of(user)} more.", None

    # Work out the prize BEFORE charging, so an empty pool never eats cakes.
    card_id, card = None, None
    if kind == "shards":
        prize, name, rarity = f"+{value} Nexus Shards", f"{value} Nexus Shards", ""
    else:
        card_id, card = _pick_card(db, value, christmas=(kind == "xmcard"), pool="store")
        if not card:
            return "That item is out of stock right now — you weren't charged.", None
        name, rarity = str(card.get("name", "Card")), format_rarity(card.get("rarity", ""))
        prize = f"{_esc(name)} [{rarity}]"

    user["xm_candies"] = candies_of(user) - price
    bought[key] = bought.get(key, 0) + 1
    if kind == "shards":
        _add_shards(user, value)
    else:
        _grant_card(user, card_id, card)
    save_db()
    return None, {"label": label, "prize": prize, "card": card, "card_id": card_id,
                  "name": name, "rarity": rarity, "shards": value if kind == "shards" else 0}


@main_router.message(Command("xmstore"))
async def xmstore_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return
    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    if not _ev_on(db, user_id):
        await message.reply("<b>The Christmas store is closed right now.</b>", parse_mode=ParseMode.HTML)
        return
    await _reply_image(message, XM_STORE_IMAGE, _store_text(db, db["users"][user_id]), _store_kb(user_id))


@main_router.callback_query(F.data.startswith("xmcv_"))
async def xmcv_cb(cq: CallbackQuery):
    """Convert treat items from the bag into 🎂 (shards: store only)."""
    _, owner, which, to = cq.data.split("_", 3)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "This isn't your menu.", show_alert=True)
        return
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    if not _ev_on(db, owner):
        await _safe_answer(cq, "The event isn't running right now.", show_alert=True)
        return
    if to != "c":
        await _safe_answer(cq, "Cake to Shards is only available in the store (/xmstore).", show_alert=True)
        return
    user = db["users"][owner]
    stock = user.setdefault("xm_candy_stock", {})
    if which == "a":
        targets = [t[0] for t in CANDY_TYPES[1:]]
    else:
        try:
            targets = [CANDY_TYPES[int(which)][0]]
        except (ValueError, IndexError):
            await _safe_answer(cq, "Unknown treat.", show_alert=True)
            return
        if targets[0] == CANDY:
            await _safe_answer(cq, "🎂 is the main currency — nothing to convert.", show_alert=True)
            return
    value, taken = 0, []
    for e in targets:
        n = int(stock.get(e, 0) or 0)
        if n > 0:
            value += n * _candy_value(e)
            taken.append(f"{e}×{n}")
            stock[e] = 0
    if value <= 0:
        await _safe_answer(cq, "Nothing to convert.", show_alert=True)
        return
    add_candies(user, value)
    msg = f"{' '.join(taken)} converted to +{value} {CANDY}"
    save_db()
    try:
        await _edit_card(cq, convert_text(user, msg), convert_kb(owner, user, _from_home(cq)))
    except Exception:
        pass
    await _safe_answer(cq, msg)


@main_router.callback_query(F.data.startswith("xmcm_"))
async def xmcm_cb(cq: CallbackQuery):
    """/cakes <-> convert screen."""
    _, owner, view = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "This isn't your menu.", show_alert=True)
        return
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    user = db["users"][owner]
    home = view.endswith("h")
    if (view[:-1] if home else view) == "open":
        text, kb = convert_text(user), convert_kb(owner, user, home)
    else:
        text, kb = candies_text(user), candies_kb(owner, home)
    try:
        await _edit_card(cq, text, kb)
    except Exception:
        pass
    await _safe_answer(cq)


@main_router.callback_query(F.data.startswith("xmclose_"))
async def xmclose_cb(cq: CallbackQuery):
    if str(cq.from_user.id) != cq.data.split("_", 1)[1]:
        await _safe_answer(cq, "This isn't your menu.", show_alert=True)
        return
    try:
        await cq.message.delete()
    except Exception:
        pass
    await _safe_answer(cq)


@main_router.callback_query(F.data.startswith("xmbuy_"))
async def xmbuy_cb(cq: CallbackQuery):
    """Step 1: tapped an item -> confirmation screen."""
    _, owner, key = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "This isn't your menu.", show_alert=True)
        return
    item = STORE_ITEMS.get(key)
    if not item:
        await _safe_answer(cq, "Item not found.", show_alert=True)
        return
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    if not _ev_on(db, owner):
        await _safe_answer(cq, "The store is closed.", show_alert=True)
        return
    label, price, limit, *_ = item
    user = db["users"][owner]
    if user.get("xm_bought", {}).get(key, 0) >= limit:
        await _safe_answer(cq, "You've reached the limit for this item.", show_alert=True)
        return
    gate = _store_gate(db, user, key)
    if gate:
        await _safe_answer(cq, gate, show_alert=True)
        return
    if candies_of(user) < price:
        await _safe_answer(cq, f"Not enough cakes — you need {price - candies_of(user)} more.", show_alert=True)
        return
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_btn(f"Buy for {price:,}", "success", callback_data=f"xmok_{owner}_{key}")],
        [_btn("Back", "danger", callback_data=f"xmback_{owner}")],
    ])
    text = (f"<b>「 {XM_EMOJI} CONFIRM PURCHASE 」</b>\n━━━━━━━━━━━━━━━━━\n"
            f"<b>[ {_store_name(key)} ]</b>\n"
            f"Price : {price:,} {CANDY}\n"
            f"Balance : {candies_of(user):,} {CANDY}\n"
            f"After purchase : {candies_of(user) - price:,} {CANDY}")
    await _edit_card(cq, text, kb)
    await _safe_answer(cq)


@main_router.callback_query(F.data.startswith("xmback_"))
async def xmback_cb(cq: CallbackQuery):
    owner = cq.data.split("_", 1)[1]
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "This isn't your menu.", show_alert=True)
        return
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    await _edit_card(cq, _store_text(db, db["users"][owner]), _store_kb(owner))
    await _safe_answer(cq)


@main_router.callback_query(F.data.startswith("xmok_"))
async def xmok_cb(cq: CallbackQuery):
    """Step 2: confirmed -> re-validate, charge, grant."""
    _, owner, key = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "This isn't your menu.", show_alert=True)
        return
    item = STORE_ITEMS.get(key)
    if not item:
        await _safe_answer(cq, "Item not found.", show_alert=True)
        return
    db = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
    if not _ev_on(db, owner):
        await _safe_answer(cq, "The store is closed.", show_alert=True)
        return

    user = db["users"][owner]
    err, res = _purchase(db, user, key)
    if err:
        await _safe_answer(cq, err, show_alert=True)
        return
    prize_text, card = res["prize"], res["card"]

    text = (f"<b>「 {XM_EMOJI} PURCHASE COMPLETE 」</b>\n━━━━━━━━━━━━━━━━━\n"
            f"<b>[ {_store_name(key)} ]</b>\n"
            f"You got : <b>{prize_text}</b>\n"
            f"Remaining : {candies_of(user):,} {CANDY}")
    kb = InlineKeyboardMarkup(inline_keyboard=[[_btn("Back to store", "primary", callback_data=f"xmback_{owner}")]])
    if card and card.get("file_id"):
        try:
            await cq.message.reply_photo(photo=card["file_id"], caption=text, parse_mode=ParseMode.HTML)
            await _edit_card(cq, _store_text(db, user), _store_kb(owner))
            await _safe_answer(cq, "Purchased!")
            return
        except Exception:
            pass
    await _edit_card(cq, text, kb)
    await _safe_answer(cq, "Purchased!")


# ==========================================
# DAILY QUESTS (/advent)
# ==========================================
DAILY_QUEST_COUNT = 5            # quests handed out per player per UTC day
ALL_DONE_BONUS = 40              # extra cakes for finishing every quest of the day
QUEST_NOTIFY = True              # DM the player when a quest completes (best effort)

# Advent = the event-long goal. An "advent day" counts when the player finishes at least
# ADVENT_DAY_MIN_QUESTS of that day's quests; ADVENT_DAYS_REQUIRED such days unlock the
# Christmas Divine in /xmstore (STORE_REQ_ADVENT_DAYS).
ADVENT_DAYS_REQUIRED = 7
ADVENT_DAY_MIN_QUESTS = DAILY_QUEST_COUNT      # default: all of the day's quests
ADVENT_REWARD_RARITY = "Divine ❄️"             # the Christmas Divine sold in /xmstore

# key -> (text, (min, max) target, step, cake reward)
QUESTS = {
    "shards":      ("Earn {t} shards",                                 (1000, 2000), 100, 45),
    "versus_play": ("Play {t} versus matches",                         (4, 6),         1, 32),
    "guess":       ("Correctly guess {t} cards",                       (10, 20),       1, 40),
    "scramble":    ("Play {t} Scramble games",                         (10, 20),       1, 40),
    "seize":       ("Seize {t} cards",                                 (2, 4),         1, 25),
    "mines":       ("Play {t} Mines games",                            (2, 5),         1, 25),
    "airdrop":     ("Claim your airdrop",                              (1, 1),         1, 30),
    "roll":        ("Use /roll {t} times",                             (11, 15),       1, 32),
    "throw":       ("Use /throw {t} times",                            (12, 18),       1, 32),
    "burn":        ("Burn {t} cards",                                  (2, 5),         1, 25),
    "trade":       ("Complete {t} trades",                             (2, 4),         1, 40),
    "versus_win":  ("Win {t} versus matches",                          (2, 4),         1, 40),
    "store_buy":   ("Buy {t} cards from the online or offline store",  (1, 3),         1, 32),
    "match":       ("Play {t} Match games",                            (8, 10),        1, 40),
    "spin":        ("Spin the Lucky Spin 1 time",                      (1, 1),         1, 30),
}


def _today() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


def _roll_quests(user: dict) -> dict:
    """Return today's quest set for this user, creating it on first use."""
    q = user.get("xm_quests")
    if isinstance(q, dict) and q.get("date") == _today():
        return q
    items = []
    for key in random.sample(list(QUESTS), min(DAILY_QUEST_COUNT, len(QUESTS))):
        _text, (lo, hi), step, reward = QUESTS[key]
        target = random.randint(lo // step, hi // step) * step
        items.append({"k": key, "t": target, "p": 0, "r": reward, "done": False, "claimed": False})
    q = {"date": _today(), "items": items, "bonus": False}
    user["xm_quests"] = q
    return q


async def _send_quiet(uid: str, text: str) -> None:
    try:
        await bot.send_message(chat_id=int(uid), text=text, parse_mode=ParseMode.HTML)
    except Exception:
        pass


def _notify(uid: str, text: str) -> None:
    if not QUEST_NOTIFY:
        return
    try:
        asyncio.get_running_loop().create_task(_send_quiet(uid, text))
    except RuntimeError:
        pass   # not inside the event loop


def _it_claimed(it: dict) -> bool:
    """Reward already paid? Quests finished before the claim system existed have no 'claimed' key
    and were paid automatically, so a done quest without the key counts as claimed."""
    return bool(it.get("claimed", it.get("done", False)))


def _bonus_ready(q: dict) -> bool:
    return bool(q["items"]) and all(i["done"] for i in q["items"]) and not q.get("bonus")


def claim_quest_rewards(user: dict) -> tuple:
    """Pay every finished-but-unclaimed quest of today. Returns (cakes paid, quests claimed)."""
    q = _roll_quests(user)
    total = n = 0
    for it in q["items"]:
        if it["done"] and not _it_claimed(it):
            it["claimed"] = True
            total += int(it["r"])
            n += 1
    if total:
        add_candies(user, total)
        save_db()
    return total, n


def claim_bonus(user: dict) -> int:
    """Pay today's all-quests bonus if it's ready. Returns the cakes paid (0 if not ready)."""
    q = _roll_quests(user)
    if not _bonus_ready(q):
        return 0
    q["bonus"] = True
    add_candies(user, ALL_DONE_BONUS)
    save_db()
    return ALL_DONE_BONUS


def _advent(db: dict, user: dict) -> dict:
    """Per-event advent record: {'event': id, 'days': [dates]}."""
    eid = _state(db).get("event_id", 0)
    h = user.get("xm_advent")
    if not isinstance(h, dict) or h.get("event") != eid:
        h = {"event": eid, "days": []}
        user["xm_advent"] = h
    return h


def quest_progress(user_id, key: str, amount: int = 1, db: dict | None = None) -> None:
    """Add `amount` to today's quest `key` for this user (no-op if the event is off,
    the user doesn't have that quest today, or it's already done). Safe to call anywhere."""
    try:
        db = db or load_db()
        if not advent_enabled(db, user_id) or amount <= 0:
            return
        uid = str(user_id)
        user = db.get("users", {}).get(uid)
        if not user:
            return
        q = _roll_quests(user)
        changed, notes = False, []
        for it in q["items"]:
            if it["k"] != key or it["done"]:
                continue
            it["p"] = min(it["t"], it["p"] + int(amount))
            changed = True
            if it["p"] >= it["t"]:
                it["done"] = True
                it["claimed"] = False                      # paid when the player taps Claim Reward in /advent
                text = QUESTS[key][0].format(t=it["t"])
                notes.append(f"[ Quest complete ]: {_esc(text)}\n\n- {it['r']} cakes {CANDY} are ready to claim !")
        if changed and sum(1 for i in q["items"] if i["done"]) >= ADVENT_DAY_MIN_QUESTS:
            h = _advent(db, user)
            if q["date"] not in h["days"]:
                h["days"].append(q["date"])
                notes.append(f"[ Advent day complete ]: {len(h['days'])}/{ADVENT_DAYS_REQUIRED} days")
        if changed and _bonus_ready(q):
            notes.append(f"[ All daily quests done ]\n\n- {ALL_DONE_BONUS} cakes {CANDY} bonus is ready to claim !")
        if changed:
            save_db()
        if notes:
            _notify(uid, f"<b>「 {XM_EMOJI} CHRISTMAS QUEST 」\n━━━━━━━━━━━━━━━━━\n" + "\n\n".join(notes) + "</b>")
    except Exception as e:   # a quest bug must never break /roll, /seize, etc.
        print(f"[christmas] quest_progress error: {e}")


def assign_quests_all(db: dict) -> int:
    """Hand today's quests to EVERY player (skips banned). Returns how many got a new set."""
    n = 0
    for uid, u in db.get("users", {}).items():
        if not isinstance(u, dict):
            continue
        try:
            if is_ghost_banned(int(uid)) or is_shadow_banned(int(uid)):
                continue
        except ValueError:
            continue
        before = (u.get("xm_quests") or {}).get("date") if isinstance(u.get("xm_quests"), dict) else None
        _roll_quests(u)
        _advent(db, u)
        if before != _today():
            n += 1
    if n:
        save_db()
    return n


_midnight_task = None


async def _midnight_loop():
    """Every 00:00 UTC: if advent is on, assign the new day's quests to everyone."""
    while True:
        now = time.time()
        await asyncio.sleep(86400 - (now % 86400) + 3)
        try:
            db = load_db()
            if advent_enabled(db):
                print(f"[christmas] midnight: assigned quests to {assign_quests_all(db)} player(s)")
        except Exception as e:
            print(f"[christmas] midnight assign error: {e}")


def ensure_midnight_task() -> None:
    global _midnight_task
    if _midnight_task and not _midnight_task.done():
        return
    try:
        _midnight_task = asyncio.get_running_loop().create_task(_midnight_loop())
    except RuntimeError:
        pass


@main_router.startup()
async def _xm_startup():
    ensure_midnight_task()
    try:
        db = load_db()
        if advent_enabled(db):
            assign_quests_all(db)      # catch up after a restart
    except Exception as e:
        print(f"[christmas] startup assign error: {e}")


def _bar(p: int, t: int, width: int = 8) -> str:
    filled = 0 if t <= 0 else int(width * min(p, t) / t)
    return "▰" * filled + "▱" * (width - filled)


XM_ADVENT_IMAGE = "https://i.postimg.cc/FsDfHNQg/file-00000000906882469cc849f760d66409.png"


def _advent_text(db: dict, user: dict, uid_int) -> str:
    """The /advent card. Bold only (the whole text is one bold block)."""
    q = _roll_quests(user)
    dn = advent_day(db)
    head = f"「 {XM_EMOJI} ADVENT 」" + (f" —  Day [ {dn[0]}/{dn[1]} ]" if dn else "")
    lines = [head, "━━━━━━━━━━━━━━━━━"]
    for it in q["items"]:
        text = _esc(QUESTS[it["k"]][0].format(t=it["t"]))
        lines += [f"[QUEST] {text}",
                  f"[REWARD] —  {it['r']} {CANDY}",
                  f"[PROGRESS] {_bar(it['p'], it['t'])} {it['p']}/{it['t']}"]
        if it["done"]:
            lines.append("[STATUS] — Claimed ✅" if _it_claimed(it) else "[STATUS] — Ready to claim 🎁")
        lines.append("")
    done = sum(1 for i in q["items"] if i["done"])
    lines.append(f"[TODAY] : [ {done} / {len(q['items'])} ] Done")
    if q.get("bonus"):
        lines.append(f"[BONUS] : Claimed [{ALL_DONE_BONUS} Cake {CANDY}] ✅")
    elif _bonus_ready(q):
        lines.append(f"[BONUS] : Ready to claim [{ALL_DONE_BONUS} Cake {CANDY}] 🎁")
    else:
        lines.append(f"[BONUS] : Complete {len(q['items'])} Quest To get [{ALL_DONE_BONUS} Cake {CANDY}]")
    return "<b>" + "\n".join(lines) + "</b>"


def _advent_kb(user: dict, owner: str, home: bool = False) -> InlineKeyboardMarkup:
    q = _roll_quests(user)
    rows = [[_btn(f"Open {XM_EMOJI} App", "primary", url=XM_MINIAPP_LINK)]]
    if any(i["done"] and not _it_claimed(i) for i in q["items"]):  # only when a finished quest is waiting to be claimed
        rows.append([_btn("Claim Reward", "success", callback_data=f"xmq_reward_{owner}")])
    if _bonus_ready(q):
        rows.append([_btn("Claim Bonus", "success", callback_data=f"xmq_bonus_{owner}")])
    rows.append([_btn("Refresh", "primary", callback_data=f"xmq_refresh_{owner}")])
    if home:
        rows.append(_home_row(owner))
    return InlineKeyboardMarkup(inline_keyboard=rows)


@main_router.message(Command("advent"))
async def advent_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return
    ensure_midnight_task()
    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    if not _ev_on(db, uid_int):
        await message.reply(f"{XM_EMOJI} The Christmas event isn't running right now.", parse_mode=ParseMode.HTML)
        return
    if not advent_enabled(db, uid_int):
        await message.reply(f"🕯 <b>Advent is switched off right now.</b> Quests are paused until an admin turns it on.",
                            parse_mode=ParseMode.HTML)
        return
    user = db["users"][user_id]
    _roll_quests(user)
    _advent(db, user)
    save_db()
    await _reply_image(message, XM_ADVENT_IMAGE, _advent_text(db, user, uid_int), _advent_kb(user, user_id))


@main_router.callback_query(F.data.startswith("xmq_"))
async def xmq_cb(cq: CallbackQuery):
    _, kind, owner = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "Open your own quests with /advent.", show_alert=True)
        return
    db = load_db()
    user = db.get("users", {}).get(owner)
    if not user or not _ev_on(db, owner) or not advent_enabled(db, int(owner)):
        await _safe_answer(cq, "Advent isn't running right now.", show_alert=True)
        return
    if kind == "refresh":
        got, msg = 1, "Refreshed ✅"
        save_db()
    elif kind == "bonus":
        got = claim_bonus(user)
        msg = f"Bonus claimed! +{got} {CANDY}" if got else "No bonus to claim yet."
    else:
        got, n = claim_quest_rewards(user)
        msg = f"Claimed {n} quest reward(s): +{got} {CANDY}" if got else "Nothing to claim yet. Finish a quest first."
    await _edit_card(cq, _advent_text(db, user, int(owner)), _advent_kb(user, owner, _from_home(cq)))
    await _safe_answer(cq, msg, show_alert=not got)


# ==========================================
# THE 7-NIGHT LOGIN EVENT (ads -> shards / cards): /xmlogin shows it, christmas.html claims it
# ==========================================
def _gap(a: str, b: str) -> int:
    f = "%Y-%m-%d"
    return (datetime.strptime(b, f) - datetime.strptime(a, f)).days


def _login(db: dict, user: dict) -> dict:
    """Per-event login record: {'event': id, 'streak': nights claimed in a row, 'last': date}."""
    eid = _state(db).get("event_id", 0)
    h = user.get("xm_login")
    if not isinstance(h, dict) or h.get("event") != eid:
        _snapshot_login(user, h)                 # keep the old progress so /stxm fixlogin can restore it
        h = {"event": eid, "streak": 0, "last": None}
        user["xm_login"] = h
    return h


def _snapshot_login(user: dict, h) -> None:
    """Remember a login record that is about to be reset (event id changed / streak broken)."""
    if isinstance(h, dict) and int(h.get("streak", 0) or 0) > 0:
        prev = user.get("xm_login_prev")
        if not isinstance(prev, dict) or int(prev.get("streak", 0) or 0) <= int(h.get("streak", 0)):
            user["xm_login_prev"] = {"streak": int(h["streak"]), "last": h.get("last"), "at": time.time()}


def _catchup_open(db: dict, user: dict) -> bool:
    """Catch-up opens for a player when they can no longer finish all nights at one night per day:
    nights still to claim > event days still available to them. It closes again by itself once they
    are back on pace, so they only catch up as much as they need. Nights stay sequential."""
    dn = event_day(db) if event_active(db) else None
    if not dn:
        return False
    day, total = dn
    h = _login(db, user)
    nights_left = len(LOGIN_EVENT) - int(h.get("streak", 0) or 0)
    if nights_left <= 0:
        return False
    days_left = total - day + (0 if h.get("last") == _today() else 1)   # today only counts if not claimed yet
    return nights_left > days_left


def _afford(streak: int, seen: int) -> tuple:
    """(how many nights the `seen` ads pay for, ads those nights cost), counting from night streak+1."""
    k = cost = 0
    for d in LOGIN_EVENT[streak:]:
        if cost + d["ads"] > seen:
            break
        cost += d["ads"]
        k += 1
    return k, cost


def _xm_night_gate(night_idx: int):
    """Reason text if LOGIN_EVENT[night_idx] pays a Christmas card and today is not its allowed date, else None."""
    if night_idx >= len(LOGIN_EVENT) or not LOGIN_EVENT[night_idx].get("xmcard") or not LOGIN_XMCARD_DATE:
        return None
    y, m, d = LOGIN_XMCARD_DATE
    day = datetime(y, m, d, tzinfo=timezone.utc).date()
    today = datetime.now(timezone.utc).date()
    ok = (today == day) if LOGIN_XMCARD_ONLY_ON_DAY else (today >= day)
    if ok:
        return None
    label = f"{day.day} {day.strftime('%B')}"
    if today > day:
        return f"The Christmas card night could only be claimed on {label}."
    return f"The Christmas card night can only be claimed on {label}."


def _login_view(db: dict, user: dict):
    """(nights claimed in the current run, can claim tonight?, streak just broke?, catch-up?)
    catch-up = exactly ONE night was missed: tonight completes the missed night AND tonight together."""
    h = _login(db, user)
    today, last, streak = _today(), h.get("last"), int(h.get("streak", 0))
    if streak >= len(LOGIN_EVENT):
        return streak, False, False, False      # finished all nights: nothing more to claim or watch this event
    if _xm_night_gate(streak):
        return streak, False, False, False      # next night pays the Christmas card and it is not its date yet
    if _catchup_open(db, user):
        return streak, True, False, False       # catch-up window: keep progress, claim missed nights together
    broken = catchup = False
    if last and last != today:
        if streak > 0 and _gap(last, today) == 2 and streak + 1 < len(LOGIN_EVENT) and not _xm_night_gate(streak + 1):
            catchup = True                      # missed one night: claim it together with tonight
        # missed more than one night: progress is kept (no reset), claim tonight's night as normal
    return streak, last != today, broken, catchup


def login_completed(db: dict, user: dict) -> bool:
    """True once the player has claimed all nights of the login event (no more ads / claims)."""
    return int(_login(db, user).get("streak", 0)) >= len(LOGIN_EVENT)


def _nights_due(streak: int, catchup: bool, bulk: bool = False) -> tuple:
    """The LOGIN_EVENT nights that tonight's claim pays out (2 when catching up a missed night;
    every remaining night in the final catch-up window)."""
    if bulk:
        return LOGIN_EVENT[streak:streak + 1]     # catch-up is sequential: one night at a time, in order
    return LOGIN_EVENT[streak:streak + (2 if catchup else 1)]


def _ads_needed(streak: int, catchup: bool, bulk: bool = False) -> int:
    nights = _nights_due(streak, catchup, bulk)
    return sum(d["ads"] for d in nights) if nights else LOGIN_EVENT[-1]["ads"]


def _ads_today(user: dict) -> int:
    a = user.get("xm_login_ads")
    return int(a.get("n", 0)) if isinstance(a, dict) and a.get("date") == _today() else 0


def record_ad(db: dict, user: dict, uid=None) -> int:
    """Count one confirmed rewarded ad toward tonight's login reward. Called from the Adsgram
    reward postback only (never trust the client). Returns the ads counted tonight."""
    user["xm_ads_total"] = int(user.get("xm_ads_total", 0) or 0) + 1      # lifetime confirmed ads (/xmstats)
    d = user.get("xm_ads_day")
    if not isinstance(d, dict) or d.get("date") != _today():
        d = {"date": _today(), "n": 0}
    d["n"] += 1
    user["xm_ads_day"] = d
    save_db()
    if not login_enabled(db, uid):
        return 0
    streak, can, _broken, catchup = _login_view(db, user)
    if not can:
        return _ads_today(user)
    n = min(_ads_needed(streak, catchup, _catchup_open(db, user)), _ads_today(user) + 1)
    user["xm_login_ads"] = {"date": _today(), "n": n}
    save_db()
    return n


def _reward_text(day: dict) -> str:
    parts = []
    if day.get("shards"):
        parts.append(f"{day['shards']:,} Nexus Shards 💠")
    if day.get("card"):
        parts.append(f"1 random {day['card']} card")
    if day.get("xmcard"):
        parts.append(f"1 random Christmas {XM_EMOJI} card")
    return " + ".join(parts)


def claim_login(db: dict, user: dict, uid=None):
    """Claim tonight's reward once enough ads were counted. If exactly one night was missed,
    the missed night and tonight are paid together (ads of both nights are needed).
    Returns (ok, {'day','nights','catchup','shards','cards':[{'name','rarity'}]} | {'error'})."""
    if not event_active(db):
        return False, {"error": "The Christmas event isn't running right now."}
    if not login_enabled(db, uid):
        return False, {"error": "The login event is switched off right now."}
    if login_completed(db, user):
        return False, {"error": "You already completed all 7 nights. Nothing more to claim!"}
    streak, can, _broken, catchup = _login_view(db, user)
    gate = _xm_night_gate(streak)
    if gate:
        return False, {"error": gate}
    if not can:
        return False, {"error": "Already claimed tonight — come back after 00:00 UTC."}
    seen = _ads_today(user)
    bulk = _catchup_open(db, user)
    if bulk:
        nights = LOGIN_EVENT[streak:streak + 1]  # sequential: ONE night per claim (night 1, then 2, then 3...)
        used = nights[0]["ads"]
        if seen < used:
            return False, {"error": f"Watch {used} ad(s) first ({seen}/{used})."}
        catchup = False
    else:
        nights = _nights_due(streak, catchup)
        if not nights:
            return False, {"error": "Nothing to claim right now."}
        used = need = _ads_needed(streak, catchup)
        if seen < need:
            return False, {"error": f"Watch {need} ad(s) first ({seen}/{need})."}

    if any(_xm_night_gate(streak + i) for i in range(len(nights))):
        return False, {"error": _xm_night_gate(streak) or "That night can't be claimed today."}

    # Pick the cards BEFORE granting anything, so an empty pool never costs the player.
    picks = []
    for day in nights:
        if day.get("card"):
            picks.append(_pick_card(db, day["card"], christmas=False))
        if day.get("xmcard"):
            picks.append(_pick_card(db, day["xmcard"], christmas=True, pool="login"))
    if any(c is None for _cid, c in picks):
        return False, {"error": "That reward is out of stock right now. Try again later — your ads are kept."}

    shards = sum(int(d.get("shards", 0)) for d in nights)
    if shards:
        _add_shards(user, shards)
    cards = []
    for cid, c in picks:
        _grant_card(user, cid, c)
        cards.append({"name": str(c.get("name", "Card")), "rarity": format_rarity(c.get("rarity", ""))})
    h = _login(db, user)
    if _broken:
        _snapshot_login(user, h)                 # streak was reset by the missed-night rule: keep the old one
    h["streak"], h["last"] = streak + len(nights), _today()
    user["xm_login_ads"] = {"date": _today(), "n": max(0, seen - used) if bulk else 0}
    save_db()
    return True, {"day": streak + len(nights), "nights": [streak + 1 + i for i in range(len(nights))],
                  "catchup": bool(catchup), "shards": shards, "cards": cards}


def _login_text(db: dict, user: dict) -> str:
    """The /xmlogin card. Bold only (the whole text is one bold block)."""
    streak, can, broken, catchup = _login_view(db, user)
    bulk = can and _catchup_open(db, user)
    total = len(LOGIN_EVENT)
    rows = []
    for i, d in enumerate(LOGIN_EVENT):
        mark = "Completed" if i < streak else "Incomplete"
        rows.append(f" - [{mark}] Night {i + 1} —  {_reward_text(d)}")
    if streak >= total:
        cur = f"[Current]: Night {total} (complete)"
    elif not can:
        cur = f"[Current]: Night {streak} (complete)"
    elif bulk:
        cur = f"[Current]: Night {streak + 1} (catch-up, one night at a time)"
    elif catchup:
        cur = f"[Current]: Nights {streak + 1} + {streak + 2} (incomplete)"
    else:
        cur = f"[Current]: Night {streak + 1} (incomplete)"
    lines = [f"「 {XM_EMOJI} 7-NIGHT LOGIN EVENT 」", "━━━━━━━━━━━━━━━━━"] + rows + ["", cur]
    if streak < total and can:
        need = _ads_needed(streak, catchup, bulk)
        lines.append(f"[Ads]: {min(_ads_today(user), need)}/{need} watched")
        if bulk:
            lines.append("The event is ending: claim the missed nights one by one, in order.")
    if streak < total and _xm_night_gate(streak):
        lines += ["", f"[Locked]: {_xm_night_gate(streak)}"]
    if broken:
        lines += ["", "You missed a night, so the event restarted at night 1."]
    return "<b>" + "\n".join(lines) + "</b>"


XM_LOGIN_IMAGE = "https://i.postimg.cc/vm6DhnxB/file-00000000a38482469f84fc5452ee2e41.png"


@main_router.message(Command("xmlogin"))
async def xmlogin_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return
    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    if not _ev_on(db, uid_int):
        await message.reply(f"{XM_EMOJI} The Christmas event isn't running right now.", parse_mode=ParseMode.HTML)
        return
    if not login_enabled(db, uid_int):
        await message.reply("🎅 <b>The login event is switched off right now.</b> Check back later.",
                            parse_mode=ParseMode.HTML)
        return
    kb = InlineKeyboardMarkup(inline_keyboard=[[_btn(f"Christmas {XM_EMOJI}", "danger", url=XM_MINIAPP_LINK)]])
    await _reply_image(message, XM_LOGIN_IMAGE, _login_text(db, db["users"][user_id]), kb)


# ==========================================
# LEADERBOARD: /christmas_lbd (with the event image)
# ==========================================
XM_LBD_IMAGE = "https://i.postimg.cc/J7PWFJYz/file-00000000165c8246adc2ca22d7b5f644.png"
LBD_TOP = 10                     # rows shown per board
_lbd_file_id = None              # Telegram file_id cached after the first successful upload


def _ro_advent_days(eid, u: dict) -> int:
    h = u.get("xm_advent")
    return len(h.get("days", [])) if isinstance(h, dict) and h.get("event") == eid else 0


def _ro_login_nights(eid, u: dict) -> int:
    h = u.get("xm_login")
    return int(h.get("streak", 0) or 0) if isinstance(h, dict) and h.get("event") == eid else 0


# key -> (title, value fn(event_id, user), unit)
LBD_BOARDS = {
    "candies": (f"{CANDY} Top Cakes",          lambda eid, u: candies_of(u),                          CANDY),
    "given":   ("💝 Most Treats Given",        lambda eid, u: int(u.get("xm_treat_given", 0) or 0),   "treats"),
    "got":     ("🎁 Most Treats Received",     lambda eid, u: int(u.get("xm_treat_got", 0) or 0),     "treats"),
    "advent":  ("🕯 Advent Days",              _ro_advent_days,                                       "days"),
    "login":   ("🎅 Login Nights",             _ro_login_nights,                                      "nights"),
}


def _uname(u: dict) -> str:
    n = u.get("name") or u.get("first_name") or u.get("username") or "Player"
    return _esc(str(n)[:18])


def _lbd_rows(db: dict, key: str) -> list:
    eid = _state(db).get("event_id", 0)
    fn = LBD_BOARDS[key][1]
    rows = []
    for uid, u in db.get("users", {}).items():
        if not isinstance(u, dict):
            continue
        try:
            if is_ghost_banned(int(uid)) or is_shadow_banned(int(uid)):
                continue
        except ValueError:
            continue
        v = fn(eid, u)
        if v > 0:
            rows.append((uid, v, _uname(u)))
    rows.sort(key=lambda r: (-r[1], r[2].lower()))
    return rows


def _lbd_caption(db: dict, key: str, viewer_id: str) -> str:
    title, _fn, unit = LBD_BOARDS[key]
    rows = _lbd_rows(db, key)
    lines = [f"<b>「 {XM_EMOJI} CHRISTMAS LEADERBOARD 」</b>", f"<b>{title}</b>", "━━━━━━━━━━━━━━━━━"]
    if not rows:
        lines.append("<i>Nobody on the board yet.</i>")
    medals = ("🥇", "🥈", "🥉")
    for i, (uid, v, name) in enumerate(rows[:LBD_TOP]):
        lead = medals[i] if i < 3 else f"{i + 1}."
        lines.append(f"{lead} {name} — <b>{v:,}</b> {unit}" + ("  ← you" if uid == viewer_id else ""))
    pos = next((i for i, r in enumerate(rows) if r[0] == viewer_id), None)
    if pos is None:
        lines.append("\n<i>You aren't ranked on this board yet.</i>")
    elif pos >= LBD_TOP:
        lines.append(f"…\n<b>#{pos + 1}</b> You — <b>{rows[pos][1]:,}</b> {unit}")
    if key == "candies":
        lines.append(f"\n<i>Ranked by the cakes each player holds right now (spending in the store lowers your count).</i>")
    return "\n".join(lines)


LBD_BTN_NAMES = {"candies": "Cakes", "given": "Given", "got": "Received", "advent": "Advent", "login": "Login"}


def _lbd_kb(current: str, owner: str) -> InlineKeyboardMarkup:
    """Board tabs in 3 rows, short names, no emojis. The open board is blue (primary), the others default.
    A red Close button sits on the last row."""
    btns = [_btn(LBD_BTN_NAMES.get(k, k.title()), "primary" if k == current else None,
                 callback_data=f"xmlb_{k}_{owner}")
            for k in LBD_BOARDS]
    return InlineKeyboardMarkup(inline_keyboard=[btns[0:2], btns[2:4], btns[4:],
                                                 [_btn("Close", "danger", callback_data=f"xmlbc_{owner}")]])


@main_router.message(Command("christmas_lbd", "xmlbd"))
async def christmas_lbd_cmd(message: Message):
    global _lbd_file_id
    uid = message.from_user.id
    if is_ghost_banned(uid) or is_shadow_banned(uid):
        return
    owner = str(uid)
    db = load_db()
    cap, kb = _lbd_caption(db, "candies", owner), _lbd_kb("candies", owner)
    for src in [s for s in (_lbd_file_id, XM_LBD_IMAGE) if s]:
        try:
            sent = await message.reply_photo(photo=src, caption=cap, reply_markup=kb, parse_mode=ParseMode.HTML)
            if sent.photo and src == XM_LBD_IMAGE:
                _lbd_file_id = sent.photo[-1].file_id
            return
        except Exception as e:
            print(f"[christmas] leaderboard photo failed ({src[:30]}...): {e}")
            if src == _lbd_file_id:
                _lbd_file_id = None
    await message.reply(cap, reply_markup=kb, parse_mode=ParseMode.HTML)   # image unavailable: text only


@main_router.callback_query(F.data.startswith("xmlbc_"))
async def xmlb_close_cb(cq: CallbackQuery):
    owner = cq.data.split("_", 1)[1]
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "Open your own board with /christmas_lbd.", show_alert=True)
        return
    try:
        await cq.message.delete()
    except Exception:
        try:
            await cq.message.edit_reply_markup(reply_markup=None)
        except Exception:
            pass
    await _safe_answer(cq)


@main_router.callback_query(F.data.startswith("xmlb_"))
async def xmlb_cb(cq: CallbackQuery):
    _, key, owner = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner:
        await _safe_answer(cq, "Open your own board with /christmas_lbd.", show_alert=True)
        return
    if key not in LBD_BOARDS:
        await _safe_answer(cq, "Unknown board.", show_alert=True)
        return
    db = load_db()
    cap, kb = _lbd_caption(db, key, owner), _lbd_kb(key, owner)
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=cap, reply_markup=kb, parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(cap, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        pass   # "message is not modified"
    await _safe_answer(cq)


# ==========================================
# EVENT CONTROL HELPERS (used by /stxm)
# ==========================================
def _ev_start(db: dict, days: int, login: bool = True, advent: bool = True):
    st, now = _state(db), time.time()
    day0 = datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0)
    st["active"] = True
    st["event_id"] = int(now)                 # new id => everyone's advent / login progress starts fresh
    st["start_date"] = day0.strftime("%Y-%m-%d")
    st["days"] = days
    st["login_on"], st["advent_on"] = bool(login), bool(advent)
    st["tot_on"] = True                       # /cheer + /stocking start ON with every new event
    st["advent_offset"] = 0
    st["paused_total"] = 0
    st["ends_at"] = (day0 + timedelta(days=days)).timestamp()   # end of the last UTC day
    st.pop("paused_at", None)
    save_db()
    return day0, (day0 + timedelta(days=days - 1)).strftime("%Y-%m-%d")


def _ev_pause(db: dict):
    st = _state(db)
    if not st.get("active"):
        return False, "The event isn't running, nothing to pause."
    st["active"] = False
    st["paused_at"] = time.time()
    save_db()
    return True, ("<b>Event paused.</b> Quests, cakes and the store are frozen and the remaining time is kept.\n"
                  "Use <code>/stxm on</code> to resume.")


def _ev_resume(db: dict):
    st, now = _state(db), time.time()
    if not st.get("paused_at"):
        return False, "The event isn't paused."
    dur = now - st.pop("paused_at")
    st["ends_at"] = st.get("ends_at", now) + dur
    st["paused_total"] = st.get("paused_total", 0) + dur
    st["active"] = True
    save_db()
    return True, "<b>Event resumed.</b>"


def _ev_stop(db: dict):
    st = _state(db)
    st["active"] = False
    st.pop("paused_at", None)
    save_db()
    return True, "<b>Christmas event ended.</b>"


def _ev_extend(db: dict, n: int):
    st = _state(db)
    if not (st.get("paused_at") or event_active(db)):
        return False, "The event is over — start a new one with /stxm on."
    n = max(1, min(30, int(n)))
    st["ends_at"] = st.get("ends_at", time.time()) + n * 86400
    st["days"] = int(st.get("days", 0) or 0) + n
    save_db()
    return True, f"Event extended by <b>{n}</b> day(s)."


def _ev_decrease(db: dict, n: int):
    """Remove n whole UTC days from the end of the running (or paused) event."""
    st = _state(db)
    paused = st.get("paused_at")
    if not (paused or event_active(db)):
        return False, "The event isn't running — nothing to shorten."
    n = max(1, min(30, int(n)))
    total = int(st.get("days", 0) or 0)
    ref = paused or time.time()                                  # paused: time is frozen at the pause moment
    new_end = st.get("ends_at", ref) - n * 86400
    if total - n < 1 or new_end <= ref:
        return False, ("Can't remove that many days — the event would end right away.\n"
                       "Use <code>/stxm off</code> to end it now.")
    st["ends_at"] = new_end
    st["days"] = total - n
    save_db()
    return True, f"Event shortened by <b>{n}</b> day(s)."


# ==========================================
# WEB API for christmas.html (FastAPI router, same style as /api/deck and /api/store)
# ==========================================
def _verify_init_data(init_data: str):
    """Validate Telegram WebApp initData. Returns the Telegram user dict, or None."""
    try:
        pairs = dict(parse_qsl(init_data, keep_blank_values=True))
        got = pairs.pop("hash", "")
        check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", bot.token.encode(), hashlib.sha256).digest()
        calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calc, got) or time.time() - int(pairs.get("auth_date", 0)) > 86400:
            return None
        return json.loads(pairs["user"])
    except Exception:
        return None


def _web_view(db: dict, user: dict, uid=None) -> dict:
    """Everything christmas.html needs to draw itself. The server is the source of truth,
    including store prices and limits."""
    lon, hon = login_enabled(db, uid), advent_enabled(db, uid)
    q, h = (_roll_quests(user) if hon else None), _advent(db, user)
    streak, can, broken, catchup = _login_view(db, user)
    bulk = bool(can and lon and _catchup_open(db, user))
    need = _ads_needed(streak, catchup, bulk)
    claimable = min(1, _afford(streak, _ads_today(user))[0]) if bulk else 0
    dn, bought, active = event_day(db), user.get("xm_bought", {}), event_active(db)
    left = event_seconds_left(db)
    return {
        "event": {"active": active, "day": dn[0] if dn else 0, "total": dn[1] if dn else 0,
                  "seconds_left": left},
        "candies": candies_of(user),
        "shards": int(user.get("nexus_shards", 0) or 0),
        "features": {"login": lon, "quest": hon},
        "login": {"streak": streak, "completed": streak >= len(LOGIN_EVENT), "can_claim": bool(can and lon), "broken": broken, "catchup": bool(catchup),
                  "ads_needed": need, "bulk": bulk, "claimable": claimable,
                  "locked": _xm_night_gate(streak) if streak < len(LOGIN_EVENT) else None,
                  "ads_watched": min(_ads_today(user), need) if (can and lon) else 0},
        "quests": {"items": [{"k": i["k"], "text": QUESTS[i["k"]][0].format(t=i["t"]), "t": i["t"],
                              "p": i["p"], "r": i["r"], "done": i["done"], "claimed": _it_claimed(i)} for i in q["items"]] if q else [],
                   "bonus": bool(q and q["bonus"]), "bonus_ready": bool(q and _bonus_ready(q)),
                   "bonus_amount": ALL_DONE_BONUS},
        "quest": {"days": len(h["days"]), "required": ADVENT_DAYS_REQUIRED, "today": bool(q and q["date"] in h["days"])},
        "store": [{"key": k, "price": "????" if _store_date_gate(user, k) else v[1], "limit": v[2], "bought": bought.get(k, 0),
                   "locked": _store_gate(db, user, k)} for k, v in STORE_ITEMS.items()],
    }


def get_router(prefix: str = "/christmas"):
    """FastAPI router for christmas.html. Mount it once at startup:
           app.include_router(christmas.get_router(), prefix="/api")
       -> POST /api/christmas/state | /api/christmas/login | /api/christmas/buy | /api/christmas/quest
       Body: {"user_id": 123, "init_data": "<Telegram.WebApp.initData>", "key": "<store key (buy only)>"}
       Errors are HTTPException(detail=...), like the other mini-app endpoints."""
    from fastapi import APIRouter, HTTPException
    from pydantic import BaseModel

    class Req(BaseModel):
        user_id: int
        init_data: str = ""
        key: str = ""

    router = APIRouter(prefix=prefix, tags=["christmas"])

    def ctx(req: Req):
        if XM_REQUIRE_INITDATA:
            tg = _verify_init_data(req.init_data)
            if not tg or int(tg.get("id", 0)) != req.user_id:
                raise HTTPException(401, "Open this page from the bot.")
        if is_ghost_banned(req.user_id) or is_shadow_banned(req.user_id):
            raise HTTPException(403, "Not available.")
        db = load_db()
        user = db.get("users", {}).get(str(req.user_id))
        if not user:
            raise HTTPException(404, "Start the bot first, then open this page again.")
        return db, user

    @router.get("/ping")
    async def ping():
        """Open <your-worker>/api/christmas/ping in a browser: {"ok": true} means the router is mounted."""
        return {"ok": True, "event_active": event_active(load_db())}

    @router.get("/ads/reward")
    async def ad_reward(userid: int = 0, secret: str = "", key: str = ""):
        """Adsgram reward postback: counts one confirmed ad toward tonight's login reward."""
        if XM_AD_SECRET and not hmac.compare_digest((secret or key).encode(), XM_AD_SECRET.encode()):
            raise HTTPException(403, "Bad secret.")
        db = load_db()
        user = db.get("users", {}).get(str(userid))
        if not user:
            raise HTTPException(404, "Unknown user.")
        return {"ok": True, "watched": record_ad(db, user, userid)}

    @router.post("/state")
    async def state(req: Req):
        db, user = ctx(req)
        view = _web_view(db, user, req.user_id)
        save_db()                      # persists today's freshly rolled quests
        return {"ok": True, "view": view}

    @router.post("/login")
    async def login(req: Req):
        db, user = ctx(req)
        ok, info = claim_login(db, user, req.user_id)
        if not ok:
            raise HTTPException(400, info["error"])
        return {"ok": True, **info, "view": _web_view(db, user, req.user_id)}

    @router.post("/quest")
    async def quest_claim(req: Req):
        """Claim from the Christmas Advent section: key = "reward" or "bonus"."""
        db, user = ctx(req)
        if not advent_enabled(db, req.user_id):
            raise HTTPException(400, "Christmas Advent isn't running right now.")
        if req.key == "bonus":
            paid = claim_bonus(user)
        elif req.key == "reward":
            paid = claim_quest_rewards(user)[0]
        else:
            raise HTTPException(400, "Unknown claim.")
        if not paid:
            raise HTTPException(400, "Nothing to claim yet.")
        return {"ok": True, "candies": paid, "view": _web_view(db, user, req.user_id)}

    @router.post("/buy")
    async def buy(req: Req):
        db, user = ctx(req)
        err, res = _purchase(db, user, req.key)
        if err:
            raise HTTPException(400, err)
        return {"ok": True, "name": res["name"], "rarity": res["rarity"], "shards": res["shards"],
                "view": _web_view(db, user, req.user_id)}

    return router


# ==========================================
# CHRISTMAS REDEEM CODE  (/redeem CHRISTMAS)
# ==========================================
# Lives here (not in handlers.py). handlers.py imports this module BEFORE it defines its own /redeem,
# so this handler is checked first; it only reacts to the Christmas code, every other code falls
# through untouched to the normal promo engine in handlers.py.
# State is kept under db["xm_redeem"] (NOT db["promos"]), so the old engine can never burn a claim
# on this code without paying the Christmas rewards.
XM_CODE = "CHRISTMAS"
XM_CODE_MAX_CLAIMS = 4000                          # first 4,000 users
XM_CODE_START = (2026, 12, 25)                     # claimable from 25 December 2026, 00:00 UTC
XM_CODE_SHARDS = 800                               # fixed Nexus Shards
XM_CODE_CANDY_RANGE = (150, 200)                   # random cakes 🎂 (rolled per player, inclusive)
XM_CODE_TREATS = 5                                 # random treat pieces (go to the treat bag, convert at /cakes)
XM_CODE_TREAT_WEIGHTS = {"🍭": 50, "🍫": 30, "🍪": 20, "🥛": 10, "🧁": 2}   # relative weights per piece (sum 112)
XM_CODE_CHANNEL = "@animenx_news"                  # same join gate as the normal /redeem
XM_CODE_CHANNEL_LINK = "https://t.me/animenx_news"


def _xm_code_start_dt() -> datetime:
    return datetime(*XM_CODE_START, tzinfo=timezone.utc)


def _xm_code_record(db: dict) -> dict:
    rec = db.setdefault("xm_redeem", {}).setdefault(XM_CODE, {})
    rec.setdefault("claimed_by", [])
    rec["max_claims"] = XM_CODE_MAX_CLAIMS
    return rec


async def _xm_code_channel_joined(uid_int: int) -> bool:
    """Same rule as /redeem in handlers.py: fail closed if the lookup errors."""
    from aiogram.enums import ChatMemberStatus
    try:
        member = await bot.get_chat_member(XM_CODE_CHANNEL, uid_int)
    except Exception:
        return False
    return member.status not in (ChatMemberStatus.LEFT, ChatMemberStatus.KICKED)


def _is_xm_code(message: Message, command: CommandObject) -> bool:
    return bool(command.args) and command.args.strip().upper() == XM_CODE


@main_router.message(Command("redeem"), _is_xm_code)
async def redeem_christmas_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        return

    async def safe_reply(text, **kw):
        try:
            await message.reply(text, **kw)
        except Exception:
            pass   # flood control / no permission to post: the DB is already updated

    # 1) channel gate (checked first, like the normal /redeem)
    if not await _xm_code_channel_joined(uid_int):
        kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="Join Channel", url=XM_CODE_CHANNEL_LINK)]])
        await safe_reply("<b>▸ Join our channel to redeem promo codes!</b>\n\n"
                         "<b>↳ Join :</b> t.me/animenx_news\n\n"
                         "<b>↻ Then send your /redeem command again.</b>",
                         parse_mode=ParseMode.HTML, reply_markup=kb)
        return

    # 2) start date
    start = _xm_code_start_dt()
    if datetime.now(timezone.utc) < start:
        await safe_reply(f"<b>Not Active Yet</b>\nThis promo code can be redeemed from "
                         f"<b>{start.day} {start.strftime('%B %Y')}</b>.", parse_mode=ParseMode.HTML)
        return

    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    rec = _xm_code_record(db)

    # 3) already claimed / sold out  (no await from here to save_db(), so two players can't race past the limit)
    if user_id in rec["claimed_by"]:
        await safe_reply("<b>Already Claimed</b>\nYou have already redeemed this promo code.", parse_mode=ParseMode.HTML)
        return
    if len(rec["claimed_by"]) >= XM_CODE_MAX_CLAIMS:
        await safe_reply("<b>Code Expired</b>\nThis promo code has reached its claim limit and is no longer active.",
                         parse_mode=ParseMode.HTML)
        return

    # 4) rewards
    user = db["users"][user_id]
    candies = random.randint(*XM_CODE_CANDY_RANGE)
    _add_shards(user, XM_CODE_SHARDS)
    add_candies(user, candies)
    treat_emojis = list(XM_CODE_TREAT_WEIGHTS)
    picked: dict = {}
    for e in random.choices(treat_emojis, weights=[XM_CODE_TREAT_WEIGHTS[x] for x in treat_emojis], k=XM_CODE_TREATS):
        picked[e] = picked.get(e, 0) + 1
    stock = user.setdefault("xm_candy_stock", {})
    box = user.setdefault("xm_candy_box", {})                        # counts toward the Treat Collector bonus
    for e, n in picked.items():
        stock[e] = int(stock.get(e, 0) or 0) + n
        box[e] = int(box.get(e, 0) or 0) + n
    rec["claimed_by"].append(user_id)
    left = XM_CODE_MAX_CLAIMS - len(rec["claimed_by"])

    # same side effects as the normal promo engine (best effort; handlers.py can't be imported at module load)
    try:
        from handlers import check_and_reward_referral
        await check_and_reward_referral(user_id, db)
    except Exception as e:
        print(f"[christmas] redeem referral hook skipped: {e}")
    save_db()
    try:
        from vlog import log_action
        log_action(db, user_id, {"type": "promo_shards", "amount": XM_CODE_SHARDS, "code": XM_CODE,
                                 "chat_id": message.chat.id,
                                 "chat_title": message.chat.title or message.chat.first_name or "DM"})
    except Exception as e:
        print(f"[christmas] redeem log skipped: {e}")

    treat_lines = "\n".join(f"      + {n} {_reward_name(e, n)} {e}" for e, n in picked.items())
    await safe_reply(
        f"<b>「 🎁 PROMO CODE REDEEMED 」</b>\n━━━━━━━━━━━━━━━━━\n"
        f"🎫 Code: <code>{XM_CODE}</code>\n\n"
        f"📦 <b>Acquired Rewards:</b>\n"
        f" • 💠 <b>Nexus Shards:</b> +{XM_CODE_SHARDS:,}\n"
        f" • {CANDY} <b>Cakes:</b> +{candies:,}\n"
        f" • 🎁 <b>Random Treats ({XM_CODE_TREATS}):</b>\n{treat_lines}\n"
        f" <i>Convert treats at /cakes</i>\n"
        f"\n━━━━━━━━━━━━━━━━━",
        parse_mode=ParseMode.HTML)


# ==========================================
# EVENT WIPE  (/xmwipe) — run after the event ended
# ==========================================
# Removes ALL per-user Christmas data (every user key that starts with "xm_" plus "xg": cakes, treat bag,
# treat/stocking stats, advent days, quests, login progress, store purchases, ad counters, mini-games...).
# NOT touched: cards (user["cards"]), Nexus Shards, global_cards, event settings.
# db["xm_redeem"] (the CHRISTMAS code claim list) is removed too.
# A JSON backup of everything removed is sent to the admin before the data is deleted.


def _is_xm_wipe_key(k: str) -> bool:
    s = str(k)
    return s.startswith("xm_") or s == "xg"


def _xm_wipe_scan(db: dict) -> tuple:
    users = hit = candies = 0
    for u in (db.get("users", {}) or {}).values():
        if not isinstance(u, dict):
            continue
        users += 1
        keys = [k for k in u if _is_xm_wipe_key(k)]
        if keys:
            hit += 1
            candies += int(u.get("xm_candies", 0) or 0)
    return users, hit, candies


def _xm_wipe_kb(with_redeem: bool) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Wipe now", callback_data="xmwipe_yesall" if with_redeem else "xmwipe_yes"),
        InlineKeyboardButton(text="✖️ Cancel", callback_data="xmwipe_no"),
    ]])


@main_router.message(Command("xmwipe"))
async def xmwipe_cmd(message: Message, command: CommandObject):
    if not _is_admin(message):
        return
    db = load_db()
    if event_active(db) or _state(db).get("paused_at"):
        await message.reply("⚠️ The event is still running/paused. End it first with <code>/stxm off</code>, then use /xmwipe.",
                            parse_mode=ParseMode.HTML)
        return
    with_redeem = True
    users, hit, candies = _xm_wipe_scan(db)
    claims = len((db.get("xm_redeem", {}).get(XM_CODE, {}) or {}).get("claimed_by", []))
    await message.reply(
        f"{XM_EMOJI} <b>Wipe Christmas data?</b>\n\n"
        f"Users with event data: <b>{hit}</b> / {users}\n"
        f"Total cakes: <b>{candies:,}</b> {CANDY}\n\n"
        f"<b>Removed:</b> cakes, treat bag, stats (treat/stocking), advent, quests, login, store purchases, ad counters, mini-games (snowman/cookies/chimney/snowball)"
        + (f", CHRISTMAS code claim list ({claims})") + "\n"
        f"<b>Kept:</b> cards, Nexus Shards\n\n"
        f"A backup file will be sent before deleting. This cannot be undone.",
        reply_markup=_xm_wipe_kb(with_redeem), parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("xmwipe_"))
async def xmwipe_cb(cq: CallbackQuery):
    if not _is_admin_id(cq.from_user.id):
        await _safe_answer(cq, "Admins only.", show_alert=True)
        return
    if not cq.message:
        await _safe_answer(cq)
        return
    action = cq.data.split("_", 1)[1]
    if action == "no":
        await cq.message.edit_text("Cancelled. Nothing was removed.")
        await _safe_answer(cq)
        return
    if action not in ("yes", "yesall"):
        await _safe_answer(cq)
        return
    with_redeem = (action == "yesall")
    db = load_db()
    if event_active(db) or _state(db).get("paused_at"):
        await _safe_answer(cq, "Event is running. /stxm off first.", show_alert=True)
        return

    backup, wiped = {}, 0
    for u_id, u in (db.get("users", {}) or {}).items():
        if not isinstance(u, dict):
            continue
        keys = [k for k in u if _is_xm_wipe_key(k)]
        if keys:
            backup[u_id] = {k: u[k] for k in keys}
    if with_redeem and "xm_redeem" in db:
        backup["__xm_redeem__"] = db["xm_redeem"]

    # 1) backup first
    try:
        blob = json.dumps(backup, ensure_ascii=False, indent=1, default=str).encode()
        await bot.send_document(
            cq.message.chat.id,
            BufferedInputFile(blob, filename=f"christmas_backup_{datetime.now(timezone.utc):%Y%m%d_%H%M}.json"),
            caption="🗄 Christmas data backup (removed below).")
    except Exception as e:
        await cq.message.edit_text(f"❌ Backup failed, nothing removed: {e}")
        await _safe_answer(cq)
        return

    # 2) wipe (no await between here and save_db)
    users_map = db.get("users", {}) or {}
    for u_id in backup:
        if u_id == "__xm_redeem__":
            continue
        u = users_map.get(u_id)
        if not isinstance(u, dict):
            continue
        for k in [k for k in u if _is_xm_wipe_key(k)]:
            u.pop(k, None)
        wiped += 1
    if with_redeem:
        db.pop("xm_redeem", None)
    save_db()

    await cq.message.edit_text(f"🧹 <b>Christmas data removed</b> from <b>{wiped}</b> users.\nCards and shards untouched.",
                               parse_mode=ParseMode.HTML)
    await _safe_answer(cq, "Done")


# ##########################################################################
# EXTRA GAMES  (/xmgames lists them)
# ##########################################################################
# ==========================================
# SETTINGS
# ==========================================
SNOWBALL_LIMIT, SNOWBALL_HOURS = 5, 12         # throws per 12h window
SNOWBALL_RECV_MAX = 5                          # max snowballs one player can receive per 12h window
SNOWBALL_SAME_USER_HOURS = 12                  # cooldown before throwing at the same player again
SNOWBALL_OUTCOMES = (                          # (outcome, probability %) — sums to 100
    ("hit",      40),                          # direct hit: snatch 1 cake (or +1 snow gift)
    ("miss",     30),                          # miss: target finds 1 cake in the snow
    ("crit",     12),                          # giant snowball: +2 cakes (snatches up to 2)
    ("truce",     8),                          # snow truce: both players get +1 cake
    ("backfire",  6),                          # slipped on ice: thrower drops 1 cake to target
    ("golden",    4),                          # rare golden snowball: +3 cakes & +50 shards
)

CAROL_SECONDS = 30
CAROL_REWARDS = (5, 3, 2)
CAROLS = [
    "jingle all the way", "deck the halls with holly", "silent night holy night",
    "let it snow let it snow", "santa claus is coming to town", "rudolph the red nosed reindeer",
    "we wish you a merry christmas", "ho ho ho merry christmas", "frosty the snowman",
    "all i want for christmas",
]

SNOWMAN_PARTS = (
    "Eyes & Smile",
    "Carrot Nose",
    "Red Scarf",
    "Coal Buttons",
    "Stick Arms & Mittens",
    "Top Hat",
    "Glowing Lantern",
    "Wrapped Gift Box",
)
SNOWMAN_IMAGES = (
    "https://i.postimg.cc/cCyDjjZN/file-0000000045148211b8a956d699e1d486.png",  # 0: Base snowman
    "https://i.postimg.cc/BvjMvsnS/file-00000000f4b882119e890da4f6902ce8.png",  # 1: + Eyes & Smile
    "https://i.postimg.cc/bvS9hTmp/file-0000000007f88211a2d176887f884c81.png",  # 2: + Carrot Nose
    "https://i.postimg.cc/8PnvzvJB/file-00000000b5208211941e82cf608c861e.png",  # 3: + Red Scarf
    "https://i.postimg.cc/YCWv2sBd/file-0000000016f0821183badc2053ed0973.png",  # 4: + Coal Buttons
    "https://i.postimg.cc/4NKdwSyJ/file-00000000c5388211b4364493fcfc1d92.png",  # 5: + Stick Arms & Mittens
    "https://i.postimg.cc/8cxTqTcz/file-0000000041f082119989b82c02850a06.png",  # 6: + Top Hat
    "https://i.postimg.cc/Dwk26fRY/file-00000000b6148211ba90a7ecea95a0b1.png",  # 7: + Glowing Lantern
    "https://i.postimg.cc/HxhmyTQ3/file-0000000031208211b3de74ce6060125a.png",  # 8: + Wrapped Gift Box
)
SNOWMAN_EQUIP_CANDIES = 5
SNOWMAN_DONE_CANDIES, SNOWMAN_DONE_SHARDS = 60, 150
SNOWMAN_SEARCHES_PER_DAY = 3       # Search Snow tries per 24h
SNOWMAN_SEARCH_OUTCOMES = (        # (outcome, probability %) — sums to 100
    ("item",   36),                # unowned snowman decoration
    ("cake",   22),                # +2 to +5 cakes
    ("shards", 14),                # +100 to +500 Nexus Shards (steps of 50)
    ("treat",  10),                # lower chance: 1 random treat (convert at /cakes)
    ("loss",   10),                # snow trap: lose 2-5 cakes
    ("empty",   8),                # empty snow
)
SNOWMAN_SEARCH_TREAT_WEIGHTS = {   # relative weights when a treat drops (Eggnog & Cupcake very low)
    "🍭": 45, "🍫": 30, "🍪": 18, "🥛": 5, "🧁": 2,
}
GAME_TREAT_DROP_CHANCE = 0.10      # 10% low chance for bonus treat in /snowball & /chimney
SNOWMAN_SEARCH_CAKES = (2, 5)
SNOWMAN_SEARCH_LOSS = (2, 5)
SNOWMAN_SEARCH_SHARDS = (100, 500)
SNOWMAN_DROP_CHANCE = 0.25         # chance to drop an item from other games
SNOWMAN_DROP_DAILY_MAX = 2         # max passive snowman drops per player per 24h

COOKIE_BAKES_PER_DAY = 3
# seconds -> (entry_cost, reward_cakes, reward_shards, grace_window_secs)
COOKIE_OVENS = {
    30:  (5,  9,  0, 10),
    60:  (10, 18, 0,  8),
    120: (20, 35, 25, 6),
}
COOKIE_GOLDEN_SECS = 2                         # pull within first 2s of ready for bonus
COOKIE_GOLDEN_BONUS = 3                        # extra cakes for a golden batch
COOKIE_BURN_PENALTY = 2                        # extra cakes lost when cookies burn
XM_COOKIE_IMAGE = "https://i.postimg.cc/yd1Lm9Vw/file-000000004c008211ad6f95c7a87ef4c9.png"

FIRE_BETS = (5, 10, 15, 20)
FIRE_WIN_CHANCE = 0.45
FIRE_USES_PER_DAY = 5
XM_FIRE_IMAGE = "https://i.postimg.cc/SQTXKV6m/file-00000000361c8211bc0b31165c0e2e0d.png"


# ==========================================
# HELPERS
# ==========================================
def _xg(user: dict) -> dict:
    return user.setdefault("xg", {})


def _wid(hours: float) -> str:
    return str(int(time.time() // (hours * 3600)))


def _reset_in(hours: float) -> int:
    span = int(hours * 3600)
    return int(span - time.time() % span)


def _use_left(user: dict, key: str, limit: int, hours: float) -> int:
    rec = _xg(user).get(key)
    if not isinstance(rec, dict) or rec.get("w") != _wid(hours):
        return limit
    return max(0, limit - int(rec.get("n", 0)))


def _use(user: dict, key: str, limit: int, hours: float) -> bool:
    """Consume one use of `key` in the current window. False when no uses are left."""
    xg = _xg(user)
    rec = xg.get(key)
    if not isinstance(rec, dict) or rec.get("w") != _wid(hours):
        rec = {"w": _wid(hours), "n": 0}
    if rec["n"] >= limit:
        return False
    rec["n"] += 1
    xg[key] = rec
    return True


def games_on(db: dict) -> bool:
    return event_active(db) and bool(db.setdefault("settings", {}).get("xm_games_on", True))


async def _guard(message: Message):
    """Common checks. Returns (db, user, uid) or None (already answered / ignored)."""
    u = message.from_user
    if is_ghost_banned(u.id) or is_shadow_banned(u.id):
        return None
    db = ensure_user(str(u.id), u.first_name, u.username)
    if not games_on(db):
        await message.reply(f"{XM_EMOJI} The Christmas games are not running right now.")
        return None
    return db, db["users"][str(u.id)], str(u.id)


async def _cq_guard(cq: CallbackQuery, owner: str | None = None):
    """Callback checks. Returns (db, user, uid) or None."""
    u = cq.from_user
    if cq.message and cq.message.chat.type != "private":
        await _safe_answer(cq, "This 🎄 Xmas command can only be used in DM!!", show_alert=True)
        return None
    if owner is not None and str(u.id) != str(owner):
        await _safe_answer(cq, "This isn't your game. Start your own!", show_alert=True)
        return None
    if is_ghost_banned(u.id) or is_shadow_banned(u.id):
        await _safe_answer(cq)
        return None
    db = ensure_user(str(u.id), u.first_name, u.username)
    if not games_on(db):
        await _safe_answer(cq, "Games are not running right now.", show_alert=True)
        return None
    return db, db["users"][str(u.id)], str(u.id)


def _tag(u) -> str:
    return _mention(u)


async def _dm_only(message: Message, cmd: str) -> bool:
    """Solo games edit their message a lot, so they only run in the bot's DM. True = go on."""
    if message.chat.type == "private":
        return True
    try:
        uname = (await bot.me()).username or "Animenx_bot"
    except Exception:
        uname = "Animenx_bot"
    # Deep-link: /start xm_<cmd> in DM runs this same command (see xm_start_dispatch + handlers.start_cmd).
    kb = InlineKeyboardMarkup(inline_keyboard=[[_btn("ho ho here 🦌", "success", url=f"https://t.me/{uname}?start=xm_{cmd}")]])
    await message.reply(f"<b>This {XM_EMOJI} Xmas command can only be used in DM!!\n\n~ ho ho</b>",
                        reply_markup=kb, parse_mode=HTML)
    return False


# ==========================================
# /start xm_<cmd>  deep-link  (called from handlers.start_cmd)
# ==========================================
async def xm_start_dispatch(message: Message, arg: str) -> bool:
    """Run a Christmas command in DM from /start xm_<cmd>. True = handled (caller returns)."""
    cmd = (arg or "").lower()
    if cmd.startswith("xm_"):
        cmd = cmd[3:]
    table = {
        "christmas": christmas_cmd, "xmlogin": xmlogin_cmd, "advent": advent_cmd,
        "cakes": candies_cmd, "xmstore": xmstore_cmd, "xmlbd": christmas_lbd_cmd,
        "snowman": snowman_cmd, "cookies": cookies_cmd,
        "fireplace": fireplace_cmd, "chimney": chimney_cmd,
    }
    fn = table.get(cmd)
    if not fn:
        return False
    await fn(message)
    return True


# ==========================================
# /xmgames  (help + admin switch)
# ==========================================
@main_router.message(Command("xmgames"))
async def xmgames_cmd(message: Message, command: CommandObject):
    arg = (command.args or "").strip().lower()
    if arg in ("on", "off"):
        if not _is_admin(message):
            return
        db = load_db()
        db.setdefault("settings", {})["xm_games_on"] = arg == "on"
        save_db()
        await message.reply(f"{XM_EMOJI} Christmas games are now <b>{arg.upper()}</b>.", parse_mode=HTML)
        return
    lines = [
        f"「 {XM_EMOJI} CHRISTMAS GAMES 」", "━━━━━━━━━━━━━━━━━",
        "[ GROUP ]",
        "/snowball - reply to a player and throw a snowball ❄️",
        "🎶 Carols drop randomly in groups: type the phrase first!",
        "[ SOLO ] (bot DM only)",
        "/chimney - drop gifts down chimneys 🏠",
        "/snowman - collect & equip snowman decorations ⛄",
        "/cookies - gingerbread timing game 🍪",
        "/fireplace - double or nothing 🔥",
    ]
    await message.reply("<b>" + "\n".join(lines) + "</b>", parse_mode=HTML)


# ==========================================
# 1) /snowball
# ==========================================
def _snowball_card(title: str, body: str, reward: str, left: int) -> str:
    lines = [
        "「 ❄️ SNOWBALL FIGHT 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        title,
        "",
        body,
        "",
        f"[ REWARD ] : {reward}",
        f"[ THROWS LEFT ] : {left} / {SNOWBALL_LIMIT}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


@main_router.message(Command("snowball"))
async def snowball_cmd(message: Message):
    g = await _guard(message)
    if not g:
        return
    db, thrower, gid = g
    if message.chat.type not in ("group", "supergroup"):
        await message.reply("<b>❄️ /snowball works in group chats.</b>", parse_mode=HTML)
        return
    target = message.reply_to_message.from_user if message.reply_to_message else None
    if not target:
        await message.reply("<b>❄️ Reply to a player's message with /snowball to throw a snowball!</b>", parse_mode=HTML)
        return
    if target.is_bot:
        await message.reply("<b>❄️ Bots wear thick winter coats. Snowballs bounce right off!</b>", parse_mode=HTML)
        return
    if target.id == message.from_user.id:
        await message.reply("<b>❄️ Throwing a snowball at yourself? Pick someone else!</b>", parse_mode=HTML)
        return
    if is_ghost_banned(target.id) or is_shadow_banned(target.id):
        return
    if _use_left(thrower, "snowball", SNOWBALL_LIMIT, SNOWBALL_HOURS) <= 0:
        await message.reply(
            f"<b>❄️ You're out of snowballs!\n\nNew ones in {_fmt_left(_reset_in(SNOWBALL_HOURS))}.</b>",
            parse_mode=HTML,
        )
        return
    now = time.time()
    tid = str(target.id)
    recent = {
        k: v for k, v in (_xg(thrower).get("snowball_to", {}) or {}).items()
        if now - float(v) < SNOWBALL_SAME_USER_HOURS * 3600
    }
    if tid in recent:
        wait = int(SNOWBALL_SAME_USER_HOURS * 3600 - (now - float(recent[tid])))
        await message.reply(
            f"<b>❄️ You already threw a snowball at {_tag(target)}!\n\nTry someone else, or wait {_fmt_left(wait)}.</b>",
            parse_mode=HTML,
        )
        return
    a, b = message.from_user, target
    ub = ensure_user(tid, b.first_name, b.username)["users"][tid]
    ua = db["users"][gid]
    if _use_left(ub, "snowball_recv", SNOWBALL_RECV_MAX, SNOWBALL_HOURS) <= 0:
        await message.reply(
            f"<b>❄️ {_tag(target)} has already received {SNOWBALL_RECV_MAX} snowballs!\n\nTry again in {_fmt_left(_reset_in(SNOWBALL_HOURS))}.</b>",
            parse_mode=HTML,
        )
        return
    recent[tid] = now
    _xg(ua)["snowball_to"] = recent
    _use(ua, "snowball", SNOWBALL_LIMIT, SNOWBALL_HOURS)
    _use(ub, "snowball_recv", SNOWBALL_RECV_MAX, SNOWBALL_HOURS)

    outcome = random.choices(
        [k for k, _ in SNOWBALL_OUTCOMES],
        weights=[w for _, w in SNOWBALL_OUTCOMES],
        k=1,
    )[0]

    if outcome == "hit":
        title = "💥 Direct Hit!"
        if candies_of(ub) >= 1:
            add_candies(ub, -1)
            add_candies(ua, 1)
            body = f"{_tag(a)} hit {_tag(b)} and snatched 1 {CANDY}!"
            reward = f"+1 {CANDY} for {_tag(a)}  (-1 {CANDY} {_tag(b)})"
        else:
            c, sh = game_pay(ua, 1)
            body = f"{_tag(a)} hit {_tag(b)}! {_tag(b)} had no cake, so {_tag(a)} claimed the snow gift."
            reward = f"{_gtxt(c, sh)} for {_tag(a)}"
        xg = _xg(ua)
        xg["snow_hits"] = int(xg.get("snow_hits", 0)) + 1
    elif outcome == "crit":
        title = "🧊 Critical Hit!"
        take = min(2, candies_of(ub))
        if take > 0:
            add_candies(ub, -take)
            add_candies(ua, take)
        c, sh = game_pay(ua, 2 - take) if take < 2 else (0, 0)
        if take == 2:
            body = f"{_tag(a)}'s giant snowball knocked 2 {CANDY} right off {_tag(b)}!"
        elif take == 1:
            body = f"{_tag(a)} snatched 1 {CANDY} from {_tag(b)} plus a bonus from the snow!"
        else:
            body = f"{_tag(a)} crushed {_tag(b)} with a giant snowball! {_tag(b)} had no cake, so {_tag(a)} got a snow bonus."
        reward = f"{_gtxt(take + c, sh)} for {_tag(a)}" + (f"  (-{take} {CANDY} {_tag(b)})" if take else "")
        xg = _xg(ua)
        xg["snow_hits"] = int(xg.get("snow_hits", 0)) + 1
    elif outcome == "truce":
        title = "☃️ Snow Truce!"
        ca, sa = game_pay(ua, 1)
        cb, sb = game_pay(ub, 1)
        body = f"The snowball split mid-air — {_tag(a)} and {_tag(b)} both caught a treat!"
        reward = f"{_gtxt(ca, sa)} for {_tag(a)}  &  {_gtxt(cb, sb)} for {_tag(b)}"
    elif outcome == "golden":
        title = "✨ Golden Snowball!"
        c, sh = game_pay(ua, 3)
        _add_shards(ua, 50)
        body = f"{_tag(a)} landed a rare golden shot on {_tag(b)}!"
        reward = f"{_gtxt(c, sh + 50)} for {_tag(a)}"
        xg = _xg(ua)
        xg["snow_hits"] = int(xg.get("snow_hits", 0)) + 1
    elif outcome == "backfire":
        title = "🥶 Backfire!"
        if candies_of(ua) >= 1:
            add_candies(ua, -1)
            add_candies(ub, 1)
            body = f"{_tag(a)} slipped on ice and dropped 1 {CANDY} straight to {_tag(b)}!"
            reward = f"+1 {CANDY} for {_tag(b)}  (-1 {CANDY} {_tag(a)})"
        else:
            c, sh = game_pay(ub, 1)
            body = f"{_tag(a)} slipped on ice, and {_tag(b)} found a treat in the snow!"
            reward = f"{_gtxt(c, sh)} for {_tag(b)}"
    else:
        title = "💨 Missed!"
        c, sh = game_pay(ub, 1)
        body = f"{_tag(a)}'s snowball flew wide — {_tag(b)} found a treat in the snow!"
        reward = f"{_gtxt(c, sh)} for {_tag(b)}"

    drop = _drop_snowman_item(ua) + _drop_random_treat(ua)
    save_db()
    left = _use_left(ua, "snowball", SNOWBALL_LIMIT, SNOWBALL_HOURS)
    await message.reply(_snowball_card(title, body, reward, left) + drop, parse_mode=HTML)


# ==========================================
# 2) CAROL  (no command: it drops randomly in group chats)
# ==========================================
CAROL_DROP_MIN_MESSAGES = 15       # group messages needed since the last carol before one can drop
CAROL_DROP_CHANCE = 0.06           # chance per message once the minimum is reached
CAROL_DROP_GAP = 600               # minimum seconds between two carols in the same chat
XM_CAROL_IMAGE = "https://i.postimg.cc/TYZGT4HS/file-00000000406c82469c1864c38abf832e.png"

_CAROL: dict = {}        # chat_id -> state
_CAROL_LAST: dict = {}   # chat_id -> time of the last spawn
_CAROL_MSGS: dict = {}   # chat_id -> messages since the last carol


def _norm(t: str) -> str:
    return " ".join("".join(ch for ch in t.lower() if ch.isalpha() or ch == " ").split())


def _carol_filter(message: Message) -> bool:
    st = _CAROL.get(message.chat.id)
    return bool(st and message.text and message.from_user and not message.from_user.is_bot
                and _norm(message.text) == st["phrase"] and str(message.from_user.id) not in st["winners"]
                and len(st["winners"]) < len(CAROL_REWARDS))


def _carol_tick(cid: int) -> None:
    """Called for every normal group message. Starts a carol now and then."""
    if cid in _CAROL:
        return
    n = _CAROL_MSGS.get(cid, 0) + 1
    _CAROL_MSGS[cid] = n
    if n < CAROL_DROP_MIN_MESSAGES or time.time() - _CAROL_LAST.get(cid, 0) < CAROL_DROP_GAP:
        return
    if random.random() > CAROL_DROP_CHANCE or not games_on(load_db()):
        return
    _CAROL_MSGS[cid] = 0
    _CAROL_LAST[cid] = time.time()
    st = {"phrase": random.choice(CAROLS), "winners": {}, "names": {}, "msg": None}
    _CAROL[cid] = st                                   # registered right away so two can't start together
    asyncio.create_task(_carol_start(cid, st))


def _carol_drop_text(phrase: str) -> str:
    rewards = " / ".join(str(x) for x in CAROL_REWARDS)
    return (
        f"<b>「 🎶 CHRISTMAS CAROL 」\n"
        f"━━━━━━━━━━━━━━━━━\n\n"
        f"Type this phrase first — top {len(CAROL_REWARDS)} win!</b>\n\n"
        f"<blockquote><code>{_esc(phrase)}</code></blockquote>\n\n"
        f"<b>[ TIME ] : {CAROL_SECONDS}s\n"
        f"[ REWARDS ] : {rewards} {CANDY}</b>"
    )


async def _carol_start(cid: int, st: dict) -> None:
    cap = _carol_drop_text(st["phrase"])
    sent = None
    for src in [s for s in (_IMG_FILE_IDS.get(XM_CAROL_IMAGE), XM_CAROL_IMAGE) if s]:
        try:
            sent = await bot.send_photo(cid, photo=src, caption=cap, parse_mode=HTML)
            if sent.photo and src == XM_CAROL_IMAGE:
                _IMG_FILE_IDS[XM_CAROL_IMAGE] = sent.photo[-1].file_id
            break
        except Exception as e:
            print(f"[christmas] carol photo failed ({src[:30]}...): {e}")
            if src == _IMG_FILE_IDS.get(XM_CAROL_IMAGE):
                _IMG_FILE_IDS.pop(XM_CAROL_IMAGE, None)
    if sent is None:
        try:
            sent = await bot.send_message(cid, cap, parse_mode=HTML)
        except Exception as e:
            print(f"[christmas] carol send error: {e}")
            _CAROL.pop(cid, None)
            return
    st["msg"] = sent
    asyncio.create_task(_carol_end(cid))


class CarolDropper(BaseMiddleware):
    """Counts group messages (without blocking any handler) so carols can drop randomly."""
    async def __call__(self, handler, event, data):
        try:
            if (event.chat.type in ("group", "supergroup") and event.from_user and not event.from_user.is_bot
                    and not (event.text or "").startswith("/")):
                _carol_tick(event.chat.id)
        except Exception:
            pass
        return await handler(event, data)


main_router.message.outer_middleware(CarolDropper())


@main_router.message(F.text, _carol_filter)
async def carol_answer(message: Message):
    st = _CAROL.get(message.chat.id)
    if not st:
        return
    uid = str(message.from_user.id)
    if uid in st["winners"] or len(st["winners"]) >= len(CAROL_REWARDS):
        return
    place = len(st["winners"])
    db = ensure_user(uid, message.from_user.first_name, message.from_user.username)
    user = db["users"][uid]
    c, sh = game_pay(user, CAROL_REWARDS[place])
    paid = _gtxt(c, sh)
    st["winners"][uid] = paid
    st["names"][uid] = message.from_user.first_name or "Player"
    drop = _drop_snowman_item(user)
    save_db()
    medal = ("🥇", "🥈", "🥉")[place]
    await message.reply(f"{medal} <b>{paid}</b>" + drop, parse_mode=HTML)
    if len(st["winners"]) >= len(CAROL_REWARDS):
        await _carol_close(message.chat.id)


async def _carol_end(cid: int) -> None:
    await asyncio.sleep(CAROL_SECONDS)
    await _carol_close(cid)


async def _carol_close(cid: int) -> None:
    st = _CAROL.pop(cid, None)
    if not st:
        return
    _CAROL_LAST[cid] = time.time()
    if st["winners"]:
        res = "\n".join(f"{('🥇', '🥈', '🥉')[i]} {_esc(st['names'][u])} — {c}"
                        for i, (u, c) in enumerate(st["winners"].items()))
    else:
        res = "Nobody sang along. 🔇"
    end_cap = f"<b>「 🎶 CAROL OVER 」\n━━━━━━━━━━━━━━━━━\n\n{res}</b>"
    try:
        msg = st.get("msg")
        if msg:
            if msg.photo:
                await msg.edit_caption(caption=end_cap, parse_mode=HTML)
            else:
                await msg.edit_text(end_cap, parse_mode=HTML)
    except Exception:
        pass


# ==========================================
# 3) /snowman
# ==========================================
def _snowman_state(user: dict) -> dict:
    sm = _xg(user).setdefault("snowman", {"n": 0, "bag": [], "built": 0})
    n = max(0, min(int(sm.get("n", 0) or 0), len(SNOWMAN_PARTS)))
    sm["n"] = n
    bag = sm.get("bag")
    if not isinstance(bag, list):
        bag = list(range(n))
    bag = sorted({int(i) for i in bag if isinstance(i, int) and 0 <= i < len(SNOWMAN_PARTS)} | set(range(n)))
    sm["bag"] = bag
    sm.setdefault("built", 0)
    return sm


def _give_snowman_item(user: dict) -> int | None:
    """Grant one unowned snowman decoration (biased toward the next needed piece). Returns index or None."""
    sm = _snowman_state(user)
    pool = [i for i in range(len(SNOWMAN_PARTS)) if i not in sm["bag"]]
    if not pool:
        return None
    idx = pool[0] if random.random() < 0.50 else random.choice(pool)
    sm["bag"].append(idx)
    sm["bag"].sort()
    return idx


def _drop_snowman_item(user: dict, chance: float = SNOWMAN_DROP_CHANCE, who: str = "") -> str:
    """Passive chance to drop a snowman decoration while playing other games (max 2/day). Returns HTML suffix or ''."""
    if _use_left(user, "snowman_drop", SNOWMAN_DROP_DAILY_MAX, 24) <= 0:
        return ""
    if random.random() > chance:
        return ""
    idx = _give_snowman_item(user)
    if idx is None:
        return ""
    _use(user, "snowman_drop", SNOWMAN_DROP_DAILY_MAX, 24)
    label = f" for {who}" if who else ""
    return f"\n\n<b>⛄ Snowman drop{label}: Found {SNOWMAN_PARTS[idx]}! (Use /snowman to equip)</b>"


def _grant_random_treat(user: dict) -> tuple:
    """Roll 1 weighted treat into the user's /cakes bag. Returns (emoji, name, collector_bonus)."""
    emojis = list(SNOWMAN_SEARCH_TREAT_WEIGHTS)
    e = random.choices(emojis, weights=[SNOWMAN_SEARCH_TREAT_WEIGHTS[x] for x in emojis], k=1)[0]
    stock = user.setdefault("xm_candy_stock", {})
    box = user.setdefault("xm_candy_box", {})
    stock[e] = int(stock.get(e, 0) or 0) + 1
    box[e] = int(box.get(e, 0) or 0) + 1
    bonus = 0
    if not user.get("xm_collector") and all(box.get(t[0], 0) > 0 for t in CANDY_TYPES):
        user["xm_collector"] = True
        bonus = COLLECTOR_BONUS
        add_candies(user, bonus)
    _day_rec(user)["x"] += _candy_value(e) + bonus
    return e, _reward_name(e, 1), bonus


def _drop_random_treat(user: dict, chance: float = GAME_TREAT_DROP_CHANCE) -> str:
    """Low chance to drop a bonus treat into the player's /cakes bag. Returns HTML suffix or ''."""
    if random.random() > chance:
        return ""
    e, tname, bonus = _grant_random_treat(user)
    line = f"\n\n<b>🎁 Bonus treat: +1 {tname} {e}! (Convert at /cakes)</b>"
    if bonus:
        line += f"\n<b>🎉 Collector Bonus: +{bonus} {CANDY}!</b>"
    return line


def _snowman_image(stage: int) -> str:
    return SNOWMAN_IMAGES[max(0, min(stage, len(SNOWMAN_IMAGES) - 1))]


def _snowman_bar(n: int) -> str:
    return " ".join("■" if i < n else "□" for i in range(len(SNOWMAN_PARTS)))


def _snowman_text(user: dict, sm: dict, note: str = "") -> str:
    n = sm["n"]
    total = len(SNOWMAN_PARTS)
    searches = _use_left(user, "snowman_search", SNOWMAN_SEARCHES_PER_DAY, 24)
    lines = [
        "「 ⛄ YOUR SNOWMAN 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        f"{_snowman_bar(n)}   {n} / {total}",
        "",
    ]
    if note:
        lines += [note, ""]
    if n >= total:
        lines += [
            "Snowman complete! Start a new one anytime.",
            "",
            f"[ FINISHED ] : {sm.get('built', 0)}",
        ]
    else:
        nxt_name = SNOWMAN_PARTS[n]
        status = "Ready to equip" if n in sm["bag"] else "Not found yet"
        lines += [
            f"[ NEXT ] : {nxt_name} — {status}",
            f"[ BAG ] : {len(sm['bag'])} / {total} items found",
            f"[ SEARCHES LEFT ] : {searches} / {SNOWMAN_SEARCHES_PER_DAY}",
            f"[ FINISH REWARD ] : {SNOWMAN_DONE_CANDIES} {CANDY} + {SNOWMAN_DONE_SHARDS} 💠",
            "",
            f"[ FINISHED ] : {sm.get('built', 0)}",
        ]
    return "<b>" + "\n".join(lines) + "</b>"


def _snowman_kb(owner: str, user: dict, sm: dict) -> InlineKeyboardMarkup:
    n = sm["n"]
    total = len(SNOWMAN_PARTS)
    rows = []
    if n >= total:
        rows.append([_btn("Start New Snowman", "success", callback_data=f"xgs_{owner}_new")])
        rows.append([_btn("Decorations", "primary", callback_data=f"xgs_{owner}_bag")])
    else:
        if n in sm["bag"]:
            rows.append([_btn(f"Equip {SNOWMAN_PARTS[n]}", "success", callback_data=f"xgs_{owner}_equip")])
        if len(sm["bag"]) < total:
            rows.append([_btn("Search Snow", "primary", callback_data=f"xgs_{owner}_search")])
        rows.append([_btn("Decorations", "primary", callback_data=f"xgs_{owner}_bag")])
    # Opens Telegram's chat picker, then runs the inline query "snowman" (see snowman_inline).
    rows.append([_btn("Flex Snowman ⛄", "danger", switch_inline_query="snowman")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


async def snowman_inline(inline_query) -> None:
    """Inline mode: '@bot snowman' -> shows the user's own snowman as a card they can send to any chat."""
    u = inline_query.from_user
    if is_ghost_banned(u.id) or is_shadow_banned(u.id):
        return
    uid = str(u.id)
    db = ensure_user(uid, u.first_name, u.username)
    user = db["users"][uid]
    sm = _snowman_state(user)
    n, total = sm["n"], len(SNOWMAN_PARTS)
    try:
        uname = (await bot.me()).username or "Animenx_bot"
    except Exception:
        uname = "Animenx_bot"
    if n >= total:
        status = "Snowman COMPLETE! ⛄✨"
    elif n == 0:
        status = "Just started building..."
    else:
        status = f"Building: next up {SNOWMAN_PARTS[n]}"
    lines = [
        f"「 ⛄ {_esc(u.first_name or 'Player')}'S SNOWMAN 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        f"{_snowman_bar(n)}   {n} / {total}",
        "",
        f"[ STATUS ] : {status}",
        f"[ EQUIPPED ] : {', '.join(SNOWMAN_PARTS[:n]) if n else 'Nothing yet'}",
        f"[ FINISHED ] : {sm.get('built', 0)}",
    ]
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        _btn("Build yours ⛄", "success", url=f"https://t.me/{uname}?start=xm_snowman")
    ]])
    img = _snowman_image(n)
    result = InlineQueryResultPhoto(
        id=f"xmsm_{uid}_{n}_{sm.get('built', 0)}",
        photo_url=img, thumbnail_url=img,
        title="⛄ Flex your snowman",
        description=f"{n} / {total} decorations" + (f" • {sm.get('built', 0)} finished" if sm.get("built") else ""),
        caption="<b>" + "\n".join(lines) + "</b>",
        parse_mode=HTML, reply_markup=kb,
    )
    try:
        await inline_query.answer([result], cache_time=5, is_personal=True)
    except Exception as e:
        print(f"[xmas inline] {e!r}")


def _snowman_search_text(user: dict, sm: dict, note: str = "") -> str:
    total = len(SNOWMAN_PARTS)
    left = _use_left(user, "snowman_search", SNOWMAN_SEARCHES_PER_DAY, 24)
    lines = [
        "「 ⛄ SEARCH SNOW 」",
        "━━━━━━━━━━━━━━━━━",
        "",
    ]
    if note:
        lines += [note, ""]
    else:
        lines += ["Dig through the snowdrifts to find snowman decorations or hidden cakes.", ""]
    lines += [
        f"[ SEARCHES LEFT ] : {left} / {SNOWMAN_SEARCHES_PER_DAY}",
        f"[ BAG ] : {len(sm['bag'])} / {total} items found",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _snowman_search_kb(owner: str, user: dict, sm: dict) -> InlineKeyboardMarkup:
    total = len(SNOWMAN_PARTS)
    left = _use_left(user, "snowman_search", SNOWMAN_SEARCHES_PER_DAY, 24)
    rows = []
    if len(sm["bag"]) < total and left > 0:
        rows.append([_btn(f"Search Snow ({left})", "success", callback_data=f"xgs_{owner}_dig")])
    rows.append([_btn("Back", "danger", callback_data=f"xgs_{owner}_back")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def _snowman_bag_text(sm: dict) -> str:
    n = sm["n"]
    bag = set(sm["bag"])
    lines = ["「 ⛄ DECORATIONS 」", "━━━━━━━━━━━━━━━━━", ""]
    for i, name in enumerate(SNOWMAN_PARTS):
        if i < n:
            lines.append(f"✓  {i + 1}. {name} — Equipped")
        elif i in bag:
            lines.append(f"●  {i + 1}. {name} — In Bag")
        else:
            lines.append(f"○  {i + 1}. {name} — Locked")
    lines += [
        "",
        "Find items with Search Snow or by playing other Christmas games!",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _snowman_bag_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Back", "danger", callback_data=f"xgs_{owner}_back")],
    ])


@main_router.message(Command("snowman"))
async def snowman_cmd(message: Message):
    if not await _dm_only(message, "snowman"):
        return
    g = await _guard(message)
    if not g:
        return
    db, user, uid = g
    sm = _snowman_state(user)
    save_db()
    await _reply_image(message, _snowman_image(sm["n"]), _snowman_text(user, sm), _snowman_kb(uid, user, sm))


@main_router.callback_query(F.data.startswith("xgs_"))
async def snowman_cb(cq: CallbackQuery):
    _, owner, act = cq.data.split("_", 2)
    g = await _cq_guard(cq, owner)
    if not g:
        return
    db, user, uid = g
    sm = _snowman_state(user)
    total = len(SNOWMAN_PARTS)

    if act == "bag":
        await _edit_card(cq, _snowman_bag_text(sm), _snowman_bag_kb(owner))
        await _safe_answer(cq)
        return

    if act == "back":
        await _edit_card(cq, _snowman_text(user, sm), _snowman_kb(owner, user, sm))
        await _safe_answer(cq)
        return

    if act == "search":
        await _edit_card(cq, _snowman_search_text(user, sm), _snowman_search_kb(owner, user, sm))
        await _safe_answer(cq)
        return

    if act == "new":
        if sm["n"] < total:
            await _safe_answer(cq, "Finish your current snowman first!", show_alert=True)
            return
        sm["n"] = 0
        sm["bag"] = []
        save_db()
        await _safe_answer(cq, "Fresh snowman ready!")
        await _swap_card(cq, _snowman_image(0), _snowman_text(user, sm, "Started a fresh snowman!"), _snowman_kb(owner, user, sm))
        return

    if act == "dig":
        if len(sm["bag"]) >= total:
            await _safe_answer(cq, "You already have all 8 items! Go back and equip them.", show_alert=True)
            return
        if not _use(user, "snowman_search", SNOWMAN_SEARCHES_PER_DAY, 24):
            await _safe_answer(cq, f"No searches left today. Back in {_fmt_left(_reset_in(24))}.", show_alert=True)
            return
        outcome = random.choices(
            [k for k, _ in SNOWMAN_SEARCH_OUTCOMES],
            weights=[w for _, w in SNOWMAN_SEARCH_OUTCOMES],
            k=1,
        )[0]
        if outcome == "item":
            idx = _give_snowman_item(user)
            item_name = SNOWMAN_PARTS[idx]
            if idx == sm["n"]:
                note = f"Found {item_name}! Go back to equip it on your snowman."
            else:
                note = f"Found {item_name}! Added to your Decorations bag."
            toast = f"Found {item_name}!"
        elif outcome == "cake":
            cakes = random.randint(*SNOWMAN_SEARCH_CAKES)
            c, sh = game_pay(user, cakes)
            note = f"You dug up {_gtxt(c, sh)} buried in the snow!"
            toast = _gtxt(c, sh).replace("  &  ", " ")
        elif outcome == "shards":
            lo, hi = SNOWMAN_SEARCH_SHARDS
            shards = random.randint(lo // 50, hi // 50) * 50
            _add_shards(user, shards)
            note = f"✨ You uncovered +{shards:,} 💠 Nexus Shards in the snow!"
            toast = f"+{shards} shards!"
        elif outcome == "treat":
            e, tname, bonus = _grant_random_treat(user)
            note = f"🎁 You found 1 {tname} {e} in the snow! (Convert at /cakes)"
            if bonus:
                note += f"\n+{bonus} Collector Bonus {CANDY}!"
            toast = f"+1 {tname} {e}!"
        elif outcome == "loss":
            lost = min(candies_of(user), random.randint(*SNOWMAN_SEARCH_LOSS))
            if lost > 0:
                add_candies(user, -lost)
                note = f"🥶 Frostbite trap! You slipped and lost -{lost} {CANDY} in the snow."
                toast = f"-{lost} cakes!"
            else:
                note = "🥶 Frostbite trap! You slipped, but had no cakes to drop."
                toast = "Slipped in the snow!"
        else:
            note = "Just a pile of cold snow... nothing here this time."
            toast = "Nothing found!"
        save_db()
        await _safe_answer(cq, toast)
        await _edit_card(cq, _snowman_search_text(user, sm, note), _snowman_search_kb(owner, user, sm))
        return

    if act == "equip":
        n = sm["n"]
        if n >= total:
            await _safe_answer(cq, "Your snowman is already complete!", show_alert=True)
            return
        if n not in sm["bag"]:
            await _safe_answer(cq, f"You need {SNOWMAN_PARTS[n]} first! Use Search Snow or play games.", show_alert=True)
            return
        piece = SNOWMAN_PARTS[n]
        sm["n"] = n + 1
        c, sh = game_pay(user, SNOWMAN_EQUIP_CANDIES)
        note = f"Equipped {piece}! ({_gtxt(c, sh)})"
        if sm["n"] >= total:
            c2, sh2 = game_pay(user, SNOWMAN_DONE_CANDIES)
            _add_shards(user, SNOWMAN_DONE_SHARDS)
            sm["built"] = int(sm.get("built", 0) or 0) + 1
            note += f"\n\n🎉 Full Snowman Complete!\n{_gtxt(c2, sh2 + SNOWMAN_DONE_SHARDS)}"
        save_db()
        await _safe_answer(cq, f"Equipped {piece}!")
        await _swap_card(cq, _snowman_image(sm["n"]), _snowman_text(user, sm, note), _snowman_kb(owner, user, sm))
        return

    await _safe_answer(cq)


# ==========================================
# 4) /cookies
# ==========================================
def _cookie_guide_text(user: dict) -> str:
    left = _use_left(user, "cookie", COOKIE_BAKES_PER_DAY, 24)
    lines = [
        "「 🍪 GINGERBREAD OVEN 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        "[ HOW TO PLAY ]",
        "",
        "• Pick an oven and pay the dough cost upfront.",
        "• Pull the tray out within the timing window once ready.",
        f"• Too early loses your dough — too late burns -{COOKIE_BURN_PENALTY} {CANDY} extra!",
        f"• Pull within {COOKIE_GOLDEN_SECS}s of ready for +{COOKIE_GOLDEN_BONUS} {CANDY} Golden Batch.",
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ BAKES LEFT ] : {left} / {COOKIE_BAKES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _cookie_choose_text(user: dict) -> str:
    left = _use_left(user, "cookie", COOKIE_BAKES_PER_DAY, 24)
    lines = [
        "「 🍪 CHOOSE OVEN 」",
        "━━━━━━━━━━━━━━━━━",
        "",
    ]
    for s, (cost, pay, shards, grace) in COOKIE_OVENS.items():
        sh = f" + {shards} 💠" if shards else ""
        lines.append(f"• {s}s Oven — Cost {cost} {CANDY}  →  +{pay} {CANDY}{sh}  ({grace}s window)")
    lines += [
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ BAKES LEFT ] : {left} / {COOKIE_BAKES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _cookie_confirm_text(user: dict, secs: int) -> str:
    cost, pay, shards, grace = COOKIE_OVENS[secs]
    left = _use_left(user, "cookie", COOKIE_BAKES_PER_DAY, 24)
    sh = f" + {shards} 💠" if shards else ""
    lines = [
        "「 🍪 CONFIRM BAKE 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        f"Start the {secs}s oven for {cost} {CANDY}?",
        "",
        f"• Entry Cost : {cost} {CANDY}",
        f"• Perfect Reward : +{pay} {CANDY}{sh}",
        f"• Timing Window : {grace}s after ready",
        f"• Risk : Raw -{cost} {CANDY}  |  Burnt -{cost} {CANDY} & -{COOKIE_BURN_PENALTY} {CANDY}",
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ BAKES LEFT ] : {left} / {COOKIE_BAKES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _cookie_baking_text(ck: dict) -> str:
    secs = ck["secs"]
    grace = ck.get("grace", COOKIE_OVENS[secs][3])
    left = int(ck["ready"] - time.time())
    if left > 0:
        state = f"Baking {secs}s gingerbread... ready in {left}s!"
    else:
        rem = int(ck["ready"] + grace - time.time())
        state = f"READY! Take them out now ({max(0, rem)}s left before burning)!"
    lines = [
        "「 🍪 GINGERBREAD OVEN 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        state,
        "",
        f"Window : {grace}s after ready (first {COOKIE_GOLDEN_SECS}s = Golden Batch)",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _cookie_result_text(user: dict, title: str, body: str) -> str:
    left = _use_left(user, "cookie", COOKIE_BAKES_PER_DAY, 24)
    lines = [
        "「 🍪 GINGERBREAD OVEN 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        title,
        "",
        body,
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ BAKES LEFT ] : {left} / {COOKIE_BAKES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _cookie_guide_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Continue", "primary", callback_data=f"xgc_{owner}_choose")],
    ])


def _cookie_choose_kb(owner: str) -> InlineKeyboardMarkup:
    btns = [
        _btn(f"{s}s ({cost} {CANDY})", "primary", callback_data=f"xgc_{owner}_pick_{s}")
        for s, (cost, _pay, _sh, _gr) in COOKIE_OVENS.items()
    ]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    rows.append([_btn("Back", "danger", callback_data=f"xgc_{owner}_guide")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def _cookie_confirm_kb(owner: str, secs: int) -> InlineKeyboardMarkup:
    cost = COOKIE_OVENS[secs][0]
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn(f"Confirm Bake ({cost} {CANDY})", "success", callback_data=f"xgc_{owner}_ok_{secs}")],
        [_btn("Back", "danger", callback_data=f"xgc_{owner}_choose")],
    ])


def _cookie_baking_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Take Out", "success", callback_data=f"xgc_{owner}_out")],
    ])


@main_router.message(Command("cookies"))
async def cookies_cmd(message: Message):
    if not await _dm_only(message, "cookies"):
        return
    g = await _guard(message)
    if not g:
        return
    db, user, uid = g
    ck = _xg(user).get("cookie_live")
    if ck:
        await _reply_image(message, XM_COOKIE_IMAGE, _cookie_baking_text(ck), _cookie_baking_kb(uid))
        return
    await _reply_image(message, XM_COOKIE_IMAGE, _cookie_guide_text(user), _cookie_guide_kb(uid))


@main_router.callback_query(F.data.startswith("xgc_"))
async def cookies_cb(cq: CallbackQuery):
    _, owner, act = cq.data.split("_", 2)
    g = await _cq_guard(cq, owner)
    if not g:
        return
    db, user, uid = g
    ck = _xg(user).get("cookie_live")

    if act == "guide":
        if ck:
            await _edit_card(cq, _cookie_baking_text(ck), _cookie_baking_kb(owner))
        else:
            await _edit_card(cq, _cookie_guide_text(user), _cookie_guide_kb(owner))
        await _safe_answer(cq)
        return

    if act == "choose":
        if ck:
            await _edit_card(cq, _cookie_baking_text(ck), _cookie_baking_kb(owner))
        else:
            await _edit_card(cq, _cookie_choose_text(user), _cookie_choose_kb(owner))
        await _safe_answer(cq)
        return

    if act == "out":
        if not ck:
            await _safe_answer(cq, "Nothing in the oven.")
            return
        now = time.time()
        _xg(user).pop("cookie_live", None)
        secs = ck["secs"]
        cost, pay, shards, grace = COOKIE_OVENS[secs]
        if now < ck["ready"]:
            save_db()
            await _safe_answer(cq, "Too early! Raw dough!")
            title = "🥣 Too Early!"
            body = f"The dough is still raw — you lost your {cost} {CANDY} entry."
            await _edit_card(cq, _cookie_result_text(user, title, body), None)
        elif now <= ck["ready"] + grace:
            golden = (now - ck["ready"]) <= COOKIE_GOLDEN_SECS
            total_pay = pay + (COOKIE_GOLDEN_BONUS if golden else 0)
            add_candies(user, cost)                                  # the dough cost always comes back
            c, over_sh = game_pay(user, total_pay - cost)            # only the profit is limited
            total_pay = cost + c
            if shards:
                _add_shards(user, shards)
            shards += over_sh
            drop = _drop_snowman_item(user) + (_drop_random_treat(user) if secs == 120 else "")
            save_db()
            await _safe_answer(cq, "Golden batch! ✨" if golden else "Perfect! 🍪")
            title = "✨ Golden Batch!" if golden else "🍪 Perfectly Baked!"
            sh_txt = f"  &  +{shards} 💠" if shards else ""
            g_txt = f" (includes +{COOKIE_GOLDEN_BONUS} {CANDY} golden bonus!)" if golden else ""
            body = f"Fresh gingerbread out of the {secs}s oven: +{total_pay} {CANDY}{sh_txt}{g_txt}"
            await _edit_card(cq, _cookie_result_text(user, title, body) + drop, None)
        else:
            extra_loss = min(candies_of(user), COOKIE_BURN_PENALTY)
            if extra_loss > 0:
                add_candies(user, -extra_loss)
            save_db()
            await _safe_answer(cq, "Burnt to coal! 🔥")
            title = "🔥 Burnt to Coal!"
            pen = f" plus -{extra_loss} {CANDY} burnt oven penalty" if extra_loss > 0 else ""
            body = f"Too late! You lost your {cost} {CANDY} dough{pen}."
            await _edit_card(cq, _cookie_result_text(user, title, body), None)
        return

    if act.startswith("pick_"):
        sec_s = act.split("_", 1)[1]
        if not sec_s.isdigit():
            await _safe_answer(cq)
            return
        secs = int(sec_s)
        if secs not in COOKIE_OVENS:
            await _safe_answer(cq)
            return
        if ck:
            await _safe_answer(cq, "The oven is already busy!", show_alert=True)
            return
        cost = COOKIE_OVENS[secs][0]
        if candies_of(user) < cost:
            await _safe_answer(cq, f"You need {cost} cakes to bake in the {secs}s oven.", show_alert=True)
            return
        if _use_left(user, "cookie", COOKIE_BAKES_PER_DAY, 24) <= 0:
            await _safe_answer(cq, "No bakes left today.", show_alert=True)
            return
        await _edit_card(cq, _cookie_confirm_text(user, secs), _cookie_confirm_kb(owner, secs))
        await _safe_answer(cq)
        return

    if act.startswith("ok_"):
        sec_s = act.split("_", 1)[1]
        if not sec_s.isdigit():
            await _safe_answer(cq)
            return
        secs = int(sec_s)
        if secs not in COOKIE_OVENS:
            await _safe_answer(cq)
            return
        if ck:
            await _safe_answer(cq, "The oven is already busy!", show_alert=True)
            return
        cost, _pay, _shards, grace = COOKIE_OVENS[secs]
        if candies_of(user) < cost:
            await _safe_answer(cq, f"You need {cost} cakes to bake in the {secs}s oven.", show_alert=True)
            return
        if not _use(user, "cookie", COOKIE_BAKES_PER_DAY, 24):
            await _safe_answer(cq, "No bakes left today.", show_alert=True)
            return
        add_candies(user, -cost)
        ck = {"ready": time.time() + secs, "secs": secs, "grace": grace}
        _xg(user)["cookie_live"] = ck
        save_db()
        await _safe_answer(cq, "Into the oven! 🔥")
        await _edit_card(cq, _cookie_baking_text(ck), _cookie_baking_kb(owner))
        return

    await _safe_answer(cq)


# ==========================================
# 5) /fireplace
# ==========================================
def _fire_home_text(user: dict) -> str:
    left = _use_left(user, "fire", FIRE_USES_PER_DAY, 24)
    win_pct = int(FIRE_WIN_CHANCE * 100)
    lines = [
        "「 🔥 FIREPLACE 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        "Toss cakes into the fire.",
        f"{win_pct}% chance to double — {100 - win_pct}% chance they burn.",
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ THROWS LEFT ] : {left} / {FIRE_USES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _fire_choose_text(user: dict) -> str:
    left = _use_left(user, "fire", FIRE_USES_PER_DAY, 24)
    lines = [
        "「 🔥 FIREPLACE 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        "Choose how many cakes to toss into the fire.",
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ THROWS LEFT ] : {left} / {FIRE_USES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _fire_confirm_text(user: dict, bet: int) -> str:
    left = _use_left(user, "fire", FIRE_USES_PER_DAY, 24)
    win_pct = int(FIRE_WIN_CHANCE * 100)
    lines = [
        "「 🔥 CONFIRM TOSS 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        f"Toss {bet} {CANDY} into the fireplace?",
        "",
        f"• Win ({win_pct}%) : +{bet} {CANDY}",
        f"• Burn ({100 - win_pct}%) : -{bet} {CANDY}",
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ THROWS LEFT ] : {left} / {FIRE_USES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _fire_result_text(user: dict, title: str, body: str) -> str:
    left = _use_left(user, "fire", FIRE_USES_PER_DAY, 24)
    lines = [
        "「 🔥 FIREPLACE 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        title,
        "",
        body,
        "",
        f"[ CAKES ] : {candies_of(user):,} {CANDY}",
        f"[ THROWS LEFT ] : {left} / {FIRE_USES_PER_DAY}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _fire_home_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Choose Cakes", "primary", callback_data=f"xgi_{owner}_choose")],
    ])


def _fire_bets_kb(owner: str) -> InlineKeyboardMarkup:
    btns = [_btn(f"{b} {CANDY}", "primary", callback_data=f"xgi_{owner}_pick_{b}") for b in FIRE_BETS]
    rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
    rows.append([_btn("Back", "danger", callback_data=f"xgi_{owner}_back")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def _fire_confirm_kb(owner: str, bet: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn(f"Confirm {bet} {CANDY}", "success", callback_data=f"xgi_{owner}_ok_{bet}")],
        [_btn("Back", "danger", callback_data=f"xgi_{owner}_choose")],
    ])


@main_router.message(Command("fireplace"))
async def fireplace_cmd(message: Message):
    if not await _dm_only(message, "fireplace"):
        return
    g = await _guard(message)
    if not g:
        return
    db, user, uid = g
    await _reply_image(message, XM_FIRE_IMAGE, _fire_home_text(user), _fire_home_kb(uid))


@main_router.callback_query(F.data.startswith("xgi_"))
async def fireplace_cb(cq: CallbackQuery):
    _, owner, act = cq.data.split("_", 2)
    g = await _cq_guard(cq, owner)
    if not g:
        return
    db, user, uid = g
    if act == "choose":
        await _edit_card(cq, _fire_choose_text(user), _fire_bets_kb(owner))
        await _safe_answer(cq)
        return
    if act == "back":
        await _edit_card(cq, _fire_home_text(user), _fire_home_kb(owner))
        await _safe_answer(cq)
        return
    if act.startswith("pick_"):
        bet_s = act.split("_", 1)[1]
        if not bet_s.isdigit():
            await _safe_answer(cq)
            return
        bet = int(bet_s)
        if bet not in FIRE_BETS:
            await _safe_answer(cq)
            return
        if candies_of(user) < bet:
            await _safe_answer(cq, f"You need {bet} cakes.", show_alert=True)
            return
        if _use_left(user, "fire", FIRE_USES_PER_DAY, 24) <= 0:
            await _safe_answer(cq, "The fire is out for today.", show_alert=True)
            return
        await _edit_card(cq, _fire_confirm_text(user, bet), _fire_confirm_kb(owner, bet))
        await _safe_answer(cq)
        return
    if act.startswith("ok_"):
        bet_s = act.split("_", 1)[1]
        if not bet_s.isdigit():
            await _safe_answer(cq)
            return
        bet = int(bet_s)
        if bet not in FIRE_BETS:
            await _safe_answer(cq)
            return
        if candies_of(user) < bet:
            await _safe_answer(cq, f"You need {bet} cakes.", show_alert=True)
            return
        if not _use(user, "fire", FIRE_USES_PER_DAY, 24):
            await _safe_answer(cq, "The fire is out for today.", show_alert=True)
            return
        if random.random() < FIRE_WIN_CHANCE:
            c, sh = game_pay(user, bet)
            title = "✨ The fire flared up!"
            body = f"Your {bet} {CANDY} came back doubled ({_gtxt(c, sh)})."
        else:
            add_candies(user, -bet)
            title = "💨 Burned to ash."
            body = f"The fire took your {bet} {CANDY}."
        drop = _drop_snowman_item(user)
        save_db()
        await _safe_answer(cq)
        await _edit_card(cq, _fire_result_text(user, title, body) + drop, _fire_bets_kb(owner))
        return
    await _safe_answer(cq)


# ==========================================
# 6) /chimney  (solo: drop gifts down chimneys, 5 houses per run)
# ==========================================
CHIMNEY_COOLDOWN_HOURS = 24                # 24h cooldown between runs
CHIMNEY_HOUSES = 5
CHIMNEY_BIG, CHIMNEY_SMALL = 8, 4          # cakes added to the run pot
CHIMNEY_SOOT_LOSS = 5                      # cakes lost from pot on 1st soot hit
CHIMNEY_MAX_STRIKES = 2                    # 2nd soot hit busts the whole unbanked pot!
CHIMNEY_BONUS_AT, CHIMNEY_BONUS_SHARDS = 25, 30
CHIMNEY_IMAGES = (
    "https://i.postimg.cc/CKWQV97B/file-00000000d78882078ada9c72eec6cab9.png",  # House 1
    "https://i.postimg.cc/s2tNRbm2/file-00000000c65c82119ef51b93d5ea0abd.png",  # House 2
    "https://i.postimg.cc/t44fd374/file-00000000c46482119b2d698d523c5ef4.png",  # House 3
    "https://i.postimg.cc/6QDmNFcC/file-00000000a5148211bcf92105e76b23f9.png",  # House 4
    "https://i.postimg.cc/vmDJyrsd/file-000000007188821193678f6d84c3f336.png",  # House 5
)


def _chimney_image(house_idx: int) -> str:
    return CHIMNEY_IMAGES[max(0, min(house_idx, len(CHIMNEY_IMAGES) - 1))]


def _chimney_bar(done: int) -> str:
    return " ".join("■" if i < done else "□" for i in range(CHIMNEY_HOUSES))


def _chimney_new_house(run: dict) -> None:
    out = ["big", "small", "soot"]
    random.shuffle(out)
    run["out"] = out


def _chimney_cd_left(user: dict) -> int:
    last = float(_xg(user).get("chim_last", 0) or 0)
    return max(0, int(last + CHIMNEY_COOLDOWN_HOURS * 3600 - time.time()))


def _chimney_guide_text(user: dict) -> str:
    lines = [
        "「 ⌂ CHIMNEY DROP 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        "[ HOW TO PLAY ]",
        "",
        f"• Visit {CHIMNEY_HOUSES} snowy houses per run.",
        f"• Each house has 3 chimneys: Big (+{CHIMNEY_BIG} {CANDY}), Small (+{CHIMNEY_SMALL} {CANDY}), or Blocked Soot (-{CHIMNEY_SOOT_LOSS} {CANDY} & 1 Strike).",
        f"• {CHIMNEY_MAX_STRIKES} Strikes = BUST! Hit soot twice and you lose the entire pot.",
        f"• Survive all {CHIMNEY_HOUSES} houses to cash out your pot — score {CHIMNEY_BONUS_AT}+ {CANDY} for +{CHIMNEY_BONUS_SHARDS} 💠.",
        "",
        f"[ COOLDOWN ] : {CHIMNEY_COOLDOWN_HOURS}h per run",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _chimney_guide_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [_btn("Continue", "primary", callback_data=f"xgh_{owner}_start")],
    ])


def _chimney_text(run: dict, note: str = "") -> str:
    strikes = int(run.get("strikes", 0))
    warn = "  ⚠️ One more and you bust!" if strikes == CHIMNEY_MAX_STRIKES - 1 else ""
    lines = [
        "「 ⌂ CHIMNEY DROP 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        _chimney_bar(run["house"]),
        "",
    ]
    if note:
        lines += [note, ""]
    lines += [
        "Pick a chimney to drop the gift.",
        "",
        f"[ HOUSE ] : {min(run['house'] + 1, CHIMNEY_HOUSES)} / {CHIMNEY_HOUSES}",
        f"[ POT ] : {run['total']} {CANDY}",
        f"[ STRIKES ] : {strikes} / {CHIMNEY_MAX_STRIKES}{warn}",
    ]
    return "<b>" + "\n".join(lines) + "</b>"


def _chimney_done_text(run: dict, note: str, bonus_shards: int, busted: bool = False) -> str:
    lines = [
        "「 ⌂ CHIMNEY DROP 」",
        "━━━━━━━━━━━━━━━━━",
        "",
        _chimney_bar(run["house"]),
        "",
        note,
        "",
    ]
    if busted:
        lines += [
            "💥 BUSTED! The sleigh crashed in the soot.",
            "",
            f"[ LOST POT ] : -{run['lost']} {CANDY}",
            f"[ KEPT ] : 0 {CANDY}",
        ]
    else:
        lines += [
            f"All {CHIMNEY_HOUSES} houses cleared! Pot cashed out.",
            "",
            f"[ BANKED ] : +{run['total']} {CANDY}",
        ]
        if bonus_shards:
            lines.append(f"[ BONUS ] : +{bonus_shards} 💠 Nexus Shards")
    return "<b>" + "\n".join(lines) + "</b>"


def _chimney_kb(owner: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        _btn(f"⌂ {i + 1}", "primary", callback_data=f"xgh_{owner}_{i}")
        for i in range(3)
    ]])


@main_router.message(Command("chimney"))
async def chimney_cmd(message: Message):
    if not await _dm_only(message, "chimney"):
        return
    g = await _guard(message)
    if not g:
        return
    db, user, uid = g
    run = _xg(user).get("chim_live")
    if run:
        run.setdefault("strikes", 0)
        await _reply_image(message, _chimney_image(run["house"]), _chimney_text(run), _chimney_kb(uid))
        return
    cd = _chimney_cd_left(user)
    if cd > 0:
        await message.reply(
            f"<b>⌂ Chimney is on cooldown!\n\nBack in {_fmt_left(cd)}.</b>",
            parse_mode=HTML,
        )
        return
    await _reply_image(message, _chimney_image(0), _chimney_guide_text(user), _chimney_guide_kb(uid))


@main_router.callback_query(F.data.startswith("xgh_"))
async def chimney_cb(cq: CallbackQuery):
    _, owner, act = cq.data.split("_", 2)
    g = await _cq_guard(cq, owner)
    if not g:
        return
    db, user, uid = g
    if act == "start":
        run = _xg(user).get("chim_live")
        if not run:
            cd = _chimney_cd_left(user)
            if cd > 0:
                await _safe_answer(cq, f"Chimney is on cooldown! Back in {_fmt_left(cd)}.", show_alert=True)
                return
            run = {"house": 0, "total": 0, "strikes": 0}
            _chimney_new_house(run)
            _xg(user)["chim_live"] = run
            _xg(user)["chim_last"] = time.time()
            save_db()
        else:
            run.setdefault("strikes", 0)
        await _safe_answer(cq)
        await _swap_card(cq, _chimney_image(run["house"]), _chimney_text(run), _chimney_kb(uid))
        return

    run = _xg(user).get("chim_live")
    if not run:
        await _safe_answer(cq, "This run is over.")
        return
    run.setdefault("strikes", 0)

    if not act.isdigit():
        await _safe_answer(cq)
        return
    idx = int(act)
    if idx < 0 or idx >= len(run["out"]):
        await _safe_answer(cq)
        return

    kind = run["out"][idx]
    if kind == "big":
        run["total"] += CHIMNEY_BIG
        note = f"Chimney {idx + 1} — Perfect drop! (+{CHIMNEY_BIG} {CANDY})"
    elif kind == "small":
        run["total"] += CHIMNEY_SMALL
        note = f"Chimney {idx + 1} — Tight fit! (+{CHIMNEY_SMALL} {CANDY})"
    else:
        run["strikes"] += 1
        if run["strikes"] >= CHIMNEY_MAX_STRIKES:
            run["lost"] = run["total"]
            run["total"] = 0
            _xg(user).pop("chim_live", None)
            save_db()
            await _safe_answer(cq, "BUSTED! You lost the pot!")
            note = f"Chimney {idx + 1} — Blocked by soot! (Strike {run['strikes']}/{CHIMNEY_MAX_STRIKES})"
            await _edit_card(cq, _chimney_done_text(run, note, 0, busted=True), None)
            return
        lost = min(run["total"], CHIMNEY_SOOT_LOSS)
        run["total"] -= lost
        if lost > 0:
            note = f"Chimney {idx + 1} — Blocked by soot! (-{lost} {CANDY} & Strike {run['strikes']}/{CHIMNEY_MAX_STRIKES})"
        else:
            note = f"Chimney {idx + 1} — Blocked by soot! (Strike {run['strikes']}/{CHIMNEY_MAX_STRIKES})"

    run["house"] += 1
    if run["house"] >= CHIMNEY_HOUSES:
        _xg(user).pop("chim_live", None)
        pot = run["total"]
        c = sh = 0
        if pot > 0:
            c, sh = game_pay(user, pot)
        bonus_shards = sh
        if pot >= CHIMNEY_BONUS_AT:
            _add_shards(user, CHIMNEY_BONUS_SHARDS)
            bonus_shards += CHIMNEY_BONUS_SHARDS
        run["total"] = c
        drop = _drop_snowman_item(user) + _drop_random_treat(user)
        save_db()
        await _safe_answer(cq)
        await _edit_card(cq, _chimney_done_text(run, note, bonus_shards) + drop, None)
        return

    _chimney_new_house(run)
    save_db()
    await _safe_answer(cq)
    await _swap_card(cq, _chimney_image(run["house"]), _chimney_text(run, note), _chimney_kb(uid))