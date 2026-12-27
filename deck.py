import math
import difflib
from html import escape as _html_esc
import re
import unicodedata
import traceback
import os
import time
import random
import logging
import json
import hmac
import hashlib
import asyncio
from urllib.parse import parse_qsl
from collections import OrderedDict
from datetime import datetime, timezone
from aiogram import F
import html as _html_mod
from aiogram.exceptions import TelegramBadRequest
from aiogram.types import (
    BufferedInputFile,
    Message, CallbackQuery,
    InlineKeyboardMarkup, InlineKeyboardButton, InputMediaPhoto, WebAppInfo
)
from aiogram.filters import Command, CommandObject
from aiogram.enums import ParseMode, ChatMemberStatus, ButtonStyle

from fastapi import APIRouter, HTTPException
from fastapi.responses import StreamingResponse, Response
from pydantic import BaseModel
import aiohttp

import config
from config import (
    bot, main_router, DECK_PER_PAGE, RARITY_ORDER, BACKEND_PUBLIC_URL,
    format_rarity, ensure_user, load_db, save_db, is_ghost_banned, is_shadow_banned,
    ADMIN_IDS, format_duration_seconds, halloween_flex_line, is_halloween_card, is_diwali_edition_card,
    get_bonus, is_first_card_bound, FIRST_CARD_MSG
)
from handlers import smart_reply, smart_reply_photo, _check_action_cooldown
from vlog import log_action

# ==========================================
# ERROR-ONLY FILE LOGGER (dlog.txt / /dlog)
# ==========================================
DLOG_PATH = "dlog.txt"

dlog = logging.getLogger("deck_dlog")
dlog.setLevel(logging.ERROR)
dlog.propagate = False  # keep this off the root logger so nothing but errors ends up in the file
if not dlog.handlers:
    _dlog_handler = logging.FileHandler(DLOG_PATH, encoding="utf-8")
    _dlog_handler.setLevel(logging.ERROR)
    _dlog_handler.setFormatter(logging.Formatter("%(asctime)s | %(message)s", datefmt="%Y-%m-%d %H:%M:%S"))
    dlog.addHandler(_dlog_handler)

# ==========================================
# FASTAPI WEB APP API ROUTER (/api/deck)
# ==========================================
deck_api = APIRouter(prefix="/api/deck", tags=["Deck"])


def verify_init_data(init_data: str, max_age: int = 86400):
    """Returns the Telegram user dict if Mini App initData is genuine and fresh, else None."""
    try:
        pairs = dict(parse_qsl(init_data or "", keep_blank_values=True))
        recv_hash = pairs.pop("hash", None)
        if not recv_hash:
            return None
        check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
        secret = hmac.new(b"WebAppData", bot.token.encode(), hashlib.sha256).digest()
        calc = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calc, recv_hash):
            return None
        if time.time() - int(pairs.get("auth_date", "0")) > max_age:
            return None
        return json.loads(pairs.get("user", "{}"))
    except Exception:
        return None


# Temporary alias: admin_api.py still imports the old name. Once admin_api.py
# line 53 is changed to `from deck import verify_init_data`, delete this line.
_chicken_verify_init_data = verify_init_data

# ==========================================
# ADSGRAM REWARDED-AD DAILY CARD
# ==========================================
# Watch 2 ads/day, then tap Claim -> 1 random Basic/Elite card. The ONLY
# trusted source for the watch COUNT is Adsgram's own server-to-server
# postback (adsgram_reward_cb below), configured as the block's "Reward url"
# in partner.adsgram.ai as:
#   https://<your-domain>/api/deck/ads/reward?userid=[userId]&key=<secret>
# The client-side AdController.show().then() in deck.html must NEVER credit
# anything, and never even learns what the reward will be — it's UI-only
# (progress display). The card itself is picked and revealed only when the
# player explicitly taps Claim (adsgram_claim_cb below), once the postback
# has confirmed enough real watches — so the reward is never previewed or
# spoiled before that deliberate action.
ADSGRAM_REWARD_SECRET = "gUz6e7bs0-TrdtHVtx7EAM63mMpfvQsc"
ADSGRAM_ADS_PER_CYCLE = 2
ADSGRAM_REWARD_RARITIES = ["Basic 🃏", "Elite ⚓", "Divine ❄️"]

# Weighted odds for which rarity tier a claim rolls into. Divine is a true
# rare-chance tier — roughly 10 in 2000 claims — with the remaining
# probability split 60/40 between Elite and Basic. Once a tier is picked,
# the specific card is chosen from that tier's pool: for Elite/Basic we
# prefer a card the player doesn't already own (falling back to the full
# pool only if every card in that tier is already owned), while Divine is
# picked uniformly from its whole pool, so a duplicate Divine the player
# already owns is expected and fine (it still adds +1 to that card's amount).
ADSGRAM_DIVINE_CHANCE = 10 / 2000         # 0.5%
ADSGRAM_ELITE_SHARE = 0.60                # of the remaining 99.9%
ADSGRAM_BASIC_SHARE = 0.40
ADSGRAM_RARITY_WEIGHTS = {
    "Divine ❄️": ADSGRAM_DIVINE_CHANCE,
    "Elite ⚓": (1 - ADSGRAM_DIVINE_CHANCE) * ADSGRAM_ELITE_SHARE,
    "Basic 🃏": (1 - ADSGRAM_DIVINE_CHANCE) * ADSGRAM_BASIC_SHARE,
}

# ── /fad — FORCE ADS DIVINE ─────────────────────────────────────────────────
# Admin toggle. While active, every Adsgram daily-card claim rolls Divine ❄️
# instead of the normal weighted odds. Expiry is stored as a timestamp in
# db["settings"], so it survives restarts and switches itself off after 24h.
FAD_DURATION_SECONDS = 24 * 60 * 60
FAD_ADS_PER_CYCLE = 4   # ads required per daily card while /fad is ON (normally ADSGRAM_ADS_PER_CYCLE)

def _fad_seconds_left(db: dict) -> int:
    """Seconds of Force-Ads-Divine remaining (0 = off). Clears an expired flag."""
    settings = db.setdefault("settings", {})
    expires_at = settings.get("fad_expires_at", 0)
    if not expires_at:
        return 0
    left = int(expires_at - time.time())
    if left <= 0:
        settings.pop("fad_expires_at", None)
        save_db()
        return 0
    return left

def _ads_required(db: dict) -> int:
    """Ads needed for today's card: FAD_ADS_PER_CYCLE while /fad is on, else the normal amount."""
    return FAD_ADS_PER_CYCLE if _fad_seconds_left(db) > 0 else ADSGRAM_ADS_PER_CYCLE

def _today_str() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")

def _get_ad_progress(user_data: dict) -> dict:
    """Returns today's ad-watch progress, resetting it if the UTC date rolled over."""
    progress = user_data.setdefault("ad_progress", {})
    if progress.get("date") != _today_str():
        progress["date"] = _today_str()
        progress["watched"] = 0
        progress["claimed"] = False
    return progress

@deck_api.get("/ads/status/{user_id}")
async def get_ad_status(user_id: str):
    """Lets the frontend show today's watch progress (e.g. '2/2') and
    whether today's card is ready to claim / already claimed. Never
    includes any hint of what the reward is."""
    db = load_db()
    actual_key, user_data = get_user_from_db(db, user_id)
    if not user_data:
        ensure_user(user_id, "User", None)
        db = load_db()
        actual_key, user_data = get_user_from_db(db, user_id)
    if not user_data:
        return {"watched": 0, "required": _ads_required(db), "claimed": False, "ready": False}

    progress = _get_ad_progress(user_data)
    required = _ads_required(db)
    save_db()
    return {
        "watched": progress["watched"],
        "required": required,
        "claimed": progress["claimed"],
        "ready": progress["watched"] >= required and not progress["claimed"]
    }

@deck_api.get("/ads/reward")
async def adsgram_reward_callback(userid: str, key: str = ""):
    """Server-to-server callback — Adsgram calls this directly after a
    genuine (non-debug) completed rewarded-ad view. This is the sole
    source of truth for the daily watch COUNT. It never picks or grants
    a card — that only happens via an explicit /ads/claim call."""
    if key != ADSGRAM_REWARD_SECRET:
        raise HTTPException(status_code=403, detail="Invalid key")

    db = load_db()
    actual_key, user_data = get_user_from_db(db, userid)
    if not user_data:
        ensure_user(userid, "User", None)
        db = load_db()
        actual_key, user_data = get_user_from_db(db, userid)
    if not user_data:
        raise HTTPException(status_code=404, detail="User not found")

    progress = _get_ad_progress(user_data)
    required = _ads_required(db)

    # Every confirmed ad view also counts toward the Stock Market bonus buy allotment.
    try:
        import market
        market.credit_market_ad(user_data)
    except Exception as e:
        dlog.error(f"[ads/reward] market credit failed for {userid}: {e}")

    # NOTE: Lucky Spin has its own Adsgram block + postback (/api/deck/spin/ad-reward),
    # so airdrop ads no longer count toward spin progress.

    if progress["claimed"]:
        save_db()
        return {"ok": True, "status": "already_claimed_today", "watched": progress["watched"]}

    if progress["watched"] < required:
        progress["watched"] += 1

    save_db()
    if progress["watched"] >= required:
        return {"ok": True, "status": "ready_to_claim", "watched": progress["watched"]}
    return {"ok": True, "status": "progress", "watched": progress["watched"]}

@deck_api.post("/ads/claim/{user_id}")
async def claim_ad_reward(user_id: str):
    """Explicit claim step — only runs once enough genuine watches have
    been confirmed via the Adsgram postback above. Picks the random card
    HERE (never before), so nothing is revealed until this exact moment,
    and returns the card so the frontend can pop it up."""
    db = load_db()
    actual_key, user_data = get_user_from_db(db, user_id)
    if not user_data:
        raise HTTPException(status_code=404, detail="User not found")

    progress = _get_ad_progress(user_data)
    required = _ads_required(db)

    if progress["claimed"]:
        raise HTTPException(status_code=400, detail="Already claimed today")
    if progress["watched"] < required:
        raise HTTPException(status_code=400, detail="Watch requirement not met yet")

    locked_animes = db.get("settings", {}).get("locked_animes", [])
    locked_animes_lower = [a.lower().strip() for a in locked_animes]

    pools_by_rarity = {rarity: {} for rarity in ADSGRAM_REWARD_RARITIES}
    for k, v in db.get("global_cards", {}).items():
        r = format_rarity(v["rarity"])
        if r in pools_by_rarity and v["anime"].lower().strip() not in locked_animes_lower:
            pools_by_rarity[r][k] = v

    available_rarities = [r for r in ADSGRAM_REWARD_RARITIES if pools_by_rarity[r]]
    if not available_rarities:
        raise HTTPException(status_code=503, detail="No cards available right now — try again shortly")

    # Roll the rarity tier first (weighted), then pick a card uniformly
    # from within that tier. Re-normalize weights over only the tiers that
    # currently have cards, so an empty tier never blocks a claim.
    weights = [ADSGRAM_RARITY_WEIGHTS[r] for r in available_rarities]
    if _fad_seconds_left(db) > 0 and "Divine ❄️" in available_rarities:
        chosen_rarity = "Divine ❄️"   # /fad is on — force Divine
    else:
        chosen_rarity = random.choices(available_rarities, weights=weights, k=1)[0]
    card_pool = pools_by_rarity[chosen_rarity]

    if chosen_rarity != "Divine ❄️":
        # No duplicates for Elite/Basic if we can help it — restrict to
        # cards the player doesn't already own. Only fall back to the full
        # (possibly-owned) pool if literally every card in this tier is
        # already in their deck, so a claim never gets stuck.
        owned = user_data.get("cards", {})
        unowned_pool = {k: v for k, v in card_pool.items() if k not in owned}
        if unowned_pool:
            card_pool = unowned_pool

    card_id, card_data = random.choice(list(card_pool.items()))
    user_cards = user_data.setdefault("cards", {})
    if card_id not in user_cards:
        user_cards[card_id] = {"name": card_data["name"], "rarity": card_data["rarity"], "amount": 0}
    user_cards[card_id]["amount"] += 1

    progress["claimed"] = True

    log_action(db, str(actual_key), {
        "type": "ad_reward",
        "card_name": card_data["name"],
        "rarity": format_rarity(card_data["rarity"]),
        "chat_title": "Adsgram Daily Reward"
    })
    save_db()

    display_rarity = format_rarity(card_data["rarity"])
    dm_caption = (
        f"<b>「 🎁 DAILY AD REWARD 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"<b>Name</b>   : {card_data.get('name', 'Card')}\n"
        f"<b>Rarity</b> : {display_rarity}\n"
        f"<b>Anime</b>  : {card_data.get('anime', 'Unknown')}\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"<blockquote>✨ <b>Added to your deck!</b></blockquote>"
    )
    try:
        file_id = card_data.get("file_id")
        if file_id:
            await bot.send_photo(chat_id=int(actual_key), photo=file_id, caption=dm_caption, parse_mode=ParseMode.HTML)
        else:
            await bot.send_message(chat_id=int(actual_key), text=dm_caption, parse_mode=ParseMode.HTML)
    except Exception as e:
        # DM can fail if the user blocked the bot / never started a chat with it —
        # never let that break the claim itself, just log it.
        dlog.error(f"[ads/claim] failed to DM user {actual_key} their claimed card: {e}")

    return {
        "ok": True,
        "card_id": card_id,
        "name": card_data["name"],
        "rarity": display_rarity,
        "anime": card_data.get("anime", "Unknown")
    }


# In-memory cache for Telegram image URLs.
# Telegram only guarantees a getFile() link stays valid for ~1 hour, so we
# cache with a TTL comfortably under that and re-resolve on expiry — without
# this, any card viewed once would silently start 404ing after an hour.
_file_url_cache: dict[str, tuple[str, float]] = {}  # file_id -> (url, resolved_at)
_FILE_URL_TTL_SECONDS = 45 * 60  # 45 min, safely under Telegram's ~1hr guarantee

# Burn payouts (Shards per card) — single source of truth for /burn, the
# confirmation screen and the Web App burn API.
BURN_PAYOUT_BASIC  = 200
BURN_PAYOUT_ELITE  = 600
BURN_PAYOUT_DIVINE = 3500

def get_burn_payout(rarity_normalized: str) -> int:
    if rarity_normalized == "Elite ⚓":
        return BURN_PAYOUT_ELITE
    if rarity_normalized == "Divine ❄️":
        return BURN_PAYOUT_DIVINE
    return BURN_PAYOUT_BASIC


# Daily burn limits per rarity (reset at 00:00 UTC). Basic rarities have no
# limit. Shared by /burn and the Web App burn API.
BURN_DAILY_LIMITS = {
    "Elite ⚓":  ("elite", 20),
    "Divine ❄️": ("divine", 2),
}

def _get_burn_progress(user_data: dict) -> dict:
    """Today's burn counters for this user, reset when the UTC date rolls over."""
    progress = user_data.setdefault("burn_progress", {})
    if progress.get("date") != _today_str():
        progress.clear()
        progress["date"] = _today_str()
    return progress

def check_burn_allowed(user_data: dict, rarity_normalized: str):
    """Returns an error message if this card can't be burned today, else None."""
    rule = BURN_DAILY_LIMITS.get(rarity_normalized)
    if not rule:
        return None
    key, limit = rule
    if _get_burn_progress(user_data).get(key, 0) >= limit:
        name = rarity_normalized.split()[0]
        return f"Daily {name} burn limit reached ({limit}/{limit}). Resets at 00:00 UTC."
    return None

def record_burn(user_data: dict, rarity_normalized: str):
    """Count a successful burn toward today's limit."""
    rule = BURN_DAILY_LIMITS.get(rarity_normalized)
    if rule:
        progress = _get_burn_progress(user_data)
        progress[rule[0]] = progress.get(rule[0], 0) + 1


class BurnRequest(BaseModel):
    user_id: str
    card_id: str

class SpecialRequest(BaseModel):
    user_id: str
    card_id: str

class ClientErrorReport(BaseModel):
    user_id: str | None = None
    message: str = ""
    stack: str | None = None
    user_agent: str | None = None
    context: str | None = None  # e.g. "loadDeck"


@deck_api.post("/clientlog")
async def report_client_error(req: ClientErrorReport):
    """Best-effort sink for client-side failures (network errors, WebView
    quirks, etc.) that never reach any other endpoint — these previously had
    zero server-side visibility. Always returns 200; a failure to log an
    error should never itself surface as a user-facing error."""
    try:
        dlog.error(
            f"[CLIENT_ERROR] uid={req.user_id} context={req.context} "
            f"ua={req.user_agent} msg={req.message} stack={req.stack}"
        )
    except Exception as e:
        print(f"[clientlog] failed to write: {e}")
    return {"ok": True}


def get_user_from_db(db: dict, user_id: str):
    """Helper to locate user data supporting BOTH string and integer DB keys."""
    if not db or not isinstance(db, dict):
        return None, None
        
    users = db.get("users", {})
    if not isinstance(users, dict):
        return None, None

    str_id = str(user_id)
    int_id = int(user_id) if str_id.isdigit() else None

    if str_id in users:
        return str_id, users[str_id]
    elif int_id is not None and int_id in users:
        return int_id, users[int_id]
    return None, None


# One shared HTTP session for Telegram downloads (a new session per image
# was slow and made transient connection resets far more likely).
_tg_session = None
def _get_tg_session() -> aiohttp.ClientSession:
    global _tg_session
    if _tg_session is None or _tg_session.closed:
        _tg_session = aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20))
    return _tg_session

# Small in-memory LRU of image bytes so repeat views never hit Telegram.
_IMG_CACHE_MAX = 200
_img_bytes_cache: "OrderedDict[str, tuple[bytes, str]]" = OrderedDict()
_IMG_FETCH_SEM = asyncio.Semaphore(8)   # cap concurrent Telegram downloads


@deck_api.get("/image/{card_id}")
async def get_card_image_proxy(card_id: str):
    """Serves a Telegram-hosted card image through our own server.

    Does NOT redirect to Telegram's file URL (it embeds the bot token).
    Retries transient Telegram/network failures (e.g. 'Connection reset by
    peer') so the frontend almost never sees a 404 for a valid card.
    """
    cache_hit = _img_bytes_cache.get(card_id)
    if cache_hit:
        _img_bytes_cache.move_to_end(card_id)
        return Response(cache_hit[0], media_type=cache_hit[1],
                        headers={"Cache-Control": "public, max-age=86400"})

    db = load_db()
    global_cards = db.get("global_cards", {}) if isinstance(db, dict) else {}
    file_id = global_cards.get(card_id, {}).get("file_id") if isinstance(global_cards, dict) else None
    if not file_id:
        raise HTTPException(status_code=404, detail="Image file_id not found")

    last_err = None
    async with _IMG_FETCH_SEM:
        for attempt in range(3):
            try:
                cached = _file_url_cache.get(file_id)
                if cached and (time.time() - cached[1]) < _FILE_URL_TTL_SECONDS:
                    direct_url = cached[0]
                else:
                    telegram_file = await bot.get_file(file_id)
                    direct_url = f"https://api.telegram.org/file/bot{config.BOT_TOKEN}/{telegram_file.file_path}"
                    _file_url_cache[file_id] = (direct_url, time.time())

                async with _get_tg_session().get(direct_url) as resp:
                    if resp.status == 200:
                        data = await resp.read()
                        ctype = resp.headers.get("Content-Type", "image/jpeg")
                        _img_bytes_cache[card_id] = (data, ctype)
                        while len(_img_bytes_cache) > _IMG_CACHE_MAX:
                            _img_bytes_cache.popitem(last=False)
                        return Response(data, media_type=ctype,
                                        headers={"Cache-Control": "public, max-age=86400"})
                    # Stale/invalid URL -> drop it and re-resolve on next attempt.
                    _file_url_cache.pop(file_id, None)
                    last_err = f"HTTP {resp.status}"
            except Exception as e:
                last_err = f"{type(e).__name__}: {e}"
                _file_url_cache.pop(file_id, None)
                print(f"[image_proxy] attempt {attempt + 1}/3 failed for {card_id}: {last_err}")
            await asyncio.sleep(0.4 * (attempt + 1))

    dlog.error(f"[image_proxy] giving up on {card_id}: {last_err}")
    # 503 = temporary; the frontend retries instead of treating it as permanent.
    raise HTTPException(status_code=503, detail="Image temporarily unavailable")


@deck_api.get("/state/{user_id}")
async def get_deck_state(user_id: str):
    """Crash-proof state endpoint that always returns a valid JSON response."""
    try:
        db = load_db()
        actual_key, user_data = get_user_from_db(db, user_id)
        
        if not user_data:
            ensure_user(user_id, "User", None)
            db = load_db()
            actual_key, user_data = get_user_from_db(db, user_id)

        if not user_data or not isinstance(user_data, dict):
            return {
                "user_id": str(user_id),
                "name": "User",
                "balance": 0,
                "special_card": None,
                "cards": []
            }

        cards = user_data.get("cards")
        if not isinstance(cards, dict):
            cards = {}

        global_cards = db.get("global_cards")
        if not isinstance(global_cards, dict):
            global_cards = {}
        
        enriched_cards = []
        for cid, cdata in cards.items():
            if not isinstance(cdata, dict):
                continue
                
            g_info = global_cards.get(cid)
            if not isinstance(g_info, dict):
                g_info = {}

            has_photo = bool(g_info.get("file_id"))
            
            card_name = cdata.get("name") or g_info.get("name") or "Unknown Card"
            card_rarity = cdata.get("rarity") or g_info.get("rarity") or "Common"
            card_amount = cdata.get("amount", 1)
            card_anime = g_info.get("anime") or "Unknown Anime"

            enriched_cards.append({
                "id": str(cid),
                "name": str(card_name),
                "rarity": format_rarity(card_rarity),
                "amount": int(card_amount) if str(card_amount).isdigit() else 1,
                "anime": str(card_anime),
                "img_url": f"{BACKEND_PUBLIC_URL}/api/deck/image/{cid}" if has_photo else None
            })

        balance_val = user_data.get("nexus_shards", 0)
        try:
            balance_val = int(balance_val)
        except Exception:
            balance_val = 0

        return {
            "user_id": str(user_id),
            "name": str(user_data.get("name", "User")),
            "balance": balance_val,
            "special_card": user_data.get("special_card"),
            "first_card": user_data.get("first_card"),
            "redeem_balance": get_bonus(user_data),
            "cards": enriched_cards,
            "error": False
        }
    except Exception as e:
        print(f"[get_deck_state_CRASH] Exception for {user_id}: {e}")
        traceback.print_exc()
        dlog.error(f"[get_deck_state_CRASH] Exception for {user_id}: {e}", exc_info=True)
        # Still return 200 (frontend-safe) but flag it so the client can tell
        # a genuine empty collection apart from "we crashed and are hiding it".
        return {
            "user_id": str(user_id),
            "name": "User",
            "balance": 0,
            "special_card": None,
            "cards": [],
            "error": True
        }


@deck_api.post("/burn")
async def api_burn_card(req: BurnRequest):
    try:
        db = load_db()
        actual_key, user_data = get_user_from_db(db, req.user_id)

        if not user_data or not isinstance(user_data, dict):
            raise HTTPException(status_code=400, detail="User profile not found.")

        user_cards = user_data.get("cards")
        if not isinstance(user_cards, dict):
            raise HTTPException(status_code=400, detail="No cards owned.")

        if req.card_id not in user_cards or user_cards[req.card_id].get("amount", 0) <= 0:
            raise HTTPException(status_code=400, detail="Card not owned.")

        if req.card_id in user_data.get("star_purchases", []):
            raise HTTPException(status_code=400, detail="Star cards cannot be burned.")
        if is_first_card_bound(user_data, req.card_id):
            raise HTTPException(status_code=400, detail="Your First Card is bound to you and can't be burned.")

        card_data = user_cards[req.card_id]
        rarity_normalized = format_rarity(card_data.get("rarity", "Common"))

        burn_error = check_burn_allowed(user_data, rarity_normalized)
        if burn_error:
            raise HTTPException(status_code=400, detail=burn_error)

        burn_payout = get_burn_payout(rarity_normalized)
        record_burn(user_data, rarity_normalized)

        user_cards[req.card_id]["amount"] -= 1
        if user_cards[req.card_id]["amount"] <= 0:
            del user_cards[req.card_id]
            if user_data.get("special_card") == req.card_id:
                user_data["special_card"] = None

        user_data["nexus_shards"] = user_data.get("nexus_shards", 0) + burn_payout

        log_action(db, str(actual_key), {
            "type": "web_burn",
            "card_name": card_data.get("name", "Card"),
            "rarity": rarity_normalized,
            "shards_earned": burn_payout,
            "chat_id": "web",
            "chat_title": "Web App"
        })
        save_db()

        return {
            "success": True,
            "burned_card": card_data.get("name", "Card"),
            "shards_earned": burn_payout,
            "new_balance": user_data["nexus_shards"]
        }
    except HTTPException:
        raise
    except Exception as e:
        print(f"[burn_CRASH] Exception: {e}")
        dlog.error(f"[burn_CRASH] Exception for {req.user_id}: {e}", exc_info=True)
        traceback.print_exc()
        raise HTTPException(status_code=500, detail="Burn processing error.")


@deck_api.post("/special")
async def api_set_special(req: SpecialRequest):
    try:
        db = load_db()
        actual_key, user_data = get_user_from_db(db, req.user_id)

        if not user_data or not isinstance(user_data, dict):
            raise HTTPException(status_code=400, detail="User profile not found.")

        user_cards = user_data.get("cards")
        if not isinstance(user_cards, dict) or req.card_id not in user_cards:
            raise HTTPException(status_code=400, detail="Card not owned.")

        user_data["special_card"] = req.card_id
        save_db()

        return {"success": True, "special_card": req.card_id}
    except HTTPException:
        raise
    except Exception as e:
        print(f"[special_CRASH] Exception: {e}")
        traceback.print_exc()
        dlog.error(f"[special_CRASH] Exception for {req.user_id}: {e}", exc_info=True)
        raise HTTPException(status_code=500, detail="Special card update error.")


# ==========================================
# /webdeck COMMAND (OPEN NETLIFY WEB APP)
# ==========================================
BOT_USERNAME = "Animenx_bot"
WEBDECK_APP_LINK = f"https://t.me/{BOT_USERNAME}/webdeck"


@main_router.message(Command("webdeck"))
async def open_web_deck_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    # Direct Mini App link — unlike a `web_app` inline button, this works
    # fine inside groups too, and Telegram still populates initDataUnsafe.user
    # correctly on open, so no group/DM split is needed anymore.
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Open Card Deck Web", url=WEBDECK_APP_LINK, style="success")]
    ])

    await smart_reply(
        message,
        "<b>「 CARDS COLLECTION WEB 」</b>\n━━━━━━━━━━━━━━━━━\n"
        "Explore your anime card deck in 3D, inspect stats, filter by anime/rarity, and recycle duplicate cards for <b>Nexus Shards 💠</b>!",
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )


# ==========================================
# /web COMMAND — every Mini App in one place
# ==========================================
WEBAPP_LINKS = {
    "deck":     f"https://t.me/{BOT_USERNAME}/webdeck",
    "airdrop":  f"https://t.me/{BOT_USERNAME}/airdrop",
    "mine":     f"https://t.me/{BOT_USERNAME}/webmine",
    "scramble": f"https://t.me/{BOT_USERNAME}/scramble",
    "match":    f"https://t.me/{BOT_USERNAME}/match",
    "stockmarket": f"https://t.me/{BOT_USERNAME}/stockmarket",
}


@main_router.message(Command("web", "webs", "webapp", "webapps"))
async def all_webapps_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    L = WEBAPP_LINKS
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🎮 Deck", url=L["deck"]),
         InlineKeyboardButton(text="🪂 Airdrop", url=L["airdrop"])],
        [InlineKeyboardButton(text="💣 Mine", url=L["mine"]),
         InlineKeyboardButton(text="🕵️ Scramble", url=L["scramble"])],
        [InlineKeyboardButton(text="🫯 Match", url=L["match"]),
         InlineKeyboardButton(text="💹 Stocks", url=L["stockmarket"])],
        [InlineKeyboardButton(text="Close", callback_data=f"webclose:{uid_int}", style=ButtonStyle.DANGER)],
    ])
    await smart_reply(
        message,
        "<b>「 🌐 WEB APPS 」</b>\n━━━━━━━━━━━━━━━━━\n"
        "Tap a game or tool below to open it.",
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )


@main_router.callback_query(F.data.startswith("webclose:"))
async def web_close_cb(cq: CallbackQuery):
    owner = cq.data.split(":", 1)[1]
    if str(cq.from_user.id) != owner and cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Only the person who opened this menu can close it.", show_alert=True)
        return
    try:
        await cq.message.delete()
    except Exception:
        pass
    await cq.answer()


# ==========================================
# /tophalloweens — top 10 Halloween card holders
# ==========================================
HW_TOP_IMAGE = "https://i.ibb.co/Xf5vchw7/f30237d4091ecf7099d78e0fcaea07f8.jpg"


def _hw_top_caption(viewer_id: int = 0) -> str:
    db = load_db()
    hw_ids = {cid for cid, c in (db.get("global_cards", {}) or {}).items() if is_halloween_card(c)}
    rows = []
    for uid, u in (db.get("users", {}) or {}).items():
        if not isinstance(u, dict):
            continue
        total = unique = 0
        for cid, cd in (u.get("cards", {}) or {}).items():
            if cid in hw_ids:
                amt = int((cd or {}).get("amount", 0) or 0)
                if amt > 0:
                    total += amt
                    unique += 1
        if total > 0:
            rows.append((total, unique, str(u.get("name") or "Unknown"), str(uid)))
    rows.sort(key=lambda r: (-r[0], -r[1], r[2].lower()))
    head = "<b>「 🎃 TOP 10 HALLOWEEN HOLDERS 」</b>\n━━━━━━━━━━━━━━━━━\n"
    if not rows:
        return head + "No one holds a Halloween card yet."
    lines = []
    for i, (total, unique, name, _uid) in enumerate(rows[:10], 1):
        lines.append(f"<b>{i}.</b> {_html_mod.escape(name)} — <b>{total}</b> cards ({unique} unique)")
    mine = next(((i, r) for i, r in enumerate(rows, 1) if r[3] == str(viewer_id)), None)
    if mine:
        your = f"<b>Your rank:</b> #{mine[0]} of {len(rows)} — <b>{mine[1][0]}</b> cards ({mine[1][1]} unique)"
    else:
        your = "<b>Your rank:</b> not ranked yet (you hold no Halloween card)"
    return (head + "\n".join(lines) +
            f"\n━━━━━━━━━━━━━━━━━\n{your}\n<i>Halloween cards in total: {len(hw_ids)}</i>")


def _hw_top_kb(owner_id: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Refresh", callback_data=f"hwtop_refresh:{owner_id}"),
        InlineKeyboardButton(text="Close", callback_data=f"hwtop_close:{owner_id}", style=ButtonStyle.DANGER),
    ]])


@main_router.message(Command("tophalloweens"))
async def top_halloweens_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    caption = _hw_top_caption(uid_int)
    kb = _hw_top_kb(uid_int)
    try:
        await smart_reply_photo(message, photo=HW_TOP_IMAGE, caption=caption,
                                reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        # image could not be fetched by Telegram -> still show the list
        await smart_reply(message, caption, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("hwtop_"))
async def top_halloweens_cb(cq: CallbackQuery):
    action, _, owner = cq.data[len("hwtop_"):].partition(":")
    if cq.from_user.id != int(owner or 0) and cq.from_user.id not in ADMIN_IDS:
        await cq.answer("This list belongs to someone else. Use /tophalloweens.", show_alert=True)
        return
    if action == "close":
        try:
            await cq.message.delete()
        except Exception:
            pass
        await cq.answer()
        return
    caption = _hw_top_caption(int(owner))
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=caption, reply_markup=_hw_top_kb(int(owner)),
                                          parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(caption, reply_markup=_hw_top_kb(int(owner)),
                                       parse_mode=ParseMode.HTML)
        await cq.answer("Refreshed")
    except TelegramBadRequest:
        await cq.answer("Already up to date")


# ==========================================
# /topdiwali — top 10 Diwali card holders
# ==========================================
DW_TOP_IMAGE = "https://i.ibb.co/xKxGn34C/IMG-20261112-124138.jpg"


def _dw_top_caption(viewer_id: int = 0) -> str:
    db = load_db()
    dw_ids = {cid for cid, c in (db.get("global_cards", {}) or {}).items() if is_diwali_edition_card(c)}
    rows = []
    for uid, u in (db.get("users", {}) or {}).items():
        if not isinstance(u, dict):
            continue
        total = unique = 0
        for cid, cd in (u.get("cards", {}) or {}).items():
            if cid in dw_ids:
                amt = int((cd or {}).get("amount", 0) or 0)
                if amt > 0:
                    total += amt
                    unique += 1
        if total > 0:
            rows.append((total, unique, str(u.get("name") or "Unknown"), str(uid)))
    rows.sort(key=lambda r: (-r[0], -r[1], r[2].lower()))
    head = "<b>「 🪔 TOP 10 DIWALI HOLDERS 」</b>\n━━━━━━━━━━━━━━━━━\n"
    if not rows:
        return head + "No one holds a Diwali card yet."
    lines = []
    for i, (total, unique, name, _uid) in enumerate(rows[:10], 1):
        lines.append(f"<b>{i}.</b> {_html_mod.escape(name)} — <b>{total}</b> cards ({unique} unique)")
    mine = next(((i, r) for i, r in enumerate(rows, 1) if r[3] == str(viewer_id)), None)
    if mine:
        your = f"<b>Your rank:</b> #{mine[0]} of {len(rows)} — <b>{mine[1][0]}</b> cards ({mine[1][1]} unique)"
    else:
        your = "<b>Your rank:</b> not ranked yet (you hold no Diwali card)"
    return (head + "\n".join(lines) +
            f"\n━━━━━━━━━━━━━━━━━\n{your}\n<i>Diwali cards in total: {len(dw_ids)}</i>")


def _dw_top_kb(owner_id: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Refresh", callback_data=f"dwtop_refresh:{owner_id}"),
        InlineKeyboardButton(text="Close", callback_data=f"dwtop_close:{owner_id}", style=ButtonStyle.DANGER),
    ]])


@main_router.message(Command("topdiwali"))
async def top_diwali_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    caption = _dw_top_caption(uid_int)
    kb = _dw_top_kb(uid_int)
    try:
        await smart_reply_photo(message, photo=DW_TOP_IMAGE, caption=caption,
                                reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        # image could not be fetched by Telegram -> still show the list
        await smart_reply(message, caption, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("dwtop_"))
async def top_diwali_cb(cq: CallbackQuery):
    action, _, owner = cq.data[len("dwtop_"):].partition(":")
    if cq.from_user.id != int(owner or 0) and cq.from_user.id not in ADMIN_IDS:
        await cq.answer("This list belongs to someone else. Use /topdiwali.", show_alert=True)
        return
    if action == "close":
        try:
            await cq.message.delete()
        except Exception:
            pass
        await cq.answer()
        return
    caption = _dw_top_caption(int(owner))
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=caption, reply_markup=_dw_top_kb(int(owner)),
                                          parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(caption, reply_markup=_dw_top_kb(int(owner)),
                                       parse_mode=ParseMode.HTML)
        await cq.answer("Refreshed")
    except TelegramBadRequest:
        await cq.answer("Already up to date")


# ==========================================
# /topxmas — top 10 Christmas card holders
# ==========================================
XM_TOP_IMAGE = "https://i.postimg.cc/L5k85xnn/IMG-20261227-203905.jpg"


def _is_xmas_card(card: dict) -> bool:
    return card.get("event") == "christmas" or "🎄" in str(card.get("name", ""))


def _xm_top_caption(viewer_id: int = 0) -> str:
    db = load_db()
    xm_ids = {cid for cid, c in (db.get("global_cards", {}) or {}).items() if _is_xmas_card(c)}
    rows = []
    for uid, u in (db.get("users", {}) or {}).items():
        if not isinstance(u, dict):
            continue
        total = unique = 0
        for cid, cd in (u.get("cards", {}) or {}).items():
            if cid in xm_ids:
                amt = int((cd or {}).get("amount", 0) or 0)
                if amt > 0:
                    total += amt
                    unique += 1
        if total > 0:
            rows.append((total, unique, str(u.get("name") or "Unknown"), str(uid)))
    rows.sort(key=lambda r: (-r[0], -r[1], r[2].lower()))
    head = "<b>「 🎄 TOP 10 CHRISTMAS HOLDERS 」</b>\n━━━━━━━━━━━━━━━━━\n"
    if not rows:
        return head + "No one holds a Christmas card yet."
    lines = []
    for i, (total, unique, name, _uid) in enumerate(rows[:10], 1):
        lines.append(f"<b>{i}.</b> {_html_mod.escape(name)} — <b>{total}</b> cards ({unique} unique)")
    mine = next(((i, r) for i, r in enumerate(rows, 1) if r[3] == str(viewer_id)), None)
    if mine:
        your = f"<b>Your rank:</b> #{mine[0]} of {len(rows)} — <b>{mine[1][0]}</b> cards ({mine[1][1]} unique)"
    else:
        your = "<b>Your rank:</b> not ranked yet (you hold no Christmas card)"
    return (head + "\n".join(lines) +
            f"\n━━━━━━━━━━━━━━━━━\n{your}\n<i>Christmas cards in total: {len(xm_ids)}</i>")


_xm_top_file_id = None


async def _xm_top_photo():
    """Telegram often fails to fetch this host by URL, so the bot downloads it and uploads it itself."""
    if _xm_top_file_id:
        return _xm_top_file_id
    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=20)) as http:
        async with http.get(XM_TOP_IMAGE, headers={"User-Agent": "Mozilla/5.0"}) as resp:
            resp.raise_for_status()
            return BufferedInputFile(await resp.read(), filename="topxmas.jpg")


def _xm_top_kb(owner_id: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Refresh", callback_data=f"xmtop_refresh:{owner_id}"),
        InlineKeyboardButton(text="Close", callback_data=f"xmtop_close:{owner_id}", style=ButtonStyle.DANGER),
    ]])


@main_router.message(Command("topxmas"))
async def top_xmas_cmd(message: Message):
    global _xm_top_file_id
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    caption = _xm_top_caption(uid_int)
    kb = _xm_top_kb(uid_int)
    try:
        sent = await smart_reply_photo(message, photo=await _xm_top_photo(), caption=caption,
                                       reply_markup=kb, parse_mode=ParseMode.HTML)
        _xm_top_file_id = sent.photo[-1].file_id
    except Exception as e:
        # image could not be sent -> still show the list, and log why
        print(f"[topxmas] image failed: {e!r}")
        await smart_reply(message, caption, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("xmtop_"))
async def top_xmas_cb(cq: CallbackQuery):
    action, _, owner = cq.data[len("xmtop_"):].partition(":")
    if cq.from_user.id != int(owner or 0) and cq.from_user.id not in ADMIN_IDS:
        await cq.answer("This list belongs to someone else. Use /topxmas.", show_alert=True)
        return
    if action == "close":
        try:
            await cq.message.delete()
        except Exception:
            pass
        await cq.answer()
        return
    caption = _xm_top_caption(int(owner))
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=caption, reply_markup=_xm_top_kb(int(owner)),
                                          parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(caption, reply_markup=_xm_top_kb(int(owner)),
                                       parse_mode=ParseMode.HTML)
        await cq.answer("Refreshed")
    except TelegramBadRequest:
        await cq.answer("Already up to date")


# ==========================================
# /airdrop COMMAND — opens the mini app directly to the ad-reward section
# ==========================================
AIRDROP_APP_LINK = f"https://t.me/{BOT_USERNAME}/webdeck?startapp=airdrop"

@main_router.message(Command("airdrop"))
async def airdrop_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Open Airdrop", url=AIRDROP_APP_LINK, style="primary")]
    ])
    await smart_reply(
        message,
        "<b>「 DAILY AIRDROP ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n"
        "Watch a couple of quick ads for a free card drop!",
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )


@main_router.message(Command("adrop"))
async def adrop_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Open Airdrop", url="https://t.me/Animenx_bot/airdrop", style="primary")]
    ])
    await smart_reply(
        message,
        "<b>「 DAILY AIRDROP ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n"
        "Watch a couple of quick ads for a free card drop!",
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )


@main_router.message(Command("fad"))
async def fad_cmd(message: Message, command: CommandObject):
    """Admin only: /fad on | /fad off | /fad (status). 'on' lasts 24h, then reverts on its own."""
    print(f"[fad] /fad received from {message.from_user.id} args={command.args!r}")
    if message.from_user.id not in ADMIN_IDS:
        # Deliberately not silent (unlike other admin commands) so it's obvious
        # whether the handler is firing and which ID needs to be in ADMIN_IDS.
        await smart_reply(
            message,
            f"⛔ Admins only.\nYour ID: <code>{message.from_user.id}</code>",
            parse_mode=ParseMode.HTML,
        )
        return

    db = load_db()
    arg = (command.args or "").strip().lower()

    if arg == "on":
        db.setdefault("settings", {})["fad_expires_at"] = time.time() + FAD_DURATION_SECONDS
        save_db()
        await smart_reply(
            message,
            "✅ <b>Force Ads Divine: ON</b>\n"
            "Every airdrop ad reward will now be a <b>Divine ❄️</b> card.\n"
            f"📺 Ads required per card: <b>{FAD_ADS_PER_CYCLE}</b>\n"
            f"⏳ Auto-off in <b>{format_duration_seconds(FAD_DURATION_SECONDS)}</b>.",
            parse_mode=ParseMode.HTML,
        )
    elif arg == "off":
        db.setdefault("settings", {}).pop("fad_expires_at", None)
        save_db()
        await smart_reply(
            message,
            "🛑 <b>Force Ads Divine: OFF</b>\nAd rewards are back to normal odds.",
            parse_mode=ParseMode.HTML,
        )
    elif arg == "":
        left = _fad_seconds_left(db)
        if left > 0:
            text = f"✅ <b>Force Ads Divine is ON</b>\n⏳ Auto-off in <b>{format_duration_seconds(left)}</b>."
        else:
            text = "🛑 <b>Force Ads Divine is OFF</b>"
        await smart_reply(message, text, parse_mode=ParseMode.HTML)
    else:
        await smart_reply(message, "⚠️ <b>Usage:</b> <code>/fad on</code> | <code>/fad off</code>", parse_mode=ParseMode.HTML)


@main_router.message(Command("resetads"))
async def resetads_cmd(message: Message):
    """Admin only: resets today's ad progress for EVERY user so anyone who
    already watched (or already claimed) can watch the ads and claim again."""
    if message.from_user.id not in ADMIN_IDS:
        return

    db = load_db()
    today = _today_str()
    reset_count = 0
    for user_data in db.get("users", {}).values():
        progress = user_data.get("ad_progress")
        if not progress:
            continue
        # Only count users who actually had activity today
        if progress.get("date") == today and (progress.get("watched", 0) > 0 or progress.get("claimed")):
            reset_count += 1
        progress["date"] = today
        progress["watched"] = 0
        progress["claimed"] = False
    save_db()

    await smart_reply(
        message,
        "🔄 <b>Ads Reset</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"Today's ad progress was reset for <b>{reset_count}</b> user(s).\n"
        "<blockquote>They can watch the ads and claim their airdrop card again.</blockquote>",
        parse_mode=ParseMode.HTML,
    )


# NOTE: /dlog, /bug, and /adstats used to live here — they've moved to
# a_handlers.py so every admin command lives in one place.


# ==========================================
# DECK DISPLAY LAYER (/deck)
# ==========================================
_ZERO_WIDTH_CHARS = {
    "\u200b", "\u200c", "\u200d", "\u200e", "\u200f", "\ufeff",
    "\u2060", "\u2061", "\u2062", "\u2063", "\u2064",
}

def sanitize_display_name(name: str, max_len: int = 24) -> str:
    """Strips zero-width/invisible characters and Unicode combining marks."""
    if not name:
        return "User"
    cleaned = "".join(ch for ch in str(name) if ch not in _ZERO_WIDTH_CHARS)
    cleaned = "".join(ch for ch in cleaned if unicodedata.category(ch) not in ("Mn", "Mc", "Me"))
    cleaned = cleaned.strip()
    return cleaned[:max_len] if cleaned else "User"


# Telegram caption hard limit: 1024 characters, counted in UTF-16 code units,
# AFTER the HTML entities (<b>, <i>, <code>, <a>, ...) are parsed out — it's
# the visible text that's capped, not the raw markup source. A small safety
# margin is kept below the hard cap for pagination footers/edits appended later.
TELEGRAM_CAPTION_LIMIT = 1024
CAPTION_SAFE_LIMIT = 1000

_HTML_TAG_RE = re.compile(r"<[^>]+>")

def caption_visible_length(html_text: str) -> int:
    """Length Telegram will actually count against the caption limit.

    Two things a plain `len(text)` on the raw HTML string gets wrong here:
    1. It counts the HTML tags themselves (<b>, <a href="...">, ...), which
       Telegram strips before applying the limit — this makes captions look
       LONGER than they really are.
    2. Deck captions lean heavily on Mathematical Alphanumeric Symbols for
       styled headers (𝗖𝗔𝗥𝗗, 𝗗𝗘𝗖𝗞, 𝗔𝗻𝗶𝗺𝗲, 𝗣𝗮𝗴𝗲, ...). Those sit outside the
       Basic Multilingual Plane, so Telegram (which counts in UTF-16 code
       units) sees each one as 2 units, while Python's len() counts each as
       a single character — this makes captions look SHORTER than they
       really are. With enough of these in a caption, this alone can push
       the real length past 1024 while the naive count still looks safe.
    These two errors don't reliably cancel out, which is why a caption could
    intermittently fail to send/edit even when it looked short enough.
    """
    plain = _HTML_TAG_RE.sub("", html_text)
    return sum(2 if ord(ch) > 0xFFFF else 1 for ch in plain)


def _match_anime_name(query: str, names) -> "str | None":
    """Best owned-anime match for a typed query: exact > prefix > substring > close spelling."""
    norm = lambda t: re.sub(r"[^a-z0-9]+", " ", unicodedata.normalize("NFKD", t).lower()).strip()
    q = norm(query)
    if not q:
        return None
    by_norm = {}
    for n in names:
        by_norm.setdefault(norm(n), n)
    if q in by_norm:
        return by_norm[q]
    for test in (lambda k: k.startswith(q), lambda k: q in k):
        hits = sorted((k for k in by_norm if test(k)), key=len)
        if hits:
            return by_norm[hits[0]]
    close = difflib.get_close_matches(q, list(by_norm), n=1, cutoff=0.6)
    return by_norm[close[0]] if close else None


async def send_deck_page(message, db: dict, user_id: str, page=0, edit=False, mult=1, jump_anime=None):
    actual_key, user_data = get_user_from_db(db, user_id)
    if not user_data:
        ensure_user(user_id, "User", None)
        db = load_db()
        actual_key, user_data = get_user_from_db(db, user_id)

    cards     = user_data.get("cards", {}) if isinstance(user_data, dict) else {}
    items     = list(cards.items()) if isinstance(cards, dict) else []
    user_name = user_data.get("name", "User") if isinstance(user_data, dict) else "User"

    if not items:
        text = "<b>「 COLLECTION EMPTY ぁ 」</b>\n━━━━━━━━━━━━━━━━━\nYou haven't collected any cards yet!\nWait for a drop in the group."
        if edit and isinstance(message, CallbackQuery): await message.message.edit_text(text, parse_mode=ParseMode.HTML)
        else:
            target = message.message if isinstance(message, CallbackQuery) else message
            await smart_reply(target, text, parse_mode=ParseMode.HTML)
        return

    global_cards = db.get("global_cards", {}) if isinstance(db, dict) else {}
    enriched = []
    for cid, cdata in items:
        anime = global_cards.get(cid, {}).get("anime", "Unknown") if isinstance(global_cards, dict) else "Unknown"
        enriched.append((cid, cdata, anime))

    sort_pref = user_data.get("sort_pref", "default")
    if sort_pref == "rarity":   enriched.sort(key=lambda x: (x[2], RARITY_ORDER.get(format_rarity(x[1].get("rarity", "Common")), 99)))
    elif sort_pref == "name":   enriched.sort(key=lambda x: (x[2], x[1].get("name", "").lower()))
    elif sort_pref == "amount": enriched.sort(key=lambda x: (x[2], x[1].get("amount", 1)), reverse=True)
    else:                       enriched.sort(key=lambda x: x[2])

    if jump_anime:
        matched = _match_anime_name(jump_anime, {a for _, _, a in enriched})
        if not matched:
            safe_q = _html_esc(jump_anime)
            text = (f"<b>「 ANIME NOT FOUND 」</b>\n━━━━━━━━━━━━━━━━━\n"
                    f"You don't own any cards from <b>{safe_q}</b>.\n"
                    f"Use <code>/deck</code> to open your full deck.")
            target = message.message if isinstance(message, CallbackQuery) else message
            await smart_reply(target, text, parse_mode=ParseMode.HTML)
            return
        first_idx = next(i for i, (_, _, a) in enumerate(enriched) if a == matched)
        page = first_idx // DECK_PER_PAGE

    total_pages = max(1, math.ceil(len(enriched) / DECK_PER_PAGE))
    if page >= total_pages: page = total_pages - 1
    if page < 0:            page = 0

    start      = page * DECK_PER_PAGE
    end        = min(start + DECK_PER_PAGE, len(enriched))
    page_items = enriched[start:end]

    display_pic = None
    special_card_id = user_data.get("special_card")
    
    if special_card_id and special_card_id in cards:
        display_pic = global_cards.get(special_card_id, {}).get("file_id")
    elif enriched:
        display_pic = global_cards.get(enriched[0][0], {}).get("file_id")

    safe_name = sanitize_display_name(user_name)
    safe_name = safe_name.replace("<", "&lt;").replace(">", "&gt;")
    name_link = f'<a href="tg://user?id={user_id}">{safe_name}</a>'
    text = f"『 𝗖𝗔𝗥𝗗 𝗗𝗘𝗖𝗞 - {name_link} 』\n━━━━━━━━━━━━━━━━━\n\n"

    anime_owned_count = {}
    for _, _, a in enriched:
        anime_owned_count[a] = anime_owned_count.get(a, 0) + 1

    anime_total_count = {}
    for cdata in global_cards.values():
        a = cdata.get("anime", "Unknown")
        anime_total_count[a] = anime_total_count.get(a, 0) + 1

    current_anime = None
    for cid, cdata, anime in page_items:
        if anime != current_anime:
            if current_anime is not None: text += "\n﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌\n\n"
            obtained = anime_owned_count.get(anime, 0)
            total    = anime_total_count.get(anime, 0)
            text += f"𝗔𝗻𝗶𝗺𝗲  - <b>{anime} ↧</b>  ({obtained}/{total})\n﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌\n"
            current_anime = anime
            
        disp_rarity = format_rarity(cdata.get("rarity", "Common"))
        card_name = cdata.get("name", "Unknown")
        card_amt = cdata.get("amount", 1)
        if cid in user_data.get("star_purchases", []):
            card_name += " (🌟)"
        if str(cid) == str(user_data.get("first_card")):
            card_name += " (🥇)"
        
        if cid == special_card_id:
            text += f"✨ <b><i><code>{card_name}</code></i> - [{disp_rarity}]  ×{card_amt} </b>\n"
        else:
            text += f"✦ <b><i><code>{card_name}</code></i> - [{disp_rarity}]  ×{card_amt} </b>\n"

    if current_anime is not None: text += "\n﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌﹌\n"

    MAX_MULT  = min(25, max(2, total_pages // 3))
    show_fast = total_pages > 3
    mult      = max(1, min(mult, MAX_MULT)) if show_fast else 1

    has_prev  = page > 0
    has_next  = end < len(enriched)
    prev_page = max(0, page - mult)
    next_page = min(total_pages - 1, page + mult)

    prev_label = f"❮ {mult}x" if mult > 1 else "❮"
    next_label = f"x{mult} ❯" if mult > 1 else "❯"

    prev_btn = InlineKeyboardButton(
        text=prev_label,
        callback_data=f"deck_prev_{user_id}_{prev_page}_{mult}" if has_prev else "dedge_prev"
    )
    next_btn = InlineKeyboardButton(
        text=next_label,
        callback_data=f"deck_next_{user_id}_{next_page}_{mult}" if has_next else "dedge_next"
    )

    nav_buttons = [prev_btn]
    if show_fast:
        nav_buttons.append(InlineKeyboardButton(text="Fast ⏩", callback_data=f"deck_fast_{user_id}_{page}_{mult}"))
    nav_buttons.append(next_btn)

    keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=f"⌈ 𝗣𝗮𝗴𝗲 {page+1}/{total_pages} ⌋", callback_data=f"page_alert_{page+1}")],
        nav_buttons,
        [
            InlineKeyboardButton(text="Collection 🫧", switch_inline_query_current_chat=f"card_user.{user_id}"),
            InlineKeyboardButton(text="🌐 Web", url=WEBDECK_APP_LINK)
        ],
        [InlineKeyboardButton(text="🗑️", callback_data=f"deckdel_{user_id}", style="danger")]
    ])

    caption_too_long = caption_visible_length(text) > CAPTION_SAFE_LIMIT

    if display_pic and not caption_too_long:
        if edit and isinstance(message, CallbackQuery):
            try:
                await message.message.edit_media(InputMediaPhoto(media=display_pic, caption=text, parse_mode=ParseMode.HTML), reply_markup=keyboard)
            except Exception as e:
                print(f"[deck] edit_media failed, falling back to text: {e}")
                try:
                    await message.message.edit_text(text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
                except Exception as e2:
                    print(f"[deck] text fallback also failed: {e2}")
                    dlog.error(f"[deck] edit_media AND text fallback both failed for user {user_id}: {e2}", exc_info=True)
        else:
            target = message.message if isinstance(message, CallbackQuery) else message
            try:
                await smart_reply_photo(target, photo=display_pic, caption=text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
            except Exception as e:
                print(f"[deck] send photo with caption failed, falling back to text: {e}")
                dlog.error(f"[deck] send photo with caption failed for user {user_id}: {e}", exc_info=True)
                try:
                    await smart_reply(target, text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
                except Exception as e2:
                    print(f"[deck] text fallback also failed: {e2}")
                    dlog.error(f"[deck] send photo AND text fallback both failed for user {user_id}: {e2}", exc_info=True)
    else:
        if edit and isinstance(message, CallbackQuery):
            # The message being edited may currently be a photo (from a page that
            # had a display_pic and fit under CAPTION_SAFE_LIMIT). Telegram won't
            # let edit_text touch a media message's caption — only edit_caption or
            # edit_media can — so plain edit_text intermittently fails here whenever
            # the previous page rendered as a photo. Delete + resend as plain text
            # instead, so a too-long caption never gets stuck failing to edit.
            has_media = bool(getattr(message.message, "photo", None))
            if has_media:
                try:
                    await message.message.delete()
                except Exception as e:
                    print(f"[deck] delete before text resend failed: {e}")
                    dlog.error(f"[deck] delete before text resend failed for user {user_id}: {e}", exc_info=True)
                try:
                    await smart_reply(message.message, text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
                except Exception as e:
                    print(f"[deck] resend as text after delete failed: {e}")
                    dlog.error(f"[deck] resend as text after delete failed for user {user_id}: {e}", exc_info=True)
            else:
                try:
                    await message.message.edit_text(text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
                except Exception as e:
                    print(f"[deck] edit_text failed: {e}")
                    dlog.error(f"[deck] edit_text failed for user {user_id}: {e}", exc_info=True)
        else:
            target = message.message if isinstance(message, CallbackQuery) else message
            await smart_reply(target, text, reply_markup=keyboard, parse_mode=ParseMode.HTML)


@main_router.message(Command("deck"))
async def view_deck_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    try:
        member = await bot.get_chat_member(config.MAIN_GROUP_USERNAME, message.from_user.id)
        if member.status in [ChatMemberStatus.LEFT, ChatMemberStatus.KICKED]:
            raise Exception("Not member")
    except Exception as e:
        print(f"[deck_access] get_chat_member failed for {message.from_user.id}: {e}")
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="✦ Join Group", url=config.MAIN_GROUP_LINK)],
            [InlineKeyboardButton(text="↻ Try Again", callback_data="check_deck_access")]
        ])
        await smart_reply(message, 
            "⚠️「 𝗔𝗖𝗖𝗘𝗦𝗦 𝗗𝗘𝗡𝗜𝗘𝗗 ぁ 」\n\n"
            "🧿 𝗧𝗼 𝘃𝗶𝗲𝘄 𝘆𝗼𝘂𝗿 𝗱𝗲𝗰𝗸, "
            "𝘆𝗼𝘂 𝗺𝘂𝘀𝘁 𝗷𝗼𝗶𝗻 𝗼𝘂𝗿 𝗠𝗮𝗶𝗻 𝗚𝗿𝗼𝘂𝗽.",
            reply_markup=kb,
            parse_mode=ParseMode.HTML
        )
        return

    user_id = str(message.from_user.id)
    db      = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    anime_query = (command.args or "").strip()   # /deck -> normal | /deck <anime> -> jump to that anime's page
    await send_deck_page(message, db, user_id, page=0, edit=False, jump_anime=anime_query or None)


@main_router.callback_query(F.data == "check_deck_access")
async def check_deck_access_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    try:
        member = await bot.get_chat_member(config.MAIN_GROUP_USERNAME, cq.from_user.id)
        if member.status in [ChatMemberStatus.LEFT, ChatMemberStatus.KICKED]:
            await cq.answer("You haven't joined the group yet!", show_alert=True)
            return
    except Exception as e:
        print(f"[deck_access] get_chat_member failed for {cq.from_user.id}: {e}")
        await cq.answer("You haven't joined the group yet!", show_alert=True)
        return

    await cq.message.delete()
    user_id = str(cq.from_user.id)
    db = ensure_user(user_id, cq.from_user.first_name, cq.from_user.username)
    await send_deck_page(cq, db, user_id, page=0, edit=False)
    await cq.answer("✅ Access Granted!")


@main_router.callback_query(F.data.startswith("deck_"))
async def deck_nav_cb(callback_query: CallbackQuery):
    uid_int = callback_query.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await callback_query.answer("🔇 You are currently restricted.", show_alert=True)
        return

    parts                = callback_query.data.split("_")
    direction, owner_id, page_str = parts[1], parts[2], parts[3]
    mult = int(parts[4]) if len(parts) > 4 else 1

    if str(callback_query.from_user.id) != owner_id:
        await callback_query.answer("Not your deck!", show_alert=True)
        return

    db = load_db()

    if direction == "fast":
        cards_count = len(db["users"].get(owner_id, {}).get("cards", {}))
        total_pages = max(1, math.ceil(cards_count / DECK_PER_PAGE))
        max_mult    = min(25, max(2, total_pages // 3))

        if mult >= max_mult:
            new_mult = 1
        else:
            new_mult = mult * 2 if mult >= 1 else 2
        await send_deck_page(callback_query, db, owner_id, int(page_str), edit=True, mult=new_mult)
        await callback_query.answer(f"Speed changed to {new_mult}x", show_alert=True)
        return

    await send_deck_page(callback_query, db, owner_id, int(page_str), edit=True, mult=mult)
    await callback_query.answer()


@main_router.callback_query(F.data.in_({"dedge_prev", "dedge_next"}))
async def deck_edge_cb(callback_query: CallbackQuery):
    await callback_query.answer("No more pages.", show_alert=False)


@main_router.callback_query(F.data.startswith("deckdel_"))
async def deck_delete_cb(callback_query: CallbackQuery):
    uid_int = callback_query.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await callback_query.answer("🔇 You are currently restricted.", show_alert=True)
        return

    owner_id = callback_query.data.split("deckdel_", 1)[1]
    if str(uid_int) != owner_id:
        await callback_query.answer("Only the deck owner can delete this.", show_alert=True)
        return

    try:
        await callback_query.message.delete()
    except Exception:
        pass
    await callback_query.answer()


@main_router.callback_query(F.data.startswith("page_alert_"))
async def page_indicator_alert(callback_query: CallbackQuery):
    page_num = callback_query.data.split("_")[2]
    await callback_query.answer(f"ℹ️ You are currently on page {page_num}.", show_alert=True)


@main_router.callback_query(F.data == "noop")
async def noop_cb(callback_query: CallbackQuery):
    await callback_query.answer()

# ==========================================
# /special (Spoiler + Confirmation)
# ==========================================
@main_router.message(Command("special"))
async def set_special_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    user_id = str(message.from_user.id)
    name    = message.from_user.first_name
    db      = ensure_user(user_id, name, message.from_user.username)

    if not command.args:
        await smart_reply(message, "⚠️ <b>Usage:</b> <code>/special &lt;card name&gt;</code>", parse_mode=ParseMode.HTML)
        return

    query    = command.args.lower().strip()
    my_cards = db["users"][user_id].get("cards", {})

    if not my_cards:
        await smart_reply(message, "You don't own any cards yet!", parse_mode=ParseMode.HTML)
        return

    best_match = None
    best_ratio = 0.0

    for cid, cdata in my_cards.items():
        name_lower = cdata.get("name", "").lower()
        if query == name_lower:
            best_match = (cid, cdata)
            break
        if query in name_lower:
            ratio = 0.8 + (len(query) / len(name_lower)) * 0.1
            if ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)
        else:
            ratio = difflib.SequenceMatcher(None, query, name_lower).ratio()
            if ratio > 0.6 and ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)

    if not best_match:
        await smart_reply(message, f"You do not own a card matching <b>{command.args}</b>.", parse_mode=ParseMode.HTML)
        return

    matched_cid, matched_data = best_match
    global_data    = db["global_cards"].get(matched_cid, {})
    display_rarity = format_rarity(matched_data.get("rarity", "Common"))

    caption = (
        f"<b>「 SET SPECIAL CARD ぁ 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"⤿ Are you sure you want to set <b>{matched_data.get('name', 'Card')}「 {display_rarity}」</b> this as your <b>Special Card?</b>"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="✅ Yes, Set Special", callback_data=f"setsp_{user_id}_{matched_cid}")],
        [InlineKeyboardButton(text="Cancel", callback_data=f"cancel_action_{user_id}")]
    ])
    await smart_reply_photo(message, 
        photo=global_data.get("file_id"), caption=caption,
        reply_markup=kb, parse_mode=ParseMode.HTML, has_spoiler=True
    )


@main_router.callback_query(F.data.startswith("setsp_"))
async def confirm_special_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return

    parts   = cq.data.split("_", 2)
    owner_id = parts[1]
    card_id = parts[2]
    user_id = str(cq.from_user.id)

    if user_id != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    db = load_db()
    actual_key, user_data = get_user_from_db(db, user_id)

    if not user_data or card_id not in user_data.get("cards", {}):
        await cq.answer("You don't own this card anymore!", show_alert=True)
        return

    user_data["special_card"] = card_id
    save_db()

    cdata          = user_data["cards"][card_id]
    display_rarity = format_rarity(cdata.get("rarity", "Common"))
    caption = (
        "<b>「 SPECIAL CARD SET ぁ 」\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"Character : </b>{cdata.get('name', 'Card')}\n"
        f"<b>Rarity :</b> {display_rarity}\n\n"
        "<blockquote><b>✨ Pinned to the top of your deck!</b></blockquote>"
    )
    await cq.message.edit_caption(caption=caption, parse_mode=ParseMode.HTML, reply_markup=None)
    await cq.answer("✅ Special card updated!")


# ==========================================
# /flex SHOWCASE COMMAND
# ==========================================
FLEX_MAX_MATCHES = 4


def _flex_find_matches(my_cards: dict, query: str, limit: int = FLEX_MAX_MATCHES):
    """Returns (matches, exact): up to `limit` owned card ids, best fuzzy score first.
    exact=True when the query equals a card name exactly (matches then has 1 entry)."""
    scored = []
    for cid, cdata in my_cards.items():
        if cdata.get("amount", 0) <= 0: continue
        name_lower = cdata.get("name", "").lower()
        if query == name_lower:
            return [cid], True
        if query in name_lower:
            score = 0.8 + (len(query) / len(name_lower)) * 0.1
        else:
            score = difflib.SequenceMatcher(None, query, name_lower).ratio()
            if score <= 0.6: continue
        scored.append((score, cid))
    scored.sort(key=lambda x: x[0], reverse=True)
    return [cid for _, cid in scored[:limit]], False


async def _send_flex_card(message: Message, db: dict, user_id: str, first_name: str, matched_cid: str):
    """Sends the flex card. `message` is the message to reply to."""
    matched_data   = db["users"][user_id]["cards"][matched_cid]
    global_data    = db["global_cards"].get(matched_cid, {})
    display_rarity = format_rarity(matched_data.get("rarity", "Common"))

    safe_name = str(first_name).replace("<", "&lt;").replace(">", "&gt;")
    mention = f'<a href="tg://user?id={user_id}">{safe_name}</a>'

    flex_name = matched_data.get('name', 'Card')
    if matched_cid in db["users"][user_id].get("star_purchases", []):
        flex_name += " (🌟)"

    caption = (
        f"<i><b>Ooooh! Check out {mention}'s card!</b></i>\n\n"
        f"<b>⦿ <i>Character </i>» {flex_name} ⟪ {global_data.get('anime', 'Unknown')} ⟫ \n"
        f"⦾ <i>Rarity </i>» {display_rarity}\n"
        f"⬤ <i>Owned</i>  » x{matched_data.get('amount', 1)}</b>"
        f"{halloween_flex_line(global_data)}"
    )

    try:
        await message.reply_photo(
            photo=global_data.get("file_id"),
            caption=caption,
            parse_mode=ParseMode.HTML
        )
    except Exception:
        await message.reply(caption, parse_mode=ParseMode.HTML)


@main_router.message(Command("flex"))
async def flex_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    user_id = str(uid_int)
    db      = ensure_user(user_id, message.from_user.first_name, message.from_user.username)

    if not command.args:
        await message.reply("⚠️ <b>Usage:</b> <code>/flex &lt;card name&gt;</code>", parse_mode=ParseMode.HTML)
        return

    query    = command.args.lower().strip()
    my_cards = db["users"][user_id].get("cards", {})

    if not my_cards:
        await message.reply("You don't own any cards to flex!", parse_mode=ParseMode.HTML)
        return

    matches, exact = _flex_find_matches(my_cards, query)

    if not matches:
        await message.reply(f"You do not own a card matching <b>{command.args}</b>.", parse_mode=ParseMode.HTML)
        return

    # Exact name match (or a single candidate): flex straight away, no picker.
    if exact or len(matches) == 1:
        await _send_flex_card(message, db, user_id, message.from_user.first_name, matches[0])
        return

    # Several fuzzy matches: let the user choose.
    lines, buttons = ["<b>Multiple cards found</b>\n"], []
    for i, cid in enumerate(matches, start=1):
        cd = my_cards[cid]
        lines.append(f"{i}) <b>{_html_esc(cd.get('name', 'Card'))}</b> — {format_rarity(cd.get('rarity', 'Common'))}")
        buttons.append(InlineKeyboardButton(text=str(i), callback_data=f"flexpick_{user_id}_{cid}"))

    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]  # 1 2 / 3 4
    await message.reply(
        "\n".join(lines),
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
        parse_mode=ParseMode.HTML
    )


@main_router.callback_query(F.data.startswith("flexpick_"))
async def flex_pick_cb(cq: CallbackQuery):
    _, owner_id, cid = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner_id:
        await cq.answer("This isn't your menu.", show_alert=True)
        return

    db = ensure_user(owner_id, cq.from_user.first_name, cq.from_user.username)
    cdata = db["users"][owner_id].get("cards", {}).get(cid)
    if not cdata or cdata.get("amount", 0) <= 0:
        await cq.answer("You no longer own this card.", show_alert=True)
        return

    await cq.answer()
    # Reply to the user's original /flex message if it still exists, else to the picker.
    target = cq.message.reply_to_message or cq.message
    await _send_flex_card(target, db, owner_id, cq.from_user.first_name, cid)
    try:
        await cq.message.delete()
    except Exception:
        pass


# ==========================================
# CARD BURNING RECYCLING SYSTEM (/burn)
# ==========================================
@main_router.message(Command("burn"))
async def burn_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)

    if not command.args:
        await smart_reply(message, "⚠️ <b>Usage:</b> <code>/burn &lt;card name&gt;</code>\nExample: <code>/burn naruto</code>", parse_mode=ParseMode.HTML)
        return

    query    = command.args.lower().strip()
    my_cards = db["users"][user_id].get("cards", {})

    if not my_cards:
        await smart_reply(message, "You do not own any cards to burn.", parse_mode=ParseMode.HTML)
        return

    best_match = None
    best_ratio = 0.0

    for cid, cdata in my_cards.items():
        if cdata.get("amount", 0) <= 0: continue
        name_lower = cdata.get("name", "").lower()
        if query == name_lower:
            best_match = (cid, cdata)
            break
        if query in name_lower:
            ratio = 0.8 + (len(query) / len(name_lower)) * 0.1
            if ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)
        else:
            ratio = difflib.SequenceMatcher(None, query, name_lower).ratio()
            if ratio > 0.6 and ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)

    if not best_match:
        await smart_reply(message, f"You do not own any cards matching <b>{command.args}</b>.", parse_mode=ParseMode.HTML)
        return

    matched_cid, matched_data = best_match
    if matched_cid in db["users"][user_id].get("star_purchases", []):
        await smart_reply(message, "🌟 <b>Star cards cannot be burned.</b>", parse_mode=ParseMode.HTML)
        return
    if is_first_card_bound(db["users"][user_id], matched_cid):
        await smart_reply(message, FIRST_CARD_MSG, parse_mode=ParseMode.HTML)
        return

    global_data       = db["global_cards"].get(matched_cid, {})
    rarity_normalized = format_rarity(matched_data.get("rarity", "Common"))

    burn_error = check_burn_allowed(db["users"][user_id], rarity_normalized)
    if burn_error:
        await smart_reply(message, f"🚫 <b>{burn_error}</b>", parse_mode=ParseMode.HTML)
        return

    burn_payout = get_burn_payout(rarity_normalized)

    caption = (
        f"<b>「 🔥 BURN CONFIRMATION 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"⚠️ <b>WARNING:</b> This card will be permanently destroyed!\n\n"
        f"👤 Character ➜ <b>{matched_data.get('name', 'Card')}</b>\n"
        f"🌟 Rarity    ➜ <b>{rarity_normalized}</b>\n"
        f"💠 Returns   ➜ <b>+{burn_payout} Shards</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"<i>Are you sure you want to proceed? This action is irreversible.</i>"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🔥 Confirm Destruction", callback_data=f"cfburn_{user_id}_{matched_cid}")],
        [InlineKeyboardButton(text="Cancel", callback_data=f"cancel_action_{user_id}")]
    ])
    await smart_reply_photo(message, photo=global_data.get("file_id"), caption=caption, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("cfburn_"))
async def confirm_burn_cb(cq: CallbackQuery):
    parts = cq.data.split("_", 2)
    uid   = parts[1]
    card_id = parts[2]

    if str(cq.from_user.id) != uid:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    if _check_action_cooldown(f"burn_{uid}"):
        await cq.answer("⏳ Please wait a moment before burning again.", show_alert=True)
        return

    db = load_db()
    actual_key, user_data = get_user_from_db(db, uid)

    if not user_data or card_id not in user_data.get("cards", {}) or user_data["cards"][card_id].get("amount", 0) <= 0:
        await cq.answer("You don't own this card anymore!", show_alert=True)
        return

    if card_id in user_data.get("star_purchases", []):
        await cq.answer("🌟 Star cards cannot be burned.", show_alert=True)
        return
    if is_first_card_bound(user_data, card_id):
        await cq.answer("🔒 Your First Card can't be burned.", show_alert=True)
        return

    my_cards = user_data["cards"]
    card_data = my_cards[card_id]
    rarity_normalized = format_rarity(card_data.get("rarity", "Common"))

    burn_error = check_burn_allowed(user_data, rarity_normalized)
    if burn_error:
        await cq.answer(f"🚫 {burn_error}", show_alert=True)
        return

    burn_payout = get_burn_payout(rarity_normalized)
    record_burn(user_data, rarity_normalized)

    my_cards[card_id]["amount"] -= 1
    if my_cards[card_id]["amount"] <= 0:
        del my_cards[card_id]
        if user_data.get("special_card") == card_id:
            user_data["special_card"] = None

    user_data["nexus_shards"] = user_data.get("nexus_shards", 0) + burn_payout

    log_action(db, str(actual_key), {
        "type": "burn", "card_name": card_data.get("name", "Card"), "rarity": rarity_normalized,
        "shards_earned": burn_payout,
        "chat_id": cq.message.chat.id, "chat_title": cq.message.chat.title or "Private DM",
    })
    save_db()

    caption = (
        f"<b>「 🔥 CARD INCINERATED 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"Card: <b>{card_data.get('name', 'Card')}</b> [{rarity_normalized}]\n"
        f"Action: Destroyed and recycled.\n\n"
        f"💰 Earned: <b>+{burn_payout} Nexus Shards</b> 💠"
    )
    await cq.message.edit_caption(caption=caption, parse_mode=ParseMode.HTML, reply_markup=None)
    await cq.answer("🔥 Card burned successfully!")
