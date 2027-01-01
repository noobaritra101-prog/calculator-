import re
import math
import html as _html
import time
import uuid
import random
import asyncio
import aiohttp
import difflib
import unicodedata
from datetime import datetime, timezone, timedelta
from aiogram import F
from aiogram.types import (
    Message, CallbackQuery, InlineQuery,
    InlineKeyboardMarkup, InlineKeyboardButton,
    CopyTextButton, WebAppInfo,
    InlineQueryResultPhoto, InlineQueryResultCachedPhoto, InlineQueryResultArticle,
    InputTextMessageContent, BufferedInputFile, InputMediaPhoto, ReactionTypeEmoji,
    FSInputFile
)
from aiogram.filters import Command, CommandObject
from aiogram.enums import ParseMode, ChatType, ChatMemberStatus, ButtonStyle
from aiogram.exceptions import TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest

import config
from config import (
    bot, main_router, ADMIN_IDS, DECK_PER_PAGE, CARDS_PER_PAGE, BROWSE_PER_PAGE,
    group_counters, active_drops, bot_start_time, spoiler_cache, RARITIES,
    RARITY_ORDER, RARITY_SAFE, SAFE_RARITY, format_rarity, load_db, save_db,
    ensure_user, ensure_group, get_mention, is_ghost_banned, is_shadow_banned,
    format_wait_mmss, QUERY_GROUP_ID, get_query_daily_tracker, halloween_flex_line,
    add_bonus, get_bonus, NEW_PLAYER_DAYS, WELCOME_GIFT_DAYS, WELCOME_GIFT_SHARDS, FIRST_CARD_MSG,
    account_age_days, is_new_player, can_claim_welcome_gift, is_first_card_bound,
    active_shard_drops, SHARD_DROP_CHANCE, SHARD_DROP_REWARD, SHARD_DROP_SLOTS,
    SHARD_DROP_MIN_MESSAGES, SHARD_DROP_EXPIRE_SECS
)
from vlog import log_action

# Top-level import (not deferred) so its @main_router commands
# (/ab, /rb, /lbanner, /set_default, /mybanners) register as soon as
# banners.py loads at startup — not only after the first /profile call.
import banners

# In-memory mining tracking dictionary to prevent spam farming
user_mine_cooldowns = {}

# Per-user cooldown dict for burn/gift to prevent rapid double-executions
_action_cooldowns: dict[str, float] = {}
ACTION_COOLDOWN_SECS = 8

# /roll and /throw result delay in seconds (0 = instant).
THROW_RESULT_DELAY = 0
ROLL_RESULT_DELAY  = 0

# # Gifting limit configuration
DAILY_GIFT_SEND_LIMIT = 4     # Maximum cards a user can send per day
DAILY_GIFT_RECEIVE_LIMIT = 4  # Maximum cards a user can receive per day

# Shards transfer cooldown tracking
_sgive_cooldowns: dict[str, float] = {}
SGIVE_COOLDOWN_SECS = 60    # seconds between transfers for regular users (1 min)
SGIVE_MIN_AMOUNT    = 1     # minimum shards per transfer
SGIVE_MAX_AMOUNT    = 30000 # maximum shards per transfer

# ==========================================
# /qry SUPPORT-TICKET SYSTEM CONFIGURATION
# ==========================================
_query_cooldowns: dict[str, float] = {}
QUERY_COOLDOWN_SECS = 90     # seconds between submissions for regular users
QUERY_DAILY_LIMIT   = 5      # max queries a user can submit per day
QUERY_MAX_PENDING   = 3      # max unanswered queries a user can have open at once
QUERY_MIN_LEN       = 5      # minimum characters in a query
QUERY_MAX_LEN       = 800    # maximum characters in a query

# ==========================================
# /trade STATE & CONFIGURATION
# ==========================================
# In-memory pending trade offers: trade_id -> offer details.
# Not persisted to disk — a restart simply drops any offers still in flight,
# which is fine since nothing has moved between inventories yet at that point.
active_trades: dict[str, dict] = {}
TRADE_EXPIRY_SECS  = 300   # Unanswered offers auto-expire after 5 minutes
TRADE_COOLDOWN_SECS = 60   # 1 minute cooldown between trade offers (per initiator)
_trade_cooldowns: dict[str, float] = {}

# Basic 🃏 <-> Basic/Elite, Elite ⚓ <-> Basic/Elite, Divine ❄️ <-> Divine only
def _trade_rarities_compatible(rarity_a: str, rarity_b: str) -> bool:
    if rarity_a == "Divine ❄️" or rarity_b == "Divine ❄️":
        return rarity_a == "Divine ❄️" and rarity_b == "Divine ❄️"
    return True


def _check_action_cooldown(uid: str) -> bool:
    """Returns True if user is on cooldown (should block), False if allowed."""
    now = time.time()
    last = _action_cooldowns.get(uid, 0)
    if now - last < ACTION_COOLDOWN_SECS:
        return True
    _action_cooldowns[uid] = now
    return False


# ==========================================
# CHAT-AWARE RESPONSE HELPERS
# In groups: reply (quoted) to the user's command.
# In DMs: plain answer, no quote banner.
# ==========================================
async def smart_reply(message: Message, *args, **kwargs):
    if message.chat.type == ChatType.PRIVATE:
        return await message.answer(*args, **kwargs)
    return await message.reply(*args, **kwargs)


async def smart_reply_photo(message: Message, *args, **kwargs):
    if message.chat.type == ChatType.PRIVATE:
        return await message.answer_photo(*args, **kwargs)
    return await message.reply_photo(*args, **kwargs)


def _ratio_if(a: str, b: str, th: float) -> float:
    """Exactly difflib's SequenceMatcher(None, a, b).ratio() when that is >= th, else 0.0.
    Cheap length / letter-count upper bounds reject most non-matches before the slow
    full comparison, so scanning a big card list stops costing seconds of CPU."""
    la, lb = len(a), len(b)
    if la + lb == 0:
        return 1.0 if th <= 1.0 else 0.0
    if 2.0 * min(la, lb) / (la + lb) < th:
        return 0.0
    sm = difflib.SequenceMatcher(None, a, b)
    if sm.quick_ratio() < th:
        return 0.0
    r = sm.ratio()
    return r if r >= th else 0.0


DAILY_BASE_REWARD  = 150
DAILY_BIO_BONUS    = 150

WEEKLY_BASE_REWARD = 500
WEEKLY_BIO_BONUS   = 300

_bot_username_cache: str = ""

async def _bot_tag() -> str:
    """'@username' of this bot (cached)."""
    global _bot_username_cache
    if not _bot_username_cache:
        _bot_username_cache = (await bot.me()).username or ""
    return f"@{_bot_username_cache}"


async def check_bio(user_id: int):
    """Returns (found, error). `error` is None when the bio was read fine,
    otherwise a short reason string (found is then False)."""
    try:
        name = (await _bot_tag()).lstrip("@").lower()
        chat = await bot.get_chat(user_id)
        bio  = (getattr(chat, "bio", None) or "").lower()
        # Accepts "@Name", "t.me/Name", or plain "Name" — but not "@Name_2" / "@MyName".
        found = re.search(rf"(?<![a-z0-9_]){re.escape(name)}(?![a-z0-9_])", bio) is not None
        return found, None
    except Exception as e:
        print(f"[check_bio] failed for {user_id}: {e!r}")
        return False, type(e).__name__


async def has_bot_in_bio(user_id: int) -> bool:
    return (await check_bio(user_id))[0]

# ==========================================
# ANTI-CHEAT REFERRAL CONVERSION ENGINE
# ==========================================
async def check_and_reward_referral(user_id: str, db: dict):
    user_data = db["users"].get(user_id)
    if not user_data: return

    referrer_id = user_data.get("referred_by")
    if not referrer_id or user_data.get("referral_rewarded", False):
        return

    total_cards = sum(c.get("amount", 0) for c in user_data.get("cards", {}).values())
    if total_cards < 1:
        return

    # Mark as rewarded immediately to prevent double-payout
    user_data["referral_rewarded"] = True
    ensure_user(referrer_id, "User")

    db["users"][referrer_id]["nexus_shards"] = db["users"][referrer_id].get("nexus_shards", 0) + 100
    db["users"][user_id]["nexus_shards"]     = db["users"][user_id].get("nexus_shards", 0) + 50

    referrals = db["users"][referrer_id].setdefault("referrals", [])
    if user_id not in referrals:
        referrals.append(user_id)

    ref_count     = len(referrals)
    milestone_msg = ""

    def _give_card(rarity_filter):
        locked_animes = db.get("settings", {}).get("locked_animes", [])
        locked_animes_lower = [a.lower().strip() for a in locked_animes]

        pool = {k: v for k, v in db["global_cards"].items() 
                if format_rarity(v["rarity"]) == rarity_filter
                and v["anime"].lower().strip() not in locked_animes_lower}
                
        if pool:
            cid, cdata = random.choice(list(pool.items()))
            db["users"][referrer_id].setdefault("cards", {}).setdefault(
                cid, {"name": cdata["name"], "rarity": cdata["rarity"], "amount": 0}
            )["amount"] += 1
            return cdata
        return None

    if ref_count == 5:
        db["users"][referrer_id]["nexus_shards"] += 200
        card = _give_card("Basic 🃏")
        if card:
            milestone_msg = f"\n🎉 <b>5 Referrals Milestone!</b>\n🎁 Earned: 1x Basic card (<b>{card['name']}</b>) &amp; <b>+200 Shards</b>!"
    elif ref_count == 10:
        db["users"][referrer_id]["nexus_shards"] += 500
        card = _give_card("Elite ⚓")
        if card:
            milestone_msg = f"\n🎉 <b>10 Referrals Milestone!</b>\n🎁 Earned: 1x Elite card (<b>{card['name']}</b>) &amp; <b>+500 Shards</b>!"
    elif ref_count == 20:
        db["users"][referrer_id]["nexus_shards"] += 1500
        card = _give_card("Divine ❄️")
        if card:
            milestone_msg = f"\n🎉 <b>20 Referrals Milestone!</b>\n🎁 Earned: 1x Divine card (<b>{card['name']}</b>) &amp; <b>+1,500 Shards</b>!"
    elif ref_count > 20 and (ref_count - 20) % 20 == 0:
        db["users"][referrer_id]["nexus_shards"] += 2000
        card = _give_card("Divine ❄️")
        if card:
            milestone_msg = f"\n🎉 <b>+{ref_count} Referrals Milestone Loop!</b>\n🎁 Earned: 1x Divine card (<b>{card['name']}</b>) &amp; <b>+2,000 Shards</b>!"

    save_db()

    try:
        referred_name    = db["users"][user_id].get("name", "User")
        referred_mention = get_mention(user_id, referred_name)
        referrer_alert = (
            f"<b>「 👥 REFERRAL CONVERTED! 」</b>\n"
            f"━━━━━━━━━━━━━━━━━\n"
            f"👤 {referred_mention} seized their first card and became active!\n"
            f"🎁 Awarded: <b>+100 Shards</b>\n"
            f"📊 Successful Referrals: <b>{ref_count}</b>"
            f"{milestone_msg}"
        )
        await bot.send_message(chat_id=int(referrer_id), text=referrer_alert, parse_mode=ParseMode.HTML)
    except Exception:
        pass

    try:
        await bot.send_message(
            chat_id=int(user_id),
            text="<b>「 🎉 REFERRAL BONUS ACTIVATED! 」</b>\n━━━━━━━━━━━━━━━━━\n"
                 "You claimed your first card! Your referral link is now active.\n"
                 "🎁 Awarded: <b>+50 welcome Shards!</b>",
            parse_mode=ParseMode.HTML
        )
    except Exception:
        pass


# ==========================================
# DM-ONLY GUARD (/daily /weekly /roll /throw /referral)
# ==========================================
_dm_only_last: dict[str, float] = {}
DM_ONLY_NOTICE_COOLDOWN = 30   # seconds; stops the bot itself spamming a group

async def _dm_only(message: Message) -> bool:
    """Returns True when the command was used outside a DM (and handles the reply),
    so the caller should just `return`. Returns False in a DM."""
    if message.chat.type == ChatType.PRIVATE:
        return False
    uid = str(message.from_user.id)
    now = time.time()
    if now - _dm_only_last.get(uid, 0) < DM_ONLY_NOTICE_COOLDOWN:
        return True          # silently ignore repeats
    _dm_only_last[uid] = now
    try:
        bot_info = await bot.me()
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="Come here", url=f"https://t.me/{bot_info.username}")]
        ])
        await message.reply(
            "🔒 This command can only be used in the bot's DM.",
            parse_mode=ParseMode.HTML,
            reply_markup=kb
        )
    except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
        pass
    return True


# ==========================================
# DAILY REWARDS CLAIM SYSTEM (/daily)
# ==========================================
_daily_locks: dict[str, asyncio.Lock] = {}

@main_router.message(Command("daily"))
async def daily_reward_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if await _dm_only(message): return

    user_id = str(uid_int)

    # Serialize per-user so rapid-fire /daily spam can't slip multiple claims through.
    lock = _daily_locks.setdefault(user_id, asyncio.Lock())
    if lock.locked():
        return
    async with lock:
        db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
        user = db["users"][user_id]

        now_dt     = datetime.now(timezone.utc)
        today_date = now_dt.date()
        last_claim = user.get("last_daily", 0)
        last_date  = datetime.fromtimestamp(last_claim, tz=timezone.utc).date() if last_claim else None

        if last_date == today_date:
            tomorrow_midnight = datetime.combine(today_date, datetime.min.time(), tzinfo=timezone.utc) + timedelta(days=1)
            rem  = int((tomorrow_midnight - now_dt).total_seconds())
            h, r = divmod(rem, 3600)
            m, _ = divmod(r, 60)
            await message.reply(f"⏳ <b>Daily already claimed!</b>\nResets at midnight UTC — return in <b>{h}h {m}m</b>.", parse_mode=ParseMode.HTML)
            return

        # Base reward is paid and saved BEFORE the bio check (it awaits Telegram),
        # so a restart / spam mid-await can never double-claim.
        claim_ts = int(now_dt.timestamp())
        user["last_daily"]    = claim_ts
        user["nexus_shards"]  = user.get("nexus_shards", 0) + DAILY_BASE_REWARD
        user["daily_bio_for"] = 0
        save_db()

        # Bio bonus is paid at most once per claim.
        bio_bonus = await has_bot_in_bio(uid_int)
        if bio_bonus:
            user["nexus_shards"] += DAILY_BIO_BONUS
            user["daily_bio_for"] = claim_ts
            save_db()

        await message.reply(
            await _daily_text(bio_bonus),
            parse_mode=ParseMode.HTML,
            reply_markup=_bio_kb("daily", user_id, bio_bonus),
        )


async def _daily_text(bio_bonus: bool) -> str:
    bonus = DAILY_BIO_BONUS if bio_bonus else 0
    msg = (
        "<b>「 💠 DAILY SHARDS CLAIMED ぁ 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"٠࣪⭑ Daily Reward  <b>+{DAILY_BASE_REWARD} Shards</b>\n"
    )
    if bio_bonus:
        msg += f"⟡ ݁₊ . Bio Bonus  <b>+{bonus} Shards</b> (Bot username verified!)\n"
    else:
        tag = await _bot_tag()
        msg += (f"💡 <i>Add <code>{tag}</code> to your Bio, then tap "
                f"<b>Check Again</b> for +{DAILY_BIO_BONUS} Shards!</i>\n")
    msg += f"━━━━━━━━━━━━━━━━━\n── Total Claimed <b>+{DAILY_BASE_REWARD + bonus} Shards 💠</b>"
    return msg


# ==========================================
# WEEKLY REWARDS CLAIM SYSTEM (/weekly)
# ==========================================
_weekly_locks: dict[str, asyncio.Lock] = {}

def _weekly_caption(card_data: dict, bio_bonus: bool, balance: int, tag: str) -> str:
    display_rarity = format_rarity(card_data["rarity"])
    bonus_line = f" +{WEEKLY_BIO_BONUS} Shards" if bio_bonus else " "
    msg = (
        "<b>「 💠 WEEKLY CLAIM REWARDS ぁ 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"<b>Card :</b> {card_data['name']}<b>〔{display_rarity}〕</b>\n"
        f"<b>Anime : </b> {card_data.get('anime', 'Unknown')}\n"
        f"<b>Base Shards : </b> +{WEEKLY_BASE_REWARD} Shards 💠[<b>Bio Bonus:</b>{bonus_line}]\n"
    )
    if not bio_bonus:
        msg += f"<b>Note : </b> Add <code>{tag}</code> to your Bio, then tap <b>Check Again</b> for +{WEEKLY_BIO_BONUS} Shards.\n"
    msg += (
        "━━━━━━━━━━━━━━━━━\n"
        f"<blockquote><b>Total Balance </b>: {balance} Shards 💠</blockquote>"
    )
    return msg


@main_router.message(Command("weekly"))
async def weekly_reward_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if await _dm_only(message): return

    user_id = str(uid_int)

    lock = _weekly_locks.setdefault(user_id, asyncio.Lock())
    if lock.locked():
        return
    async with lock:
        db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)

        now        = int(time.time())
        last_claim = db["users"][user_id].get("last_weekly", 0)
        cooldown   = 7 * 24 * 3600

        if now - last_claim < cooldown:
            rem  = cooldown - (now - last_claim)
            d, r = divmod(rem, 86400)
            h, r = divmod(r, 3600)
            m, _ = divmod(r, 60)
            await message.reply(f"⏳ <b>Weekly already claimed!</b>\nReturn in <b>{d}d {h}h {m}m</b> to claim again.", parse_mode=ParseMode.HTML)
            return

        valid_rarities = ["Basic 🃏", "Elite ⚓"]
        locked_animes = db.get("settings", {}).get("locked_animes", [])
        locked_animes_lower = [a.lower().strip() for a in locked_animes]

        tier_pool = {k: v for k, v in db.get("global_cards", {}).items()
                     if format_rarity(v["rarity"]) in valid_rarities
                     and v["anime"].lower().strip() not in locked_animes_lower}

        if not tier_pool:
            await message.reply("Weekly reward system is temporarily unavailable because no unlocked Basic or Elite cards are currently registered in the database.", parse_mode=ParseMode.HTML)
            return

        card_id, card_data = random.choice(list(tier_pool.items()))

        bio_bonus    = await has_bot_in_bio(uid_int)
        bonus_reward = WEEKLY_BIO_BONUS if bio_bonus else 0
        total_reward = WEEKLY_BASE_REWARD + bonus_reward

        user = db["users"][user_id]
        user["nexus_shards"]    = user.get("nexus_shards", 0) + total_reward
        user["last_weekly"]     = now
        user["weekly_card_id"]  = card_id
        user["weekly_bio_for"]  = now if bio_bonus else 0

        user_cards = user.setdefault("cards", {})
        if card_id not in user_cards:
            user_cards[card_id] = {"name": card_data["name"], "rarity": card_data["rarity"], "amount": 0}
        user_cards[card_id]["amount"] += 1
        user["total_claimed"] = user.get("total_claimed", 0) + 1
        save_db()

        log_action(db, user_id, {
            "type": "weekly_claim",
            "amount": total_reward,
            "bio_bonus": bio_bonus,
            "chat_id": message.chat.id,
            "chat_title": message.chat.title or message.chat.first_name or "DM"
        })

        msg = _weekly_caption(card_data, bio_bonus, user["nexus_shards"], await _bot_tag())
        kb  = _bio_kb("weekly", user_id, bio_bonus)
        try:
            await message.reply_photo(photo=card_data["file_id"], caption=msg, parse_mode=ParseMode.HTML,
                                      has_spoiler=True, reply_markup=kb)
        except Exception:
            await message.reply(msg, parse_mode=ParseMode.HTML, reply_markup=kb)


# ==========================================
# BIO BONUS — [Check Again] / [Verified] BUTTONS (daily + weekly)
# ==========================================
_bio_locks: dict[str, asyncio.Lock] = {}

def _styled_btn(text: str, callback_data: str, style: str) -> InlineKeyboardButton:
    """Coloured inline button (Bot API 9.4+: style = danger / success / primary).
    Falls back to a plain button if the installed aiogram doesn't know `style`."""
    try:
        return InlineKeyboardButton(text=text, callback_data=callback_data, style=style)
    except Exception:
        return InlineKeyboardButton(text=text, callback_data=callback_data)

def _bio_kb(kind: str, user_id: str, verified: bool) -> InlineKeyboardMarkup:
    if verified:
        btn = _styled_btn("Verified", f"bio_ok|{kind}|{user_id}", "success")
    else:
        btn = _styled_btn("Check Again", f"bio_chk|{kind}|{user_id}", "danger")
    return InlineKeyboardMarkup(inline_keyboard=[[btn]])


@main_router.callback_query(F.data.startswith("bio_ok|"))
async def bio_verified_cb(cq: CallbackQuery):
    parts = cq.data.split("|")
    if len(parts) != 3 or str(cq.from_user.id) != parts[2]:
        await cq.answer("This button is not for you!", show_alert=True)
        return
    await cq.answer("Bio bonus already verified!")


@main_router.callback_query(F.data.startswith("bio_chk|"))
async def bio_check_again_cb(cq: CallbackQuery):
    parts = cq.data.split("|")
    if len(parts) != 3:
        await cq.answer()
        return
    _, kind, owner = parts
    if str(cq.from_user.id) != owner:
        await cq.answer("This button is not for you!", show_alert=True)
        return

    lock = _bio_locks.setdefault(owner, asyncio.Lock())
    if lock.locked():
        await cq.answer()
        return
    async with lock:
        db   = ensure_user(owner, cq.from_user.first_name, cq.from_user.username)
        user = db["users"][owner]
        now  = int(time.time())

        if kind == "daily":
            claim_ts = user.get("last_daily", 0)
            today    = datetime.now(timezone.utc).date()
            valid    = bool(claim_ts) and datetime.fromtimestamp(claim_ts, tz=timezone.utc).date() == today
            done_key, bonus = "daily_bio_for", DAILY_BIO_BONUS
        else:
            claim_ts = user.get("last_weekly", 0)
            valid    = bool(claim_ts) and (now - claim_ts) < 7 * 24 * 3600
            done_key, bonus = "weekly_bio_for", WEEKLY_BIO_BONUS

        if not valid:
            await cq.answer("⌛ This claim has expired. Claim again to get a new bonus check.", show_alert=True)
            return

        already = user.get(done_key, 0) == claim_ts
        if not already:
            found, err = await check_bio(cq.from_user.id)
            if err:
                await cq.answer("Couldn't read your Bio right now. Make sure you've started the bot in DM, then try again.", show_alert=True)
                return
            if not found:
                tag = await _bot_tag()
                await cq.answer(f"{tag} not found in your Bio!\nAdd it, save, then tap Check Again.", show_alert=True)
                return
            user["nexus_shards"] = user.get("nexus_shards", 0) + bonus
            user[done_key] = claim_ts
            save_db()
            try:
                log_action(db, owner, {
                    "type": f"{kind}_bio_bonus",
                    "amount": bonus,
                    "chat_id": cq.message.chat.id if cq.message else 0,
                    "chat_title": (cq.message.chat.title or cq.message.chat.first_name or "DM") if cq.message else "DM",
                })
            except Exception as e:
                print(f"[bio_check_again] log_action failed: {e!r}")

        # Rebuild the claim message with the bonus + a green [Verified] button.
        kb = _bio_kb(kind, owner, True)
        try:
            if kind == "daily":
                await cq.message.edit_text(await _daily_text(True), parse_mode=ParseMode.HTML, reply_markup=kb)
            else:
                card = db.get("global_cards", {}).get(user.get("weekly_card_id", ""))
                if card:
                    cap = _weekly_caption(card, True, user["nexus_shards"], await _bot_tag())
                    if cq.message.photo:
                        await cq.message.edit_caption(caption=cap, parse_mode=ParseMode.HTML, reply_markup=kb)
                    else:
                        await cq.message.edit_text(cap, parse_mode=ParseMode.HTML, reply_markup=kb)
                else:
                    await cq.message.edit_reply_markup(reply_markup=kb)
        except Exception as e:
            print(f"[bio_check_again] edit failed: {e!r}")
        await cq.answer(f"Verified! +{bonus} Shards added." if not already else "Already verified!", show_alert=not already)


# ==========================================
# 10-ROLL BOWLING SYSTEM COMMAND (/roll)
# ==========================================
@main_router.message(Command("roll"))
async def bowling_roll_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if await _dm_only(message): return

    user_id   = str(uid_int)
    db        = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    user_data = db["users"][user_id]
    now       = int(time.time())

    if user_data.get("roll_reset", 0) != 0 and now >= user_data.get("roll_reset", 0):
        user_data["roll_count"] = 0
        user_data["roll_reset"] = 0

    if user_data.get("roll_count", 0) >= 10:
        rem  = user_data["roll_reset"] - now
        h, r = divmod(rem, 3600)
        m, _ = divmod(r, 60)
        await message.reply(
            f"⏳ <b>Out of rolls!</b>\n━━━━━━━━━━━━━━━━━\n"
            f"Your pins are resetting.\nReturn in <b>{h}h {m}m</b>.",
            parse_mode=ParseMode.HTML
        )
        return

    if user_data.get("roll_count", 0) == 0:
        user_data["roll_reset"] = now + (8 * 3600)

    user_data["roll_count"] += 1
    rolls_left = 10 - user_data["roll_count"]
    # Save the spent roll immediately, before any Telegram call that could
    # fail (flood control, missing send rights, etc.). Previously this only
    # saved at the very end, so a failed/unhandled send meant the roll was
    # never actually deducted — letting a user retry for free and hammer
    # the same flood-controlled chat over and over.
    save_db()

    try:
        dice_msg = await message.reply_dice(emoji="🎳")
    except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
        return
    if ROLL_RESULT_DELAY:
        await asyncio.sleep(ROLL_RESULT_DELAY)

    shards_won = 0
    if dice_msg.dice.value == 6:
        shards_won = random.randint(40, 60)
        user_data["nexus_shards"] = user_data.get("nexus_shards", 0) + shards_won

    save_db()

    if shards_won:
        log_action(db, user_id, {
            "type": "bowling_win",
            "amount": shards_won,
            "chat_id": message.chat.id,
            "chat_title": message.chat.title or message.chat.first_name or "DM"
        })

    try:
        if shards_won:
            await message.reply(
                f"<b>「 STRIKE! ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n"
                f"🎉 You knocked down all the pins!\n"
                f"💠 Earned: <b>{shards_won} Shards</b>\n"
                f"🎳 Rolls left: <b>{rolls_left}/10</b>",
                parse_mode=ParseMode.HTML
            )
        else:
            await message.reply(
                f"<b>「 MISS ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n"
                f"You didn't clear the pins. Keep trying!\n"
                f"🎳 Rolls left: <b>{rolls_left}/10</b>",
                parse_mode=ParseMode.HTML
            )
    except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
        pass


# ==========================================
# 10-THROW BASKETBALL SYSTEM COMMAND (/throw)
# ==========================================
@main_router.message(Command("throw"))
async def basketball_throw_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if await _dm_only(message): return

    user_id   = str(uid_int)
    db        = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    user_data = db["users"][user_id]
    now       = int(time.time())

    if user_data.get("throw_reset", 0) != 0 and now >= user_data.get("throw_reset", 0):
        user_data["throw_count"] = 0
        user_data["throw_reset"] = 0

    if user_data.get("throw_count", 0) >= 10:
        rem  = user_data["throw_reset"] - now
        h, r = divmod(rem, 3600)
        m, _ = divmod(r, 60)
        await message.reply(
            f"⏳ <b>Out of stamina!</b>\n━━━━━━━━━━━━━━━━━\n"
            f"You need to rest your arms.\nReturn in <b>{h}h {m}m</b>.",
            parse_mode=ParseMode.HTML
        )
        return

    if user_data.get("throw_count", 0) == 0:
        user_data["throw_reset"] = now + (8 * 3600)

    user_data["throw_count"] += 1
    throws_left = 10 - user_data["throw_count"]
    # See bowling_roll_cmd — save the spent throw immediately, before any
    # Telegram call that could fail (flood control, missing send rights,
    # etc.), so a failed send can't be retried for free.
    save_db()

    try:
        dice_msg = await message.reply_dice(emoji="🏀")
    except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
        return
    if THROW_RESULT_DELAY:
        await asyncio.sleep(THROW_RESULT_DELAY)

    shards_won = 0
    if dice_msg.dice.value >= 4:
        shards_won = random.randint(40, 60)
        user_data["nexus_shards"] = user_data.get("nexus_shards", 0) + shards_won

    save_db()

    if shards_won:
        log_action(db, user_id, {
            "type": "basketball_win",
            "amount": shards_won,
            "chat_id": message.chat.id,
            "chat_title": message.chat.title or message.chat.first_name or "DM"
        })

    try:
        if shards_won:
            await message.reply(
                f"<b>「 SWISH! ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n"
                f"🎉 Nothing but net!\n"
                f"💠 Earned: <b>{shards_won} Shards</b>\n"
                f"🏀 Throws left: <b>{throws_left}/10</b>",
                parse_mode=ParseMode.HTML
            )
        else:
            await message.reply(
                f"<b>「 MISS ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n"
                f"You missed the shot. Keep practicing!\n"
                f"🏀 Throws left: <b>{throws_left}/10</b>",
                parse_mode=ParseMode.HTML
            )
    except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
        pass


# ==========================================
# SHARDS TRANSFER SYSTEM (/sgive)
# ==========================================
@main_router.message(Command("sgive"))
async def sgive_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    sender_id = str(uid_int)
    sender_name = message.from_user.first_name

    # Cooldown check for regular users to prevent double-spending/rapid spam
    now = time.time()
    if uid_int not in ADMIN_IDS:
        last_sgive = _sgive_cooldowns.get(sender_id, 0)
        if now - last_sgive < SGIVE_COOLDOWN_SECS:
            rem = int(SGIVE_COOLDOWN_SECS - (now - last_sgive))
            await message.reply(f"⏳ <b>Transfer cooldown active!</b>\nPlease wait <b>{format_wait_mmss(rem)}</b>.", parse_mode=ParseMode.HTML)
            return

    if not command.args:
        await message.reply("<b>Usage:</b> Reply to a user with <code>/sgive &lt;amount&gt;</code>", parse_mode=ParseMode.HTML)
        return

    args = command.args.split()
    target_id = None
    target_name = "User"
    amount_str = ""

    # Check if replying to a message
    if message.reply_to_message and message.reply_to_message.sender_chat:
        # Message was posted by a channel (e.g. an anonymous admin posting
        # "as the channel", or a linked-channel post) — there's no real user
        # account behind it to credit shards to.
        await message.reply("You cannot transfer shards to a channel.", parse_mode=ParseMode.HTML)
        return

    if message.reply_to_message and message.reply_to_message.from_user:
        if message.reply_to_message.from_user.is_bot:
            await message.reply("You cannot transfer shards to a bot.", parse_mode=ParseMode.HTML)
            return
        target_id = str(message.reply_to_message.from_user.id)
        target_name = message.reply_to_message.from_user.first_name
        amount_str = args[0]
    else:
        await message.reply("<b>Usage:</b> Reply to a user with <code>/sgive &lt;amount&gt;</code>", parse_mode=ParseMode.HTML)
        return

    if not target_id:
        await message.reply("Could not resolve target user.", parse_mode=ParseMode.HTML)
        return

    if target_id == sender_id:
        await message.reply("You cannot transfer shards to yourself.", parse_mode=ParseMode.HTML)
        return

    try:
        amount = int(amount_str)
        if amount <= 0:
            raise ValueError()
    except ValueError:
        await message.reply("Amount must be a valid positive integer.", parse_mode=ParseMode.HTML)
        return

    if amount < SGIVE_MIN_AMOUNT:
        await message.reply(f"Minimum transfer amount is <b>{SGIVE_MIN_AMOUNT:,}</b> 💠.", parse_mode=ParseMode.HTML)
        return

    if amount > SGIVE_MAX_AMOUNT:
        await message.reply(f"Maximum transfer amount is <b>{SGIVE_MAX_AMOUNT:,}</b> 💠 per transfer.", parse_mode=ParseMode.HTML)
        return

    db = ensure_user(sender_id, sender_name, message.from_user.username)
    db = ensure_user(target_id, target_name)

    sender_bal = db["users"][sender_id].get("nexus_shards", 0)
    if sender_bal < amount:
        await message.reply(f"You do not have enough shards. Your balance: <b>{sender_bal:,}</b> 💠", parse_mode=ParseMode.HTML)
        return

    # ── Execute transfer ──────────────────────────────────────────────────────
    db["users"][sender_id]["nexus_shards"] = sender_bal - amount
    db["users"][target_id]["nexus_shards"] = db["users"][target_id].get("nexus_shards", 0) + amount

    chat_title = message.chat.title or "Private DM"
    log_action(db, sender_id, {
        "type": "sgive_sent", "amount": amount,
        "cp_id": target_id, "cp_name": target_name,
        "chat_id": message.chat.id, "chat_title": chat_title,
    })
    log_action(db, target_id, {
        "type": "sgive_received", "amount": amount,
        "cp_id": sender_id, "cp_name": sender_name,
        "chat_id": message.chat.id, "chat_title": chat_title,
    })
    save_db()

    # Update cooldown state
    _sgive_cooldowns[sender_id] = now

    target_mention = get_mention(target_id, target_name)
    sender_mention = get_mention(sender_id, sender_name)

    # ── Public Transfer Log ───────────────────────────────────────────────────
    log_text = (
        "↑↓ <b>SHARD TRANSFERRED</b>\n\n"
        f"<b>FROM:</b> {sender_id}\n"
        f"<b>TO:</b> {target_id}\n"
        f"<b>AMOUNT:</b> {amount:,} Shards 💠"
    )
    try:
        await bot.send_message(
            chat_id=config.PUBLIC_LOG_GROUP_ID,
            text=log_text,
            message_thread_id=config.LOG_THREAD_TRANSFER,
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        print(f"[LOG] Failed to send public transfer log to Topic {config.LOG_THREAD_TRANSFER}: {e}")

    # ── Public confirmation ───────────────────────────────────────────────────
    confirm_text = f"You gave <b>{amount:,} Shards 💠</b> to {target_mention}"
    await message.reply(confirm_text, parse_mode=ParseMode.HTML)
    

# ==========================================
# /setspawn - MESSAGE THRESHOLD CONFIG
# ==========================================
@main_router.message(Command("setspawn"))
async def set_spawn_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if message.chat.type not in [ChatType.GROUP, ChatType.SUPERGROUP]:
        await message.reply("This command can only be used in groups.")
        return

    member = await bot.get_chat_member(message.chat.id, message.from_user.id)
    if member.status not in [ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.CREATOR] and message.from_user.id not in ADMIN_IDS:
        await message.reply("Only group admins can use this command.")
        return

    db  = ensure_group(message.chat.id, message.chat.title)
    cid = str(message.chat.id)
    s_min = db["groups"][cid].get("spawn_min", 100)
    s_max = db["groups"][cid].get("spawn_max", 110)

    if command.args and "-" in command.args:
        parts = command.args.split("-")
        try:
            new_min = int(parts[0].strip())
            new_max = int(parts[1].strip())
            if new_min >= 100 and new_max <= 500 and new_min < new_max:
                s_min = new_min
                s_max = new_max
                db["groups"][cid]["spawn_min"] = s_min
                db["groups"][cid]["spawn_max"] = s_max
                save_db()
                config.group_counters[cid] = {"count": 0, "target": random.randint(s_min, s_max)}
            else:
                await message.reply("Invalid ranges! Minimum is 100, maximum is 500, and min must be less than max.")
                return
        except ValueError:
            pass

    text = (
        "<b>⚙️ Spawn Configuration</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"📉 <b>Min messages</b> - <code>{s_min}</code>\n"
        f"📈 <b>Max messages</b> - <code>{s_max}</code>\n"
        "━━━━━━━━━━━━━━━━━\n"
        "<i>Rules: Min 100, Max 500. Min must be &lt; Max.</i>"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="➖ Min -10", callback_data=f"spbtn_min_sub_{cid}"),
            InlineKeyboardButton(text="➕ Min +10", callback_data=f"spbtn_min_add_{cid}")
        ],
        [
            InlineKeyboardButton(text="➖ Max -10", callback_data=f"spbtn_max_sub_{cid}"),
            InlineKeyboardButton(text="➕ Max +10", callback_data=f"spbtn_max_add_{cid}")
        ],
        [InlineKeyboardButton(text="✅ Save & Close", callback_data=f"spbtn_save_none_{cid}")]
    ])
    await message.reply(text, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("spbtn_"))
async def spawn_config_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return

    parts       = cq.data.split("_")
    action_type = parts[1]
    op          = parts[2]
    cid         = "_".join(parts[3:])

    member = await bot.get_chat_member(int(cid), cq.from_user.id)
    if member.status not in [ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.CREATOR] and cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Only group admins can adjust this.", show_alert=True)
        return

    if action_type == "save":
        try:
            await cq.message.delete()
        except Exception:
            pass
        await cq.answer("✅ Spawn settings saved!", show_alert=True)
        return

    db = load_db()
    if cid not in db["groups"]: return

    s_min = db["groups"][cid].get("spawn_min", 100)
    s_max = db["groups"][cid].get("spawn_max", 110)
    current_min = s_min
    current_max = s_max

    if action_type == "min":
        if op == "sub": s_min -= 10
        elif op == "add": s_min += 10
    elif action_type == "max":
        if op == "sub": s_max -= 10
        elif op == "add": s_max += 10

    if s_min < 100: s_min = 100
    if s_max > 500: s_max = 500
    if s_min >= s_max:
        if action_type == "min": s_min = s_max - 10
        if action_type == "max": s_max = s_min + 10
    if s_min < 100: s_min = 100

    if s_min == current_min and s_max == current_max:
        await cq.answer("Limit reached!", show_alert=False)
        return

    db["groups"][cid]["spawn_min"] = s_min
    db["groups"][cid]["spawn_max"] = s_max
    save_db()
    config.group_counters[cid] = {"count": 0, "target": random.randint(s_min, s_max)}

    text = (
        "<b>⚙️ Spawn Configuration</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"📉 <b>Min messages</b> - <code>{s_min}</code>\n"
        f"📈 <b>Max messages</b> - <code>{s_max}</code>\n"
        "━━━━━━━━━━━━━━━━━\n"
        "<i>Rules: Min 100, Max 500. Min must be &lt; Max.</i>"
    )
    await cq.message.edit_text(text, reply_markup=cq.message.reply_markup, parse_mode=ParseMode.HTML)
    await cq.answer()


async def expire_drop(chat_id: str, msg_id: int):
    await asyncio.sleep(600)
    if chat_id in active_drops and active_drops[chat_id].get("message_id") == msg_id:
        del active_drops[chat_id]
        try:
            await bot.delete_message(chat_id=int(chat_id), message_id=msg_id)
        except Exception:
            pass


# ==========================================
# SHARD DROPS (a rare alternative to a card drop)
# ==========================================


def _shard_drop_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Claim Shards", callback_data="shard_claim", style=ButtonStyle.SUCCESS)
    ]])


def _shard_drop_caption(state: dict, ended: bool = False) -> str:
    reward, slots, claimed = state["reward"], state["slots"], state["claimed"]
    claimed_lines = "\n".join(
        f"{i}. {get_mention(uid, name)} (+{amt:,})" for i, (uid, name, amt) in enumerate(claimed, 1)
    )
    if ended or len(claimed) >= slots:
        title = "SHARD DROP CLAIMED!" if claimed else "SHARD DROP ENDED"
        text = (
            f"💠 <b>{title}</b>\n\n"
            "━━━━━━━━━━━━━━━━━\n"
            f"<b>Reward:</b> {reward:,} Shards (split between {slots} players)\n"
            f"<b>Claimed:</b> {len(claimed)}/{slots} Players\n"
            "━━━━━━━━━━━━━━━━━"
        )
        if claimed:
            text += f"\n\n<b>Claimed by:</b>\n{claimed_lines}"
        return text

    slots_line = f"{slots} Players" if not claimed else f"{slots - len(claimed)} of {slots} left"
    text = (
        "💠 <b>SHARD DROP APPEARED!</b>\n\n"
        f"<b>Be Quick!</b> A mysterious treasure containing <b>{reward:,} Nexus Shards</b> has appeared!\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"<b>Reward:</b> {reward:,} Shards\n"
        f"<b>Slots:</b> {slots_line}\n"
        "━━━━━━━━━━━━━━━━━\n\n"
        "<b>Tap the button below to participate!</b>"
    )
    if claimed:
        text += f"\n\n<b>Claimed by:</b>\n{claimed_lines}"
    return text


async def _edit_shard_drop(chat_id: int, message_id: int, text: str, kb):
    try:
        await bot.edit_message_caption(chat_id=chat_id, message_id=message_id, caption=text,
                                       reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest:
        try:   # the drop fell back to a plain text message (image could not be sent)
            await bot.edit_message_text(chat_id=chat_id, message_id=message_id, text=text,
                                        reply_markup=kb, parse_mode=ParseMode.HTML)
        except Exception:
            pass
    except Exception:
        pass


async def _log_shard_drop(text: str):
    """Posts a shard drop event to the DB log group (same place card spawns are logged)."""
    try:
        await bot.send_message(chat_id=config.DATABASE_BACKUP_ID, text=text, parse_mode=ParseMode.HTML)
    except Exception as log_err:
        print(f"[SHARD DROP LOG] Failed: {log_err}")


async def expire_shard_drop(chat_id: str, msg_id: int):
    await asyncio.sleep(SHARD_DROP_EXPIRE_SECS)
    state = active_shard_drops.get(chat_id)
    if not state or state["message_id"] != msg_id:
        return
    del active_shard_drops[chat_id]
    if not state["claimed"]:
        try:
            await bot.delete_message(chat_id=int(chat_id), message_id=msg_id)
        except Exception:
            pass
    else:
        await _edit_shard_drop(int(chat_id), msg_id, _shard_drop_caption(state, ended=True), None)


async def _trigger_shard_drop(chat_id: int) -> bool:
    """Posts a shard drop. Returns False if it could not be posted (the caller then drops a card)."""
    cid = str(chat_id)
    if cid in active_shard_drops:
        return False
    db = load_db()
    state = {"message_id": 0, "time": time.time(), "reward": SHARD_DROP_REWARD,
             "slots": SHARD_DROP_SLOTS, "claimed": []}
    caption = _shard_drop_caption(state)
    kb      = _shard_drop_kb()
    pic     = db.get("settings", {}).get("shard_drop_pic")   # set with /up sd

    try:
        if not pic:
            raise ValueError("no shard drop picture set (use /up sd)")
        msg = await bot.send_photo(chat_id=chat_id, photo=pic, caption=caption,
                                   reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception as e:
        print(f"[SHARD DROP] Image send failed ({e}); sending text instead")
        try:
            msg = await bot.send_message(chat_id=chat_id, text=caption, reply_markup=kb, parse_mode=ParseMode.HTML)
        except Exception as e2:
            print(f"[SHARD DROP] Error: {e2}")
            return False

    state["message_id"] = msg.message_id
    active_shard_drops[cid] = state
    asyncio.create_task(expire_shard_drop(cid, msg.message_id))
    if cid in db["groups"]:
        db["groups"][cid]["shard_drops"] = db["groups"][cid].get("shard_drops", 0) + 1
        save_db()

    group_title = db["groups"].get(cid, {}).get("title", cid)
    await _log_shard_drop(
        "<b>「 💠 SHARD DROP SPAWNED 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"• 💰 <b>Total:</b> {SHARD_DROP_REWARD:,} Shards ({SHARD_DROP_SLOTS} slots)\n"
        f"• 🏘️ <b>Group:</b> {group_title} (<code>{chat_id}</code>)\n"
        f"• 🕐 <b>Time:</b> {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
        "━━━━━━━━━━━━━━━━━"
    )
    return True


@main_router.callback_query(F.data == "shard_claim")
async def shard_claim_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    chat_id = str(cq.message.chat.id)
    state   = active_shard_drops.get(chat_id)
    if not state or state["message_id"] != cq.message.message_id:
        await cq.answer("This shard drop has ended.", show_alert=True)
        return

    user_id = str(uid_int)
    if any(c[0] == user_id for c in state["claimed"]):
        await cq.answer("You already claimed this drop.", show_alert=True)
        return
    if len(state["claimed"]) >= state["slots"]:
        await cq.answer("All slots are taken.", show_alert=True)
        return

    db = ensure_user(user_id, cq.from_user.first_name, cq.from_user.username)
    msgs = db["groups"].get(chat_id, {}).get("msg_counts", {}).get(user_id, 0)
    if msgs < SHARD_DROP_MIN_MESSAGES:
        await cq.answer(
            f"You need at least {SHARD_DROP_MIN_MESSAGES} messages in this group to claim. You have {msgs}.",
            show_alert=True
        )
        return

    # Claim. No await between the checks above and this block, so two taps can't take the same slot.
    # The drop's total is split evenly between the slots; any leftover shards go to the first claimers.
    base, extra = divmod(state["reward"], state["slots"])
    reward = base + (1 if len(state["claimed"]) < extra else 0)
    state["claimed"].append((user_id, cq.from_user.first_name, reward))
    db["users"][user_id]["nexus_shards"] = db["users"][user_id].get("nexus_shards", 0) + reward
    full = len(state["claimed"]) >= state["slots"]
    if full:
        active_shard_drops.pop(chat_id, None)
    log_action(db, user_id, {
        "type": "shard_drop",
        "amount": reward,
        "chat_id": cq.message.chat.id,
        "chat_title": cq.message.chat.title or "Group",
    })
    save_db()

    await cq.answer(f"You claimed {reward:,} Shards!", show_alert=True)
    await _edit_shard_drop(cq.message.chat.id, cq.message.message_id,
                           _shard_drop_caption(state), None if full else _shard_drop_kb())

    group_title = db["groups"].get(chat_id, {}).get("title", cq.message.chat.title or chat_id)
    await _log_shard_drop(
        "<b>「 💠 SHARD DROP CLAIMED 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"• 👤 <b>User:</b> {get_mention(user_id, cq.from_user.first_name)} (<code>{user_id}</code>)\n"
        f"• 💰 <b>Received:</b> {reward:,} Shards\n"
        f"• 🎟️ <b>Slot:</b> {len(state['claimed'])}/{state['slots']}\n"
        f"• 🏘️ <b>Group:</b> {group_title} (<code>{chat_id}</code>)\n"
        f"• 🕐 <b>Time:</b> {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
        "━━━━━━━━━━━━━━━━━"
    )


async def trigger_drop(chat_id: int):
    # Groups under DROP_MIN_MEMBERS (40) do not get card drops
    if not await config.group_has_min_members(chat_id):
        return

    # Now and then the drop is a pile of shards instead of a card.
    if random.random() < SHARD_DROP_CHANCE and await _trigger_shard_drop(chat_id):
        return

    db = load_db()
    if not db["global_cards"]: return

    # Check for locked anime parameters from Settings DB
    locked_animes = db.get("settings", {}).get("locked_animes", [])
    locked_animes_lower = [a.lower().strip() for a in locked_animes]

    roll = random.randint(1, 100)
    if roll <= 78:   target_rarity = "Basic 🃏"    # 78%
    elif roll <= 98: target_rarity = "Elite ⚓"    # 20%
    else:            target_rarity = "Divine ❄️"  # 2%

    # Filter our drop pool to exclude cards belonging to locked anime series
    pool = {k: v for k, v in db["global_cards"].items() 
            if format_rarity(v["rarity"]) == target_rarity 
            and v["anime"].lower().strip() not in locked_animes_lower}
            
    # Fallback to any unlocked cards if the current rarity pool has been locked out entirely
    if not pool:
        pool = {k: v for k, v in db["global_cards"].items() 
                if v["anime"].lower().strip() not in locked_animes_lower}

    # Absolute fallback (ignores locks) to protect execution state if ALL registered cards in DB are locked
    if not pool:
        pool = db["global_cards"]

    card_id, card_data = random.choice(list(pool.items()))
    display_rarity     = format_rarity(card_data["rarity"])

    caption = (
        "<b>「 CARD DROP ぁ 」\n"
        "━━━━━━━━━━━━━━━━━\n"
        "<i>A wild card has appeared!</i></b>\n\n"
        f"<b>⟡ Rarity ⁝〔 {display_rarity}〕</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        "<b>◈ Use</b> /seize [character name] <b>to claim it!</b>"
    )

    try:
        original_file_id = card_data["file_id"]
        if original_file_id in spoiler_cache:
            msg = await bot.send_photo(
                chat_id=chat_id, photo=spoiler_cache[original_file_id],
                caption=caption, parse_mode=ParseMode.HTML, has_spoiler=True
            )
        else:
            file_info  = await bot.get_file(original_file_id)
            file_bytes = await bot.download_file(file_info.file_path)
            photo_input = BufferedInputFile(file_bytes.getvalue(), filename="card.jpg")
            msg = await bot.send_photo(
                chat_id=chat_id, photo=photo_input,
                caption=caption, parse_mode=ParseMode.HTML, has_spoiler=True
            )
            spoiler_cache[original_file_id] = msg.photo[-1].file_id

        active_drops[str(chat_id)] = {"card_id": card_id, "time": time.time(), "message_id": msg.message_id}
        asyncio.create_task(expire_drop(str(chat_id), msg.message_id))

        cid = str(chat_id)
        if cid in db["groups"]:
            db["groups"][cid]["drops"] = db["groups"][cid].get("drops", 0) + 1
            save_db()

        # ── DB-Group log: card spawn ────────────────────────────────────────
        try:
            group_title = db["groups"].get(cid, {}).get("title", str(chat_id))
            await bot.send_message(
                chat_id=config.DATABASE_BACKUP_ID,
                text=(
                    f"<b>「 🎴 CARD SPAWNED 」</b>\n"
                    f"━━━━━━━━━━━━━━━━━\n"
                    f"• 🆔 <b>Card ID:</b> <code>{card_id}</code>\n"
                    f"• 👤 <b>Card:</b> <b>{card_data['name']}</b>\n"
                    f"• 🌟 <b>Rarity:</b> {display_rarity}\n"
                    f"• 🏘️ <b>Group:</b> {group_title} (<code>{chat_id}</code>)\n"
                    f"• 🕐 <b>Time:</b> {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
                    f"━━━━━━━━━━━━━━━━━"
                ),
                parse_mode=ParseMode.HTML
            )
        except Exception as log_err:
            print(f"[SPAWN LOG] Failed: {log_err}")
    except Exception as e:
        print(f"[DROP] Error: {e}")


def _drop_message_link(chat_id: int, message_id: int):
    """Builds a t.me/c/... deep link to a card-drop message, so a failed
    guess can offer a button back to it. Only works for supergroups
    (chat_id starting with -100) — regular basic groups don't support
    stable message links, so this returns None for those."""
    if not message_id:
        return None
    gid = str(chat_id)
    if gid.startswith("-100"):
        return f"https://t.me/c/{gid[4:]}/{message_id}"
    return None


def _seize_name_matches(query: str, target_name: str) -> bool:
    """Word-level /seize matching. A guess is correct if:
      - the whole query is a substring of (or close-fuzzy to) the full
        name — the original behavior, still handles guessing the full
        name or a multi-word span typed in the right order, or
      - EVERY word in the query individually matches some word in the
        name, in any order — so for "Gojo Satoru" all of /seize gojo,
        /seize satoru, and /seize gojo satoru (or satoru gojo) now work,
        while a guess containing an unrelated word still fails since
        that word won't match anything.
    Words under 3 characters must match a target word exactly (same
    short-fragment guard the original whole-string check had) so tiny
    fragments can't loosely fuzzy-match their way in."""
    query  = query.lower().strip()
    target = target_name.lower().strip()
    if not query:
        return False

    if len(query) >= 3 and query in target:
        return True
    if _ratio_if(query, target, 0.70) > 0.70:
        return True

    target_words = target.split()
    query_words  = query.split()
    if not query_words:
        return False

    def word_ok(qw: str) -> bool:
        if len(qw) < 3:
            return qw in target_words
        for tw in target_words:
            if qw in tw or tw in qw:
                return True
            if _ratio_if(qw, tw, 0.70) > 0.70:
                return True
        return False

    return all(word_ok(qw) for qw in query_words)


@main_router.message(Command("seize"))
async def seize_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    chat_id = message.chat.id
    cid_str = str(chat_id)

    if cid_str not in active_drops: return

    # Channel lock — checked before the guess is evaluated, so an unjoined
    # user learns nothing about the answer and the drop stays claimable.
    if not await _seize_channel_joined(uid_int):
        join_kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="Join Channel", url=FORCE_JOIN_LINK)]
        ])
        try:
            await message.reply(
                "🔒 <b>You must join our channel to use /seize!</b>\n"
                "Tap the button below to join, then retry after joining.",
                parse_mode=ParseMode.HTML,
                reply_markup=join_kb
            )
        except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
            pass
        return

    if not command.args:
        await message.reply("Provide the character name!\nFormat: <code>/seize</code> [name]", parse_mode=ParseMode.HTML)
        return

    drop_data   = active_drops.get(cid_str)
    if drop_data is None:
        return   # the drop was claimed or expired while we were checking the channel
    card_id     = drop_data["card_id"]
    drop_time   = drop_data["time"]

    db          = load_db()
    global_card = db["global_cards"].get(card_id)
    if not global_card:
        # The card was deleted from the database after this drop spawned.
        # Previously this just silently returned, leaving the drop stuck
        # in active_drops forever — nobody could ever seize it (every
        # future /seize hit this same dead end) until the 10-minute
        # auto-expiry finally deleted the message. Clear it immediately
        # instead so a fresh, claimable drop can appear right away.
        active_drops.pop(cid_str, None)
        try:
            await bot.delete_message(chat_id=chat_id, message_id=drop_data.get("message_id"))
        except Exception:
            pass
        await message.reply(
            "This card was removed from the database and can no longer be claimed.",
            parse_mode=ParseMode.HTML
        )
        return

    target_name = global_card["name"].lower()
    query       = command.args.lower().strip()

    matched = _seize_name_matches(query, target_name)

    if not matched:
        link = _drop_message_link(chat_id, drop_data.get("message_id"))
        wrong_kb = None
        if link:
            wrong_kb = InlineKeyboardMarkup(inline_keyboard=[
                [InlineKeyboardButton(text="View Again", url=link)]
            ])
        await message.reply(
            "🚫「 𝗪𝗥𝗢𝗡𝗚 𝗚𝗨𝗘𝗦𝗦 ぁ 」\n\n➜ 𝗧𝗿𝘆 𝗔𝗴𝗮𝗶𝗻",
            parse_mode=ParseMode.HTML,
            reply_markup=wrong_kb
        )
        return

    time_taken = round(time.time() - drop_time, 2)
    active_drops.pop(cid_str, None)

    try:
        await bot.set_message_reaction(
            chat_id=chat_id,
            message_id=message.message_id,
            reaction=[ReactionTypeEmoji(emoji="🎉")]
        )
    except Exception:
        pass

    user_id = str(uid_int)
    name    = message.from_user.first_name
    uname   = message.from_user.username
    db      = ensure_user(user_id, name, uname)

    rarity_normalized = format_rarity(global_card["rarity"])
    base_shards       = 10
    if rarity_normalized == "Elite ⚓":   base_shards = 25
    elif rarity_normalized == "Divine ❄️": base_shards = 100

    speed_bonus  = 15 if time_taken <= 3.0 else 0
    is_duplicate = card_id in db["users"][user_id]["cards"]
    dupe_bonus   = 10 if is_duplicate else 0
    total_earned = base_shards + speed_bonus + dupe_bonus

    db["users"][user_id]["nexus_shards"] = db["users"][user_id].get("nexus_shards", 0) + total_earned

    if card_id not in db["users"][user_id]["cards"]:
        db["users"][user_id]["cards"][card_id] = {"name": global_card["name"], "rarity": global_card["rarity"], "amount": 0}
    db["users"][user_id]["cards"][card_id]["amount"] += 1
    db["users"][user_id]["total_claimed"] = db["users"][user_id].get("total_claimed", 0) + 1

    if cid_str in db["groups"]:
        db["groups"][cid_str]["claims"] = db["groups"][cid_str].get("claims", 0) + 1

    await check_and_reward_referral(user_id, db)
    save_db()

    display_rarity     = format_rarity(global_card["rarity"])
    bonus_breakdown    = f" (+{speed_bonus} Speed⚡)" if speed_bonus else ""
    if dupe_bonus:
        bonus_breakdown += " (+10 Dupe♻️)"

    winner_text = (
        "<b>「 🎊 CARD SEIZED ぁ 」\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"🎊 <i>{get_mention(user_id, name)} seized the card in {time_taken}s!</i>\n\n"
        f"Character : </b>{global_card['name']} <b>《{display_rarity}》</b>\n"
        f"<b>Anime :</b> {global_card['anime']}\n"
        f"<b>Economy :</b> Earned <b>{total_earned} Nexus Shards{bonus_breakdown}!</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        "Use /deck to <b>view your collection</b>"
    )
    seize_kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="View Collection 🫧", switch_inline_query_current_chat=f"card_user.{user_id}")]
    ])
    try:
        await message.reply(winner_text, parse_mode=ParseMode.HTML, reply_markup=seize_kb)
    except Exception:
        pass


# ==========================================
# /gift (Spoiler + Confirmation with Daily Limits)
# ==========================================
@main_router.message(Command("gift"))
async def gift_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if not message.reply_to_message or not message.reply_to_message.from_user:
        await message.reply("Reply to a user's message to gift them a card.", parse_mode=ParseMode.HTML)
        return

    target_user = message.reply_to_message.from_user
    if target_user.is_bot:
        await message.reply("You cannot gift cards to bots.", parse_mode=ParseMode.HTML)
        return
    if str(target_user.id) == str(message.from_user.id):
        await message.reply("You cannot gift a card to yourself.", parse_mode=ParseMode.HTML)
        return
    if not command.args:
        await message.reply("<b>Usage:</b> <code>/gift &lt;card name&gt;</code>", parse_mode=ParseMode.HTML)
        return

    user_id   = str(message.from_user.id)
    target_id = str(target_user.id)

    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    db = ensure_user(target_id, target_user.first_name, target_user.username)

    today = config.get_shop_rotation_seed()

    # Dynamic Sender daily check schema normalization
    sender_gift_data = db["users"][user_id].setdefault("daily_gifts", {})
    if not isinstance(sender_gift_data, dict):
        db["users"][user_id]["daily_gifts"] = {"date": today, "sent": 0, "received": 0}
        sender_gift_data = db["users"][user_id]["daily_gifts"]
    else:
        if sender_gift_data.get("date") != today:
            sender_gift_data["date"] = today
            sender_gift_data["sent"] = 0
            sender_gift_data["received"] = 0
        else:
            if "sent" not in sender_gift_data: sender_gift_data["sent"] = 0
            if "received" not in sender_gift_data: sender_gift_data["received"] = 0

    if uid_int not in ADMIN_IDS and sender_gift_data["sent"] >= DAILY_GIFT_SEND_LIMIT:
        await message.reply(
            f"<b>Daily limit reached!</b>\nYou have already sent your limit of <b>{DAILY_GIFT_SEND_LIMIT}</b> gifts today.",
            parse_mode=ParseMode.HTML
        )
        return

    # Dynamic Receiver daily check schema normalization
    receiver_gift_data = db["users"][target_id].setdefault("daily_gifts", {})
    if not isinstance(receiver_gift_data, dict):
        db["users"][target_id]["daily_gifts"] = {"date": today, "sent": 0, "received": 0}
        receiver_gift_data = db["users"][target_id]["daily_gifts"]
    else:
        if receiver_gift_data.get("date") != today:
            receiver_gift_data["date"] = today
            receiver_gift_data["sent"] = 0
            receiver_gift_data["received"] = 0
        else:
            if "sent" not in receiver_gift_data: receiver_gift_data["sent"] = 0
            if "received" not in receiver_gift_data: receiver_gift_data["received"] = 0

    if int(target_id) not in ADMIN_IDS and receiver_gift_data["received"] >= DAILY_GIFT_RECEIVE_LIMIT:
        await message.reply(
            f"<b>Recipient limit reached!</b>\nThis user has already received their maximum of <b>{DAILY_GIFT_RECEIVE_LIMIT}</b> gifts today.",
            parse_mode=ParseMode.HTML
        )
        return

    query    = command.args.lower().strip()
    my_cards = db["users"][user_id].get("cards", {})

    if not my_cards:
        await message.reply("You don't own any cards yet!", parse_mode=ParseMode.HTML)
        return

    best_match = None
    best_ratio = 0.0

    for cid, cdata in my_cards.items():
        name_lower = cdata["name"].lower()
        if query == name_lower:
            best_match = (cid, cdata)
            break
        if query in name_lower:
            ratio = 0.8 + (len(query) / len(name_lower)) * 0.1
            if ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)
        else:
            ratio = _ratio_if(query, name_lower, max(0.6, best_ratio))
            if ratio > 0.6 and ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)

    if not best_match:
        await message.reply(f"You do not own a card matching <b>{command.args}</b>.", parse_mode=ParseMode.HTML)
        return

    matched_cid, matched_data = best_match
    if matched_cid in db["users"][user_id].get("star_purchases", []):
        await message.reply("🌟 <b>Star cards cannot be gifted.</b>", parse_mode=ParseMode.HTML)
        return
    if is_first_card_bound(db["users"][user_id], matched_cid):
        await message.reply(FIRST_CARD_MSG, parse_mode=ParseMode.HTML)
        return
    global_data    = db["global_cards"].get(matched_cid, {})
    display_rarity = format_rarity(matched_data["rarity"])

    caption = (
        "<b>「 GIFT CARD ぁ 」\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"Character : </b>{matched_data['name']}\n"
        f"<b>Rarity :</b> {display_rarity}\n\n"
        f"<blockquote><b>⤿ Are you sure you want to gift this to {get_mention(target_user.id, target_user.first_name)}?</b></blockquote>"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🎁 Yes, Gift Card", callback_data=f"cfgift_{user_id}_{target_id}_{matched_cid}")],
        [InlineKeyboardButton(text="Cancel", callback_data=f"cancel_action_{user_id}")]
    ])
    await message.reply_photo(
        photo=global_data.get("file_id"), caption=caption,
        reply_markup=kb, parse_mode=ParseMode.HTML, has_spoiler=True
    )


@main_router.callback_query(F.data.startswith("cfgift_"))
async def confirm_gift_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return

    parts     = cq.data.split("_", 3)
    sender_id = parts[1]
    target_id = parts[2]
    card_id   = parts[3]
    user_id   = str(cq.from_user.id)

    if user_id != sender_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    now = time.time()

    db = load_db()

    # Double-check daily counts on execution
    today = config.get_shop_rotation_seed()

    # Sender daily count check and robust normalization
    sender_gift_data = db["users"][user_id].setdefault("daily_gifts", {})
    if not isinstance(sender_gift_data, dict):
        db["users"][user_id]["daily_gifts"] = {"date": today, "sent": 0, "received": 0}
        sender_gift_data = db["users"][user_id]["daily_gifts"]
    else:
        if sender_gift_data.get("date") != today:
            sender_gift_data["date"] = today
            sender_gift_data["sent"] = 0
            sender_gift_data["received"] = 0
        else:
            if "sent" not in sender_gift_data: sender_gift_data["sent"] = 0
            if "received" not in sender_gift_data: sender_gift_data["received"] = 0

    if uid_int not in ADMIN_IDS and sender_gift_data["sent"] >= DAILY_GIFT_SEND_LIMIT:
        await cq.answer("Daily sending limit reached!", show_alert=True)
        return

    # Receiver daily count check and robust normalization
    receiver_gift_data = db["users"][target_id].setdefault("daily_gifts", {})
    if not isinstance(receiver_gift_data, dict):
        db["users"][target_id]["daily_gifts"] = {"date": today, "sent": 0, "received": 0}
        receiver_gift_data = db["users"][target_id]["daily_gifts"]
    else:
        if receiver_gift_data.get("date") != today:
            receiver_gift_data["date"] = today
            receiver_gift_data["sent"] = 0
            receiver_gift_data["received"] = 0
        else:
            if "sent" not in receiver_gift_data: receiver_gift_data["sent"] = 0
            if "received" not in receiver_gift_data: receiver_gift_data["received"] = 0

    if int(target_id) not in ADMIN_IDS and receiver_gift_data["received"] >= DAILY_GIFT_RECEIVE_LIMIT:
        await cq.answer("Recipient daily receipt limit reached!", show_alert=True)
        return

    my_cards = db["users"].get(user_id, {}).get("cards", {})

    if card_id not in my_cards or my_cards[card_id]["amount"] <= 0:
        await cq.answer("You don't own this card anymore!", show_alert=True)
        return

    if card_id in db["users"][user_id].get("star_purchases", []):
        await cq.answer("🌟 Star cards cannot be gifted.", show_alert=True)
        return
    if is_first_card_bound(db["users"][user_id], card_id):
        await cq.answer("🔒 Your First Card can't be gifted.", show_alert=True)
        return

    if _check_action_cooldown(f"gift_{user_id}"):
        await cq.answer("⏳ Please wait a moment before gifting again.", show_alert=True)
        return

    card_data = my_cards[card_id]
    my_cards[card_id]["amount"] -= 1
    if my_cards[card_id]["amount"] <= 0:
        del my_cards[card_id]
        if db["users"][user_id].get("special_card") == card_id:
            db["users"][user_id]["special_card"] = None

    target_cards = db["users"][target_id].setdefault("cards", {})
    if card_id not in target_cards:
        target_cards[card_id] = {"name": card_data["name"], "rarity": card_data["rarity"], "amount": 0}
    target_cards[card_id]["amount"] += 1

    # We now increment parameters for both admins and regular users to show accurate visual tracking
    sender_gift_data["sent"] += 1
    receiver_gift_data["received"] += 1

    rarity_normalized = format_rarity(card_data["rarity"])
    target_name_for_log = db["users"][target_id].get("name", "User")
    chat_title = cq.message.chat.title or "Private DM"
    log_action(db, user_id, {
        "type": "gift_sent", "card_name": card_data["name"], "rarity": rarity_normalized,
        "cp_id": target_id, "cp_name": target_name_for_log,
        "chat_id": cq.message.chat.id, "chat_title": chat_title,
    })
    log_action(db, target_id, {
        "type": "gift_received", "card_name": card_data["name"], "rarity": rarity_normalized,
        "cp_id": user_id, "cp_name": cq.from_user.first_name,
        "chat_id": cq.message.chat.id, "chat_title": chat_title,
    })

    await check_and_reward_referral(target_id, db)
    save_db()

    target_name    = db["users"][target_id].get("name", "User")
    display_rarity = format_rarity(card_data["rarity"])

    caption = (
        f"<b>「 CARD GIFTED 🎁 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"You successfully gifted <b>{card_data['name']}</b> [{display_rarity}] to {get_mention(target_id, target_name)}!\n\n"
        f"📊 Daily Gifts Sent: <b>{sender_gift_data['sent']}/{DAILY_GIFT_SEND_LIMIT}</b>"
    )
    await cq.message.edit_caption(caption=caption, parse_mode=ParseMode.HTML, reply_markup=None)
    await cq.answer("🎁 Gift sent successfully!")


# ==========================================
# /trade CARD-FOR-CARD TRADING SYSTEM
# ==========================================
def _find_card_match(query: str, pool: dict):
    """Requires an EXACT (case-insensitive, whitespace-trimmed) full card
    name match against a {cid: cdata} pool.

    Trade previously reused the fuzzy/partial matcher shared with /gift and
    /burn, but that caused false matches whenever two cards shared a common
    substring — e.g. typing "Goku" could silently resolve to "Ultra Instinct
    Goku" (or vice versa) instead of the plain "Goku" card. Trades move real
    inventory both ways, so we require the full, exact name here rather than
    guessing which card was meant.
    """
    query = query.strip().lower()
    for cid, cdata in pool.items():
        if cdata.get("amount", 0) <= 0:
            continue
        if cdata["name"].strip().lower() == query:
            return (cid, cdata)
    return None


async def _expire_trade(trade_id: str):
    await asyncio.sleep(TRADE_EXPIRY_SECS)
    trade = active_trades.get(trade_id)
    if not trade or trade.get("status") != "pending":
        return
    trade["status"] = "expired"
    try:
        await bot.edit_message_text(
            chat_id=trade["chat_id"], message_id=trade["message_id"],
            text="<b>「 TRADE EXPIRED ⌛ 」</b>\n━━━━━━━━━━━━━━━━━\nThis trade offer went unanswered and has expired.",
            parse_mode=ParseMode.HTML
        )
    except Exception:
        pass
    active_trades.pop(trade_id, None)


@main_router.message(Command("trade"))
async def trade_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if not message.reply_to_message or not message.reply_to_message.from_user:
        await message.reply("Reply to a user's message to propose a trade.", parse_mode=ParseMode.HTML)
        return

    target_user = message.reply_to_message.from_user
    if target_user.is_bot:
        await message.reply("You cannot trade with bots.", parse_mode=ParseMode.HTML)
        return
    if str(target_user.id) == str(message.from_user.id):
        await message.reply("You cannot trade with yourself.", parse_mode=ParseMode.HTML)
        return

    if not command.args or "|" not in command.args:
        await message.reply(
            "<b>Usage:</b> <code>/trade your card name | their card name</code>\n"
            "<i>Reply to the user you want to trade with.</i>",
            parse_mode=ParseMode.HTML
        )
        return

    raw_my, raw_their = command.args.split("|", 1)
    my_query    = raw_my.strip().lower()
    their_query = raw_their.strip().lower()
    if not my_query or not their_query:
        await message.reply(
            "<b>Usage:</b> <code>/trade your card name | their card name</code>",
            parse_mode=ParseMode.HTML
        )
        return

    user_id   = str(message.from_user.id)
    target_id = str(target_user.id)

    # Trade cooldown (non-admins) — 1 minute between offers
    now = time.time()
    if uid_int not in ADMIN_IDS:
        last_trade = _trade_cooldowns.get(user_id, 0)
        if now - last_trade < TRADE_COOLDOWN_SECS:
            rem = int(TRADE_COOLDOWN_SECS - (now - last_trade))
            await message.reply(f"⏳ <b>Trade cooldown active!</b>\nPlease wait <b>{rem}s</b> before offering another trade.", parse_mode=ParseMode.HTML)
            return

    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    db = ensure_user(target_id, target_user.first_name, target_user.username)

    my_cards    = db["users"][user_id].get("cards", {})
    their_cards = db["users"][target_id].get("cards", {})

    if not my_cards:
        await message.reply("You don't own any cards yet!", parse_mode=ParseMode.HTML)
        return
    if not their_cards:
        await message.reply(f"{get_mention(target_id, target_user.first_name)} doesn't own any cards yet!", parse_mode=ParseMode.HTML)
        return

    my_match    = _find_card_match(my_query, my_cards)
    their_match = _find_card_match(their_query, their_cards)

    if not my_match:
        await message.reply(
            f"You don't own a card named exactly <b>{raw_my.strip()}</b>.\n"
            f"<i>Trades need the full card name (e.g. \"Ultra Instinct Goku\", not just \"Goku\").</i>",
            parse_mode=ParseMode.HTML
        )
        return
    if not their_match:
        await message.reply(
            f"{get_mention(target_id, target_user.first_name)} doesn't own a card named exactly <b>{raw_their.strip()}</b>.\n"
            f"<i>Trades need the full card name (e.g. \"Ultra Instinct Goku\", not just \"Goku\").</i>",
            parse_mode=ParseMode.HTML
        )
        return

    my_cid, my_cdata       = my_match
    their_cid, their_cdata = their_match

    if my_cid in db["users"][user_id].get("star_purchases", []):
        await message.reply("🌟 <b>Star cards cannot be traded.</b>", parse_mode=ParseMode.HTML)
        return
    if their_cid in db["users"][target_id].get("star_purchases", []):
        await message.reply(
            f"🌟 <b>{their_cdata['name']}</b> is a Star card and cannot be traded.",
            parse_mode=ParseMode.HTML
        )
        return
    if is_first_card_bound(db["users"][user_id], my_cid):
        await message.reply(FIRST_CARD_MSG, parse_mode=ParseMode.HTML)
        return
    if is_first_card_bound(db["users"][target_id], their_cid):
        await message.reply(
            f"🔒 <b>{their_cdata['name']}</b> is the other player's bound First Card and cannot be traded.",
            parse_mode=ParseMode.HTML
        )
        return

    my_rarity    = format_rarity(my_cdata["rarity"])
    their_rarity = format_rarity(their_cdata["rarity"])

    if not _trade_rarities_compatible(my_rarity, their_rarity):
        await message.reply(
            "<b>Invalid trade!</b>\n\n"
            "🃏 <b>Basic</b> can trade for 🃏 Basic / ⚓ Elite\n"
            "⚓ <b>Elite</b> can trade for 🃏 Basic / ⚓ Elite\n"
            "❄️ <b>Divine</b> can trade for ❄️ Divine only",
            parse_mode=ParseMode.HTML
        )
        return

    trade_id = uuid.uuid4().hex[:12]
    active_trades[trade_id] = {
        "initiator_id": user_id, "initiator_name": message.from_user.first_name,
        "target_id": target_id, "target_name": target_user.first_name,
        "my_cid": my_cid, "their_cid": their_cid,
        "status": "pending", "created": now,
    }

    caption = (
        "<b>「 TRADE OFFER 🔄 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"{get_mention(user_id, message.from_user.first_name)} wants to trade with {get_mention(target_id, target_user.first_name)}!\n\n"
        f"Offering ― <b>{my_cdata['name']}</b> [{my_rarity}]\n"
        f"Wants ― <b>{their_cdata['name']}</b> [{their_rarity}]\n\n"
        f"{get_mention(target_id, target_user.first_name)} choose your actions !"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="✅ Accept", callback_data=f"trd_acc_{trade_id}"),
            InlineKeyboardButton(text="❌ Decline", callback_data=f"trd_dec_{trade_id}")
        ]
    ])
    sent = await message.reply(caption, reply_markup=kb, parse_mode=ParseMode.HTML)
    active_trades[trade_id]["message_id"] = sent.message_id
    active_trades[trade_id]["chat_id"]    = sent.chat.id

    if uid_int not in ADMIN_IDS:
        _trade_cooldowns[user_id] = now

    asyncio.create_task(_expire_trade(trade_id))


@main_router.callback_query(F.data.startswith("trd_acc_"))
async def accept_trade_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return

    trade_id = cq.data.split("trd_acc_", 1)[1]
    trade = active_trades.get(trade_id)
    if not trade or trade.get("status") != "pending":
        await cq.answer("This trade offer is no longer active.", show_alert=True)
        return

    if str(uid_int) != trade["target_id"]:
        await cq.answer("This trade offer is not for you!", show_alert=True)
        return

    if _check_action_cooldown(f"trade_{trade['target_id']}"):
        await cq.answer("⏳ Please wait a moment before responding again.", show_alert=True)
        return

    db = load_db()
    sender_id, target_id = trade["initiator_id"], trade["target_id"]
    my_cid, their_cid = trade["my_cid"], trade["their_cid"]

    sender_cards = db["users"].get(sender_id, {}).get("cards", {})
    target_cards = db["users"].get(target_id, {}).get("cards", {})

    # Re-validate ownership at accept-time — inventories may have changed since the offer was made
    if my_cid not in sender_cards or sender_cards[my_cid].get("amount", 0) <= 0 or \
       their_cid not in target_cards or target_cards[their_cid].get("amount", 0) <= 0:
        trade["status"] = "cancelled"
        active_trades.pop(trade_id, None)
        await cq.answer("One of the cards is no longer available!", show_alert=True)
        try:
            await cq.message.edit_text(
                "<b>「 TRADE CANCELLED 」</b>\n━━━━━━━━━━━━━━━━━\nOne of the cards is no longer available.",
                parse_mode=ParseMode.HTML
            )
        except Exception:
            pass
        return

    # Star cards can never be traded (re-checked here in case it was bought after the offer)
    if my_cid in db["users"].get(sender_id, {}).get("star_purchases", []) or \
       their_cid in db["users"].get(target_id, {}).get("star_purchases", []):
        trade["status"] = "cancelled"
        active_trades.pop(trade_id, None)
        await cq.answer("🌟 Star cards cannot be traded.", show_alert=True)
        try:
            await cq.message.edit_text(
                "<b>「 TRADE CANCELLED 」</b>\n━━━━━━━━━━━━━━━━━\n🌟 Star cards cannot be traded.",
                parse_mode=ParseMode.HTML
            )
        except Exception:
            pass
        return

    if is_first_card_bound(db["users"].get(sender_id, {}), my_cid) or \
       is_first_card_bound(db["users"].get(target_id, {}), their_cid):
        trade["status"] = "cancelled"
        active_trades.pop(trade_id, None)
        await cq.answer("🔒 A bound First Card cannot be traded.", show_alert=True)
        try:
            await cq.message.edit_text(
                "<b>「 TRADE CANCELLED 」</b>\n━━━━━━━━━━━━━━━━━\n🔒 A bound First Card cannot be traded.",
                parse_mode=ParseMode.HTML
            )
        except Exception:
            pass
        return

    my_data    = dict(sender_cards[my_cid])
    their_data = dict(target_cards[their_cid])

    # Remove offered card from sender, add it to target
    sender_cards[my_cid]["amount"] -= 1
    if sender_cards[my_cid]["amount"] <= 0:
        del sender_cards[my_cid]
        if db["users"][sender_id].get("special_card") == my_cid:
            db["users"][sender_id]["special_card"] = None
    target_cards.setdefault(my_cid, {"name": my_data["name"], "rarity": my_data["rarity"], "amount": 0})
    target_cards[my_cid]["amount"] += 1

    # Remove requested card from target, add it to sender
    target_cards[their_cid]["amount"] -= 1
    if target_cards[their_cid]["amount"] <= 0:
        del target_cards[their_cid]
        if db["users"][target_id].get("special_card") == their_cid:
            db["users"][target_id]["special_card"] = None
    sender_cards.setdefault(their_cid, {"name": their_data["name"], "rarity": their_data["rarity"], "amount": 0})
    sender_cards[their_cid]["amount"] += 1

    chat_title = cq.message.chat.title or "Private DM"
    log_action(db, sender_id, {
        "type": "trade_sent", "card_name": my_data["name"], "rarity": format_rarity(my_data["rarity"]),
        "cp_id": target_id, "cp_name": db["users"][target_id].get("name", "User"),
        "chat_id": cq.message.chat.id, "chat_title": chat_title,
    })
    log_action(db, target_id, {
        "type": "trade_sent", "card_name": their_data["name"], "rarity": format_rarity(their_data["rarity"]),
        "cp_id": sender_id, "cp_name": db["users"][sender_id].get("name", "User"),
        "chat_id": cq.message.chat.id, "chat_title": chat_title,
    })
    save_db()
    await config.flush_db_now()

    trade["status"] = "completed"
    active_trades.pop(trade_id, None)

    my_rarity_disp    = format_rarity(my_data["rarity"])
    their_rarity_disp = format_rarity(their_data["rarity"])

    caption = (
        "<b>「 TRADE COMPLETED ✅ 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        f"{get_mention(sender_id, trade['initiator_name'])} traded away <b>{my_data['name']}</b> [{my_rarity_disp}]\n"
        f"{get_mention(target_id, trade['target_name'])} traded away <b>{their_data['name']}</b> [{their_rarity_disp}]\n\n"
        f"Trade Successfully completed !"
    )
    try:
        await cq.message.edit_text(caption, parse_mode=ParseMode.HTML)
    except Exception:
        pass
    await cq.answer("🔄 Trade completed!")

    # ── Public Trade Log ──────────────────────────────────────────────────
    my_emoji    = my_rarity_disp.split()[-1]
    their_emoji = their_rarity_disp.split()[-1]
    log_text = (
        "⇄ <b>CARD TRADE COMPLETED</b>\n\n"
        f"<b>FROM:</b> {sender_id}\n"
        f"<b>CARD:</b> {my_data['name']} {my_emoji}\n\n"
        f"<b>TO:</b> {target_id}\n"
        f"<b>CARD:</b> {their_data['name']} {their_emoji}"
    )
    try:
        await bot.send_message(
            chat_id=config.PUBLIC_LOG_GROUP_ID,
            text=log_text,
            message_thread_id=config.LOG_THREAD_TRADE,
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        print(f"[LOG] Failed to send public trade log to Topic {config.LOG_THREAD_TRADE}: {e}")


@main_router.callback_query(F.data.startswith("trd_dec_"))
async def decline_trade_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id

    trade_id = cq.data.split("trd_dec_", 1)[1]
    trade = active_trades.get(trade_id)
    if not trade or trade.get("status") != "pending":
        await cq.answer("This trade offer is no longer active.", show_alert=True)
        return

    # Either side can back out of a pending offer
    if str(uid_int) not in (trade["target_id"], trade["initiator_id"]):
        await cq.answer("This trade offer is not for you!", show_alert=True)
        return

    trade["status"] = "declined"
    active_trades.pop(trade_id, None)

    try:
        await cq.message.edit_text(
            "<b>「 TRADE DECLINED ❌ 」</b>\n━━━━━━━━━━━━━━━━━\nThis trade offer was declined.",
            parse_mode=ParseMode.HTML
        )
    except Exception:
        pass
    await cq.answer("Trade declined.")



# ==========================================
# GLOBAL CANCELLATION & CLOSE HANDLERS
# ==========================================
@main_router.callback_query(F.data.startswith("cancel_action_"))
async def cancel_action_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    owner_id = cq.data[len("cancel_action_"):]
    if str(uid_int) != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    try:
        await cq.message.edit_caption(caption="Action cancelled.", reply_markup=None)
    except Exception:
        await cq.message.edit_text("Action cancelled.", reply_markup=None)
    await cq.answer()


@main_router.callback_query(F.data.startswith("close_msg"))
async def close_msg_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    parts = cq.data.split("|")
    if len(parts) > 1:
        owner_id = parts[1]
        if str(uid_int) != owner_id:
            await cq.answer("This menu is not for you!", show_alert=True)
            return

    try:
        await cq.message.delete()
    except Exception:
        pass
    await cq.answer()



# ==========================================
# /sortcards INTERFACE PRESETS
# ==========================================
@main_router.message(Command("sortcards"))
async def sort_cards(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    user_id      = str(message.from_user.id)
    db           = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    current_sort = db["users"][user_id].get("sort_pref", "default").title()

    text = (
        f"<b>「 SORTING ぁ 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"🌟 Rarity  — Divine → Elite → Basic\n"
        f"🔤 Name    — A → Z\n"
        f"📦 Amount  — Most owned first\n"
        f"🔄 Default — Claim order\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"<b>Current sorting order </b>- {current_sort}"
    )
    keyboard = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="🌟 Rarity", callback_data=f"setsort_{user_id}_rarity"),
            InlineKeyboardButton(text="🔤 Name",   callback_data=f"setsort_{user_id}_name")
        ],
        [
            InlineKeyboardButton(text="📦 Amount",  callback_data=f"setsort_{user_id}_amount"),
            InlineKeyboardButton(text="🔄 Default", callback_data=f"setsort_{user_id}_default")
        ]
    ])
    await message.reply(text, reply_markup=keyboard, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("setsort_"))
async def set_sort_cb(callback_query: CallbackQuery):
    uid_int = callback_query.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await callback_query.answer("🔇 You are currently restricted.", show_alert=True)
        return

    parts    = callback_query.data.split("_")
    owner_id = parts[1]
    mode     = parts[2]
    if str(callback_query.from_user.id) != owner_id: return

    db = load_db()
    db["users"][owner_id]["sort_pref"] = mode
    save_db()
    await callback_query.answer(f"✅ Sorting order saved: {mode.title()}")

    text = (
        f"<b>「 SORTING ぁ 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"🌟 Rarity  — Divine → Elite → Basic\n"
        f"🔤 Name    — A → Z\n"
        f"📦 Amount  — Most owned first\n"
        f"🔄 Default — Claim order\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"<b>Current sorting order </b>- {mode.title()}"
    )
    await callback_query.message.edit_text(text, reply_markup=callback_query.message.reply_markup, parse_mode=ParseMode.HTML)


# ==========================================
# /profile ENGINE PARSER DESIGN LAYOUTS
# ==========================================
async def _build_profile_payload(from_user):
    """Builds the /profile text, keyboard, and banner image for a given
    Telegram user. Shared by the /profile command and the "Back" button
    on the banner picker, so both always render an identical card.
    `from_user` is an aiogram User object — Message.from_user and
    CallbackQuery.from_user both satisfy this, exposing the same fields."""
    uid_int  = from_user.id
    user_id  = str(uid_int)
    name     = from_user.first_name
    username = from_user.username
    db       = ensure_user(user_id, name, username)
    user_data = db["users"][user_id]
    cards     = user_data.get("cards", {})

    # Total copies owned, broken down by rarity (dupes counted, not just unique cards)
    rarity_counts = {"Divine ❄️": 0, "Elite ⚓": 0, "Basic 🃏": 0}
    for cdata in cards.values():
        r = format_rarity(cdata.get("rarity", ""))
        if r in rarity_counts:
            rarity_counts[r] += cdata.get("amount", 0)
    total_cards = sum(rarity_counts.values())

    shards = user_data.get("nexus_shards", 0)

    sorted_users = sorted(db["users"].items(), key=lambda x: len(x[1].get("cards", {})), reverse=True)
    rank = 9999
    for i, (uid, udata) in enumerate(sorted_users):
        if uid == user_id:
            rank = i + 1
            break

    now = time.time()

    # Global (ghost) ban status — reuses is_ghost_banned() which also auto-clears expired bans
    is_gbanned_now = is_ghost_banned(uid_int)
    if is_gbanned_now:
        meta = config.gban_meta.get(uid_int, {})
        expires_at = meta.get("expires_at")
        if expires_at:
            remaining = expires_at - now
            gban_line = f"{is_gbanned_now} [Wait : {format_wait_mmss(remaining)} min]"
        else:
            gban_line = f"{is_gbanned_now} [Permanent]"
    else:
        gban_line = f"{is_gbanned_now}"

    is_shadow_banned_now = bool(int(user_id) in config.shadow_banned and config.shadow_banned[int(user_id)] > now)
    if is_shadow_banned_now:
        remaining = config.shadow_banned[int(user_id)] - now
        shadow_ban_line = f"{is_shadow_banned_now} [Wait : {format_wait_mmss(remaining)} min]"
    else:
        shadow_ban_line = f"{is_shadow_banned_now}"

    full_name  = from_user.full_name
    first_name = name
    safe_full_name  = str(full_name).replace("<", "&lt;").replace(">", "&gt;")
    safe_first_name = str(first_name).replace("<", "&lt;").replace(">", "&gt;")
    name_link = f'<a href="tg://user?id={user_id}">{safe_full_name}</a>'

    profile_text = (
        "<b>「 𝗡𝗘𝗫𝗨𝗦 : 𝗣𝗥𝗢𝗙𝗜𝗟𝗘 ぁ」</b>\n\n"
        f"<b>Name</b> - {name_link}\n"
        f"<b>ID</b> - {safe_first_name} [{user_id}]\n\n"
        f"<b>Total Shards</b> - {shards} 💠\n"
        f"<b>Total Cards</b> - {total_cards}\n"
        f"• <b>Total Divine</b> - {rarity_counts['Divine ❄️']}\n"
        f"• <b>Total Elite</b> - {rarity_counts['Elite ⚓']}\n"
        f"• <b>Total Basic</b> - {rarity_counts['Basic 🃏']}\n"
        f"<b>Global Rank</b> - #{rank}\n\n"
        f"<b>Global Ban</b> - {gban_line}\n"
        f"<b>Shadow Ban</b> - {shadow_ban_line}"
    )

    keyboard  = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Change Banner", callback_data=f"mb_open|{user_id}"),
        InlineKeyboardButton(text="Close", callback_data=f"close_msg|{user_id}")
    ]])

    # Composite the shared default banner with this user's own profile
    # picture pasted into its circle. Falls back (raw pfp, then text-only)
    # if no default banner is set or the compositing fails.
    try:
        banner_buf = await banners.build_profile_banner(uid_int, first_name)
    except Exception:
        banner_buf = None

    return profile_text, keyboard, banner_buf, user_id


@main_router.message(Command("profile"))
async def view_profile(message: Message):
    profile_text, keyboard, banner_buf, user_id = await _build_profile_payload(message.from_user)
    photo_sent = False

    if banner_buf:
        try:
            photo_file = BufferedInputFile(banner_buf.read(), filename="profile.jpg")
            await smart_reply_photo(message, photo=photo_file, caption=profile_text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
            photo_sent = True
        except Exception:
            pass

    if not photo_sent:
        try:
            file_id = await banners.get_current_profile_photo_file_id(int(user_id), big=False)
            if file_id:
                await smart_reply_photo(message, photo=file_id, caption=profile_text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
                photo_sent = True
        except Exception:
            pass

    if not photo_sent:
        try:
            await smart_reply(message, profile_text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
        except Exception:
            pass


@main_router.callback_query(F.data.startswith("mb_back|"))
async def profile_back_cb(cq: CallbackQuery):
    # "Back" button shown on the banner picker when it was opened from
    # /profile (see banners.py's _show_my_banners origin="profile").
    # Rebuilds the profile card fresh (stats may have changed) and edits
    # it back in place over the banner-picker message.
    owner_id = cq.data.split("|")[1]
    if str(cq.from_user.id) != owner_id:
        await cq.answer("This isn't your profile!", show_alert=True)
        return
    await cq.answer()

    profile_text, keyboard, banner_buf, user_id = await _build_profile_payload(cq.from_user)
    edited = False

    if banner_buf:
        try:
            photo_file = BufferedInputFile(banner_buf.read(), filename="profile.jpg")
            await cq.message.edit_media(
                InputMediaPhoto(media=photo_file, caption=profile_text, parse_mode=ParseMode.HTML),
                reply_markup=keyboard
            )
            edited = True
        except Exception:
            pass

    if not edited:
        try:
            file_id = await banners.get_current_profile_photo_file_id(int(user_id), big=False)
            if file_id:
                await cq.message.edit_media(
                    InputMediaPhoto(media=file_id, caption=profile_text, parse_mode=ParseMode.HTML),
                    reply_markup=keyboard
                )
                edited = True
        except Exception:
            pass

    if not edited:
        try:
            await cq.message.edit_caption(caption=profile_text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
            edited = True
        except Exception:
            pass

    if not edited:
        try:
            await cq.message.edit_text(profile_text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
        except Exception:
            pass


# ==========================================
# /leaderboard WRAPPERS
# ==========================================
LEADERBOARD_SYMBOLS = ["✦", "✧", "❖"] + ["◈"] * 7


_LB_CACHE = {
    "cards":  {"at": 0.0, "n": -1, "top": []},
    "shards": {"at": 0.0, "n": -1, "top": []},
}
LB_CACHE_SECS = 20


def _lb_value(ud: dict, mode: str) -> int:
    # Shards board ranks NORMAL shards only (Redeem Shards are bound to the account, so they don't count).
    return ud.get("nexus_shards", 0) if mode == "shards" else len(ud.get("cards", {}))


def _leaderboard_ranking(db: dict, mode: str = "cards") -> list:
    """Sorting every user on each /leaderboard is slow on a big database; reuse the result briefly."""
    c = _LB_CACHE[mode]
    now = time.time()
    n = len(db["users"])
    if now - c["at"] > LB_CACHE_SECS or c["n"] != n:
        c["top"] = sorted(db["users"].items(), key=lambda x: _lb_value(x[1], mode), reverse=True)
        c["at"], c["n"] = now, n
    return c["top"]


def _build_leaderboard(db: dict, viewer_id: str, mode: str):
    """Returns (text, keyboard) for the Cards or Shards board."""
    top = _leaderboard_ranking(db, mode)
    user_rank = next((i + 1 for i, (uid, _) in enumerate(top) if uid == viewer_id), 0)
    rank_text = f"#{user_rank}" if user_rank > 0 else "Unranked"

    if mode == "shards":
        text = "<b>「 💠 𝗧𝗢𝗣 𝗦𝗛𝗔𝗥𝗗 𝗛𝗢𝗟𝗗𝗘𝗥𝗦 ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n\n"
    else:
        text = "<b>「 🌐 𝗧𝗢𝗣 𝗖𝗔𝗥𝗗 𝗖𝗢𝗟𝗟𝗘𝗖𝗧𝗢𝗥 ぁ 」</b>\n━━━━━━━━━━━━━━━━━\n\n"

    if not top:
        text += "<i>No collectors found yet.</i>\n"
    else:
        for i, (uid, ud) in enumerate(top[:10]):
            sym       = LEADERBOARD_SYMBOLS[i % 10]
            safe_name = str(ud.get("name", "Unknown")).replace("<", "&lt;").replace(">", "&gt;")
            if mode == "shards":
                text += f"{sym} <b>{safe_name}</b> ― 💠 {ud.get('nexus_shards', 0):,}\n"
            else:
                text += f"{sym} <b>{safe_name}</b> ― 🎴 {len(ud.get('cards', {}))}\n"
    text += "\n━━━━━━━━━━━━━━━━━"

    unit = "shards" if mode == "shards" else "cards"
    if user_rank > 1:
        # one more than the player directly above is needed to pass them
        need = max(1, _lb_value(top[user_rank - 2][1], mode) - _lb_value(top[user_rank - 1][1], mode) + 1)
        word = unit[:-1] if need == 1 else unit
        text += f"\n<b>㊌ Need {need:,} {word} to reach next rank</b>"
    elif user_rank == 1:
        text += "\n<b>㊌ You are at the top rank</b>"

    kb = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="Cards",  callback_data=f"lb_view|{viewer_id}|cards",
                                 style=ButtonStyle.PRIMARY if mode == "cards" else None),
            InlineKeyboardButton(text="Shards", callback_data=f"lb_view|{viewer_id}|shards",
                                 style=ButtonStyle.PRIMARY if mode == "shards" else None),
        ],
        [InlineKeyboardButton(text=f"❖ Your Rank - {rank_text}", callback_data="noop")],
        [InlineKeyboardButton(text="Close", callback_data=f"close_msg|{viewer_id}", style=ButtonStyle.DANGER)],
    ])
    return text, kb


@main_router.message(Command("leaderboard", "top"))
async def leaderboard(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    db   = load_db()
    mode = "shards" if (command.args or "").strip().lower().startswith("shard") else "cards"
    text, kb = _build_leaderboard(db, str(uid_int), mode)

    pic = db.get("settings", {}).get("leaderboard_pic")
    if pic: await smart_reply_photo(message, photo=pic, caption=text, reply_markup=kb, parse_mode=ParseMode.HTML)
    else:   await smart_reply(message, text, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("lb_view|"))
async def leaderboard_switch_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    parts = cq.data.split("|")
    if len(parts) != 3 or parts[2] not in ("cards", "shards"):
        await cq.answer()
        return
    if str(uid_int) != parts[1]:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    text, kb = _build_leaderboard(load_db(), str(uid_int), parts[2])
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=text, reply_markup=kb, parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest:
        pass   # "message is not modified" when the same tab is tapped again
    await cq.answer()


# ==========================================
# INLINE BROWSER EXECUTION
# ==========================================
@main_router.inline_query()
async def inline_query_handler(inline_query: InlineQuery):
    uid_int = inline_query.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    query_raw      = inline_query.query.strip()
    target_user_id = str(inline_query.from_user.id)
    query          = ""

    if query_raw.lower().startswith("card_user."):
        rest  = query_raw[len("card_user."):]
        parts = rest.split(maxsplit=1)
        if parts and parts[0].isdigit():
            target_user_id = parts[0]
            query = parts[1].lower() if len(parts) > 1 else ""
        else:
            # "card_user." prefix present but no valid numeric id followed —
            # fall back to treating everything after the prefix as a plain
            # search query against the requester's own collection.
            query = rest.lower()
    else:
        # BUG THIS FIXES: a bare query (no "card_user." prefix), e.g.
        # "@Animenx_bot Goku", was previously discarded entirely — `query`
        # stayed "" so it silently showed the requester's whole unfiltered
        # collection no matter what they typed. Now it's used as-is to
        # search the requester's own collection by card name or anime.
        query = query_raw.lower()

    db           = ensure_user(str(inline_query.from_user.id), inline_query.from_user.first_name, inline_query.from_user.username)
    cards        = db["users"].get(target_user_id, {}).get("cards", {})
    global_cards = db.get("global_cards", {})
    results      = []

    items     = list(cards.items())
    sort_pref = db["users"].get(target_user_id, {}).get("sort_pref", "default")
    if sort_pref == "rarity":   items.sort(key=lambda x: RARITY_ORDER.get(format_rarity(x[1]["rarity"]), 99))
    elif sort_pref == "amount": items.sort(key=lambda x: x[1]["amount"], reverse=True)
    else:                       items.sort(key=lambda x: x[1]["name"].lower())

    # BUG THIS FIXES: previously sliced to the first 50 cards BEFORE
    # applying the search filter, and never told Telegram there were more
    # results to page through. That meant (a) any card past the 50th in
    # sort order was invisible to search no matter the query, and (b) any
    # collection over 50 cards was permanently capped at 50 in inline mode
    # — the rest were unreachable no matter how far you scrolled.
    # Fix: filter first, then paginate the FILTERED list using Telegram's
    # inline offset mechanism so scrolling further actually fetches more.
    if query:
        filtered = [
            (cid, cdata) for cid, cdata in items
            if query in cdata["name"].lower()
            or query in cdata["rarity"].lower()
            or query in global_cards.get(cid, {}).get("anime", "").lower()
        ]
    else:
        filtered = items

    try:
        offset = int(inline_query.offset) if inline_query.offset else 0
    except ValueError:
        offset = 0

    PAGE_SIZE = 50
    page_slice = filtered[offset:offset + PAGE_SIZE]
    next_offset = str(offset + PAGE_SIZE) if offset + PAGE_SIZE < len(filtered) else ""

    for cid, cdata in page_slice:
        full    = global_cards.get(cid, {})
        file_id = full.get("file_id", "")
        if not file_id or len(file_id) < 10: continue

        disp_rarity  = format_rarity(cdata["rarity"])
        user_name    = db["users"].get(target_user_id, {}).get("name", "User")
        safe_name    = str(user_name).replace("<", "&lt;").replace(">", "&gt;")
        mention      = f'<a href="tg://user?id={target_user_id}">{safe_name}</a>'
        
        caption_text = (
            f"<i><b>Ooooh! Check out {mention}'s card!</b></i>\n\n"
            f"<b>⦿ <i>Character </i>» {cdata['name']} ⟪ {full.get('anime', '?')} ⟫ \n"
            f"⦾ <i>Rarity </i>» {disp_rarity}\n"
            f"⬤ <i>Owned</i>  » x{cdata['amount']}</b>"
            f"{halloween_flex_line(full)}"
        )

        if file_id.startswith("http://") or file_id.startswith("https://"):
            results.append(InlineQueryResultPhoto(id=cid, photo_url=file_id, thumbnail_url=file_id, caption=caption_text, parse_mode=ParseMode.HTML))
        else:
            results.append(InlineQueryResultCachedPhoto(id=cid, photo_file_id=file_id, caption=caption_text, parse_mode=ParseMode.HTML))

    if not results:
        next_offset = ""  # no results at all — don't offer further pagination
        results.append(InlineQueryResultArticle(
            id="empty", title="No cards found",
            description="Try a different search or claim cards first!",
            input_message_content=InputTextMessageContent(
                message_text="No cards match your search. Claim some in the group!",
                parse_mode=ParseMode.HTML
            )
        ))

    try:
        await inline_query.answer(results, cache_time=10, is_personal=True, next_offset=next_offset)
    except Exception as e:
        print(f"[INLINE] Error: {e}")


# ==========================================
# WELCOME CONTROLLERS (/start & /help)
# ==========================================
HELP_CATEGORIES = [
    ("cards",    "Cards"),
    ("economy",  "Economy"),
    ("games",    "Games"),
    ("rewards",  "Rewards"),
    ("ranks",    "Leaderboards"),
    ("other",    "Profile & More"),
]


def _help_page_text(page: str) -> str:
    """Text for one /help page. Built on each call so the /sgive numbers always match the real limits."""
    if page == "cards":
        return (
            "<b>「 COMMANDS - CARDS 」</b>\n\n"
            "<b>⤷ /deck</b> - View your card deck\n"
            "<b>⤷ /flex [name]</b> - Showcase one of your cards\n"
            "<b>⤷ /special [name]</b> - Set your featured card\n"
            "<b>⤷ /sortcards</b> - Change how your deck is sorted\n"
            "<b>⤷ /cardlists</b> - Browse every card by anime\n"
            "<b>⤷ /search [name]</b> - Find a card by name\n"
            "<b>⤷ /data [name]</b> - View a card's details (DM only)\n"
            "<b>⤷ /seize [name]</b> - Grab a dropped card\n"
            "<b>⤷ /gift [name]</b> - Gift a card (reply to a user)\n"
            "<b>⤷ /trade [yours] | [theirs]</b> - Card-for-card trade (reply to a user)\n"
            "<b>⤷ /burn [name]</b> - Burn a card for shards"
        )
    if page == "economy":
        return (
            "<b>「 COMMANDS - ECONOMY 」</b>\n\n"
            "<b>⤷ /shards</b> - Check your shard balance\n"
            f"<b>⤷ /sgive [amount]</b> - Send shards (reply to a user). {SGIVE_MIN_AMOUNT:,} to {SGIVE_MAX_AMOUNT:,} per transfer, "
            f"{max(1, SGIVE_COOLDOWN_SECS // 60)} min cooldown\n"
            "<b>⤷ /store</b> - Online store: daily Basic and Elite cards, plus a Divine on Sundays\n"
            "<b>⤷ /sell [name]</b> - List a card in the Offline Market (account 48+ hours old)\n"
            "<b>⤷ /viewsells</b> - View your Offline Market listings\n"
            "<b>⤷ /stockmarket</b> - Open the stock market"
        )
    if page == "games":
        return (
            "<b>「 COMMANDS - GAMES 」</b>\n\n"
            "<b>⤷ /mines [bet]</b> - Reveal gems and avoid the mines\n"
            "<b>⤷ /webmine</b> - Mines in the Mini App\n"
            "<b>⤷ /tree [bet]</b> - Climb the tree and dodge the snakes\n"
            "<b>⤷ /gcard</b> - Guess the card\n"
            "<b>⤷ /scramble</b> - Put a scrambled card image back together\n"
            "<b>⤷ /webscr</b> - Scramble in the Mini App\n"
            "<b>⤷ /match</b> - Memory match in the Mini App\n"
            "<b>⤷ /versus</b> - Challenge a user to a card battle (reply to them)\n"
            "<b>⤷ /vslive</b> - See live Versus matches\n"
            "<b>⤷ /roll</b> - Bowling, 10 tries (DM only)\n"
            "<b>⤷ /throw</b> - Basketball, 10 tries (DM only)\n\n"
            "<b>Note:</b> <i>Shards from /gcard, /scramble, /match and /versus share one daily cap.</i>"
        )
    if page == "rewards":
        return (
            "<b>「 COMMANDS - REWARDS 」</b>\n\n"
            "<b>⤷ /daily</b> - Claim your daily shards (DM only)\n"
            "<b>⤷ /weekly</b> - Claim weekly shards and a card (DM only)\n"
            "<b>⤷ /airdrop</b> - Open the daily airdrop\n"
            "<b>⤷ /referral</b> - Invite friends and earn rewards (DM only)\n"
            "<b>⤷ /redeem [code]</b> - Redeem a promo code (accounts 25+ days old)\n"
            "<b>⤷ /giftforme</b> - One-time welcome gift for accounts under 10 days old"
        )
    if page == "ranks":
        return (
            "<b>「 COMMANDS - LEADERBOARDS 」</b>\n\n"
            "<b>⤷ /leaderboard</b> - Top card collectors\n"
            "<b>⤷ /leaderboard shards</b> - Top shard holders\n"
            "<b>⤷ /mines_lbd</b> - Mines leaderboard\n"
            "<b>⤷ /tree_lbd</b> - Tree leaderboard\n"
            "<b>⤷ /gcard_lbd</b> - Guess the card leaderboard\n"
            "<b>⤷ /scramble_lbd</b> - Scramble leaderboard\n"
            "<b>⤷ /match_lbd</b> - Memory match leaderboard"
        )
    if page == "other":
        return (
            "<b>「 COMMANDS - PROFILE &amp; MORE 」</b>\n\n"
            "<b>⤷ /profile</b> - View your profile and stats\n"
            "<b>⤷ /mybanners</b> - Browse and set your profile banner\n"
            "<b>⤷ /webdeck</b> - Open your deck in the Mini App\n"
            "<b>⤷ /web</b> - Open all Mini Apps\n"
            "<b>⤷ /guide</b> - Open the bot guide\n"
            "<b>⤷ /qry</b> - Reply to a message to submit it as a question\n"
            "<b>⤷ /setspawn</b> - Set how often cards drop in a group (group admins)"
        )
    # main page
    return (
        "<b>「 COMMANDS 」</b>\n\n"
        "<b>Pick a category below.</b>\n\n"
        "<b>⤷ Cards</b> - view, gift, trade and burn cards\n"
        "<b>⤷ Economy</b> - shards, stores and the stock market\n"
        "<b>⤷ Games</b> - minigames and challenges\n"
        "<b>⤷ Rewards</b> - daily rewards, referrals and codes\n"
        "<b>⤷ Leaderboards</b> - top collectors, shard holders and game ranks\n"
        "<b>⤷ Profile &amp; More</b> - profile, banners, Mini Apps and support\n\n"
        "<b>Cards drop randomly in chats. Type /seize [name] before others to grab them.</b>"
    )


def build_help_text(page: str = "main") -> str:
    return _help_page_text(page)


def build_help_keyboard(owner_id, page: str = "main") -> InlineKeyboardMarkup:
    # Only Close and Back are coloured (danger/red); category buttons stay default.
    close_btn = InlineKeyboardButton(text="Close", callback_data=f"close_msg|{owner_id}", style=ButtonStyle.DANGER)
    if page == "main":
        btns = [InlineKeyboardButton(text=label, callback_data=f"help|{owner_id}|{key}")
                for key, label in HELP_CATEGORIES]
        rows = [btns[i:i + 2] for i in range(0, len(btns), 2)]
        return InlineKeyboardMarkup(inline_keyboard=rows + [[close_btn]])
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Back", callback_data=f"help|{owner_id}|main", style=ButtonStyle.DANGER),
        close_btn,
    ]])


@main_router.message(Command("help"))
async def help_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    db  = load_db()
    pic = db.get("settings", {}).get("help_pic")
    kb  = build_help_keyboard(uid_int)
    if pic: await smart_reply_photo(message, photo=pic, caption=build_help_text(), reply_markup=kb, parse_mode=ParseMode.HTML)
    else:   await smart_reply(message, build_help_text(), reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith("help|"))
async def help_page_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    parts = cq.data.split("|")
    if len(parts) != 3 or parts[2] not in ("main", *[k for k, _ in HELP_CATEGORIES]):
        await cq.answer()
        return
    if str(uid_int) != parts[1]:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    page = parts[2]
    text = build_help_text(page)
    kb   = build_help_keyboard(uid_int, page)
    msg  = cq.message
    visible = len(_html.unescape(re.sub(r"<[^>]+>", "", text)))
    try:
        if msg.photo and visible <= 1000:
            await msg.edit_caption(caption=text, reply_markup=kb, parse_mode=ParseMode.HTML)
        elif msg.photo:
            # Photo captions are capped at 1024 characters, so a long page continues as a plain message.
            await msg.delete()
            await msg.answer(text, reply_markup=kb, parse_mode=ParseMode.HTML)
        else:
            await msg.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest:
        pass
    await cq.answer()


@main_router.callback_query(F.data == "show_help")
async def show_help_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return
    await cq.answer()
    db  = load_db()
    pic = db.get("settings", {}).get("help_pic")
    kb  = build_help_keyboard(uid_int)
    await cq.message.delete()
    if pic: await cq.message.answer_photo(photo=pic, caption=build_help_text(), reply_markup=kb, parse_mode=ParseMode.HTML)
    else:   await cq.message.answer(build_help_text(), reply_markup=kb, parse_mode=ParseMode.HTML)


def build_start_text(user_id: int, first_name: str) -> str:
    safe_name = str(first_name).replace("<", "&lt;").replace(">", "&gt;")
    mention   = f'<a href="tg://user?id={user_id}">{safe_name}</a>'
    return (
        f"<b>Hҽყ {mention} ✨\n\n"
        f"I Aɱ <a href='https://t.me/Animenx_bot'>「 ANIME NEXUS ぁ 」</a> 🍫</b>\n"
        f"━━━━━━━━━━━━━━━━━\n\n"
        f"➜ 🍜 Cσʅʅҽƈƚ   ԃιϝϝҽɾɳƚ Aɳιɱҽ ƈαɾԃʂ 🎴\n"
        f"➜ 🥂 Bυιʅԃ   ყσυɾ υɳιϙυҽ Cαɾԃ Dҽƈƙ ✦\n"
        f"➜ ⛺ Cσɱρҽƚҽ ωιƚԋ ƈσʅʅҽƈƚσɾʂ ɠʅσႦαʅʅყ 🌍\n\n"
        f"╰➤ Tσ υʂҽ ɱҽ, <a href='https://t.me/Animenx_bot?startgroup=true'> αԃԃ   ɱҽ ƚσ   ყσυɾ ɠɾσυρ </a>."
    )


def build_start_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="➕ Aԃԃ Tσ Gɾσυρ", url="https://t.me/Animenx_bot?startgroup=true")],
        [InlineKeyboardButton(text="🌐 Mαιɳ Gɾσυρ", url=config.MAIN_GROUP_LINK),
         InlineKeyboardButton(text="📖 Hҽʅρ", callback_data="show_help")],
        [InlineKeyboardButton(text="WҽႦ", url="https://t.me/Animenx_bot/webdeck")]
    ])


@main_router.message(Command("start"))
async def start_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    # ── Guide deep-link handler ──────────────────────────────────────────────
    # Reached via the "Click here 🪼" button /guide shows in groups.
    if command.args == "guide":
        await _send_guide_miniapp(message)
        return

    # ── Mine web app deep-link handler ───────────────────────────────────────
    # Reached via the "💬 Open in DM" button /webmine shows when run in a group.
    # Deferred import to avoid a circular import (mines.py imports from handlers.py).
    if command.args == "webmine":
        from mines import webmine_cmd
        await webmine_cmd(message)
        return

    # ── Referral deep-link handler ──────────────────────────────────────────
    if command.args and command.args.startswith("ref_"):
        referrer_id = command.args.split("_", 1)[1]
        buyer_id    = str(message.from_user.id)
        db          = load_db()

        if referrer_id != buyer_id and buyer_id not in db.get("users", {}):
            ensure_user(buyer_id,    message.from_user.first_name, message.from_user.username)
            ensure_user(referrer_id, "User")
            db = load_db()

            if not db["users"][buyer_id].get("referred_by"):
                db["users"][buyer_id]["referred_by"] = referrer_id
                save_db()

                buyer_mention = get_mention(buyer_id, message.from_user.first_name)
                try:
                    await bot.send_message(
                        chat_id=int(referrer_id),
                        text=(
                            "<b>「 👥 REFERRAL SYSTEM UPDATE 」</b>\n"
                            "━━━━━━━━━━━━━━━━━\n"
                            f"👤 {buyer_mention} registered with your link!\n"
                            "💡 They'll activate your reward once they seize their first card."
                        ),
                        parse_mode=ParseMode.HTML
                    )
                except Exception:
                    pass

    # ── Offline store deep-link handler ─────────────────────────────────────
    if command.args and command.args.startswith("buy_"):
        lid      = command.args.split("_", 1)[1]
        buyer_id = str(message.from_user.id)
        db       = ensure_user(buyer_id, message.from_user.first_name, message.from_user.username)

        if lid not in db.get("offline_store", {}):
            await smart_reply(message, "This listing does not exist or has already been sold.", parse_mode=ParseMode.HTML)
            return

        listing     = db["offline_store"][lid]
        card_id     = listing["card_id"]
        global_card = db["global_cards"].get(card_id)

        if not global_card:
            await smart_reply(message, "The card for this listing no longer exists.", parse_mode=ParseMode.HTML)
            return

        if listing["seller_id"] == buyer_id:
            await smart_reply(message, "You cannot buy your own listing.", parse_mode=ParseMode.HTML)
            return

        price       = listing["price"]
        rarity_str  = format_rarity(global_card["rarity"])
        rarity_name, _, rarity_icon = rarity_str.rpartition(" ")

        caption = (
            f"<b>「 PURCHASE CONFIRMATION 」\n"
            f"━━━━━━━━━━━━━━━━━\n"
            f"Name :</b> {global_card['name']}\n"
            f"<b>Rarity :</b> {rarity_name}<b>〔{rarity_icon}〕</b>\n"
            f"<b>Anime :</b> {global_card.get('anime', 'Unknown')}\n"
            f"<b>Price :</b> {price} Shards\n\n"
            f"Do you wish to proceed with this purchase?"
        )
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [
                InlineKeyboardButton(text="Confirm", callback_data=f"cboff_{buyer_id}_{lid}"),
                InlineKeyboardButton(text="Cancel", callback_data="cancel_action")
            ]
        ])
        await smart_reply_photo(message, photo=global_card["file_id"], caption=caption, reply_markup=kb, parse_mode=ParseMode.HTML)
        return

    # ── Default start ────────────────────────────────────────────────────────
    db  = load_db()
    pic = db.get("settings", {}).get("start_pic")
    if pic:
        await message.reply_photo(
            photo=pic, caption=build_start_text(message.from_user.id, message.from_user.first_name),
            reply_markup=build_start_keyboard(), parse_mode=ParseMode.HTML
        )
    else:
        await message.reply(
            build_start_text(message.from_user.id, message.from_user.first_name),
            reply_markup=build_start_keyboard(), parse_mode=ParseMode.HTML
        )


@main_router.callback_query(F.data == "show_start")
async def show_start_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return
    await cq.answer()
    db  = load_db()
    pic = db.get("settings", {}).get("start_pic")
    await cq.message.delete()
    if pic: await cq.message.answer_photo(photo=pic, caption=build_start_text(cq.from_user.id, cq.from_user.first_name), reply_markup=build_start_keyboard(), parse_mode=ParseMode.HTML)
    else:   await cq.message.answer(build_start_text(cq.from_user.id, cq.from_user.first_name), reply_markup=build_start_keyboard(), parse_mode=ParseMode.HTML)


# ==========================================
# SHARDS BALANCE (/shards)
# ==========================================
@main_router.message(Command("shards"))
async def shards_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    db     = ensure_user(str(uid_int), message.from_user.first_name, message.from_user.username)
    shards = db["users"][str(uid_int)].get("nexus_shards", 0)
    redeem = get_bonus(db["users"][str(uid_int)])
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Your Shards", url="https://t.me/Animenx_bot/webdeck")]
    ])
    await message.reply(
        f"<b>「 💠 NEXUS SHARDS ぁ 」</b>\n"
        f"━━━━━━━━━━━━━━━━━\n"
        f"<b>Your Current Shards ⦂ {shards} </b>💠 "
        + (f"\n<b>Redeem Shards ⦂ {redeem} </b>💠" if redeem else ""),
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )




# ==========================================
# REFERRAL OVERVIEW MENU (/referral)
# ==========================================
def _referral_main_view(db: dict, user_id: str):
    """Main /referral screen: stats + [Generate My link] / [Rules] [Reward]."""
    ref_count = len(db["users"][user_id].get("referrals", []))

    if ref_count < 5:
        target, reward = 5, "1x Basic Card 🃏 &amp; 200 Shards"
    elif ref_count < 10:
        target, reward = 10, "1x Elite Card ⚓ &amp; 500 Shards"
    elif ref_count < 20:
        target, reward = 20, "1x Divine Card ❄️ &amp; 1500 Shards"
    else:
        target, reward = 20 + (((ref_count - 20) // 20) + 1) * 20, "1x Divine Card ❄️ &amp; 2000 Shards"

    text = (
        "<b>⊕ REFERRAL PROGRAM</b>\n\n"
        "<b>Your Referral Stats:</b>\n"
        f"  ├ Successful Invites: <b>{ref_count}</b>\n"
        f"  ├ Next Milestone: <b>{target}</b> (Reward: {reward})\n"
        f"  └ Progress: <b>{ref_count}/{target}</b>"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Generate My link", callback_data=f"ref_link|{user_id}", style=ButtonStyle.SUCCESS)],
        [
            InlineKeyboardButton(text="Rules",  callback_data=f"ref_rules|{user_id}",  style=ButtonStyle.PRIMARY),
            InlineKeyboardButton(text="Reward", callback_data=f"ref_reward|{user_id}", style=ButtonStyle.PRIMARY),
        ],
    ])
    return text, kb


def _referral_back_kb(user_id: str) -> list:
    return [InlineKeyboardButton(text="Back", callback_data=f"ref_menu|{user_id}", style=ButtonStyle.DANGER)]


@main_router.message(Command("referral", "refer"))
async def referral_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if await _dm_only(message): return

    user_id = str(uid_int)
    db      = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    text, kb = _referral_main_view(db, user_id)
    await message.reply(text, reply_markup=kb, parse_mode=ParseMode.HTML)


@main_router.callback_query(F.data.startswith(("ref_menu|", "ref_link|", "ref_rules|", "ref_reward|")))
async def referral_menu_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    action, _, owner_id = cq.data.partition("|")
    if str(uid_int) != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    user_id = str(uid_int)
    db      = ensure_user(user_id, cq.from_user.first_name, cq.from_user.username)

    if action == "ref_menu":
        text, kb = _referral_main_view(db, user_id)

    elif action == "ref_link":
        bot_info = await bot.me()
        ref_link = f"https://t.me/{bot_info.username}?start=ref_{user_id}"
        text = (
            "<b>⊕ YOUR REFERRAL LINK</b>\n\n"
            f"<code>{ref_link}</code>\n\n"
            "Send this link to new players. Use the buttons below to copy or share it."
        )
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [
                InlineKeyboardButton(text="Copy Link", copy_text=CopyTextButton(text=ref_link), style=ButtonStyle.SUCCESS),
                InlineKeyboardButton(
                    text="Share Link",
                    url=f"https://t.me/share/url?url={ref_link}&text=Join%20the%20Anime%20Nexus%20card%20collection%20adventure!",
                    style=ButtonStyle.PRIMARY
                ),
            ],
            _referral_back_kb(user_id),
        ])

    elif action == "ref_rules":
        text = (
            "<b>⊕ REFERRAL RULES</b>\n\n"
            "◍ Share your link with players who have never started the bot.\n"
            "◍ Each player can only be invited once, and you can't invite yourself.\n"
            "◍ An invite counts once the invited player claims at least 1 card.\n"
            "◍ Rewards are paid automatically when an invite counts."
        )
        kb = InlineKeyboardMarkup(inline_keyboard=[_referral_back_kb(user_id)])

    else:  # ref_reward
        text = (
            "<b>⊕ REFERRAL REWARDS</b>\n\n"
            "◍ Every successful invite: +100 💠 (the invited player gets +50 💠)\n"
            "◍ 5 invites: Basic Card 🃏 + 200 💠\n"
            "◍ 10 invites: Elite Card ⚓ + 500 💠\n"
            "◍ 20 invites: Divine Card ❄️ + 1,500 💠\n"
            "◍ Every 20 invites after that: Divine Card ❄️ + 2,000 💠"
        )
        kb = InlineKeyboardMarkup(inline_keyboard=[_referral_back_kb(user_id)])

    try:
        await cq.message.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest:
        pass
    await cq.answer()


# ==========================================
# PROMOTIONAL CODES ENGINE (/redeem)
# ==========================================
FORCE_JOIN_CHANNEL = config.MAIN_GROUP_USERNAME
FORCE_JOIN_LINK    = config.MAIN_GROUP_LINK

# Everything /redeem requires, in the order the buttons are shown.
# (key, button label, chat to check, join link)
_JOIN_TARGETS = (
    ("main", "Main Group",   config.MAIN_GROUP_USERNAME,   config.MAIN_GROUP_LINK),
    ("news", "News Channel", config.NEWS_CHANNEL_USERNAME, config.NEWS_CHANNEL_LINK),
)

def _get_join_targets() -> list:
    """Live /redeem force-join list as (key, label, chat, link) tuples.
    Nothing saved in the DB = the defaults (main group + news channel).
    Edited with the /forcejoin panel (a_handlers.py)."""
    saved = load_db().get("settings", {}).get("redeem_join_targets")
    if saved is None:
        return list(_JOIN_TARGETS)
    return [(t["key"], t["label"], t["chat"], t["link"]) for t in saved]


def _save_join_targets(targets: list) -> None:
    db = load_db()
    db.setdefault("settings", {})["redeem_join_targets"] = [
        {"key": k, "label": l, "chat": c, "link": ln} for k, l, c, ln in targets
    ]
    save_db()


# Only /seize uses this cache (it fires on every guess in busy groups).
# /redeem ALWAYS does a live check: caching there let users leave the news
# channel and still redeem until the cache expired.
_JOIN_CACHE_TTL = 600  # seconds
_join_cache: dict[tuple, float] = {}


def _status_is_member(member) -> bool:
    """A 'restricted' user is still inside the chat unless is_member is False
    (the old check treated every non-left/kicked status the same way)."""
    st = member.status
    if st in (ChatMemberStatus.LEFT, ChatMemberStatus.KICKED):
        return False
    if st == ChatMemberStatus.RESTRICTED:
        return bool(getattr(member, "is_member", True))
    return True


async def _is_joined(key: str, chat, uid_int: int, use_cache: bool = False):
    """True = joined, False = confirmed not joined, None = could not verify
    (bot not admin / wrong chat / API error). None is kept separate from False
    so a broken lookup is never reported to the user as 'you haven't joined'."""
    now = time.time()
    if use_cache:
        exp = _join_cache.get((key, uid_int))
        if exp and exp > now:
            return True
    for attempt in range(2):
        try:
            member = await bot.get_chat_member(chat, uid_int)
        except TelegramRetryAfter as e:
            await asyncio.sleep(min(e.retry_after, 2))
            continue
        except (TelegramBadRequest, TelegramForbiddenError) as e:
            print(f"[join-check] cannot verify {uid_int} in {chat}: {e}")
            return None
        except Exception as e:
            print(f"[join-check] error for {uid_int} in {chat}: {e}")
            if attempt == 0:
                await asyncio.sleep(0.5)
                continue
            return None
        joined = _status_is_member(member)
        if joined and use_cache:
            if len(_join_cache) > 10000:
                _join_cache.clear()
            _join_cache[(key, uid_int)] = now + _JOIN_CACHE_TTL
        return joined
    return None


async def _missing_joins(uid_int: int) -> list:
    """Targets the user still has to join, as (key, label, link, unverified).
    Joined targets are left out entirely so no button is shown for them."""
    targets = _get_join_targets()
    if not targets:
        return []
    results = await asyncio.gather(*(_is_joined(k, chat, uid_int) for k, _, chat, _ in targets))
    missing = []
    for (key, label, _chat, link), joined in zip(targets, results):
        if joined is True:
            continue
        missing.append((key, label, link, joined is None))
    return missing


async def _redeem_channel_joined(uid_int: int) -> bool:
    """True when the user has joined every required chat."""
    return not await _missing_joins(uid_int)


# /seize lock stays on the main group only. FAILS OPEN on lookup errors (a
# broken check would stop every player in every group from claiming drops);
# only a confirmed 'not joined' blocks.
async def _seize_channel_joined(uid_int: int) -> bool:
    return (await _is_joined("main", config.MAIN_GROUP_USERNAME, uid_int, use_cache=True)) is not False


# Series that the "anycard" promo reward never gives (matched on the letters/digits of the
# anime name, so "Demon Slayer", "demon-slayer" and "Demon Slayer: Kimetsu no Yaiba" all match).
ANYCARD_EXCLUDED_SERIES = ("haikyu", "bleach", "demonslayer", "naruto", "onepiece", "sakamotodays")


def _norm_series(name) -> str:
    return re.sub(r"[^a-z0-9]", "", str(name).lower())


# Built-in promo codes. Each one is written into db["promos"] once (the first time anyone uses /redeem
# after deploy); after that it behaves like a normal promo (/list_promos, /del_promo work on it, and
# deleting it keeps it deleted). Edit here BEFORE deploying; changing it later won't touch a code that's
# already in the database.
# HAPPYNEWYEAR is open for 1 January 2027 only, India time.
_IST = timezone(timedelta(hours=5, minutes=30))

BUILTIN_PROMOS = {
    "HAPPYNEWYEAR": {
        "starts_at":  datetime(2027, 1, 1, tzinfo=_IST).timestamp(),
        "expires_at": datetime(2027, 1, 2, tzinfo=_IST).timestamp(),   # 12:00 AM, start of 2 January
        "max_claims": 1_000_000,   # no practical limit; one claim per user
        "allow_new_players": True,   # accounts under NEW_PLAYER_DAYS can redeem this code
        "footer": "𝑾𝒊𝒔𝒉𝒊𝒏𝒈 𝒚𝒐𝒖 𝒂 𝑯𝒂𝒑𝒑𝒚 𝑵𝒆𝒘 𝒚𝒆𝒂𝒓 !!",
        "rewards": [
            {"type": "shards", "shards": 2027},   # paid as Redeem Shards
            {"type": "banner", "banner_ids": ["17", "18", "19"], "amount": 1},
            {
                "type": "anycard", "rarity": "Divine ❄️", "amount": 1,
                "exclude_ids": ["DB-0513F7", "DB-F23ECD"],
                "exclude_series": ["bleach", "demonslayer", "dragonball", "haikyu", "lookism", "naruto", "onepiece"],
                "exclude_christmas": True,
                "locked_chance": 25,        # 25% locked series, 75% unlocked
                "locked_picks_per_anime": 2,  # only 2 random cards from each locked anime are in the pool
                # Exceptions: these locked series put up to 6 random cards in the pool.
                "locked_picks_override": {"bluearchive": 6, "recordofragnarok": 6, "genshinimpact": 6},
                "locked_dupes": False,      # a locked card is never one the user already owns
                "locked_series_cap": 2,     # a locked series stops dropping after 2 cards, across all players
                "dupe_chance": 40,          # unlocked: 40% give a card the user already owns
                # New players: unlocked series only, with this chance of a Kung Fu Panda card.
                "new_player_series": "kungfupanda",
                "new_player_series_chance": 40,
            },
        ],
    },
}

# Codes that used to be built in. They are deleted from db["promos"] the next time /redeem runs,
# so a copy already saved in the database stops working too.
REMOVED_BUILTIN_PROMOS = ("4KSPECIAL",)


def _seed_builtin_promos(db: dict) -> None:
    promos = db.setdefault("promos", {})
    seeded = db.setdefault("settings", {}).setdefault("seeded_promos", [])
    for code in REMOVED_BUILTIN_PROMOS:
        promos.pop(code, None)
        if code not in seeded:
            seeded.append(code)   # keep it from ever being re-seeded
    for code, data in BUILTIN_PROMOS.items():
        if code not in seeded:
            if code not in promos:
                promos[code] = {**data, "rewards": [dict(r) for r in data["rewards"]], "claimed_by": []}
            seeded.append(code)
        elif code in promos:
            # Keep an already-saved built-in code in step with the rewards written above
            # (claims are left alone).
            promos[code]["rewards"] = [dict(r) for r in data["rewards"]]
            promos[code]["expires_at"] = data["expires_at"]


def _anycard_pool(db: dict, rarity: str | None = None, exclude_ids=(),
                  exclude_series=None, exclude_christmas: bool = False) -> dict:
    """Cards the 'anycard' promo reward can give: the given rarity (any rarity if None), locked or unlocked series, but never
    a star card (starred by any user), a Halloween card, a Diwali card, one of ANYCARD_EXCLUDED_SERIES, or a card ID in
    `exclude_ids` (set per reward, e.g. 4KSPECIAL never gives DB-0513F7)."""
    blocked_ids = {str(x).upper() for x in (exclude_ids or ())}
    star_ids = set()
    for u in db.get("users", {}).values():
        star_ids.update(u.get("star_purchases", []) or [])
    series = ANYCARD_EXCLUDED_SERIES if exclude_series is None else exclude_series
    pool = {}
    for cid, c in db.get("global_cards", {}).items():
        if cid in star_ids or str(cid).upper() in blocked_ids:
            continue
        if rarity and format_rarity(c.get("rarity", "")) != format_rarity(rarity):
            continue
        if c.get("event") or config.is_halloween_card(c) or config.is_diwali_edition_card(c):
            continue
        if exclude_christmas and (c.get("event") == "christmas" or "🎄" in str(c.get("name", ""))):
            continue
        anime = _norm_series(c.get("anime", ""))
        if any(ex in anime for ex in series):
            continue
        pool[cid] = c
    return pool


def _join_prompt(missing: list, uid_int: int):
    """(text, keyboard) for the join gate. Only chats not yet joined get a
    Join button; a Check Again button always sits underneath."""
    rows = [[_join_btn(label, link, key)]
            for key, label, link, _unverified in missing]
    rows.append([_styled_btn("Check Again", f"redeem_recheck_{uid_int}", "success")])
    lines = [
        ("<b>▸ Join all of these chats to redeem promo codes!</b>"
         if len(missing) > 1 else
         f"<b>▸ Join {_html.escape(missing[0][1])} to redeem promo codes!</b>"),
        ""
    ]
    for _key, label, link, _unverified in missing:
        lines.append(f"<b>↳ {_html.escape(label)} :</b> {_html.escape(link.replace('https://', ''))}")
    if any(u for *_, u in missing):
        lines.append("")
        lines.append("<i>I couldn't verify one of these right now. If you already joined, "
                     "wait a few seconds and tap Check Again.</i>")
    lines.append("")
    lines.append("<b>↻ Then tap Check Again or send your /redeem command again.</b>")
    return "\n".join(lines), InlineKeyboardMarkup(inline_keyboard=rows)


@main_router.callback_query(F.data.startswith("redeem_recheck_"))
async def redeem_recheck_cb(cq: CallbackQuery):
    try:
        owner_id = int(cq.data.rsplit("_", 1)[1])
    except ValueError:
        await cq.answer()
        return
    if cq.from_user.id != owner_id:
        await cq.answer("This button is not for you.", show_alert=True)
        return

    missing = await _missing_joins(owner_id)
    if not missing:
        try:
            await cq.message.edit_text(
                "<b>▸ Verified</b>\n\n"
                "You have joined all required chats.\n"
                "<b>↻ Now send</b> <code>/redeem &lt;CODE&gt;</code> <b>to claim your reward.</b>",
                parse_mode=ParseMode.HTML,
                reply_markup=None
            )
        except (TelegramBadRequest, TelegramForbiddenError):
            pass
        await cq.answer("Verified. You can redeem now.")
        return

    text, kb = _join_prompt(missing, owner_id)
    try:
        await cq.message.edit_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)
    except TelegramBadRequest:
        pass  # message identical to what is already shown
    except TelegramForbiddenError:
        pass
    names = " and ".join(label for _k, label, _l, _u in missing)
    await cq.answer(f"You have not joined the {names} yet.", show_alert=True)


# ==========================================
# /redeem FORCE-JOIN SETTINGS (edited from the /forcejoin panel in a_handlers.py)
# ==========================================
def _fj_settings() -> dict:
    return load_db().setdefault("settings", {})


def _get_join_style(key: str) -> str:
    return _fj_settings().get("redeem_join_styles", {}).get(key, "plain")


def _get_join_btn_text(key: str, label: str) -> str:
    return _fj_settings().get("redeem_join_btn", {}).get(key) or f"Join {label}"


def _fj_set_map(name: str, key: str, value) -> None:
    m = _fj_settings().setdefault(name, {})
    if value is None:
        m.pop(key, None)
    else:
        m[key] = value
    save_db()


def _join_btn(label: str, link: str, key: str) -> InlineKeyboardButton:
    """The url 'Join ...' button users see, with the admin's chosen name + colour."""
    kw = {"text": _get_join_btn_text(key, label), "url": link}
    style = _get_join_style(key)
    if style != "plain":
        try:
            return InlineKeyboardButton(**kw, style=style)
        except Exception:
            pass
    return InlineKeyboardButton(**kw)


# ==========================================
# WELCOME GIFT (/giftforme) — new players only, once per account
# ==========================================
@main_router.message(Command("giftforme"))
async def giftforme_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    async def safe_reply(text, **kwargs):
        try:
            await message.reply(text, **kwargs)
        except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
            pass

    user_id = str(uid_int)
    db   = ensure_user(user_id, message.from_user.first_name, message.from_user.username)
    user = db["users"][user_id]

    if user.get("welcome_gift"):
        await safe_reply("<b>Already Claimed</b>\nYou have already claimed your welcome gift.", parse_mode=ParseMode.HTML)
        return
    if not can_claim_welcome_gift(user):
        await safe_reply(
            f"<b>New Players Only</b>\nThe welcome gift is only for accounts under <b>{WELCOME_GIFT_DAYS} days</b> old.",
            parse_mode=ParseMode.HTML
        )
        return

    # Random cards from UNLOCKED series only; Sunday Specials are never given out here.
    locked_lower = [a.lower().strip() for a in db.get("settings", {}).get("locked_animes", [])]
    special_ids  = {str(x) for x in db.get("settings", {}).get("sunday_special_cards", [])}

    def _pool(rarity):
        return {k: v for k, v in db["global_cards"].items()
                if format_rarity(v["rarity"]) == rarity
                and v["anime"].lower().strip() not in locked_lower
                and str(k) not in special_ids}

    divines, elites = _pool("Divine ❄️"), _pool("Elite ⚓")
    if not divines or not elites:
        await safe_reply("⚠️ The welcome gift isn't available right now. Please try again later.", parse_mode=ParseMode.HTML)
        return

    cards = user.setdefault("cards", {})
    def _pick(pool):
        fresh = {k: v for k, v in pool.items() if k not in cards}   # prefer a card they don't own yet
        return random.choice(list((fresh or pool).items()))

    d_id, d_data = _pick(divines)
    e_id, e_data = _pick(elites)

    # Everything below is synchronous (no await) so a double-tap can't claim twice.
    user["welcome_gift"] = int(time.time())
    add_bonus(user, WELCOME_GIFT_SHARDS)
    for cid, cd in ((d_id, d_data), (e_id, e_data)):
        cards.setdefault(cid, {"name": cd["name"], "rarity": cd["rarity"], "amount": 0})["amount"] += 1
        user["total_claimed"] = user.get("total_claimed", 0) + 1
    user["first_card"] = d_id

    banner_name = None
    bid = banners.pick_redeemable_banner_id(db, "r")
    if bid:
        ub = user.setdefault("banners", {})
        ub.setdefault(bid, {"amount": 0})["amount"] += 1
        banner_name = db.get("banners", {}).get(bid, {}).get("name", "Unnamed")

    save_db()
    await check_and_reward_referral(user_id, db)
    log_action(db, user_id, {
        "type": "welcome_gift",
        "redeem_shards": WELCOME_GIFT_SHARDS,
        "divine": d_data["name"],
        "elite": e_data["name"],
        "banner": banner_name,
        "chat_id": message.chat.id,
        "chat_title": message.chat.title or message.chat.first_name or "DM",
    })
    save_db()
    await config.flush_db_now()

    lines = [
        "<b>「 🎁 WELCOME GIFT 」</b>",
        "━━━━━━━━━━━━━━━━━",
        f" • 💠 <b>Redeem Shards:</b> +{WELCOME_GIFT_SHARDS:,}",
        f" • ❄️ <b>{_html.escape(d_data['name'])}</b> (Divine) — <b>Your First Card</b>",
        f" • ⚓ <b>{_html.escape(e_data['name'])}</b> (Elite)",
    ]
    if banner_name:
        lines.append(f" • 🖼️ <b>{_html.escape(str(banner_name))}</b> Banner — check /mybanners")
    lines.append("━━━━━━━━━━━━━━━━━")
    caption = "\n".join(lines)

    try:
        await message.reply_photo(photo=d_data["file_id"], caption=caption, parse_mode=ParseMode.HTML, has_spoiler=True)
    except Exception:
        await safe_reply(caption, parse_mode=ParseMode.HTML)


# ---- /redeem spam protection ------------------------------------------------
SPAM_WINDOW = 20        # seconds
SPAM_USER_LIMIT = 3     # /redeem tries per user per window
SPAM_GROUP_LIMIT = 8    # /redeem tries per group per window
SPAM_GROUP_BLOCK = 60   # seconds a busy group is sent to DM
_redeem_user_hits: dict[int, list] = {}
_redeem_group_hits: dict[int, list] = {}
_redeem_group_blocked: dict[int, float] = {}


async def _redeem_spam_guard(message: Message) -> bool:
    """True when this /redeem should be dropped. A busy group gets one "use DM" notice per block."""
    uid = message.from_user.id
    if uid in ADMIN_IDS:
        return False
    now = time.time()
    hits = [t for t in _redeem_user_hits.get(uid, []) if now - t < SPAM_WINDOW]
    hits.append(now)
    _redeem_user_hits[uid] = hits[-(SPAM_USER_LIMIT + 1):]
    too_fast = len(hits) > SPAM_USER_LIMIT

    if message.chat.type == ChatType.PRIVATE:
        return too_fast

    chat_id = message.chat.id
    if now < _redeem_group_blocked.get(chat_id, 0):
        return True          # notice already sent, stay quiet
    if too_fast:
        return True          # one spammer doesn't count against the whole group
    group = [t for t in _redeem_group_hits.get(chat_id, []) if now - t < SPAM_WINDOW]
    group.append(now)
    _redeem_group_hits[chat_id] = group
    if len(group) <= SPAM_GROUP_LIMIT:
        return False

    # Set before any await so simultaneous messages can't send a second notice.
    _redeem_group_blocked[chat_id] = now + SPAM_GROUP_BLOCK
    _redeem_group_hits[chat_id] = []
    try:
        bot_info = await bot.me()
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="Come here", url=f"https://t.me/{bot_info.username}")]
        ])
        await message.answer(
            "⚠️ <b>Too many redeem commands here.</b>\nPlease use <code>/redeem</code> in the bot's DM.",
            parse_mode=ParseMode.HTML,
            reply_markup=kb
        )
    except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
        pass
    return True


@main_router.message(Command("redeem"))
async def redeem_promo_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if await _redeem_spam_guard(message): return

    # Small local helper: a promo redemption already updated the database by
    # the time most of these replies fire, so a send failure (flood control,
    # or the bot lacking permission to post text in this chat) shouldn't
    # blow up as an unhandled exception — just drop the confirmation text.
    async def safe_reply(text, **kwargs):
        try:
            await message.reply(text, **kwargs)
        except (TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest):
            pass

    # Works in DMs and groups; the channel join gate below applies everywhere.
    # Mandatory channel join gate — checked before anything else so an
    # unjoined user never learns whether their code was even valid.
    missing = await _missing_joins(uid_int)
    if missing:
        # Smart buttons: only chats the user has NOT joined get a button.
        text, kb = _join_prompt(missing, uid_int)
        await safe_reply(text, parse_mode=ParseMode.HTML, reply_markup=kb)
        return

    # New accounts can't redeem promo codes until they are NEW_PLAYER_DAYS old.
    # (Built-in codes marked allow_new_players skip this lock.)
    _ru = load_db().get("users", {}).get(str(uid_int))
    new_player = _ru is None or is_new_player(_ru)
    code_arg = (command.args or "").upper().strip()
    if new_player and not BUILTIN_PROMOS.get(code_arg, {}).get("allow_new_players"):
        _age = account_age_days(_ru) or 0
        _left = max(1, int(NEW_PLAYER_DAYS - _age) + 1)
        _txt = (f"<b>Promo Codes Locked 🔒</b>\nPromo codes unlock once your account is "
                f"<b>{NEW_PLAYER_DAYS} days</b> old (<b>{_left}</b> day{'s' if _left != 1 else ''} left).")
        if _ru is None or can_claim_welcome_gift(_ru):
            _txt += "\n\n🎁 Meanwhile, claim your welcome gift with /giftforme!"
        await safe_reply(_txt, parse_mode=ParseMode.HTML)
        return

    if not command.args:
        await safe_reply("<b>Usage:</b> <code>/redeem &lt;CODE&gt;</code>\nExample: <code>/redeem SUMMERSHARDS</code>", parse_mode=ParseMode.HTML)
        return

    code = command.args.upper().strip()
    db   = load_db()
    _seed_builtin_promos(db)
    promos = db.setdefault("promos", {})

    if code not in promos:
        await safe_reply(
            "<b>Invalid Code</b>\n"
            "That promo code doesn't exist. Check the spelling and try again.",
            parse_mode=ParseMode.HTML
        )
        return

    promo   = promos[code]
    user_id = str(uid_int)

    if user_id in promo.setdefault("claimed_by", []):
        await safe_reply("<b>Already Claimed</b>\nYou have already redeemed this promo code.", parse_mode=ParseMode.HTML)
        return

    # Expired by time (promos made with a days:N option carry an expires_at).
    if promo.get("expires_at") and time.time() > promo["expires_at"]:
        await safe_reply(
            "<b>Code Expired</b>\n"
            "This promo code is no longer valid.",
            parse_mode=ParseMode.HTML
        )
        return

    # Not open yet.
    if promo.get("starts_at") and time.time() < promo["starts_at"]:
        await safe_reply(
            "<b>Code Not Active Yet</b>\n"
            "This promo code can't be redeemed yet. Please try again later.",
            parse_mode=ParseMode.HTML
        )
        return

    # Expired because every claim has been used.
    if len(promo["claimed_by"]) >= promo.get("max_claims", 0):
        await safe_reply(
            "<b>Code Expired</b>\n"
            "This promo code has reached its claim limit and is no longer active.",
            parse_mode=ParseMode.HTML
        )
        return

    ensure_user(user_id, message.from_user.first_name, message.from_user.username)

    rewards_to_process = []
    if "rewards" in promo:
        rewards_to_process = promo["rewards"]
    else:
        legacy_type = promo.get("type", "shards")
        if legacy_type == "shards":
            rewards_to_process = [{"type": "shards", "shards": promo.get("shards", 0)}]
        elif legacy_type == "card":
            rewards_to_process = [{"type": "card", "rarity": promo.get("rarity", "Basic 🃏"), "amount": promo.get("amount", 1)}]

    # If a card reward has nothing to give, stop here so the user keeps their claim.
    for reward in rewards_to_process:
        if reward["type"] != "anycard":
            continue
        check_pool = _anycard_pool(db, reward.get("rarity"), reward.get("exclude_ids"),
                                   reward.get("exclude_series"), reward.get("exclude_christmas", False))
        if new_player and reward.get("new_player_series"):
            locked = [a.lower().strip() for a in db.get("settings", {}).get("locked_animes", [])]
            check_pool = {k: v for k, v in check_pool.items()
                          if v["anime"].lower().strip() not in locked
                          or reward["new_player_series"] in _norm_series(v["anime"])}
        if not check_pool:
            await safe_reply("This reward isn't available right now. Please try again later.")
            return

    shards_awarded  = 0
    cards_awarded   = []
    banners_awarded = []

    locked_animes = db.get("settings", {}).get("locked_animes", [])
    locked_animes_lower = [a.lower().strip() for a in locked_animes]

    for reward in rewards_to_process:
        if reward["type"] == "shards":
            shards_awarded += reward["shards"]
            add_bonus(db["users"][user_id], reward["shards"])

        elif reward["type"] == "card":
            target_rarity = format_rarity(reward["rarity"])
            card_pool     = {k: v for k, v in db.get("global_cards", {}).items()
                             if format_rarity(v["rarity"]) == target_rarity
                             and v["anime"].lower().strip() not in locked_animes_lower}

            if card_pool:
                quantity = reward.get("amount", 1)

                # `quantity` is how many separate cards to draw, not a stack
                # count on one card — card:Divine:2 means two independent
                # pulls (each its own card id, each its own line in the
                # confirmation), the same as running the reward twice. Not
                # "one Divine card x2".
                user_cards = db["users"][user_id].setdefault("cards", {})
                for _ in range(quantity):
                    # 20% chance to allow a duplicate (a card the user already
                    # owns, including ones just drawn earlier in this same
                    # loop). The other 80% of the time, pick from cards they
                    # don't have yet so redeems usually feel like real
                    # progress instead of just stacking a card they already
                    # hold.
                    user_owned_cards = db["users"][user_id].get("cards", {})
                    allow_duplicate  = random.randint(1, 100) <= 20
                    eligible_pool    = card_pool
                    if not allow_duplicate:
                        fresh_pool = {k: v for k, v in card_pool.items() if k not in user_owned_cards}
                        if fresh_pool:
                            eligible_pool = fresh_pool
                        # If they already own every card in this rarity's pool, fall
                        # back to the full pool — a duplicate is unavoidable anyway.

                    card_id, card_data = random.choice(list(eligible_pool.items()))

                    if card_id not in user_cards:
                        user_cards[card_id] = {"name": card_data["name"], "rarity": card_data["rarity"], "amount": 0}
                    user_cards[card_id]["amount"] += 1
                    db["users"][user_id]["total_claimed"] = db["users"][user_id].get("total_claimed", 0) + 1
                    cards_awarded.append((card_data, 1))

        elif reward["type"] == "anycard":
            any_pool = _anycard_pool(db, reward.get("rarity"), reward.get("exclude_ids"),
                                     reward.get("exclude_series"), reward.get("exclude_christmas", False))
            if any_pool:
                user_cards = db["users"][user_id].setdefault("cards", {})
                locked_pool   = {k: v for k, v in any_pool.items() if v["anime"].lower().strip() in locked_animes_lower}
                unlocked_pool = {k: v for k, v in any_pool.items() if k not in locked_pool}
                locked_chance = reward.get("locked_chance", 20)
                per_anime = reward.get("locked_picks_per_anime")
                special = reward.get("new_player_series") if new_player else None
                if special:
                    # New players never draw from locked series.
                    special_pool = {k: v for k, v in any_pool.items() if special in _norm_series(v["anime"])}
                    other_pool = {k: v for k, v in unlocked_pool.items() if k not in special_pool}
                    locked_pool, per_anime = {}, None
                if per_anime:
                    # Chosen at random on first use, then saved so every user draws from the same cards.
                    picks = promo.setdefault("locked_picks", {})
                    by_anime = {}
                    for k, v in locked_pool.items():
                        by_anime.setdefault(_norm_series(v["anime"]), []).append(k)
                    overrides = reward.get("locked_picks_override") or {}
                    for anime_key, ids in by_anime.items():
                        limit = next((n for name, n in overrides.items() if name in anime_key), per_anime)
                        keep = [i for i in picks.get(anime_key, []) if i in ids]
                        rest = [i for i in ids if i not in keep]
                        keep += random.sample(rest, min(max(0, limit - len(keep)), len(rest)))
                        picks[anime_key] = keep
                    chosen = {i for ids in picks.values() for i in ids}
                    locked_pool = {k: v for k, v in locked_pool.items() if k in chosen}
                cap = reward.get("locked_series_cap")
                if cap:
                    given = {}
                    for rec in promo.get("claim_rewards", {}).values():
                        for c in rec["cards"]:
                            if c["locked"]:
                                key = _norm_series(c["anime"])
                                given[key] = given.get(key, 0) + 1
                    locked_pool = {k: v for k, v in locked_pool.items()
                                   if given.get(_norm_series(v["anime"]), 0) < cap}
                for _ in range(reward.get("amount", 1)):
                    if special:
                        use_special = special_pool and (
                            not other_pool or random.randint(1, 100) <= reward.get("new_player_series_chance", 40))
                        unlocked_pool = special_pool if use_special else other_pool
                    if not reward.get("locked_dupes", True):
                        locked_pool = {k: v for k, v in locked_pool.items() if k not in user_cards}
                    if not locked_pool and not unlocked_pool:
                        break
                    # locked_chance % of the time the card comes from a locked series, otherwise from an
                    # unlocked one (falls back to the other side if that side has no cards).
                    if locked_pool and (not unlocked_pool or random.randint(1, 100) <= locked_chance):
                        base_pool = locked_pool
                    else:
                        base_pool = unlocked_pool or locked_pool
                    fresh = {k: v for k, v in base_pool.items() if k not in user_cards}
                    dupe_chance = reward.get("dupe_chance")
                    if dupe_chance is None:
                        # Same duplicate rule as rarity cards: 20% may repeat, otherwise prefer unowned.
                        eligible = base_pool if random.randint(1, 100) <= 20 else (fresh or base_pool)
                    else:
                        # Exact chance of a card the user already owns (needs at least one in the pool).
                        owned = {k: v for k, v in base_pool.items() if k in user_cards}
                        eligible = owned if owned and (not fresh or random.randint(1, 100) <= dupe_chance) else fresh
                    card_id, card_data = random.choice(list(eligible.items()))
                    if card_id not in user_cards:
                        user_cards[card_id] = {"name": card_data["name"], "rarity": card_data["rarity"], "amount": 0}
                    user_cards[card_id]["amount"] += 1
                    db["users"][user_id]["total_claimed"] = db["users"][user_id].get("total_claimed", 0) + 1
                    cards_awarded.append((card_data, 1))

        elif reward["type"] == "banner":
            # The global default is always excluded here — everyone gets it
            # free on /profile already, so nobody should be able to "win"
            # it from a promo. If nothing eligible is left (e.g. the target
            # banner was removed, or only the default remains), this reward
            # is silently skipped rather than falling back to the default.
            if reward.get("banner_ids"):
                # Random pick from the listed banners; try the next one if a banner can't be given.
                choices = random.sample(reward["banner_ids"], len(reward["banner_ids"]))
                target_bid = next((b for b in (banners.pick_redeemable_banner_id(db, c) for c in choices) if b), None)
            else:
                target_bid = banners.pick_redeemable_banner_id(db, reward.get("banner_id", "r"))
            if target_bid:
                user_banners = db["users"][user_id].setdefault("banners", {})
                if target_bid not in user_banners:
                    user_banners[target_bid] = {"amount": 0}
                qty = reward.get("amount", 1)
                user_banners[target_bid]["amount"] += qty
                banner_meta = db.get("banners", {}).get(target_bid, {})
                banners_awarded.append((banner_meta.get("name", "Unnamed"), target_bid, qty))

    promo["claimed_by"].append(user_id)
    # Save what this user got, for the /newstats txt report.
    promo.setdefault("claim_rewards", {})[user_id] = {
        "cards": [
            {"name": c["name"], "anime": c["anime"], "rarity": format_rarity(c["rarity"]),
             "locked": c["anime"].lower().strip() in locked_animes_lower}
            for c, _ in cards_awarded
        ],
        "banners": [f"{bname} (ID {bid}) x{qty}" for bname, bid, qty in banners_awarded],
        "shards": shards_awarded,
    }
    if new_player:
        promo.setdefault("new_claims", []).append(user_id)
    await check_and_reward_referral(user_id, db)
    save_db()

    if shards_awarded > 0:
        log_action(db, user_id, {
            "type": "promo_shards",
            "amount": shards_awarded,
            "code": code,
            "chat_id": message.chat.id,
            "chat_title": message.chat.title or message.chat.first_name or "DM"
        })

    msg_lines = [
        f"<b>「 🎁 PROMO CODE REDEEMED 」</b>",
        f"━━━━━━━━━━━━━━━━━",
        f"🎫 Code: <code>{code}</code>\n",
        f"📦 <b>Acquired Rewards:</b>"
    ]
    if shards_awarded > 0:
        msg_lines.append(f" • 💠 <b>Redeem Shards:</b> +{shards_awarded}")
    for cdata, qty in cards_awarded:
        disp_rarity = format_rarity(cdata["rarity"])
        msg_lines.append(f" • 🎴 <b>{cdata['name']}</b> ({disp_rarity}) x{qty}")
    for bname, bid, qty in banners_awarded:
        msg_lines.append(f" • 🖼️ <b>{bname}</b> Banner (ID {bid}) x{qty} — check /mybanners")
    msg_lines.append("\n━━━━━━━━━━━━━━━━━")
    footer = BUILTIN_PROMOS.get(code, {}).get("footer")
    if footer:
        msg_lines.append(f"<b>{footer}</b>")
    caption = "\n".join(msg_lines)

    if cards_awarded:
        first_card_data = cards_awarded[0][0]
        try:
            await message.reply_photo(photo=first_card_data["file_id"], caption=caption, parse_mode=ParseMode.HTML, has_spoiler=True)
        except Exception:
            await safe_reply(caption, parse_mode=ParseMode.HTML)
    elif banners_awarded:
        first_bid = banners_awarded[0][1]
        banner_meta = db.get("banners", {}).get(first_bid, {})
        photo_ok = bool(banner_meta) and await banners.ensure_banner_file(first_bid, banner_meta)
        if photo_ok:
            try:
                await message.reply_photo(photo=FSInputFile(banner_meta["file_path"]), caption=caption, parse_mode=ParseMode.HTML)
            except Exception:
                await safe_reply(caption, parse_mode=ParseMode.HTML)
        else:
            await safe_reply(caption, parse_mode=ParseMode.HTML)
    else:
        await safe_reply(caption, parse_mode=ParseMode.HTML)


@main_router.message(Command("newstats"))
async def new_year_stats_cmd(message: Message):
    """Admin only: progress of the HAPPYNEWYEAR code."""
    if message.from_user.id not in ADMIN_IDS:
        return
    code = "HAPPYNEWYEAR"
    promo = load_db().get("promos", {}).get(code) or BUILTIN_PROMOS[code]
    total = len(promo.get("claimed_by", []))
    new = len(promo.get("new_claims", []))
    shards = next((r["shards"] for r in promo["rewards"] if r["type"] == "shards"), 0)
    now = time.time()
    if now < promo.get("starts_at", 0):
        status, left = "Not started", promo["starts_at"] - now
        left_label = "Opens in"
    elif now <= promo.get("expires_at", now):
        status, left = "Live", promo.get("expires_at", now) - now
        left_label = "Ends in"
    else:
        status, left, left_label = "Ended", 0, "Ends in"
    hours, mins = divmod(int(left) // 60, 60)
    lines = [
        "<b>「 NEW YEAR REDEEM STATS 」</b>",
        "━━━━━━━━━━━━━━━━━",
        f"Code: <code>{code}</code>",
        f"Status: <b>{status}</b>",
    ]
    if status != "Ended":
        lines.append(f"{left_label}: <b>{hours}h {mins}m</b>")
    lines += [
        f"Total redeemed: <b>{total:,}</b>",
        f"New players: <b>{new:,}</b>",
        f"Older players: <b>{total - new:,}</b>",
        f"Redeem Shards given: <b>{total * shards:,}</b>",
    ]
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="📄 Generate TXT", callback_data="newstats_txt")
    ]])
    await message.reply("\n".join(lines), parse_mode=ParseMode.HTML, reply_markup=kb)


@main_router.callback_query(F.data == "newstats_txt")
async def new_year_stats_txt_cb(cq: CallbackQuery):
    """Admin only: txt of who got what from HAPPYNEWYEAR, locked-series pulls first."""
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Admins only.", show_alert=True)
        return
    db = load_db()
    promo = db.get("promos", {}).get("HAPPYNEWYEAR", {})
    claimed = promo.get("claimed_by", [])
    if not claimed:
        await cq.answer("No one has redeemed yet.", show_alert=True)
        return
    await cq.answer("Generating...")

    records = promo.get("claim_rewards", {})
    rich, normal, unknown = [], [], []
    for uid in claimed:
        user = db.get("users", {}).get(uid, {})
        name = user.get("first_name") or user.get("name") or "Unknown"
        username = user.get("username")
        who = f"{name}{f' (@{username})' if username else ''} | ID {uid}"
        rec = records.get(uid)
        if rec is None:
            unknown.append(who)
            continue
        cards = ", ".join(
            f"{c['name']} [{c['anime']}] {c['rarity']}{' (LOCKED)' if c['locked'] else ''}"
            for c in rec["cards"]) or "no card"
        entry = (f"{who}\n   Card: {cards}\n"
                 f"   Banner: {', '.join(rec['banners']) or 'none'}\n"
                 f"   Redeem Shards: {rec['shards']}")
        (rich if any(c["locked"] for c in rec["cards"]) else normal).append(entry)

    out = ["HAPPYNEWYEAR REWARD REPORT",
           f"Total: {len(claimed)} | Rich: {len(rich)} | Normal: {len(normal)} | Not recorded: {len(unknown)}"]
    for title, entries in (("RICH REWARD (locked series card)", rich), ("NORMAL REWARD", normal),
                           ("REDEEMED BEFORE TRACKING (reward not recorded)", unknown)):
        if entries:
            out += ["", f"===== {title} =====", ""]
            out += [f"{i}. {e}" for i, e in enumerate(entries, 1)]

    doc = BufferedInputFile("\n".join(out).encode("utf-8"), filename="newyear_rewards.txt")
    await cq.message.answer_document(doc)


# ==========================================
# CARD LOOKUP + OWNERSHIP SEARCH (/search)
# ==========================================
WHOOWNS_COST = 200            # price when you own the card yourself
WHOOWNS_COST_UNOWNED = 400    # price when you don't own it
SEARCH_COOLDOWN_SECS = 5      # per-user /search cooldown (admins exempt)
_search_cooldowns: dict[int, float] = {}


def _find_owned_card(db: dict, user_id: str, query: str):
    """Fuzzy-matches a query against cards the user themself owns."""
    query      = query.lower().strip()
    user_cards = db["users"].get(user_id, {}).get("cards", {})
    best_match = None
    best_ratio = 0.0

    for cid, cdata in user_cards.items():
        if cdata.get("amount", 0) <= 0:
            continue
        name_lower = cdata["name"].lower()
        if query == name_lower:
            return cid
        if query in name_lower:
            ratio = 0.8 + (len(query) / len(name_lower)) * 0.1
            if ratio > best_ratio:
                best_ratio = ratio
                best_match = cid
        else:
            ratio = _ratio_if(query, name_lower, max(0.6, best_ratio))
            if ratio > 0.6 and ratio > best_ratio:
                best_ratio = ratio
                best_match = cid

    return best_match


def _get_owners(db: dict, card_id: str):
    """Returns a list of (user_id, name, amount) for every user owning the card, sorted by amount desc."""
    owners = [
        (uid, udata.get("name", "Unknown"), udata["cards"][card_id].get("amount", 0))
        for uid, udata in db.get("users", {}).items()
        if card_id in udata.get("cards", {}) and udata["cards"][card_id].get("amount", 0) > 0
    ]
    owners.sort(key=lambda x: x[2], reverse=True)
    return owners


def _build_card_lookup_caption(global_card: dict, owned_amount=None) -> str:
    """owned_amount: None = no status line (used by the owner-list header),
    0 = not owned, N>0 = owned N copies."""
    display_rarity = format_rarity(global_card["rarity"])
    status_line = ""
    if owned_amount is not None:
        status = f"Owned ×{owned_amount}" if owned_amount > 0 else "Not owned"
        status_line = f"⦿ <i>Status</i> » {status}\n"
    return (
        "<b>「 Card Lookup 🔍 」\n"
        "<blockquote>╺╺╺╺╺╺╺╺╺╺╺╺╺╺╺</blockquote>\n"
        f"⦿ <i>Character </i>» {global_card['name']} ⟪ {global_card['anime']} ⟫\n"
        f"⦾ <i>Rarity</i> » {display_rarity}\n"
        f"{status_line}"
        "<blockquote>╺╺╺╺╺╺╺╺╺╺╺╺╺╺╺</blockquote></b>"
    )


def _user_owned_amount(db: dict, user_id: str, card_id: str) -> int:
    entry = db.get("users", {}).get(user_id, {}).get("cards", {}).get(card_id)
    if not isinstance(entry, dict):
        return 0
    try:
        return max(0, int(entry.get("amount", 0)))
    except (TypeError, ValueError):
        return 0


SEARCH_MAX_MATCHES = 6


def _search_blocked_series(db: dict) -> set:
    """Hidden series only. Locked-drop series (/lock_drop) ARE searchable."""
    settings = db.get("settings", {})
    blocked = {a.lower().strip() for a in settings.get("hidden_animes", [])}
    return blocked


def _fz_norm(text: str) -> str:
    """Lowercase, strip accents, turn punctuation into spaces, collapse whitespace.
    "Satōru  Gojō!" -> "satoru gojo"."""
    text = unicodedata.normalize("NFKD", str(text)).lower()
    out = []
    for ch in text:
        if unicodedata.combining(ch):
            continue
        out.append(ch if ch.isalnum() else " ")
    return " ".join("".join(out).split())


def _fz_token_score(qt: str, nt: str) -> float:
    """How well one query word matches one name word (0..1)."""
    if qt == nt:
        return 1.0
    if nt.startswith(qt):
        # prefix: "gok" -> "goku". Very short prefixes are weak evidence.
        return 0.9 if len(qt) >= 3 else 0.5
    if len(qt) >= 3 and qt in nt:
        return 0.75
    if len(qt) >= 4 and qt.startswith(nt) and len(nt) >= 3:
        return 0.7                      # user typed extra letters: "gokuu" vs "goku"
    if len(qt) >= 3 and len(nt) >= 3:   # typo tolerance only for real words
        r = _ratio_if(qt, nt, 0.8)
        if r >= 0.8:
            return r * 0.85
    return 0.0


def _fz_score(query: str, name: str) -> float:
    """Score a card name against a search query. 0 = no match.
    >= 100 exact, ~1.0 strong match, ~0.6 weak match.

    Handles: accents/punctuation, any word order ("satoru gojo"), partial
    words ("gok"), one-word searches for multi-word names ("goku" ->
    "Son Goku"), and typos ("nezuku")."""
    q = _fz_norm(query)
    n = _fz_norm(name)
    if not q or not n:
        return 0.0
    if q == n:
        return 100.0

    qtoks, ntoks = q.split(), n.split()

    # --- word-by-word matching: every query word must match some name word ---
    used, scores = set(), []
    for qt in qtoks:
        best, best_i = 0.0, -1
        for i, nt in enumerate(ntoks):
            if i in used:
                continue
            sc = _fz_token_score(qt, nt)
            if sc > best:
                best, best_i = sc, i
        if best_i >= 0:
            used.add(best_i)
        scores.append(best)

    token_score = 0.0
    if scores and min(scores) > 0:
        avg = sum(scores) / len(scores)
        coverage = min(1.0, len(qtoks) / len(ntoks))
        token_score = avg * (0.85 + 0.15 * coverage)
        if n.startswith(q):
            token_score = min(0.99, token_score + 0.05)   # typed the beginning of the name
        elif q in n:
            token_score = min(0.99, token_score + 0.03)

    # --- whole-string typo tolerance (handles run-together / mangled spelling) ---
    sm = difflib.SequenceMatcher
    whole = max(
        _ratio_if(q, n, 0.72),
        _ratio_if(" ".join(sorted(qtoks)), " ".join(sorted(ntoks)), 0.72),   # word order ignored
        _ratio_if(q.replace(" ", ""), n.replace(" ", ""), 0.72),             # spacing ignored
    )
    whole_score = whole * 0.9 if whole >= 0.72 else 0.0

    return max(token_score, whole_score)


def _search_blocked_for(db: dict, user_id: str) -> set:
    """Series this user must NOT be able to find unless they own the card.
    Admins are exempt (they can see every card through /check anyway)."""
    try:
        if int(user_id) in ADMIN_IDS:
            return set()
    except (TypeError, ValueError):
        pass
    return _search_blocked_series(db)


SEARCH_MIN_SCORE = 0.6      # a "real" match
SEARCH_LOOSE_SCORE = 0.4    # last-resort filler when there are too few real matches


def _find_search_matches(db: dict, user_id: str, query: str, limit: int = SEARCH_MAX_MATCHES):
    """Fuzzy-searches the WHOLE card pool and returns up to `limit` card ids,
    best match first. The list is topped up to `limit` whenever the pool
    allows it:
      1. real name matches (score >= SEARCH_MIN_SCORE), best first
      2. cards whose ANIME matches the query ("dragon ball" -> its cards)
      3. other cards from the same anime as the best real matches
      4. loosely similar names (score >= SEARCH_LOOSE_SCORE)
    Cards in hidden or locked series are only findable by people who already
    own them, so unreleased art can't be pulled out through /search. On equal
    scores, cards the user owns come first."""
    blocked = _search_blocked_for(db, user_id)
    q_norm = _fz_norm(query)

    pool = []   # (cid, name, anime, owned)
    for cid, cdata in db.get("global_cards", {}).items():
        owned = _user_owned_amount(db, user_id, cid) > 0
        anime = str(cdata.get("anime", ""))
        if not owned and anime.lower().strip() in blocked:
            continue
        name = str(cdata.get("name", ""))
        if not name:
            continue
        pool.append((cid, name, anime, owned))

    result, seen = [], set()

    def add(cids):
        for cid in cids:
            if cid not in seen and len(result) < limit:
                seen.add(cid)
                result.append(cid)

    # 1) real name matches
    real = []
    for cid, name, anime, owned in pool:
        sc = _fz_score(query, name)
        if sc >= SEARCH_MIN_SCORE:
            real.append((sc, owned, name.lower(), cid, anime))
    real.sort(key=lambda x: (-x[0], not x[1], x[2]))
    add(x[3] for x in real)
    if len(result) >= limit:
        return result

    # 2) the query names an anime
    by_anime = []
    for cid, name, anime, owned in pool:
        sc = _fz_score(query, anime)
        if sc >= SEARCH_MIN_SCORE:
            by_anime.append((sc, owned, name.lower(), cid))
    by_anime.sort(key=lambda x: (-x[0], not x[1], x[2]))
    add(x[3] for x in by_anime)

    # 3) same anime as the best real matches (closest match's anime first)
    for _, _, _, _, anime in real:
        same = sorted(
            ((not owned, name.lower(), cid) for cid, name, a, owned in pool if a == anime),
        )
        add(x[2] for x in same)
        if len(result) >= limit:
            return result

    # 4) loosely similar names
    if len(result) < limit and q_norm:
        loose = []
        for cid, name, anime, owned in pool:
            if cid in seen:
                continue
            n_norm = _fz_norm(name)
            best = max(
                _ratio_if(q_norm, n_norm, SEARCH_LOOSE_SCORE),
                max((_ratio_if(q_norm, t, SEARCH_LOOSE_SCORE) for t in n_norm.split()), default=0.0),
            )
            if best >= SEARCH_LOOSE_SCORE:
                loose.append((best, owned, name.lower(), cid))
        loose.sort(key=lambda x: (-x[0], not x[1], x[2]))
        add(x[3] for x in loose)

    return result


def _find_search_card(db: dict, user_id: str, query: str):
    """Best single match (kept for any caller that only wants one card)."""
    matches = _find_search_matches(db, user_id, query, limit=1)
    return matches[0] if matches else None


async def _send_search_card(message: Message, db: dict, user_id: str, card_id: str):
    global_data  = db["global_cards"][card_id]
    owned_amount = _user_owned_amount(db, user_id, card_id)
    price        = WHOOWNS_COST if owned_amount > 0 else WHOOWNS_COST_UNOWNED
    caption      = _build_card_lookup_caption(global_data, owned_amount)
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=f"🌐 𝗪𝗵𝗼 𝗼𝘄𝗻? ({price} 💠)", callback_data=f"whoowns_{user_id}_{card_id}")]
    ])

    # Cards the user doesn't own get the same treatment as /data: not
    # forwardable/savable and removed after DATA_CARD_AUTODELETE_SECS.
    unowned = owned_amount <= 0
    try:
        sent = await message.reply_photo(
            photo=global_data.get("file_id"),
            caption=caption,
            reply_markup=kb,
            parse_mode=ParseMode.HTML,
            has_spoiler=True,
            protect_content=unowned
        )
    except Exception:
        sent = await message.reply(caption, reply_markup=kb, parse_mode=ParseMode.HTML, protect_content=unowned)

    if unowned:
        asyncio.create_task(_autodelete_data_card(sent.chat.id, sent.message_id))


@main_router.message(Command("search"))
async def search_card_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if not command.args:
        await message.reply("<b>Usage:</b> <code>/search &lt;card name&gt;</code>\nExample: <code>/search Makima</code>", parse_mode=ParseMode.HTML)
        return

    # Cooldown — this fuzzy-matches the whole card pool, so keep it from being spammed.
    now = time.time()
    if uid_int not in ADMIN_IDS:
        wait = SEARCH_COOLDOWN_SECS - (now - _search_cooldowns.get(uid_int, 0))
        if wait > 0:
            await message.reply(f"Please wait {int(wait) + 1}s before searching again.", parse_mode=ParseMode.HTML)
            return
        if len(_search_cooldowns) > 5000:
            _search_cooldowns.clear()
        _search_cooldowns[uid_int] = now

    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)

    from html import escape as _esc
    matches = _find_search_matches(db, user_id, command.args)
    if not matches:
        await message.reply(f"No card found matching <b>{_esc(command.args)}</b>.", parse_mode=ParseMode.HTML)
        return

    # Always show the results list (max SEARCH_MAX_MATCHES), even for an exact
    # name or a single hit. Names are shown whether or not the user owns the card.
    lines, buttons = ["<b>Multiple cards found</b>\n"], []
    for i, cid in enumerate(matches, start=1):
        cd = db["global_cards"][cid]
        amt = _user_owned_amount(db, user_id, cid)
        status = f"Owned ×{amt}" if amt > 0 else "Not owned"
        lines.append(
            f"{i}) <b>{_esc(str(cd.get('name', 'Card')))}</b> — "
            f"{format_rarity(cd.get('rarity', 'Common'))} · <i>{_esc(str(cd.get('anime', 'Unknown')))}</i> · {status}"
        )
        buttons.append(InlineKeyboardButton(text=str(i), callback_data=f"srchpick_{user_id}_{cid}"))

    rows = [buttons[i:i + 2] for i in range(0, len(buttons), 2)]  # 1 2 / 3 4 / 5 6
    await message.reply(
        "\n".join(lines),
        reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
        parse_mode=ParseMode.HTML
    )


@main_router.callback_query(F.data.startswith("srchpick_"))
async def search_pick_cb(cq: CallbackQuery):
    _, owner_id, cid = cq.data.split("_", 2)
    if str(cq.from_user.id) != owner_id:
        await cq.answer("This isn't your menu.", show_alert=True)
        return

    db = ensure_user(owner_id, cq.from_user.first_name, cq.from_user.username)
    gcard = db.get("global_cards", {}).get(cid)
    if not gcard:
        await cq.answer("This card no longer exists.", show_alert=True)
        return

    # Re-apply the hidden/locked-series rule in case it changed since the picker was shown.
    owned = _user_owned_amount(db, owner_id, cid) > 0
    if not owned and str(gcard.get("anime", "")).lower().strip() in _search_blocked_for(db, owner_id):
        await cq.answer("This card is unavailable.", show_alert=True)
        return

    await cq.answer()
    target = cq.message.reply_to_message or cq.message
    await _send_search_card(target, db, owner_id, cid)
    try:
        await cq.message.delete()
    except Exception:
        pass


DATA_CARD_AUTODELETE_SECS = 60


def _find_global_card(db: dict, query: str):
    """Fuzzy-matches a query against every card in the global pool, regardless of ownership."""
    query      = query.lower().strip()
    best_match = None
    best_ratio = 0.0

    for cid, cdata in db.get("global_cards", {}).items():
        name_lower = cdata["name"].lower()
        if query == name_lower:
            return cid
        if query in name_lower:
            ratio = 0.8 + (len(query) / len(name_lower)) * 0.1
            if ratio > best_ratio:
                best_ratio = ratio
                best_match = cid
        else:
            ratio = _ratio_if(query, name_lower, max(0.6, best_ratio))
            if ratio > 0.6 and ratio > best_ratio:
                best_ratio = ratio
                best_match = cid

    return best_match


def _build_data_caption(global_card: dict) -> str:
    display_rarity = format_rarity(global_card["rarity"])
    return (
        "<b>╭─────〔 Card Data 〕─────╮</b>\n\n"
        f"<b>⦿ Character » </b>{global_card['name']} ⟪ {global_card['anime']} ⟫\n"
        f"<b>⦾ Rarity » </b>{display_rarity}"
    )


async def _autodelete_data_card(chat_id: int, msg_id: int):
    await asyncio.sleep(DATA_CARD_AUTODELETE_SECS)
    try:
        await bot.delete_message(chat_id, msg_id)
    except Exception:
        pass


@main_router.message(Command("data"))
async def data_card_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if message.chat.type != ChatType.PRIVATE:
        bot_info = await bot.me()
        dm_link = f"https://t.me/{bot_info.username}"
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="Come here", url=dm_link)]
        ])
        await message.reply(
            "🔒 This command can only be used in the bot's DM.",
            parse_mode=ParseMode.HTML,
            reply_markup=kb
        )
        return

    if not command.args:
        await message.reply("<b>Usage:</b> <code>/data &lt;card name&gt;</code>\nExample: <code>/data Makima</code>", parse_mode=ParseMode.HTML)
        return

    db = load_db()
    card_id = _find_global_card(db, command.args)
    if not card_id:
        await message.reply(f"No card found matching <b>{command.args}</b>.", parse_mode=ParseMode.HTML)
        return

    global_data = db["global_cards"][card_id]
    caption = _build_data_caption(global_data)

    try:
        sent = await message.reply_photo(
            photo=global_data.get("file_id"),
            caption=caption,
            parse_mode=ParseMode.HTML,
            protect_content=True,
            has_spoiler=True
        )
    except Exception:
        sent = await message.reply(caption, parse_mode=ParseMode.HTML, protect_content=True)

    asyncio.create_task(_autodelete_data_card(sent.chat.id, sent.message_id))


@main_router.callback_query(F.data.startswith("whoowns_"))
async def who_owns_cb(cq: CallbackQuery):
    parts          = cq.data.split("_", 2)
    searcher_id    = parts[1]
    card_id        = parts[2]

    if str(cq.from_user.id) != searcher_id:
        await cq.answer("This isn't your search!", show_alert=True)
        return

    db          = load_db()
    global_card = db.get("global_cards", {}).get(card_id)
    if not global_card:
        await cq.answer("This card no longer exists.", show_alert=True)
        return

    user_data = db["users"].get(searcher_id, {})
    balance   = user_data.get("nexus_shards", 0)
    # Price is decided here, from real ownership at click time (not from the
    # button label), so it can't be dodged with a stale message.
    searcher_owns = _user_owned_amount(db, searcher_id, card_id) > 0
    price = WHOOWNS_COST if searcher_owns else WHOOWNS_COST_UNOWNED
    if balance < price:
        await cq.answer(f"You need {price} 💠 Shards to check owners. You have {balance} 💠.", show_alert=True)
        return

    owners = _get_owners(db, card_id)
    if not owners:
        await cq.answer("Nobody owns this card yet!", show_alert=True)
        return

    # Build the owner list as its own text message rather than stuffing it
    # into the photo caption — Telegram caps photo captions at 1024 chars,
    # and with enough owners that limit gets blown past, edit_caption throws,
    # and (since shards were deducted first) the user was charged for a
    # list that never rendered. Text messages allow up to 4096 chars, so
    # paginate defensively at a much higher owner count instead.
    OWNERS_PER_MSG = 50   # lower than before: each line now also carries a user ID
    # Name, user ID (tap to copy) and amount.
    from html import escape as _esc
    owner_lines_all = [
        f"{_esc(str(name))} (<code>{_esc(str(uid))}</code>) - {amount}"
        for uid, name, amount in owners
    ]

    header = _build_card_lookup_caption(global_card)
    chunks = []
    for i in range(0, len(owner_lines_all), OWNERS_PER_MSG):
        chunk_lines = owner_lines_all[i:i + OWNERS_PER_MSG]
        chunks.append("\n".join(chunk_lines))

    try:
        # Remove the button but leave the original caption/text untouched —
        # this never risks a length error since we're not rewriting the caption.
        await cq.message.edit_reply_markup(reply_markup=None)

        async def _send_owner_msg(text: str):
            # The search photo for an unowned card deletes itself, so the
            # reply target can be gone by now — fall back to a plain send.
            try:
                return await cq.message.reply(text, parse_mode=ParseMode.HTML)
            except TelegramBadRequest:
                return await bot.send_message(cq.message.chat.id, text, parse_mode=ParseMode.HTML)

        sent_msgs = []
        first_text = f"{header}\n\n👥 <b>{len(owners)} owner(s):</b>\n{chunks[0]}"
        sent_msgs.append(await _send_owner_msg(first_text))
        for chunk in chunks[1:]:
            sent_msgs.append(await _send_owner_msg(chunk))

        # Owner lists for cards the user doesn't own vanish like the card
        # preview does (same delay as /data).
        if not searcher_owns:
            for m in sent_msgs:
                asyncio.create_task(_autodelete_data_card(m.chat.id, m.message_id))
    except Exception as e:
        print(f"[WHOOWNS] Failed to deliver owner list for {card_id}: {e}")
        await cq.answer("Something went wrong showing the owner list — you weren't charged.", show_alert=True)
        return

    # Only deduct shards after the list has actually been delivered.
    db["users"][searcher_id]["nexus_shards"] = balance - price
    save_db()
    await cq.answer(f"{price} 💠 Shards deducted.")


# ==========================================
# USER CARD BROWSER (/cardlists)
# Anime -> Rarity -> owned/not-owned card names. Same hashing trick as the
# admin /cards browser (anime names can be long/contain "|", so callback_data
# carries a short stable hash instead of the raw title).
# ==========================================
import hashlib as _cl_hashlib

def _cl_anime_hash_key(anime_name: str) -> str:
    return _cl_hashlib.md5(anime_name.encode("utf-8")).hexdigest()[:12]


def _cl_anime_key_lookup(db: dict, anime_key: str):
    cards = db.get("global_cards", {})
    anime_titles = set(c["anime"] for c in cards.values())
    for anime in anime_titles:
        if _cl_anime_hash_key(anime) == anime_key:
            return anime
    return None


CARDLISTS_PER_PAGE = 10  # laid out as 4 + 4 + 2 button rows
CARDLISTS_IMAGE = "https://i.ibb.co/tPsCGwzD/file-0000000067688211aafc9d276d2f5216.png"


async def _cl_show(event, text: str, markup, edit: bool = False):
    """Renders every /cardlists screen as a photo message with CARDLISTS_IMAGE.
    Falls back to plain text if the caption would exceed Telegram's 1024 limit or
    the image can't be sent. Old text-only cardlists messages are replaced by a photo."""
    use_photo = len(text) <= 1024
    if isinstance(event, CallbackQuery):
        msg = event.message
        if edit:
            try:
                if msg.photo and use_photo:
                    await msg.edit_caption(caption=text, reply_markup=markup, parse_mode=ParseMode.HTML)
                    return
                if (not msg.photo) and (not use_photo):
                    await msg.edit_text(text, reply_markup=markup, parse_mode=ParseMode.HTML)
                    return
            except TelegramBadRequest as e:
                if "not modified" in str(e).lower():
                    return
            # photo <-> text switch (or edit refused): replace the message
            try:
                await msg.delete()
            except Exception:
                pass
            try:
                if use_photo:
                    await bot.send_photo(msg.chat.id, photo=CARDLISTS_IMAGE, caption=text, reply_markup=markup, parse_mode=ParseMode.HTML)
                else:
                    await bot.send_message(msg.chat.id, text, reply_markup=markup, parse_mode=ParseMode.HTML)
            except Exception:
                await bot.send_message(msg.chat.id, text, reply_markup=markup, parse_mode=ParseMode.HTML)
            return
        target = msg
    else:
        target = event
    try:
        if use_photo:
            await target.reply_photo(photo=CARDLISTS_IMAGE, caption=text, reply_markup=markup, parse_mode=ParseMode.HTML)
            return
    except Exception:
        pass
    await target.reply(text, reply_markup=markup, parse_mode=ParseMode.HTML)


def _cl_close_btn(owner_id) -> InlineKeyboardButton:
    return InlineKeyboardButton(text="✕ Close", callback_data=f"close_msg|{owner_id}", style=ButtonStyle.DANGER)


async def _show_cardlists_anime_page(event, edit=False, page=0, owner_id=None):
    if owner_id is None:
        owner_id = event.from_user.id

    db = load_db()
    cards = db.get("global_cards", {})
    hidden_animes = db.get("settings", {}).get("hidden_animes", [])
    hidden_lower = [a.lower().strip() for a in hidden_animes]
    anime_titles = sorted(
        a for a in set(c["anime"] for c in cards.values())
        if a.lower().strip() not in hidden_lower
    )

    # Event sections are numbered entries at the top of the list: (label, callback_data)
    entries = [
        ("Halloween 🎃", f"cl_ev|{owner_id}|hw|0"),
        ("Diwali 🪔", f"cl_ev|{owner_id}|dw|0"),
        ("Christmas 🎄", f"cl_ev|{owner_id}|xm|0"),
    ] + [(a, f"cl_an|{owner_id}|{_cl_anime_hash_key(a)}") for a in anime_titles]

    total = len(entries)
    total_pages = max(1, (total - 1) // CARDLISTS_PER_PAGE + 1)
    if page >= total_pages: page = total_pages - 1
    if page < 0: page = 0

    start = page * CARDLISTS_PER_PAGE
    end = min(start + CARDLISTS_PER_PAGE, total)
    sliced = entries[start:end]

    lines = []
    for i, (label, _) in enumerate(sliced):
        idx = start + i + 1
        connector = "╰─" if i == len(sliced) - 1 else "├─"
        lines.append(f"{connector} [{idx}] {label}")

    text = (
        "<b>「 Anime List 🪐 」\n"
        "━━━━━━━━━━━━━━━━━\n"
        + "\n".join(lines) +
        "\n━━━━━━━━━━━━━━━━━\n"
        f"<blockquote>Page {page+1}/{total_pages}</blockquote></b>"
    )

    # Number buttons laid out 4 + 4 + 2
    number_buttons = [
        InlineKeyboardButton(text=str(start + i + 1), callback_data=data)
        for i, (_, data) in enumerate(sliced)
    ]
    rows = []
    for chunk_size in (4, 4, 2):
        if not number_buttons: break
        rows.append(number_buttons[:chunk_size])
        number_buttons = number_buttons[chunk_size:]

    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(text="« Prev", callback_data=f"cl_page|{owner_id}|{page-1}", style=ButtonStyle.PRIMARY))
    if end < total:
        nav.append(InlineKeyboardButton(text="Next »", callback_data=f"cl_page|{owner_id}|{page+1}", style=ButtonStyle.PRIMARY))
    if nav:
        rows.append(nav)
    rows.append([_cl_close_btn(owner_id)])

    markup = InlineKeyboardMarkup(inline_keyboard=rows)
    await _cl_show(event, text, markup, edit=edit)


def _cl_find_anime(db: dict, query: str):
    """Fuzzy-resolves a typed anime name to the exact title stored in
    global_cards. Exact match first, then substring, then similarity ratio —
    same approach _find_owned_card uses for card names. Anime hidden via
    /hide are excluded so they can't be reached by typing the name directly."""
    cards = db.get("global_cards", {})
    hidden_lower = [a.lower().strip() for a in db.get("settings", {}).get("hidden_animes", [])]
    anime_titles = sorted(
        a for a in set(c["anime"] for c in cards.values())
        if a.lower().strip() not in hidden_lower
    )
    query_lower = query.lower().strip()

    for anime in anime_titles:
        if anime.lower() == query_lower:
            return anime

    best_match, best_ratio = None, 0.0
    for anime in anime_titles:
        anime_lower = anime.lower()
        if query_lower in anime_lower:
            ratio = 0.8 + (len(query_lower) / len(anime_lower)) * 0.1
        else:
            ratio = difflib.SequenceMatcher(None, query_lower, anime_lower).ratio()
        if ratio > best_ratio:
            best_ratio = ratio
            best_match = anime

    return best_match if best_ratio > 0.6 else None


@main_router.message(Command("cardlists"))
async def cardlists_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if command.args:
        db = load_db()
        anime_name = _cl_find_anime(db, command.args)
        if not anime_name:
            await message.reply(f"No anime matching <b>{command.args}</b> was found.", parse_mode=ParseMode.HTML)
            return
        await _show_cardlists_rarity_picker(message, anime_name)
        return

    await _show_cardlists_anime_page(message)


@main_router.callback_query(F.data.startswith("cl_page|"))
async def cardlists_page_cb(cq: CallbackQuery):
    if is_ghost_banned(cq.from_user.id) or is_shadow_banned(cq.from_user.id):
        await cq.answer()
        return

    parts = cq.data.split("|")
    owner_id = parts[1]
    page = int(parts[2])

    if str(cq.from_user.id) != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    await cq.answer()
    await _show_cardlists_anime_page(cq, edit=True, page=page, owner_id=owner_id)


async def _show_cardlists_rarity_picker(event, anime_name: str, edit=False, owner_id=None):
    """Renders the rarity-choice screen for a given anime. `event` is either
    a Message (fresh reply, e.g. from /cardlists <anime>) or a CallbackQuery
    (edit in place, e.g. from tapping an anime number button)."""
    if owner_id is None:
        owner_id = event.from_user.id

    anime_key = _cl_anime_hash_key(anime_name)

    db = load_db()
    anime_cards = {cid: c for cid, c in db.get("global_cards", {}).items() if c["anime"] == anime_name}
    owned_cards = db.get("users", {}).get(str(owner_id), {}).get("cards", {})

    def _owned_total(match_fn):
        total = owned = 0
        for cid, c in anime_cards.items():
            if match_fn(format_rarity(c["rarity"])):
                total += 1
                if cid in owned_cards and owned_cards[cid].get("amount", 0) > 0:
                    owned += 1
        return owned, total

    divine_owned, divine_total = _owned_total(lambda r: "Divine" in r)
    elite_owned, elite_total   = _owned_total(lambda r: "Elite" in r)
    basic_owned, basic_total   = _owned_total(lambda r: "Basic" in r)
    total_owned = divine_owned + elite_owned + basic_owned
    total_all   = divine_total + elite_total + basic_total

    text = (
        f"<b>Anime - 「 {anime_name} 」\n"
        f"Total Cards: ({total_owned}/{total_all})\n"
        f"[❄️] Total divine : ({divine_owned}/{divine_total})\n"
        f"[⚓] Total elite : ({elite_owned}/{elite_total})\n"
        f"[🎴] Total Basic: ({basic_owned}/{basic_total})</b>\n\n"
        "<blockquote>Choose a rarity:</blockquote>"
    )

    top_row = [r for r in RARITIES if r != "Basic 🃏"]
    bottom_row = [r for r in RARITIES if r == "Basic 🃏"]

    rarity_rows = []
    if top_row:
        rarity_rows.append([
            InlineKeyboardButton(text=r, callback_data=f"cl_r|{owner_id}|{anime_key}|{RARITY_SAFE[r]}|0")
            for r in top_row
        ])
    if bottom_row:
        rarity_rows.append([
            InlineKeyboardButton(text=r, callback_data=f"cl_r|{owner_id}|{anime_key}|{RARITY_SAFE[r]}|0")
            for r in bottom_row
        ])

    kb = InlineKeyboardMarkup(inline_keyboard=rarity_rows + [
        [InlineKeyboardButton(text="« Back to Anime List", callback_data=f"cl_page|{owner_id}|0")],
        [_cl_close_btn(owner_id)]
    ])

    await _cl_show(event, text, kb, edit=edit)


@main_router.callback_query(F.data.startswith("cl_an|"))
async def cardlists_rarity_picker_cb(cq: CallbackQuery):
    if is_ghost_banned(cq.from_user.id) or is_shadow_banned(cq.from_user.id):
        await cq.answer()
        return

    parts = cq.data.split("|")
    owner_id = parts[1]
    anime_key = parts[2]

    if str(cq.from_user.id) != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    db = load_db()
    anime_name = _cl_anime_key_lookup(db, anime_key)
    if not anime_name:
        await cq.answer("This anime no longer exists. Please reopen /cardlists.", show_alert=True)
        return

    hidden_lower = [a.lower().strip() for a in db.get("settings", {}).get("hidden_animes", [])]
    if anime_name.lower().strip() in hidden_lower:
        await cq.answer("This anime is no longer available. Please reopen /cardlists.", show_alert=True)
        return

    await _show_cardlists_rarity_picker(cq, anime_name, edit=True, owner_id=owner_id)
    await cq.answer()


@main_router.callback_query(F.data.startswith("cl_r|"))
async def cardlists_card_view_cb(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer()
        return

    parts = cq.data.split("|")
    owner_id     = parts[1]
    anime_key    = parts[2]
    rarity_safe  = parts[3]
    page         = int(parts[4])

    if str(uid_int) != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    db = load_db()
    anime_name = _cl_anime_key_lookup(db, anime_key)
    if not anime_name:
        await cq.answer("This anime no longer exists. Please reopen /cardlists.", show_alert=True)
        return

    rarity_display = SAFE_RARITY.get(rarity_safe)
    if not rarity_display:
        await cq.answer("Unknown rarity.", show_alert=True)
        return

    all_cards = db.get("global_cards", {})
    filtered = [
        (cid, c) for cid, c in all_cards.items()
        if c["anime"] == anime_name and RARITY_SAFE.get(format_rarity(c["rarity"])) == rarity_safe
    ]

    if not filtered:
        await cq.answer(f"No {rarity_display} cards available for {anime_name}.", show_alert=True)
        return

    user_id = str(uid_int)
    owned_cards = db.get("users", {}).get(user_id, {}).get("cards", {})

    per_page = BROWSE_PER_PAGE
    total = len(filtered)
    total_pages = max(1, (total - 1) // per_page + 1)
    if page >= total_pages: page = total_pages - 1
    if page < 0: page = 0

    start = page * per_page
    end = start + per_page
    sliced = filtered[start:end]

    owned_count = sum(1 for cid, _ in filtered if cid in owned_cards and owned_cards[cid].get("amount", 0) > 0)

    lines = []
    for cid, c in sliced:
        is_owned = cid in owned_cards and owned_cards[cid].get("amount", 0) > 0
        dot = "⬤" if is_owned else "◯"
        lines.append(f"{dot} {c['name']}")

    text = (
        f"<b>「 {anime_name} — {rarity_display} 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        + "\n".join(lines) +
        "\n━━━━━━━━━━━━━━━━━\n"
        f"<blockquote><b>Collected: ({owned_count}/{total})\n⬤  - Owned \n◯  - not owned</b></blockquote>"
    )
    if total_pages > 1:
        text += f"\nPage <b>{page+1}/{total_pages}</b>"

    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(text="« Prev", callback_data=f"cl_r|{owner_id}|{anime_key}|{rarity_safe}|{page-1}", style=ButtonStyle.PRIMARY))
    if end < total:
        nav.append(InlineKeyboardButton(text="Next »", callback_data=f"cl_r|{owner_id}|{anime_key}|{rarity_safe}|{page+1}", style=ButtonStyle.PRIMARY))

    rows = []
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton(text="« Back to Rarities", callback_data=f"cl_an|{owner_id}|{anime_key}")])
    rows.append([_cl_close_btn(owner_id)])

    kb = InlineKeyboardMarkup(inline_keyboard=rows)
    await _cl_show(cq, text, kb, edit=True)
    await cq.answer()


# ---- Event sections (Halloween / Diwali / Christmas) -------------------------------
_CL_EVENTS = {
    "hw": ("🎃", "Halloween", lambda c: config.is_halloween_card(c)),
    "dw": ("🪔", "Diwali",    lambda c: config.is_diwali_edition_card(c)),
    "xm": ("🎄", "Christmas", lambda c: c.get("event") == "christmas" or "🎄" in str(c.get("name", ""))),
}


@main_router.callback_query(F.data.startswith("cl_ev|"))
async def cardlists_event_cb(cq: CallbackQuery):
    import html as _cl_html
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int):
        await cq.answer()
        return

    try:
        _, owner_id, ev, page_s = cq.data.split("|")
        page = int(page_s)
    except Exception:
        await cq.answer("Invalid button.", show_alert=True)
        return
    if str(uid_int) != owner_id:
        await cq.answer("This menu is not for you!", show_alert=True)
        return
    if ev not in _CL_EVENTS:
        await cq.answer("Unknown section.", show_alert=True)
        return

    icon, label, match = _CL_EVENTS[ev]
    db = load_db()
    owned_cards = db.get("users", {}).get(str(uid_int), {}).get("cards", {})
    cards = [(cid, c) for cid, c in db.get("global_cards", {}).items() if match(c)]
    # owned cards first, then by rarity and name
    cards.sort(key=lambda x: (not (x[0] in owned_cards and owned_cards[x[0]].get("amount", 0) > 0),
                              RARITY_ORDER.get(format_rarity(x[1].get("rarity", "")), 99), str(x[1].get("name", "")).lower()))

    if not cards:
        await cq.answer(f"No {label} cards yet.", show_alert=True)
        return

    per_page = BROWSE_PER_PAGE
    total = len(cards)
    total_pages = max(1, (total - 1) // per_page + 1)
    page = max(0, min(page, total_pages - 1))
    start = page * per_page
    end = min(start + per_page, total)

    def _is_owned(cid):
        return cid in owned_cards and owned_cards[cid].get("amount", 0) > 0

    owned_count = sum(1 for cid, _ in cards if _is_owned(cid))
    lines = []
    for cid, c in cards[start:end]:
        dot = "⬤" if _is_owned(cid) else "◯"
        r = format_rarity(c.get("rarity", ""))
        r_icon = r.rpartition(" ")[2] if r else ""
        lines.append(f"{dot} {_cl_html.escape(str(c.get('name', 'Unknown')))} 〔{r_icon}〕")

    text = (
        f"<b>「 {icon} {label} Edition 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        + "\n".join(lines) +
        "\n━━━━━━━━━━━━━━━━━\n"
        f"<blockquote><b>Collected: ({owned_count}/{total})\n⬤  - Owned \n◯  - not owned</b></blockquote>"
    )
    if total_pages > 1:
        text += f"\nPage <b>{page+1}/{total_pages}</b>"

    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(text="« Prev", callback_data=f"cl_ev|{owner_id}|{ev}|{page-1}", style=ButtonStyle.PRIMARY))
    if end < total:
        nav.append(InlineKeyboardButton(text="Next »", callback_data=f"cl_ev|{owner_id}|{ev}|{page+1}", style=ButtonStyle.PRIMARY))
    rows = []
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton(text="« Back to Anime List", callback_data=f"cl_page|{owner_id}|0")])
    rows.append([_cl_close_btn(owner_id)])

    await _cl_show(cq, text, InlineKeyboardMarkup(inline_keyboard=rows), edit=True)
    await cq.answer()


# ==========================================
# GUIDE WEBSITE (/guide)
# ==========================================
GUIDE_URL = "https://animated-cajeta-10b450.netlify.app/"


async def _send_guide_miniapp(message: Message):
    """Sends the actual guide message with the Open Guide Mini App button.
    Only valid in private chats — web_app buttons don't work in groups."""
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="📖 Open Guide", web_app=WebAppInfo(url=GUIDE_URL))]
    ])
    await message.reply(
        "<b>「 📖 GUIDE ぁ 」</b>\n"
        "━━━━━━━━━━━━━━━━━\n"
        "<b>Everything about collecting, trading, and the shard economy — "
        "commands, drops, the store, stock market, mines, and more, all in one place</b>.\n"
        "━━━━━━━━━━━━━━━━━",
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )


@main_router.message(Command("guide"))
async def guide_cmd(message: Message):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    if message.chat.type == ChatType.PRIVATE:
        await _send_guide_miniapp(message)
        return

    # In groups: web_app buttons aren't allowed on a normal message, so
    # instead point the user to DM the bot — clicking the button deep-links
    # straight into /start?guide, which auto-opens the guide there.
    bot_info = await bot.me()
    deep_link = f"https://t.me/{bot_info.username}?start=guide"

    # If used as a reply, tag whoever was replied to — unless that's a bot
    # account or an anonymous channel post (sender_chat set, no real
    # from_user), in which case there's no one sensible to tag/DM, so it
    # just falls back to tagging the person who ran the command.
    reply_msg = message.reply_to_message
    if reply_msg and reply_msg.from_user and not reply_msg.from_user.is_bot:
        target_mention = get_mention(reply_msg.from_user.id, reply_msg.from_user.first_name)
    else:
        target_mention = get_mention(message.from_user.id, message.from_user.first_name)

    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Click here ", url=deep_link)]
    ])
    await message.reply(
        f" {target_mention}, <b>Guide available on DM!</b>",
        reply_markup=kb,
        parse_mode=ParseMode.HTML
    )


# ==========================================
# SUPPORT QUERY SYSTEM — SUBMISSION (/qry)
# Users submit a question by replying to a message (reply is mandatory).
# It's logged to QUERY_GROUP_ID with a ticket number (Qry01, Qry02, ...).
# Admin answering (/aq) and listing unanswered tickets (/nansq) live in
# a_handlers.py.
# ==========================================
_QUERY_MEDIA_ATTRS = ("photo", "document", "video", "animation", "sticker", "voice", "audio", "video_note")


def _next_query_id(db: dict) -> str:
    settings = db.setdefault("settings", {})
    counter = settings.get("query_counter", 0) + 1
    settings["query_counter"] = counter
    return f"Qry{counter:02d}"


QUERY_USAGE_TEXT = "<b>Usage:</b> Reply to a message with <b>/qry</b> to submit it as your question."


@main_router.message(Command("qry"))
async def submit_query_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return

    reply_msg = message.reply_to_message
    if not reply_msg:
        await message.reply(QUERY_USAGE_TEXT, parse_mode=ParseMode.HTML)
        return

    user_id = str(uid_int)
    db = ensure_user(user_id, message.from_user.first_name, message.from_user.username)

    # Question text: typed args take priority; otherwise use the text/caption
    # of the message being replied to.
    question_text = (command.args or "").strip()
    if not question_text:
        question_text = (reply_msg.text or reply_msg.caption or "").strip()

    if not question_text:
        await message.reply("<b>That message has no text to use as a question.</b> Add your question after <b>/qry</b> instead.", parse_mode=ParseMode.HTML)
        return

    if len(question_text) < QUERY_MIN_LEN:
        await message.reply("<b>Your query is too short.</b> Please describe your issue in more detail.", parse_mode=ParseMode.HTML)
        return
    if len(question_text) > QUERY_MAX_LEN:
        await message.reply(f"<b>Your query is too long</b> (max {QUERY_MAX_LEN} characters).", parse_mode=ParseMode.HTML)
        return

    # --- Anti-spam: per-user cooldown ---
    now = time.time()
    last = _query_cooldowns.get(user_id, 0.0)
    if uid_int not in ADMIN_IDS and now - last < QUERY_COOLDOWN_SECS:
        rem = QUERY_COOLDOWN_SECS - (now - last)
        await message.reply(f"<b>Slow down!</b> You can submit another query in <b>{format_wait_mmss(rem)}</b>.", parse_mode=ParseMode.HTML)
        return

    # --- Anti-spam: daily submission cap ---
    user_data = db["users"][user_id]
    daily = get_query_daily_tracker(user_data)
    if uid_int not in ADMIN_IDS and daily["count"] >= QUERY_DAILY_LIMIT:
        await message.reply(f"<b>Daily limit reached.</b> You can submit up to <b>{QUERY_DAILY_LIMIT}</b> queries per day — please try again tomorrow.", parse_mode=ParseMode.HTML)
        return

    # --- Anti-spam: cap on open/unanswered tickets ---
    pending_count = sum(
        1 for q in db.get("queries", {}).values()
        if q.get("user_id") == user_id and q.get("status") == "pending"
    )
    if uid_int not in ADMIN_IDS and pending_count >= QUERY_MAX_PENDING:
        await message.reply(f"<b>Too many open queries.</b> You already have <b>{pending_count}</b> unanswered — please wait for a response before submitting more.", parse_mode=ParseMode.HTML)
        return

    # --- Create the ticket ---
    qry_id = _next_query_id(db)
    db["queries"][qry_id] = {
        "user_id": user_id,
        "name": message.from_user.first_name,
        "username": message.from_user.username,
        "question": question_text,
        "status": "pending",
        "created_at": int(time.time()),
        "log_msg_id": None,
        "answer": None,
        "answered_by": None,
        "answered_at": None
    }

    _query_cooldowns[user_id] = now
    daily["count"] += 1
    save_db()

    # --- Log to the query group ---
    asker_mention = get_mention(uid_int, message.from_user.first_name)
    safe_question = question_text.replace("<", "&lt;").replace(">", "&gt;")
    log_text = (
        "<b><u>New Query</u></b>\n\n"
        f"🎫 <b>Ticket :</b> {qry_id}\n"
        f"<b>From :</b> {asker_mention} ({uid_int})\n"
        f"<b>Question ❓:</b>\n"
        f"<blockquote>{safe_question}</blockquote>\n\n"
        f"<b>↳ Reply With : </b> /aq {qry_id}"
    )

    try:
        # Only forward the replied message itself when it carries media the
        # text log can't represent (a plain-text reply is already quoted
        # above, so copying it too would just post the same content twice).
        if any(getattr(reply_msg, attr, None) for attr in _QUERY_MEDIA_ATTRS):
            try:
                await bot.copy_message(chat_id=QUERY_GROUP_ID, from_chat_id=message.chat.id, message_id=reply_msg.message_id)
            except Exception:
                pass
        sent = await bot.send_message(chat_id=QUERY_GROUP_ID, text=log_text, parse_mode=ParseMode.HTML)
        db["queries"][qry_id]["log_msg_id"] = sent.message_id
        save_db()
    except Exception as e:
        print(f"[QUERY] Failed to log {qry_id} to group: {e}")

    await message.reply(
        f"✅ <b>Query submitted.</b>\n"
        f"🎫 <b>Ticket ID</b>: {qry_id}\n\n"
        f"<i>An admin will reply to you here in DM once it's answered.</i>",
        parse_mode=ParseMode.HTML
    )


# ==========================================
# LUCKY SPIN (Mini App > Games > Lucky Spin)
# ==========================================
# Rules: watch 2 ads -> 1 spin. After a spin, the next round of 2 ads only
# counts once 12 hours have passed. The prize is always chosen here; the page
# only animates what it is told. Ads use the SAME Adsgram block + postback as
# the Daily Airdrop. Spin uses its OWN Adsgram block with its OWN reward URL
# (/api/deck/spin/ad-reward), so spin ads never touch the airdrop count and
# airdrop ads never touch the spin progress.
from fastapi import APIRouter, HTTPException

SPIN_COOLDOWN     = 12 * 3600   # wait after a spin before ads count again
SPIN_ADS_PER_SPIN = 2
# Secret for the Spin Adsgram block's reward URL. Use the SAME value in the
# Adsgram dashboard:  https://<domain>/api/deck/spin/ad-reward?userid=[userId]&key=<this>
SPIN_REWARD_SECRET = "PNNdhri_abuiP8ZDl1C_cRSJKSX-Qtjo"

# weight = relative chance (they don't have to add up to 100).
# weight 0 = can never be won (only shown on the reel).
SPIN_PRIZES = [
    {"type": "shards", "amount": 99,    "weight": 30},
    {"type": "shards", "amount": 100,   "weight": 30},
    {"type": "shards", "amount": 999,   "weight": 5},
    {"type": "shards", "amount": 9999,  "weight": 1},
    {"type": "shards", "amount": 99999, "weight": 0},
    {"type": "card", "rarity": "Basic 🃏",   "amount": 1,  "weight": 30},
    {"type": "card", "rarity": "Elite ⚓",    "amount": 1,  "weight": 5},
    {"type": "card", "rarity": "Divine ❄️", "amount": 1,  "weight": 0.1},
    {"type": "card", "rarity": "Divine ❄️", "amount": 10, "weight": 0},
]
SPIN_FALLBACK = {"type": "shards", "amount": 100}   # if no unlocked card exists for a rarity


def _spin_user(uid) -> tuple:
    db = load_db()
    user = db.get("users", {}).get(str(uid))
    if user is None:
        raise LookupError("Open the bot once first")
    return db, user


def _spin_state(user: dict) -> dict:
    s = user.setdefault("spin", {})
    s.setdefault("spins", 0)          # 1 = a spin is unlocked and ready
    s.setdefault("ad_progress", 0)    # ads watched toward the next spin
    s.setdefault("last_spin", 0)      # when the last spin was used
    return s


def _spin_payload(user: dict) -> dict:
    s = _spin_state(user)
    now = time.time()
    until = s["last_spin"] + SPIN_COOLDOWN
    return {
        "spins": s["spins"],
        "ad_progress": s["ad_progress"],
        "ads_required": SPIN_ADS_PER_SPIN,
        "cooldown": now < until and s["spins"] == 0,
        "next_at": until,
        "server_time": now,
    }


def spin_status(uid) -> dict:
    db, user = _spin_user(uid)
    return _spin_payload(user)


def spin_roll(uid) -> dict:
    """Use the unlocked spin, pick + credit the prize. No awaits inside, so two
    quick taps can never spend the same spin twice."""
    db, user = _spin_user(uid)
    s = _spin_state(user)
    if s["spins"] < 1:
        raise PermissionError("Watch 2 ads to unlock your spin.")
    s["spins"] = 0
    s["last_spin"] = time.time()

    live = [p for p in SPIN_PRIZES if p["weight"] > 0]
    x = random.random() * sum(p["weight"] for p in live)
    prize = live[-1]
    for p in live:
        x -= p["weight"]
        if x < 0:
            prize = p
            break

    card_id = card_data = None
    if prize["type"] == "card":
        locked = [a.lower().strip() for a in db.get("settings", {}).get("locked_animes", [])]
        pool = {k: v for k, v in db.get("global_cards", {}).items()
                if format_rarity(v["rarity"]) == prize["rarity"]
                and v["anime"].lower().strip() not in locked}
        if pool:
            card_id, card_data = random.choice(list(pool.items()))
        else:
            prize = SPIN_FALLBACK

    if prize["type"] == "shards":
        user["nexus_shards"] = user.get("nexus_shards", 0) + prize["amount"]
        reward = {"type": "shards", "amount": prize["amount"]}
    else:
        cards = user.setdefault("cards", {})
        entry = cards.setdefault(card_id, {"name": card_data["name"], "rarity": card_data["rarity"], "amount": 0})
        entry["amount"] += prize["amount"]
        user["total_claimed"] = user.get("total_claimed", 0) + prize["amount"]
        word = prize["rarity"].split()[0]
        reward = {"type": "card", "amount": prize["amount"], "rarity": word,
                  "card": {"card_id": card_id, "name": card_data["name"], "rarity": word, "anime": card_data["anime"]}}
    save_db()
    try:
        log_action(db, str(uid), {"type": "spin", "reward": reward})
    except Exception:
        pass
    return {"reward": reward, "status": _spin_payload(user)}


def spin_ad_credit(uid) -> None:
    """Call once for every confirmed Adsgram view (same postback the airdrop uses).
    Ads are ignored while a spin is waiting to be used or during the 12h wait."""
    try:
        db, user = _spin_user(uid)
    except LookupError:
        return
    s = _spin_state(user)
    if s["spins"] > 0 or time.time() < s["last_spin"] + SPIN_COOLDOWN:
        return
    s["ad_progress"] += 1
    if s["ad_progress"] >= SPIN_ADS_PER_SPIN:
        s["ad_progress"] = 0
        s["spins"] = 1
    save_db()


# ---- routes (mounted in card_aio.py: app.include_router(spin_api)) ----
spin_api = APIRouter(prefix="/api/deck")


@spin_api.get("/spin/ad-reward")
async def spin_ad_reward_route(userid: str, key: str = ""):
    """Server-to-server postback for the SPIN Adsgram block only."""
    import logging
    _log = logging.getLogger("spin")
    if key != SPIN_REWARD_SECRET:
        _log.warning(f"[spin/ad-reward] BAD KEY for userid={userid}")
        raise HTTPException(403, "Invalid key")
    _log.warning(f"[spin/ad-reward] postback received userid={userid}")
    spin_ad_credit(userid)
    # keep the Stock Market bonus counting every confirmed ad, as before
    try:
        import market
        _db, _user = _spin_user(userid)
        market.credit_market_ad(_user)
        save_db()
    except Exception:
        pass
    return {"ok": True}


@spin_api.get("/spin/status/{uid}")
async def spin_status_route(uid: str):
    try:
        return spin_status(uid)
    except LookupError as e:
        raise HTTPException(404, str(e))


@spin_api.post("/spin/roll/{uid}")
async def spin_roll_route(uid: str):
    try:
        return spin_roll(uid)
    except LookupError as e:
        raise HTTPException(404, str(e))
    except PermissionError as e:
        raise HTTPException(403, str(e))
