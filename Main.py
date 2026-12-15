import logging
import logging.handlers
import os
import random
import asyncio
import signal
import sys
import time
from contextlib import asynccontextmanager

import uvicorn
try:   # faster event loop (pip install uvloop) - Linux/macOS only
    import uvloop
    asyncio.set_event_loop_policy(uvloop.EventLoopPolicy())
except Exception:
    pass
from fastapi import FastAPI
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import JSONResponse

from aiogram import BaseMiddleware
from aiogram.types import Message, CallbackQuery, ChatMemberUpdated, InlineKeyboardMarkup, InlineKeyboardButton
from aiogram.enums import ChatType, ParseMode, ButtonStyle
from aiogram.filters import ChatMemberUpdatedFilter, JOIN_TRANSITION
from aiogram.exceptions import TelegramNetworkError, TelegramRetryAfter
from aiohttp import ClientConnectionError, ServerDisconnectedError

# ==========================================
# LOGGING CONFIGURATION
# ==========================================
os.makedirs("logs", exist_ok=True)
_log_formatter = logging.Formatter(
    "%(asctime)s - %(levelname)s - %(name)s - %(message)s"
)

_console_handler = logging.StreamHandler()
_console_handler.setFormatter(_log_formatter)

_file_handler = logging.handlers.RotatingFileHandler(
    "logs/bot.log", maxBytes=5_000_000, backupCount=5, encoding="utf-8"
)
_file_handler.setFormatter(_log_formatter)

logging.basicConfig(level=logging.INFO, handlers=[_console_handler, _file_handler])
logger = logging.getLogger("AnimeNexus")

logging.getLogger("aiogram.event").setLevel(logging.WARNING)
# One INFO line per update (console + file write) slows every single message
logging.getLogger("aiogram.dispatcher").setLevel(logging.WARNING)
logging.getLogger("aiohttp.access").setLevel(logging.WARNING)


def _log_uncaught_exceptions(exc_type, exc_value, exc_traceback):
    """Catch-all for exceptions to prevent unhandled process crashes."""
    if issubclass(exc_type, KeyboardInterrupt):
        sys.__excepthook__(exc_type, exc_value, exc_traceback)
        return
    logger.critical("UNCAUGHT EXCEPTION - process would have crashed:",
                    exc_info=(exc_type, exc_value, exc_traceback))


sys.excepthook = _log_uncaught_exceptions


def create_logged_task(coro, name: str):
    """Wrap asyncio task creation to catch and log task crashes."""
    task = asyncio.create_task(coro, name=name)

    def _on_done(t: asyncio.Task):
        if t.cancelled():
            return
        exc = t.exception()
        if exc is not None:
            logger.critical(f"Background task '{name}' crashed:", exc_info=exc)

    task.add_done_callback(_on_done)
    return task


# ==========================================
# SYSTEM IMPORTS & CONFIGURATION
# ==========================================
import config
from config import (
    bot, dp, main_router, is_ghost_banned, check_spam,
    is_shadow_banned, ensure_group, periodic_save, backup_to_group,
    load_from_group, load_settings, _flush_db, perform_backup
)

# Import module handlers to register routing
import handlers
import deck
import a_handlers
import admin_api  # /admin command + admin Mini App API
import vlog
import store
import market
import mines
import gcard
import scramble  # /scramble puzzle minigame
import match  # /match card-matching minigame
import tree 
import christmas  # Christmas event: commands register on main_router, mini app API below

from handlers import trigger_drop, spin_api  # spin_api = Lucky Spin routes
from market import market_engine_loop
from versus import active_versus, versus_router
from vlog import vlog_cleanup_loop
from mines import mines_router
from deck import deck_api  # <--- IMPORT DECK API ROUTER
from admin_api import admin_api  # <--- IMPORT ADMIN API ROUTER
from store import store_api  # <--- IMPORT STORE API ROUTER
from market import market_api  # <--- IMPORT STOCK MARKET API ROUTER
from ranking_link import ranking_link_api  # <--- IMPORT RANKING-BOT LINK ROUTER


# ==========================================
# BOT ADDED TO GROUP LOG
# ==========================================
@dp.my_chat_member(ChatMemberUpdatedFilter(JOIN_TRANSITION))
async def bot_added_to_group(event: ChatMemberUpdated):
    chat = event.chat
    added_by = event.from_user

    if chat.type not in [ChatType.GROUP, ChatType.SUPERGROUP]:
        return

    config.ensure_group(chat.id, chat.title or str(chat.id))

    if added_by:
        try:
            await bot.send_message(
                chat_id=added_by.id,
                text=(
                    f"🌸 Thanks for adding me to <b>{chat.title}</b> (<code>{chat.id}</code>)!\n\n"
                    f"Keep supporting 🤍"
                ),
                parse_mode="HTML"
            )
        except Exception as e:
            logger.warning(f"[DM] Could not message adder {added_by.id}: {e}")

    try:
        added_mention = (
            f'<a href="tg://user?id={added_by.id}">'
            f'{str(added_by.first_name).replace("<","&lt;").replace(">","&gt;")}</a>'
            if added_by else "Unknown"
        )
        from datetime import datetime, timezone as _tz
        await bot.send_message(
            chat_id=config.DATABASE_BACKUP_ID,
            text=(
                f"<b>「 ➕ BOT ADDED TO GROUP 」</b>\n"
                f"━━━━━━━━━━━━━━━━━━━━━━\n"
                f"• 🏘️ <b>Group:</b> {chat.title} (<code>{chat.id}</code>)\n"
                f"• 👤 <b>Added By:</b> {added_mention} (<code>{added_by.id if added_by else '?'}</code>)\n"
                f"• 🕐 <b>Time:</b> {datetime.now(_tz.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
                f"━━━━━━━━━━━━━━━━━━━━━━"
            ),
            parse_mode="HTML"
        )
    except Exception as e:
        logger.warning(f"[LOG] bot_added_to_group log failed: {e}")


# ==========================================
# GLOBAL GUARD MIDDLEWARE
# ==========================================
_cb_cooldown: dict[int, float] = {}
CB_COOLDOWN_SEC = 1.2

# ---- Shadow-ban notices (anime style). Each situation picks the lines that suit it best. ----
# {name} = the user's mention, {mins} = ban length in minutes.
SPAM_MSG_FIRST = [      # first offence: cold, dismissive
    "{name}, your noise is irritating. Silence for {mins} minutes.",
    "{name}. Spam is beneath you. Be quiet for {mins} minutes.",
    "Pathetic, {name}. Muted for {mins} minutes. Reflect on it.",
    "{name}, you've been sealed for {mins} minutes. Spamming was a mistake.",
]
SPAM_MSG_REPEAT = [     # banned again shortly after a previous ban: menacing
    "{name}, I told you once. Now I'll make you quiet for {mins} minutes.",
    "Don't make me repeat myself, {name}. Muted for {mins} minutes.",
]
SPAM_BTN_FIRST = [      # button-spam popups (first offence)
    "Stop clicking. Sealed for {mins} minutes.",
    "Annoying. Hands off the buttons for {mins} minutes.",
]
SPAM_BTN_REPEAT = [     # button-spam popups (repeat offender)
    "Enough. You're locked out for {mins} minutes.",
]
SPAM_REPEAT_WINDOW = 6 * 3600   # banned again within 6 hours of the last ban = repeat offender
_spam_last_ban: dict[int, float] = {}


def _spam_is_repeat(uid: int) -> bool:
    """Records this ban and says whether the user was already banned recently."""
    now = time.time()
    repeat = now - _spam_last_ban.get(uid, 0.0) < SPAM_REPEAT_WINDOW
    _spam_last_ban[uid] = now
    return repeat


def _appeal_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Appeal", url=config.MAIN_GROUP_LINK, style=ButtonStyle.PRIMARY)
    ]])

class GlobalGuardMiddleware(BaseMiddleware):
    async def __call__(self, handler, event, data: dict):
        is_msg = isinstance(event, Message)
        is_callback = isinstance(event, CallbackQuery)

        if not is_msg and not is_callback:
            return await handler(event, data)

        user = event.from_user
        uid = user.id if user else None
        if not uid:
            return await handler(event, data)

        if is_msg:
            if not user.is_bot:
                config.total_messages += 1

        # ADMIN IMMUNITY
        if uid not in config.ADMIN_IDS:

            if is_ghost_banned(uid):
                if is_msg and event.text and event.text.startswith("/profile"):
                    pass
                else:
                    return

            # Already shadow-banned: never ban (or notify) again, whatever they spam. Checked BEFORE
            # check_spam so a muted user can't trigger a second ban, a second notice or a longer mute.
            if is_shadow_banned(uid):
                if is_msg and event.text and event.text.startswith("/profile"):
                    pass
                else:
                    if is_callback:
                        try:
                            await event.answer("You are currently shadow-banned. Please wait.", show_alert=True)
                        except Exception:
                            pass
                    return

            if check_spam(uid):
                repeat = _spam_is_repeat(uid)
                mins = max(1, config.SHADOW_BAN_DUR // 60)
                if is_msg:
                    try:
                        safe_name = str(user.first_name).replace("<", "&lt;").replace(">", "&gt;")
                        mention = f"<b><a href='tg://user?id={uid}'>{safe_name}</a></b>"
                        line = random.choice(SPAM_MSG_REPEAT if repeat else SPAM_MSG_FIRST)
                        await event.reply(
                            line.format(name=mention, mins=mins),
                            reply_markup=_appeal_keyboard(),
                            parse_mode=ParseMode.HTML
                        )
                    except Exception:
                        pass
                elif is_callback:
                    try:
                        line = random.choice(SPAM_BTN_REPEAT if repeat else SPAM_BTN_FIRST)
                        await event.answer(line.format(mins=mins), show_alert=True)
                    except Exception:
                        pass
                return

            if is_callback and not event.data.startswith(("vs_", "scr:")):
                now = time.time()
                last = _cb_cooldown.get(uid, 0.0)
                if now - last < CB_COOLDOWN_SEC:
                    try:
                        await event.answer("⏳ Slow down a little!", show_alert=False)
                    except Exception:
                        pass
                    return
                _cb_cooldown[uid] = now

        # CARD DROP SPAWNER ENGINE (Groups) — bot messages (other bots in
        # the group, service integrations, etc.) don't count toward a
        # spawn; only real users advance the counter.
        if is_msg and not user.is_bot and event.chat.type in [ChatType.GROUP, ChatType.SUPERGROUP]:
            chat_id = str(event.chat.id)
            ensure_group(chat_id, event.chat.title)

            db_ref = config.load_db()
            # Per-group message count per user (used for the shard drop claim requirement)
            _mc = db_ref["groups"].setdefault(chat_id, {}).setdefault("msg_counts", {})
            _mc[str(uid)] = _mc.get(str(uid), 0) + 1
            s_min = db_ref["groups"].get(chat_id, {}).get("spawn_min", 100)
            s_max = db_ref["groups"].get(chat_id, {}).get("spawn_max", 110)

            config.group_counters.setdefault(chat_id, {"count": 0, "target": random.randint(s_min, s_max)})
            config.group_counters[chat_id]["count"] += 1
            if config.group_counters[chat_id]["count"] >= config.group_counters[chat_id]["target"]:
                config.group_counters[chat_id] = {"count": 0, "target": random.randint(s_min, s_max)}
                create_logged_task(trigger_drop(event.chat.id), name=f"trigger_drop:{chat_id}")

        try:
            return await handler(event, data)
        except TelegramRetryAfter as e:
            # Flood control: expected under load, not a bug. Log one line, no traceback.
            kind = "message" if is_msg else "callback"
            logger.warning(f"Flood control in {kind} handler for user {uid}: retry in {e.retry_after}s ({e.method.__class__.__name__})")
            if is_callback:
                try:
                    await event.answer("⏳ Telegram is rate-limiting me, try again in a few seconds.", show_alert=False)
                except Exception:
                    pass
            return
        except Exception as e:
            kind = "message" if is_msg else "callback"
            logger.error(f"Unhandled exception in {kind} handler for user {uid}: {e}", exc_info=True)
            return


# ==========================================
# RESILIENT POLLING LOOP
# ==========================================
_shutting_down = False


async def run_polling_resilient():
    backoff = 5
    max_backoff = 60
    while not _shutting_down:
        try:
            await bot.delete_webhook(drop_pending_updates=True)
            logger.info("Establishing connection with Telegram API...")
            await dp.start_polling(
                bot,
                allowed_updates=dp.resolve_used_update_types(),   # skip updates no handler uses
                polling_timeout=30,                               # fewer idle requests, same latency
                handle_as_tasks=True,                             # every update runs concurrently
            )
            break
        except (TelegramNetworkError, TelegramRetryAfter,
                ServerDisconnectedError, ClientConnectionError,
                asyncio.TimeoutError, ConnectionError) as e:
            if _shutting_down:
                break
            logger.warning(f"Telegram API unresponsive ({type(e).__name__}: {e}). Reconnecting in {backoff}s...")
            await asyncio.sleep(backoff)
            backoff = min(backoff * 2, max_backoff)
        except Exception as e:
            if _shutting_down:
                break
            logger.critical(f"Unexpected polling error: {e}", exc_info=True)
            await asyncio.sleep(backoff)
            backoff = min(backoff * 2, max_backoff)
        else:
            backoff = 5


# ==========================================
# FASTAPI LIFESPAN & APPLICATION SETUP
# ==========================================
@asynccontextmanager
async def lifespan(app: FastAPI):
    # --- STARTUP LOGIC ---
    logger.info("Initializing system settings...")
    logger.info("Verifying cloud database backup integrity...")
    await load_from_group()
    load_settings()

    # The whole database lives in memory as millions of long-lived objects. Python's garbage
    # collector keeps re-scanning them and freezes the bot for a moment each time. Moving
    # them to a permanent generation and collecting less often removes those pauses.
    import gc
    gc.collect()
    gc.freeze()
    gc.set_threshold(50_000, 20, 100)

    # Register Aiogram Middlewares & Routers
    dp.message.outer_middleware(GlobalGuardMiddleware())
    dp.callback_query.outer_middleware(GlobalGuardMiddleware())
    dp.include_router(main_router)

    # Christmas event: daily quest assignment at 00:00 UTC (also started by its router startup hook)
    christmas.ensure_midnight_task()

    # Start Background Microtasks
    logger.info("Starting background persistence cycles...")
    create_logged_task(periodic_save(), name="periodic_save")
    create_logged_task(backup_to_group(), name="backup_to_group")

    logger.info("Launching stock market exchange loop...")
    create_logged_task(market_engine_loop(), name="market_engine_loop")

    logger.info("Starting vault-log auto-purge cycle...")
    create_logged_task(vlog_cleanup_loop(), name="vlog_cleanup_loop")

    logger.info("Launching Telegram Bot Resilient Polling...")
    create_logged_task(run_polling_resilient(), name="bot_polling")

    yield

    # --- SHUTDOWN LOGIC ---
    logger.info("Closing active connection sessions...")
    global _shutting_down
    _shutting_down = True
    try:
        await dp.stop_polling()
    except Exception as e:
        logger.warning(f"Error stopping polling: {e}")

    try:
        logger.info("Flushing database to disk before shutdown...")
        await asyncio.to_thread(_flush_db, force=True)
        if vlog._vlogs_dirty:
            await asyncio.to_thread(vlog._flush_vlogs, force=True)
    except Exception as e:
        logger.critical(f"Failed to flush database on shutdown: {e}", exc_info=True)

    # The disk is wiped after this process stops (Railway/Render), so push one last backup to the group.
    try:
        logger.info("Final backup to the group before shutdown...")
        await asyncio.wait_for(perform_backup(), timeout=20)
    except Exception as e:
        logger.warning(f"Final backup did not finish: {e}")

    await bot.session.close()


# Initialize FastAPI Web Application
app = FastAPI(
    title="Anime Nexus Web API & Mines/Deck Mini App",
    lifespan=lifespan
)

# Enable CORS for Telegram Mini App frontend (Netlify/GitHub Pages)
app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)

@app.exception_handler(Exception)
async def _unhandled_error(request, exc):
    logger.error(f"Unhandled API error on {request.url.path}: {exc}", exc_info=True)
    return JSONResponse(
        status_code=500,
        content={"detail": f"Server error: {type(exc).__name__}: {exc}"},
        headers={"Access-Control-Allow-Origin": request.headers.get("origin", "*")},
    )


# Mount REST Routers
app.include_router(mines_router)
app.include_router(deck_api)  # <--- MOUNT DECK API ROUTER
app.include_router(spin_api)  # <--- MOUNT LUCKY SPIN ROUTES (/api/deck/spin/*)
app.include_router(admin_api)  # <--- MOUNT ADMIN API ROUTER
app.include_router(store_api)  # <--- MOUNT STORE API ROUTER
app.include_router(market_api)  # <--- MOUNT STOCK MARKET API ROUTER (/api/market)
app.include_router(versus_router)  # <--- MOUNT VERSUS WEB APP ROUTER
app.include_router(ranking_link_api)  # <--- MOUNT RANKING-BOT LINK (withdraw credits)
app.include_router(christmas.get_router(), prefix="/api")  # <--- MOUNT CHRISTMAS MINI APP API (/api/christmas/*)


@app.get("/")
async def root_health_check():
    """Health check endpoint for Railway / Render web hosting."""
    return {
        "status": "online",
        "service": "Anime Nexus Bot & Web API",
        "system": "Operational"
    }


# ==========================================
# MAIN EXECUTION ENTRY POINT
# ==========================================
if __name__ == "__main__":
    port = int(os.environ.get("PORT", 8000))
    logger.info(f"Starting Web API server listening on 0.0.0.0:{port}...")
    uvicorn.run(app, host="0.0.0.0", port=port, access_log=False, log_level="warning")