import os
import sys
import threading
import json
import re
import time
import uuid
import asyncio
import zipfile
from datetime import datetime, timezone
from aiogram import Bot, Dispatcher, Router
from aiogram.types import Message, FSInputFile
from aiogram.enums import ParseMode

# ==========================================
# CONFIGURATION
# ==========================================
# The bot token must come strictly from the environment, NEVER hardcoded in git.
BOT_TOKEN = os.environ.get("BOT_TOKEN")
if not BOT_TOKEN:
    sys.exit("[FATAL] BOT_TOKEN environment variable is missing!")

# Other values: if a variable with the same name is set in the environment
# (e.g. Railway > Variables), it overrides the default below.
ADMIN_IDS           = [int(x) for x in os.environ["ADMIN_IDS"].split(",")] if os.environ.get("ADMIN_IDS") else [5716292610, 5822885863, 7930421561, 7964904329]
SUPREME_OWNER_ID    = int(os.environ.get("SUPREME_OWNER_ID", 5716292610))
DB_GROUP_ID         = int(os.environ.get("DB_GROUP_ID", -1003799799158))          # Used for uploading new cards
DATABASE_BACKUP_ID  = int(os.environ.get("DATABASE_BACKUP_ID", -1002790195961))   # Used for database backups
PUBLIC_LOG_GROUP_ID = int(os.environ.get("PUBLIC_LOG_GROUP_ID", -1004377565453))  # Used for public logs (@anexlog)
QUERY_GROUP_ID      = int(os.environ.get("QUERY_GROUP_ID", -1003531986896))       # Used for /query submissions (support tickets)

# Specific Topic/Thread IDs inside @anexlog
LOG_THREAD_STOCKMARKET = 2  # Topic ID for Stock Market buy/sell logs
LOG_THREAD_BAN      = 3  # Topic ID for Ban/Unban logs
LOG_THREAD_TRANSFER = 4  # Topic ID for Transfer logs
LOG_THREAD_TRADE    = 1452  # Topic ID for Card Trade logs (@anexlog)

MAIN_GROUP_USERNAME = "@MainNexus"
MAIN_GROUP_LINK     = "https://t.me/MainNexus"
NEWS_CHANNEL_USERNAME = os.environ.get("NEWS_CHANNEL_USERNAME", "@animenx_news")
NEWS_CHANNEL_LINK     = "https://t.me/animenx_news"

# ==========================================
# BACKEND'S OWN PUBLIC URL (this Railway service)
# ==========================================
# Single source of truth. Used to build absolute URLs (e.g. card image links)
# that must point back at THIS running app. Import it from config everywhere
# instead of hardcoding it — if it drifts from the actual host, every image
# link silently points at a dead service and every <img> in the Mini Apps breaks.
BACKEND_PUBLIC_URL  = os.environ.get("BACKEND_PUBLIC_URL", "https://calculator-production-cdf0.up.railway.app").rstrip("/")
OFFLINE_STORE_GROUP = int(os.environ.get("OFFLINE_STORE_GROUP", -1003982098657))  # 🏪 Peer-to-Peer Consignment Group/Channel ID

# Fixed Shards Card Purchase Prices for Online Shop - Balanced Values
SHOP_PRICES = {
    "Basic 🃏": 500,
    "Elite ⚓": 1500,
    "Divine ❄️": 10000
}

# ==========================================
# NEW-PLAYER RULES (promo lock, /giftforme welcome gift, bound First Card)
# ==========================================
NEW_PLAYER_DAYS      = 25     # accounts younger than this can't /redeem, but can claim /giftforme once
WELCOME_GIFT_DAYS    = 10     # /giftforme is only for accounts younger than this
WELCOME_GIFT_SHARDS  = 8000   # paid as Redeem Shards (non-transferable)
FIRST_CARD_MSG = "🔒 <b>Your First Card is bound to you.</b> It can't be sold, traded, gifted or burned."

def account_age_days(user):
    """Account age in days from user['joined'], or None if there's no join stamp (legacy users)."""
    joined = (user or {}).get("joined")
    if not joined:
        return None
    return (time.time() - float(joined)) / 86400

def is_new_player(user) -> bool:
    age = account_age_days(user)
    return age is not None and age < NEW_PLAYER_DAYS

def can_claim_welcome_gift(user) -> bool:
    """Under WELCOME_GIFT_DAYS old and not claimed yet. (No join stamp = legacy user = not eligible.)"""
    age = account_age_days(user)
    return age is not None and age < WELCOME_GIFT_DAYS and not (user or {}).get("welcome_gift")

def is_first_card_bound(user: dict, card_id) -> bool:
    """True when the only copy of card_id the user still holds is their bound First Card
    (user['first_card']). Extra copies of the same card stay free to sell/trade/gift/burn."""
    if not user or str(user.get("first_card")) != str(card_id):
        return False
    return user.get("cards", {}).get(card_id, {}).get("amount", 0) <= 1

# ==========================================
# STOCK MARKET CONFIGURATION
# ==========================================
MARKET_UPDATE_INTERVAL = 300  # 5 min (in seconds)
MARKET_FEE_PCT = 0.015         # 1.5% Platform Fee
DAILY_STOCK_BUY_LIMIT = 50     # Maximum stock shares a user can buy per day

STOCKS = {
    "CAPS": {"name": "Capsule Corp", "volatility": 0.02, "base_price": 100},
    "SPW": {"name": "Speedwagon Foundation", "volatility": 0.02, "base_price": 120},
    "HNT": {"name": "Hunter Association", "volatility": 0.032, "base_price": 90},
    "SHN": {"name": "Shinra Electric", "volatility": 0.04, "base_price": 150},
    "NRV": {"name": "Nerv HQ", "volatility": 0.048, "base_price": 110},
    "UAH": {"name": "U.A. Hero Agency", "volatility": 0.04, "base_price": 130},
    "TJO": {"name": "Tojo Clan", "volatility": 0.06, "base_price": 80},
    "AGR": {"name": "Aogiri Tree", "volatility": 0.10, "base_price": 60},
    "TRK": {"name": "Team Rocket", "volatility": 0.12, "base_price": 50},
    "NEX": {"name": "Nexus Index", "volatility": 0.09, "base_price": 200, "ceiling_mult": 2.5}
}

# Pagination settings
DECK_PER_PAGE      = 10
CARDS_PER_PAGE     = 10
BROWSE_PER_PAGE    = 10

try:   # bigger connection pool: many users at once no longer queue for a free connection
    from aiogram.client.session.aiohttp import AiohttpSession
    bot = Bot(token=BOT_TOKEN, session=AiohttpSession(limit=300))
except Exception:
    bot = Bot(token=BOT_TOKEN)
dp = Dispatcher()
main_router = Router()

DB_FILE = "database.json"

# ── Fast JSON ────────────────────────────────────────────────────────────────
# The whole DB is serialised on the event loop every few seconds. json.dumps(indent=2)
# is by far the slowest way to do that (indent disables the C encoder), and while it
# runs the bot answers nobody. orjson (pip install orjson) is ~10x faster still; without
# it we fall back to compact stdlib JSON, which is already several times faster.
try:
    import orjson

    def _dumps(obj) -> bytes:
        return orjson.dumps(obj, option=orjson.OPT_NON_STR_KEYS)

    _loads = orjson.loads
except ImportError:
    def _dumps(obj) -> bytes:
        return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")

    _loads = json.loads

# orjson refuses integers above 64 bits, which made every save fail ("Integer exceeds 64-bit range")
# until the bot was restarted. If that ever happens again, clamp the offending numbers, log where they
# were, and save normally instead of losing every change.
_INT64_MAX = 2**63 - 1
_raw_dumps = _dumps


def _clamp_big_ints(root) -> list:
    found, stack = [], [("db", root)]
    while stack:
        path, node = stack.pop()
        if isinstance(node, dict):
            items = list(node.items())
        elif isinstance(node, list):
            items = list(enumerate(node))
        else:
            continue
        for k, v in items:
            if isinstance(v, int) and not isinstance(v, bool) and abs(v) > _INT64_MAX:
                node[k] = _INT64_MAX if v > 0 else -_INT64_MAX
                found.append(f"{path}/{k}")
            elif isinstance(v, (dict, list)):
                stack.append((f"{path}/{k}", v))
    return found


def _dumps(obj):
    try:
        return _raw_dumps(obj)
    except TypeError as e:
        if "64-bit" not in str(e):
            raise
        found = _clamp_big_ints(obj)
        print(f"[DB] Clamped {len(found)} oversized number(s): {found[:10]}")
        return _raw_dumps(obj)

# ── In-memory DB cache ───────────────────────────────────────────────────────
_db_cache        = None
_db_dirty        = False
DB_SAVE_INTERVAL = 5

# ── In-memory state (Mutable, preserve references) ───────────────────────────
group_counters = {}
active_drops   = {} # Maps chat_id -> dict {"card_id": str, "time": float, "message_id": int}

# Shard drops: now and then a drop is a pile of shards instead of a card.
active_shard_drops = {}   # chat_id -> {"message_id", "time", "reward", "slots", "claimed": [(uid, name)]}
SHARD_DROP_CHANCE        = 0.05    # chance that a drop is a shard drop instead of a card
SHARD_DROP_REWARD        = 2500    # TOTAL shards in one drop, split evenly between the claimers
SHARD_DROP_SLOTS         = 3       # how many players can claim one drop
SHARD_DROP_MIN_MESSAGES  = 30      # messages a user must have sent in that group to claim
SHARD_DROP_EXPIRE_SECS   = 600     # unclaimed drops disappear after 10 minutes
SHARD_DROP_IMAGE_URL     = "https://i.ibb.co/nqMgQv1H/file-0000000033f8821185db0e3d59ab06e4.png"
bot_start_time = time.time()
total_messages = 0

spam_tracker = {}
shadow_banned = {}
ghost_banned  = set()
# uid -> {"reason": str|None, "expires_at": float|None, "banned_by": int, "banned_at": float}
# expires_at of None means permanent.
gban_meta = {}

spoiler_cache = {}
group_member_cache = {}
MEMBER_CACHE_TTL   = 3600

SPAM_WINDOW           = 10
SPAM_THRESHOLD        = 10
SHADOW_BAN_DUR        = 600
DROP_MIN_MEMBERS      = 40   # groups below this never get card drops

RARITIES     = ["Divine ❄️", "Elite ⚓", "Basic 🃏"]
RARITY_ORDER = {"Divine ❄️": 0, "Elite ⚓": 1, "Basic 🃏": 2}
RARITY_SAFE  = {"Divine ❄️": "divine", "Elite ⚓": "elite", "Basic 🃏": "basic"}
SAFE_RARITY  = {v: k for k, v in RARITY_SAFE.items()}

def format_rarity(r: str) -> str:
    r_lower = r.lower()
    if "divine" in r_lower: return "Divine ❄️"
    if "elite" in r_lower: return "Elite ⚓"
    if "basic" in r_lower: return "Basic 🃏"
    return r

def get_shop_rotation_seed() -> str:
    """Generates a stable date-string key to sync item pools globally."""
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")

# ==========================================
# DATABASE HELPERS
# ==========================================
def load_db() -> dict:
    global _db_cache
    if _db_cache is not None: return _db_cache
    if not os.path.exists(DB_FILE):
        _db_cache = {"users": {}, "global_cards": {}, "groups": {}, "settings": {}, "offline_store": {}, "market": {}, "promos": {}, "queries": {}}
        return _db_cache
    with open(DB_FILE, "rb") as f:
        try:
            _db_cache = _loads(f.read())
        except ValueError:
            _db_cache = {"users": {}, "global_cards": {}, "groups": {}, "settings": {}, "offline_store": {}, "market": {}, "promos": {}, "queries": {}}
    if "settings" not in _db_cache: _db_cache["settings"] = {}
    if "offline_store" not in _db_cache: _db_cache["offline_store"] = {}
    if "promos" not in _db_cache: _db_cache["promos"] = {}
    if "queries" not in _db_cache: _db_cache["queries"] = {}
    
    # Initialize Market DB if missing
    if "market" not in _db_cache or not _db_cache["market"]: 
        _db_cache["market"] = {}
        for sym, data in STOCKS.items():
            _db_cache["market"][sym] = {"current_price": data["base_price"], "history": [data["base_price"]] * 24}
            
    return _db_cache

_db_changed = False       # something changed since the last successful group backup
_restore_ok = True        # False if the startup restore from the group FAILED (never overwrite the backup then)
BACKUP_INTERVAL_MIN = int(os.environ.get("BACKUP_INTERVAL_MIN", "20"))


def save_db(data: dict = None):
    global _db_cache, _db_dirty, _db_changed
    if data is not None: _db_cache = data
    _db_dirty = True
    _db_changed = True

def _flush_db(force: bool = False):
    """Fully synchronous flush for callers outside the async event loop
    (e.g. an on_shutdown handler where nothing else can race with it)."""
    global _db_dirty
    if (not _db_dirty and not force) or _db_cache is None: return
    try:
        payload = _dumps(_db_cache)
        _write_db_payload(payload)
        _db_dirty = False
    except Exception as e:
        print(f"[DB] Save error: {e}")

_db_write_lock = threading.Lock()

def _write_db_payload(payload: str):
    """Pure disk I/O on an already-serialized string — safe to run on a
    background thread since it never touches the live _db_cache dict."""
    if isinstance(payload, str):
        payload = payload.encode("utf-8")
    # One write at a time, each with its own temp file: two overlapping saves used to share
    # "database.json.tmp", and the second os.replace() then failed with "No such file".
    with _db_write_lock:
        tmp = f"{DB_FILE}.{os.getpid()}.{threading.get_ident()}.tmp"
        with open(tmp, "wb") as f:
            f.write(payload)
        os.replace(tmp, DB_FILE)

async def _async_flush_db(force: bool = False):
    """Async-safe flush: serializes _db_cache synchronously on the calling
    (main event-loop) coroutine — no `await` happens mid-serialization, so no
    other coroutine can mutate the dict while json.dumps() iterates it — then
    hands only the resulting plain string off to a background thread for the
    slow disk write. Use this (not _flush_db) from any async context; a bare
    `asyncio.to_thread(_flush_db)` would run the serialization itself on the
    background thread while request handlers keep mutating _db_cache on the
    main thread, which can crash json.dumps() mid-write."""
    global _db_dirty
    if (not _db_dirty and not force) or _db_cache is None: return
    try:
        payload = _dumps(_db_cache)
        _db_dirty = False
        await asyncio.to_thread(_write_db_payload, payload)
    except Exception as e:
        print(f"[DB] Save error: {e}")
        _db_dirty = True  # retry next cycle instead of silently losing the update

async def periodic_save():
    while True:
        await asyncio.sleep(DB_SAVE_INTERVAL)
        await _async_flush_db()

        # Flush vlogs database in a separate non-blocking thread
        try:
            import vlog
            if vlog._vlogs_dirty:
                await asyncio.to_thread(vlog._flush_vlogs)
        except Exception:
            pass


async def flush_db_now():
    """Force an immediate to-disk flush, bypassing the normal
    5-second periodic save interval.

    save_db() only marks the in-memory cache dirty; the actual disk write
    is deferred to periodic_save(). That's fine for routine state, but for
    currency/inventory-critical actions (purchases, trades) it leaves a
    window where a crash or restart before the next flush silently rolls
    the action back on disk even though the user already saw it succeed —
    letting them repeat the action after the bot comes back up. Call this
    right after save_db() for any mutation where that would matter.
    """
    await _async_flush_db(force=True)



_backup_lock = None


async def perform_backup() -> bool:
    """Serialised: two overlapping backups would both write database.zip at once
    and could leave a corrupt archive."""
    global _backup_lock
    if _backup_lock is None:
        _backup_lock = asyncio.Lock()
    async with _backup_lock:
        return await _perform_backup()


async def _perform_backup() -> bool:
    if not _restore_ok:
        # The restore at startup failed, so what is in memory may be an EMPTY database. Uploading it
        # would replace the good pinned backup and delete it. Refuse until a restart restores properly.
        print("[BACKUP] Skipped: the startup restore failed, not overwriting the pinned backup.")
        return False
    # Force flush both cached databases directly to disk before archiving
    await _async_flush_db(force=True)
    try:
        import vlog
        await asyncio.to_thread(vlog._flush_vlogs, force=True)
    except Exception as e:
        print(f"[BACKUP] Failed flushing vlogs to disk: {e}")
        
    try:
        chat = await bot.get_chat(DATABASE_BACKUP_ID)
        old_pinned_id = chat.pinned_message.message_id if chat.pinned_message else None
        
        # Package database.json, vlog.json, and the banners/ image folder into database.zip.
        # Banner template images live on disk (not inside database.json itself — see
        # banners.py's BANNERS_DIR) but must ride along in the same backup/restore
        # cycle, or a redeploy wipes them even though the db entries referencing
        # them survive.
        zip_path = "database.zip"
        def create_zip():
            with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zipf:
                if os.path.exists("database.json") and os.path.getsize("database.json") > 0:
                    zipf.write("database.json")
                if os.path.exists("vlog.json") and os.path.getsize("vlog.json") > 0:
                    zipf.write("vlog.json")
                if os.path.isdir("banners"):
                    for root, _dirs, files in os.walk("banners"):
                        for fname in files:
                            full = os.path.join(root, fname)
                            zipf.write(full, arcname=full)
                    
        await asyncio.to_thread(create_zip)
        
        doc = FSInputFile(zip_path, filename="database.zip")
        msg = await bot.send_document(
            DATABASE_BACKUP_ID, 
            document=doc, 
            caption=f"📦 Automated ZIP Backup\n📅 {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC"
        )
        await bot.pin_chat_message(DATABASE_BACKUP_ID, msg.message_id, disable_notification=True)
        # Only now is the new backup safe, so the previous one can go.
        if old_pinned_id and old_pinned_id != msg.message_id:
            try:
                await bot.delete_message(DATABASE_BACKUP_ID, old_pinned_id)
            except Exception:
                pass
        print("[BACKUP] Successfully backed up database.zip and pinned to backup group.")
        return True
    except Exception as e:
        print(f"[BACKUP] Task failed: {e}")
        return False


async def backup_to_group():
    """On Railway/Render the disk may be wiped on every restart, so the group backup IS the database.
    The first backup runs after 90 s (not after 20 minutes: a service that restarts more often than
    that would never back up at all), then every BACKUP_INTERVAL_MIN minutes, only when data changed."""
    global _db_changed
    await asyncio.sleep(90)
    while True:
        if _db_changed:
            _db_changed = False
            ok = await perform_backup()
            if not ok:
                _db_changed = True      # try again next cycle
        await asyncio.sleep(max(1, BACKUP_INTERVAL_MIN) * 60)


async def load_from_group():
    """Restore with retries. A single failed Telegram call at boot used to leave the bot running on an
    EMPTY database, and the next backup then replaced the good one."""
    global _restore_ok
    status = None
    for attempt in range(1, 5):
        status = await _load_from_group_once()
        if status != "error":
            break
        print(f"⚠️ Restore attempt {attempt} failed, retrying...")
        await asyncio.sleep(3 * attempt)
    _restore_ok = status != "error"
    if not _restore_ok:
        print("❌ Could not restore the database from the group. Backups are paused so the old backup is not overwritten.")


async def _load_from_group_once():
    global _db_cache

    # Skip restore if local database.json is already present and non-empty
    if os.path.exists(DB_FILE) and os.path.getsize(DB_FILE) > 0:
        print("✅ Local database found and non-empty — skipping group restore.")
        return "skipped"

    print("🔄 Local database missing/empty — checking pinned backup in group...")
    try:
        chat = await bot.get_chat(DATABASE_BACKUP_ID)
        if chat.pinned_message and chat.pinned_message.document:
            doc = chat.pinned_message.document
            file_name = doc.file_name or ""
            
            if file_name.endswith(".zip"):
                file_info = await bot.get_file(doc.file_id)
                zip_path = "database.zip"
                await bot.download_file(file_info.file_path, destination=zip_path)
                
                # Extract database.json and vlog.json from the ZIP package
                def extract_zip():
                    with zipfile.ZipFile(zip_path, "r") as zipf:
                        zipf.extractall()
                        
                await asyncio.to_thread(extract_zip)
                
                # Clear memory caches to force a fresh disk reload
                _db_cache = None
                try:
                    import vlog
                    vlog._vlogs_cache = {}
                except Exception:
                    pass
                print("✅ Successfully restored and extracted database.json and vlog.json from database.zip.")
                
            elif file_name.endswith(".json"):
                # Handle legacy migration gracefully
                print("⚠️ Legacy database.json detected in backup channel. Initiating automatic transition...")
                file_info = await bot.get_file(doc.file_id)
                await bot.download_file(file_info.file_path, destination=DB_FILE)
                
                _db_cache = None  # Force re-read
                print("✅ Legacy database.json successfully restored. Upgrading backup archive to ZIP format...")
                
                # Trigger an immediate backup to package database.json and empty/existing vlog.json into database.zip
                asyncio.create_task(perform_backup())
                
            else:
                print(f"⚠️ Pinned message is an unrecognized file format: {file_name}")
        else:
            print("⚠️ No pinned document found in the backup group.")
    except Exception as e:
        print(f"❌ Failed to restore backup from group: {e}")
        return "error"
    return "ok"


async def init_db_on_startup():
    """Single entrypoint to call once, before anything else touches the DB."""
    await load_from_group()
    load_db()

def ensure_user(user_id, name, username=None) -> dict:
    db = load_db()
    uid = str(user_id)
    if uid not in db["users"]:
        db["users"][uid] = {
            "name": name, 
            "username": username, 
            "cards": {}, 
            "total_claimed": 0, 
            "joined": int(time.time()), 
            "sort_pref": "default",
            "nexus_shards": 0,
            "redeem_shards": 0,
            "last_daily": 0,
            "last_weekly": 0,
            "roll_count": 0,
            "roll_reset": 0,
            "throw_count": 0,
            "throw_reset": 0,
            "stocks": {},
            "daily_purchases": {
                "date": "",
                "bought": [],
                "free_refreshes_used": 0,
                "paid_refreshes_used": 0,
                "refresh_seed_offset": 0
            },
            "daily_stock_bought": {
                "date": "",
                "amount": 0
            },
            "referred_by": None,
            "referrals": [],
            "referral_rewarded": False,
            "last_mine": 0,
            "last_earn": 0,
            "default_versus_mode": "Mix",
            "query_daily": {"date": "", "count": 0}
        }
        save_db()
    else:
        updated = False
        if db["users"][uid].get("name") != name:
            db["users"][uid]["name"] = name
            updated = True
        if db["users"][uid].get("username") != username:
            db["users"][uid]["username"] = username
            updated = True
        if "sort_pref" not in db["users"][uid]:
            db["users"][uid]["sort_pref"] = "default"
            updated = True
        if "nexus_shards" not in db["users"][uid]:
            db["users"][uid]["nexus_shards"] = 0
            updated = True
        if "redeem_shards" not in db["users"][uid]:
            db["users"][uid]["redeem_shards"] = 0
            updated = True
        if "last_daily" not in db["users"][uid]:
            db["users"][uid]["last_daily"] = 0
            updated = True
        if "last_weekly" not in db["users"][uid]:
            db["users"][uid]["last_weekly"] = 0
            updated = True
        if "roll_count" not in db["users"][uid]:
            db["users"][uid]["roll_count"] = 0
            updated = True
        if "roll_reset" not in db["users"][uid]:
            db["users"][uid]["roll_reset"] = 0
            updated = True
        if "throw_count" not in db["users"][uid]:
            db["users"][uid]["throw_count"] = 0
            updated = True
        if "throw_reset" not in db["users"][uid]:
            db["users"][uid]["throw_reset"] = 0
            updated = True
        if "stocks" not in db["users"][uid]:
            db["users"][uid]["stocks"] = {}
            updated = True
        if "last_earn" not in db["users"][uid]:
            db["users"][uid]["last_earn"] = 0
            updated = True
            
        # Hardened safety sweep of Online Store reroll keys
        daily_purchases = db["users"][uid].setdefault("daily_purchases", {})
        if not isinstance(daily_purchases, dict):
            db["users"][uid]["daily_purchases"] = {
                "date": "",
                "bought": [],
                "free_refreshes_used": 0,
                "paid_refreshes_used": 0,
                "refresh_seed_offset": 0
            }
            updated = True
        else:
            if "date" not in daily_purchases: daily_purchases["date"] = ""; updated = True
            if "bought" not in daily_purchases: daily_purchases["bought"] = []; updated = True
            if "free_refreshes_used" not in daily_purchases: daily_purchases["free_refreshes_used"] = 0; updated = True
            if "paid_refreshes_used" not in daily_purchases: daily_purchases["paid_refreshes_used"] = 0; updated = True
            if "refresh_seed_offset" not in daily_purchases: daily_purchases["refresh_seed_offset"] = 0; updated = True

        # Safety sweep of daily stock buy limit keys
        daily_stock_bought = db["users"][uid].setdefault("daily_stock_bought", {})
        if not isinstance(daily_stock_bought, dict):
            db["users"][uid]["daily_stock_bought"] = {
                "date": "",
                "amount": 0
            }
            updated = True
        else:
            if "date" not in daily_stock_bought: daily_stock_bought["date"] = ""; updated = True
            if "amount" not in daily_stock_bought: daily_stock_bought["amount"] = 0; updated = True
            
        if "referred_by" not in db["users"][uid]:
            db["users"][uid]["referred_by"] = None
            updated = True
        if "referrals" not in db["users"][uid]:
            db["users"][uid]["referrals"] = []
            updated = True
        if "referral_rewarded" not in db["users"][uid]:
            db["users"][uid]["referral_rewarded"] = False
            updated = True
        if "last_mine" not in db["users"][uid]:
            db["users"][uid]["last_mine"] = 0
            updated = True
        if "default_versus_mode" not in db["users"][uid]:
            db["users"][uid]["default_versus_mode"] = "Mix"
            updated = True

        # Safety sweep of /query daily-limit tracker
        query_daily = db["users"][uid].setdefault("query_daily", {})
        if not isinstance(query_daily, dict):
            db["users"][uid]["query_daily"] = {"date": "", "count": 0}
            updated = True
        else:
            if "date" not in query_daily: query_daily["date"] = ""; updated = True
            if "count" not in query_daily: query_daily["count"] = 0; updated = True

        if updated: save_db()
    return db

# ==========================================
# REDEEM SHARDS (separate, non-transferable balance)
# ==========================================
# - Stored per user in user["redeem_shards"] (separate from user["nexus_shards"]).
# - Comes ONLY from /redeem promo codes.
# - Can be spent ONLY in the online Store (cards + paid refresh) and in Mines.
# - Never usable for /sgive, the offline marketplace, or anything that pays another user.
# - Mines bets funded by Redeem Shards pay their winnings back as Redeem Shards
#   (same share as the bet), so Mines can't be used to turn them into normal shards.
BONUS_KEY = "redeem_shards"

def get_bonus(user: dict) -> int:
    return int(user.get(BONUS_KEY, 0) or 0)

def add_bonus(user: dict, amount: int) -> None:
    user[BONUS_KEY] = get_bonus(user) + int(amount)

def spendable_shards(user: dict) -> int:
    """Total usable in Store / Mines = redeem shards + normal shards."""
    return get_bonus(user) + int(user.get("nexus_shards", 0) or 0)

def spend_shards(user: dict, amount: int):
    """Take `amount` (redeem shards first, then normal shards).
    Returns (bonus_used, real_used), or None if the user can't afford it (nothing is changed)."""
    if amount < 0 or spendable_shards(user) < amount:
        return None
    bonus_used = min(get_bonus(user), amount)
    real_used = amount - bonus_used
    user[BONUS_KEY] = get_bonus(user) - bonus_used
    user["nexus_shards"] = int(user.get("nexus_shards", 0) or 0) - real_used
    return bonus_used, real_used

def credit_payout(user: dict, payout: int, bet: int, bonus_part: int) -> None:
    """Pay a Mines win back in the same mix the bet was paid in."""
    bonus_part = max(0, min(int(bonus_part or 0), bet))
    bonus_share = (payout * bonus_part // bet) if bet > 0 else 0
    if bonus_share:
        add_bonus(user, bonus_share)
    user["nexus_shards"] = int(user.get("nexus_shards", 0) or 0) + (payout - bonus_share)

def ensure_group(chat_id, chat_title):
    db  = load_db()
    cid = str(chat_id)
    if cid not in db["groups"]:
        db["groups"][cid] = {
            "title": chat_title, 
            "joined": int(time.time()), 
            "drops": 0, 
            "claims": 0,
            "spawn_min": 100,
            "spawn_max": 110
        }
        save_db()
    return db

def load_settings():
    db = load_db()
    
    ghost_banned.clear()
    for uid in db["settings"].get("ghost_banned", []):
        ghost_banned.add(int(uid))

    gban_meta.clear()
    for k, v in db["settings"].get("gban_meta", {}).items():
        gban_meta[int(k)] = v
        
    shadow_banned.clear()
    now = time.time()
    raw_shadows = db["settings"].get("shadow_banned", {})
    for k, v in list(raw_shadows.items()):
        if v > now:
            shadow_banned[int(k)] = v

def get_mention(user_id, name):
    safe = str(name).replace("<", "&lt;").replace(">", "&gt;")
    return f'<a href="tg://user?id={user_id}">{safe}</a>'

# ==========================================
# GHOST & SHADOW BAN PROTECTION HELPERS
# ==========================================
def is_ghost_banned(uid: int) -> bool:
    if uid in ADMIN_IDS: return False
    if uid not in ghost_banned: return False

    meta = gban_meta.get(uid)
    if meta and meta.get("expires_at") and time.time() > meta["expires_at"]:
        ghost_banned.discard(uid)
        gban_meta.pop(uid, None)
        db = load_db()
        db["settings"]["ghost_banned"] = list(ghost_banned)
        db["settings"]["gban_meta"] = {str(k): v for k, v in gban_meta.items()}
        save_db()
        return False
    return True


_GBAN_DURATION_RE = re.compile(r'^(\d+)(w|d|h|m)$')
_GBAN_DURATION_MULTIPLIERS = {"m": 60, "h": 3600, "d": 86400, "w": 604800}

def parse_gban_duration_token(token: str):
    """Parses a /gban duration token."""
    t = token.strip().lower()
    if t in ("permanent", "perm", "forever"):
        return "permanent"
    m = _GBAN_DURATION_RE.match(t)
    if not m:
        return None
    amount, unit = int(m.group(1)), m.group(2)
    return amount * _GBAN_DURATION_MULTIPLIERS[unit]


def format_duration_seconds(seconds: int) -> str:
    """Human-readable duration for display."""
    seconds = int(seconds)
    days, rem = divmod(seconds, 86400)
    hours, rem = divmod(rem, 3600)
    minutes, _ = divmod(rem, 60)
    parts = []
    if days: parts.append(f"{days}d")
    if hours: parts.append(f"{hours}h")
    if minutes and not days: parts.append(f"{minutes}m")
    return " ".join(parts) if parts else "less than a minute"

def format_wait_mmss(seconds) -> str:
    """Formats a remaining-duration in seconds as MM:SS (or H:MM:SS if over an hour)."""
    seconds = max(0, int(seconds))
    hours, rem = divmod(seconds, 3600)
    minutes, secs = divmod(rem, 60)
    if hours:
        return f"{hours}:{minutes:02d}:{secs:02d}"
    return f"{minutes}:{secs:02d}"

def is_shadow_banned(uid: int) -> bool:
    if uid in ADMIN_IDS: return False
    if uid not in shadow_banned: return False
    if time.time() > shadow_banned[uid]:
        shadow_banned.pop(uid, None)
        db = load_db()
        db["settings"]["shadow_banned"] = shadow_banned
        save_db()
        return False
    return True

# ==========================================
# SHARED MINIGAME REWARD POOL (Versus + Guess-the-Card)
# Both minigames draw from the SAME daily shard pool per user, so hitting
# the cap in one game blocks further rewards in the other for the day.
# ==========================================
DAILY_MINIGAME_REWARD_CAP = 3300

def get_daily_minigame_rewards(user_data: dict) -> dict:
    """Returns (and resets if stale) the user's shared daily minigame reward tracker."""
    today_str = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    rewards = user_data.setdefault("minigame_rewards_today", {"date": "", "shards": 0})
    if rewards.get("date") != today_str:
        rewards["date"] = today_str
        rewards["shards"] = 0
    return rewards

def get_query_daily_tracker(user_data: dict) -> dict:
    """Returns (and resets if stale) the user's daily /query submission tracker."""
    today_str = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    tracker = user_data.setdefault("query_daily", {"date": "", "count": 0})
    if tracker.get("date") != today_str:
        tracker["date"] = today_str
        tracker["count"] = 0
    return tracker

def check_spam(uid: int) -> bool:
    if uid in ADMIN_IDS: return False
    # Already shadow-banned: do not count their messages, so the ban
    # message is not triggered again and the ban is not extended.
    if is_shadow_banned(uid):
        spam_tracker[uid] = []
        return False
    now = time.time()
    spam_tracker.setdefault(uid, [])
    spam_tracker[uid] = [t for t in spam_tracker[uid] if now - t < SPAM_WINDOW]
    spam_tracker[uid].append(now)
    if len(spam_tracker[uid]) >= SPAM_THRESHOLD:
        spam_tracker[uid] = []
        shadow_banned[uid] = now + SHADOW_BAN_DUR
        db = load_db()
        db["settings"]["shadow_banned"] = shadow_banned
        save_db()
        return True
    return False

async def group_has_min_members(chat_id: int) -> bool:
    """True if the group has at least DROP_MIN_MEMBERS members (card drops allowed).
    Count is cached for MEMBER_CACHE_TTL. If Telegram cannot be reached, a stale
    cached count is used; with no count at all the drop is skipped."""
    now = time.time()
    cached_count, last_checked = group_member_cache.get(chat_id, (None, 0))
    if cached_count is not None and (now - last_checked) < MEMBER_CACHE_TTL:
        return cached_count >= DROP_MIN_MEMBERS
    try:
        count = await bot.get_chat_member_count(chat_id)
        group_member_cache[chat_id] = (count, now)
        return count >= DROP_MIN_MEMBERS
    except Exception:
        if cached_count is not None:
            return cached_count >= DROP_MIN_MEMBERS
        return False

# ==========================================
# TARGET RESOLVER FOR ADMIN COMMANDS
# ==========================================
async def resolve_target(args: str, message: Message) -> tuple[int, str]:
    if message.reply_to_message and message.reply_to_message.from_user:
        u = message.reply_to_message.from_user
        return u.id, u.first_name
    if not args:
        return None, None
    target = args.strip()
    if target.isdigit():
        uid = int(target)
        db = load_db()
        name = db["users"].get(str(uid), {}).get("name", "User")
        return uid, name
    clean_target = target.lstrip("@").lower()
    db = load_db()
    for uid, udata in db["users"].items():
        if udata.get("username") and udata["username"].lower() == clean_target:
            return int(uid), udata["name"]
    return None, None

# ==========================================
# PUBLIC BAN & UNBAN LOGGER HELPERS
# ==========================================
async def log_gban_to_public(banned_uid: int, banned_name: str, duration_str: str, reason_str: str, admin_uid: int, admin_name: str):
    """Sends a public global ban alert to the designated logs channel inside Topic 3."""
    banned_mention = get_mention(banned_uid, banned_name)
    admin_mention = get_mention(admin_uid, admin_name)
    
    log_text = (
        "<b>⊘ NEW GLOBAL BAN ISSUED</b>\n\n"
        f"<b>Banned User:</b> {banned_mention}\n"
        f"<b>User ID:</b> <code>{banned_uid}</code>\n"
        f"<b>Duration:</b> {duration_str}\n"
        f"<b>Reason:</b> {reason_str}\n\n"
        f"<b>Nex Master:</b> {admin_mention}\n\n"
        "<blockquote>Play fair. Respect everyone.</blockquote>"
    )
    try:
        await bot.send_message(
            chat_id=PUBLIC_LOG_GROUP_ID,
            text=log_text,
            message_thread_id=LOG_THREAD_BAN,
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        print(f"[LOG] Failed to send public gban log to Topic {LOG_THREAD_BAN}: {e}")


async def log_gunban_to_public(unbanned_uid: int, unbanned_name: str, admin_uid: int, admin_name: str):
    """Sends a public global unban alert to the designated logs channel inside Topic 3."""
    unbanned_mention = get_mention(unbanned_uid, unbanned_name)
    admin_mention = get_mention(admin_uid, admin_name)
    
    log_text = (
        "<b>⊘ GLOBAL BAN REMOVED</b>\n\n"
        f"<b>Unbanned User:</b> {unbanned_mention}\n"
        f"<b>User ID:</b> <code>{unbanned_uid}</code>\n\n"
        f"<b>Nex Master:</b> {admin_mention}\n\n"
        "<blockquote>Everyone deserves a second chance. Use it wisely.</blockquote>"
    )
    try:
        await bot.send_message(
            chat_id=PUBLIC_LOG_GROUP_ID,
            text=log_text,
            message_thread_id=LOG_THREAD_BAN,
            parse_mode=ParseMode.HTML
        )
    except Exception as e:
        print(f"[LOG] Failed to send public gunban log to Topic {LOG_THREAD_BAN}: {e}")


# ==========================================
# Halloween edition card caption (kept after the event ended)
# ==========================================
def is_halloween_card(global_card) -> bool:
    if not isinstance(global_card, dict):
        return False
    return global_card.get("event") == "halloween" or "🎃" in str(global_card.get("name", ""))


def is_diwali_edition_card(global_card) -> bool:
    """Diwali edition card check (diwali.py was removed; the cards themselves stay in the DB)."""
    if not isinstance(global_card, dict):
        return False
    return global_card.get("event") == "diwali" or "🪔" in str(global_card.get("name", ""))


def halloween_flex_line(global_card: dict) -> str:
    """Caption suffix for flex/inline captions ('' for normal cards)."""
    if is_halloween_card(global_card):
        return "\n\n<b><i>This is a halloween (🎃) edition card !</i></b>"
    if is_diwali_edition_card(global_card):
        return "\n\n<b><i>This is a diwali (🪔) edition card !</i></b>"
    return ""
