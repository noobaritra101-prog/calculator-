import io
import re
import ast
import copy
import os
import sys
import time
import json
import uuid
import asyncio
import traceback
import random
import difflib
from html import escape as _html_esc
import aiohttp
from datetime import datetime, timezone
from aiogram import F
from aiogram.types import Message, CallbackQuery, InlineKeyboardMarkup, InlineKeyboardButton, InputMediaPhoto, FSInputFile
from aiogram.filters import Command, CommandObject
from aiogram.enums import ParseMode, ChatType, ButtonStyle
from aiogram.exceptions import TelegramRetryAfter, TelegramForbiddenError, TelegramBadRequest

import config # 👈 FIXED: Added the missing config import

from config import (
    bot, main_router, ADMIN_IDS, SUPREME_OWNER_ID, DB_GROUP_ID,
    RARITIES, format_rarity, load_db, save_db, perform_backup,
    get_mention, resolve_target, bot_start_time, DB_FILE,
    BROWSE_PER_PAGE, RARITY_SAFE, SAFE_RARITY,
    is_ghost_banned, is_shadow_banned, ensure_user,
    parse_gban_duration_token, format_duration_seconds,
    log_gban_to_public, log_gunban_to_public, # 👈 Added
    QUERY_GROUP_ID, active_drops, get_bonus, active_shard_drops
)

from handlers import (
    _seed_builtin_promos, _trigger_shard_drop, smart_reply,
    _get_join_targets, _save_join_targets, _fj_settings, _get_join_style,
    _get_join_btn_text, _fj_set_map, _join_btn,
)

# deck.py owns the ad-reward system and its shared error logger — reuse the
# same objects here rather than duplicating them, so /dlog and /bug read the
# exact log file (and get_user_from_db logic) deck.py itself writes to.
from deck import get_user_from_db, DLOG_PATH, dlog, ADSGRAM_ADS_PER_CYCLE, BACKEND_PUBLIC_URL, _today_str

# Shared banner detection/storage helpers — build_profile_banner() (used by
# handlers.py's /profile) and all banner-related commands (/ab, /rb,
# /lbanner, /set_default, /mybanners) now live entirely in banners.py; only
# get_active_banner_id() is needed here, for /check's user inspector.
from banners import get_active_banner_id

# ==========================================
# ADMIN ACTIVITY LOGGER (/adl)
# ==========================================
ADMIN_LOG_FILE = "admins_history.logs"
ADMIN_LOG_ROTATE_SECONDS = 30 * 24 * 3600  # ~1 month

def _admin_log_needs_rotation() -> bool:
    """True if the current log file is older than the rotation window (or unreadable)."""
    if not os.path.exists(ADMIN_LOG_FILE):
        return False
    try:
        with open(ADMIN_LOG_FILE, "r", encoding="utf-8") as f:
            first_line = f.readline().strip()
        if first_line.startswith("# LOG STARTED:"):
            started_ts = float(first_line.split(":", 1)[1].strip())
            return (time.time() - started_ts) >= ADMIN_LOG_ROTATE_SECONDS
    except Exception:
        pass
    return True  # unreadable/corrupt header — safest to rotate

def log_admin_action(admin_id: int, admin_name: str, action: str, details: str = ""):
    """Append an entry to the rolling admin activity log.
    The file auto-rotates: once it's ~1 month old, it's deleted and a
    fresh one starts on the next logged action."""
    try:
        if _admin_log_needs_rotation():
            os.remove(ADMIN_LOG_FILE)
    except Exception:
        pass

    is_new = not os.path.exists(ADMIN_LOG_FILE)
    try:
        with open(ADMIN_LOG_FILE, "a", encoding="utf-8") as f:
            if is_new:
                f.write(f"# LOG STARTED: {time.time()}\n")
                f.write("# Admin/Owner activity log — resets automatically every ~30 days\n")
                f.write("=" * 60 + "\n")
            ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            line = f"[{ts}] {admin_name} ({admin_id}) — {action}"
            if details:
                line += f": {details}"
            f.write(line + "\n")
    except Exception as e:
        print(f"[ADMIN_LOG] Failed to write entry: {e}")

@main_router.message(Command("adl"))
async def admin_log_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return

    if _admin_log_needs_rotation():
        try:
            os.remove(ADMIN_LOG_FILE)
        except Exception:
            pass

    if not os.path.exists(ADMIN_LOG_FILE):
        await message.reply("📄 No admin activity has been logged yet this cycle.", parse_mode=ParseMode.HTML)
        return

    try:
        doc = FSInputFile(ADMIN_LOG_FILE, filename="admins_history.logs")
        await message.reply_document(document=doc, caption="📜 <b>Admin Activity Log</b>", parse_mode=ParseMode.HTML)
    except Exception as e:
        await message.reply(f"⚠️ Failed to send log file: {e}", parse_mode=ParseMode.HTML)

# ==========================================
# /dlog COMMAND (SEND dlog.txt — ADMIN ONLY)
# Moved here from deck.py so every admin command lives in one place.
# ==========================================
@main_router.message(Command("dlog"))
async def dlog_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS:
        return

    if not os.path.exists(DLOG_PATH) or os.path.getsize(DLOG_PATH) == 0:
        await message.reply("<b>dlog.txt</b> is empty — no errors logged.", parse_mode=ParseMode.HTML)
        return

    # Flush the handler so the very latest error (if any just happened) is
    # actually on disk before we read/send the file.
    for h in dlog.handlers:
        h.flush()

    await message.reply_document(
        FSInputFile(DLOG_PATH),
        caption=f"<b>dlog.txt</b> — {os.path.getsize(DLOG_PATH)} bytes",
        parse_mode=ParseMode.HTML
    )


# ==========================================
# /bug <user_id> COMMAND — LIVE DIAGNOSTIC (ADMIN ONLY, bot DM only)
# ==========================================
# Pulls together the three things that actually explain "the web app won't
# load for me": their DB/ban state, a live hit against the SAME endpoint the
# mini app itself calls (so we see real status/latency, not a guess), and
# any dlog.txt entries tagged with their ID — including /clientlog reports
# the frontend already sends for network/JS failures the backend would
# otherwise never see.
@main_router.message(Command("bug"))
async def bug_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS:
        return

    # Only usable in the bot's DM — silently ignore if run in a group/supergroup/channel.
    if message.chat.type != "private":
        return

    if not command.args or not command.args.strip().isdigit():
        await message.reply("<b>Usage:</b> <code>/bug &lt;user_id&gt;</code>", parse_mode=ParseMode.HTML)
        return

    target_uid = command.args.strip()
    lines = [f"<b>「 BUG REPORT — {target_uid} 」</b>", "━━━━━━━━━━━━━━━━━"]

    # 1. DB / ban state
    db = load_db()
    actual_key, user_data = get_user_from_db(db, target_uid)
    if not user_data:
        ensure_user(target_uid, "User", None)
        db = load_db()
        actual_key, user_data = get_user_from_db(db, target_uid)

    if not user_data:
        lines.append("<b>DB record:</b> not found (even after ensure_user)")
    else:
        cards = user_data.get("cards", {}) if isinstance(user_data.get("cards"), dict) else {}
        progress = user_data.get("ad_progress", {}) if isinstance(user_data.get("ad_progress"), dict) else {}
        uid_int = int(target_uid)
        lines.append(f"<b>DB key:</b> <code>{actual_key}</code> ({type(actual_key).__name__})")
        lines.append(f"<b>Cards owned:</b> {len(cards)}  |  <b>Shards:</b> {user_data.get('nexus_shards', 0)}  |  <b>Redeem Shards:</b> {get_bonus(user_data)}")
        lines.append(f"<b>Ghost banned:</b> {is_ghost_banned(uid_int)}  |  <b>Shadow banned:</b> {is_shadow_banned(uid_int)}")
        lines.append(
            f"<b>Ad progress:</b> {progress.get('watched', 0)}/{ADSGRAM_ADS_PER_CYCLE} "
            f"(date={progress.get('date', '—')}, claimed={progress.get('claimed', False)})"
        )

    # 2. Live reachability check — same endpoint the deck mini app calls
    lines.append("━━━━━━━━━━━━━━━━━")
    check_url = f"{BACKEND_PUBLIC_URL}/api/deck/state/{target_uid}"
    t0 = time.monotonic()
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=10)) as session:
            async with session.get(check_url) as resp:
                elapsed_ms = int((time.monotonic() - t0) * 1000)
                lines.append(f"<b>/api/deck/state check:</b> HTTP {resp.status} in {elapsed_ms}ms")
                if resp.status == 200:
                    try:
                        data = await resp.json()
                        if data.get("error"):
                            lines.append("Endpoint responded but flagged <code>error: true</code> internally — check dlog.txt for the crash.")
                    except Exception:
                        lines.append("Response wasn't valid JSON")
    except Exception as e:
        elapsed_ms = int((time.monotonic() - t0) * 1000)
        lines.append(f"<b>/api/deck/state check:</b> FAILED after {elapsed_ms}ms — {type(e).__name__}: {e}")

    # 3. Recent dlog.txt entries mentioning this user (includes /clientlog hits)
    lines.append("━━━━━━━━━━━━━━━━━")
    matches = []
    if os.path.exists(DLOG_PATH):
        for h in dlog.handlers:
            h.flush()
        try:
            with open(DLOG_PATH, "r", encoding="utf-8") as f:
                matches = [ln.rstrip() for ln in f if target_uid in ln]
        except Exception as e:
            matches = [f"(failed to read dlog.txt: {e})"]

    if matches:
        recent = matches[-5:]
        lines.append(f"<b>dlog.txt hits ({len(matches)} total, showing last {len(recent)}):</b>")
        for m in recent:
            safe = m.replace("<", "&lt;").replace(">", "&gt;")[:300]
            lines.append(f"<code>{safe}</code>")
    else:
        lines.append("<b>dlog.txt:</b> no entries mention this user ID")

    await message.reply("\n".join(lines), parse_mode=ParseMode.HTML)


# ==========================================
# /adstats COMMAND — AD WATCH/CLAIM STATS (ADMIN ONLY)
# ==========================================
# Ad watch counts only ever live in each user's per-day ad_progress dict,
# which resets on the next UTC day the user is touched — there's no
# separate all-time counter anywhere in the db. So this reports an
# aggregate snapshot of today's activity across every user, not a
# historical lifetime total; it's the only accurate number this data
# supports.
@main_router.message(Command("adstats"))
async def adstats_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS:
        return

    db = load_db()
    users = db.get("users", {}) if isinstance(db, dict) else {}
    today = _today_str()

    total_users = len(users)
    active_today = 0
    views_today = 0
    completed_today = 0
    claimed_today = 0
    ready_unclaimed = 0

    for user_data in users.values():
        if not isinstance(user_data, dict):
            continue
        progress = user_data.get("ad_progress")
        if not isinstance(progress, dict) or progress.get("date") != today:
            continue
        watched = progress.get("watched", 0)
        if watched > 0:
            active_today += 1
            views_today += watched
        if watched >= ADSGRAM_ADS_PER_CYCLE:
            completed_today += 1
        if progress.get("claimed"):
            claimed_today += 1
        elif watched >= ADSGRAM_ADS_PER_CYCLE:
            ready_unclaimed += 1

    lines = [
        "<b>「 AD STATS — TODAY 」</b>",
        "━━━━━━━━━━━━━━━━━",
        f"<b>Total users:</b> {total_users}",
        f"<b>Watched at least 1 ad today:</b> {active_today}",
        f"<b>Total ad views today:</b> {views_today}",
        f"<b>Hit today's requirement ({ADSGRAM_ADS_PER_CYCLE}/{ADSGRAM_ADS_PER_CYCLE}):</b> {completed_today}",
        f"<b>Claimed today's reward:</b> {claimed_today}",
        f"<b>Ready to claim but haven't yet:</b> {ready_unclaimed}",
    ]
    await message.reply("\n".join(lines), parse_mode=ParseMode.HTML)


# ==========================================
# SAFE ANIME-NAME <-> CALLBACK KEY MAPPING
# ==========================================
# Telegram callback_data has a hard 64-byte limit, so long anime titles
# can't be embedded directly. Previously this was "solved" by truncating
# the name to 35 characters, which silently corrupted any title longer
# than that (e.g. "The Angel Next Door Spoils Me Rotten" — 36 chars) and
# broke exact-match lookups downstream. Instead, we use a short stable
# hash of the full name as the callback key, and resolve it back to the
# real name on demand by hashing the live anime list and matching.
import hashlib

def anime_hash_key(anime_name: str) -> str:
    """Short, stable, collision-resistant key safe for callback_data."""
    return hashlib.md5(anime_name.encode("utf-8")).hexdigest()[:12]


def anime_key_lookup(db: dict, anime_key: str) -> str | None:
    """Resolves a hash key back to the full, untruncated anime name by
    checking it against every anime title currently in global_cards."""
    cards = db.get("global_cards", {})
    anime_titles = set(c["anime"] for c in cards.values())
    for anime in anime_titles:
        if anime_hash_key(anime) == anime_key:
            return anime
    return None


# ==========================================
# CENTRALISED DB-GROUP ACTIVITY LOGGER
# ==========================================
async def send_log(text: str):
    """Send a structured log message to the backup/log group. Silent on failure."""
    try:
        await bot.send_message(
            chat_id=config.DATABASE_BACKUP_ID,
            text=text,
            parse_mode=ParseMode.HTML,
            disable_web_page_preview=True
        )
    except Exception as e:
        print(f"[LOG] Failed to send log to backup group: {e}")

# ==========================================
# AUTO GROUP REGISTRATION MIDDLEWARE
# ==========================================
@main_router.message.middleware()
async def auto_register_group_mw(handler, message: Message, data: dict):
    """If a command is used inside a group/supergroup that isn't tracked in
    the database yet, silently register it before the command handler runs —
    so /bnxcast, /info, /cleangroups etc. always see it, without needing the
    bot to have caught a separate 'added to group' event first."""
    if (
        message.chat.type in (ChatType.GROUP, ChatType.SUPERGROUP)
        and message.text
        and message.text.startswith("/")
    ):
        db = load_db()
        gid = str(message.chat.id)
        if gid not in db.get("groups", {}):
            db.setdefault("groups", {})[gid] = {
                "title": message.chat.title or "Unknown Group",
                "joined": int(time.time()),
                "drops": 0,
                "claims": 0
            }
            save_db()

    return await handler(message, data)

# ==========================================
# POWERFUL EVALUATION COMMAND (/eval)
# ==========================================
# ── /eval SAFETY GUARD ──────────────────────────────────────────────────────
# Static (AST) scan run BEFORE any /eval code executes. It refuses code that
# runs shell commands, touches files destructively, kills/restarts the
# process, reads secrets, escapes via dunder tricks, or wipes core DB
# sections. It is a guardrail against destructive mistakes, not a hardened
# sandbox: /eval stays owner-only, which remains the real protection.
EVAL_TIMEOUT_SECONDS = 30

_EVAL_BLOCKED_MODULES = {
    "subprocess", "shutil", "socket", "ctypes", "signal", "pty",
    "multiprocessing", "importlib", "pickle", "marshal", "builtins", "pathlib",
}
_EVAL_BLOCKED_ATTRS = {
    "os": {
        "system", "popen", "remove", "unlink", "rmdir", "removedirs", "rename",
        "renames", "replace", "kill", "killpg", "_exit", "abort", "fork",
        "forkpty", "truncate", "chmod", "chown", "startfile", "putenv",
        "unsetenv", "environ", "getenv",
    },
    "sys": {"exit", "_exit", "modules", "settrace", "setrecursionlimit"},
    "asyncio": {"create_subprocess_exec", "create_subprocess_shell"},
    "bot": {"log_out", "close", "delete_webhook"},
}
_EVAL_BLOCKED_OS_PREFIXES = ("exec", "spawn")
_EVAL_BLOCKED_CALLS = {
    "eval", "exec", "compile", "__import__", "getattr", "setattr", "delattr",
    "globals", "locals", "vars", "breakpoint", "input", "exit", "quit",
}
_EVAL_BLOCKED_DUNDERS = {
    "__import__", "__builtins__", "__subclasses__", "__globals__", "__class__",
    "__bases__", "__mro__", "__code__", "__getattribute__", "__loader__",
}
_EVAL_DB_SECTIONS = {
    "users", "global_cards", "groups", "settings", "offline_store",
    "market", "promos", "queries",
}

def _eval_root_name(node):
    while isinstance(node, (ast.Attribute, ast.Subscript)):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None

def _eval_db_depth(node):
    """0 if node is `db`, 1 if `db["<const>"]`, else None."""
    if isinstance(node, ast.Name) and node.id == "db":
        return 0
    if (isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name)
            and node.value.id == "db"):
        key = node.slice
        if isinstance(key, ast.Constant) and key.value in _EVAL_DB_SECTIONS:
            return 1
    return None

def _eval_is_empty_value(node):
    if isinstance(node, ast.Constant):
        return node.value in (None, "", 0)
    if isinstance(node, (ast.Dict, ast.List, ast.Set, ast.Tuple)):
        return not (getattr(node, "keys", None) or getattr(node, "elts", None))
    return False

def _eval_safety_check(code: str) -> list:
    """Returns a list of 'line N: reason' strings. Empty list = allowed."""
    wrapped = "async def _eval_expr():\n" + "".join(f"    {l}\n" for l in code.split("\n"))
    try:
        tree = ast.parse(wrapped)
    except SyntaxError:
        return []   # let exec() report the syntax error normally

    found = {}
    def flag(node, reason):
        line = max(getattr(node, "lineno", 1) - 1, 1)
        found[(line, reason)] = True

    alias = {}   # local alias -> real module name
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                base = a.name.split(".")[0]
                alias[a.asname or base] = base
                if base in _EVAL_BLOCKED_MODULES:
                    flag(node, f"import of '{base}' is not allowed")
        elif isinstance(node, ast.ImportFrom):
            base = (node.module or "").split(".")[0]
            if base in _EVAL_BLOCKED_MODULES:
                flag(node, f"import from '{base}' is not allowed")
            for a in node.names:
                if a.name in _EVAL_BLOCKED_ATTRS.get(base, ()) or (
                        base == "os" and a.name.startswith(_EVAL_BLOCKED_OS_PREFIXES)):
                    flag(node, f"'{base}.{a.name}' is not allowed")

    for node in ast.walk(tree):
        # Dangerous module attributes (os.system, sys.exit, bot.log_out, ...)
        if isinstance(node, ast.Attribute):
            root = node.value.id if isinstance(node.value, ast.Name) else None
            real = alias.get(root, root)
            if real in _EVAL_BLOCKED_MODULES:
                flag(node, f"use of '{real}' is not allowed")
            elif real in _EVAL_BLOCKED_ATTRS and node.attr in _EVAL_BLOCKED_ATTRS[real]:
                flag(node, f"'{real}.{node.attr}' is not allowed (process/system/secret access)")
            elif real == "os" and node.attr.startswith(_EVAL_BLOCKED_OS_PREFIXES):
                flag(node, f"'os.{node.attr}' is not allowed (process replacement)")
            if node.attr in ("BOT_TOKEN", "token") or node.attr in _EVAL_BLOCKED_DUNDERS:
                flag(node, f"access to '.{node.attr}' is not allowed")
        if isinstance(node, ast.Name):
            if node.id == "BOT_TOKEN" or node.id in _EVAL_BLOCKED_DUNDERS:
                flag(node, f"access to '{node.id}' is not allowed")

        # Dangerous builtin calls / file writes / DB-wiping calls
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in _EVAL_BLOCKED_CALLS:
                    flag(node, f"call to '{fn.id}()' is not allowed")
                elif fn.id == "open":
                    mode = None
                    if len(node.args) > 1:
                        mode = node.args[1]
                    for kw in node.keywords:
                        if kw.arg == "mode":
                            mode = kw.value
                    if mode is not None:
                        if not (isinstance(mode, ast.Constant) and isinstance(mode.value, str)):
                            flag(node, "open() with a non-literal mode is not allowed")
                        elif any(c in mode.value for c in "wax+"):
                            flag(node, "writing to files with open() is not allowed")
                elif fn.id == "save_db" and (node.args or node.keywords):
                    flag(node, "save_db(<data>) would replace the whole database")
            elif isinstance(fn, ast.Attribute):
                depth = _eval_db_depth(fn.value)
                if fn.attr == "clear" and depth in (0, 1):
                    flag(node, "clearing the database or a whole DB section is not allowed")
                if fn.attr in ("pop", "popitem") and depth == 0:
                    flag(node, "removing a whole DB section is not allowed")

        # Reassigning/wiping the DB or a whole core section
        if isinstance(node, (ast.Assign, ast.AnnAssign)):
            targets = node.targets if isinstance(node, ast.Assign) else [node.target]
            for t in targets:
                if isinstance(t, ast.Name) and t.id in ("db", "save_db", "load_db"):
                    flag(node, f"reassigning '{t.id}' is not allowed")
                if (_eval_db_depth(t) == 1 and node.value is not None
                        and _eval_is_empty_value(node.value)):
                    flag(node, "emptying a whole DB section is not allowed")
        if isinstance(node, ast.Delete):
            for t in node.targets:
                if _eval_db_depth(t) in (0, 1) or (isinstance(t, ast.Name) and t.id == "db"):
                    flag(node, "deleting a whole DB section is not allowed")

        # Loops that can never end
        if isinstance(node, ast.While):
            t = node.test
            if isinstance(t, ast.Constant) and t.value:
                if not any(isinstance(n, (ast.Break, ast.Return, ast.Raise))
                           for n in ast.walk(node)):
                    flag(node, "infinite loop (while True without break/return)")

    return [f"line {ln}: {why}" for (ln, why) in sorted(found)]

def _eval_describe_changes(before: dict, after: dict) -> str:
    """Human-readable summary of what an /eval run changed in the DB."""
    try:
        if not isinstance(before, dict) or not isinstance(after, dict):
            return "No"

        b_users = before.get("users", {}) or {}
        a_users = after.get("users", {}) or {}
        changed_uids = [
            uid for uid in set(b_users) | set(a_users)
            if b_users.get(uid) != a_users.get(uid)
        ]
        other_sections = sorted(
            k for k in set(before) | set(after)
            if k != "users" and before.get(k) != after.get(k)
        )

        if not changed_uids and not other_sections:
            return "No"

        parts = []
        if changed_uids:
            total = len(a_users)
            if len(changed_uids) == 1:
                parts.append(f"Yes, for uid {changed_uids[0]}")
            elif total and len(changed_uids) >= total:
                parts.append(f"Yes, for all users ({len(changed_uids)})")
            else:
                shown = ", ".join(str(u) for u in sorted(changed_uids, key=str)[:5])
                more = f" +{len(changed_uids) - 5} more" if len(changed_uids) > 5 else ""
                parts.append(f"Yes, for multiple users ({len(changed_uids)}: {shown}{more})")
        if other_sections:
            joined = ", ".join(other_sections)
            parts.append(("Also changed sections: " if changed_uids else "Yes, sections changed: ") + joined)
        return _html_esc(" | ".join(parts))
    except Exception as e:
        return _html_esc(f"Unknown (diff failed: {e})")

@main_router.message(Command("eval"))
async def eval_cmd(message: Message, command: CommandObject):
    if message.from_user.id != SUPREME_OWNER_ID: return
    if not command.args:
        await message.reply("Provide code to evaluate.", parse_mode=ParseMode.HTML)
        return

    code = command.args

    violations = _eval_safety_check(code)
    if violations:
        shown = violations[:8]
        extra = f"\n... and {len(violations) - 8} more" if len(violations) > 8 else ""
        await message.reply(
            "<b>Blocked: harmful code detected</b>\n"
            "The code was NOT executed.\n"
            f"<pre>{_html_esc(chr(10).join(shown) + extra)}</pre>",
            parse_mode=ParseMode.HTML
        )
        return

    old_stdout = sys.stdout
    redirected_output = sys.stdout = io.StringIO()

    eval_db = load_db()
    db_before = copy.deepcopy(eval_db)

    variables = {
        'bot': bot,
        'message': message,
        'command': command,
        'config': config,
        'db': eval_db,
        'save_db': save_db,
        'asyncio': asyncio,
        'sys': sys,
        'os': os,
        'time': time
    }

    formatted_code = f"async def _eval_expr():\n" + "".join(f"    {line}\n" for line in code.split("\n"))

    started = time.perf_counter()
    try:
        exec(formatted_code, variables)
        _eval_expr = variables['_eval_expr']
        result = await asyncio.wait_for(_eval_expr(), timeout=EVAL_TIMEOUT_SECONDS)
        stdout_val = redirected_output.getvalue()
    except asyncio.TimeoutError:
        stdout_val = redirected_output.getvalue()
        result = f"Execution timed out after {EVAL_TIMEOUT_SECONDS}s and was cancelled."
    except Exception:
        stdout_val = redirected_output.getvalue()
        result = traceback.format_exc()
    finally:
        elapsed = time.perf_counter() - started
        sys.stdout = old_stdout

    output = stdout_val.strip() or str(result)
    if len(output) > 2000:
        output = output[:2000] + "\n... truncated due to size limit ..."

    shown_code = code if len(code) <= 1200 else code[:1200] + "\n... truncated ..."

    # ── Data-change detection: compare the DB snapshot taken before the run
    # against the live DB afterwards (per-user for the "users" section).
    after_db = load_db()
    data_line = _eval_describe_changes(db_before, after_db)

    if elapsed < 1:
        time_taken = f"{elapsed * 1000:.1f} ms"
    else:
        time_taken = f"{elapsed:.2f} s"

    await message.reply(
        f"<b>Code</b>\n"
        f"<pre><code class=\"language-python\">{_html_esc(shown_code)}</code></pre>\n"
        f"<b>Execution Outcome</b>\n"
        f"<pre>{_html_esc(output)}</pre>\n"
        f"<b>Data changes:</b> {data_line}\n"
        f"<b>Time taken:</b> {time_taken}",
        parse_mode=ParseMode.HTML
    )

# ==========================================
# SYSTEM MAINTENANCE TOOLS
# ==========================================
@main_router.message(Command("ping"))
async def ping_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    start_time = time.time()
    msg = await message.reply("⚡ <b>Measuring latency...</b>", parse_mode=ParseMode.HTML)
    latency = round((time.time() - start_time) * 1000)
    await msg.edit_text(
        f"🏓 <b>Pong!</b>\nLatency is <b>{latency}ms</b>.", 
        parse_mode=ParseMode.HTML
    )

# os.execv() replaces the running process image outright — nothing after that
# call ever runs, so refresh_cmd can never edit its own status message once
# the reload has actually finished. Instead we drop a small breadcrumb file
# with the chat/message to edit, and a startup hook on the fresh process
# picks it up and finishes the edit once the bot is back online.
REFRESH_STATE_FILE = "refresh_pending.json"

# ==========================================
# /update  (supreme owner only): pull the latest code from GitHub and restart
# ==========================================
UPDATE_ZIP_URL = "https://api.github.com/repos/noobaritra101-prog/calculator-/zipball"
BOT_DIR = os.path.dirname(os.path.abspath(__file__))
_UPDATE_LOCK = asyncio.Lock()


def _update_protected(rel: str) -> bool:
    """Data and secrets that an update must never overwrite."""
    parts = rel.lower().split("/")
    name = parts[-1]
    if any(p.startswith(".") or p in ("__pycache__", "_update_backup") for p in parts):
        return True
    if name.endswith(".txt"):
        return name != "requirements.txt"
    return name.endswith((".json", ".db", ".sqlite", ".log", ".session", ".zip"))


def _apply_update(blob: bytes) -> list:
    """Validates the whole download first, then writes changed files. Returns their paths."""
    import zipfile, shutil, subprocess

    changed = {}
    with zipfile.ZipFile(io.BytesIO(blob)) as zf:
        for info in zf.infolist():
            rel = info.filename.partition("/")[2]   # drop GitHub's top folder
            if info.is_dir() or not rel or ".." in rel.split("/") or _update_protected(rel):
                continue
            data = zf.read(info)
            dest = os.path.join(BOT_DIR, rel)
            if os.path.exists(dest):
                with open(dest, "rb") as f:
                    if f.read() == data:
                        continue
            if rel.endswith(".py"):
                compile(data, rel, "exec")          # a syntax error aborts the update
            changed[rel] = data

    if changed and not os.path.exists(os.path.join(BOT_DIR, "Main.py")):
        raise RuntimeError("Main.py not found next to a_handlers.py")

    if "requirements.txt" in changed:
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            req = os.path.join(tmp, "requirements.txt")
            with open(req, "wb") as f:
                f.write(changed["requirements.txt"])
            subprocess.run([sys.executable, "-m", "pip", "install", "-r", req],
                           check=True, capture_output=True, timeout=240)

    backup = os.path.join(BOT_DIR, "_update_backup")
    shutil.rmtree(backup, ignore_errors=True)       # keeps only the last update's originals
    for rel, data in changed.items():
        dest = os.path.join(BOT_DIR, rel)
        if os.path.exists(dest):
            saved = os.path.join(backup, rel)
            os.makedirs(os.path.dirname(saved), exist_ok=True)
            shutil.copy2(dest, saved)
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        with open(dest, "wb") as f:
            f.write(data)
    return sorted(changed)


@main_router.message(Command("update"))
async def update_cmd(message: Message):
    if message.from_user.id != SUPREME_OWNER_ID: return
    if _UPDATE_LOCK.locked():
        await smart_reply(message, "An update is already running.")
        return

    async with _UPDATE_LOCK:
        status = await smart_reply(message, "<b>Pulling updates from GitHub...</b>", parse_mode=ParseMode.HTML)
        try:
            import aiohttp
            async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=90)) as http:
                async with http.get(UPDATE_ZIP_URL) as resp:
                    resp.raise_for_status()
                    blob = await resp.read()
            changed = await asyncio.to_thread(_apply_update, blob)
        except Exception as e:
            await status.edit_text(f"<b>Update failed</b>\n<code>{_html_esc(repr(e)[:500])}</code>",
                                   parse_mode=ParseMode.HTML)
            return

        if not changed:
            await status.edit_text("<b>Already up to date.</b>", parse_mode=ParseMode.HTML)
            return

        listing = "\n".join(changed[:20])
        if len(changed) > 20:
            listing += f"\n... and {len(changed) - 20} more"
        summary = f"<b>Updated {len(changed)} file(s):</b>\n<code>{_html_esc(listing)}</code>"
        await status.edit_text(f"{summary}\n\n<b>Restarting...</b>", parse_mode=ParseMode.HTML)
        try:
            with open(REFRESH_STATE_FILE, "w", encoding="utf-8") as f:
                json.dump({"chat_id": status.chat.id, "message_id": status.message_id,
                           "started_at": time.time(), "summary": summary}, f)
        except Exception:
            pass

        save_db()
        await config.flush_db_now()
        await perform_backup()
        os.execv(sys.executable, [sys.executable] + sys.argv)


@main_router.message(Command("refresh"))
async def refresh_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    status_msg = await message.reply("🔄 <b>Synchronizing cache & hot-restarting bot engines...</b>", parse_mode=ParseMode.HTML)

    try:
        with open(REFRESH_STATE_FILE, "w", encoding="utf-8") as f:
            json.dump({
                "chat_id": status_msg.chat.id,
                "message_id": status_msg.message_id,
                "started_at": time.time(),
            }, f)
    except Exception:
        pass

    save_db()
    await perform_backup()

    os.execv(sys.executable, [sys.executable] + sys.argv)


@main_router.startup()
async def _finish_refresh_notice():
    """Runs once whenever the bot (re)starts. If a /refresh just fired
    os.execv on us, a breadcrumb file is sitting on disk — edit the original
    'Synchronizing...' message into a completion notice and clean up.
    On a normal boot (no breadcrumb) this is a silent no-op."""
    if not os.path.exists(REFRESH_STATE_FILE):
        return

    try:
        with open(REFRESH_STATE_FILE, "r", encoding="utf-8") as f:
            state = json.load(f)
    except Exception:
        state = None
    finally:
        try:
            os.remove(REFRESH_STATE_FILE)
        except Exception:
            pass

    if not state:
        return

    elapsed = time.time() - state.get("started_at", time.time())
    text = f"✅ <b>Refresh complete!</b> Bot engines are back online.\n⏱ <b>Downtime:</b> <code>{elapsed:.1f}s</code>"
    if state.get("summary"):   # restart came from /update: keep its file list, no emojis
        text = f"{state['summary']}\n\n<b>Update complete.</b> Downtime: <code>{elapsed:.1f}s</code>"
    try:
        await bot.edit_message_text(
            chat_id=state["chat_id"],
            message_id=state["message_id"],
            text=text,
            parse_mode=ParseMode.HTML
        )
    except Exception:
        pass

@main_router.message(Command("cleangroups"))
async def clean_groups_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    msg = await message.reply("🧹 <b>Scanning database records for invalid group memberships...</b>", parse_mode=ParseMode.HTML)
    
    db = load_db()
    inactive_groups = []
    
    for gid in list(db.get("groups", {}).keys()):
        try:
            await bot.get_chat_member(chat_id=int(gid), user_id=message.bot.id)
        except Exception:
            inactive_groups.append(gid)
            
    for gid in inactive_groups:
        db["groups"].pop(gid, None)
        
    save_db()
    await msg.edit_text(
        f"✅ <b>Cleanup Complete!</b>\n"
        f"Removed <b>{len(inactive_groups)} groups</b> where the bot is no longer present.", 
        parse_mode=ParseMode.HTML
    )

# ==========================================
# ADMINISTRATIVE PICTURE AND SYSTEM TOOLS
# ==========================================
@main_router.message(Command("up"))
async def update_pictures(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    
    valid_modes = ["st", "hp", "lb", "sm", "store", "onst", "offst", "sd"]
    if not command.args or command.args.lower() not in valid_modes:
        await message.reply(
            "⚠️ <b>Usage:</b> Reply to a photo with <code>/up &lt;mode&gt;</code>\n\n"
            "<b>Valid Modes:</b>\n"
            "• <code>st</code>: Start Page Pic\n"
            "• <code>hp</code>: Help Page Pic\n"
            "• <code>lb</code>: Leaderboard Page Pic\n"
            "• <code>sm</code>: Stock Market Pic\n"
            "• <code>store</code>: Main Store Pic\n"
            "• <code>onst</code>: Online Store Pic\n"
            "• <code>offst</code>: Offline Store Pic\n"
            "• <code>sd</code>: Shard Drop Pic", 
            parse_mode=ParseMode.HTML
        )
        return
    
    if not message.reply_to_message or not message.reply_to_message.photo:
        await message.reply("⚠️ You must reply to an image to update the picture parameter.", parse_mode=ParseMode.HTML)
        return
        
    mode = command.args.lower()
    file_id = message.reply_to_message.photo[-1].file_id
    db = load_db()
    
    target_map = {
        "st": ("start_pic", "Start picture"),
        "hp": ("help_pic", "Help picture"),
        "lb": ("leaderboard_pic", "Leaderboard picture"),
        "sm": ("pic_stockmarket", "Stock Market picture"),
        "store": ("pic_store", "Main Store picture"),
        "onst": ("pic_online_store", "Online Store picture"),
        "offst": ("pic_offline_store", "Offline Store picture"),
        "sd": ("shard_drop_pic", "Shard Drop picture")
    }
    
    key, label = target_map[mode]
    db.setdefault("settings", {})[key] = file_id
    save_db()
    await message.reply(f"✅ <b>{label}</b> has been updated successfully!", parse_mode=ParseMode.HTML)

@main_router.message(Command("backup"))
async def backup_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    await message.reply("⚙️ Backing up database to group...")
    await perform_backup()
    await message.reply("✅ Backup completed and pinned.")

@main_router.message(Command("import"))
async def import_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    if not message.reply_to_message or not message.reply_to_message.document:
        await message.reply("⚠️ Reply to a database.json document to import.", parse_mode=ParseMode.HTML)
        return
    doc = message.reply_to_message.document
    if not doc.file_name.endswith(".json"):
        await message.reply("⚠️ File must be a JSON document.", parse_mode=ParseMode.HTML)
        return
    msg = await message.reply("📥 Downloading and importing database...", parse_mode=ParseMode.HTML)
    try:
        file_info = await bot.get_file(doc.file_id)
        await bot.download_file(file_info.file_path, destination=DB_FILE)

        # ── CRITICAL FIX: Invalidate the in-memory cache so load_db() re-reads
        # the freshly downloaded file on the very next call instead of serving
        # the stale pre-import snapshot that was already in RAM.
        import config as _cfg
        _cfg._db_cache = None
        _cfg._db_dirty = False

        await msg.edit_text("✅ Database successfully imported and loaded into memory!", parse_mode=ParseMode.HTML)
    except Exception as e:
        await msg.edit_text(f"Import failed: {e}", parse_mode=ParseMode.HTML)

# ==========================================
# CARD MANAGEMENT CONTROLS
# ==========================================
@main_router.message(Command("add_card"))
async def add_card(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    if not command.args or not message.reply_to_message or not message.reply_to_message.photo:
        await message.reply("⚠️ Reply to an image.\n<code>/add_card Name | Anime | Rarity</code>", parse_mode=ParseMode.HTML)
        return
    try:
        args = command.args.split("|")
        char_name, anime_name, rarity = args[0].strip(), args[1].strip(), args[2].strip()
    except Exception:
        await message.reply("⚠️ Format: <code>/add_card Character | Anime | Rarity</code>", parse_mode=ParseMode.HTML)
        return

    formatted_rar = format_rarity(rarity)
    if formatted_rar not in RARITIES:
        await message.reply(f"⚠️ Invalid rarity! Use one of:\n" + "\n".join(f"  <code>{r}</code>" for r in RARITIES), parse_mode=ParseMode.HTML)
        return

    file_id = message.reply_to_message.photo[-1].file_id
    card_id = f"DB-{str(uuid.uuid4())[:6].upper()}"
    db = load_db()

    added_by = message.from_user.id
    added_by_mention = get_mention(added_by, message.from_user.first_name)

    log_text = (
        "<b>「 📥 DATABASE LOG : NEW CARD 」</b>\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "<blockquote><i>A new collectable character card has been registered globally.</i></blockquote>\n\n"
        f"• 🆔 <b>Card ID:</b> <code>{card_id}</code>\n"
        f"• 👤 <b>Character:</b> <b>{char_name}</b>\n"
        f"• 📺 <b>Anime:</b> <i>{anime_name}</i>\n"
        f"• 🌟 <b>Rarity:</b> <b>{formatted_rar}</b>\n"
        f"• — <b>Added By:</b> {added_by_mention}\n"
        "━━━━━━━━━━━━━━━━━━━"
    )

    msg_id = None
    log_warn = ""
    try: 
        msg = await bot.send_photo(DB_GROUP_ID, photo=file_id, caption=log_text, parse_mode=ParseMode.HTML)
        msg_id = msg.message_id
    except Exception as e: 
        print(f"[LOG_GROUP] Send failed: {e}")
        log_warn = f"\n\n⚠️ <b>Saved, but NOT posted to the DB group:</b> <code>{_html_esc(str(e))}</code>"

    db["global_cards"][card_id] = {
        "name": char_name, "anime": anime_name, "rarity": formatted_rar,
        "file_id": file_id, "msg_id": msg_id, "added_by": added_by
    }
    save_db()

    log_admin_action(
        added_by, message.from_user.first_name,
        "ADD CARD", f"{char_name} [{anime_name}] ({formatted_rar}) — ID: {card_id}"
    )

    await message.reply(log_text + "\n\n✅ Saved!" + log_warn, parse_mode=ParseMode.HTML)

@main_router.message(Command("remove_card"))
async def remove_card(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    if not command.args:
        await message.reply("⚠️ Format: <code>/remove_card DB-XXXXXX</code>", parse_mode=ParseMode.HTML)
        return
        
    card_id = command.args.split()[0].strip().upper()
    db = load_db()
    
    if card_id not in db["global_cards"]:
        await message.reply(f"Card <code>{card_id}</code> not found.", parse_mode=ParseMode.HTML)
        return
        
    removed = db["global_cards"].pop(card_id)

    # Also strip this card out of every user's personal inventory
    affected_users = 0
    for u_data in db.get("users", {}).values():
        user_cards = u_data.get("cards")
        if user_cards and card_id in user_cards:
            del user_cards[card_id]
            affected_users += 1

    save_db()

    # If this card is currently live as a drop in any group, that drop
    # would otherwise become permanently unseizable — /seize looks it up
    # fresh from global_cards and would find nothing, but the drop stays
    # stuck in active_drops until it eventually expires, blocking that
    # chat's drop rotation the whole time. Clear it here immediately.
    stale_chats = [cid for cid, d in active_drops.items() if d.get("card_id") == card_id]
    for cid in stale_chats:
        drop_data = active_drops.pop(cid, None)
        if drop_data and drop_data.get("message_id"):
            try:
                await bot.delete_message(chat_id=int(cid), message_id=drop_data["message_id"])
            except Exception:
                pass

    msg_id = removed.get("msg_id")
    if msg_id:
        try:
            await bot.delete_message(chat_id=DB_GROUP_ID, message_id=msg_id)
        except Exception:
            pass

    log_admin_action(
        message.from_user.id, message.from_user.first_name,
        "REMOVE CARD", f"{removed['name']} [{removed.get('anime', 'Unknown')}] — ID: {card_id}"
        + (f" — cleared {len(stale_chats)} live drop(s)" if stale_chats else "")
    )

    await message.reply(
        f"🗑️ Removed: <b>{removed['name']}</b> (<code>{card_id}</code>)\n"
        f"✅ Removed from Global Database & GC.\n"
        f"👥 Stripped from <b>{affected_users}</b> user inventor{'y' if affected_users == 1 else 'ies'}."
        + (f"\n♻️ Cleared {len(stale_chats)} live drop(s) of this card." if stale_chats else ""),
        parse_mode=ParseMode.HTML
    )

@main_router.message(Command("edit_card"))
async def edit_card(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    if not command.args:
        await message.reply(
            "⚠️ <b>Usage:</b>\n<code>/edit_card DB-XXXXXX | New Name | New Anime | New Rarity</code>\n\n"
            "<i>Note: If you want to change the picture, reply to a new image with this command. If you don't reply to an image, the old picture is kept. Leave text fields blank between pipes ' | ' to keep old text.</i>", 
            parse_mode=ParseMode.HTML
        )
        return
        
    args = command.args.split("|")
    card_id = args[0].strip().upper()
    
    db = load_db()
    if card_id not in db["global_cards"]:
        await message.reply(f"Card <code>{card_id}</code> not found.", parse_mode=ParseMode.HTML)
        return
        
    card_data = db["global_cards"][card_id]
    
    new_name = args[1].strip() if len(args) > 1 and args[1].strip() else card_data["name"]
    new_anime = args[2].strip() if len(args) > 2 and args[2].strip() else card_data["anime"]
    
    new_rarity = format_rarity(args[3].strip()) if len(args) > 3 and args[3].strip() else card_data["rarity"]
    if new_rarity not in RARITIES:
        await message.reply(f"⚠️ Invalid rarity! Leave empty or use:\n" + "\n".join(f"  <code>{r}</code>" for r in RARITIES), parse_mode=ParseMode.HTML)
        return
        
    new_file_id = card_data["file_id"]
    photo_changed = False
    if message.reply_to_message and message.reply_to_message.photo:
        new_file_id = message.reply_to_message.photo[-1].file_id
        photo_changed = True

    old_name, old_anime, old_rarity = card_data["name"], card_data["anime"], card_data["rarity"]

    db["global_cards"][card_id]["name"] = new_name
    db["global_cards"][card_id]["anime"] = new_anime
    db["global_cards"][card_id]["rarity"] = new_rarity
    db["global_cards"][card_id]["file_id"] = new_file_id

    # Propagate the updated name/rarity to every user who already owns this card,
    # since owned copies store a snapshot instead of a live reference.
    synced_owners = 0
    for udata in db["users"].values():
        owned = udata.get("cards", {}).get(card_id)
        if owned:
            owned["name"] = new_name
            owned["rarity"] = new_rarity
            synced_owners += 1

    save_db()

    changes = []
    if new_name != old_name:
        changes.append(f"name: '{old_name}' → '{new_name}'")
    if new_anime != old_anime:
        changes.append(f"anime: '{old_anime}' → '{new_anime}'")
    if new_rarity != old_rarity:
        changes.append(f"rarity: '{old_rarity}' → '{new_rarity}'")
    if photo_changed:
        changes.append("photo updated")
    log_admin_action(
        message.from_user.id, message.from_user.first_name,
        "EDIT CARD", f"ID: {card_id} — " + ("; ".join(changes) if changes else "no fields changed")
    )

    log_text = (
        "<b>「 DATABASE LOG : CARD EDITED ぁ 」</b>\n"
        "━━━━━━━━━━━━━━━━━━━\n"
        f"🆔 Card ID  ┊ <code>{card_id}</code>\n"
        f"👤 Name     ┊ <b>{new_name}</b>\n"
        f"📺 Anime    ┊ <b>{new_anime}</b>\n"
        f"🌟 Rarity   ┊ <b>{new_rarity}</b>\n"
        f"🔄 Synced   ┊ <b>{synced_owners}</b> existing owner(s)\n"
        "━━━━━━━━━━━━━━━━━━━"
    )
    
    log_warn = ""
    msg_id = card_data.get("msg_id")
    if msg_id:
        try:
            if photo_changed:
                await bot.edit_message_media(
                    chat_id=DB_GROUP_ID,
                    message_id=msg_id,
                    media=InputMediaPhoto(media=new_file_id, caption=log_text, parse_mode=ParseMode.HTML)
                )
            else:
                await bot.edit_message_caption(
                    chat_id=DB_GROUP_ID,
                    message_id=msg_id,
                    caption=log_text,
                    parse_mode=ParseMode.HTML
                )
        except Exception as e:
            print(f"[EDIT_CARD] Failed to update group message: {e}")
            if "not modified" not in str(e).lower():
                log_warn = f"\n\n⚠️ <b>DB group post not updated:</b> <code>{_html_esc(str(e))}</code>"
            
    await message.reply(f"✅ Card <code>{card_id}</code> updated successfully!\n\n" + log_text + log_warn, parse_mode=ParseMode.HTML)

# ==========================================
# SYSTEM METRICS AND AUDITING
# ==========================================
def get_botstats_content() -> tuple[str, InlineKeyboardMarkup]:
    db = load_db()
    sec = int(time.time() - bot_start_time)
    h, r = divmod(sec, 3600); m, s = divmod(r, 60)

    start_of_today = int(datetime.now(timezone.utc).replace(hour=0, minute=0, second=0, microsecond=0).timestamp())
    users_today = sum(1 for u in db["users"].values() if u.get("joined", 0) >= start_of_today)

    rarity_count = {}
    for c in db["global_cards"].values():
        normalized_rar = format_rarity(c["rarity"])
        rarity_count[normalized_rar] = rarity_count.get(normalized_rar, 0) + 1

    rarity_lines = []
    for i, rar in enumerate(RARITIES):
        prefix = "└" if i == len(RARITIES) - 1 else "├"
        rarity_lines.append(f"  {prefix} <b>{rar}:</b> <code>{rarity_count.get(rar, 0)}</code>")
    rarity_text = "\n".join(rarity_lines)

    total_shards_circulating = sum(u.get("nexus_shards", 0) for u in db["users"].values())
    total_redeem_circulating = sum(get_bonus(u) for u in db["users"].values())
    total_cards_circulating = sum(
        card.get("amount", 0)
        for u in db["users"].values()
        for card in u.get("cards", {}).values()
    )

    text = (
        "<b>「 Bot Statistics 」</b>\n"
        "━━━━━━━━━━━━━━━━━━━\n\n"
        "<b>System</b>\n"
        f"  ├ Uptime: <code>{h}h {m}m {s}s</code>\n"
        f"  ├ Messages Processed: <code>{config.total_messages}</code>\n"
        f"  └ New Users Today: <code>+{users_today}</code>\n\n"
        "<b>Database</b>\n"
        f"  ├ Registered Cards: <code>{len(db['global_cards'])}</code>\n"
        f"  ├ Total Users: <code>{len(db['users'])}</code>\n"
        f"  └ Total Groups: <code>{len(db['groups'])}</code>\n\n"
        "<b>Economy</b>\n"
        f"  ├ Shards in Circulation: <code>{total_shards_circulating:,}</code> 💠\n"
        f"  ├ Redeem Shards Held: <code>{total_redeem_circulating:,}</code> 💠\n"
        f"  └ Cards in Circulation: <code>{total_cards_circulating:,}</code>\n\n"
        "<b>Rarity Distribution</b>\n"
        f"{rarity_text}\n"
        "━━━━━━━━━━━━━━━━━━━"
    )

    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="Refresh", callback_data="refresh_botstats")],
        [InlineKeyboardButton(text="Close", callback_data="close_msg")]
    ])
    return text, kb

@main_router.message(Command("botstats"))
async def bot_stats(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    text, kb = get_botstats_content()
    await message.reply(text, reply_markup=kb, parse_mode=ParseMode.HTML)

@main_router.callback_query(F.data == "refresh_botstats")
async def refresh_botstats_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS: return
    text, kb = get_botstats_content()
    try:
        await cq.message.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        pass
    await cq.answer("Statistics updated")

@main_router.message(Command("check_db_dupes"))
async def check_db_dupes(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    db = load_db()
    seen, dupes = {}, []
    for cid, data in db.get("global_cards",{}).items():
        key = (data["name"].lower().strip(), data["anime"].lower().strip())
        if key in seen: dupes.append((cid, data["name"], data["anime"], seen[key]))
        else: seen[key] = cid
    if not dupes:
        await message.reply("✅ No duplicates found.", parse_mode=ParseMode.HTML)
        return
    text = "<b>「 DUPES ぁ 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
    for d in dupes[:15]: text += f"⚠️ <b>{d[1]}</b> ({d[2]})\n  ├ <code>{d[3]}</code>\n  └ <code>{d[0]}</code>\n"
    text += "...and more." if len(dupes) > 15 else "━━━━━━━━━━━━━━━━━━━"
    await message.reply(text, parse_mode=ParseMode.HTML)

# ==========================================
# /info PANEL CONTROLS AND PAGE ACTIONS
# ==========================================
def build_info_panel_keyboard() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="👥 Users List", callback_data="infousers_0"),
            InlineKeyboardButton(text="🏘️ Groups List", callback_data="infogroups_0")
        ],
        [InlineKeyboardButton(text="✕ Close", callback_data="close_msg")]
    ])

@main_router.message(Command("info"))
async def info_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    db = load_db()
    
    if command.args:
        target = command.args.split()[0].strip()
        if target in db["users"]:
            u = db["users"][target]
            await message.reply(
                f"<b>「 👤 USER REGISTRY PROFILE 」</b>\n"
                f"━━━━━━━━━━━━━━━━━━━\n\n"
                f"<blockquote><i>Database record tracking profile indices.</i></blockquote>\n\n"
                f"• 🆔 <b>User ID:</b> <code>{target}</code>\n"
                f"• 👤 <b>Mention:</b> {get_mention(target, u.get('name','User'))}\n"
                f"• 🎴 <b>Unique Items:</b> <code>{len(u.get('cards',{}))}</code>\n"
                f"• 📦 <b>Accumulated Claims:</b> <code>{u.get('total_claimed',0)}</code>\n"
                f"• 👻 <b>Global Ban Filter:</b> <i>{'Flagged 🔴' if int(target) in config.ghost_banned else 'Clear 🟢'}</i>\n"
                f"• 🔇 <b>Shadow Mute Guard:</b> <i>{'Muted 🔴' if config.is_shadow_banned(int(target)) else 'Clear 🟢'}</i>\n"
                f"━━━━━━━━━━━━━━━━━━━", 
                parse_mode=ParseMode.HTML
            )
            return
        if target in db["groups"]:
            g = db["groups"][target]
            await message.reply(
                f"<b>「 🏘️ REGISTERED GROUP DETAILS 」</b>\n"
                f"━━━━━━━━━━━━━━━━━━━\n\n"
                f"• 🆔 <b>Group ID:</b> <code>{target}</code>\n"
                f"• 🏘️ <b>Title:</b> <b>{g.get('title','?')}</b>\n"
                f"• 🎴 <b>Spawned Drops:</b> <code>{g.get('drops',0)}</code>\n"
                f"• 🏆 <b>Executed Claims:</b> <code>{g.get('claims',0)}</code>\n"
                f"━━━━━━━━━━━━━━━━━━━", 
                parse_mode=ParseMode.HTML
            )
            return
        await message.reply(f"Target ID <code>{target}</code> is not registered.", parse_mode=ParseMode.HTML)
        return
        
    text = (
        f"<b>「 📊 DATABASE INFO PANEL ぁ 」</b>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"📊 <b>Total users:</b> <code>{len(db['users'])}</code>\n"
        f"🏘️ <b>Total groups:</b> <code>{len(db['groups'])}</code>\n\n"
        f"Select an index parameter below to explore stored database records."
    )
    await message.reply(text, reply_markup=build_info_panel_keyboard(), parse_mode=ParseMode.HTML)

@main_router.callback_query(F.data == "infopanel")
async def info_panel_back_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Admin authentication required.", show_alert=True)
        return
    db = load_db()
    text = (
        f"<b>「 📊 DATABASE INFO PANEL ぁ 」</b>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"📊 <b>Total users:</b> <code>{len(db['users'])}</code>\n"
        f"🏘️ <b>Total groups:</b> <code>{len(db['groups'])}</code>\n\n"
        f"Select an index parameter below to explore stored database records."
    )
    await cq.message.edit_text(text, reply_markup=build_info_panel_keyboard(), parse_mode=ParseMode.HTML)
    await cq.answer()

@main_router.callback_query(F.data.startswith("infousers_"))
async def info_users_page_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Admin authentication required.", show_alert=True)
        return
    page = int(cq.data.split("_")[1])
    db = load_db()
    users = sorted(db["users"].items(), key=lambda x: x[1].get("joined", 0), reverse=True)
    
    per_page = 10
    total = len(users)
    total_pages = max(1, (total - 1) // per_page + 1)
    
    if page >= total_pages: page = total_pages - 1
    if page < 0: page = 0
    
    start = page * per_page
    end = start + per_page
    sliced = users[start:end]
    
    text = f"<b>「 REGISTERED PLAYERS LIST (Page {page+1}/{total_pages}) 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
    for idx, (uid, udata) in enumerate(sliced, start=start+1):
        mention = get_mention(uid, udata.get("name", "User"))
        username_str = f" (@{udata['username']})" if udata.get("username") else ""
        text += f"{idx}. {mention}{username_str} ➜ <code>{uid}</code>\n"
    text += "━━━━━━━━━━━━━━━━━━━"
    
    nav_buttons = []
    if page > 0:
        nav_buttons.append(InlineKeyboardButton(text="◀️ Prev", callback_data=f"infousers_{page-1}"))
    if end < total:
        nav_buttons.append(InlineKeyboardButton(text="Next ▶️", callback_data=f"infousers_{page+1}"))
        
    keyboard = InlineKeyboardMarkup(inline_keyboard=[
        nav_buttons,
        [InlineKeyboardButton(text="🏠 Back to Panel", callback_data="infopanel")],
        [InlineKeyboardButton(text="✕ Close", callback_data="close_msg")]
    ])
    
    await cq.message.edit_text(text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
    await cq.answer()

@main_router.callback_query(F.data.startswith("infogroups_"))
async def info_groups_page_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Admin authentication required.", show_alert=True)
        return
    page = int(cq.data.split("_")[1])
    db = load_db()
    groups = sorted(db["groups"].items(), key=lambda x: x[1].get("joined", 0), reverse=True)
    
    per_page = 10
    total = len(groups)
    total_pages = max(1, (total - 1) // per_page + 1)
    
    if page >= total_pages: page = total_pages - 1
    if page < 0: page = 0
    
    start = page * per_page
    end = start + per_page
    sliced = groups[start:end]
    
    text = f"<b>「 REGISTERED GROUPS LIST (Page {page+1}/{total_pages}) 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
    for idx, (gid, gdata) in enumerate(sliced, start=start+1):
        text += f"{idx}. <b>{gdata.get('title', 'Unknown')}</b> ➜ <code>{gid}</code>\n"
    text += "━━━━━━━━━━━━━━━━━━━"
    
    nav_buttons = []
    if page > 0:
        nav_buttons.append(InlineKeyboardButton(text="◀️ Prev", callback_data=f"infogroups_{page-1}"))
    if end < total:
        nav_buttons.append(InlineKeyboardButton(text="Next ▶️", callback_data=f"infogroups_{page+1}"))
        
    keyboard = InlineKeyboardMarkup(inline_keyboard=[
        nav_buttons,
        [InlineKeyboardButton(text="🏠 Back to Panel", callback_data="infopanel")],
        [InlineKeyboardButton(text="✕ Close", callback_data="close_msg")]
    ])
    
    await cq.message.edit_text(text, reply_markup=keyboard, parse_mode=ParseMode.HTML)
    await cq.answer()

# ==========================================
# RESTRICTION AND MODERATION CONTROLS
# ==========================================
async def _is_bot_target(uid: int, message: Message, identifier: str | None = None) -> bool:
    """Reliable-as-possible 'is this target a bot?' check, used by the ban
    commands. Checked in order:
      1. the bot itself,
      2. the replied-to user's is_bot flag,
      3. a typed @username ending in 'bot' (Telegram REQUIRES every bot
         username to end in 'bot'; a display name like "Abbot" proves nothing),
      4. for a bare numeric id inside a group: ask Telegram for the member."""
    try:
        if uid == message.bot.id:
            return True
    except Exception:
        pass

    reply_user = message.reply_to_message.from_user if message.reply_to_message else None
    if reply_user and reply_user.id == uid:
        return bool(reply_user.is_bot)

    if identifier:
        ident = identifier.strip()
        if ident.startswith("@") or not ident.lstrip("-").isdigit():
            return ident.lstrip("@").lower().endswith("bot")

    if message.chat.type != ChatType.PRIVATE:
        try:
            member = await message.bot.get_chat_member(message.chat.id, uid)
            return bool(member.user.is_bot)
        except Exception:
            return False
    return False

async def _ban_target_blocked(uid: int, name: str, message: Message,
                              identifier: str | None = None,
                              verb: str = "shadow banned") -> str | None:
    """Checks whether a /gban or /sban target is off-limits. Returns the HTML
    reply text to send if blocked, or None if the action may proceed.
    Checked in order: moderator -> channel -> bot, each with its own message.
    (Not used for unbans: a ban that already exists must always be removable.)"""

    if uid in ADMIN_IDS:
        return (
            "<b>⊘ ACTION DENIED</b>\n\n"
            f"<b>Moderators are protected and cannot be {verb}.</b>"
        )

    # Anonymous channel posts (message sent "as" a linked channel)
    is_reply = bool(message.reply_to_message)
    sender_chat = message.reply_to_message.sender_chat if is_reply else None
    if sender_chat and sender_chat.type == ChatType.CHANNEL:
        return (
            "<b>⊘ ACTION DENIED</b>\n\n"
            f"<b>Channels cannot be {verb}.</b>"
        )

    if await _is_bot_target(uid, message, identifier):
        return (
            "<b>⊘ ACTION DENIED</b>\n\n"
            f"<b>Bots cannot be {verb}.</b>"
        )

    return None

def _first_arg(command: CommandObject) -> str | None:
    args = (command.args or "").split(maxsplit=1)
    return args[0] if args else None

@main_router.message(Command("gunban"))
async def global_unban_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    uid, name = await resolve_target(command.args, message)
    if not uid:
        await message.reply(f"⚠️ <b>Format:</b> Reply to user or use:\n• <code>/{command.command} &lt;user_id&gt;</code>\n• <code>/{command.command} &lt;@username&gt;</code>", parse_mode=ParseMode.HTML)
        return

    if not is_ghost_banned(uid):
        await message.reply(f"⚠️ {get_mention(uid, name)} is not currently globally banned.", parse_mode=ParseMode.HTML)
        return

    config.ghost_banned.discard(uid)
    config.gban_meta.pop(uid, None)
    db = load_db()
    db["settings"]["ghost_banned"] = list(config.ghost_banned)
    db["settings"]["gban_meta"]    = {str(k): v for k, v in config.gban_meta.items()}
    save_db()

    # Trigger centralized logging to Topic 3
    await log_gunban_to_public(
        unbanned_uid=uid,
        unbanned_name=name,
        admin_uid=message.from_user.id,
        admin_name=message.from_user.first_name
    )

    await message.reply(f"✅ {get_mention(uid, name)} has been globally unbanned.", parse_mode=ParseMode.HTML)

@main_router.message(Command("gban"))
async def global_ban_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return

    raw_args = (command.args or "").strip()
    is_reply = bool(message.reply_to_message and message.reply_to_message.from_user)

    identifier = None
    if is_reply:
        uid  = message.reply_to_message.from_user.id
        name = message.reply_to_message.from_user.first_name
        remainder = raw_args
    else:
        if not raw_args:
            await message.reply(
                "⚠️ <b>Usage:</b>\n"
                f"<code>/{command.command} &lt;user_id | @username&gt; [reason] [duration]</code>\n"
                f"Or reply to a user's message with <code>/{command.command} [reason] [duration]</code>\n\n"
                "<b>Duration examples:</b> <code>30d</code>, <code>7h</code>, <code>45m</code>, <code>2w</code>, <code>permanent</code>\n"
                "If no reason is given it defaults to <b>None</b>. If no duration is given it defaults to <b>Permanent</b>.",
                parse_mode=ParseMode.HTML
            )
            return
        parts = raw_args.split(maxsplit=1)
        identifier = parts[0]
        remainder  = parts[1] if len(parts) > 1 else ""
        uid, name = await resolve_target(identifier, message)
        if not uid:
            await message.reply(f"⚠️ Could not resolve target <code>{identifier}</code>.", parse_mode=ParseMode.HTML)
            return

    # ── target immunity checks ──
    ban_identifier = None if is_reply else identifier
    if uid == SUPREME_OWNER_ID:
        await message.reply(
            "<b>⊘ BAN FAILED</b>\n\n"
            "<b>Bold move... but the owner is untouchable.</b>",
            parse_mode=ParseMode.HTML
        )
        return

    if uid in ADMIN_IDS:
        await message.reply(
            "<b>⊘ ACTION DENIED</b>\n\n"
            "<b>Moderators are protected and cannot be banned.</b>",
            parse_mode=ParseMode.HTML
        )
        return

    # Bots (including this bot itself) and channels can never be globally banned.
    block_reason = await _ban_target_blocked(uid, name, message, ban_identifier, verb="banned")
    if block_reason:
        await message.reply(block_reason, parse_mode=ParseMode.HTML)
        return

    # Process duration and reason tokens
    reason         = remainder
    duration_token = None
    if remainder:
        tokens = remainder.rsplit(maxsplit=1)
        parsed = parse_gban_duration_token(tokens[-1])
        if parsed is not None:
            duration_token = parsed
            reason = tokens[0] if len(tokens) > 1 else ""

    reason = reason.strip() or "None"
    is_permanent = duration_token is None or duration_token == "permanent"
    expires_at   = None if is_permanent else int(time.time()) + duration_token
    duration_display = "Permanent" if is_permanent else format_duration_seconds(duration_token)

    # Persist state
    config.ghost_banned.add(uid)
    config.gban_meta[uid] = {
        "reason": reason,
        "expires_at": expires_at,
        "banned_by": message.from_user.id,
        "banned_at": int(time.time())
    }
    db = load_db()
    db["settings"]["ghost_banned"] = list(config.ghost_banned)
    db["settings"]["gban_meta"]    = {str(k): v for k, v in config.gban_meta.items()}
    save_db()

    # Trigger centralized logging to Topic 3
    await log_gban_to_public(
        banned_uid=uid,
        banned_name=name,
        duration_str=duration_display,
        reason_str=reason,
        admin_uid=message.from_user.id,
        admin_name=message.from_user.first_name
    )

    await message.reply(
    f"<b>⊘ GLOBAL BAN ISSUED</b>\n\n"
    f"<b>Banned User:</b> {get_mention(uid, name)}\n"
    f"<b>Reason:</b> {reason}\n"
    f"<b>Duration:</b> {duration_display}",
    parse_mode=ParseMode.HTML
    )

@main_router.message(Command("sban"))
async def shadow_ban_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    uid, name = await resolve_target(command.args, message)
    if not uid:
        await message.reply("⚠️ <b>Format:</b> Reply to user or use:\n• <code>/sban &lt;user_id&gt;</code>\n• <code>/sban &lt;@username&gt;</code>", parse_mode=ParseMode.HTML)
        return

    block_reason = await _ban_target_blocked(uid, name, message, _first_arg(command))
    if block_reason:
        await message.reply(block_reason, parse_mode=ParseMode.HTML)
        return

    existing_expiry = config.shadow_banned.get(uid)
    if existing_expiry and existing_expiry > time.time():
        remaining = format_duration_seconds(int(existing_expiry - time.time()))
        await message.reply(
            f"⚠️ {get_mention(uid, name)} is already shadow banned. ⏳ <b>Remaining:</b> {remaining}",
            parse_mode=ParseMode.HTML
        )
        return

    config.shadow_banned[uid] = time.time() + config.SHADOW_BAN_DUR
    db = load_db()
    db["settings"]["shadow_banned"] = config.shadow_banned
    save_db()

    admin_mention = get_mention(message.from_user.id, message.from_user.first_name)
    await send_log(
        f"<b>「 SHADOW BAN ISSUED 」</b>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"• 🎯 <b>Target:</b> {get_mention(uid, name)} (<code>{uid}</code>)\n"
        f"• ⏳ <b>Duration:</b> 10 minutes\n"
        f"• 🛡️ <b>Admin:</b> {admin_mention}\n"
        f"• 🕐 <b>Time:</b> {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
        f"━━━━━━━━━━━━━━━━━━━"
    )
    await message.reply(f"{get_mention(uid, name)} has been <b>shadow banned</b> for 10 minutes.", parse_mode=ParseMode.HTML)

@main_router.message(Command("sunban"))
async def shadow_unban_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    uid, name = await resolve_target(command.args, message)
    if not uid:
        await message.reply(f"⚠️ <b>Format:</b> Reply to user or use:\n• <code>/{command.command} &lt;user_id&gt;</code>\n• <code>/{command.command} &lt;@username&gt;</code>", parse_mode=ParseMode.HTML)
        return

    if uid not in config.shadow_banned:
        await message.reply(f"⚠️ {get_mention(uid, name)} is not currently shadow banned.", parse_mode=ParseMode.HTML)
        return

    config.shadow_banned.pop(uid, None)
    db = load_db()
    db["settings"]["shadow_banned"] = config.shadow_banned
    save_db()

    admin_mention = get_mention(message.from_user.id, message.from_user.first_name)
    await send_log(
        f"<b>「 SHADOW BAN LIFTED 」</b>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"• 🎯 <b>Target:</b> {get_mention(uid, name)} (<code>{uid}</code>)\n"
        f"• 🛡️ <b>Admin:</b> {admin_mention}\n"
        f"• 🕐 <b>Time:</b> {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
        f"━━━━━━━━━━━━━━━━━━━"
    )
    await message.reply(f"{get_mention(uid, name)} <b>shadow ban</b> restriction removed.", parse_mode=ParseMode.HTML)

@main_router.message(Command("sbans"))
async def shadow_bans_list(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    now = time.time()
    active_shadows = {uid: exp for uid, exp in config.shadow_banned.items() if exp > now}
    
    if not active_shadows:
        await message.reply("📝 Shadow Ban list is currently empty.", parse_mode=ParseMode.HTML)
        return
        
    db = load_db()
    text = "<b>「 SHADOW BANNED USERS 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
    for idx, (uid, exp) in enumerate(active_shadows.items(), start=1):
        name = db["users"].get(str(uid), {}).get("name", "User")
        rem = int(exp - now)
        m, s = divmod(rem, 60)
        text += f"{idx}. {get_mention(uid, name)} ➜ <code>{uid}</code> (Rem: <b>{m}m {s}s</b>)\n"
    text += "━━━━━━━━━━━━━━━━━━━"
    await message.reply(text, parse_mode=ParseMode.HTML)

@main_router.message(Command("gbans"))
async def global_bans_list(message: Message):
    if message.from_user.id not in ADMIN_IDS: return

    now = time.time()
    # Calling is_ghost_banned() on each uid also auto-expires/cleans up any
    # entry whose duration has already lapsed, same as real enforcement does.
    active = [uid for uid in list(config.ghost_banned) if is_ghost_banned(uid)]

    if not active:
        await message.reply("📝 Global Ban list is currently empty.", parse_mode=ParseMode.HTML)
        return

    db = load_db()
    text = "<b>「 👻 GLOBALLY BANNED USERS 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
    for idx, uid in enumerate(active, start=1):
        name = db["users"].get(str(uid), {}).get("name", "User")
        meta = config.gban_meta.get(uid, {})
        reason = meta.get("reason", "None")
        expires_at = meta.get("expires_at")
        duration_display = f"{format_duration_seconds(int(expires_at - now))} left" if expires_at else "Permanent"
        text += f"{idx}. {get_mention(uid, name)} ➜ <code>{uid}</code>\n   └ Reason: {reason} | {duration_display}\n"
    text += "━━━━━━━━━━━━━━━━━━━"
    await message.reply(text, parse_mode=ParseMode.HTML)

ADMIN_HELP_CATEGORIES = [
    ("cards",   "Cards"),
    ("users",   "Users"),
    ("economy", "Economy"),
    ("games",   "Games"),
    ("system",  "System"),
]


def build_admin_help_text(page: str = "main") -> str:
    """Admin guide shown by /a_help, split into pages so no page nears Telegram's length limit."""
    if page == "cards":
        return (
            "<b>ADMIN - CARDS</b>\n\n"
            "/add_card Character|Anime|Rarity - Upload a new card (reply to the photo)\n"
            "/edit_card DB-ID | Name | Anime | Rarity - Edit a card's details or image\n"
            "/remove_card [ID] - Remove a card from the global database\n"
            "/cards - Browse the global card database\n"
            "/check_db_dupes - Find duplicate cards in the database\n"
            "/lock_drop [anime] - Stop a series from dropping\n"
            "/unlock_drop [anime] - Let a locked series drop again\n"
            "/hide on|off [anime] - Show or hide a series in /cardlists\n"
            "/hide status - List series hidden from /cardlists\n"
            "/up [mode] - Update interface images (reply to an image): st, hp, lb, sm, store, onst, offst, sd\n"
            "/ab, /eb, /rb, /lbanner - Add, edit, remove and list profile banners\n"
            "/set_default [banner_id] - Set the default banner\n"
            "/lock_banner, /unlock_banner - Lock or unlock a banner\n"
            "/sundaycard - Manage Sunday Special cards (list, add, remove; DM only)\n"
            "/star_give, /star_remove [user_id | card_id], /star_cards - Manage Star cards (owner only)"
        )
    if page == "users":
        return (
            "<b>ADMIN - USERS</b>\n\n"
            "/check [id / @user / card name] - Inspect a user or a card (card view has an owners list)\n"
            "/info - Browse all players and groups\n"
            "/gban, /gunban [reply / id / @user] - Restrict or unrestrict a user globally\n"
            "/gbans - List globally restricted users\n"
            "/sban, /sunban [reply / id / @user] - Mute or unmute a user\n"
            "/sbans - List muted users\n"
            "/stban, /stunban [reply / id / @user] - Ban or unban a user from the stock market\n"
            "/stblist - List stock market bans\n"
            "/vlog [reply / id / @user] - View a user's activity log\n"
            "/bug [user_id] - Run a bug report for a user (DM only)"
        )
    if page == "economy":
        return (
            "<b>ADMIN - ECONOMY</b>\n\n"
            "/add_promo - Create a promo code (shard rewards are Redeem Shards)\n"
            "/list_promos - View all active promo codes\n"
            "/del_promo [code] - Delete a promo code\n"
            "/forcejoin - Manage the chats users must join to /redeem (add, remove, button name, colour)\n"
            "/store_stats - Store statistics (DM only)\n"
            "/stockstats - Stock market statistics\n"
            "/fad on|off - For 24 hours, airdrop daily cards roll Divine\n"
            "/resetads - Reset today's ad progress for everyone\n"
            "/dropshards [chat id / @username] - Force a shard drop in a group\n"
            "/fcrash [symbol] - Force a stock crash (owner only)\n"
            "/fopen market - Force the stock market open (owner only)"
        )
    if page == "games":
        return (
            "<b>ADMIN - GAMES</b>\n\n"
            "/gmstats - Mines global statistics\n"
            "/imm - Set the Mines background (reply to an image)\n"
            "/vstats - Versus statistics\n"
            "/vim - Set the Versus board image (reply to an image)\n"
            "/tstats - Tree Climb statistics\n"
            "/scr_stats - Scramble statistics (DM only)\n"
            "/adstats - Ad statistics"
        )
    if page == "system":
        return (
            "<b>ADMIN - SYSTEM</b>\n\n"
            "/botstats - Live bot statistics\n"
            "/ping - Measure current latency\n"
            "/refresh - Hard reload of the process and modules\n"
            "/backup - Force a backup upload\n"
            "/import - Import data from a JSON file (reply to the file)\n"
            "/eval [code] - Run Python and edit database variables\n"
            "/cleangroups - Clean records of inactive or kicked groups\n"
            "/adl - Download the admin activity log\n"
            "/dlog - Download the error log\n"
            "/bnxcast [mode] - Broadcast a replied message (users, gcs, all, fusers, fgcs, fall)\n"
            "/aq [QryID] [answer] - Answer a user question\n"
            "/nansq - List unanswered questions\n"
            "/a_help - Show this guide"
        )
    return (
        "<b>ADMIN COMMANDS</b>\n\n"
        "Pick a category below.\n\n"
        "Cards - cards, drops, banners and Sunday Specials\n"
        "Users - lookups, bans and logs\n"
        "Economy - promo codes, force join, store, stocks and ads\n"
        "Games - game statistics and images\n"
        "System - bot status, backups, broadcast and queries"
    )


def build_admin_help_keyboard(owner_id, page: str = "main") -> InlineKeyboardMarkup:
    close_btn = InlineKeyboardButton(text="Close", callback_data=f"close_msg|{owner_id}", style=ButtonStyle.DANGER)
    if page == "main":
        btns = [InlineKeyboardButton(text=label, callback_data=f"ahelp|{owner_id}|{key}", style=ButtonStyle.PRIMARY)
                for key, label in ADMIN_HELP_CATEGORIES]
        return InlineKeyboardMarkup(inline_keyboard=[btns[0:2], btns[2:4], btns[4:5], [close_btn]])
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Back", callback_data=f"ahelp|{owner_id}|main", style=ButtonStyle.PRIMARY),
        close_btn,
    ]])

# ==========================================
# BROADCAST SYSTEM (/bnxcast) [ADMIN ONLY]
# ==========================================
BNXCAST_USAGE = (
    "⚠️ <b>Usᴀɢᴇ:</b> Rᴇᴘʟʏ ᴛᴏ ᴀ ᴍᴇssᴀɢᴇ ᴡɪᴛʜ:\n"
    "<code>/bnxcast [mode]</code>\n\n"
    "<b>Mᴏᴅᴇs:</b>\n"
    "┣ <code>users</code> - Cᴏᴘʏ ᴛᴏ ᴀʟʟ ᴜsᴇʀs\n"
    "┣ <code>gcs</code> - Cᴏᴘʏ ᴛᴏ ᴀʟʟ ɢʀᴏᴜᴘs\n"
    "┣ <code>all</code> - Cᴏᴘʏ ᴛᴏ ᴇᴠᴇʀʏᴏɴᴇ\n"
    "┣ <code>fusers</code> - Fᴏʀᴡᴀʀᴅ ᴛᴏ ᴜsᴇʀs\n"
    "┣ <code>fgcs</code> - Fᴏʀᴡᴀʀᴅ ᴛᴏ ɢʀᴏᴜᴘs\n"
    "┗ <code>fall</code> - Fᴏʀᴡᴀʀᴅ ᴛᴏ ᴇᴠᴇʀʏᴏɴᴇ"
)
BNXCAST_MODES = {"users", "gcs", "all", "fusers", "fgcs", "fall"}

# 👈 FAST & SMART, WITHOUT STARVING OTHER COMMANDS:
# - The whole send loop runs as a detached background task (asyncio.create_task),
#   not awaited inside the command handler. The handler acks and returns
#   immediately, so the dispatcher is free to process every other update
#   (any command, any user) the instant it arrives — it's never stuck
#   waiting on this handler to finish.
# - A shared token-bucket rate limiter caps how many Telegram API calls the
#   broadcast itself issues per second (well under Telegram's ~30 msg/sec
#   global ceiling), leaving headroom in that global budget for whatever
#   other commands need to send at the same time. Concurrency alone
#   (workers) controls how many sends are in flight, not how fast Telegram
#   actually lets them through — the limiter is what keeps a big broadcast
#   from monopolizing that budget.
BNXCAST_CONCURRENCY = 25
BNXCAST_RATE_PER_SEC = 15         # broadcast's own share of Telegram's global rate limit
BNXCAST_PROGRESS_INTERVAL = 1.5   # seconds between live progress edits

_bnxcast_bg_tasks: set = set()    # keeps fire-and-forget tasks alive until done


class _RateLimiter:
    """Simple async token-bucket spacer: `await limiter.wait()` blocks just
    long enough that calls across ALL callers stay under `rate`/sec, no
    matter how many workers are hammering it at once."""
    def __init__(self, rate_per_sec: float):
        self._interval = 1.0 / rate_per_sec
        self._lock = asyncio.Lock()
        self._next_slot = 0.0

    async def wait(self):
        async with self._lock:
            now = time.monotonic()
            self._next_slot = max(self._next_slot, now) + self._interval
            delay = self._next_slot - now
        if delay > 0:
            await asyncio.sleep(delay)


async def _run_broadcast(status_msg, mode: str, forward: bool, target_ids: list,
                          src_chat_id: int, src_msg_id: int, src_reply_markup,
                          admin_id: int, admin_name: str):
    """The actual send loop — runs detached from the command handler (see
    broadcast_cmd) so it can take as long as it needs without ever blocking
    other commands from being handled in the meantime."""
    total = len(target_ids)
    sent = 0
    failed = 0
    done = 0
    counters_lock = asyncio.Lock()
    edit_lock = asyncio.Lock()
    sem = asyncio.Semaphore(BNXCAST_CONCURRENCY)
    limiter = _RateLimiter(BNXCAST_RATE_PER_SEC)
    last_edit = 0.0

    def _bar(pct: int, width: int = 12) -> str:
        filled = round(width * pct / 100)
        return "▰" * filled + "▱" * (width - filled)

    async def _maybe_update_progress(force: bool = False):
        nonlocal last_edit
        now = time.monotonic()
        if not force and (now - last_edit) < BNXCAST_PROGRESS_INTERVAL:
            return
        async with edit_lock:
            now = time.monotonic()
            if not force and (now - last_edit) < BNXCAST_PROGRESS_INTERVAL:
                return
            last_edit = now
            pct = int((done / total) * 100) if total else 100
            try:
                await status_msg.edit_text(
                    f"📡 <b>Broadcasting...</b> ({'Forward' if forward else 'Copy'})\n"
                    f"{_bar(pct)} <code>{pct}%</code>\n"
                    f"• Progress: <code>{done}/{total}</code>\n"
                    f"• ✅ Delivered: <code>{sent}</code>  •  Failed: <code>{failed}</code>",
                    parse_mode=ParseMode.HTML
                )
            except TelegramBadRequest:
                pass  # "message not modified" or similar — harmless
            except Exception:
                pass

    async def _send_one(raw_id):
        nonlocal sent, failed, done
        async with sem:
            try:
                chat_id_int = int(raw_id)
            except (TypeError, ValueError):
                async with counters_lock:
                    failed += 1
                    done += 1
                await _maybe_update_progress()
                return

            for attempt in range(2):
                await limiter.wait()  # 👈 shared throttle — other commands' sends aren't queued behind this
                try:
                    if forward:
                        await bot.forward_message(chat_id=chat_id_int, from_chat_id=src_chat_id, message_id=src_msg_id)
                    else:
                        # reply_markup passed explicitly so buttons/formatting carry over 1:1
                        await bot.copy_message(
                            chat_id=chat_id_int,
                            from_chat_id=src_chat_id,
                            message_id=src_msg_id,
                            reply_markup=src_reply_markup
                        )
                    async with counters_lock:
                        sent += 1
                    break
                except TelegramRetryAfter as e:
                    await asyncio.sleep(e.retry_after)
                    continue
                except (TelegramForbiddenError, TelegramBadRequest):
                    async with counters_lock:
                        failed += 1
                    break
                except Exception:
                    async with counters_lock:
                        failed += 1
                    break

            async with counters_lock:
                done += 1
            await _maybe_update_progress()

    t0 = time.monotonic()
    await asyncio.gather(*(_send_one(rid) for rid in target_ids))
    elapsed = time.monotonic() - t0
    await _maybe_update_progress(force=True)

    admin_mention = get_mention(admin_id, admin_name)
    try:
        await status_msg.edit_text(
            f"<b>「 📡 BROADCAST COMPLETE 」</b>\n"
            f"━━━━━━━━━━━━━━━━━━━\n"
            f"• 🧭 <b>Mode:</b> <code>{mode}</code>\n"
            f"• ✅ <b>Delivered:</b> <code>{sent}</code>\n"
            f"• <b>Failed:</b> <code>{failed}</code>\n"
            f"• 📦 <b>Total Targets:</b> <code>{total}</code>\n"
            f"• ⏱ <b>Time:</b> <code>{elapsed:.1f}s</code>\n"
            f"━━━━━━━━━━━━━━━━━━━",
            parse_mode=ParseMode.HTML
        )
    except Exception:
        pass

    await send_log(
        f"<b>「 📡 BROADCAST EXECUTED 」</b>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"• 🛡️ <b>Admin:</b> {admin_mention}\n"
        f"• 🧭 <b>Mode:</b> <code>{mode}</code>\n"
        f"• ✅ <b>Delivered:</b> <code>{sent}</code> / <b>Failed:</b> <code>{failed}</code>\n"
        f"• ⏱ <b>Duration:</b> <code>{elapsed:.1f}s</code>\n"
        f"• 🕐 <b>Time:</b> {datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S')} UTC\n"
        f"━━━━━━━━━━━━━━━━━━━"
    )


@main_router.message(Command("bnxcast"))
async def broadcast_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return

    if not message.reply_to_message or not command.args:
        await message.reply(BNXCAST_USAGE, parse_mode=ParseMode.HTML)
        return

    mode = command.args.split()[0].strip().lower()
    if mode not in BNXCAST_MODES:
        await message.reply(BNXCAST_USAGE, parse_mode=ParseMode.HTML)
        return

    forward  = mode.startswith("f")
    base_mode = mode[1:] if forward else mode  # users / gcs / all

    db = load_db()
    target_ids = []
    if base_mode in ("users", "all"):
        target_ids += list(db["users"].keys())
    if base_mode in ("gcs", "all"):
        target_ids += list(db["groups"].keys())

    if not target_ids:
        await message.reply("No registered targets found for this mode.", parse_mode=ParseMode.HTML)
        return

    src_chat_id = message.chat.id
    src_msg_id  = message.reply_to_message.message_id
    # 👈 FIXED: bot.copy_message strips the inline keyboard unless it's
    # passed explicitly, so grab the source message's reply_markup (if any)
    # and re-attach it on every copy so buttons survive the broadcast.
    src_reply_markup = message.reply_to_message.reply_markup

    total = len(target_ids)
    status_msg = await message.reply(
        f"📡 <b>Broadcast started...</b>\n"
        f"Target: <code>{total}</code> chats ({'Forward' if forward else 'Copy'})\n"
        f"⚡ <code>{BNXCAST_CONCURRENCY}</code> parallel workers running in the background —"
        f" other commands stay responsive.",
        parse_mode=ParseMode.HTML
    )

    # 👈 Detached task: broadcast_cmd returns right here. The send loop keeps
    # running on its own; it never holds up this handler (or the dispatcher)
    # from picking up the next update/command.
    task = asyncio.create_task(_run_broadcast(
        status_msg, mode, forward, target_ids,
        src_chat_id, src_msg_id, src_reply_markup,
        message.from_user.id, message.from_user.first_name
    ))
    _bnxcast_bg_tasks.add(task)
    task.add_done_callback(_bnxcast_bg_tasks.discard)

# ==========================================
# STAR CARDS (/star_give, /star_remove, /star_cards) [SUPREME OWNER ONLY]
# Star cards live in users[uid]["star_purchases"] (list of card ids) and
# cannot be burned (see deck.py).
# ==========================================
def _parse_star_args(args: str):
    """'uid | card_id' -> (uid, CARD_ID) or None."""
    if not args or "|" not in args:
        return None
    left, right = args.split("|", 1)
    uid, cid = left.strip(), right.strip().upper()
    if not uid or not cid:
        return None
    return uid, cid


@main_router.message(Command("star_give"))
async def star_give_cmd(message: Message, command: CommandObject):
    if message.from_user.id != SUPREME_OWNER_ID: return
    parsed = _parse_star_args(command.args)
    if not parsed:
        await message.reply("⚠️ Format: <code>/star_give user_id | card_id</code>", parse_mode=ParseMode.HTML)
        return
    uid, cid = parsed

    db = load_db()
    user = db.get("users", {}).get(uid)
    if not user:
        await message.reply(f"User <code>{uid}</code> not found.", parse_mode=ParseMode.HTML)
        return
    gcard = db.get("global_cards", {}).get(cid)
    if not gcard:
        await message.reply(f"Card <code>{cid}</code> not found.", parse_mode=ParseMode.HTML)
        return

    stars = user.setdefault("star_purchases", [])
    if cid in stars:
        await message.reply("🌟 That card is already a star card for this user.", parse_mode=ParseMode.HTML)
        return

    # If they don't own the card yet, give them one copy so the star has something to attach to.
    cards = user.setdefault("cards", {})
    granted = False
    if cid not in cards or cards[cid].get("amount", 0) <= 0:
        cards[cid] = {"name": gcard["name"], "rarity": gcard["rarity"], "amount": 1}
        granted = True

    stars.append(cid)
    save_db()

    log_admin_action(
        message.from_user.id, message.from_user.first_name,
        "STAR GIVE", f"{gcard['name']} ({cid}) -> {uid}" + (" [+1 copy granted]" if granted else "")
    )
    await message.reply(
        f"🌟 <b>{_html_esc(gcard['name'])}</b> (<code>{cid}</code>) is now a star card for "
        f"<b>{_html_esc(user.get('name', 'Unknown'))}</b> (<code>{uid}</code>)."
        + ("\n🎁 They didn't own it, so 1 copy was added." if granted else ""),
        parse_mode=ParseMode.HTML
    )


@main_router.message(Command("star_remove"))
async def star_remove_cmd(message: Message, command: CommandObject):
    if message.from_user.id != SUPREME_OWNER_ID: return
    parsed = _parse_star_args(command.args)
    if not parsed:
        await message.reply("⚠️ Format: <code>/star_remove user_id | card_id</code>", parse_mode=ParseMode.HTML)
        return
    uid, cid = parsed

    db = load_db()
    user = db.get("users", {}).get(uid)
    if not user:
        await message.reply(f"User <code>{uid}</code> not found.", parse_mode=ParseMode.HTML)
        return

    stars = user.get("star_purchases", [])
    if cid not in stars:
        await message.reply("That card isn't a star card for this user.", parse_mode=ParseMode.HTML)
        return

    stars.remove(cid)
    save_db()

    name = user.get("cards", {}).get(cid, {}).get("name") or db.get("global_cards", {}).get(cid, {}).get("name", cid)
    log_admin_action(
        message.from_user.id, message.from_user.first_name,
        "STAR REMOVE", f"{name} ({cid}) <- {uid}"
    )
    await message.reply(
        f"✅ Star removed from <b>{_html_esc(name)}</b> (<code>{cid}</code>) for "
        f"<b>{_html_esc(user.get('name', 'Unknown'))}</b> (<code>{uid}</code>).\n"
        "The card itself stays in their inventory.",
        parse_mode=ParseMode.HTML
    )


@main_router.message(Command("star_cards"))
async def star_cards_cmd(message: Message):
    if message.from_user.id != SUPREME_OWNER_ID: return

    db = load_db()
    blocks, total = [], 0
    for uid, udata in db.get("users", {}).items():
        stars = udata.get("star_purchases") or []
        if not stars:
            continue
        lines = [f"👤 <b>{_html_esc(udata.get('name', 'Unknown'))}</b> (<code>{uid}</code>)"]
        for cid in stars:
            name = (udata.get("cards", {}).get(cid, {}).get("name")
                    or db.get("global_cards", {}).get(cid, {}).get("name", "Unknown"))
            lines.append(f"  🌟 {_html_esc(name)} — <code>{cid}</code>")
            total += 1
        blocks.append("\n".join(lines))

    if not blocks:
        await message.reply("No star cards found.", parse_mode=ParseMode.HTML)
        return

    header = f"<b>「 🌟 STAR CARDS 」</b>\nTotal: <b>{total}</b> across <b>{len(blocks)}</b> user(s)\n━━━━━━━━━━━━━━━━━\n\n"
    chunks, current = [], header
    for block in blocks:
        if len(current) + len(block) + 2 > 3900:
            chunks.append(current)
            current = ""
        current += block + "\n\n"
    chunks.append(current)

    for chunk in chunks:
        await message.reply(chunk.rstrip(), parse_mode=ParseMode.HTML)


@main_router.message(Command("a_help"))
async def admin_help_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    await message.reply(
        build_admin_help_text(),
        reply_markup=build_admin_help_keyboard(message.from_user.id),
        parse_mode=ParseMode.HTML
    )


@main_router.callback_query(F.data.startswith("ahelp|"))
async def admin_help_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Restricted to administrators.", show_alert=True)
        return

    parts = cq.data.split("|")
    if len(parts) != 3 or parts[2] not in ("main", *[k for k, _ in ADMIN_HELP_CATEGORIES]):
        await cq.answer()
        return
    if str(cq.from_user.id) != parts[1]:
        await cq.answer("This menu is not for you!", show_alert=True)
        return

    try:
        await cq.message.edit_text(
            build_admin_help_text(parts[2]),
            reply_markup=build_admin_help_keyboard(cq.from_user.id, parts[2]),
            parse_mode=ParseMode.HTML
        )
    except TelegramBadRequest:
        pass
    await cq.answer()

# ==========================================
# /redeem FORCE-JOIN PANEL (/forcejoin) [ADMIN ONLY]
# One message, edited in place with buttons: add / remove chats, rename each
# Join button, pick its colour. The data helpers (_get_join_targets, _join_btn,
# ...) live in handlers.py because the /redeem gate itself uses them.
# ==========================================
_FJ_STYLES = (("primary", "Blue"), ("success", "Green"), ("danger", "Red"), ("plain", "Plain"))
_FJ_NAMES = dict(_FJ_STYLES)
_fj_pending: dict = {}   # admin uid -> {"act", "key", "chat_id", "mid", "ts"}


def _fj_btn(text: str, data: str, style: str = "plain") -> InlineKeyboardButton:
    if style != "plain":
        try:
            return InlineKeyboardButton(text=text, callback_data=data, style=style)
        except Exception:
            pass
    return InlineKeyboardButton(text=text, callback_data=data)


def _parse_chat_ref(raw: str):
    raw = raw.strip()
    low = raw.lower()
    for pre in ("https://t.me/", "http://t.me/", "t.me/"):
        if low.startswith(pre):
            raw = raw[len(pre):].split("?")[0].strip("/")
            if not raw or raw.startswith("+") or raw.lower().startswith("joinchat"):
                return None
            return "@" + raw
    if raw.startswith("@") and len(raw) > 1:
        return raw
    if raw.lstrip("-").isdigit():
        return int(raw)
    if re.fullmatch(r"[A-Za-z][A-Za-z0-9_]{3,}", raw):
        return "@" + raw
    return None


def _fj_home(note: str = ""):
    custom = _fj_settings().get("redeem_join_targets") is not None
    targets = _get_join_targets()
    lines = []
    if note:
        lines += [note, ""]
    lines.append(f"<b>Force Join - /redeem</b> <i>({'custom' if custom else 'default'})</i>")
    lines.append("")
    rows = []
    if not targets:
        lines.append("<i>No chats required - anyone can /redeem.</i>")
    for i, (key, label, _chat, _link) in enumerate(targets, 1):
        st = _get_join_style(key)
        lines.append(f"<b>{i}. {_html_esc(label)}</b> - {_FJ_NAMES[st]}")
        rows.append([_fj_btn(f"{i}. {_get_join_btn_text(key, label)}", f"fj:o:{key}", st)])
    lines += ["", "<i>Tap a chat to edit its button name or colour, or remove it.</i>"]
    rows.append([_fj_btn("Add chat", "fj:a"), _fj_btn("Reset", "fj:z")])
    rows.append([_fj_btn("Close", "fj:q", "danger")])
    return "\n".join(lines), InlineKeyboardMarkup(inline_keyboard=rows)


def _fj_find(key: str):
    return next((t for t in _get_join_targets() if t[0] == key), None)


def _fj_detail(key: str, note: str = ""):
    t = _fj_find(key)
    if not t:
        return _fj_home("That chat is no longer in the list.")
    _k, label, chat, link = t
    lines = [note, ""] if note else []
    lines += [f"<b>{_html_esc(label)}</b>",
              f"Chat: <code>{_html_esc(str(chat))}</code>",
              f"Button name: <b>{_html_esc(_get_join_btn_text(key, label))}</b>",
              f"Colour: {_FJ_NAMES[_get_join_style(key)]}",
              "", "<i>The top button is a live preview of what users see.</i>"]
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [_join_btn(label, link, key)],
        [_fj_btn("Button name", f"fj:r:{key}"), _fj_btn("Colour", f"fj:c:{key}")],
        [_fj_btn("Remove", f"fj:d:{key}", "danger")],
        [_fj_btn("Back", "fj:h")],
    ])
    return "\n".join(lines), kb


def _fj_colour(key: str):
    cur = _get_join_style(key)
    btns = [_fj_btn(name + (" (current)" if s == cur else ""), f"fj:s:{key}:{s}", s)
            for s, name in _FJ_STYLES]
    return "<b>Pick a button colour</b>", InlineKeyboardMarkup(inline_keyboard=[
        btns[:2], btns[2:], [_fj_btn("Back", f"fj:o:{key}")]])


def _fj_prompt(text: str):
    return text, InlineKeyboardMarkup(inline_keyboard=[[_fj_btn("Cancel", "fj:x")]])


def _fj_confirm(text: str, yes: str, no: str):
    return text, InlineKeyboardMarkup(inline_keyboard=[[
        _fj_btn("Yes", yes, "danger"), _fj_btn("Cancel", no)]])


async def _fj_edit(msg, view) -> None:
    try:
        await msg.edit_text(view[0], parse_mode=ParseMode.HTML, reply_markup=view[1])
    except (TelegramBadRequest, TelegramForbiddenError):
        pass


async def _fj_add_chat(text: str, admin_id: int) -> str:
    parts = text.split()
    ref = _parse_chat_ref(parts[0]) if parts else None
    if ref is None:
        return ("Couldn't read that. Send <code>@username</code> or the chat id "
                "(<code>-100...</code>), plus an invite link for private chats.")
    try:
        chat = await bot.get_chat(ref)
    except Exception:
        return "Can't find that chat. Is the bot a member/admin there?"
    try:   # must be verifiable, or every /redeem would be blocked
        await bot.get_chat_member(chat.id, admin_id)
    except Exception:
        return "The bot can't check members there. Make it an <b>admin</b> first, then try again."
    if chat.username:
        link = f"https://t.me/{chat.username}"
    elif len(parts) > 1 and parts[1].lower().startswith(("https://t.me/", "http://t.me/", "t.me/")):
        link = parts[1] if parts[1].lower().startswith("http") else "https://" + parts[1]
    else:
        try:
            link = await bot.export_chat_invite_link(chat.id)
        except Exception:
            return ("That chat has no public @username. Send the id and an invite link: "
                    "<code>-100123... https://t.me/+xxxx</code>")
    current = _get_join_targets()
    ids = {str(chat.id), (chat.username or "").lower()}
    if any(str(t[2]).lstrip("@").lower() in ids for t in current):
        return "That chat is already in the list."
    label = (chat.title or chat.username or str(chat.id))[:30]
    current.append((f"c{abs(chat.id)}", label, chat.id, link))
    _save_join_targets(current)
    return f"Added <b>{_html_esc(label)}</b>."


@main_router.message(Command("forcejoin"))
async def forcejoin_cmd(message: Message):
    if not message.from_user or message.from_user.id not in ADMIN_IDS:
        return
    text, kb = _fj_home()
    await message.answer(text, parse_mode=ParseMode.HTML, reply_markup=kb)


@main_router.callback_query(F.data.startswith("fj:"))
async def forcejoin_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Restricted to administrators.", show_alert=True)
        return
    p = cq.data.split(":")
    act = p[1] if len(p) > 1 else ""
    key = p[2] if len(p) > 2 else ""
    uid = cq.from_user.id
    msg = cq.message

    if act not in ("r", "a"):
        _fj_pending.pop(uid, None)

    if act == "h":
        await _fj_edit(msg, _fj_home())
    elif act == "o":
        await _fj_edit(msg, _fj_detail(key))
    elif act == "c":
        await _fj_edit(msg, _fj_colour(key))
    elif act == "s" and len(p) > 3 and p[3] in _FJ_NAMES:
        _fj_set_map("redeem_join_styles", key, None if p[3] == "plain" else p[3])
        await _fj_edit(msg, _fj_detail(key, "Colour updated."))
    elif act == "r":
        t = _fj_find(key)
        if not t:
            await _fj_edit(msg, _fj_home("That chat is no longer in the list."))
        else:
            _fj_pending[uid] = {"act": "rename", "key": key, "chat_id": msg.chat.id,
                                "mid": msg.message_id, "ts": time.time()}
            await _fj_edit(msg, _fj_prompt(
                f"<b>Button name</b>\nSend the new text for <b>{_html_esc(t[1])}</b>'s button "
                f"(max 40 chars).\nSend <code>default</code> to restore \"Join {_html_esc(t[1])}\"."))
    elif act == "a":
        _fj_pending[uid] = {"act": "add", "key": "", "chat_id": msg.chat.id,
                            "mid": msg.message_id, "ts": time.time()}
        await _fj_edit(msg, _fj_prompt(
            "<b>Add chat</b>\nSend <code>@username</code> or the chat id.\n"
            "Private chat? Add an invite link after the id.\n"
            "<i>The bot must be an admin there.</i>"))
    elif act == "x":
        await _fj_edit(msg, _fj_home())
    elif act == "d":
        t = _fj_find(key)
        label = _html_esc(t[1]) if t else "this chat"
        await _fj_edit(msg, _fj_confirm(f"<b>Remove {label}?</b>\nUsers will no longer need to join it.",
                                         f"fj:dy:{key}", f"fj:o:{key}"))
    elif act == "dy":
        _save_join_targets([t for t in _get_join_targets() if t[0] != key])
        _fj_set_map("redeem_join_styles", key, None)
        _fj_set_map("redeem_join_btn", key, None)
        await _fj_edit(msg, _fj_home("Removed."))
    elif act == "z":
        await _fj_edit(msg, _fj_confirm("<b>Reset to default?</b>\nMain group + news channel, "
                                         "default button names and colours.", "fj:zy", "fj:h"))
    elif act == "zy":
        s = _fj_settings()
        for k in ("redeem_join_targets", "redeem_join_styles", "redeem_join_btn"):
            s.pop(k, None)
        save_db()
        await _fj_edit(msg, _fj_home("Reset to default."))
    elif act == "q":
        try:
            await msg.delete()
        except (TelegramBadRequest, TelegramForbiddenError):
            pass
    await cq.answer()


def _fj_has_pending(m: Message) -> bool:
    p = _fj_pending.get(m.from_user.id) if m.from_user else None
    if not p or not m.text or m.text.startswith("/") or p["chat_id"] != m.chat.id:
        return False
    if time.time() - p["ts"] > 300:
        _fj_pending.pop(m.from_user.id, None)
        return False
    return True


@main_router.message(_fj_has_pending)
async def forcejoin_input(message: Message):
    p = _fj_pending.pop(message.from_user.id)
    text = message.text.strip()
    if p["act"] == "add":
        view = _fj_home(await _fj_add_chat(text, message.from_user.id))
    else:  # rename
        key = p["key"]
        if text.lower() == "default":
            _fj_set_map("redeem_join_btn", key, None)
            view = _fj_detail(key, "Button name restored.")
        elif len(text) > 40:
            view = _fj_detail(key, "Too long (max 40 characters).")
        else:
            _fj_set_map("redeem_join_btn", key, text)
            view = _fj_detail(key, "Button name updated.")
    try:
        await message.delete()
    except (TelegramBadRequest, TelegramForbiddenError):
        pass
    try:
        await bot.edit_message_text(view[0], chat_id=p["chat_id"], message_id=p["mid"],
                                    parse_mode=ParseMode.HTML, reply_markup=view[1])
    except (TelegramBadRequest, TelegramForbiddenError):
        pass


# ==========================================
# PROMOTIONAL CODES MANAGER (/add_promo) [ADMIN ONLY]
# ==========================================
@main_router.message(Command("add_promo"))
async def add_promo_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if uid_int not in ADMIN_IDS: return

    if not command.args:
        await message.reply(
            "⚠️ <b>Usage:</b>\n"
            "<code>/add_promo CODE max_claims reward1 [reward2] ...</code>\n\n"
            "<b>Reward String Formats:</b>\n"
            "• 💠 <b>Redeem Shards:</b> <code>shards:amount</code> (Example: <code>shards:500</code>) — Store &amp; Mines only, not transferable\n"
            "• 🎴 <b>Cards:</b> <code>card:Rarity:quantity</code> (Example: <code>card:Divine:1</code>)\n"
            "• 🖼️ <b>Banner:</b> <code>banner:amount:id</code> — <code>id</code> is a specific banner ID "
            "(see /lbanner) or <code>r</code> for a random non-default banner (Example: <code>banner:1:r</code>)\n\n"
            "<b>Multi-Gift Examples:</b>\n"
            "• <code>/add_promo WELCOME 100 shards:1000 card:Elite:1</code>\n"
            "• <code>/add_promo MEGA 50 shards:5000 card:Divine:2 card:Elite:1 banner:1:r</code>",
            parse_mode=ParseMode.HTML
        )
        return

    parts = command.args.split()
    if len(parts) < 3:
        await message.reply("⚠️ Invalid parameters. You must supply a Code, Claim Limit, and at least 1 Reward block.", parse_mode=ParseMode.HTML)
        return

    code = parts[0].upper().strip()
    try:
        max_claims = int(parts[1])
    except ValueError:
        await message.reply("⚠️ Max claims parameter must be an integer.", parse_mode=ParseMode.HTML)
        return

    rewards = []
    for r_str in parts[2:]:
        r_parts = r_str.split(":")
        if not r_parts: continue
        r_type = r_parts[0].lower().strip()
        
        if r_type == "shards":
            if len(r_parts) < 2:
                await message.reply(f"⚠️ Invalid format in shards block: <code>{r_str}</code>", parse_mode=ParseMode.HTML)
                return
            try:
                amt = int(r_parts[1])
                rewards.append({"type": "shards", "shards": amt})
            except ValueError:
                await message.reply(f"⚠️ Shard quantity in <code>{r_str}</code> must be an integer.", parse_mode=ParseMode.HTML)
                return
                
        elif r_type == "card":
            if len(r_parts) < 2:
                await message.reply(f"⚠️ Invalid format in card block: <code>{r_str}</code>", parse_mode=ParseMode.HTML)
                return
            rarity_raw = r_parts[1].strip()
            rarity_normalized = format_rarity(rarity_raw)
            if rarity_normalized not in RARITIES:
                await message.reply(f"⚠️ Invalid rarity in card block: <code>{r_str}</code>", parse_mode=ParseMode.HTML)
                return
            
            quantity = 1
            if len(r_parts) >= 3:
                try:
                    quantity = int(r_parts[2])
                except ValueError:
                    pass
            rewards.append({"type": "card", "rarity": rarity_normalized, "amount": quantity})

        elif r_type == "banner":
            if len(r_parts) < 3:
                await message.reply(
                    f"⚠️ Invalid format in banner block: <code>{r_str}</code>\n"
                    "Use <code>banner:amount:id</code> — <code>id</code> is a banner ID or <code>r</code> for random.",
                    parse_mode=ParseMode.HTML
                )
                return
            try:
                b_amount = int(r_parts[1])
            except ValueError:
                await message.reply(f"⚠️ Banner amount in <code>{r_str}</code> must be an integer.", parse_mode=ParseMode.HTML)
                return

            b_target = r_parts[2].strip().lower()
            db_peek = load_db()
            banners_pool = db_peek.get("banners", {})
            default_id_peek = db_peek.get("settings", {}).get("default_banner_id")

            if b_target != "r":
                if b_target not in banners_pool:
                    await message.reply(f"⚠️ No banner with ID <code>{b_target}</code>. Use /lbanner to see available IDs.", parse_mode=ParseMode.HTML)
                    return
                if b_target == default_id_peek:
                    await message.reply(
                        "⚠️ That banner is the current default — it's already free for everyone via /profile, "
                        "so it can't be used as a promo reward. Pick a different ID or use <code>r</code>.",
                        parse_mode=ParseMode.HTML
                    )
                    return
                if banners_pool[b_target].get("drop_locked"):
                    await message.reply(
                        f"⚠️ Banner <code>{b_target}</code> is locked from drops (/lock_banner) and can't be used as a "
                        "promo reward. Unlock it with /unlock_banner first, or pick a different ID.",
                        parse_mode=ParseMode.HTML
                    )
                    return
            else:
                if not [b for b, m in banners_pool.items() if b != default_id_peek and not m.get("drop_locked")]:
                    await message.reply("⚠️ No non-default, unlocked banners exist yet to randomly award. Add one with /ab first, or /unlock_banner an existing one.", parse_mode=ParseMode.HTML)
                    return

            rewards.append({"type": "banner", "amount": b_amount, "banner_id": b_target})

        else:
            await message.reply(f"⚠️ Unknown reward block type: <code>{r_str}</code>. Use <code>shards</code>, <code>card</code>, or <code>banner</code>.", parse_mode=ParseMode.HTML)
            return

    db = load_db()
    promos = db.setdefault("promos", {})
    
    promos[code] = {
        "rewards": rewards,
        "max_claims": max_claims,
        "claimed_by": []
    }
    save_db()

    reward_descriptions = []
    for r in rewards:
        if r["type"] == "shards":
            reward_descriptions.append(f"• 💠 <b>Redeem Shards:</b> +{r['shards']}")
        elif r["type"] == "banner":
            target_desc = "Random (non-default)" if r["banner_id"] == "r" else f"ID {r['banner_id']}"
            reward_descriptions.append(f"• 🖼️ <b>Banner:</b> x{r['amount']} ({target_desc})")
        else:
            reward_descriptions.append(f"• 🎴 <b>[{r['rarity']}] Cards:</b> x{r['amount']}")

    desc_text = "\n".join(reward_descriptions)
    await message.reply(
        f"✅ <b>Promo Code Added</b>\n"
        f"🎫 Code: <code>{code}</code>\n"
        f"👥 Max Claims Allowed: <b>{max_claims}</b>\n\n"
        f"📦 <b>Bundled Rewards:</b>\n{desc_text}",
        parse_mode=ParseMode.HTML
    )

# ==========================================
# PROMOTIONAL CODES AUDITOR (/list_promos) [ADMIN ONLY]
# ==========================================
@main_router.message(Command("list_promos"))
async def list_promos_cmd(message: Message):
    uid_int = message.from_user.id
    if uid_int not in ADMIN_IDS: return

    db = load_db()
    _seed_builtin_promos(db)      # make sure built-in codes (e.g. 4KSPECIAL) exist before listing
    save_db()
    promos = db.setdefault("promos", {})

    if not promos:
        await message.reply("📝 No promotional codes are currently active.", parse_mode=ParseMode.HTML)
        return

    text = "<b>「 🎫 ACTIVE PROMO CODES 」</b>\n━━━━━━━━━━━━━━━━━━━\n\n"
    for idx, (code, data) in enumerate(promos.items(), start=1):
        claimed = len(data.get("claimed_by", []))
        limit = data.get("max_claims", 0)
        
        rewards_summary = []
        if "rewards" in data:
            for r in data["rewards"]:
                if r["type"] == "shards":
                    rewards_summary.append(f"💠 {r['shards']} Redeem Shards")
                elif r["type"] == "banner":
                    target_desc = "Random" if r.get("banner_id") == "r" else f"ID {r.get('banner_id')}"
                    rewards_summary.append(f"🖼️ x{r['amount']} Banner ({target_desc})")
                elif r["type"] == "anycard":
                    rewards_summary.append(f"🎴 x{r['amount']} Random {r.get('rarity', 'any-rarity')} card")
                else:
                    rewards_summary.append(f"🎴 x{r['amount']} {r['rarity']}")
        else:
            if data.get("type") == "shards":
                rewards_summary.append(f"💠 {data.get('shards', 0)} Redeem Shards")
            else:
                rewards_summary.append(f"🎴 x{data.get('amount', 1)} {data.get('rarity')}")
                
        payouts_desc = ", ".join(rewards_summary)
        exp = data.get("expires_at")
        exp_line = ""
        if exp:
            left = int(exp - time.time())
            exp_line = f"\n   └ Expires: <b>{format_duration_seconds(left) + ' left' if left > 0 else 'EXPIRED'}</b>"
        text += f"{idx}. 🎫 <code>{code}</code> ➜ [{payouts_desc}]\n   └ Claims Status: <b>{claimed}/{limit}</b>{exp_line}\n\n"
        
    text += "━━━━━━━━━━━━━━━━━━━"
    await message.reply(text, parse_mode=ParseMode.HTML)

# ==========================================
# PROMOTIONAL CODES DESTROYER (/del_promo) [ADMIN ONLY]
# ==========================================
@main_router.message(Command("del_promo"))
async def del_promo_cmd(message: Message, command: CommandObject):
    uid_int = message.from_user.id
    if uid_int not in ADMIN_IDS: return

    if not command.args:
        await message.reply("⚠️ Usage: <code>/del_promo CODE</code>\nExample: <code>/del_promo GOLD</code>", parse_mode=ParseMode.HTML)
        return

    code = command.args.upper().strip()
    db = load_db()
    promos = db.setdefault("promos", {})

    if code not in promos:
        await message.reply(f"Promo code <code>{code}</code> does not exist.", parse_mode=ParseMode.HTML)
        return

    del promos[code]
    save_db()
    await message.reply(f"🗑️ Promotional code <code>{code}</code> has been deleted and invalidated.", parse_mode=ParseMode.HTML)


# ==========================================
# GLOBAL DB BROWSER LOGIC & PAGES (/cards)
# ==========================================
async def show_anime_list(event, edit=False, page=0):
    db = load_db()
    cards = db.get("global_cards", {})
    anime_titles = sorted(list(set(c["anime"] for c in cards.values())))
    
    if not anime_titles:
        text = "<b>「 GLOBAL DATABASE EMPTY 」</b>\n━━━━━━━━━━━━━━━━━━━\nNo cards are registered yet."
        if edit and isinstance(event, CallbackQuery):
            await event.message.edit_text(text, parse_mode=ParseMode.HTML)
        else:
            target = event.message if isinstance(event, CallbackQuery) else event
            await target.reply(text, parse_mode=ParseMode.HTML)
        return

    per_page = 10
    total = len(anime_titles)
    total_pages = max(1, (total - 1) // per_page + 1)
    
    if page >= total_pages: page = total_pages - 1
    if page < 0: page = 0
    
    start = page * per_page
    end = min(start + per_page, total)
    sliced = anime_titles[start:end]

    # ── Detailed rarity breakdown across the ENTIRE card pool (not just
    # the current page) — total unique cards AND total copies in
    # circulation, per rarity tier, so admins can see the pool's shape
    # at a glance every time /cards is opened.
    rarity_unique_counts = {r: 0 for r in RARITIES}
    rarity_circulation_counts = {r: 0 for r in RARITIES}
    for cid, cdata in cards.items():
        r = format_rarity(cdata["rarity"])
        if r not in rarity_unique_counts:
            continue  # unknown/legacy rarity string, skip rather than crash
        rarity_unique_counts[r] += 1

    users = db.get("users", {})
    for u_data in users.values():
        for cid, holding in u_data.get("cards", {}).items():
            cdata = cards.get(cid)
            if not cdata:
                continue
            r = format_rarity(cdata["rarity"])
            if r not in rarity_circulation_counts:
                continue
            rarity_circulation_counts[r] += holding.get("amount", 0)

    breakdown_lines = "\n".join(
        f"  {r}  —  <code>{rarity_unique_counts[r]}</code> unique  ┊  <code>{rarity_circulation_counts[r]}</code> in circulation"
        for r in RARITIES
    )
    
    text = (
        f"<b>「 📺 GLOBAL CARD BROWSER 」</b>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"<b>📊 Rarity Breakdown:</b>\n"
        f"{breakdown_lines}\n"
        f"  🎴 <b>Total Unique Cards:</b> <code>{len(cards)}</code>\n"
        f"  📺 <b>Total Anime Series:</b> <code>{total}</code>\n"
        f"━━━━━━━━━━━━━━━━━━━\n"
        f"Select an anime to view its registered card pool:\n\n"
    )
    
    locked_animes = {a.lower() for a in db.get("settings", {}).get("locked_animes", [])}

    buttons = []
    row = []
    for idx, anime in enumerate(sliced, start=start+1):
        is_locked = anime.lower() in locked_animes
        lock_tag  = " 🔒" if is_locked else ""
        text += f"<b>{idx})</b> {anime}{lock_tag}\n"
        # FIXED: previously did anime.replace("|","¦")[:35] which SILENTLY
        # TRUNCATES any anime title longer than 35 characters (e.g. "The
        # Angel Next Door Spoils Me Rotten" is 36 chars). The truncated
        # name then failed exact-match lookups further down the chain,
        # producing the "broken name" / card-not-found bug. Now we use a
        # short stable hash as the callback key instead of the name itself
        # — callback_data stays tiny regardless of title length, and the
        # full, untruncated name is recovered via anime_key_lookup().
        anime_key = anime_hash_key(anime)
        button_label = f"🔒 {idx}" if is_locked else f"{idx}"
        row.append(InlineKeyboardButton(text=button_label, callback_data=f"an|{anime_key}"))
        if len(row) == 5:
            buttons.append(row)
            row = []
    if row:
        buttons.append(row)
    
    text += f"\n━━━━━━━━━━━━━━━━━━━\nPage <b>{page+1}/{total_pages}</b>"
    
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(text="◀️ Prev", callback_data=f"anlist_page_{page-1}"))
    if end < total:
        nav.append(InlineKeyboardButton(text="Next ▶️", callback_data=f"anlist_page_{page+1}"))
    
    if nav:
        buttons.append(nav)
    buttons.append([InlineKeyboardButton(text="✕ Close", callback_data="close_msg")])
    
    markup = InlineKeyboardMarkup(inline_keyboard=buttons)
    
    if edit and isinstance(event, CallbackQuery):
        try:
            await event.message.edit_text(text, reply_markup=markup, parse_mode=ParseMode.HTML)
        except Exception:
            pass
    else:
        target = event.message if isinstance(event, CallbackQuery) else event
        await target.reply(text, reply_markup=markup, parse_mode=ParseMode.HTML)


@main_router.message(Command("cards"))
async def cards_browse_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return
    await show_anime_list(message)


@main_router.callback_query(F.data.startswith("anlist_page_"))
async def anime_list_page_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("⚠️ Admin restricted.", show_alert=True)
        return
    page = int(cq.data.split("_")[2])
    await cq.answer()
    await show_anime_list(cq, edit=True, page=page)


# ==========================================
# UNIVERSAL INSPECTOR (/check) [ADMIN ONLY]
# ==========================================
CHECK_OWNERS_BUDGET = 800   # characters of owner rows per page (photo captions are capped at 1024)


def _check_card_view(db: dict, cid: str, cdata: dict):
    holders = [u.get("cards", {}).get(cid, {}).get("amount", 0) for u in db["users"].values()]
    owners_count = sum(1 for a in holders if a > 0)
    total_copies = sum(holders)
    text = (
        "<b>CARD LOOKUP</b>\n\n"
        f"Card ID: <code>{cid}</code>\n"
        f"Name: <b>{_html_esc(str(cdata['name']))}</b>\n"
        f"Anime: {_html_esc(str(cdata.get('anime', 'Unknown')))}\n"
        f"Rarity: <b>{format_rarity(cdata['rarity'])}</b>\n"
        f"Unique Owners: <code>{owners_count}</code>\n"
        f"Circulation: <code>{total_copies}</code> copies"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="Check All Owners", callback_data=f"chk_own|{cid}|0", style=ButtonStyle.SUCCESS)
    ]])
    return text, kb


def _check_split_pages(rows: list) -> list:
    pages, cur, size = [], [], 0
    for r in rows:
        if cur and size + len(r) + 1 > CHECK_OWNERS_BUDGET:
            pages.append(cur)
            cur, size = [], 0
        cur.append(r)
        size += len(r) + 1
    if cur:
        pages.append(cur)
    return pages or [[]]


def _check_owners_view(db: dict, cid: str, page: int):
    cdata = db.get("global_cards", {}).get(cid)
    if not cdata:
        return None
    owners = []
    for uid, u in db["users"].items():
        amt = u.get("cards", {}).get(cid, {}).get("amount", 0)
        if amt > 0:
            owners.append((amt, str(u.get("name", "Unknown")), uid))
    owners.sort(key=lambda x: (-x[0], x[1].lower()))
    total_copies = sum(o[0] for o in owners)
    rows = [f"{i}. {_html_esc(name[:24])} (<code>{uid}</code>) x{amt}"
            for i, (amt, name, uid) in enumerate(owners, 1)]

    pages = _check_split_pages(rows)
    page = max(0, min(page, len(pages) - 1))

    text = (
        f"<b>OWNERS - {_html_esc(str(cdata['name']))}</b>\n"
        f"Card ID: <code>{cid}</code>\n"
        f"{len(owners)} owners, {total_copies} copies\n"
    )
    if len(pages) > 1:
        text += f"Page {page + 1}/{len(pages)}\n"
    text += "\n" + ("\n".join(pages[page]) if rows else "No one owns this card.")

    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton(text="« Prev", callback_data=f"chk_own|{cid}|{page - 1}", style=ButtonStyle.PRIMARY))
    if page < len(pages) - 1:
        nav.append(InlineKeyboardButton(text="Next »", callback_data=f"chk_own|{cid}|{page + 1}", style=ButtonStyle.PRIMARY))
    kb_rows = [nav] if nav else []
    kb_rows.append([InlineKeyboardButton(text="Back", callback_data=f"chk_card|{cid}", style=ButtonStyle.DANGER)])
    return text, InlineKeyboardMarkup(inline_keyboard=kb_rows)


async def _check_edit(cq: CallbackQuery, text: str, kb: InlineKeyboardMarkup):
    try:
        if cq.message.photo:
            await cq.message.edit_caption(caption=text, reply_markup=kb, parse_mode=ParseMode.HTML)
        else:
            await cq.message.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except TelegramBadRequest:
        pass   # "message is not modified"
    await cq.answer()


@main_router.callback_query(F.data.startswith(("chk_own|", "chk_card|")))
async def check_card_cb(cq: CallbackQuery):
    if cq.from_user.id not in ADMIN_IDS:
        await cq.answer("Restricted to administrators.", show_alert=True)
        return

    parts = cq.data.split("|")
    cid = parts[1]
    db = load_db()
    cdata = db.get("global_cards", {}).get(cid)
    if not cdata:
        await cq.answer("This card no longer exists.", show_alert=True)
        return

    if parts[0] == "chk_card":
        text, kb = _check_card_view(db, cid, cdata)
    else:
        try:
            page = int(parts[2])
        except (IndexError, ValueError):
            page = 0
        text, kb = _check_owners_view(db, cid, page)
    await _check_edit(cq, text, kb)


@main_router.message(Command("check"))
async def check_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return

    if not command.args:
        await message.reply(
            "<b>Usage:</b>\n"
            "/check &lt;user_id / @username&gt; - Inspect a user profile\n"
            "/check &lt;card name&gt; - Inspect a card and see its owners\n"
            "Or reply to a user's message with /check",
            parse_mode=ParseMode.HTML
        )
        return

    query = command.args.strip()
    db = load_db()

    # 1. Inspect User Path
    uid, name = await resolve_target(query, message)
    if uid and str(uid) in db["users"]:
        u_data = db["users"][str(uid)]
        cards = u_data.get("cards", {})

        # Banner ownership + selection — mirrors get_active_banner_id()'s precedence
        # (personal pick, only if still owned & on disk, else the global default).
        owned_banners = {bid: m for bid, m in u_data.get("banners", {}).items() if m.get("amount", 0) > 0}
        active_banner_id = get_active_banner_id(db, uid)
        all_banners_db = db.get("banners", {})

        if active_banner_id and active_banner_id in all_banners_db:
            active_name = all_banners_db[active_banner_id].get("name", "Unnamed")
            source = "personal pick" if active_banner_id == u_data.get("current_banner_id") else "server default"
            banner_line = f"<code>{active_banner_id}</code> - {_html_esc(str(active_name))} ({source})"
        else:
            banner_line = "None"

        first_id = u_data.get("first_card")
        first_line = ""
        if first_id:
            fname = db.get("global_cards", {}).get(str(first_id), {}).get("name", "Unknown")
            first_line = f"First Card: {_html_esc(str(fname))}\n"

        text = (
            "<b>USER PROFILE</b>\n\n"
            f"User ID: <code>{uid}</code>\n"
            f"Mention: {get_mention(uid, name)}\n"
            f"Unique Cards: <code>{len(cards)}</code>\n"
            f"Claims: <code>{u_data.get('total_claimed', 0)}</code>\n"
            f"Shards: <code>{u_data.get('nexus_shards', 0)}</code>\n"
            f"Redeem Shards: <code>{get_bonus(u_data)}</code>\n"
            f"{first_line}"
            f"Active Banner: {banner_line}\n"
            f"Banners Owned: <code>{len(owned_banners)}</code>\n"
            f"Global Ban: {'Flagged' if int(uid) in config.ghost_banned else 'Clear'}\n"
            f"Shadow Mute: {'Muted' if config.is_shadow_banned(int(uid)) else 'Clear'}"
        )

        if owned_banners:
            text += "\n\n<b>Owned Banners:</b>\n"
            for bid, meta in sorted(owned_banners.items(), key=lambda x: int(x[0])):
                bname = all_banners_db.get(bid, {}).get("name", "Unknown/Removed")
                marker = " (current)" if bid == u_data.get("current_banner_id") else ""
                text += f"- <code>{bid}</code> {_html_esc(str(bname))} x{meta.get('amount', 0)}{marker}\n"

        if cards:
            text += "\n<b>Sample Inventory:</b>\n"
            sorted_cards = sorted(cards.items(), key=lambda x: format_rarity(x[1]["rarity"]))
            for cid, cdata in sorted_cards[:15]:
                text += f"- {_html_esc(str(cdata['name']))} ({format_rarity(cdata['rarity'])}) x{cdata['amount']}\n"
            if len(sorted_cards) > 15:
                text += f"...and {len(sorted_cards) - 15} more unique cards."

        await message.reply(text, parse_mode=ParseMode.HTML)
        return

    # 2. Inspect Card Path (Fuzzy Matching)
    query_lower = query.lower()
    global_cards = db.get("global_cards", {})

    best_match = None
    best_ratio = 0.0

    for cid, cdata in global_cards.items():
        name_lower = cdata["name"].lower()
        if query_lower == name_lower:
            best_match = (cid, cdata)
            break
        if query_lower in name_lower:
            ratio = 0.8 + (len(query_lower) / len(name_lower)) * 0.1
            if ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)
        else:
            ratio = difflib.SequenceMatcher(None, query_lower, name_lower).ratio()
            if ratio > 0.6 and ratio > best_ratio:
                best_ratio = ratio
                best_match = (cid, cdata)

    if best_match:
        cid, cdata = best_match
        card_text, kb = _check_card_view(db, cid, cdata)
        try:
            await message.reply_photo(photo=cdata["file_id"], caption=card_text, reply_markup=kb, parse_mode=ParseMode.HTML)
        except Exception:
            await message.reply(card_text, reply_markup=kb, parse_mode=ParseMode.HTML)
        return

    await message.reply(
        f"No registered users or card titles match the query: <b>{_html_esc(query)}</b>.",
        parse_mode=ParseMode.HTML
    )




@main_router.callback_query(F.data.startswith("an|"))
async def anime_rarity_picker(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): 
        await cq.answer("🔇 You are currently restricted.", show_alert=True)
        return

    if uid_int not in ADMIN_IDS:
        await cq.answer("⚠️ Restricted to administrators.", show_alert=True)
        return 
        
    anime_key = cq.data.split("|")[1]
    db = load_db()
    anime_name = anime_key_lookup(db, anime_key)
    if not anime_name:
        await cq.answer("This anime no longer exists in the database (titles may have changed). Please reopen /cards.", show_alert=True)
        return

    locked_animes = {a.lower() for a in db.get("settings", {}).get("locked_animes", [])}
    is_locked = anime_name.lower() in locked_animes
    lock_line = "\n🔒 <i>Drops are currently locked for this series.</i>" if is_locked else ""

    text = f"<b>「 📺 {anime_name} 」</b>\n━━━━━━━━━━━━━━━━━━━{lock_line}\nSelect a rarity filter to browse cards:"
    
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="❄️ Divine", callback_data=f"crd|{anime_key}|divine|0")],
        [InlineKeyboardButton(text="⚓ Elite", callback_data=f"crd|{anime_key}|elite|0")],
        [InlineKeyboardButton(text="🃏 Basic", callback_data=f"crd|{anime_key}|basic|0")],
        [InlineKeyboardButton(text="🌟 All Rarities", callback_data=f"crd|{anime_key}|all|0")],
        [InlineKeyboardButton(text="◀️ Back to Anime List", callback_data="anlist_page_0")],
        [InlineKeyboardButton(text="✕ Close", callback_data="close_msg")]
    ])
    
    try:
        await cq.message.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        pass
    await cq.answer()

@main_router.callback_query(F.data.startswith("crd|"))
async def browse_filtered_cards(cq: CallbackQuery):
    uid_int = cq.from_user.id
    if is_ghost_banned(uid_int) or is_shadow_banned(uid_int): return
    if uid_int not in ADMIN_IDS:
        await cq.answer("⚠️ Restricted.", show_alert=True)
        return

    # Parse the callback data
    parts = cq.data.split("|")
    anime_key = parts[1]
    rarity_filter = parts[2]
    page = int(parts[3])

    db = load_db()
    anime_name = anime_key_lookup(db, anime_key)
    if not anime_name:
        await cq.answer("This anime no longer exists in the database. Please reopen /cards.", show_alert=True)
        return

    all_cards = db.get("global_cards", {})
    
    # Apply filters
    filtered_cards = []
    for cid, c in all_cards.items():
        if c["anime"] == anime_name:
            if rarity_filter == "all":
                filtered_cards.append((cid, c))
            else:
                # Compare against the safe mapping from config
                r_safe = RARITY_SAFE.get(format_rarity(c["rarity"]))
                if r_safe == rarity_filter:
                    filtered_cards.append((cid, c))
                    
    if not filtered_cards:
        await cq.answer("No cards found for this rarity.", show_alert=True)
        return

    # Calculate pagination bounds
    per_page = BROWSE_PER_PAGE
    total = len(filtered_cards)
    total_pages = max(1, (total - 1) // per_page + 1)
    
    if page >= total_pages: page = total_pages - 1
    if page < 0: page = 0
    
    start = page * per_page
    end = start + per_page
    sliced = filtered_cards[start:end]

    # Build the display string
    disp_rarity = rarity_filter.title() if rarity_filter != "all" else "All Rarities"
    text = f"<b>「 📺 {anime_name} - {disp_rarity} 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
    
    for idx, (cid, c) in enumerate(sliced, start=start+1):
        text += f"{idx}. <b>{c['name']}</b> ({format_rarity(c['rarity'])})\n"
        
    text += f"━━━━━━━━━━━━━━━━━━━\nPage <b>{page+1}/{total_pages}</b>"
    
    # Build navigation matrix
    nav_row = []
    if page > 0:
        nav_row.append(InlineKeyboardButton(text="◀️ Prev", callback_data=f"crd|{anime_key}|{rarity_filter}|{page-1}"))
    if end < total:
        nav_row.append(InlineKeyboardButton(text="Next ▶️", callback_data=f"crd|{anime_key}|{rarity_filter}|{page+1}"))
        
    kb_layout = []
    if nav_row:
        kb_layout.append(nav_row)
    kb_layout.append([InlineKeyboardButton(text="🔙 Back to Rarities", callback_data=f"an|{anime_key}")])
    kb_layout.append([InlineKeyboardButton(text="✕ Close", callback_data="close_msg")])
    
    kb = InlineKeyboardMarkup(inline_keyboard=kb_layout)
    
    try:
        await cq.message.edit_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception:
        pass
    await cq.answer()

# ==========================================
# /dropshards <chat id | @username> - FORCE A SHARD DROP (ADMIN ONLY)
# ==========================================
@main_router.message(Command("dropshards"))
async def dropshards_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    arg = (command.args or "").strip()
    if not arg:
        await message.reply(
            "⚠️ <b>Usage:</b> <code>/dropshards &lt;chat id | @username&gt;</code>",
            parse_mode=ParseMode.HTML
        )
        return

    token = arg.split()[0].strip()
    for prefix in ("https://t.me/", "http://t.me/", "t.me/"):
        if token.lower().startswith(prefix):
            token = token[len(prefix):].strip("/")
            break
    if token.lstrip("-").isdigit():
        chat_ref = int(token)
    else:
        chat_ref = token if token.startswith("@") else f"@{token}"

    try:
        chat = await bot.get_chat(chat_ref)
    except Exception:
        await message.reply(
            "❌ Chat not found. Check the id/username and make sure the bot is in that group.",
            parse_mode=ParseMode.HTML
        )
        return

    if chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        await message.reply("⚠️ That is not a group chat.", parse_mode=ParseMode.HTML)
        return

    title = _html_esc(chat.title or str(chat.id))

    if str(chat.id) in active_shard_drops:
        await message.reply(f"⚠️ <b>{title}</b> already has a shard drop running.", parse_mode=ParseMode.HTML)
        return

    ok = await _trigger_shard_drop(chat.id)
    if not ok:
        await message.reply(f"❌ Could not post a shard drop in <b>{title}</b>.", parse_mode=ParseMode.HTML)
        return

    log_admin_action(message.from_user.id, message.from_user.first_name, "DROP SHARDS", f"{chat.title} ({chat.id})")
    await message.reply(
        f"💠 Shard drop posted in <b>{title}</b> (<code>{chat.id}</code>).",
        parse_mode=ParseMode.HTML
    )


# ==========================================
# /lock_drop AND /unlock_drop CONTROLS
# ==========================================
# Series-level only: locks/unlocks a whole anime series, stored in
# settings["locked_animes"]. Individual cards can't be locked. Banners have
# their own commands: /lock_banner and /unlock_banner (see banners.py).
@main_router.message(Command("lock_drop"))
async def lock_drop_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    if not command.args or not command.args.strip():
        await message.reply("⚠️ <b>Usage:</b> <code>/lock_drop &lt;anime series name&gt;</code>", parse_mode=ParseMode.HTML)
        return

    anime_name = command.args.strip()
    db = load_db()

    # Verify the anime actually exists in DB card records
    anime_lower = anime_name.lower().strip()
    db_anime_name = None
    for c in db.get("global_cards", {}).values():
        if c["anime"].lower().strip() == anime_lower:
            db_anime_name = c["anime"]
            break

    if not db_anime_name:
        await message.reply("Anime not found in the database.", parse_mode=ParseMode.HTML)
        return

    if "settings" not in db:
        db["settings"] = {}
    if "locked_animes" not in db["settings"]:
        db["settings"]["locked_animes"] = []

    locked = db["settings"]["locked_animes"]
    if any(a.lower() == anime_lower for a in locked):
        await message.reply(f"⚠️ <b>{db_anime_name}</b> is already locked from dropping.", parse_mode=ParseMode.HTML)
        return

    locked.append(db_anime_name)
    save_db(db)
    await perform_backup()
    log_admin_action(message.from_user.id, message.from_user.first_name, "LOCK DROP", db_anime_name)
    await message.reply(f"🔒 <b>{db_anime_name}</b> drops have been locked successfully!", parse_mode=ParseMode.HTML)


@main_router.message(Command("unlock_drop"))
async def unlock_drop_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return
    if not command.args or not command.args.strip():
        await message.reply("⚠️ <b>Usage:</b> <code>/unlock_drop &lt;anime series name&gt;</code>", parse_mode=ParseMode.HTML)
        return

    anime_name = command.args.strip()
    db = load_db()

    if "settings" not in db:
        db["settings"] = {}
    if "locked_animes" not in db["settings"]:
        db["settings"]["locked_animes"] = []

    locked = db["settings"]["locked_animes"]
    anime_lower = anime_name.lower().strip()

    # Verify the anime name exists in the DB to give better feedback
    db_anime_name = None
    for c in db.get("global_cards", {}).values():
        if c["anime"].lower().strip() == anime_lower:
            db_anime_name = c["anime"]
            break

    if not db_anime_name:
        await message.reply("Anime not found in the database.", parse_mode=ParseMode.HTML)
        return

    found = False
    for item in list(locked):
        if item.lower() == anime_lower:
            locked.remove(item)
            found = True

    if not found:
        await message.reply(f"⚠️ <b>{db_anime_name}</b> is not currently locked.", parse_mode=ParseMode.HTML)
        return

    save_db(db)
    await perform_backup()
    log_admin_action(message.from_user.id, message.from_user.first_name, "UNLOCK DROP", db_anime_name)
    await message.reply(f"🔓 <b>{db_anime_name}</b> drops have been unlocked successfully!", parse_mode=ParseMode.HTML)


# ==========================================
# /hide — HIDE ANIME SERIES FROM /cardlists [ADMIN ONLY]
# Independent of /lock_drop (which only affects the drop pool). A hidden
# anime simply doesn't show up in the /cardlists anime browser; the cards
# themselves, drops, and everything else are untouched.
# ==========================================
HIDE_USAGE = (
    "⚠️ <b>Usage:</b>\n"
    "<code>/hide on &lt;anime series name&gt;</code>\n"
    "<code>/hide off &lt;anime series name&gt;</code>\n"
    "<code>/hide status</code>"
)


@main_router.message(Command("hide"))
async def hide_anime_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return

    args = (command.args or "").strip()
    if not args:
        await message.reply(HIDE_USAGE, parse_mode=ParseMode.HTML)
        return

    parts = args.split(maxsplit=1)
    mode = parts[0].lower()

    db = load_db()
    if "settings" not in db:
        db["settings"] = {}
    if "hidden_animes" not in db["settings"]:
        db["settings"]["hidden_animes"] = []
    hidden = db["settings"]["hidden_animes"]

    # ── /hide status ──────────────────────────────────────────────
    if mode == "status":
        if not hidden:
            await message.reply("👁️ No anime series are currently hidden from /cardlists.", parse_mode=ParseMode.HTML)
            return
        text = "<b>「 🙈 HIDDEN FROM /cardlists 」</b>\n━━━━━━━━━━━━━━━━━━━\n"
        for idx, anime in enumerate(hidden, start=1):
            text += f"{idx}. {anime}\n"
        text += "━━━━━━━━━━━━━━━━━━━"
        await message.reply(text, parse_mode=ParseMode.HTML)
        return

    # ── /hide on|off <anime> ─────────────────────────────────────
    if mode not in ("on", "off"):
        await message.reply(HIDE_USAGE, parse_mode=ParseMode.HTML)
        return

    if len(parts) < 2 or not parts[1].strip():
        await message.reply(HIDE_USAGE, parse_mode=ParseMode.HTML)
        return

    anime_name = parts[1].strip()
    anime_lower = anime_name.lower().strip()

    # Verify the anime actually exists in DB card records
    db_anime_name = None
    for c in db.get("global_cards", {}).values():
        if c["anime"].lower().strip() == anime_lower:
            db_anime_name = c["anime"]
            break

    if not db_anime_name:
        await message.reply("Anime not found in the database.", parse_mode=ParseMode.HTML)
        return

    if mode == "on":
        if any(a.lower() == anime_lower for a in hidden):
            await message.reply(f"⚠️ <b>{db_anime_name}</b> is already hidden from /cardlists.", parse_mode=ParseMode.HTML)
            return
        hidden.append(db_anime_name)
        save_db(db)
        await perform_backup()
        await message.reply(f"🙈 <b>{db_anime_name}</b> is now hidden from /cardlists.", parse_mode=ParseMode.HTML)
    else:
        found = False
        for item in list(hidden):
            if item.lower() == anime_lower:
                hidden.remove(item)
                found = True
        if not found:
            await message.reply(f"⚠️ <b>{db_anime_name}</b> is not currently hidden.", parse_mode=ParseMode.HTML)
            return
        save_db(db)
        await perform_backup()
        await message.reply(f"👁️ <b>{db_anime_name}</b> is now visible in /cardlists again.", parse_mode=ParseMode.HTML)


# ==========================================
# SUPPORT QUERY SYSTEM — ADMIN SIDE (/aq, /nansq)
# Submission (/qry) lives in handlers.py. This answers tickets and lists
# unanswered ones. Ticket data lives in db["queries"][qry_id].
# ==========================================
def _find_query(db: dict, raw_id: str):
    """Case-insensitive lookup of a query ticket ID. Returns (id, data) or (None, None)."""
    target = raw_id.strip().upper()
    for qid, qdata in db.get("queries", {}).items():
        if qid.upper() == target:
            return qid, qdata
    return None, None


@main_router.message(Command("aq"))
async def answer_query_cmd(message: Message, command: CommandObject):
    if message.from_user.id not in ADMIN_IDS: return

    args = (command.args or "").strip()
    if not args:
        await message.reply("<b>Format:</b> <code>/aq Qry01 your answer text</code>\nOr reply to a text message with <code>/aq Qry01</code>.", parse_mode=ParseMode.HTML)
        return

    parts = args.split(maxsplit=1)
    raw_id = parts[0]
    answer_text = parts[1].strip() if len(parts) > 1 else ""

    if not answer_text:
        # Fall back to using the text of the message being replied to.
        reply_msg = message.reply_to_message
        if reply_msg:
            answer_text = (reply_msg.text or reply_msg.caption or "").strip()

    if not answer_text:
        await message.reply("<b>Format:</b> <code>/aq Qry01 your answer text</code>\nOr reply to a text message with <code>/aq Qry01</code>.", parse_mode=ParseMode.HTML)
        return

    db = load_db()
    qry_id, qdata = _find_query(db, raw_id)
    if not qdata:
        await message.reply(f"<b>Query not found:</b> <code>{raw_id.strip().upper()}</code>", parse_mode=ParseMode.HTML)
        return

    if qdata.get("status") == "answered":
        answered_by = qdata.get("answered_by")
        answerer_mention = get_mention(answered_by, "Admin") if answered_by else "an admin"
        safe_prev_answer = str(qdata.get("answer", "")).replace("<", "&lt;").replace(">", "&gt;")
        await message.reply(
            f"<b>{qry_id} is already answered</b> by {answerer_mention}.\n\n"
            f"<b>Existing answer:</b>\n<blockquote>{safe_prev_answer}</blockquote>",
            parse_mode=ParseMode.HTML
        )
        return

    qdata["status"] = "answered"
    qdata["answer"] = answer_text
    qdata["answered_by"] = message.from_user.id
    qdata["answered_at"] = int(time.time())
    save_db()

    asker_id = qdata["user_id"]
    safe_question = qdata["question"].replace("<", "&lt;").replace(">", "&gt;")
    safe_answer = answer_text.replace("<", "&lt;").replace(">", "&gt;")

    dm_text = (
        "<b><u>Query answered</u></b>\n\n"
        f"🎫 <b>Ticket:</b> {qry_id}\n"
        f"<b>Your Ques❓:</b>\n"
        f"<blockquote>{safe_question}</blockquote>\n\n"
        f"<b>Answer:</b>\n{safe_answer}"
    )

    dm_failed = False
    try:
        await bot.send_message(chat_id=int(asker_id), text=dm_text, parse_mode=ParseMode.HTML)
    except Exception:
        dm_failed = True

    # --- Single merged confirmation ---
    admin_mention = get_mention(message.from_user.id, message.from_user.first_name)
    if dm_failed:
        confirm_text = f"<b>{qry_id}</b> answered by {admin_mention}.\n<b>Couldn't DM the user</b> (they may have blocked the bot)."
    else:
        confirm_text = f"<b>{qry_id}</b> answered by {admin_mention}.\n<b>Answer sent to the user.</b>"

    log_msg_id = qdata.get("log_msg_id")
    if message.chat.id == QUERY_GROUP_ID and log_msg_id:
        # Already in the ticket group — thread the single confirmation onto the original log message.
        try:
            await bot.send_message(chat_id=QUERY_GROUP_ID, text=confirm_text, parse_mode=ParseMode.HTML, reply_to_message_id=log_msg_id)
        except Exception:
            await message.reply(confirm_text, parse_mode=ParseMode.HTML)
    else:
        # Answered from elsewhere (DM/another chat) — confirm to the admin here,
        # and separately notify the ticket group once since they won't see this reply.
        await message.reply(confirm_text, parse_mode=ParseMode.HTML)
        if log_msg_id:
            try:
                await bot.send_message(chat_id=QUERY_GROUP_ID, text=confirm_text, parse_mode=ParseMode.HTML, reply_to_message_id=log_msg_id)
            except Exception:
                pass


def _query_group_link(msg_id: int):
    """Builds a t.me/c/... deep link to a message inside the (private) query group."""
    if not msg_id:
        return None
    gid = str(QUERY_GROUP_ID)
    if gid.startswith("-100"):
        return f"https://t.me/c/{gid[4:]}/{msg_id}"
    return None


@main_router.message(Command("nansq"))
async def unanswered_queries_cmd(message: Message):
    if message.from_user.id not in ADMIN_IDS: return

    db = load_db()
    pending = [
        (qid, qdata) for qid, qdata in db.get("queries", {}).items()
        if qdata.get("status") == "pending"
    ]
    if not pending:
        await message.reply("<b>No unanswered queries.</b>", parse_mode=ParseMode.HTML)
        return

    pending.sort(key=lambda x: x[1].get("created_at", 0))

    SHOW_LIMIT = 15
    lines = [f"<b><u>Unanswered Queries</u></b> ({len(pending)})\n"]
    for qid, qdata in pending[:SHOW_LIMIT]:
        name = str(qdata.get("name", "Unknown")).replace("<", "&lt;").replace(">", "&gt;")
        preview = qdata.get("question", "")
        if len(preview) > 60:
            preview = preview[:60].rstrip() + "..."
        preview = preview.replace("<", "&lt;").replace(">", "&gt;")

        link = _query_group_link(qdata.get("log_msg_id"))
        ticket_part = f'<a href="{link}">{qid}</a>' if link else qid

        lines.append(f"🎫 <b>{ticket_part}</b> — {name}\n<code>{preview}</code>")

    if len(pending) > SHOW_LIMIT:
        lines.append(f"\n<b>+{len(pending) - SHOW_LIMIT} more.</b>")

    await message.reply("\n\n".join(lines), parse_mode=ParseMode.HTML, disable_web_page_preview=True)
