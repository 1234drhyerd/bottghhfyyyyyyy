"""
Telegram AI-бот: чат, картинки (OpenRouter + опционально GigaChat),
файлы, голос (OpenRouter STT), роли, напоминания, зеркала,
userbot-вход по номеру телефона (код + 2FA) и автоответы от имени пользователя.

Все функции (чат, картинки, аудио) работают на одном ключе OPENROUTER_API_KEY.
PROVOD_API_KEY нужен только для GigaChat-картинок (опционально).
"""
import asyncio
import base64
import contextlib
import csv
import datetime as dt
import hmac
import html
import io
import json
import logging
import os
import random
import re
import signal
import time
import zipfile
import zlib

from aiohttp import web, ClientSession, ClientTimeout, ClientError, FormData
from aiogram import Bot, Dispatcher, Router, F
from aiogram.exceptions import (TelegramBadRequest, TelegramForbiddenError,
                                TelegramRetryAfter, TelegramUnauthorizedError)
from aiogram.filters import Command, CommandObject
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (Message, CallbackQuery, InlineKeyboardMarkup,
                           InlineKeyboardButton, BufferedInputFile, BotCommand,
                           ChatMemberUpdated, ErrorEvent)
from aiogram.utils.chat_action import ChatActionSender

from telethon import TelegramClient, events
from telethon.sessions import StringSession
from telethon.errors import (SessionPasswordNeededError, PhoneCodeInvalidError,
                             PhoneCodeExpiredError, PasswordHashInvalidError,
                             FloodWaitError)

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("bot")


# ───────────────────────── НАСТРОЙКИ ─────────────────────────

def env(name, default=""):
    return (os.getenv(name) or default).strip()


# ОБЯЗАТЕЛЬНЫЕ
OPENROUTER_API_KEY = env("OPENROUTER_API_KEY")
ADMIN_PASSWORD = env("ADMIN_PASSWORD")
TELEGRAM_API_ID = int(env("TELEGRAM_API_ID", "0") or "0")
TELEGRAM_API_HASH = env("TELEGRAM_API_HASH")

# ОПЦИОНАЛЬНЫЙ: только для GigaChat-картинок
PROVOD_API_KEY = env("PROVOD_API_KEY")
PROVOD_BASE_URL = env("PROVOD_BASE_URL", "https://api.provod.ai/v1")

OPENROUTER_BASE = "https://openrouter.ai/api/v1"
OPENROUTER_SITE_URL = env("OPENROUTER_SITE_URL", "https://t.me/freechatgptetehobot")
OPENROUTER_SITE_NAME = env("OPENROUTER_SITE_NAME", "AI Telegram Bot")

ADMIN_IDS = set()
CHANNEL_ID = "@etehodrop"
CHANNEL_URL = "https://t.me/etehodrop"
REQUIRE_SUB = env("REQUIRE_SUB", "true").lower() == "true"
DAILY_LIMIT = 100
MAX_MIRRORS = 3
MAX_BOT_DEPTH = 10
REDIS_URL = env("REDIS_URL")
DATA_DIR = "."
PORT = int(env("PORT", "8080"))
MAX_FILE = 10 * 1024 * 1024

# ─── Пул моделей чата: Nemotron 3 Ultra — основная. ───
CHAT_MODEL_PRIMARY = "nvidia/nemotron-3-ultra-550b-a55b:free"
CHAT_MODELS_POOL = [
    "nvidia/nemotron-3-ultra-550b-a55b:free",
    "qwen/qwen3.6-plus:free",
    "nvidia/nemotron-3.5-super-vl:free",
    "z-ai/glm-5.3:free",
    "prime-intellect/intellect-4:free",
    "nvidia/nemotron-3.5-lightning:free",
    "recursive/flint-v1.1:free",
    "liquid/lfm-3-1.7b:free",
    "openrouter/free",
]

# ─── Картинки: OpenRouter (бесплатные при наличии → платные) + опционально GigaChat ───
IMAGE_MODELS_POOL = [
    "gigachat-2-max",
    "recraft/recraft-v4.1-flash-v2:free",
    "google/gemini-2.5-flash-image-preview:free",
    "recraft/recraft-v4.1-flash-v2",
    "recraft/recraft-v4",
    "google/gemini-2.5-flash-image-preview",
    "openai/gpt-image-1-mini",
]

IMAGE_EDIT_MODELS_POOL = [
    "recraft/recraft-v4.1-flash-v2:free",
    "recraft/recraft-v4.1-flash-v2",
    "google/gemini-2.5-flash-image-preview",
]

# ─── Аудио: OpenRouter STT ───
TRANSCRIBE_MODELS_POOL = [
    "openai/whisper-1",
    "openai/whisper-large-v3",
    "openai/gpt-4o-transcribe",
    "openai/gpt-4o-mini-transcribe",
]

USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_5) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Safari/605.1.15",
    "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.0.0 Safari/537.36",
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:128.0) Gecko/20100101 Firefox/128.0",
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1",
    "Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Mobile Safari/537.36",
]


def pick_ua():
    return random.choice(USER_AGENTS)


# ───────────────────────── ХРАНИЛИЩЕ ─────────────────────────

class Store:
    SECTIONS = ("users", "langs", "uprompts", "gprompts", "mirrors", "roles",
                "models", "modes", "usage", "banned", "stats", "games",
                "invites", "userbot_sessions", "userbot_prompts",
                "userbot_modes", "userbot_allowed", "userbot_denied")
    KEY = "aibot:data"

    def __init__(self):
        self.data = {s: {} for s in self.SECTIONS}
        self.reminders = []
        self.dirty = False
        self.redis = None
        self.path = os.path.join(DATA_DIR, "data.json")
        self._lock = asyncio.Lock()

    def __getitem__(self, section):
        return self.data[section]

    async def load(self):
        raw = None
        if REDIS_URL:
            from redis import asyncio as aioredis
            self.redis = aioredis.from_url(REDIS_URL, decode_responses=True)
            raw = await self.redis.get(self.KEY)
        elif os.path.exists(self.path):
            with open(self.path, encoding="utf-8") as f:
                raw = f.read()
        if raw:
            loaded = json.loads(raw)
            self.reminders = loaded.pop("reminders", [])
            self.data.update(loaded)
            for s in self.SECTIONS:
                self.data.setdefault(s, {})
        else:
            self._migrate()

    def _migrate(self):
        old = {"users": "users.json", "langs": "user_langs.json",
               "uprompts": "user_prompts.json", "gprompts": "group_prompts.json",
               "mirrors": "mirrors.json"}
        for section, name in old.items():
            try:
                with open(name, encoding="utf-8") as f:
                    value = json.load(f)
            except (OSError, ValueError):
                continue
            if section == "users":
                value = {str(uid): [] for uid in value}
            self.data[section] = value
            self.dirty = True

    async def flush(self):
        async with self._lock:
            if not self.dirty:
                return
            self.dirty = False
            raw = json.dumps({**self.data, "reminders": self.reminders},
                             ensure_ascii=False)
            try:
                if self.redis:
                    await self.redis.set(self.KEY, raw)
                else:
                    os.makedirs(DATA_DIR, exist_ok=True)
                    with open(self.path + ".tmp", "w", encoding="utf-8") as f:
                        f.write(raw)
                    os.replace(self.path + ".tmp", self.path)
            except Exception:
                self.dirty = True
                log.exception("Не удалось сохранить данные")

    async def autoflush(self):
        while True:
            await asyncio.sleep(3)
            await self.flush()


store = Store()


def put(section, key, value):
    if value is None:
        store[section].pop(str(key), None)
    else:
        store[section][str(key)] = value
    store.dirty = True


# ───────────────────────── СОСТОЯНИЕ В ПАМЯТИ ─────────────────────────

router = Router()
dp = Dispatcher(storage=MemoryStorage())
http: ClientSession = None
MAIN_ID = 0
bots, usernames, pollers = {}, {}, {}
group_bots, chains = {}, {}
histories, last_request, locks, pending = {}, {}, {}, {}
sub_cache, admin_tries, albums = {}, {}, {}
admins = set(ADMIN_IDS)
_tasks = set()
userbot_clients = {}
userbot_pending = {}


def spawn(coro):
    task = asyncio.create_task(coro)
    _tasks.add(task)

    def done(t):
        _tasks.discard(t)
        if not t.cancelled() and t.exception():
            log.error("Фоновая задача упала", exc_info=t.exception())

    task.add_done_callback(done)
    return task


class AdminStates(StatesGroup):
    waiting_password = State()
    waiting_broadcast = State()
    confirm_broadcast = State()


class UserStates(StatesGroup):
    waiting_custom_lang = State()
    waiting_prompt = State()
    waiting_image = State()


class MirrorStates(StatesGroup):
    waiting_token = State()


class UserbotStates(StatesGroup):
    waiting_phone = State()
    waiting_code = State()
    waiting_2fa = State()
    waiting_userbot_prompt = State()


# ───────────────────────── ТЕКСТЫ И КЛАВИАТУРЫ ─────────────────────────

LANGUAGES = [
    ("🇷🇺 Русский", "ru"), ("🇬🇧 English", "en"), ("🇪🇸 Español", "es"), ("🇫🇷 Français", "fr"),
    ("🇩🇪 Deutsch", "de"), ("🇮🇹 Italiano", "it"), ("🇵🇹 Português", "pt"), ("🇨🇳 中文", "zh"),
    ("🇯🇵 日本語", "ja"), ("🇰🇷 한국어", "ko"), ("🇸🇦 العربية", "ar"), ("🇹🇷 Türkçe", "tr"),
    ("🇵🇱 Polski", "pl"), ("🇳🇱 Nederlands", "nl"), ("🇸🇪 Svenska", "sv"), ("🇺🇦 Українська", "uk"),
    ("🇮🇳 हिन्दी", "hi"), ("🇮🇩 Bahasa", "id"), ("🇬🇷 Ελληνικά", "el"), ("🇨🇿 Čeština", "cs"),
    ("🇮🇱 עברית", "he"), ("🇻🇳 Tiếng Việt", "vi"), ("🇹🇭 ไทย", "th"), ("🇮🇷 فارسی", "fa"),
]
LANG_NAMES = {code: label.split(" ", 1)[1] for label, code in LANGUAGES}

ROLES = {
    "default": ("🤖 Ассистент", ""),
    "coder": ("👨‍💻 Программист", "Ты опытный программист. Давай рабочий код и кратко объясняй решение."),
    "teacher": ("🎓 Учитель", "Объясняй просто, по шагам и с примерами. Проверяй понимание."),
    "translator": ("🌐 Переводчик", "Ты переводчик: переводи всё присланное на язык пользователя, "
                                    "а если оно уже на нём, то на английский."),
    "writer": ("✍️ Копирайтер", "Ты копирайтер: пиши живые и ясные тексты без штампов."),
    "friend": ("🫶 Собеседник", "Ты тёплый и внимательный собеседник. Отвечай по-человечески."),
    "business": ("💼 Бизнес-консультант", "Ты бизнес-консультант: давай конкретные шаги, риски и цифры."),
}

HELP = (
    "<b>Что я умею</b>\n"
    "• отвечать на вопросы и помнить диалог\n"
    "• рисовать: «нарисуй кота» или /img\n"
    "• редактировать фото: пришли фото с подписью «добавь …»\n"
    "• разбирать PDF, DOCX, XLSX, PPTX, ZIP и код\n"
    "• понимать голосовые и кружки\n"
    "• отдавать ответ файлом: «сделай в pdf», «в html», «файлом»\n\n"
    "<b>Команды</b>\n"
    "/new — новый диалог\n"
    "/img <i>описание</i> — картинка\n"
    "/translate <i>язык текст</i> — перевод\n"
    "/summary — краткий пересказ\n"
    "/remind <i>10м текст</i> — напоминание\n"
    "/role, /language — роль и язык\n"
    "/prompt, /resetprompt — свой промт\n"
    "/export — скачать диалог, /profile — профиль\n"
    "/game — игра «Язык дня»\n"
    "/join <i>ссылка</i> — вступить в группу\n"
    "/newbot, /mybots — зеркала\n\n"
    "<b>Userbot (ответы от твоего имени)</b>\n"
    "/login — вход по номеру телефона (код + 2FA)\n"
    "/logout — выйти из аккаунта\n"
    "/userbot_prompt — указания для автоответов\n"
    "/userbot_mode — кому отвечать (all / only / none)\n"
    "/userbot_allow, /userbot_deny — списки\n\n"
    "<b>В группе</b>\n"
    "• отвечаю всем и по упоминанию\n"
    "• если в сообщении упомянут другой пользователь — обращусь к нему\n"
    "• /mode all|mention — режим ответов"
)

MIRROR_HELP = (
    "🤖 <b>Создание зеркала</b>\n\n"
    "1. В @BotFather отправь /newbot\n"
    "2. Введи имя, потом username (должен заканчиваться на <code>bot</code>)\n"
    "3. Скопируй токен и пришли сюда\n\n"
    "⚠️ Токен — это ключ. Я удалю сообщение после получения.\n\n"
    "<b>Для общения ботов в группе:</b> в @BotFather включи каждому "
    "<i>Bot-to-Bot Communication Mode</i>, выключи <i>Group Privacy</i>, "
    "сделай обоих админами."
)

USERBOT_HELP = (
    "🔐 <b>Вход в аккаунт (userbot)</b>\n\n"
    "Бот будет отвечать на входящие сообщения <b>от твоего имени</b> "
    "по указаниям, которые ты задашь.\n\n"
    "1. Нажми /login\n"
    "2. Введи номер в международном формате: <code>+79123456789</code>\n"
    "3. Введи код из Telegram\n"
    "4. Если включена 2FA — введи пароль\n\n"
    "После входа настрой:\n"
    "/userbot_prompt — что и как отвечать\n"
    "/userbot_mode — кому отвечать\n"
    "/userbot_allow / /userbot_deny — списки\n\n"
    "⚠️ Сессия хранится в базе. /logout удаляет её."
)


def kb(*rows):
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=t, callback_data=d) for t, d in row] for row in rows])


BACK_KB = kb([("◀️ В меню", "menu:back")])
CANCEL_KB = kb([("✖️ Отмена", "menu:back")])
ANSWER_KB = kb([("🔁 Ещё раз", "regen"), ("🧹 Новый диалог", "clear")])


def main_menu_kb():
    rows = [[("💬 Новый диалог", "clear"), ("🎨 Картинка", "menu:image")],
            [("🎭 Роль", "menu:role"), ("🌍 Язык", "menu:lang")],
            [("🎯 Мой промт", "menu:prompt"), ("👤 Профиль", "menu:profile")],
            [("🎮 Язык дня", "menu:game"), ("🆕 Создать зеркало", "menu:new_mirror")],
            [("📋 Мои зеркала", "menu:my_mirrors"), ("🔐 Userbot", "menu:userbot")],
            [("❓ Помощь", "menu:help")]]
    if len(CHAT_MODELS_POOL) > 1:
        rows[-1].append(("🧠 Модель", "menu:model"))
    return kb(*rows)


def langs_kb():
    rows = [[(label, f"lang:{code}") for label, code in LANGUAGES[i:i + 2]]
            for i in range(0, len(LANGUAGES), 2)]
    rows.append([("🌍 Другой язык / Other", "lang:custom")])
    rows.append([("◀️ В меню", "menu:back")])
    return kb(*rows)


def sub_kb():
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="📢 Подписаться", url=CHANNEL_URL)],
        [InlineKeyboardButton(text="✅ Проверить подписку", callback_data="check_sub")]])


# ───────────────────────── МЕЛКИЕ ПОМОЩНИКИ ─────────────────────────

def is_group(m):
    return m.chat.type in ("group", "supergroup")


def is_bot_sender(m):
    return bool(m.from_user and m.from_user.is_bot and not getattr(m, "sender_chat", None))


def thread_id(m):
    return m.message_thread_id if getattr(m, "is_topic_message", False) else None


def hkey(m):
    return (m.bot.id, m.chat.id, thread_id(m))


async def say(m, text, **kwargs):
    return await (m.reply if is_group(m) else m.answer)(text, **kwargs)


async def send_file(m, data, name, **kwargs):
    send = m.reply_document if is_group(m) else m.answer_document
    return await send(BufferedInputFile(data, filename=name), **kwargs)


async def safe_delete(m):
    with contextlib.suppress(Exception):
        await m.delete()


async def edit(c, text, markup=None, parse_mode="HTML"):
    try:
        await c.message.edit_text(text, reply_markup=markup, parse_mode=parse_mode)
    except (TelegramBadRequest, AttributeError) as e:
        if "not modified" not in str(e):
            await c.message.answer(text, reply_markup=markup, parse_mode=parse_mode)


@contextlib.asynccontextmanager
async def busy(m, label="🤔 Думаю...", action="typing"):
    status = None if is_group(m) else await m.answer(label)
    try:
        async with ChatActionSender(bot=m.bot, chat_id=m.chat.id,
                                    message_thread_id=thread_id(m), action=action):
            yield
    finally:
        if status:
            await safe_delete(status)


def has_quota(uid):
    if DAILY_LIMIT <= 0 or uid in admins:
        return True
    day, count = store["usage"].get(str(uid), ["", 0])
    return day != dt.date.today().isoformat() or count < DAILY_LIMIT


def consume(uid):
    if DAILY_LIMIT > 0 and uid not in admins:
        today = dt.date.today().isoformat()
        day, count = store["usage"].get(str(uid), [today, 0])
        if day != today:
            count = 0
        if count >= DAILY_LIMIT:
            return False
        put("usage", uid, [today, count + 1])
    put("stats", "requests", store["stats"].get("requests", 0) + 1)
    return True


async def limit_reached(m, user):
    if not user.is_bot:
        await say(m, f"⏳ Дневной лимит ({DAILY_LIMIT} запросов) исчерпан. Приходи завтра!")


def get_lang(user):
    saved = store["langs"].get(str(user.id))
    return saved or (getattr(user, "language_code", None) or "ru")[:2]


def system_prompt(m, user):
    custom = (store["gprompts"].get(str(m.chat.id)) if is_group(m)
              else store["uprompts"].get(str(user.id)))
    code = get_lang(user)
    lang = LANG_NAMES.get(code, code)
    base = custom.replace("{lang}", lang) if custom else "Ты универсальный ассистент."
    role = ROLES.get(store["roles"].get(str(user.id)), ("", ""))[1]
    today = dt.date.today().isoformat()
    return "\n".join(x for x in (
        base, role, f"Отвечай на языке: {lang}, если пользователь не просит иначе.",
        f"Сегодня {today}.") if x)


def model_of(uid):
    return CHAT_MODEL_PRIMARY


async def is_subscribed(uid, fresh=False):
    if not REQUIRE_SUB or not CHANNEL_ID or uid in admins:
        return True
    if not fresh and sub_cache.get(uid, 0) > time.time():
        return True
    try:
        member = await bots[MAIN_ID].get_chat_member(CHANNEL_ID, uid)
    except Exception as e:
        log.warning("Проверка подписки: %s", e)
        return False
    ok = member.status in ("member", "administrator", "creator") or (
        member.status == "restricted" and getattr(member, "is_member", False))
    if ok:
        sub_cache[uid] = time.time() + 300
    return ok


SUB_TEXT = f"❗ Подпишись на канал:\n{CHANNEL_URL}\n\nПотом нажми «Проверить подписку»."


# ───────────────────────── РАСПОЗНАВАНИЕ ЗАПРОСОВ ─────────────────────────

IMAGE_RE = re.compile(
    r"^\W*(?:(?:пожалуйста|плиз|а|ну|можешь|please|can you)[,\s]+)*"
    r"(?:нарисуй(?:те)?|нарисовать|draw|paint|"
    r"(?:с?генерируй(?:те)?|создай(?:те)?|сделай(?:те)?|generate|create|make)\s+"
    r"(?:мне\s+)?(?:an?\s+)?(?:картин\w*|изображени\w*|фото\w*|арт\b|рисун\w*|"
    r"аватар\w*|логотип\w*|image|picture|photo|logo|avatar))\b", re.I)

EDIT_RE = re.compile(
    r"\b(добав[ьи]|добавить|пририсуй|пририсовать|дорис\w*|"
    r"измени|изменить|замени|заменить|убери|убрать|удали|удалить|"
    r"поменяй|поменять|отредакт\w*|редактир\w*|"
    r"вставь|вставить|наложи|наложить|нарисуй|нарисовать|"
    r"edit|add\s+to|remove\s+from|replace|change|insert|draw)\b", re.I)

EXT_MAP = {"python": "py", "javascript": "js", "typescript": "ts", "markdown": "md",
           "bash": "sh", "ruby": "rb", "htm": "html", "c++": "cpp", "golang": "go",
           "rust": "rs", "kotlin": "kt", "word": "docx", "excel": "xlsx", "yml": "yaml"}
_DOC = r"pdf|docx|xlsx|word|excel"
_ALL = (_DOC + r"|html|htm|txt|py|python|js|javascript|ts|typescript|json|md|markdown|css|xml|"
        r"yaml|yml|sql|sh|bash|csv|php|rb|ruby|java|cpp|go|golang|rs|rust|swift|kt|kotlin|vue|jsx|tsx")
FORMAT_RES = [re.compile(p, re.I) for p in (
    rf"\b(?:в|во|as|in)\s+\.?({_ALL})\b",
    rf"\b(?:в\s+формате|as\s+an?)\s+\.?({_ALL})\b",
    rf"\bфайл(?:ом|е)?\s+\.?({_ALL})\b",
    rf"(?:^|\s)\.?({_ALL})[\s-]+(?:файл\w*|file)\b",
    rf"\b(?:пришли|скинь|отправь|сделай|создай|дай|send|make)\s+(?:мне\s+|me\s+)?({_DOC})\b",
)]
FILE_RE = re.compile(
    r"\b(файлом|в\s+файле|в\s+виде\s+файла|прикрепи\s+файл|as\s+a\s+file|"
    r"(?:пришли|скинь|отправь)\s+(?:мне\s+)?файл)\b", re.I)

INVITE_RE = re.compile(r"(?:https?://)?t\.me/(?:\+|joinchat/)([A-Za-z0-9_-]+)")


def detect_format(text):
    for rx in FORMAT_RES:
        found = rx.search(text or "")
        if found:
            ext = found.group(1).lower()
            return EXT_MAP.get(ext, ext)
    return None


def is_image_request(text):
    return bool(IMAGE_RE.search(text or ""))


def is_edit_request(text):
    return bool(EDIT_RE.search(text or ""))


def should_respond(m):
    if not is_group(m):
        return True
    me, chat = m.bot.id, m.chat.id
    text = (m.text or m.caption or "").lower()
    from_bot = is_bot_sender(m)
    if from_bot:
        if m.from_user.id == me or m.from_user.id not in bots:
            return False
        if text.startswith(("❌", "⚠️", "⏳", "🎨", "📄", "🎧", "👋", "🎥")):
            return False
    mentioned = {bid for bid, name in usernames.items()
                 if re.search(rf"@{re.escape(name.lower())}\b", text)}
    reply = m.reply_to_message
    replied = reply.from_user.id if reply and reply.from_user else None
    if mentioned:
        chosen = me in mentioned
    elif replied in bots:
        chosen = replied == me
    elif store["modes"].get(str(chat)) == "mention":
        chosen = False
    else:
        candidates = sorted(group_bots.get(chat, set()) | {me})
        if from_bot:
            candidates = [b for b in candidates if b != m.from_user.id]
        seed = f"{chat}:{m.from_user.id if m.from_user else 0}:{int(m.date.timestamp())}:{text}"
        chosen = candidates[zlib.crc32(seed.encode()) % len(candidates)] == me
    chain = chains.setdefault(chat, [None, 0])
    if not from_bot:
        signature = (int(m.date.timestamp()), m.from_user.id if m.from_user else 0, text)
        if chain[0] != signature:
            chain[:] = [signature, 0]
        return chosen
    if not chosen or chain[1] >= MAX_BOT_DEPTH:
        return False
    chain[1] += 1
    return True


def strip_mention(m, text):
    name = usernames.get(m.bot.id)
    return re.sub(rf"@{re.escape(name)}\b", "", text, flags=re.I).strip() if name else text


# ───────────────────────── API НЕЙРОСЕТИ ─────────────────────────

class ApiError(Exception):
    pass


async def api_request(path, *, payload=None, form=None, timeout=180, retries=1,
                      method="POST", rotate_ua=True, base=None, key=None, extra_headers=None):
    base = base or OPENROUTER_BASE
    key = key or OPENROUTER_API_KEY
    for attempt in range(retries + 1):
        headers = {
            "Authorization": f"Bearer {key}",
            "Accept": "application/json",
        }
        if extra_headers:
            headers.update(extra_headers)
        if rotate_ua:
            headers["User-Agent"] = pick_ua()
        try:
            async with http.request(method, f"{base}{path}", headers=headers,
                                    json=payload, data=form,
                                    timeout=ClientTimeout(total=timeout)) as r:
                status, body = r.status, await r.text()
        except asyncio.TimeoutError:
            if attempt < retries:
                await asyncio.sleep(2)
                continue
            raise ApiError("Сервер ИИ не ответил вовремя.")
        except ClientError as e:
            log.warning("API: %s", e)
            if attempt < retries:
                await asyncio.sleep(2 * (attempt + 1))
                continue
            raise ApiError("Нет связи с сервером ИИ.")
        if status in (429, 502, 503) and attempt < retries:
            await asyncio.sleep(3 * (attempt + 1))
            continue
        try:
            result = json.loads(body)
        except ValueError:
            raise ApiError(f"Сервер ИИ вернул ошибку HTTP {status}.")
        error = result.get("error") if isinstance(result, dict) else None
        if status >= 400 or error:
            message = error.get("message") if isinstance(error, dict) else error
            message = re.sub(r"sk-[\w*-]+", "sk-***", str(message or f"HTTP {status}"))
            raise ApiError(message[:400])
        return result


async def try_models(models, call_fn, *, max_attempts=20):
    last_err = None
    tried = 0
    for model in models:
        if tried >= max_attempts:
            break
        tried += 1
        try:
            result = await call_fn(model)
            if tried > 1:
                log.info("Модель %s сработала после %d попыток", model, tried)
            return result, model
        except ApiError as e:
            log.warning("Модель %s не подошла: %s", model, e)
            last_err = e
            await asyncio.sleep(0.4)
    raise last_err or ApiError("Все модели недоступны")


OPENROUTER_HEADERS = {
    "HTTP-Referer": OPENROUTER_SITE_URL,
    "X-Title": OPENROUTER_SITE_NAME,
}


async def _call_chat_once(model, system, messages):
    payload = {"model": model,
               "messages": [{"role": "system", "content": system}] + messages,
               "temperature": 0.7, "max_tokens": 4096}
    kwargs = dict(base=OPENROUTER_BASE, key=OPENROUTER_API_KEY, extra_headers=OPENROUTER_HEADERS)
    try:
        result = await api_request("/chat/completions", payload=payload, timeout=90, retries=1, **kwargs)
    except ApiError as e:
        if not any(w in str(e) for w in ("temperature", "max_tokens")):
            raise
        payload.pop("temperature", None)
        payload.pop("max_tokens", None)
        result = await api_request("/chat/completions", payload=payload, timeout=90, retries=1, **kwargs)
    try:
        reply = result["choices"][0]["message"]["content"]
    except (KeyError, IndexError, TypeError):
        raise ApiError("Непонятный ответ от сервера ИИ.")
    if not reply:
        raise ApiError("Модель вернула пустой ответ.")
    return reply


async def call_ai_pool(system, messages):
    return await try_models(CHAT_MODELS_POOL,
                            lambda mdl: _call_chat_once(mdl, system, messages))


# ─── GigaChat через provod.ai (опционально) ───
async def call_gigachat_image(prompt: str) -> bytes:
    if not PROVOD_API_KEY:
        raise ApiError("PROVOD_API_KEY не задан")
    payload = {
        "model": "gigachat-2-max",
        "messages": [
            {"role": "system", "content": "Ты — художник. Рисуй по описанию."},
            {"role": "user", "content": f"Нарисуй: {prompt}"},
        ],
        "function_call": "auto",
    }
    result = await api_request(
        "/chat/completions",
        payload=payload,
        timeout=180,
        retries=1,
        base=PROVOD_BASE_URL,
        key=PROVOD_API_KEY,
        rotate_ua=False,
    )
    content = result["choices"][0]["message"]["content"]
    m = re.search(r'<img\s+src="([^"]+)"', content)
    if m:
        file_id = m.group(1)
    else:
        file_id = content.strip().split()[-1] if content.strip() else None
        if not file_id:
            raise ApiError("GigaChat не вернул file_id изображения")
    file_url = f"{PROVOD_BASE_URL}/files/{file_id}/content"
    async with http.get(
        file_url,
        headers={"Authorization": f"Bearer {PROVOD_API_KEY}"},
        timeout=ClientTimeout(total=120),
    ) as r:
        if r.status != 200:
            raise ApiError(f"GigaChat: не удалось скачать файл {file_id} (HTTP {r.status})")
        return await r.read()


async def extract_image_bytes(result):
    item = (result.get("data") or [result])[0]
    if item.get("b64_json"):
        return base64.b64decode(item["b64_json"])
    url = item.get("url")
    if not url:
        raise ApiError("Сервер не вернул картинку.")
    if url.startswith("data:"):
        return base64.b64decode(url.split(",", 1)[1])
    try:
        async with http.get(url, timeout=ClientTimeout(total=120),
                            headers={"User-Agent": pick_ua()}) as r:
            r.raise_for_status()
            return await r.read()
    except (ClientError, asyncio.TimeoutError):
        raise ApiError("Картинка создана, но не скачалась.")


# ─── OpenRouter: генерация картинки через /chat/completions + modalities=["image"] ───
async def call_openrouter_image(model: str, prompt: str) -> bytes:
    payload = {
        "model": model,
        "messages": [{"role": "user", "content": prompt[:4000]}],
        "modalities": ["image"],
    }
    result = await api_request(
        "/chat/completions",
        payload=payload,
        timeout=300,
        retries=0,
        base=OPENROUTER_BASE,
        key=OPENROUTER_API_KEY,
        extra_headers=OPENROUTER_HEADERS,
        rotate_ua=False,
    )
    message = result["choices"][0]["message"]
    images = message.get("images") or []
    if not images:
        content = message.get("content")
        if isinstance(content, list):
            for part in content:
                if part.get("type") == "image_url":
                    images.append({"image_url": part["image_url"]})
    if not images:
        raise ApiError("OpenRouter не вернул изображение.")
    url = images[0]["image_url"]["url"]
    if url.startswith("data:"):
        return base64.b64decode(url.split(",", 1)[1])
    async with http.get(url, timeout=ClientTimeout(total=120),
                        headers={"User-Agent": pick_ua()}) as r:
        r.raise_for_status()
        return await r.read()


async def call_image_pool(prompt):
    async def _call(model):
        if model.startswith("gigachat"):
            if not PROVOD_API_KEY:
                raise ApiError("GigaChat пропущен (нет PROVOD_API_KEY)")
            return await call_gigachat_image(prompt)
        return await call_openrouter_image(model, prompt)
    return await try_models(IMAGE_MODELS_POOL, _call)


async def call_image_edit_pool(image_data, prompt):
    async def _call(model):
        payload = {
            "model": model,
            "messages": [{"role": "user", "content": [
                {"type": "text", "text": prompt[:4000]},
                {"type": "image_url", "image_url": {
                    "url": f"data:image/png;base64,{base64.b64encode(image_data).decode()}"}}
            ]}],
            "modalities": ["image"],
        }
        result = await api_request(
            "/chat/completions",
            payload=payload,
            timeout=300,
            retries=0,
            base=OPENROUTER_BASE,
            key=OPENROUTER_API_KEY,
            extra_headers=OPENROUTER_HEADERS,
            rotate_ua=False,
        )
        message = result["choices"][0]["message"]
        images = message.get("images") or []
        if not images:
            raise ApiError("OpenRouter не вернул изображение при редактировании.")
        url = images[0]["image_url"]["url"]
        if url.startswith("data:"):
            return base64.b64decode(url.split(",", 1)[1])
        async with http.get(url, timeout=ClientTimeout(total=120),
                            headers={"User-Agent": pick_ua()}) as r:
            r.raise_for_status()
            return await r.read()
    return await try_models(IMAGE_EDIT_MODELS_POOL, _call)


# ─── Транскрибация аудио: OpenRouter STT ───
async def transcribe_pool(data, filename, mime):
    async def _call(model):
        form = FormData()
        form.add_field("file", data, filename=filename, content_type=mime)
        form.add_field("model", model)
        result = await api_request(
            "/audio/transcriptions",
            form=form,
            timeout=90,
            retries=0,
            base=OPENROUTER_BASE,
            key=OPENROUTER_API_KEY,
            extra_headers=OPENROUTER_HEADERS,
            rotate_ua=False,
        )
        text = (result.get("text") or "").strip()
        if not text:
            raise ApiError("Не расслышал речь.")
        return text
    text, _ = await try_models(TRANSCRIBE_MODELS_POOL, _call)
    return text


# ───────────────────────── ФАЙЛЫ ─────────────────────────

FENCE_RE = re.compile(r"```([\w+#.-]*)[ \t]*\n(.*?)```", re.S)
TEXT_EXTS = (".txt", ".md", ".json", ".csv", ".log", ".py", ".js", ".ts", ".html", ".css",
             ".xml", ".yml", ".yaml", ".ini", ".cfg", ".sh", ".sql", ".jsx", ".tsx", ".vue",
             ".java", ".c", ".cpp", ".h", ".cs", ".go", ".rs", ".php", ".rb", ".kt", ".swift", ".toml")


def parse_pdf(data):
    from pypdf import PdfReader
    return "\n".join((p.extract_text() or "") for p in PdfReader(io.BytesIO(data)).pages)


def parse_docx(data):
    from docx import Document
    doc = Document(io.BytesIO(data))
    lines = [p.text for p in doc.paragraphs]
    for table in doc.tables:
        lines += [" | ".join(c.text for c in row.cells) for row in table.rows]
    return "\n".join(lines)


def parse_xlsx(data):
    from openpyxl import load_workbook
    out, size = [], 0
    for ws in load_workbook(io.BytesIO(data), read_only=True, data_only=True).worksheets:
        out.append(f"=== Лист: {ws.title} ===")
        for row in ws.iter_rows(values_only=True):
            line = " | ".join("" if c is None else str(c) for c in row)
            out.append(line)
            size += len(line)
            if size > 20000:
                return "\n".join(out)
    return "\n".join(out)


def parse_pptx(data):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        slides = sorted((n for n in z.namelist() if re.match(r"ppt/slides/slide\d+\.xml$", n)),
                        key=lambda n: int(re.findall(r"\d+", n)[-1]))
        out = []
        for i, name in enumerate(slides[:100], 1):
            if z.getinfo(name).file_size > 2_000_000:
                continue
            texts = re.findall(r"<a:t>(.*?)</a:t>", z.read(name).decode("utf-8", "ignore"), re.S)
            out.append(f"=== Слайд {i} ===\n" + html.unescape("\n".join(texts)))
    return "\n".join(out)


def parse_zip(data):
    out = []
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        for info in [i for i in z.infolist() if not i.is_dir()][:50]:
            name = info.filename
            if info.file_size > 1_000_000:
                out.append(f"=== {name} (слишком большой) ===")
                continue
            try:
                content = z.read(info)
            except Exception:
                out.append(f"=== {name} (не читается) ===")
                continue
            if name.lower().endswith(TEXT_EXTS) or b"\x00" not in content[:1000]:
                out.append(f"=== {name} ===\n{content.decode('utf-8', 'ignore')[:5000]}")
            else:
                out.append(f"=== {name} (бинарный) ===")
    return "\n".join(out)


def extract_document(data, name, mime):
    low = name.lower()
    for ext, marker, parser in ((".pdf", "application/pdf", parse_pdf),
                                (".docx", "wordprocessingml", parse_docx),
                                (".xlsx", "spreadsheetml", parse_xlsx),
                                (".pptx", "presentationml", parse_pptx),
                                (".zip", "application/zip", parse_zip)):
        if low.endswith(ext) or marker in mime:
            return parser(data)
    if mime.startswith("text/") or low.endswith(TEXT_EXTS) or b"\x00" not in data[:2000]:
        return data.decode("utf-8", "ignore")
    return None


def clean_xml(text):
    return re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f]", "", text)


def make_pdf(text):
    from reportlab.lib.pagesizes import A4
    from reportlab.lib.utils import simpleSplit
    from reportlab.pdfbase import pdfmetrics
    from reportlab.pdfbase.ttfonts import TTFont
    from reportlab.pdfgen import canvas
    paths = (os.path.join(os.path.dirname(os.path.abspath(__file__)), "DejaVuSans.ttf"),
             "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf")
    font_path = next((p for p in paths if os.path.exists(p)), None)
    if not font_path:
        raise FileNotFoundError("DejaVuSans.ttf")
    pdfmetrics.registerFont(TTFont("DejaVu", font_path))
    buf = io.BytesIO()
    page = canvas.Canvas(buf, pagesize=A4)
    width, height = A4
    page.setFont("DejaVu", 11)
    y = height - 50
    for raw in clean_xml(text).replace("\t", "    ").split("\n"):
        for line in simpleSplit(raw, "DejaVu", 11, width - 80) or [""]:
            if y < 50:
                page.showPage()
                page.setFont("DejaVu", 11)
                y = height - 50
            page.drawString(40, y, line)
            y -= 15
    page.save()
    return buf.getvalue()


def make_docx(text):
    from docx import Document
    doc = Document()
    in_code = False
    for line in clean_xml(text).split("\n"):
        if line.startswith("```"):
            in_code = not in_code
            continue
        heading = None if in_code else re.match(r"(#{1,4})\s+(.*)", line)
        bullet = None if in_code else re.match(r"\s*[-*•]\s+(.*)", line)
        if heading:
            doc.add_heading(heading.group(2).replace("**", ""), level=len(heading.group(1)))
            continue
        paragraph = doc.add_paragraph(style="List Bullet" if bullet else None)
        if bullet:
            line = bullet.group(1)
        if in_code:
            paragraph.add_run(line).font.name = "Courier New"
            continue
        for i, part in enumerate(line.split("**")):
            paragraph.add_run(part).bold = bool(i % 2)
    buf = io.BytesIO()
    doc.save(buf)
    return buf.getvalue()


def make_xlsx(text):
    from openpyxl import Workbook
    from openpyxl.styles import Font
    text = clean_xml(text)
    blocks = FENCE_RE.findall(text)
    if blocks:
        text = max((code for _, code in blocks), key=len)
    lines = [l for l in text.strip().split("\n") if l.strip()]
    table = [l for l in lines if l.strip().startswith("|")]
    if table:
        rows = [[c.strip().replace("**", "") for c in l.strip().strip("|").split("|")]
                for l in table if not re.match(r"^[\s|:-]+$", l)]
    else:
        sep = max(";,\t", key=lambda s: lines[0].count(s)) if lines else ","
        is_csv = len(lines) > 1 and lines[0].count(sep) > 0 and lines[1].count(sep) > 0
        rows = list(csv.reader(lines, delimiter=sep)) if is_csv else [[l] for l in lines]
    wb = Workbook()
    ws = wb.active
    for r, row in enumerate(rows, 1):
        for col, value in enumerate(row, 1):
            value = value.strip()
            number = re.fullmatch(r"-?(0|[1-9]\d{0,14})([.]\d+)?", value)
            cell = ws.cell(row=r, column=col)
            cell.value = float(value) if number and "." in value else int(value) if number else value[:32000]
            if isinstance(cell.value, str):
                cell.data_type = "s"
            if r == 1 and len(rows) > 1:
                cell.font = Font(bold=True)
    for column in ws.columns:
        longest = max(len(str(c.value or "")) for c in column)
        ws.column_dimensions[column[0].column_letter].width = min(60, longest + 2)
    buf = io.BytesIO()
    wb.save(buf)
    return buf.getvalue()


def extract_code(text, ext):
    blocks = FENCE_RE.findall(text)
    if not blocks or ext in ("txt", "md"):
        return text
    same = [code for lang, code in blocks if EXT_MAP.get(lang.lower(), lang.lower()) == ext]
    return max(same or [code for _, code in blocks], key=len)


def build_file(text, ext):
    if ext == "pdf":
        try:
            return make_pdf(text), "response.pdf"
        except Exception as e:
            log.warning("PDF не создан (%s), отдаю DOCX", e)
            ext = "docx"
    if ext == "docx":
        return make_docx(text), "response.docx"
    if ext == "xlsx":
        return make_xlsx(text), "response.xlsx"
    content = extract_code(text, ext)
    if ext == "html" and not re.search(r"<(!doctype|html|body|div)", content, re.I):
        content = ("<!DOCTYPE html>\n<html><head><meta charset='utf-8'></head>"
                   f"<body><pre>{html.escape(content)}</pre></body></html>")
    return content.encode("utf-8"), f"response.{ext}"


# ───────────────────────── ОТПРАВКА ОТВЕТА ─────────────────────────

def md_to_html(text):
    saved = []

    def stash(value):
        saved.append(value)
        return f"\x00{len(saved) - 1}\x00"

    text = text.replace("\x00", "")
    text = FENCE_RE.sub(lambda x: stash(f"<pre>{html.escape(x[2].rstrip())}</pre>"), text)
    text = re.sub(r"`([^`\n]+)`", lambda x: stash(f"<code>{html.escape(x[1])}</code>"), text)
    text = html.escape(text, quote=False)
    text = re.sub(r"(?m)^#{1,6}\s+(.+)$", r"<b>\1</b>", text)
    text = re.sub(r"\*\*([^\n]+?)\*\*", r"<b>\1</b>", text)
    return re.sub(r"\x00(\d+)\x00", lambda x: saved[int(x[1])], text)


def split_text(text, limit=3500):
    parts = []
    while len(text) > limit:
        cut = text.rfind("\n", limit // 2, limit)
        if cut == -1:
            cut = text.rfind(" ", limit // 2, limit)
        if cut == -1:
            cut = limit
        head, text = text[:cut], text[cut:].lstrip("\n")
        fences = re.findall(r"```([\w+#.-]*)", head)
        if len(fences) % 2:
            head += "\n```"
            text = f"```{fences[-1]}\n{text}"
        parts.append(head)
    parts.append(text)
    return [p for p in parts if p.strip()]


async def send_reply(m, text, ask_text="", buttons=False, prefix=""):
    if prefix and prefix.lower() not in text[:80].lower():
        text = f"{prefix}\n\n{text}"
    markup = ANSWER_KB if buttons else None
    ext = detect_format(ask_text)
    if ext or FILE_RE.search(ask_text):
        ext = ext or ("py" if "```python" in text else "txt")
        data, name = await asyncio.to_thread(build_file, text, ext)
        await send_file(m, data, name, caption="📄 Готово", reply_markup=markup)
        return
    if len(text) > 14000:
        await send_file(m, text.encode(), "response.md",
                        caption="📄 Длинный ответ", reply_markup=markup)
        return
    big = []

    def take_big(match):
        if len(match[2]) <= 3000:
            return match[0]
        lang = match[1].lower()
        ext = EXT_MAP.get(lang, lang if re.fullmatch(r"\w{1,8}", lang) else "txt")
        name = f"code_{len(big) + 1}.{ext}"
        big.append((name, match[2]))
        return f"(код в файле {name})"

    parts = split_text(FENCE_RE.sub(take_big, text))
    for i, part in enumerate(parts):
        last = markup if i == len(parts) - 1 and not big else None
        try:
            await say(m, md_to_html(part), parse_mode="HTML", reply_markup=last)
        except TelegramBadRequest:
            await say(m, part[:4096], reply_markup=last)
    for i, (name, code) in enumerate(big):
        await send_file(m, code.encode(), name,
                        reply_markup=markup if i == len(big) - 1 else None)


def trim(history):
    history = history[-20:]
    while len(history) > 2 and sum(len(str(h["content"])) for h in history) > 40000:
        history.pop(0)
    while history and history[0]["role"] != "user":
        history.pop(0)
    return history


def without_images(content):
    if isinstance(content, str):
        return content
    return " ".join(p["text"] if p["type"] == "text" else "[изображение]" for p in content)


async def ask_ai(m, user, content, ask_text="", remember=True, redo=False, prefix=""):
    key = hkey(m)
    if pending.get(key, 0) >= 3:
        await say(m, "⏳ Подожди, я ещё отвечаю на прошлые сообщения.")
        return
    if not consume(user.id):
        await limit_reached(m, user)
        return
    pending[key] = pending.get(key, 0) + 1
    try:
        async with locks.setdefault(key, asyncio.Lock()):
            history = histories.get(key, []) if remember else []
            if redo:
                history = history[:-2]
            system = system_prompt(m, user)
            ext = detect_format(ask_text)
            if ext:
                system += (f"\nОтвет будет сохранён в файл .{ext}: выдай только содержимое файла, "
                           "без вступлений.")
            async with busy(m):
                try:
                    reply, used_model = await call_ai_pool(
                        system, history + [{"role": "user", "content": content}])
                except ApiError as e:
                    await say(m, f"❌ Ошибка ИИ: {e}")
                    return
            if remember:
                histories[key] = trim(history + [
                    {"role": "user", "content": without_images(content)},
                    {"role": "assistant", "content": reply}])
                last_request[key] = (content, ask_text)
            await send_reply(m, reply, ask_text,
                             buttons=remember and not is_group(m), prefix=prefix)
    finally:
        pending[key] -= 1


async def make_image(m, user, prompt, edit_source=None):
    if not consume(user.id):
        await limit_reached(m, user)
        return
    try:
        async with busy(m, "🎨 Рисую...", "upload_photo"):
            if edit_source is not None:
                data, used_model = await call_image_edit_pool(edit_source, prompt)
            else:
                data, used_model = await call_image_pool(prompt[:4000])
    except ApiError as e:
        await say(m, f"❌ Генерация: {e}")
        return
    file = BufferedInputFile(data, filename="image.png")
    cap = f"🎨 {prompt[:200]}"
    await (m.reply_photo if is_group(m) else m.answer_photo)(file, caption=cap)


async def download(m, obj, limit=MAX_FILE):
    if (obj.file_size or 0) > limit:
        await say(m, f"❌ Файл больше {limit // 1024 // 1024} МБ.")
        return None
    return (await m.bot.download(obj)).read()


def image_part(data, mime="image/jpeg"):
    return {"type": "image_url",
            "image_url": {"url": f"data:{mime};base64,{base64.b64encode(data).decode()}"}}


async def with_reply_context(m, text):
    reply = m.reply_to_message
    if not reply:
        return text
    quoted = reply.text or reply.caption
    if quoted:
        text = f"Сообщение, на которое отвечают:\n«{quoted[:3000]}»\n\n{text}"
    if reply.photo:
        data = await download(m, reply.photo[-1])
        if data:
            return [{"type": "text", "text": text}, image_part(data)]
    return text


def extract_other_mentions(text, bot_username):
    if not text:
        return []
    found = re.findall(r"@(\w+)", text)
    b = (bot_username or "").lower()
    return [u for u in found if u.lower() != b]


async def process_text(m, text):
    other = extract_other_mentions(text, usernames.get(m.bot.id))
    prefix = " ".join(f"@{u}" for u in other[:2]) if other else ""
    reply = m.reply_to_message
    if reply and reply.photo and is_edit_request(text):
        raw = await download(m, reply.photo[-1])
        if raw:
            await make_image(m, m.from_user, text, edit_source=raw)
            return
    if is_image_request(text):
        await make_image(m, m.from_user, text)
    else:
        await ask_ai(m, m.from_user, await with_reply_context(m, text), text, prefix=prefix)


# ───────────────────────── USERBOT (ВХОД ПО НОМЕРУ) ─────────────────────────

def ub_get(uid, field, default=None):
    section = {"session": "userbot_sessions", "prompt": "userbot_prompts",
               "mode": "userbot_modes", "allowed": "userbot_allowed",
               "denied": "userbot_denied"}[field]
    return store[section].get(str(uid), default)


def ub_set(uid, field, value):
    section = {"session": "userbot_sessions", "prompt": "userbot_prompts",
               "mode": "userbot_modes", "allowed": "userbot_allowed",
               "denied": "userbot_denied"}[field]
    put(section, uid, value)


def ub_mode(uid):
    return ub_get(uid, "mode", "all")


def ub_allowed(uid):
    return set(ub_get(uid, "allowed", []))


def ub_denied(uid):
    return set(ub_get(uid, "denied", []))


def ub_can_reply(uid, username):
    mode = ub_mode(uid)
    if mode == "none":
        return False
    uname = (username or "").lower().lstrip("@")
    if uname in ub_denied(uid):
        return False
    if mode == "only":
        return uname in ub_allowed(uid)
    return True


async def setup_userbot_handlers(uid, client):
    @client.on(events.NewMessage(incoming=True))
    async def handler(event):
        if event.out:
            return
        sender = await event.get_sender()
        if not sender or getattr(sender, "bot", False):
            return
        if event.is_group or event.is_channel:
            return
        username = getattr(sender, "username", "") or ""
        if not ub_can_reply(uid, username):
            return
        text = (event.raw_text or "").strip()
        if not text:
            return
        prompt = ub_get(uid, "prompt") or (
            "Ты вежливый и полезный ассистент. Отвечай кратко и по делу от первого лица.")
        key = ("userbot", uid, event.chat_id)
        history = histories.get(key, [])
        try:
            reply, _ = await call_ai_pool(prompt, history[-10:] + [
                {"role": "user", "content": text}])
        except ApiError as e:
            log.warning("Userbot AI error: %s", e)
            return
        histories[key] = trim(history + [
            {"role": "user", "content": text},
            {"role": "assistant", "content": reply},
        ])
        try:
            await event.reply(reply[:4000])
        except Exception as e:
            log.warning("Userbot reply error: %s", e)


async def restore_userbots():
    if not TELEGRAM_API_ID or not TELEGRAM_API_HASH:
        log.warning("TELEGRAM_API_ID/HASH не заданы — userbot-вход отключён")
        return
    for uid_str, session_str in list(store["userbot_sessions"].items()):
        if not session_str:
            continue
        uid = int(uid_str)
        try:
            client = TelegramClient(StringSession(session_str), TELEGRAM_API_ID, TELEGRAM_API_HASH)
            await client.connect()
            if not await client.is_user_authorized():
                log.warning("Сессия userbot %s не авторизована, удаляю", uid)
                ub_set(uid, "session", None)
                await client.disconnect()
                continue
            userbot_clients[uid] = client
            await setup_userbot_handlers(uid, client)
            log.info("Userbot для %s восстановлен", uid)
        except Exception as e:
            log.warning("Userbot %s не восстановлен: %s", uid, e)


@router.message(Command("login"))
async def cmd_login(m: Message, state: FSMContext):
    if not await private_only(m):
        return
    if not TELEGRAM_API_ID or not TELEGRAM_API_HASH:
        await m.answer("❌ Userbot-вход не настроен: добавь TELEGRAM_API_ID и TELEGRAM_API_HASH.")
        return
    if m.from_user.id in userbot_clients:
        await m.answer("✅ Ты уже вошёл. /logout — выйти.")
        return
    await state.set_state(UserbotStates.waiting_phone)
    await m.answer(USERBOT_HELP, parse_mode="HTML", reply_markup=CANCEL_KB)


@router.message(UserbotStates.waiting_phone, F.text)
async def st_userbot_phone(m: Message, state: FSMContext):
    phone = re.sub(r"[^\d+]", "", m.text.strip())
    if not re.fullmatch(r"\+\d{7,15}", phone):
        await m.answer("❌ Неверный формат. Пример: <code>+79123456789</code>", parse_mode="HTML")
        return
    uid = m.from_user.id
    client = TelegramClient(StringSession(), TELEGRAM_API_ID, TELEGRAM_API_HASH)
    try:
        await client.connect()
        sent = await client.send_code_request(phone)
    except FloodWaitError as e:
        await client.disconnect()
        await m.answer(f"⏳ Слишком часто. Подожди {e.seconds} сек.")
        return
    except Exception as e:
        await client.disconnect()
        await m.answer(f"❌ Не удалось отправить код: {e}")
        return
    userbot_pending[uid] = {"client": client, "phone": phone, "hash": sent.phone_code_hash}
    await state.set_state(UserbotStates.waiting_code)
    await m.answer("📨 Код отправлен в Telegram. Введи его сюда.")


@router.message(UserbotStates.waiting_code, F.text)
async def st_userbot_code(m: Message, state: FSMContext):
    uid = m.from_user.id
    data = userbot_pending.get(uid)
    if not data:
        await state.clear()
        await m.answer("Сессия входа потеряна. Начни заново: /login")
        return
    code = re.sub(r"\D", "", m.text.strip())
    if not code:
        await m.answer("❌ Нужен код из цифр.")
        return
    client = data["client"]
    try:
        await client.sign_in(data["phone"], code=code, phone_code_hash=data["hash"])
    except SessionPasswordNeededError:
        await state.set_state(UserbotStates.waiting_2fa)
        await m.answer("🔐 Включена двухфакторная аутентификация. Введи пароль 2FA:")
        return
    except (PhoneCodeInvalidError, PhoneCodeExpiredError):
        await m.answer("❌ Код неверный или истёк. Попробуй /login заново.")
        await client.disconnect()
        userbot_pending.pop(uid, None)
        await state.clear()
        return
    except Exception as e:
        await m.answer(f"❌ Ошибка входа: {e}")
        await client.disconnect()
        userbot_pending.pop(uid, None)
        await state.clear()
        return
    session_str = client.session.save()
    ub_set(uid, "session", session_str)
    userbot_clients[uid] = client
    await setup_userbot_handlers(uid, client)
    userbot_pending.pop(uid, None)
    await store.flush()
    await state.clear()
    await m.answer("✅ Вход выполнен! Теперь бот будет отвечать от твоего имени.\n"
                   "Настрой указания: /userbot_prompt", reply_markup=BACK_KB)


@router.message(UserbotStates.waiting_2fa, F.text)
async def st_userbot_2fa(m: Message, state: FSMContext):
    uid = m.from_user.id
    data = userbot_pending.get(uid)
    if not data:
        await state.clear()
        await m.answer("Сессия входа потеряна. Начни заново: /login")
        return
    password = m.text.strip()
    client = data["client"]
    try:
        await client.sign_in(password=password)
    except PasswordHashInvalidError:
        await m.answer("❌ Неверный пароль 2FA. Попробуй ещё раз или /login заново.")
        return
    except Exception as e:
        await m.answer(f"❌ Ошибка 2FA: {e}")
        await client.disconnect()
        userbot_pending.pop(uid, None)
        await state.clear()
        return
    session_str = client.session.save()
    ub_set(uid, "session", session_str)
    userbot_clients[uid] = client
    await setup_userbot_handlers(uid, client)
    userbot_pending.pop(uid, None)
    await store.flush()
    await state.clear()
    await m.answer("✅ Вход выполнен (с 2FA)! Бот будет отвечать от твоего имени.\n"
                   "Настрой указания: /userbot_prompt", reply_markup=BACK_KB)


@router.message(Command("logout"))
async def cmd_logout(m: Message):
    if not await private_only(m):
        return
    uid = m.from_user.id
    client = userbot_clients.pop(uid, None)
    if client:
        with contextlib.suppress(Exception):
            await client.disconnect()
    ub_set(uid, "session", None)
    await store.flush()
    await m.answer("✅ Вышел. Бот больше не отвечает от твоего имени.")


@router.message(Command("userbot_prompt"))
async def cmd_userbot_prompt(m: Message, command: CommandObject, state: FSMContext):
    if not await private_only(m):
        return
    if m.from_user.id not in userbot_clients:
        await m.answer("Сначала войди: /login")
        return
    if command.args:
        ub_set(m.from_user.id, "prompt", command.args[:4000])
        await m.answer("✅ Указания для автоответов сохранены.")
    else:
        current = ub_get(m.from_user.id, "prompt") or "(не заданы)"
        await m.answer(f"📝 Текущие указания:\n{current[:3000]}\n\n"
                       "Напиши /userbot_prompt <текст> или пришли текст следующим сообщением.")
        await state.set_state(UserbotStates.waiting_userbot_prompt)


@router.message(UserbotStates.waiting_userbot_prompt, F.text)
async def st_userbot_prompt(m: Message, state: FSMContext):
    ub_set(m.from_user.id, "prompt", m.text.strip()[:4000])
    await state.clear()
    await m.answer("✅ Указания сохранены.", reply_markup=BACK_KB)


@router.message(Command("userbot_mode"))
async def cmd_userbot_mode(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    if m.from_user.id not in userbot_clients:
        await m.answer("Сначала войди: /login")
        return
    value = (command.args or "").strip().lower()
    if value in ("all", "only", "none"):
        ub_set(m.from_user.id, "mode", value)
        await m.answer(f"✅ Режим ответов: {value}")
    else:
        await m.answer("Режимы:\n"
                       "/userbot_mode all — всем (кроме запрещённых)\n"
                       "/userbot_mode only — только разрешённым\n"
                       "/userbot_mode none — никому")


@router.message(Command("userbot_allow"))
async def cmd_userbot_allow(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    if m.from_user.id not in userbot_clients:
        await m.answer("Сначала войди: /login")
        return
    uname = (command.args or "").strip().lstrip("@").lower()
    if not uname:
        await m.answer("Напиши: /userbot_allow @username")
        return
    allowed = ub_allowed(m.from_user.id); allowed.add(uname)
    ub_set(m.from_user.id, "allowed", list(allowed))
    await m.answer(f"✅ @{uname} добавлен в разрешённые.")


@router.message(Command("userbot_deny"))
async def cmd_userbot_deny(m: Message, command: CommandObject):
    if not await private_only(m):
        return
    if m.from_user.id not in userbot_clients:
        await m.answer("Сначала войди: /login")
        return
    uname = (command.args or "").strip().lstrip("@").lower()
    if not uname:
        await m.answer("Напиши: /userbot_deny @username")
        return
    denied = ub_denied(m.from_user.id); denied.add(uname)
    ub_set(m.from_user.id, "denied", list(denied))
    await m.answer(f"✅ @{uname} добавлен в запрещённые.")


# ───────────────────────── ФИЛЬТРЫ ДОСТУПА ─────────────────────────

@router.message.outer_middleware()
async def message_gate(handler, m: Message, data):
    user = m.from_user
    if not user or str(user.id) in store["banned"]:
        return
    text = m.text or ""
    state = data.get("state")
    if text.startswith("/") and state:
        await state.clear()
        data["raw_state"] = None
    if is_group(m):
        if text.startswith("/"):
            command = text.split()[0]
            if "@" not in command and m.bot.id != MAIN_ID and MAIN_ID in group_bots.get(m.chat.id, ()):
                return
            if is_bot_sender(m):
                return
        else:
            if text:
                group_bots.setdefault(m.chat.id, set()).add(m.bot.id)
                if is_bot_sender(m) and m.from_user.id in bots:
                    group_bots[m.chat.id].add(m.from_user.id)
    else:
        if user.is_bot:
            return
        seen = store["users"].get(str(user.id))
        if seen is None or m.bot.id not in seen:
            put("users", user.id, (seen or []) + [m.bot.id])
        exempt = (text.startswith("/admin")
                  or data.get("raw_state") == AdminStates.waiting_password.state)
        if not exempt and not await is_subscribed(user.id):
            await m.answer(SUB_TEXT, reply_markup=sub_kb())
            return
    return await handler(m, data)


@router.callback_query.outer_middleware()
async def callback_gate(handler, c: CallbackQuery, data):
    if str(c.from_user.id) in store["banned"]:
        return await c.answer("🚫 Доступ закрыт", show_alert=True)
    private = c.message and c.message.chat.type == "private"
    if private and c.data != "check_sub" and not await is_subscribed(c.from_user.id):
        await c.message.answer(SUB_TEXT, reply_markup=sub_kb())
        return await c.answer()
    return await handler(c, data)


@router.my_chat_member()
async def on_membership(event: ChatMemberUpdated):
    if event.new_chat_member.status in ("member", "administrator"):
        group_bots.setdefault(event.chat.id, set()).add(event.bot.id)
        for bid in list(bots.keys()):
            if bid == event.bot.id or bid in group_bots[event.chat.id]:
                continue
            try:
                member = await event.bot.get_chat_member(event.chat.id, bid)
                if member.status in ("member", "administrator", "creator"):
                    group_bots[event.chat.id].add(bid)
            except Exception:
                continue
        if event.chat.type in ("group", "supergroup"):
            myname = usernames.get(event.bot.id, "")
            try:
                await event.bot.send_message(
                    event.chat.id,
                    f"👋 Привет! Я AI-бот @{myname}. Пиши, упоминай меня или используй "
                    f"/ask, /game, /help."
                )
            except Exception as e:
                log.info("Не смог поздороваться: %s", e)
    elif event.new_chat_member.status in ("left", "kicked"):
        group_bots.get(event.chat.id, set()).discard(event.bot.id)


@router.errors()
async def on_error(event: ErrorEvent):
    log.error("Ошибка обработчика", exc_info=event.exception)
    update = event.update
    with contextlib.suppress(Exception):
        if update.callback_query:
            await update.callback_query.answer("⚠️ Что-то пошло не так", show_alert=True)
        elif update.message and not is_bot_sender(update.message):
            await say(update.message, "⚠️ Что-то пошло не так, попробуй ещё раз.")


# ───────────────────────── КОМАНДЫ ─────────────────────────

async def is_group_admin(m):
    if getattr(m, "sender_chat", None) and m.sender_chat.id == m.chat.id:
        return True
    try:
        member = await m.bot.get_chat_member(m.chat.id, m.from_user.id)
    except Exception:
        return False
    return member.status in ("administrator", "creator")


async def private_only(m):
    if is_group(m):
        await m.reply("🔒 Эта команда работает только в личке со мной.")
        return False
    return True


@router.message(Command("start", "menu"))
async def cmd_start(m: Message):
    if is_group(m):
        await m.reply("✅ Я в группе. /help — что умею, /prompt — промт, /mode — режим, /game — игра.")
        return
    await m.answer("👋 Привет! Я универсальный AI-бот.\nПиши текст, присылай фото и файлы, "
                   "проси картинки.\n\nВыбери действие:", reply_markup=main_menu_kb())


@router.message(Command("help"))
async def cmd_help(m: Message):
    await m.answer(HELP, parse_mode="HTML")


@router.message(Command("cancel"))
async def cmd_cancel(m: Message):
    await m.answer("Отменено.")


def clear_history(m):
    histories.pop(hkey(m), None)
    last_request.pop(hkey(m), None)


@router.message(Command("new", "clear"))
async def cmd_new(m: Message):
    if is_group(m) and not await is_group_admin(m):
        await m.reply("❌ Очистить память группы может только админ.")
        return
    clear_history(m)
    await say(m, "🧹 Начинаем с чистого листа.")


@router.message(Command("language"))
async def cmd_language(m: Message):
    await m.answer("🌍 Выбери язык / Choose your language:", reply_markup=langs_kb())


@router.message(Command("img"))
async def cmd_img(m: Message, command: CommandObject, state: FSMContext):
    if command.args:
        await make_image(m, m.from_user, command.args)
    else:
        await state.set_state(UserStates.waiting_image)
        await say(m, "🎨 Что нарисовать?", reply_markup=CANCEL_KB)


@router.message(Command("ask"))
async def cmd_ask(m: Message, command: CommandObject):
    if command.args or m.reply_to_message:
        await process_text(m, command.args or "Ответь на это сообщение.")
    else:
        await say(m, "Напиши так: /ask твой вопрос")


def quoted_text(m):
    reply = m.reply_to_message
    return (reply.text or reply.caption or "") if reply else ""


@router.message(Command("translate"))
async def cmd_translate(m: Message, command: CommandObject):
    args, source = (command.args or "").strip(), quoted_text(m)
    target = ""
    if source:
        target = args
    elif args:
        first, _, rest = args.partition(" ")
        known = {n.lower() for n in LANG_NAMES.values()} | set(LANG_NAMES)
        hints = ("англ", "рус", "немец", "франц", "испан", "китай", "япон", "укра", "турец", "итал")
        if rest and (first.lower() in known or first.lower().startswith(hints)):
            target, source = first, rest
        else:
            source = args
    if not source:
        await say(m, "Напиши /translate английский привет — или ответь командой на сообщение.")
        return
    code = get_lang(m.from_user)
    target = target or f"{LANG_NAMES.get(code, code)} (если текст уже на нём, то на английский)"
    await ask_ai(m, m.from_user, f"Переведи на {target}. Только перевод:\n\n{source}", remember=False)


@router.message(Command("summary", "sum"))
async def cmd_summary(m: Message, command: CommandObject):
    source = command.args or quoted_text(m)
    if not source:
        await say(m, "Ответь командой /summary на длинное сообщение или напиши текст после неё.")
        return
    await ask_ai(m, m.from_user, f"Кратко перескажи главное:\n\n{source}", remember=False)


@router.message(Command("remind"))
async def cmd_remind(m: Message, command: CommandObject):
    found = re.match(r"(\d{1,4})\s*([a-zа-я]+)\s+(.+)", (command.args or "").strip(), re.I | re.S)
    unit = {"с": 1, "s": 1, "м": 60, "m": 60, "ч": 3600, "h": 3600, "д": 86400, "d": 86400}
    if not found or found[2][0].lower() not in unit or int(found[1]) == 0:
        await say(m, "⏰ Примеры:\n/remind 10м выключить чайник\n/remind 2ч позвонить")
        return
    mine = sum(1 for r in store.reminders if r["user"] == m.from_user.id)
    if mine >= 10:
        await say(m, "❌ Не больше 10 активных напоминаний.")
        return
    delay = min(int(found[1]) * unit[found[2][0].lower()], 366 * 86400)
    store.reminders.append({"at": time.time() + delay, "bot": m.bot.id, "chat": m.chat.id,
                            "thread": thread_id(m), "user": m.from_user.id, "text": found[3][:1000]})
    store.dirty = True
    await say(m, f"⏰ Напомню через {found[1]} {found[2]}.")


@router.message(Command("export"))
async def cmd_export(m: Message):
    if not await private_only(m):
        return
    history = histories.get(hkey(m))
    if not history:
        await m.answer("Диалог пока пуст.")
        return
    text = "\n\n".join(f"{'Ты' if h['role'] == 'user' else 'Бот'}:\n{h['content']}" for h in history)
    await send_file(m, text.encode(), "dialog.txt", caption="💾 Твой диалог")


def profile_text(user):
    day, count = store["usage"].get(str(user.id), ["", 0])
    used = count if day == dt.date.today().isoformat() else 0
    code = get_lang(user)
    role = ROLES.get(store["roles"].get(str(user.id)), ROLES["default"])[0]
    mine = sum(1 for i in store["mirrors"].values() if i.get("created_by") == user.id)
    ub = "✅ вход выполнен" if user.id in userbot_clients else "❌ не выполнен"
    return (f"👤 <b>Профиль</b>\nID: <code>{user.id}</code>\n"
            f"Запросов сегодня: {used}" + (f" из {DAILY_LIMIT}" if DAILY_LIMIT else "") +
            f"\nЯзык: {html.escape(LANG_NAMES.get(code, code))}\nРоль: {role}\n"
            f"Модель: {html.escape(CHAT_MODEL_PRIMARY)}\nЗеркал: {mine} из {MAX_MIRRORS}\n"
            f"Userbot: {ub}")


@router.message(Command("profile"))
async def cmd_profile(m: Message):
    await say(m, profile_text(m.from_user), parse_mode="HTML")


def role_kb(uid):
    current = store["roles"].get(str(uid), "default")
    rows = [[(("✅ " if key == current else "") + title, f"role:{key}")]
            for key, (title, _) in ROLES.items()]
    return kb(*rows, [("◀️ В меню", "menu:back")])


@router.message(Command("role"))
async def cmd_role(m: Message):
    if await private_only(m):
        await m.answer("🎭 Выбери роль:", reply_markup=role_kb(m.from_user.id))


@router.message(Command("model"))
async def cmd_model(m: Message):
    if await private_only(m):
        await m.answer("🧠 Модель по умолчанию: " + CHAT_MODEL_PRIMARY +
                       "\nФолбэк — автоматический.")


@router.message(Command("mode"))
async def cmd_mode(m: Message, command: CommandObject):
    if not is_group(m):
        await m.answer("Эта команда для групп.")
        return
    if not await is_group_admin(m):
        await m.reply("❌ Только админ группы.")
        return
    value = (command.args or "").strip().lower()
    if value not in ("all", "mention"):
        await m.reply("/mode all — отвечаю на всё\n/mode mention — только на @упоминание и реплаи")
        return
    put("modes", m.chat.id, value)
    await m.reply("✅ Режим сохранён.")


@router.message(Command("prompt"))
async def cmd_prompt(m: Message, command: CommandObject):
    section, key = ("gprompts", m.chat.id) if is_group(m) else ("uprompts", m.from_user.id)
    if is_group(m) and not await is_group_admin(m):
        await m.reply("❌ Только админ группы может менять промт.")
        return
    text = (command.args or "").strip()
    if not text:
        current = store[section].get(str(key), "(не задан)")
        await say(m, f"🎯 Промт:\n{current[:3500]}\n\n/prompt <текст> — установить\n"
                     "/resetprompt — сбросить")
        return
    put(section, key, text[:4000])
    await say(m, "✅ Промт установлен.")


@router.message(Command("resetprompt"))
async def cmd_resetprompt(m: Message):
    if is_group(m) and not await is_group_admin(m):
        await m.reply("❌ Только админ группы.")
        return
    put("gprompts" if is_group(m) else "uprompts",
        m.chat.id if is_group(m) else m.from_user.id, None)
    await say(m, "✅ Промт сброшен.")


# ───────────────────────── ИГРА «ЯЗЫК ДНЯ» ─────────────────────────

def game_key(m):
    return f"{m.chat.id}:{m.from_user.id}"


def play_language_game(m: Message):
    key = game_key(m)
    today = dt.date.today().isoformat()
    data = store["games"].get(key, {})
    if data.get("day") == today:
        return data.get("score", 100), 0, True
    score = data.get("score", 100)
    delta = random.randint(1, 10) * random.choice([-1, 1])
    score = max(0, score + delta)
    put("games", key, {"score": score, "day": today, "last_delta": delta})
    return score, delta, False


@router.message(Command("game", "язык"))
async def cmd_game(m: Message):
    score, delta, already = play_language_game(m)
    if already:
        await say(m, f"🎮 Ты уже играл сегодня.\nТекущий уровень: <b>{score}</b>\n"
                     f"Возвращайся завтра!", parse_mode="HTML")
        return
    sign = "📈 вырос" if delta > 0 else "📉 упал"
    await say(m,
              f"🎮 <b>Язык дня</b>\n\n"
              f"Твой язык {sign} на <b>{abs(delta)}</b>!\n"
              f"Текущий уровень: <b>{score}</b>\n\n"
              f"Заходи завтра снова — язык каждый день меняется!",
              parse_mode="HTML")


@router.callback_query(F.data == "menu:game")
async def cb_game(c: CallbackQuery):
    score, delta, already = play_language_game(c.message)
    if already:
        await c.answer(f"Ты уже играл сегодня. Уровень: {score}", show_alert=True)
        return
    sign = "📈 вырос" if delta > 0 else "📉 упал"
    await c.answer(f"Твой язык {sign} на {abs(delta)}! Уровень: {score}", show_alert=True)


# ───────────────────────── ВСТУПЛЕНИЕ В ГРУППУ ─────────────────────────

async def try_join_by_link(bot, link):
    join_fn = getattr(bot, "join_chat", None)
    if not join_fn:
        return False, "Bot API не поддерживает вступление ботов по ссылке"
    try:
        await join_fn(link)
        return True, None
    except Exception as e:
        return False, str(e)


@router.message(Command("join"))
async def cmd_join(m: Message, command: CommandObject):
    if not command.args:
        await m.answer("Напиши: /join https://t.me/+xxxxx")
        return
    await handle_invite_link(m, command.args.strip())


@router.message(F.text.regexp(INVITE_RE.pattern))
async def handle_invite_auto(m: Message):
    match = INVITE_RE.search(m.text or "")
    if not match or is_group(m):
        return
    await handle_invite_link(m, m.text)


async def handle_invite_link(m: Message, text: str):
    match = INVITE_RE.search(text or "")
    if not match:
        await m.answer("Не вижу ссылку-приглашение. Формат: https://t.me/+xxxxx")
        return
    link = f"https://t.me/+{match.group(1)}" if "joinchat" not in text else f"https://t.me/joinchat/{match.group(1)}"
    put("invites", m.from_user.id, link)
    ok, err = await try_join_by_link(m.bot, link)
    if ok:
        await m.answer(f"✅ Вступил в группу по ссылке {link}\nСкоро поздороваюсь в чате!")
        return
    myname = usernames.get(m.bot.id, "")
    await m.answer(
        f"⚠️ <b>Боты не могут самостоятельно вступать в группы по ссылке.</b>\n\n"
        f"Как добавить меня вручную:\n"
        f"1. Открой группу: {link}\n"
        f"2. Участники → Добавить → найди <code>@{myname}</code>\n"
        f"3. Дай право писать и читать сообщения\n\n"
        f"После добавления я сразу поздороваюсь и начну отвечать!",
        parse_mode="HTML")


# ───────────────────────── ЗЕРКАЛА ─────────────────────────

TOKEN_RE = re.compile(r"\b\d{6,12}:[A-Za-z0-9_-]{30,}")


def mirrors_of(uid):
    return {bid: i for bid, i in store["mirrors"].items() if i.get("created_by") == uid}


def mirrors_view(uid):
    own = mirrors_of(uid)
    if not own:
        return ("У тебя пока нет зеркал.",
                kb([("🆕 Создать зеркало", "menu:new_mirror")], [("◀️ В меню", "menu:back")]))
    lines, rows = ["📋 <b>Твои зеркала</b>"], []
    for bid, info in own.items():
        status = "⚠️ токен отозван" if info.get("dead") else "🟢 работает"
        lines.append(f"@{info['username']} — {status}")
        rows.append([(f"🗑 Удалить @{info['username']}", f"delm:{bid}")])
    return "\n".join(lines), kb(*rows, [("◀️ В меню", "menu:back")])


@router.message(Command("newbot"))
async def cmd_newbot(m: Message, state: FSMContext):
    if not await private_only(m):
        return
    await state.set_state(MirrorStates.waiting_token)
    await m.answer(MIRROR_HELP, parse_mode="HTML", reply_markup=CANCEL_KB)


@router.message(Command("mybots", "delbot"))
async def cmd_mybots(m: Message):
    if await private_only(m):
        text, markup = mirrors_view(m.from_user.id)
        await m.answer(text, parse_mode="HTML", reply_markup=markup)


@router.callback_query(F.data == "menu:new_mirror")
async def cb_new_mirror(c: CallbackQuery, state: FSMContext):
    if c.message.chat.type != "private":
        return await c.answer("Только в личке", show_alert=True)
    await state.set_state(MirrorStates.waiting_token)
    await edit(c, MIRROR_HELP, CANCEL_KB)
    await c.answer()


@router.callback_query(F.data == "menu:my_mirrors")
async def cb_my_mirrors(c: CallbackQuery):
    text, markup = mirrors_view(c.from_user.id)
    await edit(c, text, markup)
    await c.answer()


@router.callback_query(F.data.startswith("delm:"))
async def cb_delete_mirror(c: CallbackQuery):
    bid = c.data.split(":")[1]
    info = mirrors_of(c.from_user.id).get(bid)
    if info:
        await edit(c, f"Удалить зеркало @{info['username']}?",
                   kb([("🗑 Да, удалить", f"delmy:{bid}"), ("Отмена", "menu:my_mirrors")]))
    await c.answer()


@router.callback_query(F.data.startswith("delmy:"))
async def cb_delete_confirm(c: CallbackQuery):
    bid = c.data.split(":")[1]
    if bid not in mirrors_of(c.from_user.id):
        return await c.answer("Зеркало не найдено", show_alert=True)
    put("mirrors", bid, None)
    await store.flush()
    await c.answer("Удалено")
    text, markup = mirrors_view(c.from_user.id)
    await edit(c, text, markup)
    await stop_bot(int(bid))


@router.message(MirrorStates.waiting_token)
async def st_mirror_token(m: Message, state: FSMContext):
    found = TOKEN_RE.search(m.text or "")
    if not found:
        await m.answer("❌ Не вижу токен. Он выглядит так: <code>1234567890:AAH...</code>",
                       parse_mode="HTML", reply_markup=CANCEL_KB)
        return
    token, uid = found.group(0), m.from_user.id
    bid = int(token.split(":")[0])
    await safe_delete(m)
    info = store["mirrors"].get(str(bid))
    problem = None
    if bid == MAIN_ID:
        problem = "Это токен основного бота. Создай в @BotFather нового."
    elif info and info.get("created_by") != uid:
        problem = "Этот бот уже добавлен другим пользователем."
    elif not info and len(mirrors_of(uid)) >= MAX_MIRRORS and uid not in admins:
        problem = f"Можно не больше {MAX_MIRRORS} зеркал. Удали лишнее в «Мои зеркала»."
    if problem:
        await m.answer(f"❌ {problem}", reply_markup=BACK_KB)
        await state.clear()
        return
    try:
        username = await start_mirror(token)
    except Exception as e:
        log.warning("Зеркало не запустилось: %s", type(e).__name__)
        await m.answer("❌ Telegram не принял этот токен. Проверь его и пришли ещё раз.",
                       reply_markup=CANCEL_KB)
        return
    put("mirrors", bid, {"token": token, "username": username, "created_by": uid})
    await store.flush()
    await state.clear()
    await m.answer(f"✅ Зеркало @{username} создано и запущено!\nОткрой его и нажми /start.",
                   reply_markup=BACK_KB)


# ───────────────────────── КНОПКИ МЕНЮ ─────────────────────────

@router.callback_query(F.data == "menu:back")
async def cb_back(c: CallbackQuery, state: FSMContext):
    await state.clear()
    await edit(c, "Выбери действие:", main_menu_kb())
    await c.answer()


@router.callback_query(F.data == "menu:help")
async def cb_help(c: CallbackQuery):
    await edit(c, HELP, BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:userbot")
async def cb_menu_userbot(c: CallbackQuery):
    uid = c.from_user.id
    if uid not in userbot_clients:
        await edit(c, USERBOT_HELP + "\n\nНажми /login чтобы начать.", BACK_KB)
    else:
        mode = ub_mode(uid)
        prompt = (ub_get(uid, "prompt") or "(не заданы)")[:500]
        await edit(c, f"🔐 <b>Userbot активен</b>\n\n"
                      f"Режим: {mode}\n"
                      f"Указания: {html.escape(prompt)}\n\n"
                      f"/userbot_prompt — изменить указания\n"
                      f"/userbot_mode — кому отвечать\n"
                      f"/logout — выйти", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:lang")
async def cb_menu_lang(c: CallbackQuery):
    await edit(c, "🌍 Выбери язык:", langs_kb())
    await c.answer()


@router.callback_query(F.data.startswith("lang:"))
async def cb_lang(c: CallbackQuery, state: FSMContext):
    code = c.data.split(":", 1)[1]
    if code == "custom":
        await state.set_state(UserStates.waiting_custom_lang)
        await edit(c, "🌍 Напиши название языка:", CANCEL_KB)
    else:
        put("langs", c.from_user.id, code)
        await edit(c, f"✅ Язык: {LANG_NAMES.get(code, code)}", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:prompt")
async def cb_menu_prompt(c: CallbackQuery):
    current = store["uprompts"].get(str(c.from_user.id), "(не задан)")
    await edit(c, f"🎯 <b>Твой промт:</b>\n{html.escape(current[:3000])}",
               kb([("✏️ Изменить", "prompt:edit"), ("🗑 Сбросить", "prompt:reset")],
                  [("◀️ В меню", "menu:back")]))
    await c.answer()


@router.callback_query(F.data.startswith("prompt:"))
async def cb_prompt(c: CallbackQuery, state: FSMContext):
    if c.data == "prompt:edit":
        await state.set_state(UserStates.waiting_prompt)
        await edit(c, "✏️ Пришли новый промт одним сообщением:", CANCEL_KB)
    else:
        put("uprompts", c.from_user.id, None)
        await edit(c, "✅ Промт сброшен.", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:image")
async def cb_image(c: CallbackQuery, state: FSMContext):
    await state.set_state(UserStates.waiting_image)
    await edit(c, "🎨 Что нарисовать?", CANCEL_KB)
    await c.answer()


@router.callback_query(F.data == "menu:profile")
async def cb_profile(c: CallbackQuery):
    await edit(c, profile_text(c.from_user), BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:role")
async def cb_menu_role(c: CallbackQuery):
    await edit(c, "🎭 Выбери роль:", role_kb(c.from_user.id))
    await c.answer()


@router.callback_query(F.data.startswith("role:"))
async def cb_role(c: CallbackQuery):
    key = c.data.split(":")[1]
    if key in ROLES:
        put("roles", c.from_user.id, key)
        await edit(c, f"✅ Роль: {ROLES[key][0]}", BACK_KB)
    await c.answer()


@router.callback_query(F.data == "menu:model")
async def cb_menu_model(c: CallbackQuery):
    await edit(c, "🧠 Модель по умолчанию: <b>" + html.escape(CHAT_MODEL_PRIMARY) +
                  "</b>\nПри ошибке бот автоматически пробует следующую из пула.",
               BACK_KB)
    await c.answer()


@router.callback_query(F.data == "clear")
async def cb_clear(c: CallbackQuery):
    clear_history(c.message)
    await c.answer("🧹 Память диалога очищена", show_alert=True)


@router.callback_query(F.data == "regen")
async def cb_regen(c: CallbackQuery):
    last = last_request.get(hkey(c.message))
    if not last:
        return await c.answer("Нечего повторять", show_alert=True)
    await c.answer("🔁 Генерирую заново")
    await ask_ai(c.message, c.from_user, last[0], last[1], redo=True)


@router.callback_query(F.data == "check_sub")
async def cb_check(c: CallbackQuery):
    if await is_subscribed(c.from_user.id, fresh=True):
        await c.answer("✅ Подписка подтверждена")
        await edit(c, "👋 Готово! Выбери действие:", main_menu_kb())
    else:
        await c.answer("❌ Ты ещё не подписан", show_alert=True)


# ───────────────────────── АДМИНКА ─────────────────────────

ADMIN_KB = kb([("📢 Рассылка", "admin:broadcast"), ("📊 Статистика", "admin:stats")],
              [("🩺 Диагностика", "admin:diag")])


def is_admin(event):
    return event.from_user.id in admins and event.bot.id == MAIN_ID


@router.message(Command("admin"))
async def cmd_admin(m: Message, state: FSMContext):
    if is_group(m) or m.bot.id != MAIN_ID:
        return
    if m.from_user.id in admins:
        await m.answer("🛠 Админ-панель. /ban ID, /unban ID", reply_markup=ADMIN_KB)
    elif not ADMIN_PASSWORD:
        await m.answer("Админка выключена: задай ADMIN_PASSWORD в env.")
    else:
        await state.set_state(AdminStates.waiting_password)
        await m.answer("🔐 Введи пароль:")


@router.message(AdminStates.waiting_password)
async def st_password(m: Message, state: FSMContext):
    uid = m.from_user.id
    await state.clear()
    await safe_delete(m)
    tries = [t for t in admin_tries.get(uid, []) if t > time.time() - 3600]
    if len(tries) >= 5:
        await m.answer("⛔ Слишком много попыток. Подожди час.")
        return
    if hmac.compare_digest((m.text or "").encode(), ADMIN_PASSWORD.encode()):
        admins.add(uid)
        await m.answer("🛠 Админ-панель. /ban ID, /unban ID", reply_markup=ADMIN_KB)
    else:
        admin_tries[uid] = tries + [time.time()]
        await m.answer("❌ Неверный пароль.")


@router.message(Command("ban", "unban"))
async def cmd_ban(m: Message, command: CommandObject):
    if not is_admin(m):
        return
    target = (command.args or "").strip()
    if not target.isdigit() or int(target) in admins:
        await m.answer("Напиши: /ban 123456789")
        return
    put("banned", target, True if command.command == "ban" else None)
    await m.answer("✅ Готово.")


async def diagnostics():
    lines = ["Хранилище: " + ("Redis ✅" if store.redis else "файл ⚠️ (на Render сотрётся)")]
    lines.append(f"Ботов запущено: {len(bots)}")
    lines.append(f"Userbot-сессий: {len(userbot_clients)}")
    lines.append(f"PROVOD_API_KEY: {'✅' if PROVOD_API_KEY else '❌ (GigaChat выключен)'}")
    if REQUIRE_SUB and CHANNEL_ID:
        try:
            me = await bots[MAIN_ID].get_chat_member(CHANNEL_ID, MAIN_ID)
            lines.append("Бот админ канала: " + ("✅" if me.status == "administrator" else "❌"))
        except Exception as e:
            lines.append(f"Канал: ❌ {e}")
    try:
        result = await api_request("/models", method="GET", timeout=30, retries=0)
        available = {x.get("id") for x in result.get("data", [])}
        chat_ok = [m for m in CHAT_MODELS_POOL if m in available]
        img_ok = [m for m in IMAGE_MODELS_POOL if m in available]
        tr_ok = [m for m in TRANSCRIBE_MODELS_POOL if m in available]
        lines.append(f"Chat-моделей доступно: {len(chat_ok)}/{len(CHAT_MODELS_POOL)}")
        lines.append(f"Image-моделей доступно: {len(img_ok)}/{len(IMAGE_MODELS_POOL)}")
        lines.append(f"Transcribe-моделей доступно: {len(tr_ok)}/{len(TRANSCRIBE_MODELS_POOL)}")
    except ApiError as e:
        lines.append(f"API: ❌ {e}")
    return "\n".join(lines)


@router.callback_query(F.data.startswith("admin:"))
async def cb_admin(c: CallbackQuery, state: FSMContext):
    if not is_admin(c):
        return await c.answer("Нет доступа", show_alert=True)
    await c.answer()
    action = c.data.split(":")[1]
    if action == "stats":
        await c.message.answer(
            f"👥 Пользователей: {len(store['users'])}\n🤖 Зеркал: {len(store['mirrors'])}\n"
            f"💬 Запросов всего: {store['stats'].get('requests', 0)}\n🚫 В бане: {len(store['banned'])}")
    elif action == "diag":
        await c.message.answer(await diagnostics())
    elif action == "broadcast":
        await state.set_state(AdminStates.waiting_broadcast)
        await c.message.answer("📢 Пришли сообщение для рассылки. /cancel — отмена.")


@router.message(AdminStates.waiting_broadcast)
async def st_broadcast(m: Message, state: FSMContext):
    await state.set_state(AdminStates.confirm_broadcast)
    await state.update_data(message_id=m.message_id, text=m.text or m.caption or "")
    await m.answer(f"Отправить это {len(store['users'])} пользователям?",
                   reply_markup=kb([("✅ Отправить", "bc:yes"), ("✖️ Отмена", "bc:no")]))


async def broadcast(admin_chat, message_id, text):
    ok = fail = 0
    for uid, bot_ids in list(store["users"].items()):
        target = bot_ids[0] if bot_ids and MAIN_ID not in bot_ids else MAIN_ID
        bot = bots.get(target)
        for _ in range(2):
            try:
                if target == MAIN_ID:
                    await bot.copy_message(chat_id=int(uid), from_chat_id=admin_chat,
                                           message_id=message_id)
                elif bot and text:
                    await bot.send_message(int(uid), text)
                else:
                    raise ValueError
                ok += 1
                break
            except TelegramRetryAfter as e:
                await asyncio.sleep(e.retry_after)
            except Exception:
                fail += 1
                break
        await asyncio.sleep(0.05)
    await bots[MAIN_ID].send_message(admin_chat, f"✅ Доставлено: {ok}\n❌ Ошибок: {fail}")


@router.callback_query(F.data.startswith("bc:"))
async def cb_broadcast(c: CallbackQuery, state: FSMContext):
    data = await state.get_data()
    await state.clear()
    if not is_admin(c) or "message_id" not in data:
        return await c.answer("Рассылка отменена", show_alert=True)
    if c.data == "bc:yes":
        spawn(broadcast(c.message.chat.id, data["message_id"], data["text"]))
        await edit(c, "📤 Рассылка запущена.")
    else:
        await edit(c, "Отменено.")
    await c.answer()


# ───────────────────────── ВВОД ПО КНОПКАМ ─────────────────────────

@router.message(UserStates.waiting_custom_lang, F.text)
async def st_lang(m: Message, state: FSMContext):
    lang = m.text.strip()[:64]
    put("langs", m.from_user.id, lang)
    await state.clear()
    await say(m, f"✅ Язык: {lang}", reply_markup=BACK_KB)


@router.message(UserStates.waiting_prompt, F.text)
async def st_prompt(m: Message, state: FSMContext):
    put("uprompts", m.from_user.id, m.text.strip()[:4000])
    await state.clear()
    await m.answer("✅ Промт установлен.", reply_markup=BACK_KB)


@router.message(UserStates.waiting_image, F.text)
async def st_image(m: Message, state: FSMContext):
    await state.clear()
    await make_image(m, m.from_user, m.text)


# ───────────────────────── МЕДИА И ТЕКСТ ─────────────────────────

@router.message(F.photo)
async def h_photo(m: Message):
    items = [m]
    if m.media_group_id:
        key = (m.bot.id, m.media_group_id)
        if key in albums:
            albums[key].append(m)
            return
        albums[key] = items
        await asyncio.sleep(1.5)
        albums.pop(key, None)
    lead = next((x for x in items if x.caption), items[0])
    if not should_respond(lead):
        return
    caption = strip_mention(lead, lead.caption or "")
    if caption and is_edit_request(caption):
        raw = await download(lead, lead.photo[-1])
        if raw is None:
            return
        await make_image(lead, lead.from_user, caption, edit_source=raw)
        return
    images = []
    for item in items[:5]:
        data = await download(item, item.photo[-1])
        if data:
            images.append(image_part(data))
    if images:
        await ask_ai(lead, lead.from_user,
                     [{"type": "text", "text": caption or "Опиши, что на изображении."}] + images,
                     caption)


@router.message(F.document)
async def h_document(m: Message):
    if not should_respond(m):
        return
    doc = m.document
    name, mime = doc.file_name or "файл", (doc.mime_type or "").lower()
    data = await download(m, doc)
    if data is None:
        return
    caption = strip_mention(m, m.caption or "") or "Проанализируй."
    if mime.startswith("image/"):
        if caption and is_edit_request(caption):
            await make_image(m, m.from_user, caption, edit_source=data)
            return
        await ask_ai(m, m.from_user,
                     [{"type": "text", "text": caption}, image_part(data, mime)], caption)
        return
    try:
        text = await asyncio.to_thread(extract_document, data, name, mime)
    except Exception:
        log.exception("Разбор файла")
        await say(m, "❌ Не получилось прочитать файл: он повреждён или защищён паролем.")
        return
    if text is None:
        await say(m, "📎 Этот формат не поддерживаю. Могу: картинки, PDF, DOCX, XLSX, PPTX, ZIP, "
                     "текст и код.")
    elif not text.strip():
        await say(m, "❌ В файле нет текста (возможно, это скан). Пришли страницу как фото.")
    else:
        note = "\n[файл обрезан]" if len(text) > 15000 else ""
        await ask_ai(m, m.from_user,
                     f"Файл «{name}»:\n{text[:15000]}{note}\n\nЗадание: {caption}", caption)


@router.message(F.voice | F.audio | F.video_note)
async def h_voice(m: Message):
    if not should_respond(m):
        return
    if not has_quota(m.from_user.id):
        await limit_reached(m, m.from_user)
        return
    media = m.voice or m.audio or m.video_note
    data = await download(m, media, 20 * 1024 * 1024)
    if data is None:
        return
    if m.voice:
        name, mime = "voice.ogg", "audio/ogg"
    elif m.video_note:
        name, mime = "circle.mp4", "video/mp4"
    else:
        name, mime = m.audio.file_name or "audio.mp3", m.audio.mime_type or "audio/mpeg"
    try:
        async with busy(m, "🎧 Слушаю..."):
            text = await transcribe_pool(data, name, mime)
    except ApiError as e:
        await say(m, f"❌ Аудио: {e}")
        return
    await say(m, f"🎧 Расшифровка: {text[:4000]}")
    await process_text(m, text)


@router.message(F.video)
async def h_video(m: Message):
    if not should_respond(m):
        return
    if not has_quota(m.from_user.id):
        await limit_reached(m, m.from_user)
        return
    data = await download(m, m.video, 30 * 1024 * 1024)
    if data is None:
        return
    caption = strip_mention(m, m.caption or "") or "Опиши видео."
    audio_done = False
    try:
        async with busy(m, "🎥 Смотрю видео...", "record_video"):
            text = await transcribe_pool(data, "video.mp4", "video/mp4")
            audio_done = True
    except ApiError:
        text = None
    if audio_done and text:
        await say(m, f"🎧 Аудио из видео: {text[:4000]}")
        await process_text(m, f"Видео, расшифровка: {text}\n\nЗадание: {caption}")
        return
    await ask_ai(m, m.from_user,
                 f"Пользователь отправил видео ({m.video.duration or 0} сек). "
                 f"Задание: {caption}", caption)


@router.message(F.sticker)
async def h_sticker(m: Message):
    if should_respond(m) and not is_bot_sender(m):
        emoji = m.sticker.emoji or "🙂"
        await ask_ai(m, m.from_user, f"Пользователь отправил стикер {emoji}. Ответь коротко и живо.")


@router.message(F.text.startswith("/"))
async def h_unknown_command(m: Message):
    if not is_group(m):
        await m.answer("Не знаю такую команду. Список: /help")


@router.message(F.text)
async def h_text(m: Message):
    if not should_respond(m):
        return
    if is_bot_sender(m):
        await asyncio.sleep(2)
    await process_text(m, strip_mention(m, m.text) or "Привет!")


# ───────────────────────── ЗАПУСК БОТОВ ─────────────────────────

COMMANDS = [("start", "Меню"), ("new", "Новый диалог"), ("img", "Нарисовать"),
            ("ask", "Задать вопрос"), ("translate", "Перевести"), ("summary", "Пересказать"),
            ("remind", "Напоминание"), ("role", "Роль"), ("language", "Язык"),
            ("game", "Язык дня"), ("join", "Вступить в группу"),
            ("profile", "Профиль"), ("newbot", "Создать зеркало"),
            ("login", "Вход в аккаунт (userbot)"), ("logout", "Выйти из аккаунта"),
            ("userbot_prompt", "Указания для автоответов"),
            ("help", "Помощь")]


async def poll(bot):
    allowed = dp.resolve_used_update_types()
    offset, delay, ready = None, 1, False
    while True:
        try:
            if not ready:
                await bot.delete_webhook(drop_pending_updates=True)
                await bot.set_my_commands([BotCommand(command=c, description=d) for c, d in COMMANDS])
                ready = True
            updates = await bot.get_updates(offset=offset, timeout=30, allowed_updates=allowed,
                                            request_timeout=75)
            delay = 1
        except TelegramUnauthorizedError:
            log.warning("Токен бота %s отозван", bot.id)
            if str(bot.id) in store["mirrors"]:
                store["mirrors"][str(bot.id)]["dead"] = True
                store.dirty = True
            return
        except TelegramRetryAfter as e:
            await asyncio.sleep(e.retry_after)
            continue
        except Exception as e:
            log.warning("Polling %s: %s", bot.id, type(e).__name__)
            await asyncio.sleep(delay)
            delay = min(delay * 2, 30)
            continue
        for update in updates:
            offset = update.update_id + 1
            spawn(dp.feed_update(bot, update))


def run_bot(bot, username):
    bots[bot.id] = bot
    usernames[bot.id] = username
    pollers[bot.id] = spawn(poll(bot))


async def stop_bot(bot_id):
    if bot_id == MAIN_ID:
        return
    task, bot = pollers.pop(bot_id, None), bots.pop(bot_id, None)
    usernames.pop(bot_id, None)
    for present in group_bots.values():
        present.discard(bot_id)
    if task:
        task.cancel()
    if bot:
        await bot.session.close()


async def start_mirror(token):
    bot = Bot(token=token)
    try:
        me = await bot.get_me()
    except Exception:
        await bot.session.close()
        raise
    await stop_bot(me.id)
    run_bot(bot, me.username)
    log.info("Зеркало запущено: @%s", me.username)
    return me.username


async def reminder_loop():
    while True:
        await asyncio.sleep(5)
        now = time.time()
        due = [r for r in store.reminders if r["at"] <= now]
        for reminder in due:
            store.reminders.remove(reminder)
            store.dirty = True
            bot = bots.get(reminder["bot"]) or bots.get(MAIN_ID)
            try:
                await bot.send_message(reminder["chat"], f"⏰ Напоминание: {reminder['text']}",
                                       message_thread_id=reminder.get("thread"))
            except (TelegramForbiddenError, TelegramBadRequest) as e:
                log.info("Напоминание не доставлено: %s", e)
            except Exception:
                reminder["at"] = now + 60
                store.reminders.append(reminder)


async def start_web():
    async def health(_):
        return web.Response(text="OK")

    app = web.Application()
    app.router.add_get("/", health)
    app.router.add_get("/health", health)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", PORT).start()
    log.info("Web на порту %s", PORT)
    return runner


dp.include_router(router)


async def main():
    global http, MAIN_ID
    if not OPENROUTER_API_KEY:
        raise SystemExit("Не задан OPENROUTER_API_KEY")
    if not env("BOT_TOKEN"):
        raise SystemExit("Не задан BOT_TOKEN")

    if not PROVOD_API_KEY:
        log.warning("PROVOD_API_KEY не задан — GigaChat-картинки работать не будут (фолбэк на OpenRouter)")

    runner = await start_web()
    await store.load()
    http = ClientSession()

    main_bot = Bot(token=env("BOT_TOKEN"))
    me = await main_bot.get_me()
    MAIN_ID = me.id
    run_bot(main_bot, me.username)
    log.info("Основной бот: @%s", me.username)

    for bid, info in list(store["mirrors"].items()):
        if info.get("dead") or int(bid) == MAIN_ID:
            continue
        try:
            run_bot(Bot(token=info["token"]), info["username"])
        except Exception as e:
            log.warning("Зеркало @%s не запущено: %s", info.get("username"), type(e).__name__)

    await restore_userbots()

    spawn(store.autoflush())
    spawn(reminder_loop())

    stop = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        with contextlib.suppress(NotImplementedError):
            loop.add_signal_handler(sig, stop.set)
    await stop.wait()

    for task in list(_tasks):
        task.cancel()
    await store.flush()
    for client in userbot_clients.values():
        with contextlib.suppress(Exception):
            await client.disconnect()
    for bot in bots.values():
        await bot.session.close()
    await http.close()
    await runner.cleanup()


if __name__ == "__main__":
    asyncio.run(main())