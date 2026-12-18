#!/usr/bin/env python3
"""
بوت تلجرام لأكواد فري فاير
---------------------------
بيفحص مواقع الأكواد كل كم دقيقة، وأول ما يلاقي كود جديد بيبعت إشعار
لكل حدا ضغط /start عند البوت.

طرق التشغيل:
    python bot.py            تشغيل دائم (على كمبيوتر أو جوال بـ Termux)
    python bot.py --once     فحص مرة وحدة (هيك بيشتغل على GitHub Actions)
    python bot.py --dry-run  يجرّب المواقع ويطبع الأكواد بدون ما يبعت إشي

لازم تحط توكن البوت في متغير البيئة BOT_TOKEN.
"""

import argparse
import base64
import hashlib
import hmac
import json
import os
import re
import secrets
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path
from urllib.parse import urlparse

import warnings

import requests
from bs4 import BeautifulSoup

try:  # يوتيوب بيرجّع XML، وhtml.parser بيقرأه منيح – بس منسكّت التحذير
    from bs4 import XMLParsedAsHTMLWarning
    warnings.filterwarnings("ignore", category=XMLParsedAsHTMLWarning)
except ImportError:
    pass

# ----------------------------------------------------------------- الإعدادات
BASE_DIR = Path(__file__).resolve().parent
STATE_FILE = BASE_DIR / "state.json"
SOURCES_FILE = BASE_DIR / "sources.txt"

REDEEM_URL = "https://reward.ff.garena.com/ar"
CHECK_EVERY_MIN = int(os.getenv("CHECK_EVERY_MIN", "5"))   # للتشغيل الدائم فقط
SKIP_FAKE = os.getenv("SKIP_FAKE", "1") != "0"             # تجاهل الأكواد المزيفة
ONLY_ME = os.getenv("ONLY_ME", "1") != "0"                 # بس أكواد سيرفر الشرق الأوسط
KEEP_DAYS = 180                                            # كم يوم نتذكر الكود
MAX_CODES_SHOWN = 20                                       # أقصى عدد بالرسالة

# قناة يوتيوب الرسمية: Garena Free Fire Middle East and Africa - Arabic
MENA_YOUTUBE_FEED = "https://www.youtube.com/feeds/videos.xml?channel_id=UCHZArBtk2eda0AVR6HI4qMw"
DEFAULT_SOURCES = [(MENA_YOUTUBE_FEED, True)]   # (الرابط, رسمي؟)

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9,ar;q=0.8",
}

# كود فري فاير: 12 أو 16 حرف/رقم كبير، أحياناً مقسّم بشرطات كل 4
CODE_RE = re.compile(
    r"(?<![A-Za-z0-9#@/_.=-])"   # مش جزء من هاشتاغ أو رابط
    r"([A-Z0-9]{4}(?:-?[A-Z0-9]{4}){2}(?:-?[A-Z0-9]{4})?)"
    r"(?![A-Za-z0-9-])"
)
# أول عنوان فيه هالكلمات = بداية قسم الأكواد المنتهية، بنوقف القراءة عنده
STOP_RE = re.compile(
    r"expired|no longer (?:work|valid|active)|inactive|منته|انتهت", re.I
)
# كلمات بتدل إن الكود لسيرفر الشرق الأوسط
ME_RE = re.compile(
    r"شرق\s*(?:ال)?[أاإ]وسط|middle[\s-]*east|\bMENA\b|\bMEA\b"
    r"|\bME\s*server|server\s*[:：]?\s*ME\b|سيرفر\s*[:：]?\s*ME\b",
    re.I,
)
# قبل الرابط بملف sources.txt: "رسمي:" = كل أكواد المصدر للشرق الأوسط
TRUSTED_PREFIX = re.compile(r"^(?:رسمي|official)\s*[:：]\s*", re.I)
# كثير مواقع بتنشر أكواد مخترعة ماشية على ترتيب الكيبورد (QWERTY...)
_KB = "QWERTYUIOPASDFGHJKLZXCVBNM"
_KB_REV = _KB[::-1]


try:  # عشان العربي والإيموجي ما يخرّبوا الطباعة على ويندوز
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass


def log(*parts):
    stamp = datetime.now().strftime("%H:%M:%S")
    print(f"[{stamp}]", *parts, flush=True)


# ------------------------------------------------------------- قراءة الأكواد
def looks_fake(code):
    """كود حروفه ماشية على الكيبورد (مثل FQ9W2E1R7T5Y = QWERTY) غالباً مزيف."""
    letters = "".join(ch for ch in code if ch.isalpha())
    for i in range(len(letters) - 4):
        chunk = letters[i:i + 5]
        if chunk in _KB or chunk in _KB_REV:
            return True
    return False


def _block_text(node):
    """نص "الوحدة" اللي فيها الكود: بوست تلجرام، سطر جدول، أو عنصر قائمة/فقرة."""
    block = (
        node.find_parent(class_="tgme_widget_message_text")
        or node.find_parent("tr")
        or node.find_parent(["li", "p", "blockquote", "dd"])
    )
    return block.get_text(" ", strip=True) if block is not None else str(node)


def extract_codes(html):
    """
    يرجّع [(الكود, مكتوب جنبه الشرق الأوسط؟)] بالترتيب،
    ويوقف عند قسم الأكواد المنتهية.
    """
    soup = BeautifulSoup(html, "html.parser")
    for tag in soup(["script", "style", "noscript", "nav", "footer",
                     "header", "aside", "form", "svg", "iframe"]):
        tag.decompose()
    root = soup.body or soup

    found = {}
    section_el, section_me = None, False
    for node in root.find_all(string=True):
        text = node.strip()
        if not text:
            continue
        heading = node.find_parent(["h1", "h2", "h3", "h4", "h5", "h6"])
        if heading is not None:
            if STOP_RE.search(text):
                break
            # عنوان قسم (مش عنوان الصفحة) بيحدد سيرفر الأكواد اللي تحته
            if heading.name != "h1" and heading is not section_el:
                section_el = heading
                section_me = bool(ME_RE.search(heading.get_text(" ")))
        for match in CODE_RE.finditer(text):
            code = match.group(1).replace("-", "")
            if not any(c.isdigit() for c in code) or sum(c.isalpha() for c in code) < 2:
                continue
            is_me = section_me or bool(ME_RE.search(_block_text(node)))
            found[code] = found.get(code, False) or is_me
    return list(found.items())


def fetch_codes(url):
    resp = requests.get(url, headers=HEADERS, timeout=25)
    resp.raise_for_status()
    return extract_codes(resp.text)


def load_sources():
    """يرجّع [(الرابط, رسمي؟)] من sources.txt."""
    if SOURCES_FILE.exists():
        sources = []
        for line in SOURCES_FILE.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            trusted = bool(TRUSTED_PREFIX.match(line))
            sources.append((TRUSTED_PREFIX.sub("", line).strip(), trusted))
        if sources:
            return sources
    return list(DEFAULT_SOURCES)


def keep_code(is_me, trusted):
    return trusted or is_me or not ONLY_ME


def source_name(url):
    if "youtube.com/feeds" in url:
        return "يوتيوب Garena MENA" if url == MENA_YOUTUBE_FEED else "يوتيوب"
    host = urlparse(url).netloc.replace("www.", "")
    if host == "t.me":
        return "t.me/" + urlparse(url).path.rstrip("/").split("/")[-1]
    return host


# ------------------------------------------------------- حفظ الحالة (state)
# أرقام المشتركين بتنحفظ مشفّرة بمفتاح مشتق من توكن البوت،
# عشان لو المستودع على GitHub عام ما حدا يشوف أرقام إخوتك.
def _key(token):
    return hashlib.sha256(("ff-codes-bot:" + token).encode()).digest()


def _stream(key, nonce, length):
    out = bytearray()
    counter = 0
    while len(out) < length:
        out += hashlib.sha256(key + nonce + counter.to_bytes(8, "big")).digest()
        counter += 1
    return bytes(out[:length])


def seal(obj, token):
    key = _key(token)
    nonce = secrets.token_bytes(16)
    data = json.dumps(obj).encode()
    ct = bytes(a ^ b for a, b in zip(data, _stream(key, nonce, len(data))))
    tag = hmac.new(key, nonce + ct, hashlib.sha256).digest()[:16]
    return base64.b64encode(nonce + tag + ct).decode()


def unseal(blob, token):
    try:
        raw = base64.b64decode(blob)
        nonce, tag, ct = raw[:16], raw[16:32], raw[32:]
        key = _key(token)
        good = hmac.new(key, nonce + ct, hashlib.sha256).digest()[:16]
        if not hmac.compare_digest(tag, good):
            return None
        data = bytes(a ^ b for a, b in zip(ct, _stream(key, nonce, len(ct))))
        return json.loads(data)
    except Exception:
        return None


def load_state(token):
    state = {"seen": {}, "current": [], "warm": [], "offset": 0, "subs_blob": ""}
    if STATE_FILE.exists():
        try:
            state.update(json.loads(STATE_FILE.read_text(encoding="utf-8")))
        except ValueError:
            log("⚠️ state.json خربان، ببلّش من جديد")
    subs = []
    if state.get("subs_blob") and token:
        subs = unseal(state["subs_blob"], token)
        if subs is None:
            log("⚠️ ما قدرت أفك قائمة المشتركين (تغيّر التوكن؟) – لازم يضغطوا /start من جديد")
            subs = []
    state["subs"] = subs
    state["_subs_loaded"] = list(subs)
    return state


def save_state(state, token):
    out = {k: v for k, v in state.items() if not k.startswith("_") and k != "subs"}
    if state["subs"] != state["_subs_loaded"]:
        out["subs_blob"] = seal(state["subs"], token) if state["subs"] else ""
        state["_subs_loaded"] = list(state["subs"])
        state["subs_blob"] = out["subs_blob"]
    out["seen"] = dict(sorted(out["seen"].items()))
    STATE_FILE.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


# ------------------------------------------------------------------ تلجرام
class TelegramError(Exception):
    def __init__(self, code, description, retry_after=None):
        super().__init__(f"{code}: {description}")
        self.code = code
        self.description = description or ""
        self.retry_after = retry_after


class Telegram:
    def __init__(self, token):
        self.base = f"https://api.telegram.org/bot{token}/"

    def call(self, method, **params):
        wait = params.get("timeout", 0)
        resp = requests.post(self.base + method, json=params, timeout=wait + 20)
        try:
            data = resp.json()
        except ValueError:
            raise TelegramError(resp.status_code, resp.text[:200])
        if not data.get("ok"):
            retry = (data.get("parameters") or {}).get("retry_after")
            raise TelegramError(data.get("error_code"), data.get("description"), retry)
        return data["result"]


REDEEM_BUTTON = {"inline_keyboard": [[{"text": "🎁 افتح موقع الاستبدال", "url": REDEEM_URL}]]}


def send(tg, state, chat_id, text, button=True):
    """يبعت رسالة. لو الشخص حاظر البوت بنشيله من القائمة."""
    params = {
        "chat_id": chat_id,
        "text": text,
        "parse_mode": "HTML",
        "link_preview_options": {"is_disabled": True},
    }
    if button:
        params["reply_markup"] = REDEEM_BUTTON
    for _ in range(3):
        try:
            tg.call("sendMessage", **params)
            return True
        except TelegramError as err:
            if err.code == 429 and err.retry_after:
                time.sleep(err.retry_after + 1)
                continue
            if err.code == 403 or "chat not found" in err.description.lower():
                if chat_id in state["subs"]:
                    state["subs"].remove(chat_id)
                    log(f"شلت مشترك ما عاد يستقبل ({chat_id})")
                return False
            log(f"⚠️ ما انبعتت الرسالة لـ {chat_id}: {err}")
            return False
        except requests.RequestException as err:
            log(f"⚠️ مشكلة اتصال بتلجرام: {err}")
            time.sleep(3)
    return False


def codes_block(codes):
    shown = codes[:MAX_CODES_SHOWN]
    lines = [f"<code>{c}</code>" for c in shown]
    if len(codes) > len(shown):
        lines.append(f"… و{len(codes) - len(shown)} كمان")
    return "\n".join(lines)


def current_codes_text(state):
    if not state["current"]:
        return "ما في أكواد بالقائمة هسة، أول ما ينزل كود ببعتلك 👌"
    return (
        "🗂 <b>أكواد الشرق الأوسط الموجودة هسة</b> (ممكن بعضها يكون خلص):\n\n"
        + codes_block(state["current"])
        + "\n\n👆 اضغط على الكود عشان ينسخ."
    )


HELP_TEXT = (
    "الأوامر:\n"
    "/codes – الأكواد الموجودة هسة\n"
    "/stop – وقّف الإشعارات\n"
    "/start – شغّل الإشعارات"
)


def handle_updates(tg, state, timeout=0):
    try:
        updates = tg.call(
            "getUpdates",
            offset=state["offset"],
            timeout=timeout,
            allowed_updates=["message", "my_chat_member"],
        )
    except (TelegramError, requests.RequestException) as err:
        log(f"⚠️ ما قدرت أقرأ رسائل البوت: {err}")
        if isinstance(err, TelegramError) and err.code == 401:
            raise SystemExit("❌ توكن البوت غلط. تأكد من BOT_TOKEN.")
        return

    for upd in updates:
        state["offset"] = upd["update_id"] + 1

        member = upd.get("my_chat_member")
        if member:
            status = member["new_chat_member"]["status"]
            chat_id = member["chat"]["id"]
            if status in ("kicked", "left") and chat_id in state["subs"]:
                state["subs"].remove(chat_id)
                log(f"مشترك حظر البوت أو طلعه من الجروب ({chat_id})")
            continue

        msg = upd.get("message")
        if not msg or "text" not in msg:
            continue
        chat = msg["chat"]
        chat_id = chat["id"]
        is_private = chat.get("type") == "private"
        word = msg["text"].strip().split()[0] if msg["text"].strip() else ""
        cmd = word.split("@")[0].lower()

        if cmd == "/start":
            if chat_id not in state["subs"]:
                state["subs"].append(chat_id)
                log(f"✅ مشترك جديد ({chat_id})")
            name = (msg.get("from") or {}).get("first_name", "")
            name = name.replace("<", "").replace(">", "").replace("&", "")
            send(tg, state, chat_id,
                 f"أهلاً {name}! 👋\n"
                 "اشتركت ✅ – أول ما ينزل كود فري فاير جديد لسيرفر الشرق الأوسط رح يوصلك إشعار 🔥\n\n"
                 + current_codes_text(state) + "\n\n" + HELP_TEXT)
        elif cmd == "/stop":
            if chat_id in state["subs"]:
                state["subs"].remove(chat_id)
            send(tg, state, chat_id, "تمام، وقّفت الإشعارات 👍\nإذا بدك ترجعها ابعت /start", button=False)
        elif cmd == "/codes":
            send(tg, state, chat_id, current_codes_text(state))
        elif cmd == "/id":
            send(tg, state, chat_id,
                 f"رقم هالمحادثة (chat_id):\n<code>{chat_id}</code>\n👆 اضغط عليه عشان ينسخ",
                 button=False)
        elif is_private:
            send(tg, state, chat_id, HELP_TEXT, button=False)


# ----------------------------------------------------------- فحص المواقع
def check_sources(tg, state, dry_run=False):
    found = {}          # code -> source name
    fresh = []          # أكواد جديدة لازم نبعتها
    fakes = []
    any_ok = False
    today = datetime.now(timezone.utc).date().isoformat()

    for url, trusted in load_sources():
        name = source_name(url)
        try:
            pairs = fetch_codes(url)
        except Exception as err:
            log(f"❌ {name}: {err}")
            continue
        any_ok = True
        first_time = url not in state["warm"]
        codes = [c for c, is_me in pairs if keep_code(is_me, trusted)]
        log(f"🔎 {name}: {len(pairs)} كود، منهم {len(codes)} للشرق الأوسط"
            + (" (رسمي)" if trusted else "")
            + (" (أول مرة – بحفظهم بدون إشعار)" if first_time else ""))

        for code in codes:
            if SKIP_FAKE and looks_fake(code):
                if code not in fakes:
                    fakes.append(code)
                state["seen"].setdefault(code, today)
                continue
            found.setdefault(code, name)
            if code not in state["seen"]:
                state["seen"][code] = today
                if not first_time:
                    fresh.append(code)
        if first_time:
            state["warm"].append(url)

    if fakes:
        log(f"🚫 تجاهلت {len(fakes)} كود شكلهم مزيف: {', '.join(fakes)}")
    if not any_ok:
        log("⚠️ ولا موقع اشتغل هالمرة")
        return []

    state["current"] = fresh + [c for c in found if c not in fresh]

    # ننسى الأكواد القديمة كثير عشان الملف ما يكبر
    cutoff = (datetime.now(timezone.utc) - timedelta(days=KEEP_DAYS)).date().isoformat()
    for code, day in list(state["seen"].items()):
        if day < cutoff and code not in found:
            del state["seen"][code]

    if fresh:
        log(f"🔥 أكواد جديدة: {', '.join(fresh)}")
        if not dry_run:
            notify(tg, state, fresh, found)
    else:
        log("ما في أكواد جديدة")
    return fresh


def notify(tg, state, fresh, found):
    if len(fresh) == 1:
        title = "🔥 <b>نزل كود فري فاير جديد لسيرفر الشرق الأوسط!</b>"
    else:
        title = f"🔥 <b>نزلت {len(fresh)} أكواد جديدة لسيرفر الشرق الأوسط!</b>"
    sources = sorted({found[c] for c in fresh})
    text = (
        f"{title}\n\n{codes_block(fresh)}\n\n"
        "👆 اضغط على الكود عشان ينسخ، وحطه بموقع الاستبدال بسرعة قبل ما يخلص ⏳\n"
        f"📍 المصدر: {'، '.join(sources)}"
    )
    sent = 0
    for chat_id in list(state["subs"]):
        if send(tg, state, chat_id, text):
            sent += 1
        time.sleep(0.05)
    log(f"📨 انبعت الإشعار لـ {sent} شخص")


# -------------------------------------------------------------------- main
def main():
    parser = argparse.ArgumentParser(description="بوت أكواد فري فاير")
    parser.add_argument("--once", action="store_true", help="فحص مرة وحدة وبس (لـ GitHub Actions)")
    parser.add_argument("--dry-run", action="store_true", help="جرّب المواقع بدون تلجرام")
    args = parser.parse_args()

    if args.dry_run:
        for url, trusted in load_sources():
            try:
                pairs = fetch_codes(url)
            except Exception as err:
                print(f"❌ {source_name(url)}: {err}")
                continue
            print(f"\n🔎 {source_name(url)}{' (رسمي)' if trusted else ''}: {len(pairs)} كود")
            for code, is_me in pairs:
                notes = []
                if not keep_code(is_me, trusted):
                    notes.append("مش للشرق الأوسط – بتجاهله")
                if looks_fake(code):
                    notes.append("شكله مزيف")
                print("   ", code, "   ".join(notes))
        return

    token = os.getenv("BOT_TOKEN", "").strip()
    if not token:
        sys.exit("❌ لازم تحط توكن البوت في BOT_TOKEN (من @BotFather)")
    tg = Telegram(token)
    state = load_state(token)

    try:
        me = tg.call("getMe")
        log(f"🤖 البوت شغّال: @{me['username']} – عدد المشتركين: {len(state['subs'])}")
    except TelegramError as err:
        sys.exit(f"❌ توكن البوت غلط أو في مشكلة: {err}")

    if args.once:
        check_sources(tg, state)
        handle_updates(tg, state, timeout=0)
        save_state(state, token)
        return

    log(f"بفحص المواقع كل {CHECK_EVERY_MIN} دقائق. وقّفه بـ Ctrl+C")
    last_check = 0.0
    while True:
        try:
            handle_updates(tg, state, timeout=25)
            if time.time() - last_check >= CHECK_EVERY_MIN * 60:
                check_sources(tg, state)
                last_check = time.time()
            save_state(state, token)
        except KeyboardInterrupt:
            save_state(state, token)
            log("وقفت. باي 👋")
            break
        except SystemExit:
            raise
        except Exception as err:
            log(f"⚠️ خطأ: {err} – بجرّب كمان شوي")
            time.sleep(15)


if __name__ == "__main__":
    main()
