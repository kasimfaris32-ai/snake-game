import colorsys
import math
import os
import random
import re
import struct
import time
import wave

from kivy.app import App
from kivy.clock import Clock
from kivy.core.text import Label as CoreLabel
from kivy.core.window import Window
from kivy.graphics import Color, Ellipse, Line, Quad, Rectangle, RoundedRectangle, ScissorPop, ScissorPush, Triangle
from kivy.graphics.texture import Texture
from kivy.metrics import dp
from kivy.properties import BooleanProperty, ListProperty, NumericProperty, StringProperty
from kivy.storage.jsonstore import JsonStore
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.button import Button
from kivy.uix.floatlayout import FloatLayout
from kivy.uix.gridlayout import GridLayout
from kivy.uix.label import Label
from kivy.uix.scrollview import ScrollView
from kivy.uix.slider import Slider
from kivy.uix.textinput import TextInput
from kivy.uix.widget import Widget

# Optional external Arabic shaping libraries (built-in pure-Python fallback is always available)
try:
    import arabic_reshaper as _ext_reshaper
    from bidi.algorithm import get_display as _ext_get_display
    HAS_EXT_ARABIC = True
except Exception:
    HAS_EXT_ARABIC = False

_AR_FORMS = {
    '\u0621': ('\uFE80', '', '', ''),                   # ء
    '\u0622': ('\uFE81', '\uFE82', '', ''),             # آ
    '\u0623': ('\uFE83', '\uFE84', '', ''),             # أ
    '\u0624': ('\uFE85', '\uFE86', '', ''),             # ؤ
    '\u0625': ('\uFE87', '\uFE88', '', ''),             # إ
    '\u0626': ('\uFE89', '\uFE8A', '\uFE8B', '\uFE8C'), # ئ
    '\u0627': ('\uFE8D', '\uFE8E', '', ''),             # ا
    '\u0628': ('\uFE8F', '\uFE90', '\uFE91', '\uFE92'), # ب
    '\u0629': ('\uFE93', '\uFE94', '', ''),             # ة
    '\u062A': ('\uFE95', '\uFE96', '\uFE97', '\uFE98'), # ت
    '\u062B': ('\uFE99', '\uFE9A', '\uFE9B', '\uFE9C'), # ث
    '\u062C': ('\uFE9D', '\uFE9E', '\uFE9F', '\uFEA0'), # ج
    '\u062D': ('\uFEA1', '\uFEA2', '\uFEA3', '\uFEA4'), # ح
    '\u062E': ('\uFEA5', '\uFEA6', '\uFEA7', '\uFEA8'), # خ
    '\u062F': ('\uFEA9', '\uFEAA', '', ''),             # د
    '\u0630': ('\uFEAB', '\uFEAC', '', ''),             # ذ
    '\u0631': ('\uFEAD', '\uFEAE', '', ''),             # ر
    '\u0632': ('\uFEAF', '\uFEB0', '', ''),             # ز
    '\u0633': ('\uFEB1', '\uFEB2', '\uFEB3', '\uFEB4'), # س
    '\u0634': ('\uFEB5', '\uFEB6', '\uFEB7', '\uFEB8'), # ش
    '\u0635': ('\uFEB9', '\uFEBA', '\uFEBB', '\uFEBC'), # ص
    '\u0636': ('\uFEBD', '\uFEBE', '\uFEBF', '\uFEC0'), # ض
    '\u0637': ('\uFEC1', '\uFEC2', '\uFEC3', '\uFEC4'), # ط
    '\u0638': ('\uFEC5', '\uFEC6', '\uFEC7', '\uFEC8'), # ظ
    '\u0639': ('\uFEC9', '\uFECA', '\uFECB', '\uFECC'), # ع
    '\u063A': ('\uFECD', '\uFECE', '\uFECF', '\uFED0'), # غ
    '\u0640': ('\u0640', '\u0640', '\u0640', '\u0640'), # ـ
    '\u0641': ('\uFED1', '\uFED2', '\uFED3', '\uFED4'), # ف
    '\u0642': ('\uFED5', '\uFED6', '\uFED7', '\uFED8'), # ق
    '\u0643': ('\uFED9', '\uFEDA', '\uFEDB', '\uFEDC'), # ك
    '\u0644': ('\uFEDD', '\uFEDE', '\uFEDF', '\uFEE0'), # ل
    '\u0645': ('\uFEE1', '\uFEE2', '\uFEE3', '\uFEE4'), # م
    '\u0646': ('\uFEE5', '\uFEE6', '\uFEE7', '\uFEE8'), # ن
    '\u0647': ('\uFEE9', '\uFEEA', '\uFEEB', '\uFEEC'), # ه
    '\u0648': ('\uFEED', '\uFEEE', '', ''),             # و
    '\u0649': ('\uFEEF', '\uFEF0', '', ''),             # ى
    '\u064A': ('\uFEF1', '\uFEF2', '\uFEF3', '\uFEF4'), # ي
}

_LAM_ALEF = {
    '\u0622': ('\uFEF5', '\uFEF6'), # لآ
    '\u0623': ('\uFEF7', '\uFEF8'), # لأ
    '\u0625': ('\uFEF9', '\uFEFA'), # لإ
    '\u0627': ('\uFEFB', '\uFEFC'), # لا
}

_DIACRITICS_RE = re.compile(r'[\u064B-\u065F\u0670]')
_LTR_RUN_RE = re.compile(r'[A-Za-z0-9][A-Za-z0-9._+\-%]*(?: [A-Za-z0-9][A-Za-z0-9._+\-%]*)*')


def _is_arabic(ch):
    return '\u0600' <= ch <= '\u06FF' or '\u0750' <= ch <= '\u077F' or '\uFE70' <= ch <= '\uFEFF'


def _builtin_shape_arabic(text):
    clean = _DIACRITICS_RE.sub('', text)
    chars = list(clean)
    n = len(chars)
    out = []
    i = 0
    while i < n:
        ch = chars[i]
        if ch not in _AR_FORMS:
            out.append(ch)
            i += 1
            continue

        prev_connects = False
        if i > 0 and chars[i - 1] in _AR_FORMS:
            prev_forms = _AR_FORMS[chars[i - 1]]
            prev_connects = bool(prev_forms[2])

        if ch == '\u0644' and i + 1 < n and chars[i + 1] in _LAM_ALEF:
            lig = _LAM_ALEF[chars[i + 1]]
            out.append(lig[1] if prev_connects else lig[0])
            i += 2
            continue

        forms = _AR_FORMS[ch]
        next_connects = False
        if i + 1 < n and chars[i + 1] in _AR_FORMS:
            next_forms = _AR_FORMS[chars[i + 1]]
            next_connects = bool(next_forms[1])

        can_prev = prev_connects and bool(forms[1])
        can_next = next_connects and bool(forms[2])

        if can_prev and can_next and forms[3]:
            out.append(forms[3])
        elif can_prev and forms[1]:
            out.append(forms[1])
        elif can_next and forms[2]:
            out.append(forms[2])
        else:
            out.append(forms[0])
        i += 1
    return ''.join(out)


def _builtin_bidi_rtl(line):
    shaped = _builtin_shape_arabic(line)
    tokens = []
    idx = 0
    for m in _LTR_RUN_RE.finditer(shaped):
        if m.start() > idx:
            seg = shaped[idx:m.start()].translate(str.maketrans('()[]', ')(]['))
            tokens.append(('rtl', seg[::-1]))
        tokens.append(('ltr', m.group(0)))
        idx = m.end()
    if idx < len(shaped):
        seg = shaped[idx:].translate(str.maketrans('()[]', ')(]['))
        tokens.append(('rtl', seg[::-1]))
    tokens.reverse()
    return ''.join(val for _, val in tokens)


def fix_ar(text):
    if not text:
        return text
    if not any(_is_arabic(ch) for ch in text):
        return text
    # Android NotoNaskhArabic-Regular.ttf lacks Latin/ASCII punctuation like ()-•%.
    # Replace them with safe Arabic/space equivalents (keeping digits and ':').
    text = text.replace('•', ' ').replace('-', ':').replace('(', ' ').replace(')', ' ').replace('.', '').replace('%', ' بالمئة')
    if HAS_EXT_ARABIC:
        try:
            shaped = _ext_get_display(_ext_reshaper.reshape(text))
        except Exception:
            shaped = '\n'.join(_builtin_bidi_rtl(line) for line in text.split('\n'))
    else:
        shaped = '\n'.join(_builtin_bidi_rtl(line) for line in text.split('\n'))
    return shaped


def find_arabic_font():
    here = os.path.dirname(os.path.abspath(__file__))
    candidates = [
        os.path.join(here, 'arabic.ttf'),
        os.path.join(here, 'NotoNaskhArabic-Regular.ttf'),
        os.path.join(here, 'Cairo-Regular.ttf'),
        '/system/fonts/NotoNaskhArabic-Regular.ttf',
        '/system/fonts/NotoSansArabic-Regular.ttf',
        '/system/fonts/DroidNaskh-Regular.ttf',
        '/system/fonts/Roboto-Regular.ttf',
        '/usr/share/fonts/truetype/noto/NotoNaskhArabic-Regular.ttf',
        '/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf',
        '/usr/share/fonts/truetype/freefont/FreeSans.ttf',
    ]
    for path in candidates:
        if os.path.exists(path):
            return path
    return None


ARABIC_FONT = find_arabic_font()


STRINGS = {
    'en': {
        'title': 'SNAKE ARENA',
        'score': 'Score',
        'best': 'Best',
        'coins': 'Coins',
        'coins_unit': 'coins',
        'time': 'Time',
        'combo': 'Combo',
        'kills': 'Kills',
        'pause': 'Pause',
        'resume': 'Resume',
        'shop': 'Shop',
        'stats': 'Stats',
        'settings': 'Settings',
        'menu': 'Menu',
        'close': 'Close',
        'done': 'Done',
        'buy': 'Buy',
        'use': 'Use',
        'equipped': 'Equipped',
        'active': 'Active',
        'owned': 'Owned',
        'cancel': 'Cancel',
        'game_mode': 'GAME MODE',
        'choose_diff': 'CHOOSE DIFFICULTY',
        'play': 'PLAY',
        'continue_saved': 'Continue Saved',
        'settings_title': 'SETTINGS',
        'music_vol': 'Music Volume',
        'music_track': 'Music Track',
        'mt_classic': 'Classic',
        'mt_action': 'Action',
        'mt_calm': 'Calm',
        'tab_trails': 'Trails',
        'tr_none': 'None',
        'tr_spark': 'Fire Spark',
        'tr_stars': 'Golden Stars',
        'tr_frost': 'Ice Frost',
        'tr_rainbow': 'Prism Trail',
        'daily_reward': 'Daily Gift',
        'daily_claimed': 'Claimed Today',
        'pad_side': 'Arrow Side',
        'ps_left': 'Left',
        'ps_right': 'Right',
        'pad_size': 'Arrow Size',
        'psz_small': 'Small',
        'psz_normal': 'Normal',
        'psz_large': 'Large',
        'rank_lbl': 'Rank',
        'stage_lbl': 'STAGE',
        'sound_on': 'Sound: On',
        'sound_off': 'Sound: Off',
        'graphics': 'Graphics',
        'frame_rate': 'Frame Rate',
        'controls': 'Controls',
        'language': 'Language',
        'reset_game': 'Reset Entire Game',
        'reset_title': 'RESET ALL DATA',
        'reset_warn': 'This will erase all coins, best score,\nskins, themes, stats, achievements,\nand saved games back to zero.',
        'reset_confirm': 'Confirm Reset',
        'reset_done': 'Game reset to default!',
        'shop_title': 'SHOP',
        'snake_styles': 'Snake Styles',
        'themes': 'Themes',
        'stats_title': 'STATS & ACHIEVEMENTS',
        'games': 'Games',
        'fruits': 'Fruits',
        'longest': 'Longest',
        'max_combo': 'Max Combo',
        'shield_breaks': 'Shield Breaks',
        'golden': 'Golden',
        'done_badge': 'DONE',
        'game_over': 'GAME OVER',
        'times_up': "TIME'S UP!",
        'play_again': 'Play Again',
        'main_menu': 'Main Menu',
        'exit_app': 'Exit App',
        'save_menu': 'Save & Main Menu',
        'restart': 'Restart',
        'end_run': 'End Run',
        'paused_title': 'PAUSED',
        'mode_classic': 'Classic',
        'mode_wrap': 'No Walls',
        'mode_time_attack': 'Time 60s',
        'mode_maze': 'Maze',
        'mode_arena': 'Worm Arena (Big World)',
        'mode_arena_short': 'Arena',
        'diff_easy': 'EASY',
        'diff_normal': 'NORMAL',
        'diff_hard': 'HARD',
        'q_low': 'Low',
        'q_normal': 'Normal',
        'q_high': 'High',
        'c_arrows': 'Arrows',
        'c_swipe': 'Swipe',
        'c_both': 'Both',
        'pw_shield': 'Shield',
        'pw_boost': 'x2 Points',
        'pw_magnet': 'Magnet',
        'skin_green': 'Classic Viper',
        'skin_blue': 'Sea Dragon',
        'skin_red': 'Cyber Mech',
        'skin_gold': 'Royal King',
        'skin_ninja': 'Shadow Ninja',
        'skin_rainbow': 'Star Orb',
        'theme_forest': 'Forest',
        'theme_desert': 'Desert',
        'theme_neon': 'Neon Night',
        'theme_ice': 'Arctic Ice',
        'ach_score_100_t': 'Rising Snake',
        'ach_score_100_d': 'Score 100 in a run',
        'ach_score_300_t': 'Master Slither',
        'ach_score_300_d': 'Score 300 in a run',
        'ach_fruits_25_t': 'Fruit Lover',
        'ach_fruits_25_d': 'Eat 25 fruits total',
        'ach_combo_4_t': 'Combo King',
        'ach_combo_4_d': 'Reach a x4 combo',
        'ach_shield_3_t': 'Wall Breaker',
        'ach_shield_3_d': 'Break 3 obstacles with Shield',
        'ach_golden_3_t': 'Gold Hunter',
        'ach_golden_3_d': 'Eat 3 Golden Fruits',
        'ach_unlocked': 'Achievement',
        'tab_achievements': 'Badges',
        'tab_quests': 'Daily Quests',
        'tab_leaderboard': 'Top 5',
        'claim': 'Claim',
        'claimed': 'Claimed',
        'player_name': 'Player Name',
        'default_player': 'Player',
        'dash': 'DASH',
        'no_records': 'No records yet for this mode',
        'q_kills_t': 'Worm Hunter',
        'q_kills_d': 'Defeat 3 enemy worms',
        'q_fruits_t': 'Big Appetite',
        'q_fruits_d': 'Eat 15 fruits or orbs',
        'q_score_t': 'High Climber',
        'q_score_d': 'Reach score 150 in a run',
        'quest_claimed': 'Quest Reward',
        'length_lbl': 'Len',
        'orientation': 'Screen Rotation',
        'o_portrait': 'Portrait',
        'o_landscape': 'Landscape',
        'o_auto': 'Auto',
        'tab_upgrades': 'Upgrades',
        'upg_shield_t': 'Shield Time',
        'upg_shield_d': 'Plus 1.5s shield duration per level',
        'upg_stamina_t': 'Dash Energy',
        'upg_stamina_d': 'Faster stamina recharge per level',
        'upg_magnet_t': 'Magnet Time',
        'upg_magnet_d': 'Plus 1.5s magnet duration per level',
        'lvl_lbl': 'Lv',
        'max_lvl': 'MAX',
        'best_kills': 'Best Kills',
        'mute_on': 'SFX',
        'mute_off': 'Muted',
        'z_close': 'Close',
        'z_normal': 'Normal',
        'z_wide': 'Wide',
        'z_ultra': 'Ultra',
    },
    'ar': {
        'title': 'ساحة الأفعى',
        'score': 'النقاط',
        'best': 'الأفضل',
        'coins': 'العملات',
        'coins_unit': 'عملة',
        'time': 'الوقت',
        'combo': 'كومبو',
        'kills': 'القتلى',
        'pause': 'إيقاف',
        'resume': 'متابعة',
        'shop': 'المتجر',
        'stats': 'الإحصائيات',
        'settings': 'الإعدادات',
        'menu': 'القائمة',
        'close': 'إغلاق',
        'done': 'تم',
        'buy': 'شراء',
        'use': 'استخدام',
        'equipped': 'مستخدم',
        'active': 'مفعل',
        'owned': 'مملوك',
        'cancel': 'إلغاء',
        'game_mode': 'وضع اللعب',
        'choose_diff': 'اختر مستوى الصعوبة',
        'play': 'ابدأ',
        'continue_saved': 'متابعة اللعب المحفوظ',
        'settings_title': 'الإعدادات',
        'music_vol': 'مستوى الموسيقى',
        'music_track': 'الموسيقى',
        'mt_classic': 'كلاسيك',
        'mt_action': 'حماس',
        'mt_calm': 'هادئ',
        'tab_trails': 'الآثار',
        'tr_none': 'بدون أثر',
        'tr_spark': 'شرار ناري',
        'tr_stars': 'نجوم ذهبية',
        'tr_frost': 'جليد لامع',
        'tr_rainbow': 'أثر قوس قزح',
        'daily_reward': 'هدية اليوم',
        'daily_claimed': 'تم الاستلام اليوم',
        'pad_side': 'جهة الأسهم',
        'ps_left': 'يسار',
        'ps_right': 'يمين',
        'pad_size': 'حجم الأسهم',
        'psz_small': 'صغير',
        'psz_normal': 'متوسط',
        'psz_large': 'كبير',
        'rank_lbl': 'المركز',
        'stage_lbl': 'مرحلة',
        'sound_on': 'الصوت: يعمل',
        'sound_off': 'الصوت: متوقف',
        'graphics': 'جودة الرسوميات',
        'frame_rate': 'معدل الإطارات',
        'controls': 'طريقة التحكم',
        'language': 'اللغة',
        'reset_game': 'تصفير اللعبة كاملة',
        'reset_title': 'إعادة ضبط اللعبة',
        'reset_warn': 'سيتم حذف جميع العملات وأعلى نتيجة\nوالمظاهر والبيئات والإحصائيات\nوالإنجازات والحفظ والبدء من الصفر',
        'reset_confirm': 'تأكيد التصفير',
        'reset_done': 'تم تصفير اللعبة بالكامل',
        'shop_title': 'المتجر',
        'snake_styles': 'مظاهر الأفعى',
        'themes': 'الخلفيات والبيئات',
        'stats_title': 'الإحصائيات والإنجازات',
        'games': 'الجولات',
        'fruits': 'الفواكه',
        'longest': 'الأطول',
        'max_combo': 'أعلى كومبو',
        'shield_breaks': 'كسر بالدرع',
        'golden': 'الذهبية',
        'done_badge': 'مكتمل',
        'game_over': 'انتهت اللعبة',
        'times_up': 'انتهى الوقت',
        'play_again': 'العب مجددا',
        'main_menu': 'القائمة الرئيسية',
        'exit_app': 'خروج',
        'save_menu': 'حفظ والعودة للقائمة',
        'restart': 'إعادة الجولة',
        'end_run': 'إنهاء الجولة',
        'paused_title': 'اللعبة متوقفة',
        'mode_classic': 'كلاسيك',
        'mode_wrap': 'بدون جدران',
        'mode_time_attack': 'سباق 60ث',
        'mode_maze': 'متاهة',
        'mode_arena': 'ساحة الدود: عالم كبير',
        'mode_arena_short': 'ساحة الدود',
        'diff_easy': 'سهل',
        'diff_normal': 'متوسط',
        'diff_hard': 'صعب',
        'q_low': 'منخفضة',
        'q_normal': 'متوسطة',
        'q_high': 'مرتفعة',
        'c_arrows': 'أسهم',
        'c_swipe': 'سحب',
        'c_both': 'الاثنين',
        'pw_shield': 'درع',
        'pw_boost': 'ضعف النقاط',
        'pw_magnet': 'مغناطيس',
        'skin_green': 'الأفعى الكلاسيكية',
        'skin_blue': 'تنين البحر',
        'skin_red': 'الآلي المدرع',
        'skin_gold': 'الملك الذهبي',
        'skin_ninja': 'نينجا الظل',
        'skin_rainbow': 'نجمة الكون',
        'theme_forest': 'الغابة',
        'theme_desert': 'الصحراء',
        'theme_neon': 'ليل نيون',
        'theme_ice': 'الجليد',
        'ach_score_100_t': 'أفعى صاعدة',
        'ach_score_100_d': 'سجل 100 نقطة في جولة',
        'ach_score_300_t': 'سيد الأفاعي',
        'ach_score_300_d': 'سجل 300 نقطة في جولة',
        'ach_fruits_25_t': 'محب الفواكه',
        'ach_fruits_25_d': 'كل 25 فاكهة إجمالا',
        'ach_combo_4_t': 'ملك الكومبو',
        'ach_combo_4_d': 'صل إلى كومبو 4 أضعاف',
        'ach_shield_3_t': 'محطم الجدران',
        'ach_shield_3_d': 'اكسر 3 عوائق بالدرع',
        'ach_golden_3_t': 'صياد الذهب',
        'ach_golden_3_d': 'كل 3 فواكه ذهبية',
        'ach_unlocked': 'إنجاز جديد',
        'tab_achievements': 'الإنجازات',
        'tab_quests': 'المهام اليومية',
        'tab_leaderboard': 'أفضل 5',
        'claim': 'استلام',
        'claimed': 'تم الاستلام',
        'player_name': 'اسم اللاعب',
        'default_player': 'اللاعب',
        'dash': 'تسريع',
        'no_records': 'لا توجد نتائج مسجلة لهذا الوضع بعد',
        'q_kills_t': 'صائد الديدان',
        'q_kills_d': 'اقض على 3 ديدان معادية',
        'q_fruits_t': 'جامع النقاط',
        'q_fruits_d': 'اجمع 15 فاكهة أو نقطة',
        'q_score_t': 'القمة',
        'q_score_d': 'صل إلى نتيجة 150 في جولة',
        'quest_claimed': 'مكافأة المهمة',
        'length_lbl': 'الطول',
        'orientation': 'تدوير الشاشة',
        'o_portrait': 'عمودي',
        'o_landscape': 'أفقي',
        'o_auto': 'تلقائي',
        'tab_upgrades': 'ترقيات',
        'upg_shield_t': 'مدة الدرع',
        'upg_shield_d': 'زيادة مدة الدرع مع كل مستوى',
        'upg_stamina_t': 'طاقة التسرع',
        'upg_stamina_d': 'شحن أسرع لطاقة التسرع مع كل مستوى',
        'upg_magnet_t': 'مدة المغناطيس',
        'upg_magnet_d': 'زيادة مدة المغناطيس مع كل مستوى',
        'lvl_lbl': 'مستوى',
        'max_lvl': 'الأقصى',
        'best_kills': 'أعلى قتلى',
        'mute_on': 'الصوت',
        'mute_off': 'مكتوم',
        'z_close': 'قريب',
        'z_normal': 'عادي',
        'z_wide': 'واسع',
        'z_ultra': 'واسع جداً',
    },
}

COLS = 20
ROWS = 24
ARENA_W = 56
ARENA_H = 56
ARENA_BOT_COUNT = 7
ARENA_ORB_TARGET = 70
ARENA_ORB_MAX = 110
MAX_PARTICLES = 45
MAX_POPUPS = 10
ORIENTATIONS = ('portrait', 'landscape', 'auto')
MUSIC_TRACKS = ('classic', 'action', 'calm')
PAD_SIDES = ('left', 'right')
PAD_SIZES = ('small', 'normal', 'large')
PAD_SIZE_DP = {'small': 124, 'normal': 146, 'large': 170}
DAILY_REWARDS = (25, 40, 60, 80, 110, 150, 220)
TRAILS = {
    'none': {'price': 0, 'color': (0.55, 0.65, 0.72, 1)},
    'spark': {'price': 80, 'color': (1.0, 0.62, 0.16, 1)},
    'stars': {'price': 140, 'color': (1.0, 0.94, 0.35, 1)},
    'frost': {'price': 180, 'color': (0.45, 0.92, 1.0, 1)},
    'rainbow': {'price': 280, 'color': (0.95, 0.35, 0.85, 1)},
}
ZOOM_CYCLE = ('1x', '1.5x', '2x', '0.5x')
ZOOM_SCALES = {
    '1x': 1.0,
    '1.5x': 0.74,
    '2x': 0.56,
    '0.5x': 1.28,
}

RATE = 11025
DIFFS = {'easy': (0.27, 0.09), 'normal': (0.18, 0.07), 'hard': (0.13, 0.05)}
DIFF_COLORS = {
    'easy': (0.14, 0.68, 0.38, 1),
    'normal': (0.86, 0.56, 0.12, 1),
    'hard': (0.84, 0.24, 0.26, 1),
}
MODES = ('classic', 'wrap', 'time_attack', 'maze', 'arena')
GRID_MODES = ('classic', 'wrap', 'time_attack', 'maze')
QUALITIES = ('low', 'normal', 'high')
FPS_OPTIONS = (60, 90)
CONTROL_MODES = ('arrows', 'swipe', 'both')
LANG_OPTIONS = ('en', 'ar')

UI_CARD_BG = (0.07, 0.11, 0.14, 0.96)
UI_CARD_BORDER = (0.25, 0.80, 0.58, 0.85)
UI_ROW_BG = (0.12, 0.17, 0.21, 0.92)
UI_PILL_BG = (0.09, 0.14, 0.18, 0.92)
UI_PRIMARY = (0.14, 0.70, 0.44, 1)
