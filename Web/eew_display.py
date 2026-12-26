"""
eew_display.py - テレビ風 緊急地震速報ディスプレイ (PyQt6)

・設定地域(都道府県／市区町村)で、設定した震度以上が予想されるときだけテレビ風UIを表示
    判定 = 気象庁の予想震度(地域リスト) と 震源・規模からの概算震度 の大きい方
・緊急地震速報が出ていないときの画面（優先順）
    1) 津波情報が発表中なら NHK風の津波予報区マップ（大津波警報=紫／津波警報=赤／津波注意報=黄）
       既定では、緊急地震速報・直近の地震・待機のどの画面でも、右下の小パネルとして常に重ねて表示
       （右クリック →「津波情報の更新時に画面いっぱいに表示」をオンにすると、従来の全画面表示）
    2) それ以外は 直近の地震（NHK風の震度マップ。最大震度・各地の震度・震源・津波の有無）
    3) 情報がまだ無ければ黒い画面「緊急地震速報は発表されていません。」
・受信ログは画面に出さず、右クリックメニューの「ログ…」から確認
・速報の受信音を鳴らす（音声ファイルは差し替え可能）
・配色・レイアウトは共有画像から実測した値

必要: pip install PyQt6    （このファイル1つだけで動作。地図データも埋め込み済み）
音声(任意): eew_sound.wav / .mp3 / .ogg をこのファイル(exe)と同じフォルダに置く、
            または 右クリック→サウンド→音声ファイルを選択。無ければ内蔵の汎用警告音。

操作: 右クリックメニュー（地域・震度・サウンド・テスト・ログ・全画面・最前面・終了）
      ドラッグ=移動 / ダブルクリック=全画面 / 右下ドラッグ=サイズ変更
      キー: F=全画面 / Esc=解除 / T=テスト / C=クリア / Q=終了

exe化: py2exe_builder.py で本ファイルを選び「コンソールを表示しない」にチェック → 作成
       または  pyinstaller --onefile --noconsole --name EEW_Display eew_display.py
"""
import base64
import json
import math
import os
import struct
import sys
import tempfile
import time
import unicodedata
import wave
import zlib
from collections import deque
from datetime import datetime, timedelta
from functools import partial

from PyQt6.QtCore import Qt, QTimer, QPointF, QRectF, QUrl
from PyQt6.QtGui import (QAction, QActionGroup, QBrush, QColor, QDesktopServices, QFont,
                         QLinearGradient, QPainter, QPainterPath, QPen, QPolygonF, QTransform)
from PyQt6.QtNetwork import QAbstractSocket, QNetworkAccessManager, QNetworkReply, QNetworkRequest
from PyQt6.QtWebSockets import QWebSocket
from PyQt6.QtWidgets import (QApplication, QComboBox, QCompleter, QDialog, QDialogButtonBox,
                             QFileDialog, QFormLayout, QHBoxLayout, QMenu, QPlainTextEdit,
                             QPushButton, QSizeGrip, QVBoxLayout, QWidget)

WS_URL = "wss://api.p2pquake.net/v2/ws"
SANDBOX_WS = "wss://api-realtime-sandbox.p2pquake.net/v2/ws"   # テスト配信
HISTORY_URL = "https://api.p2pquake.net/v2/history?codes=556&limit=100"
CLEAR_AFTER_MS = 5 * 60 * 1000
SANDBOX_CLEAR_MS = 25 * 1000        # サンドボックスは約30秒ごとに次の情報が来るため短めに戻す
FONT = "Yu Gothic UI"
HISTORY_551 = "https://api.p2pquake.net/v2/history?codes=551&limit=30"   # 地震情報
HISTORY_552 = "https://api.p2pquake.net/v2/history?codes=552&limit=20"   # 津波予報
REFRESH_MS = 30 * 1000                # 地震・津波情報を取り直す間隔（取りこぼし対策）
TSUNAMI_STALE_H = 36                # 解除の情報が来なくても、この時間更新が無ければ津波表示をやめる
TS_PRIORITY_MS = 60 * 1000          # 津波情報の更新後、緊急地震速報より優先して表示する時間
PANEL_MAX_ROWS = 12                 # 最大震度の市町村一覧: 1列に並べる最大の行数（超えると次の列へ）
DEFAULT_WINDOW_SIZE = (960, 540)    # ウィンドウの初期サイズ
TEST_SHOW_MS = 60 * 1000            # テスト表示を自動で戻すまでの時間

# ====================== 配色（共有画像から実測したHEX） ======================
def C(hexstr):
    return QColor(hexstr)

COL_FRAME      = C("#F9FAFA")   # 白い枠
COL_HEAD_TEXT  = C("#FFFBFD")   # 見出し文字（白）
HEAD_GRAD = [(0.00, "#EE5E7C"), (0.31, "#DF536F"), (0.63, "#CC4861"),
             (0.91, "#B93553"), (1.00, "#AD3A5C")]               # 赤の見出し帯 (上→下)
BODY_GRAD = [(0.00, "#3961A4"), (0.25, "#3569B5"), (0.78, "#3666B0"),
             (1.00, "#3A5D9B")]                                   # 青い本体 (上→下)
COL_HEADLINE   = C("#EBE57B")   # 黄色の見出し文字
COL_AREA_TEXT  = C("#FBFDFF")   # 地域名（白）
SEA_GRAD  = [(0.00, "#928A8F"), (0.03, "#928A8F"), (0.14, "#7D7882"),
             (0.33, "#545179"), (1.00, "#54517A")]                # 海（上が明るい）
COL_LAND       = C("#91868A")   # 陸（対象外）
COL_LAND_EDGE  = C("#A49BA0")
COL_WARN       = C("#FCE52B")   # 警報対象（黄）
COL_WARN_EDGE  = C("#E0B90A")
COL_EPI        = C("#E52D54")   # 震源 ×（芯）
COL_EPI_EDGE   = C("#FFFFFF")   # 震源 ×（縁）
COL_MAP_FRAME  = C("#B0C2D4")

# ====================== 津波マップの配色（NHK風・共有画像から実測） ======================
TS_SEA   = C("#193892")
TS_LAND  = C("#C8C9CC")
TS_EDGE  = C("#2B3063")
TS_FRAME = C("#0F2566")
TS_RANK = {"Unknown": 0, "Watch": 1, "Warning": 2, "MajorWarning": 3}
TS_COL = {1: C("#F6EE0E"), 2: C("#FA2A04"), 3: C("#FF00FE")}          # 注意報・警報・大津波警報
TS_LEGEND = [(3, "紫", "大津波警報"), (2, "赤", "津波警報"), (1, "黄", "津波注意報")]
TS_MAIN_BBOX = (129.4, 30.8, 146.0, 45.7)       # 本土の表示範囲 (lon0, lat0, lon1, lat1)
TS_MAIN_RECT = (130, 8, 400, 322)               # 本土を置く枠（640x360の仮想キャンバス上）
TS_STRETCH = 1.3                                # 横方向の引き伸ばし（放送の地図風）
TS_OKI_BBOX = (123.2, 23.6, 131.8, 30.15)
TS_OKI_BOX = (118, 28, 193, 144)                # 沖縄の挿入枠 x,y,w,h
TS_OGA_BOX = (441, 191, 59, 75)                 # 小笠原の挿入枠
TS_OGA_BBOX = (140.8, 24.0, 142.8, 27.6)

# ====================== 直近の地震マップの配色（NHK風・共有画像から実測） ======================
Q_SEA       = C("#2150D2")
Q_LAND      = C("#A68B7A")
Q_LAND_EDGE = C("#6A503E")
Q_AREA_EDGE = C("#6F5645")
Q_SHADOW    = C("#5B4535")
Q_BAR       = C("#606DCD")      # 日時の帯
Q_BAR_M     = C("#606DCD")      # マグニチュード部分
# ダークモード：添付画像の地図色を基準にした配色（観測点・震度マーカー等は対象外）
MAP_DARK_SEA = C("#1F2125")
MAP_DARK_LAND = C("#3E4044")
MAP_DARK_EDGE = C("#777B80")
MAP_DARK_AREA = C("#666A70")
MAP_DARK_SHADOW = C("#17191C")
MAP_DARK_FRAME = C("#555A60")
Q_FIT_RECT  = (30, 86, 580, 236)    # 震度マーカーを収める範囲（仮想キャンバス上）
# 震度: (背景, 文字, 表示)
INT_STYLE = {10: (C("#52B2FB"), C("#000000"), "1"), 20: (C("#7DD25D"), C("#000000"), "2"),
             30: (C("#EFDC7E"), C("#000000"), "3"), 40: (C("#F8782C"), C("#000000"), "4"),
             45: (C("#B2111F"), C("#FFFFFF"), "5弱"), 50: (C("#B11021"), C("#FFFFFF"), "5強"),
             55: (C("#FFCCDD"), C("#B2111F"), "6弱"), 60: (C("#FFCCDD"), C("#B2111F"), "6強"),
             70: (C("#B30F1E"), C("#FFFFFF"), "7")}
MARK_PARTS = {10: ("1", ""), 20: ("2", ""), 30: ("3", ""), 40: ("4", ""), 45: ("5", "−"),
              50: ("5", "+"), 55: ("6", "−"), 60: ("6", "+"), 70: ("7", "")}
Q_TSUNAMI_NOTE = {
    "None": "この地震による津波の心配はありません",
    "NonEffective": "若干の海面変動があるかもしれませんが、被害の心配はありません",
    "Checking": "津波の有無を調査中です",
    "Watch": "津波注意報を発表しています",
    "Warning": "津波警報等を発表しています",
}

# ====================== レイアウト（実測値・単位は元画像のpx） ======================
G_W, G_H = 494.0, 163.0          # グラフィック全体
MAP_RECT = (2, 2, 136, 159)      # 地図パネル x,y,w,h
HEAD_RECT = (140, 4, 350, 32)    # 赤い見出し帯
BODY_RECT = (140, 36, 350, 123)  # 青い本体
HEAD_TEXT_PX, HEAD_TEXT_CX = 20.5, 315
HEADLINE_PX, HEADLINE_X, HEADLINE_CY = 15.5, 149, 52.5
AREA_PX, AREA_X, AREA_CY = 21.6, 149, 89.5
AREA_BOX = (149, 72, 337, 84)    # 地域名を置ける範囲
MAP_ZOOM, MAP_MIN_SPAN = 2.0, 2.4

# ====================== 震度 ======================
SCALES = [(10, "1"), (20, "2"), (30, "3"), (40, "4"), (45, "5弱"), (50, "5強"),
          (55, "6弱"), (60, "6強"), (70, "7")]
SCALE_LABEL = dict(SCALES)

def scale_from_intensity(i):
    for lim, code in ((6.5, 70), (6.0, 60), (5.5, 55), (5.0, 50), (4.5, 45),
                      (3.5, 40), (2.5, 30), (1.5, 20), (0.5, 10)):
        if i >= lim:
            return code
    return 0

def estimate_intensity(mag, depth, hlat, hlon, lat, lon):
    """司・翠川(1999)の距離減衰式による概算震度（地盤増幅は平均的な値）。"""
    if mag is None or mag <= 0:
        return None
    d = depth if depth and depth > 0 else 10.0
    r = 6371.0
    p1, p2 = math.radians(hlat), math.radians(lat)
    dphi, dl = p2 - p1, math.radians(lon - hlon)
    a = math.sin(dphi / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    epi = 2 * r * math.asin(math.sqrt(a))
    fault_half = 0.5 * 10 ** (0.5 * mag - 1.85)           # 震源断層の半長の概算
    x = max(math.hypot(epi, d) - fault_half, 3.0)
    dd = 0.0 if d <= 30 else 0.12
    logpgv = (0.58 * mag + 0.0038 * d + dd - math.log10(x + 0.0028 * 10 ** (0.5 * mag))
              - 0.002 * x - 1.29)
    pgv = (10 ** logpgv) * 1.31 * 1.41                    # 工学的基盤→地表
    return 2.68 + 1.72 * math.log10(max(pgv, 1e-6))

def area_scale(a):
    """発表地域の予想最大震度(scaleTo)。99=「程度以上」はscaleFrom、-1=不明は0。"""
    to, fr = a.get("scaleTo"), a.get("scaleFrom")
    if to == 99:
        to = fr
    try:
        return max(int(to), 0)
    except (TypeError, ValueError):
        return 0


def log_line(text):
    try:
        base = os.path.dirname(settings_path())
        with open(os.path.join(base, "eew_log.txt"), "a", encoding="utf-8") as f:
            f.write(f"{datetime.now():%Y-%m-%d %H:%M:%S} {text}\n")
    except Exception:
        pass


# ====================== 日時・投影の補助 ======================
def parse_dt(s):
    """P2P地震情報の時刻文字列 → datetime（日本時間のままナイーブに扱う）。"""
    if not s or not isinstance(s, str):
        return None
    for fmt in ("%Y/%m/%d %H:%M:%S.%f", "%Y/%m/%d %H:%M:%S", "%Y/%m/%d %H:%M"):
        try:
            return datetime.strptime(s, fmt)
        except ValueError:
            continue
    return None


def ago_text(dt):
    if not dt:
        return ""
    sec = max((datetime.now() - dt).total_seconds(), 0)
    if sec < 60:
        return "たった今"
    if sec < 3600:
        return f"{int(sec // 60)}分前"
    if sec < 86400:
        return f"{int(sec // 3600)}時間前"
    return f"{int(sec // 86400)}日前"


def merc_y(lat):
    return math.log(math.tan(math.pi / 4 + math.radians(lat) / 2))


def make_proj(bbox, rect, sc, ox, oy, stretch=1.0):
    """メルカトル図法で bbox(lon0,lat0,lon1,lat1) を rect(仮想キャンバス座標)に収める。
    戻り値: (lon,lat)→ウィンドウ上の QPointF, 1ラジアンあたりの仮想px。"""
    x0, y0, x1, y1 = bbox
    dx = math.radians(x1 - x0) * stretch
    dy = merc_y(y1) - merc_y(y0)
    rx, ry, rw, rh = rect
    s = min(rw / dx, rh / dy)
    cx, cy = rx + rw / 2, ry + rh / 2
    mx = math.radians((x0 + x1) / 2) * stretch
    my = (merc_y(y0) + merc_y(y1)) / 2

    def proj(lon, lat):
        return QPointF(ox + (cx + (math.radians(lon) * stretch - mx) * s) * sc,
                       oy + (cy - (merc_y(lat) - my) * s) * sc)
    return proj, s


def make_xf(bbox, rect, sc, ox, oy, stretch=1.0):
    """make_proj と同じ写像を QTransform で返す。入力は (経度のラジアン, メルカトルy)。"""
    x0, y0, x1, y1 = bbox
    dx = math.radians(x1 - x0) * stretch
    dy = merc_y(y1) - merc_y(y0)
    rx, ry, rw, rh = rect
    s = min(rw / dx, rh / dy)
    cx, cy = rx + rw / 2, ry + rh / 2
    mx = math.radians((x0 + x1) / 2) * stretch
    my = (merc_y(y0) + merc_y(y1)) / 2
    return QTransform(s * stretch * sc, 0, 0, -s * sc, ox + (cx - mx * s) * sc, oy + (cy + my * s) * sc)


def norm_scale(v):
    """震度コードを表示用に正規化（46=5弱以上と推定 → 5弱）。範囲外は0。"""
    if v == 46:
        v = 45
    return v if v in INT_STYLE else 0


# ====================== 津波予報区（海岸線を予報区ごとに塗り分けるための目安） ======================
# 県の海岸線の各線分を、中点の経緯度が入る最初の枠 (lon0,lat0,lon1,lat1) の予報区に割り当てる（近似）。
# 枠が無い県は 県名＝予報区名（例: 岩手県）。配信データの地域名と一致しない場合は県単位で塗る。
_ALL = (-999.0, -999.0, 999.0, 999.0)
TSUNAMI_RULES = {
    "北海道": [("オホーツク海沿岸", (141.9, 43.9, 145.6, 46.0)),
              ("北海道日本海沿岸北部", (139.0, 43.1, 141.9, 46.0)),
              ("北海道日本海沿岸南部", (139.0, 41.3, 140.35, 42.85)),
              ("北海道日本海沿岸南部", (139.0, 42.85, 141.9, 43.1)),
              ("北海道太平洋沿岸西部", (139.0, 41.0, 141.9, 44.0)),
              ("北海道太平洋沿岸中部", (141.9, 41.0, 143.3, 44.0)),
              ("北海道太平洋沿岸東部", _ALL)],
    "青森県": [("青森県日本海沿岸", (139.5, 40.0, 140.5, 41.6)),
              ("陸奥湾", (140.5, 40.7, 141.35, 41.26)),
              ("青森県太平洋沿岸", _ALL)],
    "千葉県": [("東京湾内湾", (139.7, 35.3, 140.3, 36.0)),
              ("千葉県内房", (139.7, 34.8, 139.9, 35.3)),
              ("千葉県九十九里・外房", _ALL)],
    "東京都": [("小笠原諸島", (141.0, 20.0, 146.0, 28.0)),
              ("伊豆諸島", (138.0, 32.0, 141.0, 35.2)),
              ("東京湾内湾", _ALL)],
    "神奈川県": [("東京湾内湾", (139.55, 35.25, 139.9, 35.7)),
               ("相模湾・三浦半島", _ALL)],
    "愛知県": [("伊勢・三河湾", (136.7, 34.65, 137.45, 35.3)), ("愛知県外海", _ALL)],
    "三重県": [("伊勢・三河湾", (136.3, 34.45, 137.0, 35.3)), ("三重県南部", _ALL)],
    "兵庫県": [("兵庫県北部", (134.2, 35.35, 135.3, 36.0)),
              ("淡路島南部", (134.6, 33.9, 135.1, 34.35)),
              ("兵庫県瀬戸内海沿岸", _ALL)],
    "島根県": [("隠岐", (132.4, 36.0, 133.6, 36.5)), ("島根県出雲・石見", _ALL)],
    "山口県": [("山口県日本海沿岸", (130.7, 34.2, 131.9, 34.8)), ("山口県瀬戸内海沿岸", _ALL)],
    "福岡県": [("有明・八代海", (130.0, 32.5, 130.7, 33.35)),
              ("福岡県瀬戸内海沿岸", (130.95, 33.3, 131.5, 34.2)),
              ("福岡県日本海沿岸", _ALL)],
    "佐賀県": [("有明・八代海", (130.1, 32.9, 130.6, 33.3)), ("佐賀県北部", _ALL)],
    "長崎県": [("壱岐・対馬", (129.0, 33.7, 129.9, 34.8)),
              ("有明・八代海", (130.15, 32.7, 130.5, 33.0)),
              ("長崎県西方", _ALL)],
    "熊本県": [("熊本県天草灘沿岸", (129.9, 32.1, 130.15, 32.7)), ("有明・八代海", _ALL)],
    "大分県": [("大分県豊後水道沿岸", (131.5, 32.5, 132.1, 33.15)), ("大分県瀬戸内海沿岸", _ALL)],
    "愛媛県": [("愛媛県宇和海沿岸", (132.1, 32.9, 132.95, 33.5)), ("愛媛県瀬戸内海沿岸", _ALL)],
    "鹿児島県": [("奄美群島・トカラ列島", (127.0, 27.0, 130.4, 30.1)),
               ("種子島・屋久島地方", (130.2, 30.1, 131.2, 30.95)),
               ("鹿児島県西部", (129.5, 31.0, 130.45, 32.3)),
               ("鹿児島県東部", _ALL)],
    "沖縄県": [("大東島地方", (130.0, 24.0, 132.5, 27.0)),
              ("宮古島・八重山地方", (122.5, 23.5, 126.5, 26.0)),
              ("沖縄本島地方", _ALL)],
    "新潟県": [("佐渡", (138.0, 37.7, 138.6, 38.4)), ("新潟県上中下越", _ALL)],
    "石川県": [("石川県能登", (136.65, 36.8, 137.4, 37.6)), ("石川県加賀", _ALL)],
}


# 震度速報などの「地域名だけ」の震度を置く位置（北海道は広いので地域ごとに指定）
HOKKAIDO_AREA_POS = {
    "石狩地方北部": (141.5, 43.3), "石狩地方中部": (141.35, 43.06), "石狩地方南部": (141.6, 42.8),
    "渡島地方北部": (140.35, 42.45), "渡島地方東部": (140.85, 41.85), "渡島地方西部": (140.2, 41.55),
    "檜山地方": (140.1, 42.2),
    "後志地方北部": (140.75, 43.2), "後志地方東部": (140.9, 42.85), "後志地方西部": (140.3, 42.9),
    "空知地方北部": (141.9, 43.9), "空知地方中部": (141.9, 43.3), "空知地方南部": (141.9, 43.0),
    "上川地方北部": (142.4, 44.4), "上川地方中部": (142.4, 43.8), "上川地方南部": (142.45, 43.35),
    "留萌地方中北部": (141.8, 44.2), "留萌地方南部": (141.65, 43.95),
    "宗谷地方北部": (141.7, 45.4), "宗谷地方南部": (142.3, 44.9),
    "網走地方": (144.3, 44.0), "北見地方": (143.7, 43.85), "紋別地方": (143.35, 44.35),
    "根室地方北部": (144.9, 43.65), "根室地方中部": (145.1, 43.4), "根室地方南部": (145.6, 43.3),
    "釧路地方北部": (144.4, 43.5), "釧路地方中南部": (144.4, 43.0),
    "十勝地方北部": (143.1, 43.45), "十勝地方中部": (143.2, 42.92), "十勝地方南部": (143.35, 42.55),
    "胆振地方西部": (141.0, 42.4), "胆振地方中東部": (141.75, 42.65),
    "日高地方西部": (142.4, 42.35), "日高地方中部": (142.7, 42.2), "日高地方東部": (143.1, 42.2),
}


# 北海道以外の震度観測地域（気象庁の細分区域）の代表位置 (lon, lat)。地域名だけの震度の表示位置に使う
AREA_POS = {
    "青森県": {"津軽北部": (140.4, 40.95), "津軽南部": (140.5, 40.6), "三八上北": (141.35, 40.65), "下北": (141.2, 41.3)},
    "岩手県": {"沿岸北部": (141.8, 40.1), "沿岸南部": (141.7, 39.2), "内陸北部": (141.2, 39.9), "内陸南部": (141.1, 39.0)},
    "宮城県": {"北部": (141.1, 38.7), "中部": (140.9, 38.3), "南部": (140.6, 38.0)},
    "秋田県": {"沿岸北部": (140.0, 40.2), "沿岸南部": (140.1, 39.3), "内陸北部": (140.6, 40.0), "内陸南部": (140.5, 39.2)},
    "山形県": {"庄内": (139.85, 38.8), "最上": (140.4, 38.75), "村山": (140.35, 38.3), "置賜": (140.1, 37.95)},
    "福島県": {"中通り": (140.4, 37.4), "浜通り": (140.95, 37.3), "会津": (139.75, 37.45)},
    "茨城県": {"北部": (140.5, 36.6), "南部": (140.2, 36.1)},
    "栃木県": {"北部": (139.8, 36.8), "南部": (139.8, 36.4)},
    "群馬県": {"北部": (138.9, 36.7), "南部": (139.1, 36.35)},
    "埼玉県": {"北部": (139.4, 36.15), "南部": (139.6, 35.9), "秩父": (139.1, 35.95)},
    "千葉県": {"北東部": (140.4, 35.75), "北西部": (140.0, 35.75), "南部": (140.0, 35.2)},
    "東京都": {"東京都23区": (139.7, 35.68), "23区": (139.7, 35.68), "東京都多摩東部": (139.45, 35.7),
              "多摩東部": (139.45, 35.7), "東京都多摩西部": (139.1, 35.78), "多摩西部": (139.1, 35.78),
              "伊豆諸島北部": (139.4, 34.75), "伊豆諸島南部": (139.8, 33.1), "小笠原諸島": (142.2, 27.1)},
    "神奈川県": {"東部": (139.6, 35.45), "西部": (139.2, 35.3)},
    "新潟県": {"上越": (138.2, 37.1), "中越": (138.9, 37.3), "下越": (139.4, 37.9), "佐渡": (138.4, 38.0)},
    "富山県": {"東部": (137.5, 36.75), "西部": (136.95, 36.65)},
    "石川県": {"能登": (136.9, 37.2), "加賀": (136.6, 36.4)},
    "福井県": {"嶺北": (136.35, 36.0), "嶺南": (135.9, 35.5)},
    "山梨県": {"中・西部": (138.5, 35.65), "東部・富士五湖": (138.9, 35.5)},
    "長野県": {"北部": (138.2, 36.75), "中部": (138.0, 36.1), "南部": (137.9, 35.6)},
    "岐阜県": {"飛騨": (137.2, 36.15), "美濃東部": (137.35, 35.5), "美濃中西部": (136.7, 35.45)},
    "静岡県": {"伊豆": (138.95, 34.85), "東部": (138.7, 35.1), "中部": (138.3, 35.0), "西部": (137.8, 34.8)},
    "愛知県": {"東部": (137.35, 34.95), "西部": (136.95, 35.1)},
    "三重県": {"北部": (136.5, 35.0), "中部": (136.4, 34.6), "南部": (136.2, 34.1)},
    "滋賀県": {"北部": (136.1, 35.4), "南部": (136.0, 35.0)},
    "京都府": {"北部": (135.2, 35.5), "南部": (135.7, 35.0)},
    "大阪府": {"北部": (135.5, 34.8), "南部": (135.5, 34.4)},
    "兵庫県": {"北部": (134.85, 35.45), "南東部": (135.2, 34.85), "南西部": (134.6, 34.85), "淡路島": (134.85, 34.4)},
    "奈良県": {"北部": (135.8, 34.65), "南部": (135.85, 34.1)},
    "和歌山県": {"北部": (135.4, 34.1), "南部": (135.6, 33.65)},
    "鳥取県": {"東部": (134.2, 35.45), "中部": (133.85, 35.4), "西部": (133.4, 35.4)},
    "島根県": {"東部": (133.1, 35.3), "西部": (132.2, 34.8), "隠岐": (133.2, 36.2)},
    "岡山県": {"北部": (133.75, 35.0), "南部": (133.9, 34.7)},
    "広島県": {"北部": (132.8, 34.8), "南東部": (133.2, 34.5), "南西部": (132.5, 34.3)},
    "山口県": {"北部": (131.6, 34.3), "東部": (132.1, 34.1), "中部": (131.5, 34.1), "西部": (131.0, 34.0)},
    "徳島県": {"北部": (134.4, 34.05), "南部": (134.4, 33.8)},
    "香川県": {"東部": (134.2, 34.25), "西部": (133.8, 34.2)},
    "愛媛県": {"東予": (133.1, 33.95), "中予": (132.9, 33.75), "南予": (132.6, 33.35)},
    "高知県": {"東部": (134.1, 33.55), "中部": (133.55, 33.55), "西部": (132.95, 33.1)},
    "福岡県": {"福岡": (130.4, 33.6), "北九州": (130.85, 33.85), "筑豊": (130.7, 33.65), "筑後": (130.55, 33.2)},
    "佐賀県": {"北部": (130.1, 33.4), "南部": (130.2, 33.2)},
    "長崎県": {"北部": (129.75, 33.2), "南部": (129.95, 32.75), "壱岐・対馬": (129.4, 34.3), "五島": (128.8, 32.7)},
    "熊本県": {"阿蘇": (131.1, 32.9), "熊本": (130.75, 32.8), "球磨": (130.8, 32.25), "天草・芦北": (130.3, 32.4)},
    "大分県": {"北部": (131.4, 33.4), "中部": (131.6, 33.25), "西部": (131.1, 33.2), "南部": (131.8, 32.85)},
    "宮崎県": {"北部平野部": (131.6, 32.4), "北部山沿い": (131.3, 32.6), "南部平野部": (131.4, 31.9), "南部山沿い": (131.1, 32.0)},
    "鹿児島県": {"薩摩": (130.4, 31.8), "大隅": (130.85, 31.4), "十島村": (129.6, 29.5), "甑島": (129.7, 31.75),
                "種子島・屋久島": (130.8, 30.5), "奄美北部": (129.5, 28.4), "奄美南部": (129.2, 28.15)},
    "沖縄県": {"沖縄本島北部": (128.1, 26.6), "沖縄本島中南部": (127.8, 26.25), "久米島": (126.8, 26.35),
              "大東島": (131.25, 25.85), "宮古島": (125.3, 24.8), "石垣島": (124.2, 24.4),
              "与那国島": (123.0, 24.45), "西表島": (123.8, 24.35)},
}
AREA_POS["北海道"] = HOKKAIDO_AREA_POS

# 気象庁の震度観測点データ（iku55/jma_int_stations）から、細分区域ごとに観測点の座標を平均した代表位置。
# 地域名だけの震度（震度速報など）を、その地域の観測点の重心に置くために使う。
AREA_POS_JMA = {
    "北海道": {"石狩地方北部": (141.433, 43.296), "石狩地方中部": (141.372, 43.062), "石狩地方南部": (141.553, 42.839), "渡島地方北部": (140.24, 42.25), "渡島地方東部": (140.803, 41.907), "渡島地方西部": (140.272, 41.542), "檜山地方": (140.046, 42.094), "後志地方北部": (140.726, 43.222), "後志地方東部": (140.817, 42.826), "後志地方西部": (140.36, 42.869), "北海道奥尻島": (139.49, 42.125), "空知地方北部": (141.917, 43.745), "空知地方中部": (141.972, 43.52), "空知地方南部": (141.782, 43.169), "上川地方北部": (142.377, 44.318), "上川地方中部": (142.551, 43.777), "上川地方南部": (142.46, 43.269), "留萌地方中北部": (141.704, 44.499), "留萌地方南部": (141.615, 43.952), "宗谷地方北部": (141.896, 45.287), "宗谷地方南部": (142.517, 44.931), "北海道利尻礼文": (141.138, 45.29), "網走地方": (144.385, 43.9), "北見地方": (143.766, 43.85), "紋別地方": (143.301, 44.214), "胆振地方西部": (140.85, 42.564), "胆振地方中東部": (141.531, 42.584), "日高地方西部": (142.258, 42.692), "日高地方中部": (142.43, 42.353), "日高地方東部": (142.993, 42.119), "十勝地方北部": (143.306, 43.258), "十勝地方中部": (143.334, 42.915), "十勝地方南部": (143.275, 42.508), "釧路地方北部": (144.427, 43.543), "釧路地方中南部": (144.429, 43.081), "根室地方北部": (145.055, 43.805), "根室地方中部": (145.057, 43.397), "根室地方南部": (145.585, 43.303)},
    "青森県": {"青森県津軽北部": (140.518, 40.925), "青森県津軽南部": (140.359, 40.623), "青森県三八上北": (141.295, 40.636), "青森県下北": (141.107, 41.329)},
    "岩手県": {"岩手県沿岸北部": (141.791, 39.88), "岩手県沿岸南部": (141.741, 39.164), "岩手県内陸北部": (141.208, 39.947), "岩手県内陸南部": (141.173, 39.178)},
    "宮城県": {"宮城県北部": (141.122, 38.676), "宮城県南部": (140.757, 38.045), "宮城県中部": (141.072, 38.384)},
    "秋田県": {"秋田県沿岸北部": (140.044, 40.071), "秋田県沿岸南部": (140.097, 39.415), "秋田県内陸北部": (140.504, 40.187), "秋田県内陸南部": (140.533, 39.385)},
    "山形県": {"山形県庄内": (139.853, 38.835), "山形県最上": (140.288, 38.772), "山形県村山": (140.286, 38.375), "山形県置賜": (140.031, 38.021)},
    "福島県": {"福島県中通り": (140.433, 37.367), "福島県浜通り": (140.916, 37.412), "福島県会津": (139.747, 37.433)},
    "茨城県": {"茨城県北部": (140.466, 36.495), "茨城県南部": (140.172, 36.078)},
    "栃木県": {"栃木県北部": (139.797, 36.833), "栃木県南部": (139.872, 36.485)},
    "群馬県": {"群馬県北部": (138.919, 36.637), "群馬県南部": (139.121, 36.341)},
    "埼玉県": {"埼玉県北部": (139.389, 36.119), "埼玉県南部": (139.591, 35.898), "埼玉県秩父": (139.022, 36.019)},
    "千葉県": {"千葉県北東部": (140.486, 35.645), "千葉県北西部": (140.106, 35.742), "千葉県南部": (140.05, 35.161)},
    "東京都": {"東京都２３区": (139.739, 35.69), "東京都多摩東部": (139.459, 35.693), "東京都多摩西部": (139.205, 35.759), "神津島": (139.13, 34.2), "伊豆大島": (139.403, 34.707), "新島": (139.257, 34.398), "三宅島": (139.535, 34.038), "八丈島": (139.787, 32.94), "小笠原": (142.183, 26.94)},
    "神奈川県": {"神奈川県東部": (139.565, 35.447), "神奈川県西部": (139.233, 35.429)},
    "新潟県": {"新潟県上越": (138.234, 37.093), "新潟県中越": (138.833, 37.35), "新潟県下越": (139.242, 37.937), "新潟県佐渡": (138.362, 37.999)},
    "富山県": {"富山県東部": (137.33, 36.722), "富山県西部": (136.982, 36.64)},
    "石川県": {"石川県能登": (136.939, 37.181), "石川県加賀": (136.568, 36.465)},
    "福井県": {"福井県嶺北": (136.225, 36.02), "福井県嶺南": (135.841, 35.53)},
    "山梨県": {"山梨県中・西部": (138.527, 35.622), "山梨県東部・富士五湖": (138.873, 35.551)},
    "長野県": {"長野県北部": (138.167, 36.661), "長野県中部": (138.162, 36.226), "長野県南部": (137.818, 35.618)},
    "岐阜県": {"岐阜県飛騨": (137.23, 36.112), "岐阜県美濃東部": (137.285, 35.471), "岐阜県美濃中西部": (136.721, 35.507)},
    "静岡県": {"静岡県伊豆": (138.934, 34.859), "静岡県東部": (138.794, 35.189), "静岡県中部": (138.3, 34.943), "静岡県西部": (137.839, 34.771)},
    "愛知県": {"愛知県東部": (137.414, 34.878), "愛知県西部": (136.962, 35.112)},
    "三重県": {"三重県北部": (136.58, 35.009), "三重県中部": (136.375, 34.663), "三重県南部": (136.457, 34.225)},
    "滋賀県": {"滋賀県北部": (136.178, 35.353), "滋賀県南部": (136.11, 35.054)},
    "京都府": {"京都府北部": (135.149, 35.514), "京都府南部": (135.711, 34.974)},
    "大阪府": {"大阪府北部": (135.532, 34.735), "大阪府南部": (135.448, 34.48)},
    "兵庫県": {"兵庫県北部": (134.736, 35.451), "兵庫県南東部": (135.097, 34.873), "兵庫県南西部": (134.58, 34.926), "兵庫県淡路島": (134.852, 34.4)},
    "奈良県": {"奈良県": (135.831, 34.479)},
    "和歌山県": {"和歌山県北部": (135.309, 34.099), "和歌山県南部": (135.706, 33.679)},
    "鳥取県": {"鳥取県東部": (134.206, 35.433), "鳥取県中部": (133.792, 35.463), "鳥取県西部": (133.392, 35.384)},
    "島根県": {"島根県東部": (132.938, 35.352), "島根県西部": (132.207, 34.823), "島根県隠岐": (133.204, 36.187)},
    "岡山県": {"岡山県北部": (133.872, 35.087), "岡山県南部": (133.817, 34.672)},
    "広島県": {"広島県北部": (132.753, 34.764), "広島県南東部": (133.176, 34.513), "広島県南西部": (132.57, 34.325)},
    "徳島県": {"徳島県北部": (134.239, 34.049), "徳島県南部": (134.46, 33.796)},
    "香川県": {"香川県東部": (134.172, 34.322), "香川県西部": (133.781, 34.207)},
    "愛媛県": {"愛媛県東予": (133.156, 34.054), "愛媛県中予": (132.812, 33.75), "愛媛県南予": (132.551, 33.328)},
    "高知県": {"高知県東部": (134.039, 33.442), "高知県中部": (133.515, 33.604), "高知県西部": (132.957, 33.1)},
    "山口県": {"山口県北部": (131.336, 34.428), "山口県西部": (131.067, 34.083), "山口県東部": (132.124, 34.046), "山口県中部": (131.639, 34.114)},
    "福岡県": {"福岡県福岡": (130.425, 33.627), "福岡県北九州": (130.898, 33.774), "福岡県筑豊": (130.744, 33.648), "福岡県筑後": (130.587, 33.265)},
    "佐賀県": {"佐賀県北部": (129.938, 33.389), "佐賀県南部": (130.236, 33.25)},
    "長崎県": {"長崎県北部": (129.669, 33.273), "長崎県南西部": (129.857, 32.83), "長崎県島原半島": (130.254, 32.735), "長崎県対馬": (129.353, 34.412), "長崎県壱岐": (129.724, 33.79), "長崎県五島": (128.917, 32.852)},
    "熊本県": {"熊本県阿蘇": (131.097, 32.933), "熊本県熊本": (130.718, 32.79), "熊本県球磨": (130.861, 32.254), "熊本県天草・芦北": (130.287, 32.389)},
    "大分県": {"大分県北部": (131.416, 33.551), "大分県中部": (131.606, 33.249), "大分県南部": (131.738, 32.96), "大分県西部": (131.129, 33.141)},
    "宮崎県": {"宮崎県北部平野部": (131.573, 32.391), "宮崎県北部山沿い": (131.275, 32.499), "宮崎県南部平野部": (131.345, 31.76), "宮崎県南部山沿い": (131.05, 31.882)},
    "鹿児島県": {"鹿児島県薩摩": (130.463, 31.734), "鹿児島県大隅": (130.921, 31.402), "鹿児島県十島村": (129.625, 29.599), "鹿児島県甑島": (129.8, 31.756), "鹿児島県種子島": (130.721, 30.621), "鹿児島県屋久島": (130.449, 30.37), "鹿児島県奄美北部": (129.467, 28.278), "鹿児島県奄美南部": (128.718, 27.46)},
    "沖縄県": {"沖縄県本島北部": (127.916, 26.682), "沖縄県本島中南部": (127.716, 26.248), "沖縄県久米島": (126.789, 26.34), "沖縄県大東島": (131.258, 25.876), "沖縄県宮古島": (125.198, 24.775), "沖縄県石垣島": (124.203, 24.415), "沖縄県与那国島": (122.987, 24.463), "沖縄県西表島": (123.848, 24.284)},
}
for _p, _t in AREA_POS_JMA.items():
    AREA_POS.setdefault(_p, {}).update(_t)       # 実データを優先（手入力の別名も残す）


def _norm(s):
    return unicodedata.normalize("NFKC", s or "")


AREA_N = {}
for _src in (AREA_POS, AREA_POS_JMA):            # 後に入れた実データが同名の手入力を上書き
    for _p, _t in _src.items():
        _d = AREA_N.setdefault(_p, {})
        for _k, _v in _t.items():
            _nk = _norm(_k)
            _d[_nk[len(_p):] if _nk.startswith(_p) else _nk] = _v


def tsunami_region(pref, lon, lat):
    for name, (x0, y0, x1, y1) in TSUNAMI_RULES.get(pref, ()):
        if x0 <= lon <= x1 and y0 <= lat <= y1:
            return name
    return pref


def ring_kind(lon, lat, minlon=None):
    """地図上の区分。main=本土, oki=沖縄・奄美・大東（挿入枠）, oga=小笠原（挿入枠）, far=北方領土（津波マップでは省略）。"""
    if lat < 30.0 and lon > 135.0:
        return "oga"
    if lat < 30.1 and lon < 135.0:
        return "oki"
    if (minlon if minlon is not None else lon) > 145.9 and lat > 43.0:
        return "far"
    return "main"


# ====================== 地域 ======================
REGIONS = [
    ("北海道・東北", ["北海道", "青森県", "岩手県", "宮城県", "秋田県", "山形県", "福島県"]),
    ("関東", ["茨城県", "栃木県", "群馬県", "埼玉県", "千葉県", "東京都", "神奈川県"]),
    ("中部", ["新潟県", "富山県", "石川県", "福井県", "山梨県", "長野県", "岐阜県", "静岡県", "愛知県"]),
    ("近畿", ["三重県", "滋賀県", "京都府", "大阪府", "兵庫県", "奈良県", "和歌山県"]),
    ("中国・四国", ["鳥取県", "島根県", "岡山県", "広島県", "山口県", "徳島県", "香川県", "愛媛県", "高知県"]),
    ("九州・沖縄", ["福岡県", "佐賀県", "長崎県", "熊本県", "大分県", "宮崎県", "鹿児島県", "沖縄県"]),
]

# 配信データの「都道府県」欄が県名そのものでない場合の対応（例: 北海道道東、沖縄本島）
PREF_ALIASES = {
    "伊豆諸島": "東京", "小笠原": "東京",
    "沖縄本島": "沖縄", "大東島": "沖縄", "宮古島": "沖縄", "八重山": "沖縄",
    "奄美": "鹿児島", "種子島": "鹿児島", "屋久島": "鹿児島", "トカラ": "鹿児島",
}


def short_name(full):
    return full if full == "北海道" else full[:-1]

# ====================== 緊急地震速報の地域まとめ表示 ======================
# グループ内の全都道府県に警報対象がある場合だけ、個別名を地域名にまとめる。
EEW_DISPLAY_GROUPS = [
    ("東北", ("青森", "岩手", "宮城", "秋田", "山形", "福島")),
    ("関東", ("茨城", "栃木", "群馬", "埼玉", "千葉", "東京", "神奈川")),
    ("北陸", ("富山", "石川", "福井")),
    ("甲信", ("山梨", "長野")),
    ("東海", ("岐阜", "静岡", "愛知", "三重")),
    ("近畿", ("滋賀", "京都", "大阪", "兵庫", "奈良", "和歌山")),
    ("中国", ("鳥取", "島根", "岡山", "広島", "山口")),
    ("四国", ("徳島", "香川", "愛媛", "高知")),
    ("九州", ("福岡", "佐賀", "長崎", "熊本", "大分", "宮崎", "鹿児島")),
]


# ====================== テスト用プリセット（見た目の確認・判定を通さず表示） ======================
TESTS = {
    "福島・茨城（福島県沖）": ("福島県沖", (141.4, 37.3), [("福島", 50), ("茨城", 45)]),
    "宮城・岩手・福島（宮城県沖）": ("宮城県沖", (142.0, 38.2), [("宮城", 55), ("岩手", 50), ("福島", 45)]),
    "北海道（十勝沖）": ("十勝沖", (144.0, 42.3), [("北海道", 50)]),
    "関東広域（茨城県南部）": ("茨城県南部", (140.2, 36.0), [("茨城", 55), ("千葉", 50), ("埼玉", 50), ("東京", 50), ("栃木", 45), ("神奈川", 45)]),
    "愛知・静岡（遠州灘）": ("遠州灘", (137.6, 34.5), [("静岡", 55), ("愛知", 50), ("三重", 45)]),
    "熊本・大分（熊本県熊本地方）": ("熊本県熊本地方", (130.8, 32.8), [("熊本", 60), ("大分", 50), ("福岡", 45), ("佐賀", 45)]),
}

TS_TESTS = {
    "大津波警報（日本海側・能登）": {
        "石川県能登": "MajorWarning", "新潟県上中下越": "Warning", "佐渡": "Warning", "富山県": "Warning",
        "石川県加賀": "Warning", "福井県": "Warning", "山形県": "Warning", "秋田県": "Watch",
        "青森県日本海沿岸": "Watch", "北海道日本海沿岸南部": "Watch", "北海道日本海沿岸北部": "Watch",
        "京都府": "Watch", "兵庫県北部": "Watch", "鳥取県": "Watch", "島根県出雲・石見": "Watch",
        "隠岐": "Watch", "山口県日本海沿岸": "Watch", "福岡県日本海沿岸": "Watch", "佐賀県北部": "Watch",
        "長崎県西方": "Watch", "壱岐・対馬": "Watch"},
    "津波警報（太平洋側・東北）": {
        "宮城県": "Warning", "岩手県": "Warning", "福島県": "Warning", "青森県太平洋沿岸": "Warning",
        "北海道太平洋沿岸東部": "Warning", "北海道太平洋沿岸中部": "Watch", "北海道太平洋沿岸西部": "Watch",
        "茨城県": "Watch", "千葉県九十九里・外房": "Watch", "伊豆諸島": "Watch", "小笠原諸島": "Watch",
        "陸奥湾": "Watch"},
    "津波注意報のみ（南西諸島・九州）": {
        "沖縄本島地方": "Watch", "宮古島・八重山地方": "Watch", "大東島地方": "Watch",
        "奄美群島・トカラ列島": "Watch", "鹿児島県東部": "Watch", "種子島・屋久島地方": "Watch",
        "宮崎県": "Watch", "高知県": "Watch"},
}

# ====================== 設定 ======================
def settings_path():
    base = os.environ.get("APPDATA") or os.path.join(os.path.expanduser("~"), ".config")
    d = os.path.join(base, "eew_display")
    os.makedirs(d, exist_ok=True)
    return os.path.join(d, "settings.json")

def load_settings():
    try:
        with open(settings_path(), encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}

def save_settings(s):
    try:
        with open(settings_path(), "w", encoding="utf-8") as f:
            json.dump(s, f, ensure_ascii=False, indent=2)
    except Exception:
        pass

def load_embedded(b64):
    return json.loads(zlib.decompress(base64.b64decode(b64)).decode("utf-8"))


def resource_path(name):
    base = getattr(sys, "_MEIPASS", os.path.dirname(os.path.abspath(__file__)))
    return os.path.join(base, name)

# ====================== サウンド ======================
def make_fallback_wav(kind="eew"):
    """自作の汎用警告音（NHK等の放送音ではありません）。kind=tsunami は低めのゆっくりした音。"""
    path = os.path.join(tempfile.gettempdir(), f"eew_fallback_{kind}.wav")
    if os.path.exists(path):
        return path
    if kind == "tsunami":
        seq, gap = [(698, 0.45), (523, 0.45)] * 3 + [(698, 0.7)], 0.06
    else:
        seq, gap = [(1319, 0.16), (988, 0.16)] * 3 + [(1319, 0.3)], 0.03
    rate, frames = 44100, []
    for freq, dur in seq:
        n = int(rate * dur)
        for i in range(n):
            env = min(1.0, i / 300, (n - i) / 800)
            frames.append(int(32767 * 0.5 * env * math.sin(2 * math.pi * freq * i / rate)))
        frames.extend([0] * int(rate * gap))
    with wave.open(path, "wb") as w:
        w.setnchannels(1); w.setsampwidth(2); w.setframerate(rate)
        w.writeframes(b"".join(struct.pack("<h", v) for v in frames))
    return path

class Alarm:
    """key=設定のキー, stem=同じフォルダに置く既定ファイル名（拡張子なし）, kind=内蔵音の種類。"""
    def __init__(self, settings, key="sound", stem="eew_sound", kind="eew"):
        self.settings, self.key, self.stem, self.kind = settings, key, stem, kind
        self._player = self._audio = self._effect = None

    def find_file(self):
        p = self.settings.get(self.key)
        if p and os.path.exists(p):
            return p
        exe_dir = os.path.dirname(sys.executable) if getattr(sys, "frozen", False) else None
        for ext in ("wav", "mp3", "ogg", "m4a"):
            for base in (exe_dir, os.path.dirname(resource_path("x"))):
                if base:
                    q = os.path.join(base, f"{self.stem}.{ext}")
                    if os.path.exists(q):
                        return q
        return None

    def play(self):
        try:
            f = self.find_file()
            if f:
                from PyQt6.QtMultimedia import QAudioOutput, QMediaPlayer
                if self._player is None:
                    self._player = QMediaPlayer()
                    self._audio = QAudioOutput()
                    self._player.setAudioOutput(self._audio)
                self._audio.setVolume(1.0)
                self._player.stop()
                self._player.setSource(QUrl.fromLocalFile(f))
                self._player.play()
            else:
                from PyQt6.QtMultimedia import QSoundEffect
                if self._effect is None:
                    self._effect = QSoundEffect()
                    self._effect.setSource(QUrl.fromLocalFile(make_fallback_wav(self.kind)))
                self._effect.play()
        except Exception:
            QApplication.beep()

# ====================== 地域設定ダイアログ ======================
WHOLE = "（県全体）"

class LocationDialog(QDialog):
    def __init__(self, parent, munis, pref, city):
        super().__init__(parent)
        self.setWindowTitle("設定地域")
        self.munis = munis
        form = QFormLayout(self)
        self.pref = QComboBox()
        names = [n for _, ps in REGIONS for n in ps]
        self.pref.addItems(names)
        self.city = QComboBox()
        self.city.setEditable(True)
        self.city.setInsertPolicy(QComboBox.InsertPolicy.NoInsert)
        comp = QCompleter(self)
        comp.setFilterMode(Qt.MatchFlag.MatchContains)
        comp.setCaseSensitivity(Qt.CaseSensitivity.CaseInsensitive)
        self.city.setCompleter(comp)
        form.addRow("都道府県", self.pref)
        form.addRow("市区町村（入力で絞り込み）", self.city)
        bb = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
        bb.accepted.connect(self.accept)
        bb.rejected.connect(self.reject)
        form.addRow(bb)
        self.pref.currentTextChanged.connect(self._fill)
        self.pref.setCurrentText(pref if pref in names else "東京都")
        self._fill(self.pref.currentText())
        if city:
            self.city.setCurrentText(city)
        self.setMinimumWidth(340)

    def _fill(self, pref):
        self.city.clear()
        self.city.addItem(WHOLE)
        self.city.addItems(list(self.munis.get(pref, {})))

    def value(self):
        c = self.city.currentText().strip()
        idx = self.city.findText(c)
        return self.pref.currentText(), (c if idx > 0 else None)


# ====================== ログ表示 ======================
class LogDialog(QDialog):
    """右クリックメニュー →「ログ…」で開く、受信ログの表示窓（1秒ごとに自動更新）。"""
    def __init__(self, owner):
        super().__init__(owner)
        self.owner = owner
        self.setWindowTitle("ログ")
        self.resize(760, 440)
        lay = QVBoxLayout(self)
        self.view = QPlainTextEdit()
        self.view.setReadOnly(True)
        self.view.setLineWrapMode(QPlainTextEdit.LineWrapMode.NoWrap)
        f = QFont("Consolas")
        f.setStyleHint(QFont.StyleHint.Monospace)
        f.setPointSize(10)
        self.view.setFont(f)
        lay.addWidget(self.view)
        row = QHBoxLayout()
        for label, fn in (("コピー", self._copy), ("ログファイルの場所を開く", self._open_dir),
                          ("画面のログを消去", self._clear)):
            b = QPushButton(label)
            b.clicked.connect(fn)
            row.addWidget(b)
        row.addStretch(1)
        close = QPushButton("閉じる")
        close.clicked.connect(self.close)
        row.addWidget(close)
        lay.addLayout(row)
        self._last = None
        self._timer = QTimer(self)
        self._timer.timeout.connect(self.refresh)
        self._timer.start(1000)
        self.refresh()

    def refresh(self):
        txt = self.owner.log_text()
        if txt == self._last:
            return
        self._last = txt
        sb = self.view.verticalScrollBar()
        at_bottom = sb.value() >= sb.maximum() - 4
        pos = sb.value()
        self.view.setPlainText(txt)
        sb.setValue(sb.maximum() if at_bottom else pos)

    def _copy(self):
        QApplication.clipboard().setText(self.view.toPlainText())

    def _open_dir(self):
        QDesktopServices.openUrl(QUrl.fromLocalFile(os.path.dirname(settings_path())))

    def _clear(self):
        self.owner.log_lines.clear()
        self.refresh()


# ====================== 本体 ======================
class EewDisplay(QWidget):
    def __init__(self):
        super().__init__()
        self.log_lines = deque(maxlen=2000)  # 受信ログ（右クリック→ログ…で表示）
        self._log_dlg = None
        self._last_note = ""
        self.last_error = ""
        self.setWindowTitle("緊急地震速報")
        self.setWindowFlags(Qt.WindowType.FramelessWindowHint)
        self.resize(*DEFAULT_WINDOW_SIZE)
        self.setMinimumSize(320, 180)
        self._drag = None
        self._grip = QSizeGrip(self)

        self.settings = load_settings()
        self.alarm = Alarm(self.settings)
        self.ts_alarm = Alarm(self.settings, "tsunami_sound", "tsunami_sound", "tsunami")
        args = sys.argv
        self.ws_url = WS_URL
        if "--ws" in args:
            self.ws_url = args[args.index("--ws") + 1]
        if "--sandbox" in args:
            self.ws_url = SANDBOX_WS
        self.accept_test = self.ws_url != WS_URL      # テスト配信(test:true)を受け付けるのは本番以外のみ
        self.rx_count = self.rx_556 = 0
        self.last_rx = ""
        self.seen = deque(maxlen=500)
        self.nam = QNetworkAccessManager(self)

        self.map = load_embedded(MAP_DATA_B64)      # {県: [[[lon,lat],...], ...]}
        self.short_to_full = {short_name(k): k for k in self.map}
        self.munis = load_embedded(MUNI_DATA_B64)   # {県: {市町村: [lat, lon]}}
        self.centroid = {k: self._centroid(v) for k, v in self.map.items()}
        self.muni_names = {p: sorted(d, key=len, reverse=True) for p, d in self.munis.items()}
        self._muni_cache = {}
        # 観測点名では政令指定都市の「市」が省略されることがある。
        # 例: さいたま市緑区 → さいたま緑区、千葉市美浜区 → 千葉美浜区。
        self.muni_aliases = {}
        self._muni_alias_ambiguous = set()
        for _pref, _rows in self.munis.items():
            for _canonical in _rows:
                if "市" in _canonical and "区" in _canonical:
                    _alias = _canonical.replace("市", "", 1)
                    _old = self.muni_aliases.get((_pref, _alias))
                    if _old and _old != _canonical:
                        self._muni_alias_ambiguous.add((_pref, _alias))
                    else:
                        self.muni_aliases[(_pref, _alias)] = _canonical
        for _key in self._muni_alias_ambiguous:
            self.muni_aliases.pop(_key, None)
        self._build_geometry()
        self._build_area_geometry()
        self.muni_display = load_embedded(MUNI_DISPLAY_B64)     # {県: {正式名: 表示名}}

        self.active = False
        self.headline = ""
        self.areas = []
        self.warn_full = set()
        self.epicenter = None
        self.connected = False
        self._blink = True
        self._last_event = None
        self.last_note = ""
        self._quake_real = self._quake_test = None      # 直近の地震
        self._tsunami_real = self._tsunami_test = None  # 津波情報
        self._q_stamp = self._ts_stamp = ""
        self._last_fetch = -1e9
        self._ts_prio_until = 0.0

        self._clear_timer = QTimer(self, singleShot=True)
        self._clear_timer.timeout.connect(self.clear_warning)
        blink = QTimer(self)
        blink.timeout.connect(self._toggle_blink)
        blink.start(500)

        self.ws = QWebSocket()
        self.ws.connected.connect(self._on_connected)
        self.ws.disconnected.connect(self._on_disconnected)
        self.ws.textMessageReceived.connect(self._on_message)
        self.ws.errorOccurred.connect(self._on_error)
        self._reconnect = QTimer(self, singleShot=True)
        self._reconnect.timeout.connect(self._connect)
        self._connect()
        self._test_timer = QTimer(self, singleShot=True)
        self._test_timer.timeout.connect(self._end_info_test)
        tick = QTimer(self)
        tick.timeout.connect(self.update)          # 「N分前」の表示更新
        tick.start(30000)
        refresh = QTimer(self)
        refresh.timeout.connect(self.fetch_info)   # 取りこぼし対策に定期的に取り直す
        refresh.start(REFRESH_MS)
        QTimer.singleShot(800, self.fetch_info)

        if self.scope == "local" and not self.pref:
            QTimer.singleShot(300, self.ask_pref)

    # ---------- 設定 ----------
    @property
    def pref(self):
        return self.settings.get("pref")

    @property
    def threshold(self):
        return int(self.settings.get("threshold", 40))

    @property
    def last_note(self):
        return self._last_note

    @last_note.setter
    def last_note(self, v):
        self._last_note = v
        if v:
            self.add_log(v)

    def add_log(self, text):
        self.log_lines.append(f"{datetime.now():%H:%M:%S} {text}")

    @staticmethod
    def summarize(data):
        """届いた情報の1行要約（555等の定期情報は空文字）。"""
        code = data.get("code")
        if code == 551:
            eq = data.get("earthquake") or {}
            h = eq.get("hypocenter") or {}
            mag = h.get("magnitude")
            sc = SCALE_LABEL.get(eq.get("maxScale"), "不明")
            return (f"地震情報 {h.get('name') or '震源不明'}"
                    f" 最大震度{sc}" + (f" M{mag}" if isinstance(mag, (int, float)) and mag > 0 else ""))
        if code == 552:
            return "津波予報 " + ("解除" if data.get("cancelled") else f"{len(data.get('areas') or [])}区域")
        if code == 554:
            return "緊急地震速報の放送を検知（554）"
        return ""

    @property
    def scope(self):
        return self.settings.get("scope", "all")      # all=全国どこでも / local=設定地域のみ

    def set_scope(self, key):
        self.settings["scope"] = key
        save_settings(self.settings)
        if key == "local" and not self.pref:
            self.ask_pref()
        self.update()

    @property
    def map_theme(self):
        return self.settings.get("map_theme", "nhk")

    def set_map_theme(self, key):
        self.settings["map_theme"] = key
        save_settings(self.settings)
        self.update()

    @property
    def city(self):
        c = self.settings.get("city")
        return c if c and c in self.munis.get(self.pref or "", {}) else None

    def set_location(self, pref, city):
        self.settings["pref"] = pref
        if city:
            self.settings["city"] = city
        else:
            self.settings.pop("city", None)
        save_settings(self.settings)
        self.update()

    def set_threshold(self, code):
        self.settings["threshold"] = code
        save_settings(self.settings)
        self.update()

    def ask_pref(self):
        dlg = LocationDialog(self, self.munis, self.pref, self.city)
        if dlg.exec():
            self.set_location(*dlg.value())

    def my_label(self):
        if not self.pref:
            return "未設定"
        return f"{self.pref} {self.city}" if self.city else self.pref

    def my_point(self):
        """設定地域の代表点 (lon, lat)。市区町村なら役所付近、県全体なら県の重心。"""
        if self.city:
            lat, lon = self.munis[self.pref][self.city]
            return (lon, lat)
        return self.centroid[self.pref]

    def pick_sound(self):
        f, _ = QFileDialog.getOpenFileName(self, "音声ファイルを選択", "",
                                           "音声 (*.wav *.mp3 *.ogg *.m4a)")
        if f:
            self.settings["sound"] = f
            save_settings(self.settings)

    def reset_sound(self):
        self.settings.pop("sound", None)
        save_settings(self.settings)

    def pick_ts_sound(self):
        f, _ = QFileDialog.getOpenFileName(self, "津波情報の音声ファイルを選択", "",
                                           "音声 (*.wav *.mp3 *.ogg *.m4a)")
        if f:
            self.settings["tsunami_sound"] = f
            save_settings(self.settings)

    def reset_ts_sound(self):
        self.settings.pop("tsunami_sound", None)
        save_settings(self.settings)

    @staticmethod
    def _centroid(polys):
        best, bx, by = 0, 0, 0
        for ring in polys:
            a = cx = cy = 0.0
            for i in range(len(ring)):
                x0, y0 = ring[i]; x1, y1 = ring[(i + 1) % len(ring)]
                cr = x0 * y1 - x1 * y0
                a += cr; cx += (x0 + x1) * cr; cy += (y0 + y1) * cr
            if abs(a) > best:
                best, bx, by = abs(a), cx / (3 * a), cy / (3 * a)
        return (bx, by)

    # ---------- 通信 ----------
    def _connect(self):
        if self.ws.state() != QAbstractSocket.SocketState.UnconnectedState:
            return
        self.ws.open(QUrl(self.ws_url))

    def _on_error(self, _err):
        self.last_error = self.ws.errorString()
        self.connected = False
        if not self._reconnect.isActive():
            self._reconnect.start(5000)
        self.update()

    def _on_connected(self):
        self.connected = True
        self.last_error = ""
        self.add_log("接続しました: " + ("サンドボックス" if self.accept_test else "本番"))
        self.fetch_info()
        self.update()

    def _on_disconnected(self):
        self.connected = False
        self.update()
        self._reconnect.start(5000)

    def _on_message(self, text):
        try:
            data = json.loads(text)
        except ValueError:
            return
        code = data.get("code")
        self.rx_count += 1
        self.last_rx = f"{datetime.now():%H:%M:%S} (code {code})"
        mid = data.get("id")
        if mid is not None:
            if mid in self.seen:       # 同じ情報が複数回配信されることがある
                self.add_log(f"（重複のため無視）code {code}")
                self.update()
                return
            self.seen.append(mid)
        if code == 556:
            self.rx_556 += 1
            log_line("RX 556 " + text[:2000])
            before = self._last_note
            self.last_note = ""                      # 今回の判定結果だけをログに出す
            self.handle_eew(data)
            if not self._last_note:
                self._last_note = before
                self.add_log("緊急地震速報（警報）を受信（判定対象外・地域情報なし）")
        else:
            if code == 551:
                self.handle_quake(data)
            elif code == 552:
                self.handle_tsunami(data)
            msg = self.summarize(data)
            if msg:
                self.add_log(msg)
            self.update()

    # ---------- 津波・直近の地震 ----------
    def _build_geometry(self):
        self.pref_size = {}
        for pref, polys in self.map.items():
            big = max(polys, key=lambda r: (max(a for a, _ in r) - min(a for a, _ in r)) *
                      (max(b for _, b in r) - min(b for _, b in r)))
            self.pref_size[pref] = (max(a for a, _ in big) - min(a for a, _ in big),
                                    max(b for _, b in big) - min(b for _, b in big))
        self.ts_regions = {n for rules in TSUNAMI_RULES.values() for n, _ in rules} | set(self.map)


    def _build_area_geometry(self):
        """細分区域・県の輪郭を、メルカトル座標の QPainterPath にしておく（描画は変換行列だけで済む）。"""
        d = load_embedded(AREA_DATA_B64)
        q = d["q"]

        def to_path(rings):
            path = QPainterPath()
            path.setFillRule(Qt.FillRule.OddEvenFill)
            for flat in rings:
                x, y = flat[0], flat[1]
                path.moveTo(math.radians(x / q), merc_y(y / q))
                for i in range(2, len(flat), 2):
                    x += flat[i]
                    y += flat[i + 1]
                    path.lineTo(math.radians(x / q), merc_y(y / q))
                path.closeSubpath()
            return path

        self.area_paths = {}
        self._last_area_codes = {}
        self.area_label = {}
        self.area_lookup = {}                      # 県 → {正規化した区域名(県名なし): キー}
        for k, rings in d["areas"].items():
            pref, name = k.split("|", 1)
            key = (pref, name)
            self.area_paths[key] = to_path(rings)
            self.area_label[key] = tuple(d["labels"][k])
            n = _norm(name)
            self.area_lookup.setdefault(pref, {})[n[len(pref):] if n.startswith(pref) else n] = key
        self.pref_paths = {p: to_path(r) for p, r in d["prefs"].items()}

        def dec(flat):
            x, y = flat[0], flat[1]
            pts = [(x / q, y / q)]
            for i in range(2, len(flat), 2):
                x += flat[i]
                y += flat[i + 1]
                pts.append((x / q, y / q))
            return pts

        # 津波マップ用: 県の輪郭を区分（本土/沖縄/小笠原/北方領土）ごとの経路に
        self.ts_land = {k: QPainterPath() for k in ("main", "oki", "oga", "far")}
        for path in self.ts_land.values():
            path.setFillRule(Qt.FillRule.OddEvenFill)
        for rings in d["prefs"].values():
            for flat in rings:
                pts = dec(flat)
                xs, ys = [a for a, _ in pts], [b for _, b in pts]
                path = self.ts_land[ring_kind(sum(xs) / len(xs), sum(ys) / len(ys), min(xs))]
                path.moveTo(math.radians(pts[0][0]), merc_y(pts[0][1]))
                for lon, lat in pts[1:]:
                    path.lineTo(math.radians(lon), merc_y(lat))
                path.closeSubpath()
        # 海岸線を、津波予報区が同じ連続区間ごとの折れ線に（離島を含む）
        self.ts_coast = []      # (県, 予報区名, QPolygonF(メルカトル座標), 区分)
        for pref, lines in d["coast"].items():
            for flat in lines:
                pts = dec(flat)
                run, reg = [pts[0]], None
                for a, b in zip(pts, pts[1:]):
                    r2 = tsunami_region(pref, (a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
                    if reg is not None and r2 != reg:
                        self._add_coast(pref, reg, run)
                        run = [a]
                    reg = r2
                    run.append(b)
                self._add_coast(pref, reg, run)
        self.muni_area = d["muni"]                 # 県 → {市町村: 区域名}

    def _add_coast(self, pref, region, pts):
        if len(pts) >= 2 and region:
            self.ts_coast.append((pref, region,
                                  QPolygonF([QPointF(math.radians(x), merc_y(y)) for x, y in pts]),
                                  ring_kind(pts[0][0], pts[0][1])))

    def _canonical_pref_full(self, pref, name=""):
        """配信元の県名（正式名・短縮名・地方名）を地図データの正式名へ統一する。"""
        p = _norm(pref)
        n = _norm(name)
        if p in self.map:
            return p
        if p in self.short_to_full:
            return self.short_to_full[p]

        # 「北海道道東」等は先頭の正式都道府県名で判定する。
        for full in sorted(self.map, key=len, reverse=True):
            short = short_name(full)
            if p.startswith(full) or (full == "北海道" and p.startswith("北海道")):
                return full
            if p == short:
                return full

        for alias, short in PREF_ALIASES.items():
            if alias in p or alias in n:
                return self.short_to_full.get(short, short if short in self.map else None)

        # pref欄が空の場合は、地域名の先頭から正式県名を推定する。
        for full in sorted(self.map, key=len, reverse=True):
            if n.startswith(full):
                return full
        return None

    @staticmethod
    def _strip_full_pref_from_address(pref_full, address):
        """住所先頭の正式な都道府県名だけを除去する。短縮県名は市名と衝突するため除去しない。"""
        text = _norm(address)
        if pref_full and text.startswith(pref_full):
            return text[len(pref_full):]
        return text

    def _resolve_municipality(self, pref, addr):
        """観測点住所から正式な市区町村名を返す。政令市の「市」省略表記にも対応。"""
        pref_full = self._canonical_pref_full(pref, addr)
        if not pref_full:
            return None

        original = _norm(addr)
        forms = []
        # 県名が住所に含まれる場合だけ正式名を除去する。
        stripped = self._strip_full_pref_from_address(pref_full, original)
        for form in (original, stripped):
            if form and form not in forms:
                forms.append(form)

        # 短縮県名を先に消すと「千葉美浜区」の「千葉」（千葉市）まで消えるため、
        # 通常・省略市名で一致しなかった最後の候補としてだけ試す。
        pref_short = short_name(pref_full)
        if pref_short and original.startswith(pref_short):
            short_stripped = original[len(pref_short):]
            if short_stripped and short_stripped not in forms:
                forms.append(short_stripped)

        names = self.muni_names.get(pref_full, ())
        for form in forms:
            for municipality in names:
                if form.startswith(municipality):
                    return municipality
            for (alias_pref, alias), municipality in sorted(
                    self.muni_aliases.items(), key=lambda item: len(item[0][1]), reverse=True):
                if alias_pref == pref_full and form.startswith(alias):
                    return municipality

        # 住所先頭に行政区名が来ない特殊表記は、完全な市区町村名が一意に含まれる場合のみ採用。
        matches = []
        for municipality in names:
            if len(municipality) >= 3 and municipality in original:
                matches.append(municipality)
        if matches:
            matches.sort(key=len, reverse=True)
            if len(matches) == 1 or len(matches[0]) > len(matches[1]):
                return matches[0]
        return None

    def _area_key(self, pref, name):
        """地域名を正式県名で照合する。部分一致で別区域へ誤割当てしない。"""
        pref_full = self._canonical_pref_full(pref, name)
        if not pref_full or not name:
            return None
        n = _norm(name)
        if n.startswith(pref_full):
            n = n[len(pref_full):]
        else:
            pref_short = short_name(pref_full)
            # 「千葉美浜区」のような観測点住所を区域名として処理しない。
            if pref_short and n.startswith(pref_short):
                n = n[len(pref_short):]
        table = self.area_lookup.get(pref_full, {})
        if n in table:
            return table[n]
        # 「地方」の有無のみを吸収した完全一致を許可する。
        compact = n.replace("地方", "")
        for key, value in table.items():
            if key.replace("地方", "") == compact:
                return value
        return None

    def _area_at(self, pref, c):
        """座標を実際に含む細分区域のみ返す。最寄り区域への推測割当てはしない。"""
        pref_full = self._canonical_pref_full(pref)
        if not pref_full or not c:
            return None
        pt = QPointF(math.radians(c[0]), merc_y(c[1]))
        for key, path in self.area_paths.items():
            if key[0] == pref_full and path.contains(pt):
                return key
        return None

    def _muni_area_key(self, pref, addr):
        """観測点住所を市区町村対応表へ照合し、正しい細分区域キーを返す。"""
        pref_full = self._canonical_pref_full(pref, addr)
        municipality = self._resolve_municipality(pref_full, addr)
        if not pref_full or not municipality:
            return None
        area_name = self.muni_area.get(pref_full, {}).get(municipality)
        if not area_name:
            return None
        key = (pref_full, area_name)
        if key in self.area_paths:
            return key
        return self._area_key(pref_full, area_name)

    @property
    def ts_full(self):
        """津波情報の更新時（と発表中）に画面いっぱいに表示するか。既定はオフ（右下の小パネルのみ）。"""
        return bool(self.settings.get("ts_fullscreen", False))

    def set_ts_full(self, on):
        self.settings["ts_fullscreen"] = bool(on)
        save_settings(self.settings)
        self.update()

    @property
    def tsunami(self):
        if self._tsunami_test:
            return self._tsunami_test
        t = self._tsunami_real
        if t and t.get("dt") and datetime.now() - t["dt"] > timedelta(hours=TSUNAMI_STALE_H):
            return None
        return t

    @property
    def quake(self):
        return self._quake_test or self._quake_real

    def _muni_coord(self, pref, addr):
        """市区町村住所から代表座標を返す。政令市の「市」省略表記にも対応。"""
        pref_full = self._canonical_pref_full(pref, addr)
        cache_key = (pref_full, _norm(addr))
        if cache_key in self._muni_cache:
            return self._muni_cache[cache_key]
        municipality = self._resolve_municipality(pref_full, addr) if pref_full else None
        row = self.munis.get(pref_full, {}).get(municipality) if municipality else None
        result = (float(row[1]), float(row[0])) if row and len(row) >= 2 else None
        self._muni_cache[cache_key] = result
        return result

    def area_pos(self, pref, name):
        """既知の細分区域名だけを代表座標へ変換する。未知名の方角推測はしない。"""
        pref_full = self._canonical_pref_full(pref, name)
        if not pref_full or not name:
            return None
        n = _norm(name)
        for prefix in (pref_full, short_name(pref_full)):
            if prefix and n.startswith(prefix):
                n = n[len(prefix):]
                break
        table = AREA_N.get(pref_full, {})
        if n in table:
            return table[n]
        compact = n.replace("地方", "")
        for key, value in table.items():
            if _norm(key).replace("地方", "") == compact:
                return value
        return None

    def top_municipalities(self, points, max_code):
        """最大震度を観測した市区町村名（重複なし・配信順）。観測点単位の情報があるときだけ。"""
        if not max_code:
            return []
        out = []
        for pt in points or []:
            if pt.get("isArea") or norm_scale(pt.get("scale")) != max_code:
                continue
            pref, addr = pt.get("pref") or "", pt.get("addr") or ""
            name = self._resolve_municipality(pref, addr)
            if not name:                      # 対応表にない表記は、県名を除いた住所の頭をそのまま使う
                full = self._canonical_pref_full(pref, addr) or pref
                name = self._strip_full_pref_from_address(full, addr) or addr
            if name:
                full = self._canonical_pref_full(pref, addr)
                name = self.muni_display.get(full, {}).get(name, name)      # 本家の表記にそろえる
            if name and name not in out:
                out.append(name)
        return out

    def build_markers(self, points):
        """観測点・地域の震度を、正しい細分区域ごとに集約する。"""
        amax, extra = {}, []
        unresolved = []
        for pt in points or []:
            code = norm_scale(pt.get("scale"))
            if not code:
                continue

            pref_raw = pt.get("pref") or ""
            addr = pt.get("addr") or ""
            is_area = bool(pt.get("isArea"))
            pref = self._canonical_pref_full(pref_raw, addr)
            if not pref:
                unresolved.append(f"県不明: {pref_raw}/{addr}")
                continue

            key = None
            coord = None
            if is_area:
                key = self._area_key(pref, addr)
                if not key:
                    coord = self.area_pos(pref, addr)
            else:
                # 市区町村名が省略されている場合も、対応表の正式名称へ変換する。
                key = self._muni_area_key(pref, addr)
                if not key:
                    coord = self._muni_coord(pref, addr)

            if key:
                if code > amax.get(key, 0):
                    amax[key] = code
                continue

            # 対応表にない場合は実座標が取れたときだけ区域内判定する。
            # 県の重心や最寄り区域を代用すると、北部・南部を取り違えるため使わない。
            if coord:
                key = self._area_at(pref, coord)
                if key:
                    if code > amax.get(key, 0):
                        amax[key] = code
                else:
                    # 実座標は分かるが区域境界に含まれない場合、座標位置のまま表示する。
                    extra.append((coord[0], coord[1], code))
            else:
                unresolved.append(f"区域未特定: {pref_raw}/{addr} (isArea={is_area})")

        self._last_area_codes = dict(amax)
        out = [(*self.area_label[k], c) for k, c in amax.items()]
        if unresolved:
            # 省略地名や未知データを黙って消さず、ログから原因を確認できるようにする。
            self.add_log("震度マーカー未特定: " + " | ".join(unresolved[:30]))
            log_line("震度マーカー未特定: " + " | ".join(unresolved[:100]))
        return out + extra

    def handle_quake(self, data, force=False, log=True):
        """地震情報(551)を直近の地震として保持する。同じ地震の続報は前の情報とマージ。"""
        if data.get("test") and not (force or self.accept_test):
            return
        stamp = data.get("time") or ""
        if not force and stamp and stamp < self._q_stamp:
            return
        eq = data.get("earthquake") or {}
        h = eq.get("hypocenter") or {}
        lat, lon = h.get("latitude"), h.get("longitude")
        ok = (isinstance(lat, (int, float)) and isinstance(lon, (int, float))
              and -90 < lat < 90 and -180 < lon < 180)
        depth, mag = h.get("depth"), h.get("magnitude")
        qtime = eq.get("time") or ""
        new = {
            "qtime": qtime, "dt": parse_dt(qtime) or parse_dt(stamp),
            "name": h.get("name") or "",
            "lat": lat if ok else None, "lon": lon if ok else None,
            "depth": depth if isinstance(depth, (int, float)) and depth >= 0 else None,
            "mag": mag if isinstance(mag, (int, float)) and mag > 0 else None,
            "max": norm_scale(eq.get("maxScale")) or None,
            "tsunami": eq.get("domesticTsunami") or "",
            "markers": self.build_markers(data.get("points")), "test": bool(force),
        }
        new["areas"] = dict(self._last_area_codes)          # 細分区域ごとの最大震度（塗り分け用）
        cur = None if force else self._quake_real
        if (cur and not self.accept_test and qtime and cur["qtime"] and qtime < cur["qtime"]):
            if log:
                self.add_log(f"より古い地震の続報のため表示は更新しません（{new['name'] or '震源調査中'}）")
            return
        if cur and qtime and cur["qtime"] == qtime:
            for k in ("name", "lat", "lon", "depth", "mag", "max", "tsunami"):
                if new[k] in (None, ""):
                    new[k] = cur[k]
            if not new["markers"]:
                new["markers"] = cur["markers"]
                new["areas"] = cur.get("areas", {})
        if new["max"] is None and new["markers"]:
            new["max"] = max(m[2] for m in new["markers"])
        new["top_munis"] = self.top_municipalities(data.get("points"), new["max"])
        if cur and qtime and cur["qtime"] == qtime and not new["top_munis"]:
            new["top_munis"] = cur.get("top_munis", [])
        if not (new["name"] or new["markers"] or new["max"]):
            return
        if force:
            self._quake_test = new
            self._test_timer.start(TEST_SHOW_MS)
        else:
            self._quake_real = new
            if stamp:
                self._q_stamp = max(self._q_stamp, stamp)
        if log:
            sc = SCALE_LABEL.get(new["max"], "不明")
            self.add_log(f"直近の地震を{'テスト' if force else ''}更新: {new['name'] or '震源調査中'}"
                         f" 最大震度{sc}" + (f" M{new['mag']}" if new["mag"] else "")
                         + f"（各地の震度 {len(new['markers'])}か所）")
        self.update()

    def handle_tsunami(self, data, history=False, force=False, log=True):
        """津波予報(552)。発表中なら津波マップを優先表示、解除で消す。"""
        if data.get("test") and not (force or self.accept_test):
            return
        stamp = data.get("time") or ""
        if not force and stamp and stamp < self._ts_stamp:
            return
        areas, heights = {}, {}
        for a in data.get("areas") or []:
            g, n = a.get("grade") or "Unknown", a.get("name")
            if n and TS_RANK.get(g, 0) > 0:
                areas[n] = g
                v = (a.get("maxHeight") or {}).get("value")
                heights[n] = v if isinstance(v, (int, float)) else 0
        issue = data.get("issue") or {}
        dt = parse_dt(issue.get("time")) or parse_dt(stamp)
        if not force and stamp:
            self._ts_stamp = max(self._ts_stamp, stamp)
        stale = (not force and dt and datetime.now() - dt > timedelta(hours=TSUNAMI_STALE_H))
        if data.get("cancelled") or not areas or stale:
            if not force:
                had = self._tsunami_real is not None
                self._tsunami_real = None
                if log and had:
                    self.add_log("津波情報: 解除（表示を終了）")
            self.update()
            return
        info = {"areas": areas, "heights": heights, "dt": dt, "test": bool(force)}
        if force:
            self._tsunami_test = info
            self._test_timer.start(TEST_SHOW_MS)
            self.ts_alarm.play()
            self._raise_tsunami()
        else:
            prev = self._tsunami_real or {}
            pa, ph = prev.get("areas", {}), prev.get("heights", {})
            self._tsunami_real = info
            # 更新判定: 新しい地域の追加 / 警報レベルの上昇 / 予想される高さの上昇
            updated = any(n not in pa or TS_RANK[g] > TS_RANK[pa[n]] or heights[n] > ph.get(n, 0)
                          for n, g in areas.items())
            if not history and updated:
                self.ts_alarm.play()
                self._raise_tsunami()
                self.add_log("津波情報が更新されたため、津波情報の音を鳴らしました")
        if log:
            n = {r: sum(1 for g in areas.values() if TS_RANK[g] == r) for r in (3, 2, 1)}
            self.add_log(f"津波情報を{'テスト' if force else ''}更新: 大津波警報{n[3]}・津波警報{n[2]}"
                         f"・津波注意報{n[1]}区域")
        self.update()

    def fetch_info(self):
        """起動時・再接続時・定期的に、直近の地震と津波情報を履歴APIから取得する。"""
        if self.accept_test:      # サンドボックスはテスト配信のみ（本番の履歴は混ぜない）
            return
        now = time.monotonic()
        if now - self._last_fetch < 10:
            return
        self._last_fetch = now
        for code, url in ((551, HISTORY_551), (552, HISTORY_552)):
            reply = self.nam.get(QNetworkRequest(QUrl(url)))
            reply.finished.connect(partial(self._info_done, reply, code))

    def _info_done(self, reply, code):
        err, body = reply.error(), bytes(reply.readAll())
        reply.deleteLater()
        label = "地震情報" if code == 551 else "津波情報"
        if err != QNetworkReply.NetworkError.NoError:
            self.add_log(f"{label}の履歴取得に失敗しました（{reply.errorString()}）")
            return
        try:
            items = [d for d in json.loads(body) if isinstance(d, dict) and d.get("code") == code]
        except ValueError:
            items = []
        items.sort(key=lambda d: d.get("time", ""))         # 古い順に適用 → 最後が最新の状態
        for d in items:
            if code == 551:
                self.handle_quake(d, log=False)
            else:
                self.handle_tsunami(d, history=True, log=False)
        if code == 551:
            q = self._quake_real
            self.add_log(f"{label}の履歴を取得（{len(items)}件）→ 直近: "
                         + (f"{q['name'] or '震源調査中'} {ago_text(q['dt'])}" if q else "なし"))
        else:
            t = self._tsunami_real
            self.add_log(f"{label}の履歴を取得（{len(items)}件）→ "
                         + (f"発表中（{len(t['areas'])}区域）" if t and self.tsunami else "発表なし"))
        self.update()

    def _raise_tsunami(self):
        """津波情報の更新直後は、緊急地震速報の画面より津波マップを優先して表示する。"""
        self._ts_prio_until = time.monotonic() + TS_PRIORITY_MS / 1000
        QTimer.singleShot(TS_PRIORITY_MS + 200, self.update)

    def _end_info_test(self):
        self._quake_test = self._tsunami_test = None
        self.update()

    def clear_display(self):
        """テスト表示や速報表示を消して通常画面（津波／直近の地震／待機）へ戻す。"""
        self._quake_test = self._tsunami_test = None
        self.clear_warning()

    def test_tsunami(self, key):
        now = f"{datetime.now():%Y/%m/%d %H:%M:%S}"
        self.handle_tsunami({"code": 552, "cancelled": False, "time": now, "issue": {"time": now},
                             "areas": [{"name": n, "grade": g} for n, g in TS_TESTS[key].items()]},
                            force=True)

    def test_quake(self):
        lon, lat, dep, mag = 141.4, 37.3, 60, 7.4
        pts = []
        for pref, cities in self.munis.items():
            for name, (la, lo) in cities.items():
                i = estimate_intensity(mag, dep, lat, lon, la, lo)
                code = scale_from_intensity(i) if i is not None else 0
                if code:
                    pts.append({"pref": pref, "addr": pref + name, "isArea": False, "scale": code})
        now = f"{datetime.now():%Y/%m/%d %H:%M:%S}"
        self.handle_quake({"code": 551, "time": now, "issue": {"type": "DetailScale"},
                           "earthquake": {"time": now, "maxScale": max([p["scale"] for p in pts] or [0]),
                                          "domesticTsunami": "Warning",
                                          "hypocenter": {"name": "福島県沖", "latitude": lat,
                                                         "longitude": lon, "depth": dep,
                                                         "magnitude": mag}},
                           "points": pts}, force=True)

    # ---------- ログ ----------
    def log_text(self):
        state = "受信中" if self.connected else ("接続中…" if not self.last_error else f"接続エラー: {self.last_error}")
        rng = ("全国どこでも表示" if self.scope == "all" else
               f"設定地域 {self.my_label()}　震度{SCALE_LABEL.get(self.threshold, '4')}以上で表示")
        head = [f"接続先: {'サンドボックス（テスト配信）' if self.accept_test else '本番'}　状態: {state}",
                f"受信: 計{self.rx_count}件（警報{self.rx_556}件）　最終受信 {self.last_rx or 'なし'}",
                f"表示範囲: {rng}",
                "ログファイル: " + os.path.join(os.path.dirname(settings_path()), "eew_log.txt"),
                "-" * 60]
        return "\n".join(head + list(self.log_lines))

    def show_log(self):
        if self._log_dlg is None:
            self._log_dlg = LogDialog(self)
        self._log_dlg.refresh()
        self._log_dlg.show()
        self._log_dlg.raise_()
        self._log_dlg.activateWindow()

    # ---------- 速報処理 ----------
    def resolve_pref(self, label, name=""):
        """配信データの地域名 → 県の短縮名（福島・東京など）。分からなければ None。"""
        keys = getattr(self, "_prefix_keys", None)
        if keys is None:
            keys = sorted(list(self.map) + list(self.short_to_full), key=len, reverse=True)
            self._prefix_keys = keys
        for t in (label, name):
            if not t:
                continue
            if t in self.short_to_full:
                return t
            if t in self.map:
                return short_name(t)
            for k in keys:
                if t.startswith(k):
                    return short_name(k) if k in self.map else k
            for k, v in PREF_ALIASES.items():
                if k in t:
                    return v
        return None

    def handle_eew(self, data, force=False, scope=None):
        scope = scope or self.scope
        if data.get("test") and not (force or self.accept_test):
            return
        if data.get("cancelled"):
            self.clear_warning()
            return
        by_pref = {}     # 表示名(配信データの都道府県欄) -> 予想最大震度
        canon = {}       # 表示名 -> 県の短縮名（地図の色分け・地域判定用）
        for a in data.get("areas") or []:
            p = a.get("pref") or ""
            if p:
                by_pref[p] = max(by_pref.get(p, 0), area_scale(a))
                canon.setdefault(p, self.resolve_pref(p, a.get("name") or ""))
        prefs = sorted(by_pref, key=lambda p: -by_pref[p])
        if not prefs:
            return

        hypo = (data.get("earthquake") or {}).get("hypocenter") or {}
        name = hypo.get("name") or ""
        lat, lon = hypo.get("latitude"), hypo.get("longitude")
        has_pos = (isinstance(lat, (int, float)) and isinstance(lon, (int, float))
                   and -90 < lat < 90 and -180 < lon < 180)

        if not force and scope == "local":
            if not self.pref:
                self.last_note = "設定地域が未設定です（右クリック→設定地域）"
                self.update()
                return
            me = short_name(self.pref)
            official = max([by_pref[p] for p in by_pref if canon.get(p) == me] or [0])
            est_code, est_txt, has_est = 0, "", False
            mag = hypo.get("magnitude")
            if has_pos and isinstance(mag, (int, float)) and mag > 0:
                c = self.my_point()
                i = estimate_intensity(mag, hypo.get("depth"), lat, lon, c[1], c[0])
                if i is not None:
                    has_est = True
                    est_code = scale_from_intensity(i)
                    est_txt = f" 概算{SCALE_LABEL.get(est_code, '1未満')}"
            if self.city and has_est:
                pred = est_code                 # 市区町村指定: その地点の概算を優先
            else:
                pred = max(official, est_code)  # 県全体 / 概算できない場合
            ok = pred >= self.threshold
            self.last_note = (f"{name or '震源不明'}: {self.my_label()}は予想"
                              f"{SCALE_LABEL.get(pred, '1未満')}（発表{SCALE_LABEL.get(official, 'なし')}{est_txt}）"
                              f"→ {'表示' if ok else '非表示'}")
            log_line("判定 " + self.last_note)
            if not ok:
                self.update()
                return
            if me not in canon.values():
                prefs.append(me)
                canon[me] = me

        if not force and scope == "all":
            self.last_note = f"{name or '震源不明'}: 全国表示（{'・'.join(prefs)}）"
            log_line("判定 " + self.last_note)

        self.headline = (f"{name}で地震　" if name else "") + "強い揺れに警戒"

        # 配信された全都道府県が地域グループを満たす場合だけ、地域名1つにまとめる。
        # 県単位の部分的な発表は従来どおり個別表示し、地図の警報塗り分けは変更しない。
        present = {canon[p] for p in prefs if canon.get(p)}
        display_names = []
        consumed = set()
        for group_name, members in EEW_DISPLAY_GROUPS:
            member_set = set(members)
            if member_set.issubset(present):
                display_names.append(group_name)
                consumed.update(member_set)

        # 伊豆諸島は東京都とは別の表示項目として扱う。
        special_izu = any(
            "伊豆諸島" in str(a.get("pref") or "") or "伊豆諸島" in str(a.get("name") or "")
            for a in data.get("areas") or []
        )
        if special_izu:
            display_names.append("伊豆諸島")

        remaining = []
        for p in prefs:
            short = canon.get(p)
            if short and short in consumed:
                continue
            if special_izu and short == "東京" and ("伊豆諸島" in p):
                continue
            label = short if short else p
            if label not in remaining and label != "伊豆諸島":
                remaining.append(label)
        display_order = {name: i for i, name in enumerate((
            "北海道", "東北", "関東", "新潟", "北陸", "甲信", "東海", "伊豆諸島",
            "近畿", "中国", "四国", "九州", "沖縄"
        ))}
        self.areas = sorted(set(display_names + remaining),
                            key=lambda value: (display_order.get(value, 100), value))
        self.warn_full = {self.short_to_full[canon[p]] for p in prefs if canon.get(p) in self.short_to_full}
        self.epicenter = (lon, lat) if has_pos else None

        event_id = (data.get("issue") or {}).get("eventId")
        if event_id != self._last_event:
            self.alarm.play()
            self._last_event = event_id
        self.active = True
        self._clear_timer.start(SANDBOX_CLEAR_MS if self.accept_test else CLEAR_AFTER_MS)
        self.update()

    def _fetch_now(self):
        self._last_fetch = -1e9
        self.fetch_info()

    def clear_warning(self):
        self.active = False
        self._last_event = None
        self.update()

    # ---------- データ確認 ----------
    def replay_history(self, apply_filter):
        self.last_note = "過去の速報を取得中…"
        self.update()
        reply = self.nam.get(QNetworkRequest(QUrl(HISTORY_URL)))
        reply.finished.connect(partial(self._history_done, reply, apply_filter))

    def _history_done(self, reply, apply_filter):
        err, body = reply.error(), bytes(reply.readAll())
        reply.deleteLater()
        if err != QNetworkReply.NetworkError.NoError:
            self.last_note = f"履歴の取得に失敗しました（{reply.errorString()}）"
            self.update()
            return
        try:
            items = [d for d in json.loads(body)
                     if d.get("code") == 556 and not d.get("cancelled") and d.get("areas")]
        except ValueError:
            items = []
        if not items:
            self.last_note = "履歴に緊急地震速報（警報）がありません（配信元は直近約1週間分のみ保持）"
            self.update()
            return
        items.sort(key=lambda d: d.get("time", ""), reverse=True)
        d = json.loads(json.dumps(items[0]))
        d["issue"] = dict(d.get("issue") or {}, eventId=f"replay{time.time()}")
        when = items[0].get("time", "?")
        self.handle_eew(d, force=not apply_filter)
        if not apply_filter:
            self.last_note = f"履歴の実データを表示（受信時刻 {when}）"
        else:
            self.last_note = f"履歴 {when}: " + self.last_note
        self.update()

    def toggle_sandbox(self):
        self.ws_url = WS_URL if self.accept_test else SANDBOX_WS
        self.accept_test = self.ws_url != WS_URL
        self.last_note = "接続先を切替: " + ("サンドボックス（テスト配信）" if self.accept_test else "本番")
        # 前の接続先のデータ（直近の地震・津波情報）は捨てて、新しい接続先の情報に切り替える
        self._quake_real = self._quake_test = None
        self._tsunami_real = self._tsunami_test = None
        self._q_stamp = self._ts_stamp = ""
        self._ts_prio_until = 0.0
        self._last_fetch = -1e9
        self.clear_warning()
        if not self.accept_test:          # 本番に切り替えたら、直近の地震・津波情報をすぐ取り直す
            self.fetch_info()
        self.ws.close()      # 切断後、自動で再接続
        self.update()

    # ---------- テスト ----------
    def _msg(self, name, epi, areas, mag=None, depth=10):
        h = {"name": name, "latitude": epi[1], "longitude": epi[0], "depth": depth}
        if mag:
            h["magnitude"] = mag
        return {"code": 556, "test": False, "cancelled": False,
                "issue": {"eventId": f"test{time.time()}", "serial": "1"},
                "earthquake": {"hypocenter": h},
                "areas": [{"pref": p, "name": p, "scaleTo": s} for p, s in areas]}

    def test_look(self, key=None):
        name, epi, areas = TESTS[key or next(iter(TESTS))]
        self.handle_eew(self._msg(name, epi, areas), force=True)

    def test_judge(self, kind):
        if not self.pref:
            self.ask_pref()
            if not self.pref:
                return
        me = short_name(self.pref)
        c = self.my_point()
        other = "沖縄" if me != "沖縄" else "北海道"
        near_other = "東京" if me != "東京" else "神奈川"
        oc = self.centroid[self.short_to_full[other]]
        if kind == "official":      # 設定地域が発表地域に入っている
            m = self._msg(f"{self.my_label()}付近", c, [(me, 50)])
        elif kind == "estimate":    # 発表地域には無いが、近い震源で概算震度が高い
            m = self._msg("近傍の地震", (c[0] + 0.25, c[1] + 0.25), [(near_other, 50)], mag=6.8)
        else:                       # 遠方の地震 → 表示されない
            m = self._msg("遠方の地震", oc, [(other, 50)], mag=6.0)
        self.handle_eew(m, scope="local")

    # ---------- 入力 ----------
    def resizeEvent(self, e):
        self._grip.move(self.width() - self._grip.width(), self.height() - self._grip.height())

    def mousePressEvent(self, e):
        if e.button() == Qt.MouseButton.LeftButton and not self.isFullScreen():
            self._drag = e.globalPosition().toPoint() - self.frameGeometry().topLeft()

    def mouseMoveEvent(self, e):
        if self._drag is not None and e.buttons() & Qt.MouseButton.LeftButton:
            self.move(e.globalPosition().toPoint() - self._drag)

    def mouseReleaseEvent(self, e):
        self._drag = None

    def mouseDoubleClickEvent(self, e):
        self.toggle_fullscreen()

    def reset_window_size(self):
        """ウィンドウの大きさを初期状態（960x540）に戻す。全画面・最大化中は通常表示に戻してから。"""
        if self.isFullScreen() or self.isMaximized():
            self.showNormal()
        self.resize(*DEFAULT_WINDOW_SIZE)

    def toggle_fullscreen(self):
        self.showNormal() if self.isFullScreen() else self.showFullScreen()

    def toggle_on_top(self, on):
        self.setWindowFlag(Qt.WindowType.WindowStaysOnTopHint, on)
        self.show()

    def contextMenuEvent(self, e):
        m = QMenu(self)

        # 表示範囲
        sc = m.addMenu("表示範囲: " + ("全国（どこでも）" if self.scope == "all" else "設定地域のみ"))
        sg = QActionGroup(sc)
        for key, label in (("all", "全国（どこで発表されても表示）"),
                           ("local", "設定地域のみ（下の設定地域・震度で判定）")):
            a = QAction(label, sc, checkable=True)
            a.setChecked(self.scope == key)
            a.triggered.connect(partial(self.set_scope, key))
            sg.addAction(a)
            sc.addAction(a)

        # 地図の配色（地図部分だけ。震度マーカー・文字・帯などは変更しない）
        mm = m.addMenu("地図の配色: " + ("ダークモード" if self.map_theme == "dark" else "NHK風"))
        mg = QActionGroup(mm)
        for key, label in (("nhk", "NHK風（標準）"), ("dark", "ダークモード")):
            a = QAction(label, mm, checkable=True)
            a.setChecked(self.map_theme == key)
            a.triggered.connect(partial(self.set_map_theme, key))
            mg.addAction(a)
            mm.addAction(a)

        # 設定地域
        m.addAction(f"設定地域: {self.my_label()} …", self.ask_pref)

        # 震度
        tm = m.addMenu(f"表示する震度: {SCALE_LABEL.get(self.threshold, '4')}以上")
        tg = QActionGroup(tm)
        for code, label in SCALES[2:]:
            a = QAction(f"震度{label}以上", tm, checkable=True)
            a.setChecked(code == self.threshold)
            a.triggered.connect(partial(self.set_threshold, code))
            tg.addAction(a)
            tm.addAction(a)

        # サウンド
        sm = m.addMenu("サウンド")
        f = self.alarm.find_file()
        sm.addAction(f"現在: {os.path.basename(f) if f else '内蔵の汎用警告音'}").setEnabled(False)
        sm.addAction("音声ファイルを選択…", self.pick_sound)
        sm.addAction("既定に戻す", self.reset_sound)
        sm.addAction("音を鳴らす", self.alarm.play)
        sm.addSeparator()
        tf = self.ts_alarm.find_file()
        sm.addAction(f"津波情報の音: {os.path.basename(tf) if tf else '内蔵の汎用音'}").setEnabled(False)
        sm.addAction("津波情報の音声ファイルを選択…", self.pick_ts_sound)
        sm.addAction("津波情報の音を既定に戻す", self.reset_ts_sound)
        sm.addAction("津波情報の音を鳴らす", self.ts_alarm.play)

        # テスト
        t = m.addMenu("テスト表示")
        t.addSection("見た目の確認（判定なしで表示）")
        for key in TESTS:
            t.addAction(key, partial(self.test_look, key))
        t.addSection("判定の確認（設定地域・震度が適用される）")
        t.addAction("設定地域に震度5強の発表 → 表示される", partial(self.test_judge, "official"))
        t.addAction("近い震源で概算が高い → 表示される", partial(self.test_judge, "estimate"))
        t.addAction("遠方の地震 → 表示されない", partial(self.test_judge, "far"))
        t.addSection("津波情報の表示確認（NHK風・%d秒で自動的に戻る）" % (TEST_SHOW_MS // 1000))
        for key in TS_TESTS:
            t.addAction(key, partial(self.test_tsunami, key))
        t.addSection("直近の地震の表示確認（NHK風）")
        t.addAction("福島県沖 M7.4（各地の震度を概算して表示）", self.test_quake)

        dm = m.addMenu("データ確認")
        dm.addAction(f"受信: {'接続中' if self.connected else '未接続'}／計{self.rx_count}件"
                     f"（警報{self.rx_556}件）／最終 {self.last_rx or 'なし'}").setEnabled(False)
        dm.addAction("接続先: " + ("サンドボックス（テスト配信）" if self.accept_test else "本番")).setEnabled(False)
        dm.addAction("接続先を切替（本番⇔サンドボックス）", self.toggle_sandbox)
        dm.addAction("過去の実際の速報を表示（判定なし）", partial(self.replay_history, False))
        dm.addAction("過去の実際の速報を表示（設定地域の判定あり）", partial(self.replay_history, True))
        ts, qk = self.tsunami, self.quake
        dm.addAction("津波情報: " + (f"発表中（{len(ts['areas'])}区域）" if ts else "なし")).setEnabled(False)
        dm.addAction("直近の地震: " + (f"{qk['name'] or '震源調査中'}（{ago_text(qk['dt'])}）" if qk else "なし")).setEnabled(False)
        dm.addAction("地震・津波情報を今すぐ取得", self._fetch_now)

        m.addAction("ログ…", self.show_log)
        fa = m.addAction("津波情報の更新時に画面いっぱいに表示")
        fa.setCheckable(True)
        fa.setChecked(self.ts_full)
        fa.toggled.connect(self.set_ts_full)
        m.addAction("表示をクリア（通常画面へ）", self.clear_display)
        m.addSeparator()
        m.addAction("全画面 切替", self.toggle_fullscreen)
        m.addAction("ウィンドウサイズを初期状態に戻す", self.reset_window_size)
        top = QAction("常に最前面", m, checkable=True)
        top.setChecked(bool(self.windowFlags() & Qt.WindowType.WindowStaysOnTopHint))
        top.toggled.connect(self.toggle_on_top)
        m.addAction(top)
        m.addSeparator()
        m.addAction("終了", QApplication.quit)
        m.exec(e.globalPos())

    def keyPressEvent(self, e):
        k = e.key()
        if k == Qt.Key.Key_F:
            self.toggle_fullscreen()
        elif k == Qt.Key.Key_Q:
            QApplication.quit()
        elif k == Qt.Key.Key_Escape and self.isFullScreen():
            self.showNormal()
        elif k == Qt.Key.Key_T:
            self.test_look()
        elif k == Qt.Key.Key_C:
            self.clear_display()

    def _toggle_blink(self):
        self._blink = not self._blink
        if self.active or self._tsunami_test or self._tsunami_real:
            self.update()

    # ---------- 描画 ----------
    @staticmethod
    def _grad(x0, y0, x1, y1, stops):
        g = QLinearGradient(x0, y0, x1, y1)
        for pos, col in stops:
            g.setColorAt(pos, QColor(col))
        return QBrush(g)

    def paintEvent(self, _):
        p = QPainter(self)
        p.setRenderHint(QPainter.RenderHint.Antialiasing)
        W, H = self.width(), self.height()
        p.fillRect(0, 0, W, H, QColor("#000000"))
        full = self.ts_full and self.tsunami          # 設定「津波情報を画面いっぱいに表示」
        bottom, right, max_h = H - 6, W, None
        if full and time.monotonic() < self._ts_prio_until:
            self._paint_tsunami(p, W, H)         # 津波情報の更新直後は速報より優先
        elif self.active:                        # 緊急地震速報
            self._paint_graphic(p, W, H)
            es, L = self._eew_layout(W, H)       # 白い枠をはみ出さないよう、青い本体の右下に収める
            bx, by, bw, bh = L["body"]
            bottom, right, max_h = (by + bh) * es - 3 * es, (bx + bw) * es - 3 * es, bh * es - 6 * es
        elif full:                               # 津波情報が出ていればそちらを優先
            self._paint_tsunami(p, W, H)
        elif self.quake:                         # 速報が無いときは直近の地震
            self._paint_quake(p, W, H)
            bottom = H - 28 * self._quake_scale(W, H)
        else:
            self._paint_idle(p, W, H)
        if self.tsunami and not full:            # 既定: 津波情報は常に右下の小パネルで表示
            self._paint_ts_panel(p, W, H, bottom, right, max_h)
        if self.accept_test:                     # サンドボックス接続中は、どの画面でも常に表示
            self._paint_sandbox_badge(p, W, H)

    def _paint_sandbox_badge(self, p, W, H):
        px = max(10.0, min(W / 75.0, H / 42.0))
        text = "テスト配信（サンドボックス）に接続中"
        f = QFont(FONT)
        f.setPixelSize(int(px))
        f.setBold(True)
        p.setFont(f)
        tw = p.fontMetrics().horizontalAdvance(text)
        r = QRectF((W - tw) / 2 - px * 0.8, 0, tw + px * 1.6, px * 1.5)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(255, 140, 0, 235))
        p.drawRoundedRect(r.adjusted(0, -px, 0, 0), px * 0.5, px * 0.5)
        p.setPen(QColor("#000000"))
        p.drawText(r, Qt.AlignmentFlag.AlignCenter, text)

    def _paint_idle(self, p, W, H):
        p.setPen(QColor("#FFFFFF"))
        p.setFont(QFont(FONT, max(12, int(H * 0.055)), QFont.Weight.Bold))
        p.drawText(QRectF(0, 0, W, H), Qt.AlignmentFlag.AlignCenter,
                   "緊急地震速報は発表されていません。")

    def _text(self, p, px, color, x, cy, text, bold=True, maxw=None, align_center=False,
              align_right=False):
        """px・x・cy・maxw はすべてウィンドウ上のピクセル値。"""
        size = px
        while True:
            f = QFont(FONT)
            f.setPixelSize(max(1, int(round(size))))
            f.setBold(bold)
            p.setFont(f)
            w = p.fontMetrics().horizontalAdvance(text)
            if maxw is None or w <= maxw or size <= 6:
                break
            size -= 0.5
        p.setPen(color)
        left = x - w / 2 if align_center else (x - w if align_right else x)
        h = p.fontMetrics().height()
        p.drawText(QPointF(left, cy - h / 2 + p.fontMetrics().ascent()), text)

    def _eew_layout(self, W, H):
        """窓の縦横比に合わせてパーツの配置を組み替える。部品の大きさ・文字の比率は変えず、
        余った分は地図や本文の領域を広げて使う（横長=右の帯が伸びる／縦長=地図の下に本文を積む）。"""
        if W / H >= 1.5:                                    # 横並び（元の配置を広げる）
            s = min(W / G_W, H / G_H)
            Lw, Lh = W / s, H / s
            dx, dy = Lw - G_W, Lh - G_H
            return s, dict(map=(2, 2, 136, 159 + dy), head=(140, 4, 350 + dx, 32),
                           body=(140, 36, 350 + dx, 123 + dy), hx=149, hcy=52.5,
                           area=(149, 72, 337 + dx, 84 + dy), acy=89.5)
        s = W / G_W                                         # 縦長: 地図を上、本文を下に積む
        Lw, Lh = G_W, H / s
        mh = max(160.0, min(Lh * 0.5, 440.0))
        py = 2 + mh + 3
        bh = Lh - 2 - (py + 32)
        return s, dict(map=(2, 2, Lw - 4, mh), head=(2, py, Lw - 4, 32),
                       body=(2, py + 32, Lw - 4, bh), hx=11, hcy=py + 32 + 16.5,
                       area=(11, py + 32 + 36, Lw - 22, max(20.0, bh - 39)), acy=py + 32 + 36 + 17.5)

    def _paint_graphic(self, p, W, H):
        s, L = self._eew_layout(W, H)
        R = lambda x, y, w, h: QRectF(x * s, y * s, w * s, h * s)

        p.fillRect(QRectF(0, 0, W, H), COL_FRAME)

        # 地図パネル
        self._paint_map(p, R(*L["map"]), s)

        # 赤い見出し帯
        hr = R(*L["head"])
        p.fillRect(hr, self._grad(0, hr.top(), 0, hr.bottom(), HEAD_GRAD))
        self._text(p, HEAD_TEXT_PX * s, COL_HEAD_TEXT, hr.center().x(), hr.center().y(),
                   "緊急地震速報（気象庁）", maxw=hr.width() * 0.95, align_center=True)

        # 本文背景：NHK風は従来の青、ダークモードは地図と統一した黒系
        br_ = R(*L["body"])
        if self.map_theme == "dark":
            body_dark_grad = [(0.00, "#292B2F"), (0.25, "#24262A"),
                              (0.78, "#202226"), (1.00, "#1B1D21")]
            p.fillRect(br_, self._grad(0, br_.top(), 0, br_.bottom(), body_dark_grad))
        else:
            p.fillRect(br_, self._grad(0, br_.top(), 0, br_.bottom(), BODY_GRAD))
        left = L["hx"] * s
        self._text(p, HEADLINE_PX * s, COL_HEADLINE, left, L["hcy"] * s,
                   self.headline, maxw=br_.right() - 6 * s - left)

        # 白の地域名（収まるまで縮小・折り返し）
        area = R(*L["area"])
        # 都道府県名は1つのまとまりとして扱い、名前の途中では折り返さない
        size = AREA_PX * s
        names = list(self.areas)
        while True:
            f = QFont(FONT); f.setPixelSize(max(1, int(round(size)))); f.setBold(True)
            p.setFont(f)
            fm = p.fontMetrics()
            sep = fm.horizontalAdvance("　")
            lines, cur, cur_w = [], [], 0
            for n in names:
                w_n = fm.horizontalAdvance(n)
                add = w_n if not cur else sep + w_n
                if cur and cur_w + add > area.width():
                    lines.append(cur); cur, cur_w = [n], w_n
                else:
                    cur.append(n); cur_w += add
            if cur:
                lines.append(cur)
            line_h = fm.height()
            widest = max([fm.horizontalAdvance(n) for n in names] or [0])
            if (widest <= area.width() and len(lines) * line_h <= area.height()) or size <= 6:
                break
            size -= 0.5
        top = (L["acy"] * s - line_h / 2) if len(lines) == 1 else area.top()
        p.setPen(COL_AREA_TEXT)
        for i, ln in enumerate(lines):
            y = top + i * line_h
            p.drawText(QPointF(area.left(), y + fm.ascent()), "　".join(ln))

    # ---------- 描画: 津波マップ（NHK風） ----------
    @staticmethod
    def _scene(W, H, x, y, w, h, fill=0.96):
        """仮想キャンバス上の領域(x,y,w,h)を、縦横比を保ったまま窓いっぱいに収める倍率と原点。"""
        sc = min(W / w, H / h) * fill
        return sc, (W - w * sc) / 2 - x * sc, (H - h * sc) / 2 - y * sc

    def _ts_fallback(self, areas):
        """予報区名が一致しなかった地域を、県単位の最大の警報レベルにまとめる。"""
        fb = {}
        for name, g in areas.items():
            if name not in self.ts_regions:
                pf = self.resolve_pref(name)
                if pf and TS_RANK[g] > TS_RANK.get(fb.get(pf), 0):
                    fb[pf] = g
        return fb

    @staticmethod
    def _ts_rank(areas, fb, region, pref):
        g = areas.get(region) or fb.get(short_name(pref))
        return TS_RANK.get(g, 0)

    def _ts_draw(self, p, xf, kind, areas, fb, sc):
        # 先に警報の色の太線を引き、その上に陸地を重ねる → 色が海側の帯として見える（本家風）。点滅する
        p.save()
        p.setWorldTransform(xf)
        p.setBrush(Qt.BrushStyle.NoBrush)
        if self._blink:
            by_rank = {}
            for pref, region, poly, k in self.ts_coast:
                if k == kind:
                    r = self._ts_rank(areas, fb, region, pref)
                    if r:
                        by_rank.setdefault(r, []).append(poly)
            for r in sorted(by_rank):              # 重い警報レベルほど上に重ねる
                pen = QPen(TS_COL[r], 12.0 * sc)
                pen.setCosmetic(True)
                pen.setCapStyle(Qt.PenCapStyle.RoundCap)
                pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
                p.setPen(pen)
                for poly in by_rank[r]:
                    p.drawPolyline(poly)
        pen = QPen(MAP_DARK_EDGE if self.map_theme == "dark" else TS_EDGE, 0.6 * sc)
        pen.setCosmetic(True)
        p.setPen(pen)
        p.setBrush(QBrush(MAP_DARK_LAND if self.map_theme == "dark" else TS_LAND))
        p.drawPath(self.ts_land[kind])
        p.restore()

    def _paint_tsunami(self, p, W, H):
        """津波マップを画面いっぱいに表示（設定で有効にしたとき）。"""
        p.fillRect(0, 0, W, H, MAP_DARK_SEA if self.map_theme == "dark" else TS_SEA)
        self._draw_ts_scene(p, QRectF(0, 0, W, H))

    def _quake_scale(self, W, H):
        return max(0.5, min(W / 380.0, H / 360.0))

    def _paint_ts_panel(self, p, W, H, bottom, right=None, max_h=None):
        """津波マップを画面右下の小さなパネルとして重ねて表示（常にこの位置）。
        right/bottom は置く場所の右端・下端（緊急地震速報では白い枠の内側＝青い本体の右下）。"""
        right = W if right is None else right
        ph = min(0.32 * W / 1.4, 0.45 * H, bottom - 6, max_h if max_h else 1e9)
        if ph < 40:
            return
        pw = ph * 1.4
        r = QRectF(right - pw, bottom - ph, pw, ph)
        p.fillRect(r, QColor(31, 33, 37, 220) if self.map_theme == "dark" else QColor(25, 56, 146, 185))
        self._draw_ts_scene(p, r)

    def _draw_ts_scene(self, p, rect):
        ts = self.tsunami
        areas = ts["areas"]
        fb = self._ts_fallback(areas)
        p.save()
        p.setClipRect(rect)
        # 本土・沖縄・小笠原の枠・凡例までを、縦横比を保ったまま矩形に収める
        sc, ox, oy = self._scene(rect.width(), rect.height(), 118, 8, 442, 327)
        ox += rect.left()
        oy += rect.top()
        X = lambda x: ox + x * sc
        Y = lambda y: oy + y * sc

        xf = make_xf(TS_MAIN_BBOX, TS_MAIN_RECT, sc, ox, oy, TS_STRETCH)
        self._ts_draw(p, xf, "main", areas, fb, sc)

        # 沖縄（挿入枠）
        bx, by, bw, bh = TS_OKI_BOX
        box = QRectF(X(bx), Y(by), bw * sc, bh * sc)
        oxf = make_xf(TS_OKI_BBOX, (bx + 3, by + 3, bw - 6, bh - 6), sc, ox, oy, TS_STRETCH)
        p.save()
        p.setClipRect(box)
        self._ts_draw(p, oxf, "oki", areas, fb, sc)
        p.restore()
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(MAP_DARK_FRAME if self.map_theme == "dark" else TS_FRAME, 1.8 * sc))
        p.drawRect(box)
        self._text(p, 14 * sc, QColor("#FFFFFF"), box.right() - 36 * sc, box.bottom() - 14 * sc,
                   "沖縄", align_center=True)

        # 小笠原（挿入枠）
        gx, gy, gw, gh = TS_OGA_BOX
        gbox = QRectF(X(gx), Y(gy), gw * sc, gh * sc)
        gxf = make_xf(TS_OGA_BBOX, (gx + 5, gy + 11, gw - 10, gh - 32), sc, ox, oy, TS_STRETCH)
        p.save()
        p.setClipRect(gbox)
        self._ts_draw(p, gxf, "oga", areas, fb, sc)
        p.restore()
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(MAP_DARK_FRAME if self.map_theme == "dark" else TS_FRAME, 1.8 * sc))
        p.drawRect(gbox)
        self._text(p, 14 * sc, QColor("#FFFFFF"), gbox.center().x(), gbox.bottom() - 11 * sc,
                   "小笠原", align_center=True)

        # 更新時刻（左上）
        dt = ts.get("dt")
        if dt:
            self._text(p, 17 * sc, QColor("#FFFFFF"), rect.left() + 8 * sc, rect.top() + 14 * sc,
                       f"{dt.day}日{dt.hour}時{dt.minute}分更新")
        # 凡例（右下）
        for i, (rank, kanji, label) in enumerate(TS_LEGEND):
            cy = 287 + i * 18.5
            self._text(p, 13.5 * sc, QColor("#FFFFFF"), X(433), Y(cy), kanji)
            p.setPen(Qt.PenStyle.NoPen)
            p.setBrush(QBrush(TS_COL[rank]))
            p.drawRect(QRectF(X(452), Y(cy - 4.5), 30 * sc, 9 * sc))
            self._text(p, 13.5 * sc, QColor("#FFFFFF"), X(490), Y(cy), label)
        if ts.get("test"):
            self._text(p, 11 * sc, QColor("#FFD21F"), rect.left() + 8 * sc, rect.bottom() - 10 * sc, "テスト表示")
        p.restore()

    # ---------- 描画: 直近の地震（NHK風の震度マップ） ----------
    def _draw_max_box(self, p, r, sc, code):
        bg, fg, label = INT_STYLE.get(code, (C("#555B66"), C("#FFFFFF"), "－"))
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, 90))
        p.drawRect(r.translated(1.8 * sc, 2.2 * sc))
        g = QLinearGradient(r.left(), r.top(), r.left(), r.bottom())
        g.setColorAt(0.0, bg.lighter(112))
        g.setColorAt(1.0, bg.darker(108))
        p.setBrush(QBrush(g))
        p.setPen(QPen(C("#F2D13A") if code == 70 else bg.darker(140), (2.2 if code == 70 else 1.0) * sc))
        p.drawRect(r)
        self._text(p, 12.5 * sc, fg, r.center().x(), r.top() + 11.5 * sc, "最大震度", align_center=True)
        self._text(p, 29 * sc, fg, r.center().x(), r.top() + 31.5 * sc, label,
                   align_center=True, maxw=r.width() - 8 * sc)

    def _draw_marker(self, p, x, y, code, sc):
        bg, fg, _label = INT_STYLE[code]
        m = 17.0 * sc
        border = C("#F2D13A") if code == 70 else (C("#B2111F") if code in (55, 60) else C("#F6EDEF"))
        p.setPen(QPen(border, 0.9 * sc))
        p.setBrush(QBrush(bg))
        p.drawRoundedRect(QRectF(x - m / 2, y - m / 2, m, m), 2.5 * sc, 2.5 * sc)
        digit, sign = MARK_PARTS[code]
        if sign:
            self._text(p, 12.5 * sc, fg, x - 1.8 * sc, y, digit, align_center=True)
            self._text(p, 9 * sc, fg, x + 4.6 * sc, y - 3.4 * sc, sign, align_center=True)
        else:
            self._text(p, 13.5 * sc, fg, x, y, digit, align_center=True)

    def _paint_quake(self, p, W, H):
        q = self.quake
        sc = self._quake_scale(W, H)                    # UIの大きさ。縦横比を保ちつつ窓に合わせる
        p.fillRect(0, 0, W, H, MAP_DARK_SEA if self.map_theme == "dark" else Q_SEA)
        bar_h = 28 * sc
        x0 = max(8 * sc, min(0.17 * W, W - 373 * sc - 8 * sc))    # 見出しの左端（右にはみ出さない）
        y0 = 18 * sc
        top_h = y0 + 54 * sc

        # 最大震度を観測した市町村の一覧（本家のように左側のパネルに表示）
        panel = self._munis_panel_layout(p, q.get("top_munis") or [], x0, y0 + 51 * sc, W, H, bar_h, sc)

        # 表示範囲: 各地の震度と震源が収まるように（窓の中の、見出しと下帯の間に収める）
        mk = q["markers"]
        for th in (30, 20, 10):
            sel = [m for m in mk if m[2] >= th]
            if len(sel) >= 3:
                break
        pts = [(m[0], m[1]) for m in sel]
        epi = None
        if q["lon"] is not None and 122 <= q["lon"] <= 150 and 23 <= q["lat"] <= 47:
            epi = (q["lon"], q["lat"])
            pts.append(epi)
        if pts:
            lons, lats = [a for a, _ in pts], [b for _, b in pts]
            x0g, x1g, y0g, y1g = min(lons), max(lons), min(lats), max(lats)
            px, py = max(0.6, (x1g - x0g) * 0.1), max(0.5, (y1g - y0g) * 0.1)
            x0g, x1g, y0g, y1g = x0g - px, x1g + px, y0g - py, y1g + py
            if x1g - x0g < 3.4:
                c = (x0g + x1g) / 2
                x0g, x1g = c - 1.7, c + 1.7
            if y1g - y0g < 2.4:
                c = (y0g + y1g) / 2
                y0g, y1g = c - 1.2, c + 1.2
            bbox = (x0g, y0g, x1g, y1g)
        else:
            bbox = TS_MAIN_BBOX
        left = 14 * sc if not panel else panel["rect"].right() + 8 * sc      # 一覧の右側に地図を寄せる
        fit = (left, top_h, max(50.0, W - 14 * sc - left), max(50.0, H - top_h - bar_h - 6 * sc))
        proj, _ = make_proj(bbox, fit, 1.0, 0.0, 0.0, 1.0)

        # 陸地: 細分区域（区分の境目）・県境・影。離島も含む。メルカトル座標の経路を変換行列で描く
        x0b, y0b, x1b, y1b = bbox
        rx, ry, rw, rh = fit
        sk = min(rw / math.radians(x1b - x0b), rh / (merc_y(y1b) - merc_y(y0b)))
        cx, cy = rx + rw / 2, ry + rh / 2
        mx, my = math.radians((x0b + x1b) / 2), (merc_y(y0b) + merc_y(y1b)) / 2
        tx, ty = cx - mx * sk, cy + my * sk
        p.save()
        p.setWorldTransform(QTransform(sk, 0, 0, -sk, tx + 1.8 * sc, ty + 2.6 * sc))     # 影
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QBrush(MAP_DARK_SHADOW if self.map_theme == "dark" else Q_SHADOW))
        for path in self.pref_paths.values():
            p.drawPath(path)
        p.setWorldTransform(QTransform(sk, 0, 0, -sk, tx, ty))
        p.setBrush(QBrush(MAP_DARK_LAND if self.map_theme == "dark" else Q_LAND))
        pen = QPen(MAP_DARK_AREA if self.map_theme == "dark" else Q_AREA_EDGE, 0.9 * sc)               # 区分の境目
        pen.setCosmetic(True)
        p.setPen(pen)
        codes = q.get("areas") or {}
        for path in self.area_paths.values():
            p.drawPath(path)
        p.setBrush(QBrush(MAP_DARK_LAND if self.map_theme == "dark" else Q_LAND))
        pen = QPen(MAP_DARK_EDGE if self.map_theme == "dark" else Q_LAND_EDGE, 1.3 * sc)               # 県境と海岸線（太線）
        pen.setCosmetic(True)
        pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
        p.setPen(pen)
        p.setBrush(Qt.BrushStyle.NoBrush)
        for path in self.pref_paths.values():
            p.drawPath(path)
        p.restore()

        # 震源 ×（本家風。震度マーカーより後ろに描く）
        if epi:
            c = proj(*epi)
            r = 7.0 * sc
            for col, wd in ((C("#F7F13A"), 8.2), (C("#C80A0A"), 4.9)):
                pen = QPen(col, wd * sc)
                pen.setCapStyle(Qt.PenCapStyle.SquareCap)
                p.setPen(pen)
                p.drawLine(QPointF(c.x() - r, c.y() - r), QPointF(c.x() + r, c.y() + r))
                p.drawLine(QPointF(c.x() - r, c.y() + r), QPointF(c.x() + r, c.y() - r))

        # 各区分の震度（区分ごとに1つ・間引かない。混み合うときはマーカーを小さくして全部出す）
        pos = []
        for lon, lat, code in q["markers"]:
            pt = proj(lon, lat)
            if -20 <= pt.x() <= W + 20 and -20 <= pt.y() <= H + 20:
                pos.append((pt.x(), pt.y(), code))
        scale = 1.0
        if len(pos) > 1:
            nn = []
            for i, (x, y, _c) in enumerate(pos):
                d = min((max(abs(x - u), abs(y - v)) for j, (u, v, _w) in enumerate(pos) if j != i),
                        default=1e9)
                nn.append(d)
            nn.sort()
            ref = nn[len(nn) // 10]                      # 混み具合の目安（近い方から10%点）
            scale = max(0.5, min(1.0, ref / (17.0 * sc)))
        for x, y, code in sorted(pos, key=lambda t: t[2]):      # 弱い順に描いて強い震度を手前に
            self._draw_marker(p, x, y, code, sc * scale)

        # 左上: 最大震度 / 日時・マグニチュードの帯（本家風: 箱と帯は隙間なく、Mは黄色）
        self._draw_max_box(p, QRectF(x0, y0, 107 * sc, 48 * sc), sc, q["max"])
        dt = q["dt"]
        txt = f"{dt.day}日 {dt.hour}時{dt.minute}分ごろ" if dt else "発生時刻不明"
        main_w = 160 if q["mag"] else 240
        bx = x0 + 107 * sc
        bar = QRectF(bx, y0, 240 * sc, 26 * sc)
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(0, 0, 0, 80))
        p.drawRect(bar.translated(1.6 * sc, 2.0 * sc))
        p.setBrush(QBrush(Q_BAR))
        p.setPen(QPen(C("#93A0EA"), 1.0 * sc))
        p.drawRect(bar)
        self._text(p, 15 * sc, QColor("#FFFFFF"), bx + main_w * sc / 2, bar.center().y(), txt,
                   align_center=True, maxw=main_w * sc - 8 * sc)
        if q["mag"]:
            sx = bx + main_w * sc
            p.setPen(QPen(C("#93A0EA"), 1.0 * sc))
            p.drawLine(QPointF(sx, y0 + 2 * sc), QPointF(sx, y0 + 24 * sc))
            mcx = sx + (240 - main_w) * sc / 2
            for dx in (-0.7, 0.0, 0.7):                     # 重ね描きで太字（極太）にする
                for dy in (-0.4, 0.4):
                    self._text(p, 17 * sc, C("#F4F23A"), mcx + dx * sc, bar.center().y() + dy * sc,
                               f"M {q['mag']:.1f}", align_center=True, maxw=(240 - main_w) * sc - 8 * sc)

        # 最大震度を観測した市町村の一覧
        if panel:
            self._draw_munis_panel(p, panel, sc)

        # 右上: 「直近の地震」と経過時間
        self._text(p, 11 * sc, QColor("#DCE4FF"), W - 8 * sc, 9 * sc,
                   "直近の地震情報　" + ago_text(dt), bold=False, align_right=True)

        # 下部: 震源・深さ・津波（窓の下端いっぱいの帯）
        p.setPen(Qt.PenStyle.NoPen)
        p.setBrush(QColor(8, 20, 70, 190))
        p.drawRect(QRectF(0, H - bar_h, W, bar_h))
        parts = [f"震源地 {q['name']}" if q["name"] else "震源・規模を調査中"]
        if q["depth"] is not None:
            parts.append("深さ ごく浅い" if q["depth"] == 0 else f"深さ 約{int(q['depth'])}km")
        note = Q_TSUNAMI_NOTE.get(q["tsunami"], "")
        if note:
            parts.append(note)
        reserve = 70 * sc if q.get("test") else 0
        self._text(p, 13.5 * sc, QColor("#FFFFFF"), 10 * sc, H - bar_h / 2, "　".join(parts),
                   maxw=W - 20 * sc - reserve)
        if q.get("test"):
            self._text(p, 11 * sc, QColor("#FFD21F"), W - 8 * sc, H - bar_h / 2, "テスト表示", align_right=True)

    def _munis_panel_layout(self, p, names, x, top, W, H, bar_h, sc):
        """市町村名の一覧パネルの大きさを決める（縦に並べ、足りなければ列を増やす）。"""
        if not names:
            return None
        avail_h = H - bar_h - 8 * sc - top
        max_w = 0.46 * W
        pad = 7 * sc
        for px in (15.0, 14.0, 13.0, 12.0, 11.0, 10.0, 9.0):
            f = QFont(FONT)
            f.setPixelSize(max(1, int(round(px * sc))))
            f.setBold(True)
            p.setFont(f)
            fm = p.fontMetrics()
            rowh = px * sc * 1.45
            rows = min(PANEL_MAX_ROWS, int((avail_h - 2 * pad) // rowh))
            if rows < 3:
                continue
            colw = max(fm.horizontalAdvance(n) for n in names) + 2 * pad
            cols = -(-len(names) // rows)
            if cols * colw <= max_w:
                use = names
                break
        else:                                              # 入り切らないときは「ほかN」で省略
            px = 9.0
            f = QFont(FONT)
            f.setPixelSize(max(1, int(round(px * sc))))
            f.setBold(True)
            p.setFont(f)
            fm = p.fontMetrics()
            rowh = px * sc * 1.45
            rows = max(3, min(PANEL_MAX_ROWS, int((avail_h - 2 * pad) // rowh)))
            colw = max(fm.horizontalAdvance(n) for n in names) + 2 * pad
            cols = max(1, int(max_w // colw))
            keep = rows * cols - 1
            use = names[:keep] + [f"ほか{len(names) - keep}市町村"]
            colw = max(colw, fm.horizontalAdvance(use[-1]) + 2 * pad)
        n_rows = min(rows, len(use))
        n_cols = -(-len(use) // n_rows)
        rect = QRectF(x, top, n_cols * colw, n_rows * rowh + 2 * pad)
        # 本家のように、満杯の列は全高、最後の端数の列はその行数ぶんだけの高さにする
        full, rest = divmod(len(use), n_rows)
        parts = []
        if full:
            parts.append(QRectF(x, top, full * colw, n_rows * rowh + 2 * pad))
        if rest:
            parts.append(QRectF(x + full * colw, top, colw, rest * rowh + 2 * pad))
        return {"rect": rect, "parts": parts, "names": use, "rows": n_rows, "colw": colw, "rowh": rowh,
                "px": px * sc, "pad": pad}

    def _draw_munis_panel(self, p, L, sc):
        r = L["rect"]
        shape = QPainterPath()
        for part in L["parts"]:
            sub = QPainterPath()
            sub.addRect(part)
            shape = shape.united(sub)
        p.setPen(QPen(C("#EEF0F5"), 1.8 * sc))               # 白い縁
        p.setBrush(QColor(0, 0, 0, 85))                      # 黒の半透明（下の地図が透ける）
        p.drawPath(shape)
        for i, name in enumerate(L["names"]):
            col, row = divmod(i, L["rows"])                 # 上から下へ、右の列へ
            x = r.left() + col * L["colw"] + L["pad"]
            cy = r.top() + L["pad"] + (row + 0.5) * L["rowh"]
            self._text(p, L["px"], QColor(0, 0, 40, 160), x + 0.8 * sc, cy + 0.8 * sc, name)
            self._text(p, L["px"], QColor("#FFFFFF"), x, cy, name)

    def _paint_map(self, p, rect, sf):
        p.save()
        p.setClipRect(rect)
        if self.map_theme == "dark":
            p.fillRect(rect, MAP_DARK_SEA)
        else:
            p.fillRect(rect, self._grad(0, rect.top(), 0, rect.bottom(), SEA_GRAD))

        targets = self.warn_full or set(self.map)
        pts = [pt for n in targets for poly in self.map.get(n, []) for pt in poly]
        lons = [q[0] for q in pts]; lats = [q[1] for q in pts]
        cx, cy = (min(lons) + max(lons)) / 2, (min(lats) + max(lats)) / 2
        k = math.cos(math.radians(cy))
        lat_span = max(max(lats) - min(lats), MAP_MIN_SPAN)
        lon_span = max((max(lons) - min(lons)) * k, MAP_MIN_SPAN * 0.9)
        scale = min(rect.height() / (lat_span * MAP_ZOOM), rect.width() / (lon_span * MAP_ZOOM))

        def proj(lon, lat):
            return QPointF(rect.center().x() + (lon - cx) * k * scale,
                           rect.center().y() - (lat - cy) * scale)

        def draw(names, fill, edge, width):
            p.setBrush(QBrush(fill))
            p.setPen(QPen(edge, width))
            for n in names:
                for poly in self.map.get(n, []):
                    p.drawPolygon(QPolygonF([proj(a, b) for a, b in poly]))

        draw([n for n in self.map if n not in self.warn_full], MAP_DARK_LAND if self.map_theme == "dark" else COL_LAND, MAP_DARK_EDGE if self.map_theme == "dark" else COL_LAND_EDGE, 0.6 * sf)
        draw(self.warn_full, COL_WARN, COL_WARN_EDGE, 0.8 * sf)

        if self.epicenter and self._blink:
            c = proj(*self.epicenter)
            r = 7.0 * sf                     # 形は通常画面の×と同じ（色だけ違う）
            for col, wd in ((COL_EPI_EDGE, 8.2), (COL_EPI, 4.9)):
                pen = QPen(col, wd * sf)
                pen.setCapStyle(Qt.PenCapStyle.SquareCap)
                p.setPen(pen)
                p.drawLine(QPointF(c.x() - r, c.y() - r), QPointF(c.x() + r, c.y() + r))
                p.drawLine(QPointF(c.x() - r, c.y() + r), QPointF(c.x() + r, c.y() - r))
        p.restore()
        p.setClipping(False)
        p.setBrush(Qt.BrushStyle.NoBrush)
        p.setPen(QPen(MAP_DARK_FRAME if self.map_theme == "dark" else COL_MAP_FRAME, 1.0 * sf))
        p.drawRect(rect)

# ====================== 埋め込みデータ（都道府県の形・市区町村の座標） ======================
# 外部ファイル不要でexe化できるよう、JSONをzlib圧縮+base64で埋め込んでいます。
MAP_DATA_B64 = (
    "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"
    "cPLROpte51c6doLf/OYf/h+W7MmS"
)

# 気象庁の地震情報の細分区域（188区域）の境界。国土数値情報の市町村境界（smartnews-smri/japan-topography）を、
# 気象庁の震度観測点データ（iku55/jma_int_stations）の「市町村→細分区域」対応でまとめて作成。離島を含む。
# 内容: areas=区域の輪郭(差分符号化), labels=震度表示位置, prefs=県の輪郭, coast=県ごとの海岸線, muni=市町村→区域
AREA_DATA_B64 = (
    "eNrkvcuudU1yHPYuHK8FVGXd+SoCBxr4AWwPxYEJ2iJpdguyDYsyQIEWwDZNyaLY4qUpWjIfxvz78hbelRGRVedvfg14aoPN7vOdy95rr1WVlRkZEflPfu"
    "2//LVfzyml59f+8X/1X/zj//rXfv2f/Nrf/83v/eJ3fvizP/zBb8ZXf/83/+4Xv/2//9qv/6N/lEvPJT2lltyfdz7reXN56vOOZzxvf+zzZU6Ppc//jM9P"
    "5/P5n89v5P2N/cV4+pPbk5/9B59/m/9u8X/iq5yftv/qtefzj7l/re7fnE/6/O37+Uffv9D8d22/c/787udP276gzz/fz88Kf+XzC/t32n6Bt/p/Pq//+d"
    "qyX/nnJ3jTz3/b3D/4/PryX9r/h/f7/LB93v7d/7Wvfe1r3W/weeW1L3G/Y9offz77dSc+qH/2/Upm/hu2f6M/fl8+b4lb5xfZeX/G/lv/au2Xj4vN++ef"
    "39p3pD7F9qvMz+vX/Rd+BXn/o+4ryv5Q6r6N78IHrvutP/89H3+h5S/otxVPaz/K9fkad8lfuz9l36DPHUn7Z1b8JvnD21fu/3y7X1/bT2r4p9g3b3+34F"
    "/7s/AeNTzLt+NmZj5tvzfNr9Uf1L7Z3T9kw01qT9Wjy/7y1W8vXrQ//jn8uezv+qu2Z9+nzx98rhx3ASvizbxG85fwf3IdDH/2+PF+JA+eYcfb+sr6vOK+"
    "IR2L5nzMuW8N7tu+CvPn+XkW/kefhYK18O77Z7yM7CvV4s4P/2jLdw+usPlF8soLVnjCRU98B69V/RIaXvfzCfa3uZRxgdgafMj+m8Vf1fBXuBHcOqVpH/"
    "n68I++V6G/eOWmevGW1vEc/EEPXfa+Ziw3v0G8zXt74VP6Lxo+OFYPFhD3xtCrj9/4jecfikLf/eAPThSy+XnCdY69mtIOOzl7fPCQ8vmvz80c+1YYVq35"
    "msf29X2WT2jCXdvbo3HjDD66gdfyUOWvtu9o+/yrYQNXhqG98Yd/6uH73oPY8o/rt8SWv6B/zoGA4e/c9+/51vf3wcUM/ImHMCsn6vj+xeLzh+T748U3ED"
    "7wsLBdctJGycM3XPEtk/2pTly0f2pfdoaXYNzteDwZcWT5qsgem/xT+I9txx9/O8QWrD2GL4S1ffG+sxd3kF89nnFOHnuwMHz3+mLwdWVafFw/BafLxIty"
    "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"
    "wetCv/rKz179/tv7YL66h733f/U5BIy49qV+z/OePfgtHnzPvdam0e+rbj538I/9k1dmsJZ+e+bY33/pXp4x5C3J/3uUHPss1lVaDbTVoXv6ySe9c1LTfi"
    "TCGI+HbSuXlSF5j2WHhd0c9OO23fdn/KCx5kWrffB41M+++Ppf/vHpC99GYZNWs/V+herjl95/iH+SnVf+8CF89fS9b7z68o+OO3o/wbDvaBv5495y3Nd7"
    "bLBcvPdnvuV//e5v/tfv/sfT599l9juaJfrp4fjXb//Dq1++7ecet2biix3dXv3jJ159c+82evWQfHeLD7saeNOxZ/LdV07WXpTdjHr1zlde/+av98F89d"
    "5vvvDBf//u09//HqeS8noKr1RQc77pLb/95Ouf/4LH37OXtrAkaJK+4fj7I3H/3fyp1qlL96S19GeOv2djX/weP/8eYfck7R7N55uPf/XNf7kf/FDw3Z+U"
    "vpFw95opf9y7jm7vWJnVekvb/Yg3vOVe1T/9w3d5YvebFcq+ULv4f8Px9+fm/e/80C/sKPv4bPfi395CN1mvHrrlKe1sII/nDj7b5Zums4LNOvj1pz53/3"
    "HrYL16+t6P3n/52ZXifO77Zki96pYYdg5d9tJ7w7vsBQ7uK57dt5v0zFe8/tInXn+XFdHYKX3ageQNx37wtT++/7VP43GIq+xc+9i66usSm16xXj197h/v"
    "v5gzhFVL3p+1/MzB73/i96+//m84eAt53oPfvoT3BXcvm3j88R8PAaHaVd+Z/rPveIwHadjwYZ/R97/43rt/t4/nq6dfvcsrfr+p64xY3T5z8Muvoqprlm"
    "CU3Yu6HwJfEb26f+x7v/3W06//gYn51hJ90d58tL3A/SlrJ8svaknPHPzjLz/94fM4eEewfF+G+dmD3//55/iY5B3Nmw62HECvVkXzl9/49//OnH9jh/pq"
    "tzxz/O++cY+T3CoWrPC+D9dnPvzVv37z4cPHUoO9b8U7E3j9g7de/+3P9vF89ZHENNwr7nKt9swONs+/5eXDW9pOGtszb/lIZhqshX//n/ix7zi/JOadme"
    "b9y//wvQ++byuKrx72Bwv5vadnjvXIsYqtunPNsU7l/c//EAW+Xj2cdim7hNjX5k3HPvSsxq420jr2g7/7NSptvbrXSwyMwx6atAYhbz74YSa3BYYyUpo3"
    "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"
    "71vXQuvenw/GY5M1NNNhNLFTsGqudfzeDxu3tMgc1ictLI8vHvKYeY4t99n7/bwa77Pv6PKzveNvlwb/PzmemfKnsmzvXLu2fnEb+TY2jEtL2qF1AXjyJM"
    "Uf9/fZvPgybq7FInF/9+T7FIWf7GbJuefrtx+nL3fO8ijpZhf7fHt/YnPi5PItjT6S5pZmz/PuyN7lP5f7pL9PnctW+7Plp9v76bruS3N9vn04q/vb7ICf"
    "GO3d25qDnO129+767R/LNz+6fLprzZ1n79qjHS5sc312L10bX9xyH/y+2Gfn1aPNyz8P6XPzz/Xbz4fcz90v46a9+/LIdDd7I5e+Hnuuu8TslHv/cvPy1H"
    "Kfb58umN0883KT+X7/7CF9UlR65jzlSG7dz4E+40lSMPHXS3AnZrptrj759vGv5T4plPD8kAmQA5fPls/z7f2NcW4f6HPgPJtXZzQGOnued0csLDJ5nv/I"
    "qnTzPJaxbx+vri/w62SD2cNsHdfE3UunBA2y0E2a0uJxWM/dM3c3f1w5/IR3/h4N+0O7je98rk9aV3Th3GpN4cRHJ+daN8+ujJfYvPj3QAebSgINOtB6rk"
    "AsXLg817p7/2dbF7ePvfP7+I2OP87e+fh6t2+syP6PE3PutlOKh8b9ROuN5yndyZz+xKXv3B8XhrnDU7j+2du5Y3d/eb1znkvd1m2PZtloBq2ffJnrkNaJ"
    "Fy/Hm5/rMH5Dtkhst958tdCanAdd8Cbu7Z1m3idaP/y2c/HH2TM/f74+cXz+nj8r8GBikucxUStz4nWcfGhh0smXpVnaqdbR7llo3b19m7H0rVd56oWmqy"
    "amwelbKVU007p5kybJXOt4oAaNJ85896XmRybu+dxoBJ0aF7zpw/+TUoZn0iSAGZf/AXAKGw7aXsc/jTvBdB+LCvw9rrYH+hzcLMfBJmLuYB/bnN4mGqfl"
    "a71/anCzmWulwN79nw+71vNx7myu/7N77rflEdh8uqmW5dxdjU+X1uPlERj9oKkBP3BjX48+SiHhox+X7ypd7uyVQ6747ML6BsKxc5dLj/bswt5vXxIWQE"
    "L1Mz1Hx9myGTPjkGBoD54s90l26stnh5znwy9p5l47/FR7x8+PL+iws/1qyfb5Nzie58AIHDSexk+TC8bcmKes4Oezy33SJnPy4s6Rf6YH/JwaK+PK+elP"
    "fKzyD2wtbBhPMP6dLvv8pVnsbN359GT35XXEENVfY+v6ww/jBVPriWIz3mpNQfAPPxy87vUj48TJG97P456UIFMzN5bm1/jjTKv8Mdea0Frjq5t5qPWd0X"
    "y5O3/m5yn+ONO6fvZ5dCq3R8w6jC/h6qfZSz9/vvsZOaqpR36sIJKJGxu3cEZEtluTh6Lr+/ax129srtyda01TmBiaydbsrz2b6zB6PRO3zRctf8y17p68"
    "qbCY7dad6zdTIHj7uXQWjXvtL6+x12617j15bACj7RsbfYcXf84eOzrgv946cF17j29vpKjhXOu4fBLqt906mr97b9/Pte799XT3+em51hRc2RoN/eLkj7"
    "nWvaOnv326ON36HwVyYoPP/8AmwYZkLRz5/eux0xnj+nuKIY7+yGiGHeiWm9IFj9/Wb3TyJDkqd+Hr0XMH+iSwAfuMo5Um/vxJ9m6dTDa/Qn+n+qwvXx9d"
    "g5RNmLnVnWvv9u79s3AbKY5y/Z+Jhy2uIg7r0m2cu3L4hQrw8ORJUjrsyZOlDrcvbU4j5zt9G9c+7d47s9Th7Y1vX/5a6jAuCedPYROafCkXbmuMZ+YMDz"
    "e3flg4w7d3Z2zL3Hpfm7+vJyTJi4sHz8AO6wt/Tzyjto7mbv57tsNoId1+OHpMc+cfv/7lM+z8dXHz59PZ1rN/754Z3eS/5jrIH6MRNo7D7CC8f6rL20Tr"
    "zZcLt5cWEnpPE19usaJPnPm3x6NzNHddDEvhjEyOngaOp+fwy1OjU7k4PR6PPy50SFG9i+8XZuDmr9/XR04tdBjPsHP38dIcvn11oXXvyaOJt7Pv/OaRTX"
    "c4f2r5DBkl8mxpGF+fWL7E+sKdDeMGM+N8avPb3aUzjD4AA2zTHT4c3+5Qrnibu3/uXjq10CFhtF7cXuowLv4EQkx3GNerH08vneHC2eV72Lz+22DGUx1S"
    "xPrZ54V7SOYwE2yTHdLOf/K32TOMW/Tu2QcWg9w8e6WRfW0oqsTu7jw6M9e6vn4zQR4OtJ4z9LduudutadrSJZhofX1Rw2/brXufz0l8fK5DSofd+zh7Y+"
    "/e7by9sNCanKA7f6tPsv3go1W3e/Hh7LCcvSI/znXY+efW3uX/zh5+4bJGMyZG5tS1b+9PzLXmZP1oCj2b7/Ail2vc/nr079HNn33A91/Wb2bvYfPpyebG"
    "3dkBfHJSY5Dzw3tfrY+Jqx/7a+fCsdnRe3wpeSlz57+RS0vnRu/Bi82vb+cH58zXo1e/Hv2SAA9Hf/x67NTsCNy+rqbixFXu/rG5dXmudff2WTUhJ+b2qc"
    "8TE2/r/aabTJnoH2bH4dmFFAI8f2puGPGL4P62J+Hoy726Mtt607bliUVjdH1fY1uePLNmlide7ufzmvueGJzfvqg5NvFSXhi8ZGJATjxanzuuttLEovHh"
    "l73rf8we/ufx2aaToxH6frr1PyngfzwVuSCK8uSnveOfdO5rm82ONy9TTHmmVX6Zax39Ms0db7eO37QmLSbOfOXu+sSpg61ni0gefbDtY5N/zbV8uzXtmu"
    "OMZs5j++SjhbS58WWudVwMRt9MzOi5Pl+P/po+i2OnZp89n2Tn+NJTJFdhfvRGd770micG4dppndcTr/XsMa10mhiid8d2X8yeeff0S00ZTxz71z87v9yc"
    "ax2faOm6tx9qJmBi5B/9Ns5rxUbNjurc4bKKz41YihV8vjN6sfwyTp3bPGQQnw12qUe/6X6/3bq5PQ78zbnW0Rden/lz4fBys584ea4/OtiqT3nnQcqlzh"
    "2b61bmWhMUjN/NxF1le3W29cmp5LzMtOY97OFo783e2L1rOdV4afrkF0+Zqbw9nu9Op2k1c2za/F4fnT/2TC6RezbXIQU3WDE6cfJfftMyrqmTP/72/szm"
    "xtadF+W36RNnBnO7w/qffzZHzxy8um6Z506ZL7x98nGKPn8+d2wySi5+Hq3SucN3Tv20/u/RucPTLLr1avbkpSu91Zonw9/ZuPkye/Uch5kb2LQ8q5O73f"
    "rbec1yTr1Q2XTn3/hoarycPfnesUuzbzylKG7+O946lpC8DfyQ7VsE2LS5+DL29VGSj0N7Kq/J4T3FuP2+zpm+4t/v7FyysBzaOdmo39lzdOJ+Pvu9T3fu"
    "e8dh5+2l7z3ni4eb+x/nOqco+ZvTcy909MgN8qCt5Xdz4a+5Y0dT3DJPW8eivHV/q/yYZv2pI5a/2Tpz8sKPf5prXZ++lWyameum0KxmvLZbBSGiWavtDr"
    "/dTUUtxx/MjtiZxxOHFwlE3Uu3T7736uP67V+zl377fOFd5FTv7Ic5Lq6psHKu9c3UW9bWX2cfNkOyns2+iBN31ROfOPb6jdEjmD32yxW1xSdaxw+K9vTE"
    "mVNS8/5s6+03ajVstyb3//L12Ql/9kqaP7PP+2h03mdbcxWjkfFsX/rdqb3j82/hv0+Whnp0zBVCut36/p0GPSa+pjevEjTp5ZvZEZMqrrmTXzy1MJ5fj7"
    "7+evS3cW803O32R3H1kyWwt4dlNDDvwg6eHLTRgp9r3Ty9tr50zBKfUzNf7fuJwz9eskze9mR4fXHizKVTt3DsOGIKjJoaUvXEJ1aJlw8Xrvv16IOvR8/l"
    "opILc302D/7eOfLPgVZde3d+/9HgmFuto5W3c+SPudYUaX7/ZeHwxBaQ/0ZOd3tfKBFS2613/1gY1Ww7zx6bOJaen5htffJEwxcTM+GGIf+nWj9/+/fCdO"
    "t/spGWAtfwxPI/yNiFhhTU1GpPdthnjyz23D39PK0r45z6js4pSjd+Ft9z2jN3DRq7fE41Rpa7pfjT9YWee6d/TyVzW4Nj5bvvjIVq8gyp4oCO7vQl7jyw"
    "/Vk72Kb0YHPtVcrqzXW48dkW2snzZ1D00h2ePWYQ1alnTOihxTOkOvAjS1MoneqnS0uXuPJ4oXXny8/j9msL9uQlbl5YmsNnbmjuYnsMM6/fzaWTvz468Y"
    "7K8zPcuHSSk5fWjx9NTid7Wa8eTEwn3RjPj4toYXNN3snFawuzZdzzl+bSOERPFpeCa9d2b19JZAcL0+nPy+NNLo32iUfjSRYXnGca8p/sMO7PhtSaPMPT"
    "s+O6u3iJK5uTXzQvNHGTZ2/sXHq5MCf37l01xPnkyvD8+ebxvYUO2SVK+YfZe7hzf+fNi4T8mXoWu5MTP389cmIcEJYiT829Wz8stKZNTNHYk89y5/f1hT"
    "sLHVK848MPCx2+vb+xPnd0/K/th1Pddk/fMFNi8kIP/k59Tpxauta7I+PmudBh58Y9jXNOD+loU/xykzXwU2cYLUSGf+fOsLn5w3KHFPxaGvP7adgvXz/Y"
    "R6fH59sG399eK868mzi/pSluPP/24Z+9459gAkjQRnZCbfs///78f/79b/pRsBPc/Cc7bN49XWodXaAnXxY7/DT+uNBhfeGZsshOd/jzwfIjbJ7fPOQM/z"
    "2qNstkh51rT/Y+/rx0Bsl+LA3j5VTKOy7hSyN5ZrlDQkqw8Gf6DDdOfXt3b6FDIswZ/auFB2H8a/rwcz8vD1SqQx6tnoWRfPsqQdoWLvHmZcIiLHS4dG3v"
    "r8+HvO7RMlq8z3Ev2jl/Rvdk7ZOAf5ce2uf+yAL7c33GxX73l9eWU5rplpzqt++X+6Sy2D9PTPaxHezDdc0IzN7Sb4/Vi57rs/v3uP8cP+Txf/mgBuBcnw"
    "zpuaTb8kI3rRmdve3RvT9sGCWdYfm9uctd+7Q++eP66YdDuynwZXYQ7l3QSNlsnzPXFJy+cOdSKHRIt3cnRpf40FN9e39i59erWoC2PDm/a8TyPw95zAcv"
    "FO8y2+fzJ8W1zvX5evRYCg0cOzP3us2ovPtFmg656KU/dh6SEWh+dn09+mT904fJbmYx/X1dkZyz3+Ddu/LL8qnS62Zs5du/p3ef/yi/oKCMiMS0ReYf5Y"
    "8DP6ZE22i5K3yR/wQs88kJ0tylv3Hyz7fHl66H7GtKxfaMYeW/5fdx5ZHQG2yfoilBTP65pWOi/8yp3dGAvHsyBUIAM8tcDchGFm2lGScd9t68SpEC4T5f"
    "7Kmt39PZ2NwXu2U2u8O7GYX88tm+3FhfvwkP7Xue6K+naef5jp7jypqyD9/RM1th33W3aW+8/fv3nvP7RiC58d/z4IzOHNLtyD/fOZKje/Nd3Vi7fMhoFx"
    "XYh/Q8/mnn8dKzSJ3rwoegHfDHd5xq/f7d93RLc/v8ze/pmZAfr+5+16Vlc/ienk+eJBql77l6Kmxdus+da+82D25rgKbsYx5s0Wdydk323CdzcVjnyU/A"
    "tosHf6OmZOFdj4bP+MXNd9g7f1bjaJMddq/csXLUyUs8u1CiryZvdffsibTGL07LvSNX1Cie7JAg3gzxTL+1+/d0V5+8jcRfzoTadIfCSpq+B0H6LD7s5v"
    "Xb3SNHEz3AwqB9uK9pwekO566M7sjozy/NwDef1V6bfnfjkqLlEZNXefqz4e4nO4zOJfnspwfkw1kNfMy8tccaJ5ob8+UOmxufDdwxeYbnRsE02WHv8pkc"
    "UJ7/6J48V4DldIfrNzOH1fxNpqptoy6Y7vPDtcnRtg7vTlghxXaH/2Q7LRUDw+TJ/4B5yoZvoyf/Bjh+aTW/er6PBSnm++wLxyycavRGzh1+xZ37Z3THW7"
    "r57ziVWl7LfXZ/fjHXLUXGFF9qrY+lNS08N2ZbUxaAC9tE6+VnO1cLV3br0sk7PXdcA+zbZ1ifvpXSJXOt545Kwexch9HU3bv6w+zt3bikpf/b97bz06+z"
    "TS/f7T3+3SIU1uE0buzeVU2Yb7cmhrCXp+ZOLt3mjk0Y7ZdHzH/bPvzTRWXcstb8Yzr88e+GUp4YzyvLHXaPn1d9l+1L7x69vPOcLLTb7/rfu+tP99TLOj"
    "ikvzzTAuTt68pTz575pw97115oRH3iRWdWidnW0RZj5HZiTE6eFNd6+sYu/6mL1sRDvbiZXLvXM0/9H8GEjJsUMsP5H8g8sMFMhHFCKUiCrbbKP/7dEk1b"
    "x26evTXcydaxgnKYve7Hnw3ttNW6c+vD5uWfc2dO5tHNP7cPL/NC4xnmD/9h8+zVXOvuyZubh0CTbt+YfNnwuLdv+9EZy3tsta5P3F1f/mGudV+Z/oHW/2"
    "jFIBhQxZGkQJA0pEXt5RHhv1HIlrbujj7O1Y8gEb/xee7Y3X//LrWJDhy7c+HW5tWL2TPnk8ydOXFc/Hxm7lhhL/l69MLs4Vc/WUH59m2P5/l8fq51XNe+"
    "Hknry1yHHI64onJJB1rTF/D+9lxrql45+tts65crusRMjNiTG6ng+8sV43Tf6pMWhfz3XIedh68WDl86Vir/k6Wolf8a+dWG9ZsPYHz89Z693rL13BVMK4"
    "0VbbfeuW9uxNaZE+dyQRZwoHXv6WWNxm63puDjMasi2e6Qdr1T52YvfePY0iM/e5e8vacftHTzYIeC4Xri5MnhOG2aEDP3NtcqsJaJ1jykyd2fb828p4n6"
    "dK7D7pm7O2ceT7cKi8zmT9Y/7fzyYv3huvKaSMM4L78e/1jm6hN3+sVTJSuM9JRFbOwsfZKd8v5y5oj4lOSZvq+zdDjkHu7cT1I733n1m0+Mk23uhOeufD"
    "3259fjj74eH/94f0jnlPU9ZJTGkdxcvnhIn3+urS8eci2p5jC0y2EPm96g8nfOnjP7IsvPmCNcgihVNpHJnpsrD0u2ksk+ux8embjG/CtQvtpD5t5hl5OC"
    "i+U+CRQzLsckhlke1ZTOuH3swAlnJ/CXc1qA8z2zPXE3v7/8nf33Xr4q+WwOOXn+Z3KtL/ylahSHH/Xswu6FE995iW/v3if7jZU1h/T/D4t8aN5IxY/Qkr"
    "OhlCVUsLS27pP8Un71rdbR1FW3cLs1ywwePNYwvY8u7D74e/bYWyfHvWTuntPgPXo3e8//nt479tfcdffup2SO8lJtdwCOYO7SCcvwYa51fGTderdbd8+e"
    "2D5zSQWaVHTmHurTRa15nzj23PHNtRfzr/h5gsXMHfvk1ObaT0s3lmwRrE8TrWkBg4ze1I1ZKdt067V3Cc051+HsIR1kWDS9ud1h92NCxRm5/fYlPt8ua7"
    "O2O4xeyM79S3OtCZUwf3spasM1curjOiNfwey9sRhhtgMTjxMP/vmZAry3J/nOk19H32SuNU1j5ma3W9Nby4cfuPQ+aTX62xOHp2Dss7nW5Exx55m4sdFK"
    "IwfqROtvXzRGMNm6ufph9q7evxyXstm7uvVe4wtTz3tm8+f88/71YnuGFHDGh3ufz81e9+Wzvd+uzx57+Z+FM+8+P/3t3W/z172fiuFnn+h0jmnPToCMwP"
    "401yEVOd+9PHfynfNnErn5/I0l2q25AVm8bsqavfs890WkhFpixphZajKP21yrhBNmz5zSnVdmjy28msn9d+JjKQie9+79M9ea9sHtSXvWqo2U3WLy2PW7"
    "45vLn+Y6lLW8E4c/f/41xxlnn+v6gxT6eP9y7gzJfBuNrHeJMH2uz7cvtzdfji89wvzQJfPjzfPZ2yNl2sGmrLNwcfzqGO/L/yAPPxqSL/nleIollHm5P/"
    "46tJsM6oFue39d23tAmNGLjxYE3H8eC/aZ8MHshZK9m/VNl08l/zz0bDuX/ti8/vuwU32y6rT5U22Ovlbr7JC7KtIKcz3XiXbj4iF9Lv6wPnPVvLuFl3jh"
    "6frEYWfLkcTvGbHRKjl8PuRXPzcfkmH+9jsm1fHbhe7GwpQ4k8rs5q71+q3FpheGaBxtRVAvPP4/t3QDWbrzO6dVC3Dpon8cMyT/wtn+f8bebcmKI9kC/J"
    "d5zm2WcY/4lrHzMDYfMA8zrzLTtQUIhNSnBVIDDZJAd3GVWoAE+hipquAvJt19uUdU7cxdWLd1FzsiMyMjIzz8snz5ta+IE8vI2Q8M795/hjoFm90WHefv"
    "Zx91ItADI7xPpVrO7XZ89Ro5LMy0PihPhmoL2zcca8IduBtVuH92frdb757cWx/bEJAnd+w5fX671bl5N/qQW/3+9XPus0zpFy+Nb2JTXHzxYmtKR1SodN"
    "MiFxtPXOykX79/k8eduQ/2ERdX+4KIQ7S42hcWD7KGwXhA66tPf5XA74E+r7/9k3mLz+km9RC3uh3/etPCFdY64ELQahDAA30sIH+gj8W9D/Sx+PmhPpfP"
    "78M5i29wK6KsvrnZ7fEfJgWttX/5fxCr19mvyeBVIwLduhZetfv3tzos9zHWtv2bsz32cGsh4eZbw/76k/1ruyx8f+WV+4L5+MZQ0+7stQS9+s+tzVG9/P"
    "L4/p9Hd37ZGtirrz6ycMH+zZmv9eHWhLz6+mX3Wezd+fjZNcuWW7mz4I23pnqRARevmDd75a2vXjowJ3IfQlPfeLH1iJOL39LB0gsc7k37rUfSWcuGnb0D"
    "Mb7/cm+rlVl5D16+7IVegW9vbomS99DlRx++6Jb2/s2Hkqz7n4aSwJTrZmWbMMvaZisHRM4+d3BFEVnXzZ+2OnTfwZmv9hZDn05u31Olnyrn3D16pNkP2j"
    "YklPYOR1feO/lOUUcHe3YM0+EbGhzqYLcOKjrYjYsYf/qGPd/oLdjx/yY9oQS/Sc9/POopYucO0rKXDo/Tcu/O+XxvNNtH9y8wiu8N3uW3N5rt5e83XQ/L"
    "kaVFqPZ7UkXu788u1L5jFqXAsF9710pS6FYrVcfQLPqVEV7poYH9VmHg6ZlPa8Pu2Ky9YUsax+bAvvqWvtrWwC508tXV5x4YNunxtzeni3acQkFWWv/5mH"
    "j6N97o5NJPPc1o/7lPnxLAZ2syBbC4de3Dq8t5sjlX3z02cMvKna893H/fU/lkv27OJLk8NI698tzblAZ0oLXnlq280cujP341+oP9DhKt37z88feGGF/f"
    "L59vfmJKs3v78eawRxLP/el6/4YpHSt3fvqBEV6tjHmR+eceOn/cI0Vvo5XpcC/89c717Q7vGincypR+9hvV5ry4+XR+TSXKXN3Oem6vL5WrX2+1Hl/87/"
    "GXnx649vjx75vPvf3M2MRXXurrGz1pbL/18z/plR/8a3Ngt3rJ4zUBeF0W+VaHEXGycvOfv7HyJCs3f/bUNJ2Vt/7uZ2MEXN+2Sm2w30rrf9GSTs9JR8YR"
    "GuHDK4rfVsPAfu3K1o0bxJerKDDr0H23kohwpnWI87z+/Ietmy/LwbIT9u/8+sIvVqNsv5Uu/OPXzWE/fPn6t8dbo/r7+dsmpFee++QeOTk3rj35xyUzSP"
    "Zbmdfih7/eebY57D+vW4rpysAW3VrRYivTxVGRo8dQfPdvTorG/3651frqag8Vrlw7IClXhs3EhJutd/99/PD6mdY+7IE0c+VLkcx4ePbOPYh00YIb+61H"
    "z7/5+49/b7be/fbkl7c3W9l2Wpbu5qN/edvgjSuXL0avbvr1a+/fWm8lI+T3jwjfCCOE+Mex/6yhP+fFNwZi6K0Dy2s/IPdaX/35KakUUqx44/5C9Lr5dN"
    "GGN1qP71w3V8Z+68m/Htta3m+lsJCCYlfu/Oxa14T2r/3x86417r31MiS8+NbAHj3pp/v+5ZyAD6m6f+2PN62u6MqwF83gyudnWy/3SG0/WfdaabouPthq"
    "lTqt660kzSX1+vlNrrUr/xAhog2D7EOrmZ8H+hAVuBKTHLrVb9+8STfOwDq/G60pNcEO3u2jNxrblfNf8+jqkzca/x9XLV/70N0WBenbT8/tRt6X7YcS48"
    "KiddgpZR1sNV34D9Ua3Gg9+e9LQ/rvtx7d/3DRtbZWyGIqdoVg71o6O9XVvXLt7Y+tmN9K6yefijKx2iq5T8ZzsHL5IMlWJ5bYZV4+P9Dh76fPjl5e3pwW"
    "qun6bOtyOn2HUOvK8JaT7FGvZb4ygGcfkNNR9ee1EX5mBdrXvsuHrCE/tNDXyrL56c7Ji/ubdyDm7O1rH798dfXB5rXLPlre7jbAmFvTa8XjVzr8cclyG1"
    "fW1dOPX/10qysoZzq8JbGyRZcUIYd/SBxTG0b4nrTSPZTr50A3VO87r9vxz3dfXXp0brfOtH3gVuq1OtCHNIOfv36Dbt8Tj8+D5+c/9NcfXr99+03Gf/zb"
    "253B8sANFxPkzXte+OT8D/Gv272s+4G7KdfCoWmhpXr+xyI02dtX3uShf7+4SvS6b/Cmb9iT5vkN5uQNZ3hkEzn8FlQ54NH5y+Do2ZM3mZbOFn/goSN76n"
    "43yzqzpiunmuh/z1x7uoO5tLc6rKyE0x1W9uyZMVy5fk6Hy+d0oFyrj29v9nn8lK2kh1tTwUC/n7ckniAENuUhFfbbbKUE2MEI2X80+eG+/X3r8lePbxm1"
    "w8p7LSaE0dLvP/o/vcjoyp0vf9d5x/dfalEHjGR97aXGIkErA3tAs20VTdY63CIvnWGr9h/BVZhG3P3+TSgCZ5Ck/Ucs064W1MoLLse15ibvX3ty/7PXt7"
    "7aHNvtqyvP7bzOL45vPDkw7NfX3qZSR1s3//TdldUyIAopZ25rGV+/S+GCB8+3Z+zR4cOd5uTK9le7ceP4q1snWvps//K/n99defHTIutU3YD9yVn+eWAA"
    "T/5rscmVJf3oEuURbrUu6op6JFbG9ucdq1Wzsh7+ceno6rXN1mX7P/x9q9V8SmtL9IfO9rn/sZYtYDix/WuvvHd8/ftXv95dfgeQ5kwfUus++PXo+Y+aNM"
    "eILUytNhAQ2eIr2oGQPu98Dml6sOcbdpPWN+nJDKkP36jnnQsnX3/3Rk//z7uG5zmnp50zB7udOnIP9uxH31q3o29/fPXbg/0vMkRx/ugpgWt3OP784y4P"
    "1jrQADQ8uX6HXx73Sg/a4fi3L2lgzM/26tI3FlBZvcNie5hptz4bN572WiBrr0mRD0v5tw6Xe5kTCurYWbH6mr/e7VjR1Ufc+/PV+x8euMPR/eGkXX3Npx"
    "f7gbnWgWTznXcPPYLrtB/qwOVrD4+h6xqrd7h05/AjYEY+uNNl8Oq73L3Ui9bsfREk0x0YxpXrSIN+5/MDS4v84loBdP8p6Ll9+dH9K8Q8cWD7XLrTVYC1"
    "cXLpoLsENNq+ycnlHygeYujI1fclHusHBzqcfPeY6mhudzj+58+LNDv0iKfvro6hj/Obq51se7XDIpQePznQ4dRxtNaBknzf+/JQhxfL5d8d6PD6my9W5u"
    "Fyr2cjyQzrHehAu3eBPLnw7vM/8OmsQQm+aDvaXtlvfe/LvgNOtX5/8sk/9n8//v7PrvONv395s1PGD79TIulXt1bu//LL44tv7/9Oxvm3/9z/fZkw4iXf"
    "+50qPCvq4NT973/4+ouV+1Meym+/Q1EYf3/25OSlMrCP4x8zqsf3vfbp6yff7/9OqI87v678zjJv9f5H9z/Y/11ccF3JGx9948XJhZcrr7BM6a1r+79TKM"
    "OUtvE+n39MgYhvvti/hHJ1L367Mir2Aa283fP3Xn+x8takun1yYaX/Jxc7JP30mjz+7e21Wfqok7uMr/b7Py3/68zq7bjqsf+HH7/688fVJuKWYtfr2mx8"
    "RAqR5UyfnqitpjGb9dScUOnCiz3j3JreEmvs55EhSP+NhTw0d2Hx62/dUljt8P1HXbNZ7XBzOE3XOpBH+dalAx1Gp/ipDmOFLlO/1jqc/PI2HT+m3KwO4/"
    "H3Rx8+PzSMX97makK6stb6MJ/NXa72fKgb1VN4/k3nDFrrs2ysw88iHqpfPzjQYdk3/TA78GkO9hmxIes34XJeh+7wr0cWF1wf55WH3QRbn1Upivns3GGc"
    "8y5fvFh/lyGdVJwqB/pw1Y/PrDznap/X7359/MVzKVtzoBupAjcPPYs08uffrr9Ur3UySIj1l3rcJf1+h7cYL0IyHJkg/A/gvbWhq1iPnhi1qLV23ebti+"
    "Q2Pt3agRJfvUdBg61rH39vSsv+c199dG9RArZal8l+fefnrdajD3480MoWx60zrR36sWyyr76zVbPf4eSTX+wjr7zy5euGcFq5+fV7y3QtBwMyPPfnhANy"
    "Zy5f5UjZb/37jwev3v7HVis92oDxa609J3+/9dHto+c311vfEvfRnWcKzLr10oAM1tC/G83rwzOt/f2EiW/j2pMblw5dK6U8tlrvX+wm0f6oHt3uzsG9a2"
    "lIdiLuXUuk8jxs7Le9DkRZYMJu//JFQ7C9uvdoOn5MXdwf2Luf7t+5f7TljRaF3E6U/Tn55KIBNFYuX/SAr3880/r633eOHn8idj8lWVsJwr0OjD/8EUJq"
    "r1X+oBN66w5vCUC8qy6PB8NCGwZnIFq7p2m7T4+8bPfpwZcDz7qy/ay3Lx6bO3evlb7M/rsMxZ67t2LvWiLxN5/OXivZTD2beO/a366e3H251UoRk6/e2R"
    "zztYdD9vfZMR+9+4Vxr608V9D6yvy534HcTF9/snn5zUX6/Lw5XS8//vvFza3WRV/qoZz9z7Qcjg8t03Pvla9/35fn/nR9eLmX0Nof8+2vjj++sXlnKjD7"
    "vuZpnh3z66tfDgm2e1P90a2ju/c3W+9dOHn5/VYrmYyPb9Pi3Hg0MdY8Gtzja7N99M/Hm09fVIF3vxA37vq7vyVK6jKt2Nb8D3wfbTjlPNEOfdce7NY37s"
    "Fufe8e7Nb9zIfvdp8Cd294T3S+/KadX116+iY9iW/ojweHelrV0LXWkx+fdcmx1oE8C2sdBi/ry15pcK0DedJM7K3eYaiRtNqBNLefvjzboVs/76+McKTH"
    "+vHZgRfkmnjnrcbf/xyh5et9+JOdcpPtDYYTAx6et/JpNrCNVgdM1FcPD3QQ3PeBDpRVf6BV1t7dH1aeMhS0xo9bHRaF9pePycza73NqdV07efnBfocx9H"
    "Ny+wkZfEaisN9N+Cwpn0Oky99PP+qMJNowvN+HnVp4v5V/OdPaOaw++f5MUxffn58i0TxzITEyaZr7fiu5JDQ311oHs+biVhNF9K+9vTWk49tPujd171oy"
    "wu59tXXt0affde13f8CPHhF4kgMsIyHo2cn89DualqGw0srbLYfxze+2WslHfu2rrVZ+dKcMWrn5sye9Tvf+7H3+5/HP35xpHbzjL58MJxb/Ay+qDUMixi"
    "/9O+y1gpL5wOXME3a2dSjrTZqhObXWLu8BpL1WMia++WmrleT7vRebIx89G3sDo+390a3N1hefkHuEkSdQPPbHxiv07B3Gqt3mOtt/63e/7nbM3tNPLhIP"
    "z2bry48N/rnfukjYZXVvtt56+eryu1ujIsloi32v9dX1K3+/uLrVenxrKIG+8qUuLR22Wtkb+VH3Rq7c/JEl5K33eUvK5XYW8sUyMGoObRh25lMCWJ9uHY"
    "8Yc7KutF57//Xb/zZkzX6HV988eX37yYEO7Jn76a93rmwNj1/3I6lnv/0KFylWvjVIsj/UpbN3LTGdPfpHJyVcu7nJtf3Wkxu/HLh2OaIoUcnoFPbGdvLf"
    "gZRwv/WTX1jwrbdSdPX5Nwdu/tc7L/96938XK/2vd/6x3kfYCY5+uNGdP2MqsTRwDsUFmonfLxmG31q5Ct8FvOs/L4+51dKBIO7SgbH0Y3btmQ5kVj36YL"
    "+DPYLLEn65OQACFD7eujnBMZ5f2Hq1oxs3loN7ZFZeffr+Hfrgbz06fvr95tQNCtT+nRez7e+nH47K0f4d6NMoBfl+68mde+ZZXHm7xXTXCPbqzBiF09p7"
    "vezJSXutr3/6wzLWVq5dfrmy0foWUHv3upAin5PsYW0YqGTvGkjLWodtxpruVutyIhthyv6db94mc26jlfKqja5lZVR/Hj+4caZ1lDtceOUDK2Kx0ufGje"
    "XLH115Z6sD7VjVKFaGx7iBrVZakr8ow+v+tNy7cHTl0tGF77c6LEpZ9ymvzXknTNlvXU5PI1Dca13UmFe/PdhqXT4lb/T1Vopdmod9/4vc/dZSn7e+9YFr"
    "98dsrZxme3/r2r9/f0cw85sdFtGy9vQRI3LgcsqEvX1vq/X4h/smOfbvLIG2rfdazo/9r7y/Pjc7MJX/5kux0+HMo/va/v2fxy/ur18rJS863dmyoCgGq9"
    "z41ma/y6KzPqTFX9XCjed1pljVrZdv2Jno/T779A07E+nQ2xd7idA37H/ljfvLmapOszfs38u1rvWXH8/Ms/wxtu4/dL/P0ZV/k5ZyXrdThSEP3e36uX32"
    "X23lPrc/fpNbEY744oOtbuSPunjbbObe4edPj15ehi92KBW932FRHS0RYWxdBBjCTla9cq9VUABbrcdcP2brubQG7m2Piv/YvJZl5Fbrqy8vG2HQ6tIiLX"
    "2o8bLfgcSS1YZcXcwPrxoVzurgT375caxgc+arCXnQViuq39zevPzo/vWj965uX/7D0f2H5jxa6XD17liZZ3/hWRRzv3XR4al49zsPNj/N/fuLHNtaEkef"
    "X3z9/PfNBXPzVq+EundnNjffN4aXlWl/8rQXo9ob+WLfn1x9d2XZ9Fn90IAEK9Py4M7xnetbrUd/Xj/64MpW66K+Hb/z61aroJC2Wil11gqI7o/q8WdHjz"
    "7aahVw+JnWcRmTSvjb7wc6kAj6z9cHOrx+504vWLWxU05+fHZ2hCZe/nPF8n5X1sOXHVW7InyW737xyn6rLAY6F56AhX9dgFx4+/iX61uXs0Lx3WbrgJDa"
    "byXw4uf3Nl+KJvzh5ks9eXqgVconb7be/fbv33/fan3169392cBDly3/xfPNCz/6YH9I4yfWjfm/h5bBJxcZIfV8W+ReWoyYAx1OHly02owrHd5i3bWTi8"
    "g/kLGuDd0H+q9Peqa/tQ48OMd3rm1ee/ffVqlkv5XzLT6ksO7GzY9//ub1jfe3LifeH5VhK49e9DI9FlZaf+oh//1W8n7e/mPzWnYK//Xef5eRIw99v8/t"
    "5z2Ff//FybfwcKtV18iVrQ4nH79vRVhWJu1mN/P2W6VmzdadOeP3+uZzv3hxcvvJ5ivf/cEwiGdbpQwR7UcrQ9SNdG04g7//++m1v/+8dbbP5Z5A1ylTrV"
    "V+vHIJCT8//kiIgu2ncGblp4c6PHvSnRh7YyDglZb4Xhnhg5fm/O+t/CNXAnlkZPW9lX8U0H2nD9ZW+RFOtV9/OzDs1zce//37F4cnh/TpN5hDooJ72gtH"
    "7D/r+It3u0NztcNyurz44/jWr2f7DLRRx1//e6v1+MlXtJqGujdnLycD7K6drPvTtVz+19sfbN7/2kMmsPnXWOXm1B3e4rguYcaQfsj/gGqkDfLH/zH11l"
    "Mm0na3bpRt9+km0nafbh8d6HN5s89iYvz9+9dbL/X38+cGOu2tn7x38rXQQ/2zV0Xdu3ZRnP7+8+ydj+5+/+rKRSoPt+hdUpLx44u9CP3+8B49Mpq3/dZX"
    "Vy8dP7qzee39D480TXnl1RZZzIM5d4R0HzM09u5DFY8///BMq/wo+Qxv9IhPLpB6vLW0CBqvisF+68cXKd11o5UEsUZzVwb/2W/HvzzevJZAW79stjIrwF"
    "br8mksoLc6Ktq+N8526PN2sPXkX18bLnu/dSwQtd9Ke0odXevTxT23bn708stXF55tvtfnF02crHypG5eMr26l9V+Pzem4vhHe25zP44e/dWV7/1vwMjvT"
    "ur8ISdu7d6Gr9Ns9X1/+5uyzVCYQF9nFB/s3sQ7Hzx50k2S/dREamnuz33py4yndfKOVMta0FNbKwJYF8+j25p35j61WZk397K93Pv7r3UtbI3/10f+eP8"
    "lvwaz6R6f3W/5hZAHS0N3cF+51fMteK6r7nG4dczZGUg9pPaVm/fHg7LUGEv2Qju2t5y4PXXT7DlHd68C27OajybH08nRu4/7gF6XhwcXNabn/ocWB9q+V"
    "+4/Vkfdf8ORfj46evrd5/xsvRt6NM/c/+vZHo5NdnfajD58b5cHZT/bsFrE9nm7tMeSPr51cvbPe+hZ7jboiLf/AGLVB3k+YebQq0IueZHmm27IfHv/51z"
    "vvM9juvx3qbN0un72bJDac+1DC3vzn+rkP5QyNT8996N9PH5uf8cBDeZ5enHu3v9658Nc7T3q+9PbwCKnwrqYKb3c7hZM7MMM3Xphtf+AtTv778tw+lLx2"
    "5aOz3fY/1rWHK0+8vDJvJ4+emFQ923P8Xje/s9PrwA3J/2Ko5u1uy8d69fLx+d2u9VDdobf48enRl/8+/xXufvzq04vndjuVC7LdjT79lfes7uih516/R6"
    "U+Xjw6t+dyhv313n9P3v7pnJ5viRvkg086XM7+DcNuaH517fvjT7+H60SpMMYOJC7//QFTLn3WDfTVOwhftpXOXeuzSMAeSF/rcHz5w6P7fx7oQACOZx+9"
    "+vK7/T5UZuPnT2DLCi/K9uvIDWlJakrE+niWw/LF/UMdliPh2h8HHvT65reHZ56D0l/+9c4VThn8rpetWZ1AYp/4jIkdXh7qRibDe2Y4rA7s6N77HXcwdp"
    "DfR3bLIWi7+jhy2xn+YnU83/7X6AzW78DVkRBkXn/xdw53sGmByb66RBc73mz61a/57Ntem2Z1GAyl3u/Qt8mtR8t3NLfX+pK4/I2x0q9/muUs5b8P9Hn1"
    "7q2/f//8QAcCrvOO2O9zaqcsIvlNuj36iPy2a7NnTcZAsf+Zzi6q+x8e3715bjdLWlp56Omer19eMcF86LnXbp58dvn8bi+fkFRefVnpORTo7VVUt7vRBv"
    "n9i/PvRsxtl87tRhirT66c/9CnH7/68do53Qg9+PjaydP39ax49+tX38BpYQ3kK3ryX3JfdXq+m0R38OzluT2Jw0lLn1o3/ChMOb9+c/zb7+c/8ZMrr37+"
    "bbVbXy9Pnh4rDPbAraTp3G7EubbYMlYAZbsnxXUJ7/vyDebtPqWXG8BSe9rv2P1v8NBFcXx952dUatiYENqO928effrkcDcCmR3s8Pfvl46ePiSA1OH73P"
    "ypIxi3+rzz/ckvV84ZNq+uo+ffHu72+sNPLWVgc+R/XDLjfqvPqx9+tkLJhyb884sUbv3lyuoTT/W8fH254Zt0o38qN/KBnm/YTTxY5z53EQxUZPcNetIf"
    "X333Jj2Pn35J8/PZG0zj82/JbNtYk6dEx+PbbHEfXHLLcz+5ssj185/Lh+r+UgeZpmy9y+f3ofIPz54sh945W2ZZeJ8/4DJeB7tJtqfhirWb/Q4qhQ+vmO"
    "p/6B3Zx7ZM79nxD+KFMvDU/FsVyFge6mTtQ9LfOQSyHBz/9//zf/2//5/keFlVmP/z/3Qhl+KmkGbvpl2d5mnnwuTStPNh+XP5zbdplybPv+9cnHb0f/O0"
    "/OHytCt0Ef0387+XX5ee1Nb416VjoE5lqnJT6rH8Tg9bHrP8z8z/LvxfuohuSq1++Xfw8punUS1Xu4J2uQn9M0jv5S9fJ2mm8U/8MtQ38iDkDYKTcdIbeP"
    "4zULflTRNdtXRa/sHjrFPki+Q1qG3pxO9K41qmxdPtJrqhW9or35DuKZd4GUThy5Y/Kzcsv9KL0Njwd6RRlcnxbLSJxsFvFXX0NFp+gWXi6b+V7z3bjFe+"
    "ImJ6Ms/+crflH41/p1HITM30aTM/OU+5f83C18oFlf/mwfA3o0FH7rz8j+NvZ2NPk8y+3GaZleUzyHvsfP+YTj8A3gIzbx+KfpyxzipdPMvn4i+t413+b/"
    "kfmvHlpxT5/T0Pi96UR7g8bJ5opWaeNsetMw2oTbzs5Os4fc8k61FXUOF/tIkfKR+Gns3boU2yOBM/r+kfzmGksvr4DXgqCk16xQTTwGUb7PjjyvPlezV+"
    "zd7ByQviCXSPRgOkr0WTxb95Xc30f00eskz8zINe3mL5rcpCkFHKWioTf4GMpRInuUWRec4TL33PczLLJ25YUXiNJi/Hg/Nedz13bvjejuY4Y8c72ov4tD"
    "yiIOuSr4h4Vd5m9Cn4A/FP8k2pGQt3GRF/ewxTZ4mXFeZLlomXJlnttJOWDjyBvCT58p0sSJlw3o4z3zuIQOHNS//18hY7mnhe5fIisli5q2u6TvJEkhCz"
    "ZeMrmDaecuyxODnMGxbMjDHxR6KrGv1Xdr7IUF4JTnYErwL9cAlD4SFjLwfZLfyNeIrla2Vd2bN8kZ1s/iyf3icR97rrZKwkUGV5epFwPE15kjXuVXhUfI"
    "ww8QpysgjDJCPnKe+fiDd05deKWCY7PktoVfB7eV4HjoVM0CkQiSgNLJv4CfKHblB+NVk3JLyCfmueyiLTlHlLJj2m+KPzHnf2bbBkcCpgb8kqq7Y5cSZW"
    "/EN2nbdThnagnF6z3AKHToL8SlisEC//M9H5G+Zly0SXSb7KU1gqJWlNKS2tPsrYaZMVmiK05rzI+NgaL3RI9GYnh8Nuo3NZZm1ZbHJhXeZjuW0Lk6z7yr"
    "s3oNHTiIKtXxEFTYdUCz00JD63aZN5EQ8zmnlMseIr033HIbeZXig2hyUk361wr8AihIQkbpWWrRwTi8Id7W2SMkGOH9zc9pTDJ8P5yX36+7ZK75tSl3zL"
    "LWlC/+d/TlVWIo1oGfrSOeXlBXlW5YYieh2dRby4eNV4WnueRLH8kPivMrFgl0XmWGyLjKNDlT+Vo4nj8zDQ+eJYHLG8o+s99XP0YEg62mI0YC/C2DldjH"
    "HCaYSX5rlw2GNN16usRm+CY3kc1DfZTzuSwSwYMg4p7Dr99qLi+TqePiriZPWYAgIlxPMnorfd0XzJ5qBlUEka0T7pu7nizMYWYpXRVYgbF+T2UbUB0Rb9"
    "eAgmnhg6NOj1C7+sx+Z1vKlZsLpTGzhNs+quPDfycBF8nk/cwuogf0ynnzLiLOGr+DThhSZqR5Fzgo6f2g/yXdVzBwLQBT5XXFT9mEcZJn05R8eiE9HooI"
    "QlPtlF/Z4n6kBHT+FnZVkt2dQu3kOQozTkGV+CuzneECnW5dEpNT46Ai9qPnnRukzosgOKrHYRlrQseLd07OmyW3wrZdktixCS9ccCnhVqupNvtS3PWW41"
    "Y7od9qtLLDoqxOBym8gdS5CDStQ9yFWnn0oWb8OtIz04tVmHV2TLz/pkas4z7xFZurQPM1pzoFb9JAmiX85hxzuPT06ej8U4WoSWb0nkb9ZF7zH0RZiFZQ"
    "pEwfXQSaDHpgl6b1WdkYScqMQFJgt/hCoiwUF8i40TRH3hJcG7vZj6a1uk8TrA0ndQVbHsaW2p2oin0AFVRNQUrKk4RTm2kxhBmVcVLVooK6byQhAGma7G"
    "M+p0M+xUw00Q0YXvVFU5kCnlFynYpy4OS9RHmJYs6PkbmGYbYW843pt0pZ+cjUzOAVkFzttnVG2vQdPgcfB9s27Lneg1ZMPwCvO8OMXIoKlYJkaWwLKGl4"
    "/syC6MfHS4KmqDS/ohZRJY2gUILrF88AAdrqzpagauKBAexpFrUM5mOTVYP/HQAqF6LDcn3c3LHGQxMCPWm0hCjyn3XofqRC7LQewXpSHSvi0YJ0kRmkY0"
    "0hkfkmellKSsnBmiDzQSA0NJBzk0SVtc1JjEFpBXc7fKp9UtzLr0cpLznMa4CJjlVG6BT9mihyxUhUVJoOYcnBgJssCi7G9RC5bWBN08QBWdxVbNXeWIMT"
    "ruqfpzZTshopEE4dJI35Q3i5uaHqZNtWs/Q57imMiTnVt4Bgmu5TbFFnY3S/j0lWWH906BX6yaqsIWj7dDV9wZotZn+tLQrWImmbbMGg5KzzJUxLNz6DJn"
    "7mJWjOiptGLYBYBeuVCvMuuRTp8tQaItyl2h0yHDRHYsEioWO32siMHx1mtyarJ5J7PH1ist28xXyuZjvTSwf4R2Ch9yRZTuYBIy8yirbH0Rk4UXlNpRgY"
    "/meYK7pmCRcf8Z/XH8enq2+HUc7hlgA9GaFpuLHTVyeLBIg+gR5URPw5kmK7dy2g0VWFVhNaGM7hxIFqe6fBU7Rr0FLCFpZTW2BGC52vlYu+HT8FtS/STx"
    "ywRbWkFFmFixqhXrsSB+HLmCv1eCx4ufIGJSzB3P7w73TTOnSBXzRVR0r5KGWsQRINKWNwhrKTsx5uWnAusDLoUqHiT+0Pwob44z/n2GHUDHk5qVpm7C88"
    "RHuZ6+AUYgjGZeGhO8WOYpEJt8Et+DzNoMFc4V1X+LmmROXVO7CE+ZviPclmab1m4xw+0X1OzFCxf1U/gmBnKFy0rURDkxki6Qwk9q5uZytnsdNN6sxx8/"
    "1NdJVXdeRAkm+Gn9j/Ut2dEtisFXoeFnlsMQXiWQyeaqeBwmL7vew5fkbf3a2SmTgHeOGF9Rv67vdgv1Yf2SLRzvpqrqD48BUoQFCp8XeAgdPiLFm9hY3N"
    "U3PpBFiRDBJB92mbTATkBXIH6gE7vAW315ui8QJxX/TSqJxAeCFSSnsHxqHwb3F4SzesZjkd3o4GZlR7YYVfDlyRTgIIbbNInvUdX+WTZeE59Txgej7wpr"
    "RY4S9drBZUZ7jR7mTOYnHxoflF7G4eVrkaVMH6+hU2EplhwMDjhLnCwG9InJ+lTd+DKjPF9NNZE4+DU9bCPsWNyp8ZlbaUhqQJMQYVey6igO66/WyALWq2"
    "3FC4U/Hns00CuThlHmYu4ZXlxZdWZMxtKFuwUs06be8oh2z7dRm9PZaV34gEKnOfJNsu7nWYYD970+KpDuULx87WxmKYsrWvGsKF2+TrRY7/yvKEqLtbAs"
    "YrpYzHTxzMFrWPWAbst2XHol2tg8W3r2OD0Gx73u5aykK+O8jGe5Uk6rMupGu+4qVFcc3yZ4Frge3p4I9TOKf1AEP1Qipw6uqGGbqv5Ztk2bOT+zqq7qY9"
    "BNlLt/Wl0G8oAsJ4fInMzN8GhFudRbcClNetx5ceGx400CV970+Rke6cQ+ywhFPcAb6EWFCOJZEVuH/QaONg7rLsvELGJoebkAJzzvKdbJHBlMPsknRDRh"
    "WYwzvJ4cmeDhIE7CLqCKjSS6CZtzIgKzmKi+O+t44iECvDdhDB8+jyJMoZ+TXs6uzF/T8VEfsTdJIXKic+wcggYiO4tauuoa8awEwdfpcWNRKFxST2uEYw"
    "IRJJ/l0GAR2+gdeCoylM7KDm45NeX/Z77Ey9aUaALvY3HxOLjS2HjjqZPlpt7aJOoaa3nw0cheY2EhAsplMRfo0OHNEdn1xEeZ+Kd4iHr4R1USsxxDojCH"
    "SWJ3XjwvGqaoOKVmvIvYqJEVOrmWh+8jlgH97WRVV8SbXDaNpmgUiGWMBCLFGecq1ikfdoEDj8tnDE2CqLS4WeqxbsKtNGZ2UMbMbXySwpGSJQwLmzipve"
    "6hvIuDUNxnct6w6ZhYGYSeFHnjd6eVroB5gue1idFX4ATBnAQo6FlOCJ4D7LCCKCrbi/AOkL6Ee7BnGauadU0P1Z03urjaeQfLMGtf3fAcig7Dp7h4N5qc"
    "h1kjI3JQywL2rMWImMFhj+BvVZeOdzjBeZ/ScxOCskFdkfw4PuBmsaf47fgNeE4DXIRibYj4Vo1dTCNZs/gm4rrFFp0k7C26ingCPWuikVdcYOtJ1qeXs0"
    "xU3gS9k+UCyw4HJc+bRKKhVRod/S9/cq9qgij7gb1F8hfJLjpDiwTwdmWCk5gVU/0GbBCKRceCNdnM6nEnglv2eIaNvIMKLyEHtv3EiSveriwLyPfN5wr+"
    "8Lrn/ARhI65NFi1ZlBeJoBeYg4ntt6JB1iYr2PHQeZLEDSbmDM8977RZRR1PNN8lJXz65d7RYakuG5M9Guzf8qI2Jf2o7E5x6lsOASEAkTiyWhxsZNo7nv"
    "ZOaLg4QrKxnGN5kVidZ2dNZg0q8PKirUEarqwyDhRLfDRG8WnMfIJGASrQNWnZdSqS+ZwlARR5sQfeWF5FJa16z8Opkwbioek2yGyeGwk7+SYLOk4I+GT1"
    "57TJd39nwzpPIk3FjBSHHps4PqozVA5+F+HpV/HroPUXPnY8PFczwwBsvWWcbKHHDmYswWRHYlEjDO57GMESfg5yMicJCMMKRFSbrWw2SHYktqHczBz9y5"
    "4RDDTvpDom/j+YfCyi8LBoKl6C/hoRnhSvioy06kayiYU3Wx7r5bRTl4zvuAWR4z5D4uK2gr6ZbSc6BFfggQ9i+sjhkbpsjSppJSw26+Eijt+gS5/VHOz/"
    "xs4dvXcGCmbW097L8Uc2StQjaDYkjMRVM4mizBMa1O8u+kyQZ5TIOhIL5aofkqUzAkVBYsNJPBZJ9Oks8xabujyC/DTzJnGySYBkSXJR4EdhNYiMpxUG9J"
    "NDIJD+5tWcZmyvWU73MgFqA51bDPqmGBSNjqnokv86aRHF0Mvyi6JvB3ZrVTn1JeBcRMVkYR8obBlp+SQnMkx2pxPHCHBGPGraNYH3R+t2NjaZ5/0vEbIm"
    "TjM5xCsCtTTdchYGqGQCEZIXZpu+wh6HPA4Zct6z5uKh2Im3yRUoO7w5PatcNAa5pS6+rEaChD+iulfhcyrizlJPbjJkUlUvLVspwWwWURY8QCG+WigU8D"
    "F1IcFVLxrVDqgwWJ2IeUkEcVdx/2IR+qLOJguHewMcpW67OfPwRCj6sBk91HeFHbAuvRNnHJScgDXEylOWmAiJp1gRM6gq8ZdVAXVR3ixBdeD3ENe3RVOD"
    "wplEC+FtOEGqFsFkydeQbym+aiAxPGJXghVxEHssyrJaPsCCZANhIYiasdUlOFIxIR7+kYQAjMID5Nzx4g/zEKlwUs4iXETkZ5YnPGg5knxTcRXktITLSx"
    "RCnyXeuAvYcW3SOJQEpMxdVmAU8BHkJwyf4QOy26CDsF5ZscznSZUZfuvAIl9UWb4lH7ZpAu5qZ8+dnOqxLPW8Lmx8KbgVoRfIijNPDofYRO3cWbh9Vu+Y"
    "hW8bIGeyH9zkDFRgAK6kWmeEUzx0WF/l9ZjVn6D+Aq/e7KwbR47iqNvDmXeiGYLGT1B3WVJYoIynJOFULQbqMgdG1M03dy9rG4BUAY4WlQsSWfdBe0aJPQ"
    "huQBQic840Cz7C0yLKRoOtw4tacbMGQOi+KASfbRq7P9nBTZhMViECkNW1rIiyHeKocD96RP4Y5eQjwmwNXgcBy8EflBEepvUSB3gFQG5eHaiJd5QMSM5r"
    "xWi42MWdl/0Ft2iGfgf/DE5m3+zhohqJ91NAdk6Dnj7h7yQfR05kCBB5x6gYPDg0df69mj+Y4KoixeMTwr/qZZcUAbnCNGx6eshb+MKRalqFvOgyxFbUE2"
    "OYBLGR5Ehx8NbS9yx8MWkmEgGOmCd4f6Ek87yxB07fK8NJPMvj6DCP0T466UkR/58AqyaxxHgnUpATLqH1kgDqDtj8RQ+62lGW2JweeAYY9c5gUGX0Ge10"
    "lSAC4qsBN8RRFXGAjuEV3TNBd7qhToPgHnxUESKxX+9FOUwDAHieggIKDU4kM+a7Fz7McLqJhlXxZ/Yw90XqVZMy8mDvoTFnfgWRmk2iX4qA8FkhrU6+VV"
    "Dvmk/iaRCdGc6DIldndom7qiqm580RoNV53e1VIjtOhZscHU6RTBJSKLqQ5Xj2Re0rqCWAoEfz4XlRJOXQD5hhPgaKYUED4rGCnWbFI9RJ10qMOldRXUU7"
    "1+CgBigMs5IRFoKbTkywKrtePyBgxQ1aVMbNZxUakQcZBekg81Xh3qHP34CUgutNVjUQtUFUFURJo7Otwt56HHYRgbLQ+v/zjgwKpnE9E4E0/dgAqN/BTJ"
    "M4Ld03VGiLs+1eZ9BjhFxNIELH86VD2oChBVaE/RaAcTh4X50cGhY337ErjAWTALlxzLD6m4FKyWqSZTbislqqCie0daUWo5dLhnwAiURFsVXE7jz1mX3Q"
    "YO6s+hxLcdk5wFfjnBCLHad8mHXFNg39QvEVtFeZDDPvoXGToaPy0Ovp2eTviHMnpC5HoecphNHrsYVodlClARooj9XD6TkrcijrMH0/GB3ccHLAQKlS08"
    "wyUBhTJJGGgvUqZ5jLMKtmxQ1VdX3Bh2l2sPhW+P5t8Bp7yySp8KQHWXXJhBKwsllkRDWofTWrVM5KNhsi0Fu7qP7QYsqxRt5FBfcJ4scBKI6Qt7fdXE2X"
    "bNAzdqnHUpt9ZiCfmloTTiHcUBjlH9k2f9TEBZhvBnaLFjdwJpDEiROzfFXxGafR9Grq2wbMNetnlW3nJw3oigM0wLOhLpFpxuvL22Z+iEheTV7piNmgWD"
    "QkR5kiw7OWDcNvfyWVCx79WAizRitBwkTb1rtqeU4zbK9dUuVT4nLmPdm106qqoVkLjm8RDj5oxGSGRSEB4zikarB1n0UQ0bpXiDZbKDwNkrcQESzKEtId"
    "ICGhoztVGxizJzic6cKyQGOMYYgdemAhJuACxZ/aNPgcl//wNZxSlMQfXyg4kqeewybfBBe4vExkchFSTnxXVSKE7KqNWJgC5c7i1AVqSORzmYBcLOxLln"
    "1Z4C/xZdgk4vGeJ4X3RgmOyN6qcOozkoKFckgGP0D4c9CeKmJjvpoZl3WoUD6aCTdzDSCzRN59JgUtxYwg+qwGOtZn0uiieTCSLjXfoxf1rKEBRHrUs7LC"
    "2RTU86+uYIlpOS+e5ACfRcGMpAmKSlMnAH3DJmahy+qIRDpGUN+kl5B4kG/pqkTGW+Y3LRKuNBwMN8Zal+/nW6o9qdFPAtTaMSggppki92FeFGrON1PdNQ"
    "uMJqbUlmUX/CxebXa2t8ny3CQsLj3zXKhncKIi8e5zAk2OeV5uEEMoTvxd3TeUJs3NlI5u2VsxRLHPg/kadBvk2Us7f9kmYTAHwISYzwibRThNnACo2UcE"
    "wCJ2XTBHQbb0T8gYBahUwWXH1BI/1qduMQT1GGXoMaF7iwXV5RQ2jW8qMzdrLGkHR4gmkgZLLpSI3KxIp2VWKk0fYUehJqtbTdFx2WSqCMQoOVjiAZCFJu"
    "LRq3Pcq4oQzRs6IzbmJMRRJS9KlGsJjIzyHEAMsTtkmGGmxZS90+lhaNosnqIZyoEkTxTB6KuXS1VFdT6mye7Bl8j9M09DCQ6SWdXQoBs/l0bfqUTOxlAt"
    "R0SwdGikw4UabPMnc1gE1UWcmX/ZfJFVU1Z3p4AnCvYzt0eEz6lJbM0ioV279Pa0Ziak652gv/ZVGLvpGtVjFdXFW8RUbOpd0LSIKMIiqoBUWzFaPCUK9M"
    "LMs4zoW3dneMRFONDpIOEAJPEWEAxN4oniwC3qafBZ85u8mDPwG2reSVMfHFtkXjFYIg8N2ZHExRJwV484KJA4WQ/vZr7MOumWyCaYKC0ixhm4ZQcvIuNI"
    "mqHr1bkTTmWD9xzJ0Z5BuqlaWUjDE7MC/lo5UWp3S8mEN03s8mouBUuUdLM6IeHtCR5OfhVJDTaAmRvQBdU7FM1DHARMov7ZOsH3EmFl2MmnEL9kLskCh4"
    "NkcKmg90Uj9JZhEaJgXYLCRxxARIEDMlGQK0XTfGiPsM0sMCSxAuHdFRAd8mY52UiUDYDzRDkIblIndEIIvgrIluII4pluwAsIeIyt6Qa8DGK2HpobBJ7C"
    "d9g4ELOJfZUC5EGAUm6UJPojKJXA4xDHA6vqHpAYdrRki5GLdiSGU7OZbKa7Z9MDHNxwjULTNtfyK/lcxGwLJMED7b4A3Gqb4NOYuwt51qyG1MGfMPXMbe"
    "0tHOxV2sA+4wVUe1IpsHEiBBMSFqC6le7wtn9owlAc0SBe3E1ZN5wXpT+qxzmrCeSN/SAgTjVkuYsJlFUaBg0ndUPAa0aH76Bn+CaabrbQPSEuG2LZhWmM"
    "Tdm290N6HWJdMqVdeDAKM5aalk++HNIJnhd4EiMypBjGBrdemtTQFisrmGWJtHJLZfTO3PSS5JQHm9psVA3uwf1q9Al4Yd+9rgCra7aOBdjUemmWzussMb"
    "7Arpx7lDCdPrFcZ1/QIFjBcLwSMuwcTMWqCczGeqEOpxABvJQFFaApSk6QD0B6qKUAz5RhmRHoBMpXiTXgtVQ+jqKvmE0IikXu+RSPBtpjSRATACEsPMVw"
    "lu+n8FVBM9FalHRy7+F8hvddYCCuKApUvjrLSg84jAQ9qp6CGgnVLEyOwjX14zhLfVQdtwnMjGEjGJ5cBSCNA1Lc2+Es+sXoyhCXrPlagWqSc6DQm1Wcu3"
    "yCRgvNeZk4SRx2AkgpIigVwQws1qIm8A+xAX0k+aBRXpPB+hwuRwaFxM+R5wNMfeKzRFKa2OktWF4nmR/i46iyRcT7wNqTbbOCLJRmaIcILgBDpjIkRyB1"
    "rMBUjcEntfJmEFLQj74rzE0UE5YNVclSor5KlXPMfGKaagVL11hQGiyHCJcMvh4vszRpKi2SgSR9gFld+CAQNICgzAu0z6QcAV51jYoFsFPMKLkzvVMJyb"
    "mVGm3OgPWlDrjZ9VZRZMXREZw56iZ2j1KgmdwkjGahk1Bdvgwtk9M3OBy+M6zjIgaGJCxavqaDUaWALNfZY9ykKfFt0tC0nPeYw8JZcRUfB8MqU+mZm7NY"
    "Pfa52D+aCEHj4NAQz4zMY5tgtDhDX1f1ZwY9Lfzgroe08j2rCdBKhuLCHz2rye/MlSZ8FXaowWFsoVDXpXfoItJZGnzUg88bnUnoh5oXiaUHe7M8jWKCAK"
    "FaP3c4+wC6x3GhGEw4HSNuqxprUr6I7g61adHLehgbirc6twFDMQGtZ3uCzE82AvV57BoCFTi9/GnNGmeEk5nww/dBqDTo00cHAOKK2U4MN6j0FpLxncOl"
    "CZa7mIZVcLbPnDdx5b1Xn17UBNM4R0psTMFnXDA4NIv6b53FHdQ2YOGdR5qd1JNRLbFOUxWC+Tj8YIoiolEHJ4Ye6aAUAKmKM2dmMLdDsANW0fiax1jMA2"
    "1giWApDlWdIgozirbWFHmSLdIfh4CKBMbDbMd+NY+hKqgDRMAIV0z5MxTgoJkBY9EspKYJIV5wYC73aEiedDGrBOWj2hdEzicvYNtZjkn+kE3eKAmkFCp/"
    "tVCXZSKVSZgQdppkjChM5XPWCdFIUWMXKXIQV9l4u3jCIui6YGoJkCYht0wTAcoE+cS/uZ6L7Ysa7pRVp44iPwQGJJ8oqWMaLwqYI6IJFawRwaSX4xwSKI"
    "w8117xCFnc7I25tiYPmR4gSsWKdwDxS2oA/GdVJ6FObeoIHVnIUcMcTvJEA2ijGnSKNMHrwxafJCVnBcgnIGgF8JTV9pwC4uykCoRZgac820588L7yCR0t"
    "TAVbFpQHPXyVgE5WfpNsWNDONQJXiR62/lSwI09dlLLAP5UApfIV9l50iuepFkLh03EZi7iQa1oO7VRiAm9C0iFn3SEZzHbOadp4gT7UiaZi7up/0nCkZk"
    "DtkHzXo2kBDuAE8IiH8h4G4IhRjtVOtuQqNjq49EZwowib4ICiyWoyiCt7djNFKVPVUKM8h89xQXdLBlxrhalyqjK8iX0W4aV1LMf/efn458tUTk25ApKL"
    "xKVQM2sg04yTFal3c6FkRueQyFgs8V+aHfMHOQQ92YHglUspuUoIV5dkpJMSEibcmSkKKA9S3KXs7oP3TKGaSF+chXapjeaPvLu0M9tBiEl82UYepq2UqU"
    "P8BWJIKyIEwEAEuVnj8OYraxqaVP9ryDzeUHwYsFVOJbwShO0MBwP0QBJvgbON183OMuk52z2tSTX8hkNIJI+aoRG8gWqc9UPLrGFBe4LDY9e6ZmAMgArw"
    "Mf/brKrKcPCaGOgHb9YUOMPsNiA/1UUsij4JGskwhtGmtACdHtINEDkg/GMREQtJXszFKd+rgGEJEVM/ntMaYfZADYbOSNhUv0N8cGeJc8JpFjraGxJWPP"
    "pwDSVDWxXo7BqWFsaABChG5WlGUpZTzoQ4GTOhJkMmgCtkdSDVXsJTzigClD7ISFMEPphgyJZRifRIADHmOFFyJPeMNcMg54ZhsZRWKSu6XQIzReFVYoTM"
    "8O15s7zAuuENMeMR7VT9DSsboXk51FhYyc4PSImRCZb0XthFfhIgZhN4SxbUdpmMDUa5vjJAujvLUGd3VFbLGLO/Q9ZPMQCFOg7VlC2T5kQIy5kmOwE3HI"
    "WRglUZgZdEQEYV5jWphs46Dp+rOMmzOI+d8uUF8Xw0ZFyAWazrbspKmJCZCgq7Jgd6UrVhVtR5mQZHA7vrwwgLccqfVIxrdOcQaxQuI1ZfJMWk8JFw+4+T"
    "j6Ha/8+pWkp0PLjmKfe2iEDI4qZgS4rF4tJMmGvhLtFUVXi+RXGVbgSLIIangoCa10noibuCLo1C6dS1OzvqvGKd2CAOUMYibHmWmmkSIg1ZpYLqtr+QJM"
    "mJFFUcS7z1JQUOYsiL6qPRroI1VdSDxM/eReE2iBoZm/WtkViM/CuJd4oOo44o5wzMa84s6KmihgOB2ISAqplHc7S0iipOvuMvMiRFFdCob9q7dv9l6CdC"
    "ArIUloCgzPBpxeGiofeEg8xp+pfr9JYS9ukoOtePInNXJ8VhC/opqoum44dEYGWEmLxDLnlSAj0P6BafMaGq579I9q04npQMgzVhD6hImxRxIQQYDtQBQg"
    "SyEyIvDn2ECZsQAECvaD7OPPUCWgElZ0Q6QZYmQ005o43xQBIAzFctYgXmPAVBNwRcTFvbdYZLTfpVblWn43JisInUUH68YjyT0UgAjegqGP8lDnMFSvkZ"
    "4AuZX/AOqsXsgEpwyjFiH9igEED5Cq5CHTTNOC2Upk96GjeUOvkaZgYxcTjyAmiqbarS1L0EYciVyBp0T4gNA0fldMa9pe6GSehLQJJcNbNcoltZ0+ddNg"
    "XNd9VFfHE4SQwv5TRRPSjyYFaarYQQh+SQOiX9cYOqZoqJN9iValfZfvFGcdSg3OTJGRcRwj4ze3XLmLuk4J8B940DsE7dvyWOQpwSXhnsnDL5GAVMUtE7"
    "K5fP3F1S0BcNxQWojuILMr5M6EgyROy8ceQomRxAXmkADsZTek2GSishhR1Ow52yIAzgBv6IcvAwa2lwkqofJj1NwCblMhs/xXsDEEGkIAlPZsF33ssyEC"
    "Ai8Mx38jNRl/mWo2Iuo4h4xONxWiZKiWxF7Szh+tNGz7yG1auTJUu8WtT2IreLncFXmGeUj9orMVHFeGamyJtnycwRigbL88ETC09OdpORHDOlIlpr4NbI"
    "CaINTl69lBn4fGkWR4UcEZqVu9++/vwHI3FNnnnQoge9aXTgSNBtpOtErGnAKJwz4J8byGwcE8gF4bACMydC+CAFAaURrzJJVBAACKeSwWGvyzxP6o4v4O"
    "pxksoNBT+AwCJjN+x0TxdhXisaXDESVXbtwIhrevAE6LABFoxIPWF6aNCWEjw1Sj8AJU4zJiNTBPkB7CUwcVVKZEDiuSiIT8UJuU1itrVBajbkZ+/A+BaR"
    "EwCTm2gAl0nG0pkn5YA3UBNx+9CHiLlMp1OO0gTdX7s17lblIOhh8KztzL+npgJQfnEEni6deDwZabVOXEl5AjRzSp2PSwcnHMPsTSmIeFfkxGBgkRwDMQ"
    "mJ/TycwR0imAGCQ2qsQdyaMq9kJaXj4Tmo7k5zvDUirC/RQKE4S+Z8QcJ86HyQBfp7msoAUtT3ybkqJ8kumt4gBgvzwR7du0AVtEyZv3+fiiyp294RK1Wo"
    "JH/M+27Evh1WaIUNkmiis2W6I+UVjgywEhlLi4hESypFLirwIIjKKvALOG0FNmTNMh3wAOq6hRdwtrh5GfjY1C2PRSg71Jn/xcOoBo9ehOMESYQT2FB2Rh"
    "7GbwvKwmxnavc7NBVISRlxg5GcZoVO4ViLalmWIVUV4fNdUdgqh2GShcdVw+m0eP4Uv9dpSsOqkauC23dS0hnJIcLaXxDcdTorLoO6QDEbyTRT3y0MK/hh"
    "IiNObogbNqUA2in9n2meAfRcCYldsncKvmSx1c5RC4Hm4FTzY+xHGUlAROgN15V0+WhyNeChnXxv1vmTRzfofXHqQO15GvRKI+jMo0lTEH7BR3bmoHHKtS"
    "ODV1bJYtBP/Qhe3wWE6U6rQRiRE/ZVX9QJlleyzx6BKPOiaxpibeeVa77CQIWbUOHQAxOF76TsQTKUJItPpHL0g1dC62VY6EZTS4BLnifNCppVs527pxzW"
    "hu+1F7o3Dw8Qd52EfZKF2AynU81Stpxju1A99cIX0Hpqjy6/DNe4zaRrYHSU75IGrTMYDnnukC9dCZ2xANUoPOK6EVn0gJQxkQHS1IIt3dDhsQqqaoadTW"
    "a5I4fR96ljME/jhNFiUGo30+lRQzDydKF8AIbLOeJF5eagQD5exWil8SytCZgBTXZJMPSrdiOWGaLD8xBGNMcYgKOltjQO1A4CREaeB2na1fM530CWK8sa"
    "YrtqLCmaFyDoxanSwRTmDEsGKyH3yK5EYATNgDIafnIGo9Fck5lvk/jU1+iP5vEGEaYwBDPeKsrMzJ0x2yHZRsBUFcE0haEURX7FweOP+UvyjRpYhxEywZ"
    "MSY05jRtRy1uMFMGEvwHPpKwd1jc2g2JZEJGnWwvQiqkBBMEH3WoCzO0LnE5W8l7pmv14g3X/5aEVP/TwNun+oxHAWi3C86dxI1IcmbWlM0ffsE0T3BR0F"
    "2yoRbaOfI+B4WaNdXoN+wQRrAQI5TLBqDT1RQAXbqQF2AvYEJih11Lk6KFglzJbHMA+e2KqgB3UuuAG0mCHLjKAnd2Zyb1TBuzQ6WEAhUi1eH3RfdRenM+"
    "ppB4N1cKQnxHHU9naASwCfJpSOkmAXVfGoHUWof7mOGUFxA6d0HrshsRturqq6fx6ADX4aQBdNzcysPD8AtmXVBLIufQAihDQXGcrJQjtYC7WyFznmobxS"
    "NPqHbDqTYR9KJ2cvRhgD9VOJR7x5FiPUCjf1ijDJkLxQepJV6urOsNK5XaGm6FR1XVNyCTs4CI7OwBImdl8TMtaD4VUk+9BpuuCMEIsmmFgca5d7Safc1a"
    "emyMpmtxdE3w5Bsh2UctFom5oFHXvsp2BxLFGqjTR954dYUx7yPY0qOncgsJOk89DBSQZZqVYlzPfUxjJkOgL/UgwvhYhApkp3PmaBMAoIxBorsd/5nLM6"
    "U+D5EibRRaCSQHtwKo5dKBUs5JaapX3nThOsHEN+qBSmCrMHZgYZtgoNNJkSZN8qEaGwyYGo0sA+Et9TLTaomtogSAq8oEnZ7OVFhL4wdQpMIDFZLCRhzE"
    "mCL4kAx8Yg8TlJ+NUUT9nPDHnVzDvW/TmhPQlVW3C4xbJOANAkHSvBcnz06Ojq1zadc2MqvOZMP5TcCXguqhbPAZu+llbwVrQl9lxSlcJSu4GQBsuN6wxO"
    "nGCnj1Lyz5WrIVBNBA9BQ64MOZrmwnUKCHmwE4ykpoP3lYzIDswpNfgXK7rxk63YRB1UfMusywjVW3VCLUPmDFamcOedsJyC9d/1BKlqgk00ZbGTNLNXs3"
    "ZSpzlX5LceAwG0iuIGANoGpDDmqIVVmMFmq/fOZl+gQqLmJkXjW5Js6aod2wBsdGmIBjX1dkYYUZohqcqxG2qPtdNF2Vjwhl78sJiLQIhRbU0V6OqGrwQI"
    "KGrSQYdWBPGhRTHb9Q2webp1pQjcHaJC86QRI+OLxdJJSu8HInTJlPPKcISam14M6CK3BnKEvwazw5UJoDAQJhVEONmCEXWSN9+MuowJEFwtdAmwlaJodl"
    "Fj9bus6P7asQ0NQLxgliUcwXmKwI0YDQd7LkBfBavMW1HRCA6rwHao7/oQn+lRg+9iK2ZLXAZZp0NyFOhEFHItRzS3dZJuzQjyMk0NM8cV1IDxAz08PKni"
    "jWCNGFYO6Lrgod2Bq1aOrzoNzEySipc1itDUGTmhoE6Bv6oJON6EegCZUkH9KqefuoEuVuEHvQpYVte6uFWiCDQPBErtJdeEhxl4CJ2Pzo6WBCiCTVEU3g"
    "CgjIg979lN6l3XbOqAa89nENQ+qU4rLvXBtNc6RzvX4R8wCFPXscNAi2zbvGmiedFMVwt7ipMd6G8VoVaLKGKtDslbqXNTDT4bVB9JkAtRLS7w4rhJieTp"
    "taQ60sBYkZTdxmsWsqhUyiliRRF2I2MFckcA11QYN0pJzqAZiurnSr00QTIi7HnqvrOq6HhzGFmpqCCBHO8k2wGMt5q54PQ1q0GWPbLRNe26KKeFFatQzK"
    "MWYXCqc7YBibaLRoTWFL+hCDRN0ZrqkChVBstMAkMRAF+LD5ceZ3QqqDSnuZesVGQHwsIJQf0ZX8wYELJh5QvySRq6zOoID4AacNQe5X5wynW/YxbmggIY"
    "QTJW1Knn7e/CiO+K3Q9u1Q3mNjN0scDuUhxpgXpCUbwYkhQYTFPH+gUDBQ5aMZJMmxavalKyMasU8FKlUHQU8p+EGFkmwsZi8gK0cvGbKFAHKxm786o8ah"
    "CXUMzCJOo7n5TT5MqqzBu+h9j15EfYVOoyRI/afB5oJDSyBkaBn6g+NGH9O9VcvRgkWtcGUc7A5THS7Cf1rPJA4FrwhV+/FVF1rJxEMs0maoTTBS5UkSRx"
    "yLJOgjAfBOc8l2eqOFvwkfUA23W2RWNCmHv9ZwSvvKMaHJy4L9iuLKOGgRqMvjAh0Tor0CciCpsYNVrViVhEsmiElaqAhNLyQOWeu92k2RNIQtaKKjCpG+"
    "NaiTfASNFTV3aXlcKwXk38d6fKphqLnvr9gwhKL1V2PVwpLMIDgIjK9O0V5q8hLi0HaVPhDHJiWr9rXACQdH+HikrwonfoeJs0dJ1p0qkOSRrV6STuJZtZ"
    "shGooqEJJEEeWsVS77isYAvg/QtGS2059sEVKvgqfcDVLvWBYId6aTUtodgUzCDiBaumky8fAHyBOhiGFNFqlWj9IBuyfc8idhEDosV5CQwuvGksGObZ0t"
    "N7HQhMQOyAMGVG2KEOALZE5jow81wNn+bsFFWPWBy4kHrCoVr0kh9CggW3LIkin0RbAzhmUcIZ13EKikMU5XfwWqhDceZdX5tomlmSQKxupjj8oQYl3jLF"
    "abLDzufJyMwV2ovrAO6Fd2oXrI63EFKoMucN2aaGnetWGrZTaLSR6yyneVS4ig6q8V4zPwrOe491SED4UBPwbzs5+bGOA79QTVF02zjmpTfdzIECcqHNGb"
    "ErIT7xEAhB+CXSBAJxIWGW7IUZ8Y/Zsr4ME2rFu3rGV7FqzHFI2rBagwiy+h4jN9vAWXQMcXzJ9JHsDadlvRTp6ge46Kz6UrGCpZojqBj1ppU1LG5TOkbO"
    "I6qn4NsI8hTJmhe0rJAgKMMTMEQZfNdmEGl+2Yy4VLeJgfGJskUtVX9GkEG/pImbaGBNFEpOA7wSH56W+9I9oehrAnUw1nks0tp6WKKpuxFikoEVgbQJ46"
    "gWOKGOJ8zwoswTeAetuJT3xXOjck4K+k/Pfy+AhtkXK4SgJkfSaDHtZjyocueoEf0KPdTelMqlsIyQarMo46wbi+VaAmei/AfSeVn3kn7CIw/qpnrxlbmp"
    "WqJSajWlAKyiR1KUuEWongISpYVi0Wn5Vs6TFuIZxe2w9hQM4SPEevJb0X8xwph8EJoInMXF5kCfUy1BTFyrWizVKYY9Ul5xliJGfC55JO9QOexlac1Bai"
    "0O1QOzwTcTgrwRM3H81Xcd6vH4k9ef3xz++eXoHQ1JUFNztfCaOEMUfRYSVz6nel2t09QIZjdADIXE/NshivNlHgm3pFowqbUzqqk44MbQymtkkZF8KY4r"
    "FYJByofSOnIjVCHAe6GZvt7yBKG49Yrz1R7kWfucu/ItxXid4FQlVCLLK7CbOUbYvQVZFiq3A6HaSdtuAFY7q3taxjmLPouX3urMY0qL4+rqWY9U8XLjvA"
    "85N9ReV/SYEXyTgwW1P6U+mreiDOBa9IrU3oH/Gad/7WWFEQpD0qnRCxlGAWQQu9L5iBpqZ7su/UHZMVToVZVXGIkAVIG30bzDoUfSfV8rojB3OEunO3fZ"
    "gmPqjdBy6juj23Mdjuosu1cRrl7zhpwz9kTU8q0dRpzNN5+w7yXirpWCeo2tobB5GzBhAw1yMudEVvxLhvO9u0ONmKROrR9o3nx3c48h6IyrORu1uuBQLV"
    "PxsB5pItnqvWmcAYp9UmRN1JUiWcJ2Qs/KLhvgXJuRboFgVtUk6dDZGLKd3DIEOjyjRFUc4HHFfEfKG4jSGG4wubzxsbUzxRSsGlaxzO5kxaU0a8CcUs4S"
    "+YOl9eCRFfAu9TElY1z09hmQtSNOl2xsIpof5MD+KEciq820X4U3SX5j0EVMGWxEKLIF8RA9exEIE6AwO2CEcEfXuMDjjAS3JIljsx0hEiEtVnNxOUi5rH"
    "HtxS5QqcBrBy7dWPX6zmIEVn104yM3VysSD+C/3oXTLXMDAHAGGZXBk4b6xigs2QpiBoLF7RPA0M8iXyoMhQwwAYG1jDJ3gVX42G4AEtShuGmb4LqqBpaM"
    "toukmrKWGcHDHd8chN66EZZR8uH5+Pvjix8NwMjl6Fk0mGQEyCgUIappGHiwZ2YL0UinN/Z1p9xpGucQb5n3xkWO4ry58606Ffh5wJTUMWFRcq2RsYN0Em"
    "yzpqFyZfe3zIWkIqgogM9reTAtO4JK1xlARA9Zq6xSVsvQMpaVBR6Ga7KcMy1TsDMUl+LRtWDvbGhGzTFMht9qPeXUajw5Q6G6UxxaXtlvh9QDb3eqI5F9"
    "6/TdRd0+WZEPQWvQD3ErP3WudCFc4XJbUfTyMhDudV/3rICAgjjSrF5uS/6rPdcnItrcBvrFXWfDG7CY0KE7O25U0a4MnuoXxCorVlhJaOSCgqjgsQB/nW"
    "zjoIXBwliVGak3Zpt1aizwvPSDTLkrlDa0GR8KEvZdGhxkrIhb4XX5eqlzMleYxM3qkXjQBCjlZkEGUoTPQzmnEIXriorXoyTbejMEYa8z0kxtPc11qvUu"
    "d5pa681ANii2A41lpzdRH4IBjFqHHpo3Ufy7SWuMem/M1TurtmbVtN0ZTAzCMs7S5A1RONIbgP8feDheVRyz8J1fJHTQg8rNiI+u2yUp73kERgouHwcqEB"
    "VfTdEjHnzAxQggNYo5D7JIj/I2GO6MjlPwJzxjUeOTMsCgNbt6ye9eDNwiEyYz/aSQJiseZeAW1/3dCQzss2ayOsHxsFsjYfRVQVCDD0KIGxGcN7aLudfF"
    "yYr50wPXMNvRgD/C+RMGAdbdMgHjkQwYVcicOlCkqJMBlHqKl+w04Cg5o6eFuUxapY33E1CF5AsILc7Cn9o3Ap+IT/57fOdZxwdm1IxGqpIYuFSBTMKyLA"
    "OljncF67fws2v+QwMyRUuBSKYyCtR5sF31+o8eMfwonlStWloRvg1aX2lXtExzBS28UbS0qXTDUXAfqO0UrECj8ARIqcoIJk8JzUWJQ1cusMhVIPl1neXv"
    "oMDaToucaaKQVs8BFahUcOvUry4a+MdLml1Fck4QkzJqyouHhJbUbxJeAviB2NZ6cMIGVkHsJ/h4lEJRiPKA8kXtbmFIVwa2KD9ng4rKixTxlyVRmCSuoD"
    "TXzDcjjHtS9TIbtVnT6le9SikXtuNs9yxkNdKgZX7VWAJdkahEoOljzJviBMTS6qj/IqE/xnoUgIZAEQDEg1dWBiVM1ywzP0VLqoP1Bwq2gnMzGk2oEyIT"
    "lK+S23YSZXnwLG76ZFwHDccHl7oeDjCtLiCCPUbzESvUjZTxGuD6rKcTFP1MLsdYGwrEJI22BY2CUDM7hhWAMWX1X8yRKkq4OUO7S5MWlkHSpCmfEkOMpn"
    "4VLeWg5cwMTzUQkyjiFpV0BGnkBatS8DlnLB8cl5rDoICOpOugiFyB6zRqed2oPiDXA0oudPu86nTAB+UoXpNSk4hlHEnll+mgiFGeZ99jkkwZgFYKOmWJ"
    "r2hpiEmRn24om1anMBzTfHAH1AIWEpQOb5/BD6JxR/UbucDPqlnrbOrL1cEozr3cW3eURLWDg3r0YVjCq5cmLYjKNB7dNZmR8OGEl6opcN6Z7e0HxJczr5"
    "6jPM9MaLs6WbY7PQjNlZdYUK+CBxWytAYmTA4+jkUAJUvUyEBNqmrxK/Xp9TKSzQIXXXOspgkDUxk6+U7TykdDmRPoRgLd4a0E5G4wDwrw9QXgXAMvmsUR"
    "1MY4Df5R0yoqwk6ZIVHgTU6mMnmFdSUlkOFD3huHuJV/R9Ho1A+RhNAkT5KXetw7ccA4+Oir2nDJwrWIIQHg+fy95Yy3A36xzSN77S0KVCCFET1N4rVPnL"
    "eZOoWyd1BXNVnAi295zqgS0CxjYT7lxRcmZXX7s3XuONKMMELifEyq+yEuI28BU/UgNZErVu69u9kM2O0HQKIhqyOYh8WX1XR/C8lWsN6zgViqia/YWbln"
    "oQ3PUy+WofnX8hUTGysKwdhZjV8/dfsE9kXrTgsw/WCuMgEGmDRrZgk2D5hpHymis8wQ6MV9jxHgtEhFrgY2VrI3gKrRYAwrOy5XWLVWCCeoq05IQeA1wG"
    "LwjW9c26RsPDtzLVfLk9LAFj+hWN0zTeYNSgGF353KUcC6vZaa3klNdGUDK70OqWqt+OwShspqb/ogxel7NmFA7i5T+Ym2I88KTtD0cCUFnm6weGgyy2yw"
    "+GSIf4imCjvQiwIR+fYISMLDaMynXjO4hyqehjyGFKv2fTyHUXyQ0wVVnoTKuUDzLMAHIzQFSZeNaa+ocWZuQqMG1agINmHmZ5UMXmBYxVhMkb2JwSNkuu"
    "t0ihUiUrEQcuzoIs2eU8edqCLmeNPFwXGooDXJlbkXPnq9BQeLksGoEqs+CBbFyFGbOnf2U/kvoLZKCCsL2GmJT3v3akhtLW7lh5QNFnGKq1PEmMcp29Sm"
    "FWd8U3R2Mv+clhMNlmwy82FXpEz9wE0kXupeQijq4ZSQ8q8peFrZNxizuZIG5gHt4YZIgVcaG70umHslq1t/kHyWnAQiUafcYwjr5J4E3AuDaI3a1EtGDk"
    "VDwOnUcz4lGpMsFTZAF7WkaZ3pYAR8sDYsSUnnpoONkLgk4I5gWcU+qcWsIMPUcY6zWYnIcg2TEfRl6LfYrvVUtMBqB+ShxnyeFPIMJosgwJ9qYAnB6CoH"
    "tBG9oJR3w+EQhAyOUdrODUWlW1dNrFxXHMD+gLbKuPB2ZSi7Lfkl5ibfJSsaFqF5JhTJDobL7bm6+r1LJ9mtGsYbXG+27q0UsHg+a3evycZmNB7lXE4Ae1"
    "tUEO1ZDrgKHpZkbgpn8ENOC5JDrsKmkzR4aa3kbV9OqiIxPe97PQgHk6H1ZDwYcAE5B87GWXDc7RNeSQIPyOpx5BEtJB2qzdAjTVWRiII+XgzxWRS3KBXa"
    "jRp/Fzs9ucFSe5oz8lMwukywwejNkGljJaCqiRlJPzjUN8dnetZZ4oluTl2Wkg6hD2j8AD/muNICw7WJkegz6vmkSYnahBNYVmidNNl+HvLSBewqi39kXC"
    "yWF+16hapmBh4+gAW68H18ypq2KosXC6QyiNQn1Wl3SMMRBBE+GWU20dkXLDgvUXHcgglrfAXFvqrHWsrNGXyrMgjVt3lMeJo6NqZFPmJrNYodepCOwTOx"
    "aU0Dj1Xlw0JqC+2aLXGnRmzmN8/ZSu1xHHYHv3Kd4NmoXW5EkNamAdShPngcXFA+GxOUMEhESfNlUVacvIlhGuzjMzxr1HPZCWfMbPR+DWVQi63KGeQ0zk"
    "LnCY4cZL05sbya5LhFYwEUD0HRWrw9a9UIj5ZRi2bhUeNbAcEOprKsRt65WMiN4R8BFCZtmB6n5i3z2xJED4xBSBxIPa/fyAqLvIH4OvRzicZOmGenO2Gq"
    "A6kDm/LS1VdBlVezfKw4s5MSP7hnmFnBylUzwAGFq8LRVC0Co5XKsafgJfP6agV32WlwjJ1/aI384jloSpYmV2OyPUNjQnYqarxwCClJaVafBlA5nr1coQ"
    "iFtRLR68JJgg0STp+sFA1Zj7k+aAGLhVJlRbQJkMJOSUyIXr5ZmVC8AonLUmhEwnsddlx7bVT7HrOVxYNvlK3nl09G6zmyTUvEP2IIZbj5ANthxNsyewn6"
    "0SwBIATYE62qkKMbefDFEaypEgiQR/LgsaiFNxflOhzoLmMUOwAsU4OkY+eBpu4Z8XxEDnvWkFqw4KnrHERI/3VGSNNZd62GMcRICCOBTFEQqGXsodwkgE"
    "qSxKI6cB6r685a1Dy4DnLJAzMY4IfBwoX2PBgtkAs+DekrDnxaTiHiUZRwMdstDKfZnmJvaK2zKAzpYsB6g/VZFylYZGKos/BrsvWu55woZVxGFHHIq4Kh"
    "COKzOhY63GkRBVUF9YQEMlxL9vpeLiB1DDf0+p4Hn6yiFbAwLFbm3tlY4JzpVVIi26NKquaie9h0rm8/rzp3NsOiKi6FanGSq6lZDa5TgJMECCiI2VunCW"
    "uGfSmNIdYxGKEwninNQgFe4yxniUO4QV0tAL4I2x9RAiIzsLOCqeSLmYGxVHqvdmLCBB/VcgA2ZOE5seo0SBomtfXU5SCk+6dqThXjp5Cwg/gHvUr2ZSJY"
    "WYgee1xTaF3phBERMCigzEngknw6fv/G0Q83Bu9eYjLBGLSan6QGzebRoYNykZZKyorlC+VGPTmcA07088hSBX4dd2Ax5vI8sljyca3oXc/0gglV6KwUIZ"
    "Q4z+kZrgSkUUkqnWFDQLiiZAtJQdaU9uFnLl0h33iothYNVZ+5G7hSJrhDMfBERx/5tAAiMIRP7FkswTS4TOouq2ooxIayL2p0A0uLgI+SjwaTUIrcUIyQ"
    "1ivq1fZAmtE6YKCp0uQNflhBQp2GCjYqejt+Totmeq2l7VEdVUMyAMEVrcQhXmyHGrxFrXwh1gZINCGgazAm8Z8VjXAkpTnvUCiw08hsFoUe+GmowyLZh8"
    "lCA2Ndy9LpUp2BQVGS0WmytNhWzeIHyBIAP5jy2lXEWPKUjNN51nf0veg4PoGCwvlbR/EhJGVdFU43oWcLKHGVxAUPREjrHgt1N6dev0Z8A9B+M4oyaT0W"
    "VMdgMt2O46zqz+/1C53eI/ViMr3WSUbdR2HeFXM3sljqpUabqCMVshv1SkBKqEkSQYlWtawN0JfyBOVeR7C4YC6UrlgT7RT1OQucTwO2Vd1skrpUFeaZ4a"
    "tLUz/0GywDcBZOFbUwA3iLvZFqZvP5Z6gY8Ag5Zenwiu6txnUgW0p5cI27TZD/eZJjwFLnlOqiWaxeeXxnM9o98ozYvRCnprpqU/+fHOYO0kcTtXAXcXwD"
    "hzal09TcqVPnVIWeZSW40SoNhodWaLKDZ9LAcvAV115NJHefNPKDSld1vHiIQEQu4WPlynQKPHSA0s7yFasBtg2dblQ+Ow0DKHGnz+qfBDCCwYO8AH0Rw0"
    "Ky8KVOgENwl3f3jPI7M/YapEBCFXQnXiJ8GsDPBEmmVZYtrV9fAOUDe+00tvoQzBbGWJpm0VnBiQf2CBpekKAPHEQsRgoytrIY5/wykp8lhVhVa/Divtas"
    "XfaPJ8EjzFyvNnSnipYVyhMyTRqKXbPzEKBFwY0AeZQBYkhanUHkQlLGatQtD7PSbyR4FJRn1yAnKBKrCBIAYgRfwK9ZMS7elVyStgljTgVkRdERmsUlKj"
    "ZQCMgtbZK4VhH8wR0Ksvy0aBRAuuJtrFKnQZmYvNFBg3xHuC5Qia6q4O5MP8VgQz0dYZ6A2nJSuFf8005pAK3iMjzNOJAAhyaVJIn52bROufq8kVckPGMZ"
    "sys8IZ0on9FIRQiHquAwE9ZfABEcKlNxhpLuG1BCKcUL3HFSeUPRMFFdrMU8QIFiPpSwLDshqTNSdpdqjqRFhwbSC6t2pqoXp0zHFGR5V9g6Gtohf1kows"
    "e9g3O6qEqYAif1JuM2yQJhGCLSoQkEsYA1VbzPGohOnNTmNTqvGJAyZEDPqtQXREilJtQQwOJU5VZm0cTqhFKlPZKW7ImZ3HuB2M122ILImFBXNVstTavR"
    "WIon1oBwUUcV7D2EkSCgB90PFiVlZ6sb2GOcQTMv48CUnidlcEeIQn27nKVY8ki4CTVQ/Q4+s2rfkh2cGL055Brij1GpjNUnoTirqm46p7gVretVlUJlgG"
    "ILv3Uvd798SjEZg+s0m8GQTZ6BjIwecMaUGs2rKgRR4hf1ls6s3qZZfPup9ABPPUUGV09lzLNbtYBBHMWbG+ApkBbNmHOCwDo4h34KIKlRSGqB3pogQncD"
    "z4oitpyUzAoDRhn37EmRtXr47gFHh6TqdbOAR5OR6VvXSTJOlDlEDGWds1nuGToem6RDVV85AzhaU6qlXg+TRVBSf6pHtzjpcJIFm1tiX1bUqlHA7BYFZ3"
    "Er4qI7S03ywwtq1WVkQk3qtgGeUzJQULsoCu3OLhuyUtEXIn/RUw2ViEB00Zz+NFmUqGoZpE6nWIHNMi8F3iJw6sw8wwmv/K+D9ztqnuIsuficpKVMqla0"
    "jAgTmeQsqPrOql5TR7sDnsbs5GwMIiFIDK1E06VRNBPNTItBzQNLsfCou16wh0JxHAGLVhxWjgoJzeii4gQmMsZNtMLIOpMfrkBwp8lEM7BzValiy2SFMf"
    "LU6SfBWSRmMOidRqexd6iLKN6SzmBCMoxxFJrQBopIReAlDttEMDsZuMmKa3m1/6kuA9/IvBIz9BiQU1sypH0ejk/67IZYNTIpxd+ZhMLBElx50WNgnlNs"
    "fY2iBNZeI1XrR8KlF9RlrWoqam8aME8G0YyJJmgo2sNVkfUwKnAgndy+N9ApMk6IQo0qF4MOyeurZq5nEas3NlRFIEpz5bAo+9sGqFKv5BHETmgaK9bLWN"
    "xQKY10mouAQYjah5Ce5FL0DuGuIV6oZ2SupM8kSk0X7TeoLWAyvqrwzZUQoIkEEeO8qtVjgymEbhIkI94QY/6TQCs3F0pzp7Qzwej1VNE6eELkPQsF0pau"
    "sU3K/w5bXzAG0snz46qbT+W9QneWLssM86eKTBnNUwuHXoAWpTEOGPSqBpWe0xFQR4CKfMq5JxmQyynAJ30IkyLX4eQ1cn+kNUGfFzI3TR1HzG3HPo6AAj"
    "t8bPHsoHg4S1KP2mZeT1skzYqWL6WPEvR64F8UhiJYB2XkbOobVS7AAqOWVWbPOw4B5igFpYzAKY2kw6hJaUeBprb5fjIrHqCCmWvINREnA3Crg5Kh5fKA"
    "zIWXN3UCDslq8sq5Urucbgb34EWUzP/XCUzqEFPJlqWL3HGNsHo4taLkhdHECqZfXNnKyBiUmlhWTcgWIcr6e+kZ4E7zfWYlEpkUvJmAG7YCAX5g7UUGU+"
    "1RCLPZsiafFQNhRw3BmONKKzwoLTqS0osGIuRM8cKdJjTCXvJMInM5OAqiccEDS3o0GEYTvYC9DxPjkQISwMhjGxCcn1H5VPaCjESyGNi2E8j13OHZHHPx"
    "Sg08HBLwYnub/6QJa9VKOne/WJCsDsX9GQgyacE0Z+SqQoqnmT7H1x4ev7jdJX1mNDoRsroMGERkLoDC27+obQ9ayMAGLsfRKtJ9HDwYmlDv2Ar1oLsEuU"
    "EQG1gM/ghdumkuBbPaBkPa7rwYsyHA72NuJRCwB9bGiUtsuSIQV65r8gAPdwSZJhK1C8IEApYGh0C947zawH7JIKX9IhAPaUoD3SNjdIR7PgSlksjIRXTK"
    "Rh+YZicLeBuGvmhWUW7JuS3k0eJXpcHzBEmpziBAGk4jjYPzSEuxwE50gjRdVpbeSrYVKOUDXKGzeICLZlBRfEqYLHkQyyclxDb/r9BbMmYK66bBA8UKV9"
    "Vjl8u2h6zcx2Dv5J0xq9dDjETfKYkzAnFORh3g+xGaUi4cOUS/anJcA8BZPArx5dS5BbMWFTR6QKto4TqTxG4gqkYSXxiI77wKXm9wrQp20gSvG3uGxIGg"
    "HIzKT+jn0wzSxrBNk5OaDdANXNgWp/ZmypSR0n/nTFccRH01LynL+qy1PrT2mhGO9PIGIU1qrMts0xaVCn+o4ZF7pSrvB9Zd4zbLE2hrJWtD1jdIM7zXHE"
    "jBGvqegd0npVgsG+VVMuhgZU/rIVGRVYY0UOyjKOI1yhdAgVXN/xK5CKIFeckJWCQXIY28xLKEwRf0mslyAmF74rvOk8CtKgppQDpF2Too0aKMDF4JfA0F"
    "YGZf81w2I4YyIcgqzllxuHE+sEC8vdoYPY+l4XtiEbB8vvXo7+c/vX7vBSiOCodyF5VyONsVstyrbybxhYNNKHO43PmkSANUNRfdAQUPPZiHmIWw5oxkkg"
    "Cy2qAZwbqilSi/TZ0fALHelkLSGH5WOk/fg30IHTfEf8St1+0g1AaK4kuakY/I69NbJS5XLMWt53jMowOwcTGP6FoeFCiYD1UpnoEIEvWh8VqEZQuq+6SF"
    "Sa26gkKDMbneC26sdmyG0nwLpZ4TWGdDd8HRC6jVaR3ZZEkUrCmK1isMRRpnQh5268XkvTo/fGcOEERcm/RpbK7G4oyFTvN2tD0wa2YaCgKxDx95HVI8WP"
    "pGBi8u9sVgiPkOLEV9iGRy2DIItJag5j7Ix/TCCVFFr5dadqUDcTzOW/D6OQQrxaaTVYOMNZY+MsRC6RIplTSUZuTjFt+KEcUpiw6L7IwklP4wlVslPtaU"
    "49y3FSYkQvQHhY+jkrNXOjyt/KBVNYwCFvBg1OlRhqBdNcxzs8q3Vt0cPA5a2FtuWiYwZ3vFHBjJTukMflqCJ5PY9r5Ysh2n34p9paVIBSYgF3ii2I/Cpm"
    "iyOiTJUrZSVWNZM9dJKoYoITuEZ70nKTgxGO2DK71srlfm7Arkk3hZoidvls95RpBv1731UlpnJqAt4awLQr2KttgNIGVsAebnDXOrkALe7DC16GeUO1Qv"
    "K6hZInCHKH9lVB9OVqEenJrVhRjTrJmyFXHWoMsWwfCKYRHsJFGWm4Qbsln8kvurvSKnsNZJEbTYdryXIedKlVVvfNDFCAMi6jGAFVySavPAJNrEdZIaWG"
    "bExgyn08RaITHCnZTyVOl1fOlbp9DRkbJUltClizhcNDTpMlzyrGSmfw5q0UY8FH62Vj3fy6tr10pow9ectZvjR0bkHRmPC7enpQMtaUJuiwdZTvTZ6mh5"
    "Lneal1fryUUyyV4SRqUXsQcR9EfzYpHzoMDupcMiL6hDU6C+lmo5/ZhaLXCvRcq1nSgIcwmALWStDCLA6KRMV2DytHxXVfJlZxsGX4KZmgU6W2Xmgvrjmv"
    "4lEPSkBcQjBlPIpJsDmFEF2KZvQvDTpTHOSjviBHya4NttEu50muRTrcpRPM15nxQyhGhIGLV5JN3NOrtUInZuOA7xXyC3afJIGDj2pOYeT9BPMztudZPy"
    "WhexpqPyIqD0ydRrMiN8Dgc/mZ14EiH3iyte3SepS91irDJRE2fAcsKPzrqSCOMe26zfJSOQpk8o1J7ZF2rM+ZrTY53I0VnYxYfMEriK4K4pqNDuRIO889"
    "7xzU4Nefz42snT99XgX0RoIct+liqgIudyL6bcKyKGpJW4HaogsyTzoREPCL3Z5LoFIll6DhC8pVMkIUBgxtyBK05KL4DYdunUuFOKyNqr8B1210XQOFlQ"
    "w7YgakWprHQuBm85rnByR+XnADrJIKCeY2vLJcEUY3C+ir4ZMKpM7xcSMAe1ExMZKDdb5JK/BLudtEwXhke0pMttiEq1CPa3gUjAiCUQv69Th+m4Mf0sqf"
    "YcVNevZvc6pU/yeSgGbpT/6oasysvjlUjHW9apYIiTFTyxeL73nZIxGQiTpHoyksgAuKKFzMoULHUfuDVv5KppQl1kIKRQuzQY5Z3ysHb/BRQvzZvosWUU"
    "Yc2WDT7gx6Dj+F7ahr0o4IYFRlM+TyH0fCRAqdLIIaFWZETTFUqBRMaTKlZGgc3LLdh9EnLqoBvhI8x6Rnrf2I8WQ1XovNA/Sxw9gsmqgLIpgZ7AsFVwMX"
    "hUM0TCzozFHGlslJXjJ2ggCoGlXHEaW7LcvjymlI7OBS3rCt0+qcFYu1s2DNmh3nWkrEMJDEts9gZVB81jOkUihjrBlvsDES2yOELR9VYvuPSKr73YHZCu"
    "5tUu7EVAwfCd4WSwnkGD4IomiWkEDaW9JSw02pJK4+mYIliybxrSx/2kuY9V406S8s1hKGQ5JPAg+aIEAIAvRlTuyii2Y7vAPs5pgErrNeEgLiv76qiWNp"
    "vBILGSlRpJl1j+NyckvERQ72QcVG5wlBnhgTKwcQYqblRmtgpSNPy8Og6EPIF7peVUmgjOE1R4Oex3cRZ4XatW5iYIVZRezsKRGHg1A7NM2ViJ5MPC61At"
    "+utGNE9QAjL2qMpdl2Evd21DVVvRX41G0mqiEpKc/PgUqRNHlIQlIbsXRZIayUc7aSAk69FG1BlLYwydLVG4tQ385hT6IRfkQuCs5oVrLFtJaAw6UUCiGG"
    "lJ0IDUEDKRGyVC7RPBAmAcUPw42tDA+liUTiR0flzj69lZLDoO0JugecIK1SmdN66TMwaUcKmK9S6qciKuJblTXq10cZh6WH4S/UiKm5uBdNMUUIXaaLb0"
    "TvCyDoxssKqDBoWK1q2Vc6oZG3TDPDFasVm9vRk5I9y66D+UPuA89Ow8po8uWlYmzZ7096oZ8DuUbJ/xyQondC59yoQsZKmeg8bIty+9Kr3ktQmSN+sdMn"
    "fKWKNuCp2CRxZhIZ+RPEWSemA2ViHykZQyBJmRrDYUsPRQisJQvm4A3nil9V6GUngotUggvU7KgI50DpmBolKoUDUCvxhq6ssUvzK2VSF6hqXVyTt7K2+X"
    "cPYU1I5YnkvrfumZe7YDDmvXn0VCLXuU5xXXbxxGQjPtIWkBnqtKrzP32hYaqPBT6QZfVpe7N/pMuGvwIeNMgSMPQZiUN2iHRVBJ68sxWGavU3Y/r9Sq0V"
    "hFrcrqrqNRUdAYu52VOz8P1ZVQYdNrSmSeLKVZpbiyN3cg26TUWeqUj8pBqGVyshVeaZ17IWvum49aqEnTsGaFlIk3HsE0s2c6tWt3E2mgpOpdjcPVuEh6"
    "ynqA3SMVMRXr5SaA+71Q4jnl3ktw3ijPd8LxW2wXRFhDSiYjGdm5U3GJ+1RjWAaMDVbOpYkrdKesEzvUbvRw5u+qldwUBppeO4CjpkEJ1OT9UBO7CR2wI0"
    "4/CTdwXMxknhNifSlIWlSwOuWuj/DSeVZ5EdgELVeSBNeq/CJOIzySwiBcN0HeQChZC3KVNOaTDUhVxRcN6mdlAHEaY7QzCeWB4YQQwIgDgkMpNlDnx6PQ"
    "Iie/85yLD8FKlyqxctMsBW9ks5pmLv46WffIedWThVSzIDGsGZVPnbCtsm2loWahbJJgAE+zVwR9nOZeMBK1tJpYGE6Comwi+iLRe/7YPvMRNeO4qsppAR"
    "4zAGSa1S0AyBj5qM7YaF3qpbrVfMHQu4/YdfXHop/R6slIwlkZCFoGHX3unPKz0fVp1gcAtl5ZUHZKzT6UVFRGnNSptsbNHpSIyjeLbOnq78Gb0EuHMK+3"
    "t4rLSbOTjVIA8HXLiJo7Aq5aAUIrgtZjrl5V5wp0j1IU5oHr0EWLyEp0m4V5rrREM2PbJ4WP8EPRTNru0ozMJXa9KSR3aZVzqEUFy7tmpVyLSWjRzCSIW0"
    "1MV4HgMGpfMAU4pHBNUfJlJbtzGjM0snE4HIrjozckFJ1Tqq5gGrwR6Qc7Qh05y/JiWWiNWaA2cUSTOFsUIuzmbHhX5c2LkxYAroN6RJg2wqejEJDaWlGQ"
    "MPyLd2aCAPqCFDtCdgHttwta+I6AyzB8stp+Ije0cBxtyFS9JO1pBVNgOZzm7iRN89Q87N1AigVHqTf2BkfMHIvaHlHM1GtdaL0ZbCOjQEMml4MmVGtj9c"
    "1PYB3CzocJVFqorF4IK4xmcI6M6cLvgG/RGqtCDaRGqBcCpbXJ8vWhk3VxsXC0ktcrB2HI0nodKMakbBdEzsNrPMbJCBZb93M2JMhxGRzclvVo4unaWf0k"
    "qZDnOoNxVieiDZU8KpmZJ6JhBSKU0iT6LCpC8QV1nnn0zaoPiQVfNE9KR89LNSkIStkBC84kzGJl5TVHgLWyBjYDnkX7LxPtsTdGnjB19aYNvF4JlmqRDJ"
    "GMO5BLM+f8/3d17qvWBdlVf6G1YNW96mF8lID/eMFIImLEgDGIdhQMIkYIKujL2On0W3iqxmXW1xBId+/vnL3P2mtVzZpzjN8A5CdxPpr54n7C+57O40cX"
    "98BA1ys7cH+l+6NsZf6MKGU223UHnSbFkvAAcGHjrKiP7yIg0BbI1CueEnVz7eN439YJ7Dm4wBga7/fZ38BaDV2F1+NM/fQ+lo6P6lBvdBl/n6Q/iYeV3M"
    "yZX56fzuhOOGgqR+sqwqkpAc5z84nwtb/RSSr+pYzBPv3w//3Hf/83/9D98N/943/2d//2ryPq/NsFW04w/NiGPR/F956yYV4ZJZGfOBVKfT7x+Vw/t/c2"
    "jKeZzDlolw/iK5uPl7dLoov8VMKe8n3bz5PTQvzlx6MRf/aAY49xnlRR9XZymKX5LtvB83Ns6gzFRggPPfLPUB4aeakvCID5HgAEZuPyxWfRdL/N+dlesK"
    "TgknYZn759/t5mfXRes+BuX+RYYcPPrBb1Y+380lGCnljUOmf8+5Hj55ZMSOvMoEe7Ihx/WYRLeERl9pEerKIHi6T68Uu5EQwthdd8pmK0e+Qh00ZCJRip"
    "9yIFxWKeH7PvgtRItKpyP6885HZJvRXDYW4I1wDb5AUkO4qwK5yvBUdgeLP1PIXpCfUa7H8SOKQUAQqpAIHNWG8wupUEZ4t3Z/QghFKScnRRvAvfS7lojR"
    "MCnF/IsA/T+EeOGPF6ip4X/6XbMCZQP2lRmZbvSAaCelhq7lPTZ+mPmGgqazEehzTiTCGpFCchyYSGrsKYm1VyJZucrnGMYyXRRw7IdSIOuPIINNiRoDSB"
    "Y/Vvu1Y2MunOhyFqQjbLrxz9ZBmkrTHgUpyw7wTpnhg/zr9KiPSmmC+TA6gkIY7Vky1g5qDQn2MmY1vZYIFWrEGVx1gvCvcszUbK9MfAzUWQ60d9zHxYk1"
    "Vso43f1KWLq7+knowYAQRTJXlsmxROFaYVPSPNC2SJKXTyBCRrva/PnScShswC5AXXoJMDuEMHRe4rdql+e0mEg5IfzOP/rg1g/4N0cMmT6wRh9Jd8ifH2"
    "SGYEr2iIHci/c6GLJ6D+JBM4SwetJ3hoipYlASzsBn2cZ3M36PQ5026dFF0xGG1xdO/5oOYWd3MmKr5T/QeJXvjMEEiXhBA85f0hb2wFiwLFmcLO/oXA8G"
    "1vHNBVKxCWBgcpvAmsiHQ2CZ6XHX+R+a5Zy7qGqpnbZ1HDO13NKcyVXibnMCUhe5zDR78Cg5GlOz9k3MUAWE49irRsNWCgD8Xl6kjw1puH28WufWOdJpwr"
    "zDsghAPuiR390wnvtWMbvm4LMNXxRRMk05GDhVeZAww/r1hZlmaCVzn9Ed7Fb4hYcP4YCoKlczyPyUO/dNdYLSO3g7Y5kfi+ep6ZVoS3Kb/WRGWbgfOGre"
    "EOr9QZVf3u9YBCHmE/SA/Tm2/SEDDlYrbY1UDD6el68gKUDbDOO7HSxH24DPnb2vmw3VBU81bfX0i5lWSKYgLNixXUcJFhzPXHx6nFopTETw3ij9S+10Xf"
    "2sWfxeZsbSPcUUkUHRrTB4MfPrBlhG7/DnEqjx4l8zk8A/lz3CK/+8u/+e3f/oWL5X4C6ntJkvkXGAbyh7wPVJtb8Zpoc6htGw7OWYZVwXHIbe9GRdQWgT"
    "Zoe5I0dZ4RtDqPbaGcNJZ2VqB6juJl0G1wGoekeqOfXsngTRGEl+k9IMyCgN2Faf/gIQlbVcqGLXE0j94MyUNLSQRqmME2C3vcogeOrR7HCzrGngOzyVNR"
    "ZqI2gYP0xTZlwyj6pkhVTEvNUscAa8v5wcJknJdrI4hLyJ/i6JVeh5LswkM3GzPsxtRm5s0k3CvHGAUwMbOXS8f3M/nuy4LIgdlCUa72eC7Zzqswsym1js"
    "vsC8NRIypyhNzA2O1m2fO8jJWBZ5ARXo2xRb5CV/VZIjeimG4Us1EhlwM9VpT4WXV2MFiz/ILfdkXOmq1YR6UR7C9y8bfEDEJiHbHy26XGsRygKm6QY4q7"
    "rwu+2FUWqYW7NA9uz6+wZgqtFpvBPNFgQymKfJ/0pEkBX7TQRSgHa8k8MX0E7AzbH+toCJ0EYGwhANITxIsGdBXjfhjoTVG14DPxRGfXfO2aZH+BI+RpZw"
    "SEi1qWpcTWKrxienw70Vyct40A7dyMRBfas8d3jFOpTIxz7OHoDgnwkL1dVWm3Qe/1GXuqncHtzHaLGoln+M4+Jligd2gtqDhGmZZBobU6IGjKIyK6izpw"
    "KpjzHSH6Sj1b+s42L2M24/CXypizF/zm3/32N//03g5WP2LifUH4vOKIo4CYdTaotpuWPCPUkHn+/PRZ1kvmqW7KqU8R8uE1tk3P/ahcz8Z8rLE3orZ1Gu"
    "dgkK/Rd9L48GqaJzH1O+73z5xtDLCldigXmTdVlzpU8E0Oe8w28MJhfZJnYxqENonShDUwJDyrpzTsrh8R75mS9enlEUvVgxefZwaO7KDhNWChX01XhscQ"
    "yaw1HhVnwMeSPQcjBn1ItFRaznsFqBhcEuPoycUxy9HcscAVyxOlOZpWG+Y7rWW4yJHUMmx7CSclKs2Slidmk3Y1GCvm0/gqdbR901KYepKtInMPF2qRQy"
    "Jc97ONCmJaxTqskaNwKtDC0CGYcdj+0xisx/+/7V08jBRT6jgq6lwwItKvyxPeuEXYI1Xj4Is/LUwrUmZt9ep+Js+T5+bOmTLp5S3t3xmBhiMNrJGT1frq"
    "Y4vsd/fAkTuScVQ7azYypm3OqBxt2a2bJcoif984z3ldTaLCvBzkBet1ku9gtz4aBFb0CivdpxSf/mn02GOmnyUgszMyTMejrxwF7F/96f/7X3/mFavVeW"
    "wYbUbokRt6Ciou0t0Xxu82CgHTFbrrTKvPhDG50hV6qMJzyd+ILDmHhS22rPElu0hhFToui1ZEY5yznSZRIDlnBvx2eNwgLjl1LRqzSfQZWSQH+08awH90"
    "x0evwrEmD/WeRXrE+vTb9n0qjyX9Kxc3dxir+j3VAfZSpOiCf+iRV/ElPvVzEyuUBajE8LKZxFOrIt5NVlGDQhZN3JuKZe7yTNkGoq0p2FwCYFy1LwgL3C"
    "2ZUXdOaB/tGkD1EWKN7oRt8GglklYPFmflIvUCW0ZJyru0qjsZlOxVJSYC8XdqbPPguitWWUopxVWHDWBTEf0kHaC84bPmpnBxV3Ew1ItHUaom1AvJ2bL1"
    "9FPrA0cd6P123VConGU0Er4axGl+JBosOtlwfFCMNB83kcoScjsAUczVQcbjoUkHRxUa5JEZmTnrTtzkMugOlazBKrUU9wrK7olkOoqBwilPISemkRZC+1"
    "bbosttPBJk/3iXkSb+s8T89r//+2ugdCDFbQgIy4hZDTl2kPyBw3dHCFwC6QWij7UHP79uU+A3cuZZDunMRRGg85HqPRVV4JOdMRnVqDO7EmmawfPjZjcz"
    "VLlQn73CbZ5YjKLKyMzemnSPHPmVJ2FEG0J/Z20ONrHEgQJ3XctcqgnC4upml4NJiBV8h4YRowLKWmpFoetsCRb+xyZJDsv/wimDJgwFLdD2zCfa5P1ROu"
    "NyuHLn0T8zFQOzgSp8bPKlbQHI/+JvTMa1zxDyYGKScQVLYWcIOpkWourF1YBkAp4PdVwu7B4ypVPIQFzuzCe8QVB3FFzcL3XwP/8wszlkenIhJQbNoEKZ"
    "bv4c64tEl4Ck5ofyiI/3Qo4TUtJcCd2WZj34Yf8slmK0qb/a6pWT3uUhi4O1zFSn1TYo18d6RF9JbGaNMuShmNtmP26Vk+0ctHijneZPFde0EtKhlY97w0"
    "TDZrL/XXWQG4/DSr/n8hZM/QGX0iPxn09nrn46fJxrIf2zBAJEz75Xe+9K3lI+LPnBmD0dhO7Hz8RENIqkpsIBknLNvaYqkT0pMnbqQYkgl6qUBjb8l7f1"
    "SkQZS7wa7iZuiK/ckk26wcFt/9zC6rTuj1pOYmsiUagZgCtED1JmG+uojsHUMYxVc38eLUBvbrLdKP5ieJ2tW5pV+rjXRCxNRYMKbGGJOTWadX/nx5YgBV"
    "SXJYJYeYTG7s3p3Nkud8Q2up1vDenb1JRoczo3+0HdOp4KcZtxZzgo1m1gd5bi7rhNjakOuY5MMFoqHqRU4oOk74CMtmGatJcSur+f71v983qIqMKC5Uas"
    "EpKhKw72hf926t8uzTGSyQBFjZRv7mlBWRUU9Max8tAdo4lMmTQ6AJvEn80HYTpNAR4KNsbrY88D6vcxXZZ/zpG8cbOOJJf6rf1JjoZGnPZ21iT6zteuC8"
    "ZGuPr8mpY6lvgBHPT2CiMU/5I3Afc+HtGq5PeQPY8nknqyWnzkJlQkGuqWfattlCmao8wEPCVbzb/k/TEPlUebgnYUhGhChFevNVXvnw1U+7hadON3Cjsk"
    "FqarOdlcVlTtcyliL24aT9ASP+o3KLxLXfrU0IVzKSkx8O3RIWaiQj1f6X/649/9q/8WTam5NTQrsWXmGgDMpkGZMr6cvc43w0AYY/+x399R6aCLkqGlXA"
    "in2r76AkDVq57kXvXqYd5hKdLE8mXAQlImwdvVYv6IF6GGJKtnz1ysPWuF6YZqevLU06fYwx49Fp+ou3140xVC1g3XL5pkBlvMJgg/qVWFaXpE19NqT2pH"
    "C2hRmI8JPkkwpgsOUolQvaLvujh9qH7On5Ske82Ob4XE9pK079lDOlH0++E7dPicOZcu4PXjW+rMwf5Q8uaHA/SX2PchTTiZ2/UclE+zuin6YIoifVBrxs"
    "iWT41a1P7/5z/+/q/+2tqyv//n//m3f/knsbqMzWrtG4HZmV6Z0nPJC5pUQwpjUMRy0QgkOfazW3vYNcIOt7gjTqkgr+pLLxM4hkcc3sXPKU0luME9XzRS"
    "8rqMyPrHaWjM+PHfT08ny2Oyf5Jfmuwq3V9LA5XsRax75FOe8gd2cdia8ukvFsolCYkjdRKD9XZ4cO9oUgEODtOyMny6xePrYpckSW/zoxACw39Y2VQ253"
    "CKQs8dT8XZ/95KCMeRhyPDqvDYMDSSXMTv/f7P/va3/8N3SJ5H85bWYlRMMnYRuta5hbIlf7nT+KKYDbxaj87vkBu6o+mQSExqdMPNviwTn+s74/SevdWz"
    "p1OdD7T/0dHZzS70NoNY+CoUMIscBTMy+A5zg/mOBiZrUpSE3+IH3/Fnm2GuKZzjkZMNflXzKxD4ssiiQ2+yL8yo/ZHgaFjjmtXgZY7ZVL7uZykZuS3Vbd"
    "6IqZDiSO764mytedm7Sne57kyLTrQjrerNoWJyXiizOnvMV1dErGh3VxDYEt5TUSEKHy6aKIPIK8PE5GKNqlqeKK494+FpnxnBTAKhlnSdYZsScpQnPVFy"
    "tqPjM3QzKXFFOiTawJNoMm6QDcA/0ZTEdccR5gz1vQmyN2P29yA94MhvNfJ20islk0NowfD6pkhVLtqzq2+KfokaKz1CZiKnon2J0rGcXbkVthU7czYF/l"
    "AOgB6p8bVoZyBSe8btep7jIZcBcRmfH6kt4vh5nWPKgTXoi9bhinMeIA98kObOvdyAkSs4K6OZT0Pq3KXyDk3NENIqYG4IkMqt3JBBrQhMkNgfI+vB35Dk"
    "PHqOtDM2ZDxF/PlHO1hzi91ZFzYcxn0hzrXquKopBiE0bUyCh0XG6AFz9Vnyda9RvWSp5zKDMJL9XotNweaUHaczzYvigeeT38XmK+WNYnrBjTtLnP663Y"
    "7brgR2U+RTc0e7Ubyj7L1B1sgU0AJTMDuCKb18ahirHd1XH2m8dEbP1JFaSzbYWNZD4JBy6lXFi8PFq3cuU7bJ4ucUtG+jne2bjfWtvIHWdkX8vFgHm14Q"
    "MwlA2WUTrqcS6LIDmuTVKAGdsphFKgRk7iX83oWzEYZAEsYlra9EDClo2jqQcgHULb/Pvvu7ekRwG84xnrqV95e8CtNCVBtNkXcT9Vp0jSJ97KUnvcvusY"
    "7QdrVlcnWNPDzhaPSOJ3vjpC5jw1HHO/My1/Ohmz+wrmHl60f+vxeSM65rDzcXGg/S+phUNzRnB1tfX+J+Ktf6eMcqhISv7kJ1S+2ee+sN/HOisidQWehK"
    "yHw+ZC8VYSShGcVJRKkx9pym5kQmJWf1URV3SXryBaeTzm493zVrbiHsMCiy68Boonbj3mBBdeN2PChdSE5YXdBzpU+tYVcVS6w3Qdwo/BKxJDEni51QMG"
    "wFAu+UheQrsTuS+bI7Syw6s0eEL28u/pVV+yWZ7MAmvYAGV7ZLaOtgJ7u6qYyFSW4Bsc0Xj1UfI3hbcGqL8NOuZacZQZX8dRX3yhUCnxY31k782JnFiVGw"
    "+XHyyhUTTaAhW6sUZOux2Ce68rn5OWSK0WU1lu3naW7nNv6sD0Lq2jI8yFRxfGA9OecdvkBLNMxYqNfoeoLqSaxsT4kG/26n8eWdFPnzMnJ+spGZ+ivOD0"
    "+OZPnhuMAm/OZ5LkfGKpruLN10Q86tNKns8lf//d+uMn6WGOV2OAbuu1MDmY/SGGzUyUYqmbRDspwyH9J0BWH1m8S2/6py8jiTB5/U+Q0CbfmpkLg5o+lx"
    "tjL+8WdGmEl7QRjjsJ3q26HjP2cN1YT5D0hfuoIHz51rU6wqdLmFtZ1cHQnAD+xBw5BqdKM0cLosANMBhm5icTHOJ/tiyygKV0eKfXmfs1GroXfnFp2V+a"
    "t813TJCyu/i+JsKDZRFuI4nRXluYbnApzOZ5tyeNzwTYrHxgZaNNz8IbMhWIQCGOnwheFPDzYBdgxeZeM/fp6utsF1ejyBrBiP32hGBjSOtuO64ss9hKYD"
    "eCIoBTPxyi5exfSsoOekM3/icvYqL6/zQACjJjVZXnEi+5mDMy7qsAdxYUE27xrhxZeUh92tJCyDMoj4iBRkwH8XMfas9Xz1O3TgrJWpi14iMwyPXJxNvW"
    "7xsYOXrW2avjXrPo3UUqM/tFDVfdcU4uefnaj03ojUf7ObJBECnYKZJb/+UNnBM/RzPyrtSp4sFtp+TzCunVSVTBajc4twabV6tJFf2heO6l8/OPmZvBkc"
    "hiRwYGVJQY1A1RQ+knkXUSjNwojx3DmbcqFXK4UKXxfNgxeoMsehXSAxQaDQT7YGEJkxzAgcBp5Pz5bbYwNA8VX77gcsS7g2cKBOYqeRF10v0VeP3nlVi4"
    "QHk6l3QMpAUgtDMpGEY+SLz4sRPik5xQkVwgqQG2WI12C1Nh7hmZpvkhyCv6W0NCbISrQvPTdhJ5/oQMudFdYt8zZGZD2xqFRJMU1clw9jIRfKP/gZmKug"
    "fD5+3ZCuOBdUhKhPH1OVVRPwA1dSHX5l6VSfXYIywCe0fziepCegFKS28B+kwvxuLFCXC/VzmyhzuPG5EtWvPwO779McFg3f9Oiwt61r+/WhDhYaBipVdm"
    "twnwUkBHBveFmTqbYwNTQc0en9azm/H9m6anhQE/zz6TIqQoOacIq7mfo/n+HMEb8zlUoyJFSm5jQkqcWjGRboeU+goMDlh2pHRrOlytHkkbq9DCR2cI6F"
    "BY8r9O5R7sSwLDhuC5jBaijcOnVTncxiveU6ry4OWnAXG+vi56HLjL+co3jfBj91IcPZ85W+tX/7KXk+tiplNP/uLzFDnpFwO8bHHqfkGpJKoujy938K7p"
    "KrujOKbvdp5rMJI1s978geNzRfiMHsgYjILQMPvVYLO8vxBvsqaAMxTZncRisPEkr0yna3ItEseJYgjM+//xjhkSiCSwJbcFpRH3kQpJ3iyIqB4MhNquxO"
    "sCWInmzGXVkiWw26wca7K4t3UkkcZjbMS3vt+R71GkZ29WGJhRqDv1BY8uQ852nHY5ZITyMh/y73sH4e0D3333GFb+StIIiYcGGZN5IuUkJ8g598Uxqs93"
    "z7RevpAtW24OSs7fArRSxUQ06kDZOoyMfjqYdsHx92zBlddi2SvTP2pgdTwSzp+2DTQFW2zlBKIRWK1evtWTG3cqBfeFEfq7BkjaLiWC2/qZfPT1ddrlDU"
    "u3rcg6KCz6d9Ikh/PxXbqQI7zySvaGn6eGOceUvvTwuQf7rAep/X9pN4sAkn18ng3IJgU/MfHYtjXzqqLGaN417SPzpG5UEzeFRXZ+cMO/MxlM5xWGbUIE"
    "m5BmZONkRhOqedA7PDnyrmY7nhU4N7W5RuM7TcXyuKOU4paBDSU/CM4vohBTo0Y9VgUhwee085cfpY+KYXAr0zQ/mMOfUd2+moWCj7GVfiX4MyZDqvOlv4"
    "FcA7DIVQejlUpAarwadQGo6uq9DOPLoHv+G7aL+fg0vUpX0j8aPKYNG9EY2gUFxzZY0GskwgYnPzNi+U5PGPaSqDm8UsXhl8IKb8fdJsrpycBNR4x1OriE"
    "36FIvlWlNqUFSaSi5Kj1MdOcYS1w9IgIxohMENgOfgfIVaeHItImWTe3fJEtfUoy9CKTFyQcydRwWImtX5kcethiACk4mhm9ImlCyyWtK4DF9m1gbXOVPA"
    "DAPk8+S/gj3axdqmCGU3JW5lw64zA1GWsXN5kX+Q8Z8weEGRP5DXlXkAStpp+5OuLCTsxtGXSTyPdPvczqOjS8DJ6bJ4dD6YK4jIrrNAlQvg46UlPVvNBQ"
    "VYuTotcU7sTzUvffnpZ4yx0LOfRWdNUDX6JPXUNDSLemzgLXr8n776zA+tkIUz81aC9PkDFzXJw3lNgCyhihaoOikMnDzD6XR6nqDR8GMWLboPlubnGhqT"
    "qt7T5B/VLTFNnGpUUlPYZD/q6CSqo7T4aIY+VIIpnll5gxKX41lViwCN3fj6g1PTH7J7GuPSGynUmbLLJZdjSibmn9p/mIjcFPSoZZJVk3pcH5riKdiLjT"
    "a7kzL45jC4OHi8iL2gW6ERDLI97CwJi2DPie4FdSPUQUxaFatokAJyvF26aOTEcPlPbkfocZ1apauO22EiPX80AsGL7ofsiMACC8UgugxqBC0aSbYjExOH"
    "egBFrf2EezRjQNAoh5k6piv7NJEh28QrWDY8MSEOwN2lqWDMa2St4z61Hlw4SaUHeRtdR+vCJVE342TP52OcYqbEurIRmkMFumOp92BuqLzNBlo5ykoltC"
    "+GLLwE4WYorxAPSa88BMGdYpbgr68dWLzn2vSz6xTpiJu85jnUz75UahQmz/FlfGIsoSBFvDH8W+kMGhm2ndTs4A31/QHdfG1dzJ72ddx5wFH4xXnO5zi1"
    "DqEEl2rN8+IQKZ/Sj2JvepXo3PFime8yfaqDto6j4AKhgAizdilzaUq4CoXrk8Tk4LT2K88hKEBDg7ysCkon263D3qf8Lq4N7jy+OnHu6SVoeD6mnuVsmk"
    "OYrvEZoyHsRYJhb3CNaBQpZTdKHbGVkX1UNsGE1QZp3/6865h7UolsQKQz8sfPPKsmnznoIcdqlKvXeQV6J1a0Ym4mpzJcJHhQVIulcB82LZ0gjii89hQf"
    "6fIj7c+Ew9Agq7eHLfvnxZM8OOaKIh2TmM/yXyFI+H1XqQR9aHo1Ru2nIE42Pl8bibMLJqsnS70rh9ROJcab8Vg5vHBNdzSNK84MQGkKTVvMuCA+WfsPO0"
    "eV7BKI6vOMae0HaOvPjy6dmLG8KEgRqHsEyOoIeh7KrV2ej9kOHi6OPWIre+0o9gt3t6jmeXEkXeN+tstMveHv/8mfWKD6+7/4l3/3H/6rBappN7B2buNg"
    "ACE7xDDYrg1pOXydD6z/AyOJwhJWHGrMlftNS8eSQzqLmoZjlEKhUg/KWmYBXxS8QVdlJtWgYkB9BL8FhOUzyVmBWXnlpB0cob6UNOYpYBMNS4yqzZEpeP"
    "YtpPNGHC+Sz39+4BwBj96iU5kk60gRPujUD0yeLmgqTzryihTgncUc86JBYpGpSp+Ds/xzjizN6V96ertqe5zR6KI+kZC50wSfqD1g4USvyqvMXgHTiSXg"
    "es5DmMaFKMwwDqYipHBLgyS5qnAo6Qp4RGAUS1ia5Jb+/ikqXlPgM4OuT2Ux4KWjjkv+MhRV8HtqiFLAw5/U9+nECHWpvE5M0UmyE2YHoglebROiuC2L1R"
    "xdO1nCY2rvyZ5aIpGDAQSrwIss6YTKFnJksDa2o+hI2o7A/BzVq+JkG/+4/qiwQGEPAvXbdGgsODaV5m9LWTMfDbTl6moIOZDZVlf8AGYAmSGS0WtQs2BK"
    "3p2VDisEQjUSLUk23dRlJULNPQXp1OUazQRRpGFJlfwzjcaBIvdWZxQwA1lg+dFtUjBHxkTr4fRlH3zoLSZUhlTPbuysduwEZ2zSiT5lxb1mrjBdoVPxYC"
    "mH5IUF8AX0/T224ANcekH+f4UOyaiFFN4+eU49TlbSHxMP7QVfGkzTBzrRKj0m50Y5V6FzYZq/5nksnRJy5I7GgKhHQ2z/N6FvSuTEl2NGemEBwv1k+Emy"
    "KXCgr7NPQqQUUcu7658SM2Nseg1KFTxojQioyaPnuZmQftBoHezWZouw5jnxdyke+S0UzPpTMROCWNSkrMSp5zkrTEzFTuV8SpV6/eb4eQzTh5rr43DkPV"
    "ai3//Fn99W7pm/7SXrmagU5pcrRJSpw/t7bFvF8t59s5h9OG2NPg2la7yEqreQYNAAiS8UW0pYxIp3Ug6nxXC2MI+G+ioaaIMUmu3PSOjWOOK92o3TxWVA"
    "rb5g0PqBp/c0G5Ojyf64KTcjWDWyXFiCPUJdUqz/wp3YfhGT2DqSSe7LgYFVqZIdru7bP83L7FKd8ydZqyFh1kvTfDIiB8YFBStUChB7qAkn70ZGm3vuVW"
    "2+DXBYZjGzuPRQwU2xSBP8CQkjS9uKNghHrLRzqJ5sI+oErN0tUyVSuGUuS5yiqQSJU3J7sqtnZ5F+IsSO3SKODxv7PySgQNQMc+vLHIaBqh4gqqFL73Bo"
    "7gjFYzv0qOgeBrGHtp5yKBFWbi5X+6+tS6yN4JLCFlOifhnumvRfpz7zUV9HaQMaaJWrS5AjJc7irSALAJ007MW69sWiyDzmAuD/SgqiynBmgI4deuwmnS"
    "h8yD95kAa0s7VqoMeRHT2ZLmKy3zIaqGCdVjlKG90ab2I8DQSqOQDO+leNJq4B79vHj9d4A2Fugp547ezG7QpD5992wbUUkZbh9ZziYtWzTcyzu/TzuyvM"
    "MAUuZGK+9mi9tG97fZ4mPeKRTO/V+q/+/KaRlTMo/DksKxmNna6ukOHS1rEG12p/yqRhPDPuqhH0OBBOv9uRtZsK4jYm8WoqluQSLOqOz4dkHoY7E5JhnJ"
    "OmEIXdtKzsoVeE/eLCnXzkt0TcZkadcNGGGuAvbCUOmaoXuNN8unN6fHiwq8o2IDgpP8q72gX463TSrOss/jkcjRMpxS0jOjtN1VNHd9aVtSDOCPogWRs1"
    "O6yU3mthRYWVFR3yHmsd2c0oG4n/epRgWh6Rgz5xXpUmqLygXO9Gbb89xtUWE+WvM0jp4dpZmLgIaabcG/736Fg/lGtrDjSpkrb6NSm0h6OfuDRdq788yV"
    "VrKXpKDI0FhmXw5LjUn2I3nXwHwjPOVcXd34/gL48s1Zb6MY2vlwMM6MuzlKaQihhcCJb0Qe2ByYzG68vISv7GCe2jHPIL6s2PPINAIpRej5y2VE8XbhRE"
    "2bngfLlAflEsZ5bpiu855vlN/ZOcvFIXqo/UOGonuAmyGmbnJlMhQvkydWC6oF8Yfyx99r2qlFmiK3g2Ln6eLbb6eXU+JKe8Sg1lXqRLxuW7UCIL8IHVBS"
    "plHqRDWYgfisRQvXzIB1tsUG3yiG937J+tX5L6z2GjbuNjOlIFwjxtvHISjF+NDJu/knUOt/Us5Z8q6Y8f5JTNNRthSIj2WeT5RaxNSap1ENh9tpiiD7sg"
    "mOjlaQ7E2xqF82r98KPfegIsyOECmFR4i13j+0/uT/QWK3/NdqLVmtclcRcBfeoert/RZtRKQcwrN5ouw3bE1drzkyNPcPlVXPRRFHXWvcT0cyisxp2RwK"
    "7PhivYwyChRBL+aXsccH7xy2QB3EDrl/ediXcClGu8LAcbcl7s+FHqZNTDxjP9aVrqRmoNT3SluRZvd562UluW5Oe6oVWBT7ecvuDXBEyvKl9aUYRZb3/W"
    "0nIpMRVv/WjkLdMGjX1OE6vxa3wWKFdCcaKyirhIki0fNBqonJk6rimUaZpVbMwPRQ7LLI2EkIclJboupjAKS6gyxh6c2kizBoCM+kNkBI+HOIGKJKNeJv"
    "Sf2EeEP+Yyhc/VHAnxc0ucO2qJdyTz6+BNsbsttX0sBDubfcW10057+vkHqYShXhmiP7fjnlP83ADp5vJ2IMR//1/+ze/+8jeu0nI7ETcjMWkWi3R5TEZB"
    "obGsnpP72ep3u19LrsfztqO85W08Cz4+1Q4X3a8O0OZeIi0af3TCpTqf+0CJcs4V4/H07qFctzpqEMNW+B5HJbVSDKrYB+eTsbX4mzppeUFzopH6mzi4DH"
    "TkQLt16DULekSwJMeHWr/+Zue68ED0hY6rXMsviTXVsZRJ7nwkxy5ZKicdgNkmzFdQgo4KGXPxE0UwhAdB2boeWUSFLEoOfqmkKtJS1tV3Ks7JSYYtsHUw"
    "fMKrzIMcMRyy8JEeXcYgfopbgWD7u1kbn63lVFG8HjKdO+ci1yx2Sotljvm5dazlijM3eiALcob5w/dE1iDbxNgFWAzK/vxB+F6ZXJPF09DMO6UoE65ypE"
    "Urg67yontjGFHLtafbuKh2UidG2+xRwQMo6/iCVOPeRpfCJjtKY958nhRr/XQkc+IK2nDsv7Q2n2kbrKco8X41DF1Xg7qEd6k9btloUeBRuF8G5yQbbQ0v"
    "i2FSwcnM9ErdLbni2rgbd2UqUblTnpplyr43KmeSWZKD+AtsF0nRcmu0mKyY7X7PuMa9wgQaptSf8LAkq96plsi64yc9X24+6r9+mh6fXx4j+0Zyw5RIDd"
    "PwrmOFJ7hTyxEs4ud8MNwvw+nsHPduGeHCl9v46NdLLawFh10L63GaV9SqwF2qj4r3+utbw5jpsXfvu9Iuc3jgbGzUWHZaRVYpZ0vo1/+iW6+M0dTNSqk4"
    "qRfUfMmNesyu2SMA6sIXlTgfz2dIsMlsrzFvJ/w+XSE/VYUKgbhpuItKYqkeRlxA1tfHWbZPTpExd87FZ0v+m9/89k//dTROtm+ytFaXapV2kezTZ8fQtF"
    "UKw99dM3Bkcr6tVtmJb5Tqpx5BK8rOZCooph9VCCZMBBdrITowzppWlpJUDwDqxTDmgLtOPNXPhT5qx44JAfu4523AMAeBVWf0iVEakla1o/3csIr/IuEU"
    "A+vzATPlUEg8quyTdvTZJ63Y2fAeZ1VLSXeu+P/8v7/9R//iIs/lWc8Q6vhgumalbDVklDHnb+hMTW3ugU7jorPI2zXO8XnumX4eZaGOOdVzDdgx0rQxEm"
    "YiiFzE0CPk+qgXDJa8m6MeFTaAqeqKQeGIkn46tZmMvOXZ1/myhUPYeLPROxWGiFyJIKNPbRXQj2FNR5Pfgg3ON/KngPDyMJOEZhRuV9zXJixgp5FehLlH"
    "PSmfasxSp3PaHSAS2WPD5/iXi5pkDDKuSinZdGLk/uQLE86vWGpG/OFeevq96vNZ909QRbR7OgwvRaMtVBzbqbzNER/r7XAscoKQeI2Z/kH6p5Jb07qczx"
    "Kj7Gp/41EGZ9wqeZJ096oq02XKetGHIUnm53fswWhi3EB6DAY7F7zdb5SKdqhTelhrdEJ/Z+pFOOfpRNbJG3vIHJrrE31x7GZodSY1PKeZeSlOdEAi2K+x"
    "cPdRYwQeL/0yjHOZv2Rjs/e9XKvAVJnHlRUTB+TqhysLzQyaEU6ALN2t/79OyZeR2b7KQvvpC3kfLYmiLCf75zlpgDSUVjqcL9GPlFkAk3C5aVkRFj2ODV"
    "fLvCt+f2Mnle2wUx2fk9EpP1/fvmnzmq7zqkbQVcjyzvhQGm222e3nR5q0QyWGcF1PcJXa9ejP+yNCTXPh17g/vPkziUkZPEkCaoPqSTI/30emeOgIE8/y"
    "uCxcnEyYhCOBw3/gq5bF6NhDPhIORcMiApLDtEzx+Hed46HwW1f4S+MQklqI88c3QCg1Vpze8yp6CRlYqIlFr3vhZv0qXJkZG+Z4cYSYuNeBkH6NbwUC01"
    "Cj0CabzHQn3Ume/GWMFbNNKEdsj7RifHw8XoEc9KFtjljO8kjA4II1MRAGS2e96IfNktzEWCFzQEh8E2J8KJ2nR/Or3IJTyi8Kg+ybxDdDmDaZacJ8UGJv"
    "rFcWAb9Kh7lIML+oxcl8QqexpRk20WUD6ycYSoksA+dmRSjufVCkBW5dQUnL+NbpwJEkZG2XuTxgTF3Obb4+HTDzZuGWRFz+nN9A5jhDC5CnEI4ZXoak5j"
    "g0xclAhkRZrst+jnQ+sj4+XYYWmYmx0hXNN4sPHJ/si9LNZI67L9xFF/gHsY4cxaDeg/dUR5/L6bibxnluMazDzlooBBYnYIuLgflQPx9gziM2zI+CdbsY"
    "NRs8v3fNxZ69xg2G7s4IIykod4Sg2KDUn/WWzqn51OfiQOzE959XT+/1aRqdSaB84M9ps6V07hGtCELNBBdsjUV/I7F+Fuk5r0zm/gSOVuzuxn4HNRFsvN"
    "OZ9JE1z7xNaiZuBbCiyp2IYzpNKveTlOV5PhewjiHFI4UDQ+3oT8Dq78y1Ug2F9rZ40n97TmKfLGqYZ2fXJ8eTKvWB5vLtmt3j6CcH99YK/ryB3GtByYCo"
    "g6L1uf/VzO7WJWWcjohROA9j6jRLKAeysoGdLq0j2j7ZbevM6NrtNl/7jWZheFnmIy337laorbnmhdcq/A4HaQfYunUjfNufu/vG1Ls2nnRmqOo/OYFcXR"
    "ePYio548hYlw1inzxnJqToexgYvVizYML0hAm6XfjpLqEQhhTioGxRddp+keH+wTBEfU82UmmGzlxZoFvdv390i/S5fIeSXUrvIpfIY3ZdE1453JrZ0dGe"
    "u+eQsHwXvY8rOhe9JDoDfqRBM3kuJk5yrh2qp7l7PHqWno4ir6h5mk60xdkpqzmlQzwQdkxW7IXIp5e3ZRtlt6/YCZgNsJ1i3gJjbn9FAgzdh+g/yqixmV"
    "BpQhFaH6nex+WFSbMu5fkR6En5wBAOxFlt+eZjR+dkWIL3FmfF8ySbZeHHyPlRovqKWc4Ups7uzkotauchYTwEiTY6XZLGY81ydQXbb6FL3swM6hF54JGb"
    "qTE0utrDFA7bFEGROd8dQZ0rskyUb42mzivA3UA8yPtL6aWIFIywdCX7Q6Rwtxj6Eil8YNIt/bEo5kYQsSblRSGMNIratSD8N7womwKScw+q3NR40d1/Hu"
    "WPRVaKd6bbbifTV/NBncEoe/yNHHDmqrWHVl5e11KDps2zcr/yI18CnUP1UGWzzpFZao66bPPFuqqmcaSQlGTvD363ubvdiW8zS6zF9Zwt7En6eiV3Csgr"
    "yOFZ8KOXpMD2ivpsPU6hKuI3J+G6pXrOILG9TGD6DI/YKL9zWYcsXSeAbMroevFru20gLeru4n5QgbCfnqjQx2UdXJ0pkh76hPXoNN+m2YddLtgH63kynE"
    "158oGJON8IxXrHLyMdBlEVwP98hxyQPDRNZ2WtiPqVCjIf7Hw7p8LMSjPxW0wKJOlOfUMUcn1kgO13SloKJlo6J8GChOCpQDAiRrPqd7ejJzt1l5Akaw+E"
    "SC+ny/qJFyyUxRDDTA7yCa4HoUmQWEJaGGCFL7I/ddB/17W9vZm968giKcrm/IOJfLKN7urFpczoj01I/TbsGI6JckdY1fvdE8QmmT+Yt0rjG4sZhR1Dd9"
    "F6vyf8sJ8s9U7HgEVcUSin/PgYBPDRvT2563k5w78+6KCUx7RIKppbJR0ZRipdmoes8ImnXmEmG02Z+mkqMj2nyHmbdYNi2I5ZRgxSfUiSzP9hrP17sTbf"
    "7LT516xUrXfd0gwXyVVXvOs4c72noiiCbxSy6fkEv+qS4KELM422dCqID4nBgktfJI6maB0Y482ZYGYy8/AzzaZch/5quvH2Uu7cihYTwXjY+ksRBKsouu"
    "lbnbO29My4SFYVsk9tgsUb4lxTqO85EhcjHBl4U+YLwvdp04hO3GkrURZI31X38yOHRQ7KhzAsDVmlRf8Fn4SFUpFVO3gXRVTQwlaZlC+wqJwlmKTsxamV"
    "gC2MPFTUeQCyleTNegCcI4TPf5b7BJi/PEk7AoU+ObotTlo4uyybZwzH5EGtPjRstycEEMS0FBIn56GAjWNShPYdkXoDDPrz8ncGUE1uoPKxW5lEQliOB8"
    "C4XXfU9ws0sEiAceW3Dq5c+SlXOlUJKSiFkzUy5ME4SBxuDedk64c6vHGvcvkQqtQ5/S6adiYHaGXB8GFrSDwHLCqi9cibHj7orzxfHox9i2lzlYzkl24C"
    "LeTisU8emsdD2K/6s0tfFHh7WCpxCqs9U7jwjmsFyN+NrJwX52aolH15oyhaNY5Vt00VXrvJaUIdHhZE3mv3/2aStEOdGvq5jU3SjiMEpzoMDdadyiNH8Z"
    "YdsoJxZd+ZvYk9tlthE3niJYw2l3Xn/POs44vRB4GyJHIfvzJwxhq1czD/MrJHlrMRUP33SrAOAqLqcjZk7pi7V3UdereY4AlIIXgGq6DGM0uSoaTQQVMk"
    "4v4g353MOLHEIHFiXnB80zOGZcARpYl+Zib5ZLnQk8Kv2bup2JKO608gqczPxKzO/BFjsXRrW6tjAcWMBI/O3kMxCgv3/mTB3uifSThYHYVoFR8nNzssx2"
    "OdjXc3buK1PfTM5tOaOoXrolQzpXNQr6XSywWRMRP32kmvaYUjVp7Mm49ja59Rc0nWMb7CsPgs4yxBuX9g3GMZtlm4Obekxh212VUnC7ws+naVLqIzCSFh"
    "cqFt5fUCIw+YgZspgGI7luYf/NEf/X+poXG8"
)

# 市区町村の表示名（正式名 → 気象庁の地震情報での表記）。東京23区=東京○○区、政令市の区=横浜○○区、
# 同名の市町村がある場合=宮城美里町 など。正式名と同じものは含まない。
MUNI_DISPLAY_B64 = (
    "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"
    "hO8MnPA3/gOzcQkl"
)

MUNI_DATA_B64 = (
    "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"
    "D9rg9TY="
)


if __name__ == "__main__":
    app = QApplication(sys.argv)
    win = EewDisplay()
    win.show()
    if "--test" in sys.argv:
        QTimer.singleShot(2000, win.test_look)
    sys.exit(app.exec())
