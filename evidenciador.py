# evidenciador.py
# Build según tu versión “que andaba mejor”, con:
# - PRESETS INMUTABLES (Modal/Tabla/Rápido no escriben JSON). Sólo “Estándar (default)” se guarda al presionar el botón.
# - Cooldown tras terminar scroll + validación de marco/ventana a ≥200x200 para evitar “tiras” y segundas corridas que no arrancan.
# - Se conserva: F9 manual, F8 scroll (JSON), PDF con título = Acción, barra 1200x30, tema oscuro de alto contraste, Avanzado + Ayuda.

from __future__ import annotations
from pathlib import Path
import os, re, sys, time, threading, queue, ctypes, json, datetime
from typing import Optional, Tuple, List, Dict

# Captura escritorio
import mss
from PIL import Image, ImageDraw, ImageChops

# Hooks
from pynput import mouse
from pynput.mouse import Controller as MouseController
import keyboard

# GUI
import tkinter as tk
from tkinter import ttk, messagebox

# PDF
from reportlab.lib.pagesizes import A4, landscape
from reportlab.pdfgen import canvas
from reportlab.lib.utils import ImageReader
from reportlab.lib.colors import gray, black

# =============== CONFIG ===============
ID_WIDTH = 4
ANTI_REBOTE = 0.05
SCREENS_FOLDER = "screenshots"
HIDE_DELAY_S = 0.0          # ocultar barra: sólo Manual y Scroll

# Auto-scroll (F8) – defaults robustos (ajustables en Avanzado)
SC_AUTO_WHEEL_TICKS_DEFAULT = -6      # negativo = abajo
SC_AUTO_STEP_WAIT_S_DEFAULT = 0.22    # espera entre cortes
SC_AUTO_MAX_STEPS_DEFAULT   = 300     # tope alto; cortas con F8
SC_AUTO_OVERLAP_PX_DEFAULT  = 64
SC_AUTO_DIFF_RMS_MIN_DEFAULT= 1.0     # <1 ⇒ duplicado

# Cooldown tras finalizar scroll (evitar arrancar “pegado”)
SC_AFTER_FINISH_COOLDOWN_S = 0.18

# Región mínima aceptable (evitar títulos/bordes)
MIN_REGION_W = 200
MIN_REGION_H = 200

# Barra ultra-delgada (tu config)
DEFAULT_BAR_W = 1200
DEFAULT_BAR_H = 30
STATE_FILE = Path("evidenciador_state.json")
# ======================================

WIN_FORBIDDEN = r'<>:"/\\|?*'

def _slug(texto: str) -> str:
    if not texto: return ""
    s = re.sub(r"\s+", "_", texto.strip())
    return re.sub(r"[^\w\-_.]", "", s, flags=re.UNICODE)[:80]

def _natural_key(p: Path):
    return [int(s) if s.isdigit() else s.lower() for s in re.split(r'(\d+)', p.name)]

def _limpiar_nombre_carpeta(nombre: str) -> str:
    if not nombre: return "sesion"
    s = nombre.strip()
    for ch in WIN_FORBIDDEN: s = s.replace(ch, " ")
    return re.sub(r"\s+", " ", s) or "sesion"

def _crear_carpeta_sesion(texto: str, base=SCREENS_FOLDER) -> Path:
    base_path = Path(base); base_path.mkdir(exist_ok=True)
    nombre = _limpiar_nombre_carpeta(texto)
    carpeta = base_path / nombre
    if not carpeta.exists():
        carpeta.mkdir(parents=True, exist_ok=True); return carpeta
    i = 2
    while True:
        c = base_path / f"{nombre} ({i})"
        if not c.exists():
            c.mkdir(parents=True, exist_ok=True); return c
        i += 1

# -------- Win32 helpers --------
user32 = ctypes.windll.user32
class RECT(ctypes.Structure):
    _fields_ = [("left", ctypes.c_long), ("top", ctypes.c_long),
                ("right", ctypes.c_long), ("bottom", ctypes.c_long)]
class POINT(ctypes.Structure):
    _fields_ = [("x", ctypes.c_long), ("y", ctypes.c_long)]

def _get_cursor_pos_screen() -> Tuple[int, int]:
    p = POINT(); user32.GetCursorPos(ctypes.byref(p))
    return (p.x, p.y)

def _get_foreground_rect() -> Optional[Tuple[int,int,int,int]]:
    try:
        hwnd = user32.GetForegroundWindow()
        rc = RECT()
        if hwnd and user32.GetWindowRect(hwnd, ctypes.byref(rc)):
            x, y = rc.left, rc.top
            w, h = rc.right - rc.left, rc.bottom - rc.top
            if w > 0 and h > 0: return (x, y, w, h)
    except Exception:
        pass
    return None

# -------- Captura escritorio --------
def _grab_virtual_screen() -> Tuple[Image.Image, dict]:
    with mss.mss() as sct:
        mon = sct.monitors[0]
        raw = sct.grab(mon)
        im = Image.frombytes("RGB", (raw.width, raw.height), raw.rgb)
        return im, {"left": mon["left"], "top": mon["top"], "width": mon["width"], "height": mon["height"]}

def _crop_region_from_virtual(im: Image.Image, bbox: dict, region: Tuple[int,int,int,int]) -> Image.Image:
    x, y, w, h = region
    rx = x - bbox["left"]; ry = y - bbox["top"]
    return im.crop((rx, ry, rx + w, ry + h))

def _draw_click_marker_on_image(im: Image.Image, x_screen: int, y_screen: int, bbox: dict):
    try:
        rx = x_screen - bbox["left"]; ry = y_screen - bbox["top"]
        draw = ImageDraw.Draw(im, "RGBA")
        r_outer, r_inner, r_dot = 24, 12, 4
        draw.ellipse((rx - r_outer, ry - r_outer, rx + r_outer, ry + r_outer), outline=(255, 0, 0, 180), width=4)
        draw.ellipse((rx - r_inner, ry - r_inner, rx + r_inner, ry + r_inner), outline=(255, 0, 0, 220), width=3)
        draw.ellipse((rx - r_dot, ry - r_dot, rx + r_dot, ry + r_dot), fill=(255, 0, 0, 255))
    except Exception:
        pass

def _rms_diff(a: Image.Image, b: Image.Image) -> float:
    if a.size != b.size: b = b.resize(a.size)
    if a.mode != "RGB": a = a.convert("RGB")
    if b.mode != "RGB": b = b.convert("RGB")
    diff = ImageChops.difference(a, b)
    if diff.getbbox() is None:
        return 0.0
    h = diff.convert("L").histogram()
    sq = sum(i*i*h[i] for i in range(256))
    n = a.size[0] * a.size[1]
    return (sq / float(n)) ** 0.5

# -------- PDF --------
def _build_pdf(session_folder: Path,
               title_map: Dict[str, str],
               method_map: Dict[str, str],
               marker_on: bool,
               pdf_title: str) -> Optional[Path]:
    imgs = sorted(session_folder.glob("*.png"), key=_natural_key)
    if not imgs:
        print("ℹ️ No hay PNGs para el PDF."); return None
    pdf_path = session_folder / f"{session_folder.name}.pdf"
    pw, ph = landscape(A4)
    c = canvas.Canvas(str(pdf_path), pagesize=landscape(A4))
    # Metadato de título
    try:
        c.setTitle(pdf_title or session_folder.name)
    except Exception:
        pass
    note_circle = f"Círculo de clic: {'ACTIVADO' if marker_on else 'DESACTIVADO'}"

    for img in imgs:
        title_text = (title_map.get(img.name, "") or "").strip()
        method_text = method_map.get(img.name, "Automática por clic")
        if method_text.lower().startswith("scroll"):
            method_text = "Scroll"

        if title_text:
            c.setFont("Helvetica-Bold", 11); c.setFillColor(black)
            c.drawString(12, ph - 18, title_text)

        try:
            with Image.open(img) as pil:
                iw, ih = pil.size
        except Exception:
            iw = ih = None

        if iw and ih:
            scale = min((pw-24)/iw, (ph-40)/ih)
            w = iw*scale; h = ih*scale
            x = (pw - w) / 2; y = (ph - h) / 2
            if title_text: y -= 10
            c.drawImage(ImageReader(str(img)), x, y, width=w, height=h, preserveAspectRatio=True, mask='auto')
        else:
            c.drawImage(ImageReader(str(img)), 12, 24, width=pw-24, height=ph-40, preserveAspectRatio=True, mask='auto')

        c.setFillColor(gray); c.setFont("Helvetica", 9)
        c.drawString(12, 12, f"Archivo: {img.name} · Método: {method_text} · {note_circle}")
        c.showPage()

    c.save()
    print(f"📄 PDF generado: {pdf_path}")
    return pdf_path

# -------- PRESETS (de fábrica) --------
_PRESET_FACTORY = {
    "default":  {"dt": 0.22, "ticks": -6, "overlap": 64, "rms": 1.0, "max": 300},
    "modal":    {"dt": 0.25, "ticks": -6, "overlap": 96, "rms": 1.2, "max": 300},
    "tabla":    {"dt": 0.20, "ticks": -4, "overlap": 96, "rms": 1.2, "max": 300},
    "rapido":   {"dt": 0.15, "ticks": -8, "overlap": 64, "rms": 1.0, "max": 300},
}

# -------- Snapper --------
class Snapper:
    def __init__(self, carpeta: Path):
        self.carpeta = Path(carpeta); self.carpeta.mkdir(parents=True, exist_ok=True)
        self.n = 0
        self.lock = threading.Lock()
        self.ultima_ruta: Optional[Path] = None

    def _next_path(self, method_prefix: str) -> Path:
        # method_prefix ∈ {"click","manual","scroll"}
        self.n += 1
        ts = time.strftime("%Y%m%d_%H%M%S")
        nombre = f"{self.n:0{ID_WIDTH}d}_{method_prefix}_{ts}"
        return self.carpeta / f"{nombre}.png"

    def save(self, im: Image.Image, method_prefix: str) -> Path:
        with self.lock:
            ruta = self._next_path(method_prefix)
        try:
            im.save(ruta)
            print(f"📸 {ruta}")
            self.ultima_ruta = ruta
        except Exception as e:
            print(f"⚠️ No se pudo guardar el pantallazo: {e}")
        return ruta

# -------- App --------
class EvidenciadorApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.withdraw()

        # Estado global
        self.paused = True
        self.marker_on = True
        self.dark_ui = True
        self.capturing_lock = threading.Lock()
        self.last_evt: Optional[str] = None
        self.last_evt_ts: float = 0.0

        # Región p1/p2 (para auto-scroll)
        self.region_p1: Optional[Tuple[int,int]] = None
        self.region_p2: Optional[Tuple[int,int]] = None

        # Parámetros de Scroll (persistentes – representan el DEFAULT actual)
        self.sc_step_wait = SC_AUTO_STEP_WAIT_S_DEFAULT
        self.sc_ticks     = SC_AUTO_WHEEL_TICKS_DEFAULT
        self.sc_overlap_px= SC_AUTO_OVERLAP_PX_DEFAULT
        self.sc_rms_min   = SC_AUTO_DIFF_RMS_MIN_DEFAULT
        self.sc_max_steps = SC_AUTO_MAX_STEPS_DEFAULT

        # Auto-scroll runtime
        self.sc_auto_active = False
        self.sc_auto_slices: List[Image.Image] = []
        self.sc_auto_region: Optional[Tuple[int,int,int,int]] = None
        self.sc_auto_finishing = False
        self._last_scroll_finish_ts: Optional[float] = None

        # Persistencia
        self._load_state()

        # Acción inicial
        self.action_title = self._ask_action_modal() or "sesion"
        self.session_dir = _crear_carpeta_sesion(self.action_title, base=SCREENS_FOLDER)
        self.snap = Snapper(carpeta=self.session_dir)

        # PDF data
        self.title_by_name: Dict[str, str] = {}
        self.method_by_name: Dict[str, str] = {}

        # GUI (barra)
        self._build_gui()
        self._apply_theme()
        self._place_initial_geometry()
        self.root.deiconify()

        # Hooks
        self.q: "queue.Queue" = queue.Queue()
        self._start_hooks()
        self._poll_events()

    # ----- Persistencia -----
    def _load_state(self):
        self.last_geo = None; self.last_w = 0; self.last_h = 0
        if STATE_FILE.exists():
            try:
                d = json.loads(STATE_FILE.read_text(encoding="utf-8"))
                self.dark_ui      = bool(d.get("dark_ui", True))
                # Estos 5 valores SON tu “Default actual” (no tocan los presets de fábrica)
                self.sc_step_wait = float(d.get("sc_step_wait", SC_AUTO_STEP_WAIT_S_DEFAULT))
                self.sc_ticks     = int(d.get("sc_ticks", SC_AUTO_WHEEL_TICKS_DEFAULT))
                self.sc_overlap_px= int(d.get("sc_overlap_px", SC_AUTO_OVERLAP_PX_DEFAULT))
                self.sc_rms_min   = float(d.get("rms_min", SC_AUTO_DIFF_RMS_MIN_DEFAULT))
                self.sc_max_steps = int(d.get("sc_max_steps", SC_AUTO_MAX_STEPS_DEFAULT))
                self.last_geo = d.get("geo")
                self.last_w = int(d.get("w", 0)); self.last_h = int(d.get("h", 0))
            except Exception:
                pass

    def _save_state(self):
        try:
            data = {
                "dark_ui": self.dark_ui,
                # Guardamos SOLO el “Default actual” (lo que esté en memoria)
                "sc_step_wait": self.sc_step_wait,
                "sc_ticks": self.sc_ticks,
                "sc_overlap_px": self.sc_overlap_px,
                "rms_min": self.sc_rms_min,
                "sc_max_steps": self.sc_max_steps,
                "geo": f"+{self.root.winfo_x()}+{self.root.winfo_y()}",
                "w": self.root.winfo_width(),
                "h": self.root.winfo_height(),
            }
            STATE_FILE.write_text(json.dumps(data), encoding="utf-8")
        except Exception:
            pass

    # ----- Acción (modal) -----
    def _ask_action_modal(self) -> Optional[str]:
        top = tk.Toplevel()
        top.title("Evidenciador – Acción")
        top.attributes("-topmost", True)
        top.resizable(False, False)
        frm = ttk.Frame(top, padding=6); frm.pack(fill="both", expand=True)
        ttk.Label(frm, text="¿Qué vas a hacer hoy? (ej.: 'login usuario')").pack(anchor="w")
        ent = ttk.Entry(frm, width=42); ent.pack(fill="x", pady=(4,6)); ent.focus_set()
        result = {"text": None}
        def ok():  result["text"] = ent.get().strip(); top.grab_release(); top.destroy()
        btns = ttk.Frame(frm); btns.pack()
        ttk.Button(btns, text="Aceptar", command=ok).pack(side="left", padx=4)
        top.update_idletasks()
        top.geometry(f"+{top.winfo_screenwidth()//2 - 200}+{top.winfo_screenheight()//2 - 60}")
        top.grab_set(); top.wait_window()
        return result["text"]

    # ----- GUI (ultra-delgada) -----
    def _build_gui(self):
        self.root.title("Evidenciador QA")
        self.root.attributes("-topmost", True)
        self.root.resizable(True, False)

        bar = ttk.Frame(self.root, padding=(6,2))
        bar.pack(fill="x", side="top")

        # Fuente compacta global
        default_font = ("Segoe UI", 9)
        self.root.option_add("*Font", default_font)

        # Estilos compactos
        style = ttk.Style()
        style.configure("Thin.TButton", padding=(6,1))
        style.configure("Thin.TCheckbutton", padding=(2,0))
        style.configure("Thin.TEntry", padding=(2,0))
        style.configure("Thin.TSpinbox", padding=(2,0))
        style.configure("Thin.TCombobox", padding=(2,0))

        # Izquierda/centro: Estado + Activar + Renombrar/OK + Manual (F9) + texto Scroll
        self.lbl_state = ttk.Label(bar, text="Pausa")
        self.lbl_state.pack(side="left", padx=(0,6))

        self.btn_pause = ttk.Button(bar, text="Activar", command=self._toggle_pause, style="Thin.TButton")
        self.btn_pause.pack(side="left", padx=3)

        self.ent_rename = ttk.Entry(bar, width=20, style="Thin.TEntry")
        self.ent_rename.pack(side="left", padx=(10,3))
        self.btn_rename = ttk.Button(bar, text="OK", command=self._rename_only_last, style="Thin.TButton")
        self.btn_rename.pack(side="left", padx=(0,10))

        self.btn_manual = ttk.Button(bar, text="Manual (F9)", command=lambda: self.q.put(("manual", time.time(), None)), style="Thin.TButton")
        self.btn_manual.pack(side="left", padx=3)

        ttk.Label(bar, text="Scroll (F8) — Marco: Ctrl+Alt+1 / Ctrl+Alt+2").pack(side="left", padx=10)

        # Derecha: contador → Fin → Avanzado (⚙︎)
        self.btn_advanced = ttk.Button(bar, text="⚙︎", command=self._toggle_advanced, style="Thin.TButton")
        self.btn_advanced.pack(side="right", padx=(6,0))

        self.btn_fin = ttk.Button(bar, text="Fin", command=lambda: self.q.put(("quit", time.time(), None)), style="Thin.TButton")
        self.btn_fin.pack(side="right", padx=(8,0))

        self.lbl_counter = ttk.Label(bar, text="#0000 — (sin capturas)")
        self.lbl_counter.pack(side="right", padx=(0,10))

        # Ventanas internas
        self.adv_win = None
        self.help_win = None

    # ----- Tema (alto contraste en oscuro) -----
    def _apply_theme(self):
        style = ttk.Style()
        try: style.theme_use("clam")
        except Exception: pass
        if self.dark_ui:
            # Colores de ALTO CONTRASTE para oscuro
            bg, fg = "#101214", "#E8E8E8"
            acc = "#1C1F22"
            entry_bg, entry_fg = "#15171A", "#F2F2F2"
            sel_bg, sel_fg = "#2A2E33", "#FFFFFF"
            border, insert = "#2D3136", "#FFFFFF"
        else:
            bg, fg = "#F2F2F2", "#202020"
            acc = "#E6E6E6"
            entry_bg, entry_fg = "#FFFFFF", "#222222"
            sel_bg, sel_fg = "#CCE0FF", "#000000"
            border, insert = "#C8C8C8", "#000000"

        self.root.configure(bg=bg)
        style.configure(".", background=bg, foreground=fg)
        style.configure("TFrame", background=bg)
        style.configure("TLabel", background=bg, foreground=fg)

        style.configure("Thin.TButton", background=acc, foreground=fg, padding=(6,1), bordercolor=border)
        style.map("Thin.TButton", background=[("active", acc)])
        style.configure("Thin.TCheckbutton", background=bg, foreground=fg, padding=(2,0))

        for key in ("Thin.TEntry", "Thin.TSpinbox", "Thin.TCombobox"):
            style.configure(key, fieldbackground=entry_bg, foreground=entry_fg,
                            bordercolor=border, lightcolor=border, darkcolor=border)
        style.configure("Thin.TEntry", insertcolor=insert)
        style.configure("Thin.TSpinbox", insertcolor=insert)
        style.map("Thin.TEntry", selectbackground=[("!disabled", sel_bg)], selectforeground=[("!disabled", sel_fg)])
        style.map("Thin.TSpinbox", selectbackground=[("!disabled", sel_bg)], selectforeground=[("!disabled", sel_fg)])
        style.map("Thin.TCombobox", selectbackground=[("!disabled", sel_bg)], selectforeground=[("!disabled", sel_fg)])

        self._update_state_text()

    def _place_initial_geometry(self):
        if getattr(self, "last_geo", None) and self.last_w and self.last_h:
            try:
                self.root.geometry(f"{self.last_w}x{self.last_h}{self.last_geo}")
                return
            except Exception:
                pass
        try:
            with mss.mss() as sct:
                mon = sct.monitors[0]
                x = mon["left"] + mon["width"] - DEFAULT_BAR_W - 20
                y = mon["top"] + 20
                self.root.geometry(f"{DEFAULT_BAR_W}x{DEFAULT_BAR_H}+{int(x)}+{int(y)}")
        except Exception:
            self.root.geometry(f"{DEFAULT_BAR_W}x{DEFAULT_BAR_H}+100+60")

    # ----- Avanzado (⚙︎) -----
    def _toggle_advanced(self):
        if self.adv_win and tk.Toplevel.winfo_exists(self.adv_win):
            self.adv_win.destroy(); self.adv_win = None; return

        win = tk.Toplevel(self.root); self.adv_win = win
        win.title("Avanzado")
        win.resizable(False, False)
        win.attributes("-topmost", True)

        frm = ttk.Frame(win, padding=8)
        frm.pack(fill="both", expand=True)

        # Apariencia
        ttk.Label(frm, text="Apariencia", font=("Segoe UI", 9, "bold")).grid(row=0, column=0, sticky="w", pady=(0,4))
        self.var_theme = tk.BooleanVar(value=self.dark_ui)
        ttk.Checkbutton(frm, text="Tema oscuro", variable=self.var_theme,
                        command=self._toggle_theme).grid(row=1, column=0, sticky="w")
        self.var_circle = tk.BooleanVar(value=self.marker_on)
        ttk.Checkbutton(frm, text="Círculo de clic (sólo auto-clic)", variable=self.var_circle,
                        command=self._toggle_circle).grid(row=2, column=0, sticky="w", pady=(0,8))

        # Presets
        ttk.Label(frm, text="Presets de Scroll", font=("Segoe UI", 9, "bold")).grid(row=3, column=0, sticky="w")
        self.combo_preset = ttk.Combobox(frm, state="readonly", values=[
            "Estándar (default)", "Modal Web (legible)", "Tabla densa/listas", "Recorrido rápido"
        ], width=28, style="Thin.TCombobox")
        self.combo_preset.grid(row=4, column=0, sticky="w")
        self.combo_preset.bind("<<ComboboxSelected>>", self._apply_preset)

        # Parámetros de Scroll (spinners muestran el valor actual en memoria)
        row = 5
        ttk.Label(frm, text="Δt (s):").grid(row=row, column=0, sticky="w"); row+=1
        self.var_step = tk.DoubleVar(value=self.sc_step_wait)
        ttk.Spinbox(frm, from_=0.12, to=0.40, increment=0.01,
                    textvariable=self.var_step, width=6, style="Thin.TSpinbox",
                    command=self._apply_step_wait).grid(row=row-1, column=1, sticky="w")

        ttk.Label(frm, text="Ticks por paso (negativo=baja):").grid(row=row, column=0, sticky="w"); row+=1
        self.var_ticks = tk.IntVar(value=self.sc_ticks)
        ttk.Spinbox(frm, from_=-10, to=-1, increment=1,
                    textvariable=self.var_ticks, width=6, style="Thin.TSpinbox",
                    command=self._apply_ticks).grid(row=row-1, column=1, sticky="w")

        ttk.Label(frm, text="Solape (px):").grid(row=row, column=0, sticky="w"); row+=1
        self.var_overlap = tk.IntVar(value=self.sc_overlap_px)
        ttk.Spinbox(frm, from_=32, to=192, increment=8,
                    textvariable=self.var_overlap, width=6, style="Thin.TSpinbox",
                    command=self._apply_overlap).grid(row=row-1, column=1, sticky="w")

        ttk.Label(frm, text="RMS anti-duplicados:").grid(row=row, column=0, sticky="w"); row+=1
        self.var_rms = tk.DoubleVar(value=self.sc_rms_min)
        ttk.Spinbox(frm, from_=0.60, to=1.80, increment=0.05,
                    textvariable=self.var_rms, width=6, style="Thin.TSpinbox",
                    command=self._apply_rms).grid(row=row-1, column=1, sticky="w")

        ttk.Label(frm, text="Pasos máx.:").grid(row=row, column=0, sticky="w"); row+=1
        self.var_maxsteps = tk.IntVar(value=self.sc_max_steps)
        ttk.Spinbox(frm, from_=100, to=600, increment=20,
                    textvariable=self.var_maxsteps, width=6, style="Thin.TSpinbox",
                    command=self._apply_maxsteps).grid(row=row-1, column=1, sticky="w")

        # Botones de acción
        row += 1
        btns = ttk.Frame(frm); btns.grid(row=row, column=0, columnspan=2, pady=(8,0), sticky="w")
        ttk.Button(btns, text="Restaurar valores por defecto",
                   command=self._restore_defaults, style="Thin.TButton").pack(side="left", padx=(0,6))
        ttk.Button(btns, text="Guardar como predeterminado",
                   command=self._save_current_as_default, style="Thin.TButton").pack(side="left", padx=(0,6))

        # Ayuda (librito)
        ttk.Button(frm, text="📘 Ayuda", command=self._open_help, style="Thin.TButton").grid(row=row+1, column=0, sticky="w", pady=(8,0))

        # Posicionar junto a la barra (derecha)
        win.update_idletasks()
        x = self.root.winfo_rootx() + self.root.winfo_width() - win.winfo_width() - 10
        y = self.root.winfo_rooty() + self.root.winfo_height() + 8
        win.geometry(f"+{x}+{y}")

    def _open_help(self):
        if self.help_win and tk.Toplevel.winfo_exists(self.help_win):
            try: self.help_win.lift(); return
            except Exception: pass

        top = tk.Toplevel(self.root); self.help_win = top
        top.title("Ayuda rápida – Scroll y Avanzado")
        top.resizable(False, False)
        top.attributes("-topmost", True)

        txt = tk.Text(top, width=64, height=22, wrap="word")
        txt.pack(side="left", fill="both", expand=True, padx=8, pady=8)
        sb = ttk.Scrollbar(top, command=txt.yview)
        sb.pack(side="right", fill="y")
        txt.config(yscrollcommand=sb.set)

        guia = (
            "Cómo usar Scroll (F8)\n"
            "1) Marca el Marco: Ctrl+Alt+1 (sup-izq) y Ctrl+Alt+2 (inf-der).\n"
            "2) Presiona F8 para empezar; presiona F8 otra vez para terminar.\n"
            "3) Se guarda un PNG cosido (con anti-duplicados).\n\n"
            "Parámetros (Avanzado ⚙︎)\n"
            "• Δt (s): espera entre cortes. Sube si ves 'saltitos'; baja si quieres más rapidez.\n"
            "• Ticks: cuánto baja por paso (negativo=baja). Si avanza poco, usa -8; si 'salta', usa -3/-4.\n"
            "• Solape (px): zona superpuesta. Sube a 96 px si aparecen líneas finas en uniones.\n"
            "• RMS: sensibilidad anti-duplicados. Sube a 1.2–1.4 si se repiten cortes; baja a 0.8–0.9 si falta contenido.\n"
            "• Pasos máx.: techo de seguridad. Déjalo alto (300+); paras con F8.\n\n"
            "Qué hacer si…\n"
            "• Se repiten muchas fotos → Subir RMS; subir ticks; subir Δt.\n"
            "• Faltan fotos (saltos) → Bajar ticks; subir solape; subir Δt.\n"
            "• Líneas finas en uniones → Solape 96 px; Δt 0.22–0.25; verifica Marco sólo del modal.\n"
            "• Texto muy chico → Zoom del navegador 125–150% o F11; vuelve a capturar.\n\n"
            "Notas\n"
            "• Círculo de clic sólo se dibuja en auto-clic (no en Manual ni en Scroll).\n"
            "• PDF se genera al Fin y su título es la 'Acción' que indicaste al inicio.\n"
        )
        if self.dark_ui:
            txt_bg, txt_fg = "#0F1113", "#EAEAEA"
        else:
            txt_bg, txt_fg = "#FFFFFF", "#202020"
        txt.configure(background=txt_bg, foreground=txt_fg, insertbackground=txt_fg)
        txt.insert("1.0", guia)
        txt.config(state="disabled")
        ttk.Button(top, text="Cerrar", command=top.destroy).pack(pady=(0,8))

        # Posicionar relativo a Avanzado
        top.update_idletasks()
        if self.adv_win and tk.Toplevel.winfo_exists(self.adv_win):
            x = self.adv_win.winfo_rootx() - top.winfo_width() - 10
            y = self.adv_win.winfo_rooty()
            top.geometry(f"+{max(x, 10)}+{max(y, 10)}")

    # ----- PRESETS / aplicar en memoria -----
    def _apply_preset(self, _evt=None):
        p = (self.combo_preset.get() or "").lower()
        if "estándar" in p or "estandar" in p:
            # Usa el DEFAULT actual cargado (si no hay, el de fábrica ya está en memoria)
            dt  = float(self.sc_step_wait)
            tk  = int(self.sc_ticks)
            ov  = int(self.sc_overlap_px)
            rms = float(self.sc_rms_min)
            mx  = int(self.sc_max_steps)
        elif "modal" in p:
            f = _PRESET_FACTORY["modal"]; dt, tk, ov, rms, mx = f["dt"], f["ticks"], f["overlap"], f["rms"], f["max"]
        elif "tabla" in p:
            f = _PRESET_FACTORY["tabla"]; dt, tk, ov, rms, mx = f["dt"], f["ticks"], f["overlap"], f["rms"], f["max"]
        elif "rápido" in p or "rapido" in p:
            f = _PRESET_FACTORY["rapido"]; dt, tk, ov, rms, mx = f["dt"], f["ticks"], f["overlap"], f["rms"], f["max"]
        else:
            f = _PRESET_FACTORY["default"]; dt, tk, ov, rms, mx = f["dt"], f["ticks"], f["overlap"], f["rms"], f["max"]

        # Aplica en memoria (sin guardar al JSON)
        self.sc_step_wait, self.sc_ticks = dt, tk
        self.sc_overlap_px, self.sc_rms_min, self.sc_max_steps = ov, rms, mx

        # Refleja en spinners si están montados
        if hasattr(self, "var_step"):     self.var_step.set(self.sc_step_wait)
        if hasattr(self, "var_ticks"):    self.var_ticks.set(self.sc_ticks)
        if hasattr(self, "var_overlap"):  self.var_overlap.set(self.sc_overlap_px)
        if hasattr(self, "var_rms"):      self.var_rms.set(self.sc_rms_min)
        if hasattr(self, "var_maxsteps"): self.var_maxsteps.set(self.sc_max_steps)

    def _restore_defaults(self):
        # Vuelve a fábrica (en memoria). No persiste.
        f = _PRESET_FACTORY["default"]
        self.sc_step_wait = f["dt"]
        self.sc_ticks     = f["ticks"]
        self.sc_overlap_px= f["overlap"]
        self.sc_rms_min   = f["rms"]
        self.sc_max_steps = f["max"]
        if hasattr(self, "var_step"):     self.var_step.set(self.sc_step_wait)
        if hasattr(self, "var_ticks"):    self.var_ticks.set(self.sc_ticks)
        if hasattr(self, "var_overlap"):  self.var_overlap.set(self.sc_overlap_px)
        if hasattr(self, "var_rms"):      self.var_rms.set(self.sc_rms_min)
        if hasattr(self, "var_maxsteps"): self.var_maxsteps.set(self.sc_max_steps)

    def _save_current_as_default(self):
        # Persiste el “Default actual” (lo que hay en memoria)
        self._save_state()

    # ----- Aplicadores finos (en memoria, sin guardar) -----
    def _apply_step_wait(self):
        try:
            v = float(self.var_step.get()); self.sc_step_wait = float(max(0.05, min(1.0, v)))
        except Exception: pass

    def _apply_ticks(self):
        try:
            v = int(self.var_ticks.get()); self.sc_ticks = max(-50, min(-1, v))
        except Exception: pass

    def _apply_overlap(self):
        try:
            v = int(self.var_overlap.get()); self.sc_overlap_px = max(16, min(512, v))
        except Exception: pass

    def _apply_rms(self):
        try:
            v = float(self.var_rms.get()); self.sc_rms_min = max(0.1, min(5.0, v))
        except Exception: pass

    def _apply_maxsteps(self):
        try:
            v = int(self.var_maxsteps.get()); self.sc_max_steps = max(10, min(2000, v))
        except Exception: pass

    # ----- Hooks -----
    def _start_hooks(self):
        def on_click(x, y, button, pressed):
            ts = time.time(); evt = "mouse_down" if pressed else "mouse_up"
            if evt == self.last_evt and (ts - self.last_evt_ts) < ANTI_REBOTE: return
            self.last_evt, self.last_evt_ts = evt, ts

            # Auto-clic: pre-press; ignorar si es SOBRE nuestras ventanas (geom. Tk)
            if pressed and not self.paused and not self.sc_auto_active:
                if self._is_point_over_any_ui(x, y):
                    return
                self.q.put(("mouse_down", ts, (x, y, False)))

        self.mouse_listener = mouse.Listener(on_click=on_click)
        self.mouse_listener.daemon = True; self.mouse_listener.start()

        # Hotkeys
        keyboard.add_hotkey("f8",         lambda: self.q.put(("scrollcap_auto_toggle", time.time(), None)))
        keyboard.add_hotkey("f9",         lambda: self.q.put(("manual", time.time(), None)))
        keyboard.add_hotkey("ctrl+alt+1", lambda: self.q.put(("region_set_p1", time.time(), _get_cursor_pos_screen())))
        keyboard.add_hotkey("ctrl+alt+2", lambda: self.q.put(("region_set_p2", time.time(), _get_cursor_pos_screen())))

    # ----- Detección de clic sobre UI interna (geom. Tk) -----
    def _is_point_over_any_ui(self, x: int, y: int) -> bool:
        def _over(win: tk.Toplevel) -> bool:
            try:
                ax, ay = win.winfo_rootx(), win.winfo_rooty()
                aw, ah = win.winfo_width(), win.winfo_height()
                return (ax <= x <= ax+aw) and (ay <= y <= ay+ah)
            except Exception:
                return False
        if _over(self.root): return True
        if self.adv_win and tk.Toplevel.winfo_exists(self.adv_win) and _over(self.adv_win): return True
        if self.help_win and tk.Toplevel.winfo_exists(self.help_win) and _over(self.help_win): return True
        return False

    # ----- Loop -----
    def _poll_events(self):
        try:
            evt, ts, payload = self.q.get_nowait()
        except queue.Empty:
            self.root.after(40, self._poll_events); return

        if evt == "manual":
            self._do_capture(manual=True, click_xy=None, force_hide=True)

        elif evt == "mouse_down":
            x, y, hide = payload
            self._do_capture(manual=False, click_xy=(x, y), force_hide=hide)

        elif evt == "region_set_p1":
            self.region_p1 = payload

        elif evt == "region_set_p2":
            self.region_p2 = payload

        elif evt == "scrollcap_auto_toggle":
            if not self.sc_auto_active: self._scrollcap_auto_start()
            else: self._scrollcap_auto_finish()

        elif evt == "quit":
            self._finalize_and_exit(); return

        self.root.after(30, self._poll_events)

    # ----- Acciones GUI / Tema / Círculo -----
    def _toggle_pause(self):
        self.paused = not self.paused
        self._update_state_text()

    def _update_state_text(self):
        if self.paused:
            self.lbl_state.config(text="Pausa"); self.btn_pause.config(text="Activar")
        else:
            self.lbl_state.config(text="Activo"); self.btn_pause.config(text="Pausa")

    def _toggle_circle(self):
        self.marker_on = bool(self.var_circle.get()) if hasattr(self, "var_circle") else not self.marker_on
        # No guardamos aquí para no tocar el JSON salvo que el usuario lo pida

    def _toggle_theme(self):
        self.dark_ui = bool(self.var_theme.get()) if hasattr(self, "var_theme") else not self.dark_ui
        self._apply_theme()
        # No guardamos automáticamente

    # ----- Renombrar SOLO la última -----
    def _rename_only_last(self):
        nueva = self.ent_rename.get().strip()
        ruta = self.snap.ultima_ruta
        if not ruta or not ruta.exists() or not nueva:
            return
        stem = ruta.stem
        parts = stem.split("_")
        if len(parts) < 3:
            return
        base = "_".join(parts[0:3])  # id + método + timestamp
        destino = ruta.with_name(f"{base}_{_slug(nueva)}.png")
        try:
            old_name = ruta.name
            ruta.rename(destino)
            self.snap.ultima_ruta = destino
            if old_name in self.method_by_name:
                self.method_by_name[destino.name] = self.method_by_name.pop(old_name)
            self.title_by_name[destino.name] = nueva
            self._update_counter_line(destino)
        except Exception:
            pass

    # ----- Capturas -----
    def _hide_bar(self):
        try:
            self.root.attributes("-alpha", 0.0); self.root.update_idletasks()
        except Exception: pass

    def _show_bar(self):
        try:
            self.root.attributes("-alpha", 1.0); self.root.attributes("-topmost", True); self.root.update_idletasks()
        except Exception: pass

    def _do_capture(self, manual: bool, click_xy: Optional[Tuple[int,int]], force_hide: bool):
        if not self.capturing_lock.acquire(blocking=False): return
        def job():
            try:
                if manual:
                    metodo, pref = "Manual", "manual"
                elif self.sc_auto_active:
                    metodo, pref = "Scroll", "scroll"
                else:
                    metodo, pref = "Automática por clic", "click"

                if force_hide:
                    self.root.after(0, self._hide_bar); time.sleep(HIDE_DELAY_S)

                im, bbox = _grab_virtual_screen()

                if (pref == "click") and self.marker_on and click_xy:
                    x, y = click_xy
                    _draw_click_marker_on_image(im, x, y, bbox)

                ruta = self.snap.save(im, method_prefix=pref)

                self.method_by_name[ruta.name] = metodo
                self._update_counter_line(ruta)

            finally:
                if force_hide: self.root.after(0, self._show_bar)
                self.capturing_lock.release()
        threading.Thread(target=job, daemon=True).start()

    def _update_counter_line(self, ruta: Path):
        if not ruta: return
        id_num = ruta.stem.split("_", 1)[0]
        self.lbl_counter.config(text=f"#{id_num}  {ruta.name}")

    # ----- Región (Auto-Scroll) -----
    def _resolve_region(self) -> Optional[Tuple[int,int,int,int]]:
        # 1) Marco del usuario (p1/p2) válido
        if self.region_p1 and self.region_p2:
            x1, y1 = self.region_p1; x2, y2 = self.region_p2
            x, y = min(x1, x2), min(y1, y2)
            w, h = abs(x2 - x1), abs(y2 - y1)
            if w >= MIN_REGION_W and h >= MIN_REGION_H:
                return (x, y, w, h)
            else:
                return None  # marco inválido

        # 2) Ventana en foco válida (rect de foreground)
        fg = _get_foreground_rect()
        if fg:
            x, y, w, h = fg
            if w >= MIN_REGION_W and h >= MIN_REGION_H:
                return fg

        return None

    # ----- Auto-Scroll (F8) -----
    def _scrollcap_auto_start(self):
        # Cooldown anti-carrera
        if getattr(self, "_last_scroll_finish_ts", None):
            if time.time() - self._last_scroll_finish_ts < SC_AFTER_FINISH_COOLDOWN_S:
                return

        if self.sc_auto_active: return
        region = self._resolve_region()
        if not region:
            # Mantener limpio: sin toasts
            return
        self.sc_auto_region = region
        self.sc_auto_slices = []
        self.sc_auto_active = True
        self.sc_auto_finishing = False

        # Para LOG JSON
        self.sc_run_start_ts = time.time()
        self.sc_run_start_iso = datetime.datetime.now().isoformat(timespec="seconds")
        self.sc_discarded = 0

        threading.Thread(target=self._scrollcap_auto_worker, daemon=True).start()

    def _scrollcap_auto_worker(self):
        try:
            region = self.sc_auto_region
            if not region: return
            mouse_ctrl = MouseController()
            try: old_pos = mouse_ctrl.position
            except Exception: old_pos = None
            cx = region[0] + region[2]//2; cy = region[1] + region[3]//2

            steps = 0
            last_img: Optional[Image.Image] = None
            while self.sc_auto_active and steps < self.sc_max_steps:
                self.root.after(0, self._hide_bar); time.sleep(HIDE_DELAY_S)
                full, bbox = _grab_virtual_screen()
                crop = _crop_region_from_virtual(full, bbox, region)

                if last_img is not None:
                    rms = _rms_diff(crop, last_img)
                    if rms >= self.sc_rms_min:
                        self.sc_auto_slices.append(crop); last_img = crop
                    else:
                        self.sc_discarded += 1
                else:
                    self.sc_auto_slices.append(crop); last_img = crop

                try: mouse_ctrl.position = (cx, cy)
                except Exception: pass
                mouse_ctrl.scroll(0, self.sc_ticks)

                steps += 1
                time.sleep(self.sc_step_wait)

            try:
                if old_pos is not None: mouse_ctrl.position = old_pos
            except Exception: pass
        finally:
            self.root.after(0, self._show_bar)
            self._scrollcap_auto_finish()

    def _scrollcap_auto_finish(self):
        if self.sc_auto_finishing: return
        self.sc_auto_finishing = True
        self.sc_auto_active = False

        kept: List[Image.Image] = []
        discarded_final = 0
        for s in self.sc_auto_slices:
            if not kept:
                kept.append(s); continue
            if _rms_diff(s, kept[-1]) >= self.sc_rms_min:
                kept.append(s)
            else:
                discarded_final += 1
        self.sc_auto_slices = kept

        if not self.sc_auto_slices:
            # LOG JSON igualmente (sin PNG)
            self._write_scroll_json_summary(result_png=None, cuts_saved=0,
                                            discarded_online=self.sc_discarded,
                                            discarded_final=discarded_final)
            self._last_scroll_finish_ts = time.time()
            return

        # Cosido
        width = max(s.width for s in self.sc_auto_slices)
        height = sum(s.height for s in self.sc_auto_slices) - self.sc_overlap_px * (len(self.sc_auto_slices) - 1)
        stitched = Image.new("RGBA", (width, height), (255,255,255,0))
        y_off = 0
        for i, s in enumerate(self.sc_auto_slices):
            top_cut = self.sc_overlap_px if i > 0 else 0
            part = s.crop((0, top_cut, s.width, s.height))
            stitched.paste(part, (0, y_off)); y_off += part.height

        ruta = self.snap.save(stitched.convert("RGB"), method_prefix="scroll")
        self.method_by_name[ruta.name] = "Scroll"
        self._update_counter_line(ruta)

        # LOG JSON
        self._write_scroll_json_summary(
            result_png=ruta.name,
            cuts_saved=len(self.sc_auto_slices),
            discarded_online=self.sc_discarded,
            discarded_final=discarded_final
        )
        self._last_scroll_finish_ts = time.time()

    def _write_scroll_json_summary(self, *, result_png: Optional[str], cuts_saved: int,
                                   discarded_online: int, discarded_final: int):
        end_ts = time.time()
        end_iso = datetime.datetime.now().isoformat(timespec="seconds")
        duration = round(end_ts - getattr(self, "sc_run_start_ts", end_ts), 3)
        # Región
        region = None
        if self.sc_auto_region:
            x, y, w, h = self.sc_auto_region
            region = {"x": int(x), "y": int(y), "w": int(w), "h": int(h)}
        # JSON
        data = {
            "run": {
                "start": getattr(self, "sc_run_start_iso", None),
                "end": end_iso,
                "duration_s": duration
            },
            "params": {
                "dt_s": self.sc_step_wait,
                "ticks": self.sc_ticks,
                "overlap_px": self.sc_overlap_px,
                "rms_min": self.sc_rms_min,
                "max_steps": self.sc_max_steps
            },
            "region": region,
            "cuts": {
                "saved": cuts_saved,
                "discarded_online": discarded_online,
                "discarded_final": discarded_final
            },
            "output_png": result_png
        }
        ts_name = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
        json_path = self.session_dir / f"scroll_{ts_name}_summary.json"
        try:
            json_path.write_text(json.dumps(data, indent=2), encoding="utf-8")
            print(f"🧾 Scroll summary JSON: {json_path}")
        except Exception as e:
            print(f"⚠️ No se pudo escribir JSON de scroll: {e}")

    # ----- Utilidades / salida -----
    def _open_folder(self, folder: Path):
        try:
            if sys.platform.startswith("win"): os.startfile(str(folder))
            elif sys.platform == "darwin": os.system(f'open "{folder}"')
            else: os.system(f'xdg-open "{folder}"')
        except Exception: pass

    def _finalize_and_exit(self):
        try:
            pdf_path = _build_pdf(self.session_dir, self.title_by_name,
                                  self.method_by_name, self.marker_on,
                                  pdf_title=self.action_title)
            if pdf_path: print(f"📄 PDF final: {pdf_path} (título: {self.action_title})")
        except Exception as e:
            print(f"⚠️ No se pudo generar el PDF final: {e}")
        self._open_folder(self.session_dir)
        # Si quieres que lo actual que hay en memoria sea tu DEFAULT:
        # - Abre Avanzado y presiona "Guardar como predeterminado".
        # Aquí no persistimos automáticamente para no “romper” los presets.
        try: self.mouse_listener.stop()
        except Exception: pass
        self.root.destroy()

# -------- main --------
def main():
    root = tk.Tk()
    app = EvidenciadorApp(root)
    root.mainloop()

if __name__ == "__main__":
    main()