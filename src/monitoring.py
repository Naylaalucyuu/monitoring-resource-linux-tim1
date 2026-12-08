#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LINUX RESOURCE MONITOR  (Ubuntu / Linux, hanya library standar Python 3)

Fitur:
  - CPU (total + per core), RAM, Disk (ruang + aktivitas I/O), daftar proses
  - 3 tab ala Task Manager: 1 Processes | 2 Performance (grafik) | 3 Details (PID)
  - Kirim SIGTERM / SIGKILL berdasarkan PID + validasi berhasil/gagal
  - Pencatatan log CSV/JSON (JSON Lines) + grafik PNG dari log (opsional matplotlib)
  - Interval pembaruan dapat diubah saat berjalan, mode --headless untuk pengujian

Jalankan:
  python3 monitor.py                    # tampilan interaktif
  python3 monitor.py --interval 2 --log # catat log CSV sejak awal
  python3 monitor.py --headless --duration 60 --format json
  python3 monitor.py --plot monitor_logs/monitor_XXXX.csv

Pembangkit beban untuk pengujian (jalankan di terminal LAIN):
  python3 monitor.py --stress --stress-cpu 4 --duration 30
  python3 monitor.py --stress --stress-mem 1024 --duration 30
  python3 monitor.py --stress --stress-disk 200 --duration 30
  python3 monitor.py --stress --ignore-term --duration 300   # kebal SIGTERM -> uji SIGKILL
  python3 monitor.py --stress --duration 300                 # proses biasa -> uji SIGTERM
"""
# ======================================================================
# PETA BAGIAN TIM 1  (hanya komentar penanda yang ditambahkan; kode TIDAK diubah)
#   [JESICA]  : Desain kebutuhan sistem (kebutuhan perangkat, fungsional, input/output)
#   [NAUFAL]  : Desain monitoring CPU
#   [RAYHAN]  : Desain monitoring RAM dan disk
#   [ZULAIKA] : Desain monitoring proses (tabel proses, PID, nama, resource per proses)
#   [RIZQI]   : Desain arsitektur dan flowchart (integrasi seluruh modul)
#   [NAYLA]   : Desain pengelolaan proses (alur PID, SIGTERM, SIGKILL, status berhasil/gagal)
#   [BERSAMA] : Bagian pendukung yang dipakai bersama
# ======================================================================
# [JESICA] Kebutuhan perangkat lunak: hanya library standar Python 3 (tanpa instalasi tambahan)
import argparse
import csv
import curses
import json
import locale
import multiprocessing as mp
import os
import pwd
import shutil
import signal
import sys
import tempfile
import time
from collections import deque
from datetime import datetime

# [NAUFAL] Jumlah sampel riwayat penggunaan CPU (juga dipakai riwayat RAM dan disk)
HIST = 300                       # jumlah sampel riwayat untuk grafik
# [JESICA] Kebutuhan fungsional: pilihan interval pembaruan yang dapat diubah saat berjalan
INTERVALS = [0.5, 1, 2, 3, 5, 10]
# [RIZQI] Flag global alur berhenti rapi (diatur oleh tombol q atau sinyal)
STOP = False
LAST_SIGNAL = None

# [NAYLA] Daftar proses inti yang dilindungi (dipakai saat validasi pemilihan PID)
# Proses inti yang tidak boleh dihentikan dari aplikasi ini
PROTECTED_NAMES = {
    "systemd", "init", "kthreadd", "systemd-journal", "systemd-logind",
    "systemd-udevd", "dbus-daemon", "dbus-broker", "sshd", "Xorg", "Xwayland",
    "gnome-shell", "gdm", "gdm3", "NetworkManager", "login", "polkitd",
    "udisksd", "rsyslogd", "cron", "containerd", "dockerd", "snapd",
}

# [ZULAIKA] Nama state proses untuk kolom Status pada tabel proses
STATE_NAMES = {
    "R": "Running", "S": "Sleeping", "D": "Disk sleep", "Z": "Zombie",
    "T": "Stopped", "t": "Tracing", "I": "Idle", "X": "Dead",
}

# [JESICA] Kebutuhan output: kolom data (CPU, RAM, disk, proses, aplikasi) yang dicatat ke log
LOG_FIELDS = [
    "timestamp", "interval_s", "cpu_percent",
    "ram_total_mb", "ram_used_mb", "ram_available_mb", "ram_percent",
    "disk_total_gb", "disk_used_gb", "disk_free_gb", "disk_percent",
    "disk_busy_percent", "disk_read_mbs", "disk_write_mbs",
    "process_count", "top_cpu_pid", "top_cpu_name", "top_cpu_percent",
    "app_cpu_percent", "app_rss_mb", "sample_ms",
]


# [NAUFAL] BAGIAN CPU: fungsi read_cpu_stat, calculate_cpu_usage, create_cpu_bar, get_cpu_status
# ----------------------------------------------------------------------
# Fungsi CPU (dari kode asli, dikembangkan untuk per-core)
# ----------------------------------------------------------------------
# [NAUFAL] Alur pengambilan data CPU dari /proc/stat (total + per core)
def read_cpu_stat(all_cores=False):
    """Membaca statistik CPU dari /proc/stat.
    Mengembalikan (total, idle) untuk CPU gabungan, atau list [gabungan, core0, core1, ...]."""
    result = []
    with open("/proc/stat", "r") as file:
        for line in file:
            if not line.startswith("cpu"):
                break
            values = [int(v) for v in line.split()[1:8]]
            idle = values[3] + values[4]          # idle + iowait
            result.append((sum(values), idle))
    return result if all_cores else result[0]


# [NAUFAL] Persentase penggunaan CPU dari selisih dua sampel
def calculate_cpu_usage(previous, current):
    """Menghitung persentase penggunaan CPU."""
    total_diff = current[0] - previous[0]
    idle_diff = current[1] - previous[1]
    if total_diff <= 0:
        return 0.0
    usage = (total_diff - idle_diff) / total_diff * 100
    return max(0.0, min(100.0, usage))


# [NAUFAL] Tampilan bar persentase penggunaan CPU
def create_cpu_bar(usage, width=40):
    """Membuat bar visual penggunaan."""
    filled = int(width * usage / 100)
    bar = "#" * filled + "." * (width - filled)
    return f"[{bar}] {usage:.1f}%"


# [NAUFAL] Status CPU: Normal / Sedang tinggi / Tinggi
def get_cpu_status(usage):
    if usage < 50:
        return "Normal"
    elif usage < 80:
        return "Sedang tinggi"
    return "Tinggi"


# ----------------------------------------------------------------------
# Utilitas format
# ----------------------------------------------------------------------
# [RAYHAN] Format kapasitas (B, KB, MB, GB) untuk tampilan RAM dan disk; juga dipakai bagian lain
def fmt_bytes(n):
    n = float(n)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if n < 1024 or unit == "TB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024


# [RAYHAN] Format kecepatan baca/tulis disk (per detik)
def fmt_rate(bps):
    return fmt_bytes(bps) + "/s"


# [ZULAIKA] Membaca state dan nama satu proses dari /proc/[pid]/stat (juga dipakai [NAYLA] untuk validasi kill)
def proc_info(pid):
    """Mengembalikan (state, nama) proses, atau None bila proses sudah tidak ada."""
    try:
        with open(f"/proc/{pid}/stat", "r") as f:
            data = f.read()
        r = data.rfind(")")
        return data[r + 2], data[data.index("(") + 1:r]
    except (OSError, ValueError, IndexError):
        return None


# [JESICA] Kebutuhan output: catatan kejadian ke monitor_events.log (dipakai juga oleh [NAYLA] saat kill)
def log_event(directory, text):
    """Catatan kejadian penting (kill, sinyal) ke monitor_events.log."""
    try:
        os.makedirs(directory, exist_ok=True)
        with open(os.path.join(directory, "monitor_events.log"), "a") as f:
            f.write(f"{datetime.now():%Y-%m-%d %H:%M:%S} {text}\n")
    except OSError:
        pass


# ----------------------------------------------------------------------
# Pengambilan data
# ----------------------------------------------------------------------
# [RIZQI] Sampler = pusat pengambilan data; menyatukan modul CPU, RAM, disk, dan proses
class Sampler:
    def __init__(self):
        # [NAUFAL] ncpu (jumlah core) dan clk (CLK_TCK) untuk perhitungan CPU; page dipakai bagian proses ([ZULAIKA])
        self.ncpu = os.cpu_count() or 1
        self.clk = os.sysconf("SC_CLK_TCK")
        self.page = os.sysconf("SC_PAGE_SIZE")
        self.me = os.getpid()
        # [NAUFAL] Nama/model CPU yang ditampilkan
        self.model = self._cpu_model()
        self.users = {}
        # [RAYHAN] Daftar perangkat disk fisik untuk statistik aktivitas I/O
        try:
            self.disk_devs = {d for d in os.listdir("/sys/block")
                              if not d.startswith(("loop", "ram", "zram", "sr", "fd"))}
        except OSError:
            self.disk_devs = set()

        # [RIZQI] Sampel sebelumnya, dipakai menghitung selisih antar pembaruan (CPU, proses, disk)
        self.prev_t = None
        self.prev_cpu = None
        self.prev_procs = {}
        self.prev_disk = None

        # [NAUFAL] Nilai CPU total dan per core
        self.cpu = 0.0
        self.cores = [0.0] * self.ncpu
        # [RAYHAN] Data RAM dan disk (kapasitas, terpakai, tersedia, persen, aktivitas I/O)
        self.mem = dict(total=1, used=0, avail=0, percent=0.0, cached=0,
                        buffers=0, swap_total=0, swap_used=0)
        self.disk = dict(total=1, used=0, free=0, percent=0.0)
        self.disk_busy = self.disk_read = self.disk_write = 0.0
        # [ZULAIKA] Daftar proses hasil pembacaan /proc
        self.procs = []
        # [RIZQI] Selang waktu antar sampel dan resource aplikasi sendiri (untuk uji overhead)
        self.dt = 0.0
        self.sample_ms = 0.0
        self.self_cpu = 0.0
        self.self_rss = 0

        # [NAUFAL] Riwayat penggunaan CPU (cpu_hist);  [RAYHAN] riwayat RAM (mem_hist) dan disk (disk_hist)
        self.cpu_hist = deque(maxlen=HIST)
        self.mem_hist = deque(maxlen=HIST)
        self.disk_hist = deque(maxlen=HIST)

    # [NAUFAL] Membaca model CPU dari /proc/cpuinfo
    @staticmethod
    def _cpu_model():
        try:
            with open("/proc/cpuinfo") as f:
                for line in f:
                    if line.startswith("model name"):
                        return line.split(":", 1)[1].strip()
        except OSError:
            pass
        return "CPU"

    # [ZULAIKA] Mengubah UID menjadi nama user pemilik proses
    def _user(self, uid):
        if uid not in self.users:
            try:
                self.users[uid] = pwd.getpwuid(uid).pw_name
            except KeyError:
                self.users[uid] = str(uid)
        return self.users[uid]

    # [RIZQI] Alur satu siklus pengambilan data: CPU -> RAM -> disk -> proses -> riwayat
    def sample(self):
        t0 = time.perf_counter()
        now = time.monotonic()
        dt = (now - self.prev_t) if self.prev_t else 0.0

        # [NAUFAL] Ambil statistik CPU lalu hitung persentase total dan per core
        cpu_now = read_cpu_stat(all_cores=True)
        if self.prev_cpu:
            self.cpu = calculate_cpu_usage(self.prev_cpu[0], cpu_now[0])
            self.cores = [calculate_cpu_usage(a, b)
                          for a, b in zip(self.prev_cpu[1:], cpu_now[1:])]
        self.prev_cpu = cpu_now

        # [RAYHAN] Ambil data RAM
        self._memory()
        # [RAYHAN] Ambil data disk
        self._disk(dt)
        # [ZULAIKA] Ambil data semua proses
        self._processes(dt)

        self.prev_t = now
        self.dt = dt
        # [NAUFAL & RAYHAN] Simpan riwayat CPU, RAM, dan disk untuk grafik
        if dt > 0:
            self.cpu_hist.append(self.cpu)
            self.mem_hist.append(self.mem["percent"])
            self.disk_hist.append(self.disk_busy)
        self.sample_ms = (time.perf_counter() - t0) * 1000

    # [RAYHAN] RAM: baca /proc/meminfo -> total, digunakan, tersedia, cache, buffers, swap
    def _memory(self):
        info = {}
        with open("/proc/meminfo") as f:
            for line in f:
                k, v = line.split(":", 1)
                info[k] = int(v.split()[0]) * 1024
        total = info["MemTotal"]
        avail = info.get("MemAvailable", info["MemFree"] + info.get("Cached", 0))
        used = total - avail
        swap_t = info.get("SwapTotal", 0)
        self.mem = dict(total=total, used=used, avail=avail,
                        percent=used / total * 100 if total else 0.0,
                        cached=info.get("Cached", 0), buffers=info.get("Buffers", 0),
                        swap_total=swap_t, swap_used=swap_t - info.get("SwapFree", 0))

    # [RAYHAN] Disk: kapasitas (shutil.disk_usage) dan aktivitas I/O (/proc/diskstats)
    def _disk(self, dt):
        du = shutil.disk_usage("/")
        denom = du.used + du.free
        self.disk = dict(total=du.total, used=du.used, free=du.free,
                         percent=du.used / denom * 100 if denom else 0.0)
        rs = ws = io_ms = 0
        try:
            with open("/proc/diskstats") as f:
                for line in f:
                    p = line.split()
                    if len(p) >= 13 and p[2] in self.disk_devs:
                        rs += int(p[5])
                        ws += int(p[9])
                        io_ms = max(io_ms, int(p[12]))
        except OSError:
            pass
        if self.prev_disk and dt > 0:
            self.disk_read = max(0, rs - self.prev_disk[0]) * 512 / dt
            self.disk_write = max(0, ws - self.prev_disk[1]) * 512 / dt
            self.disk_busy = min(100.0, max(0, io_ms - self.prev_disk[2]) / (dt * 1000) * 100)
        self.prev_disk = (rs, ws, io_ms)

    # [ZULAIKA] I/O disk per proses dari /proc/[pid]/io
    @staticmethod
    def _read_io(pid):
        try:
            r = w = 0
            with open(f"/proc/{pid}/io") as f:
                for line in f:
                    if line.startswith("read_bytes"):
                        r = int(line.split()[1])
                    elif line.startswith("write_bytes"):
                        w = int(line.split()[1])
            return r + w
        except OSError:
            return 0

    # [ZULAIKA] Daftar proses: PID, nama, state, user, CPU%, memori, I/O dari /proc/[pid]/stat
    def _processes(self, dt):
        procs, new_prev = [], {}
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            pid = int(entry)
            try:
                with open(f"/proc/{pid}/stat") as f:
                    data = f.read()
                r = data.rfind(")")
                name = data[data.index("(") + 1:r]
                rest = data[r + 2:].split()
                state = rest[0]
                ppid = int(rest[1])
                ticks = int(rest[11]) + int(rest[12])
                rss = int(rest[21]) * self.page
                uid = os.stat(f"/proc/{pid}").st_uid
            except (OSError, ValueError, IndexError):
                continue
            io = self._read_io(pid)
            cpu = io_rate = 0.0
            old = self.prev_procs.get(pid)
            if old and dt > 0:
                cpu = max(0.0, (ticks - old[0]) / self.clk / dt * 100)   # 100% = 1 core
                io_rate = max(0.0, (io - old[1]) / dt)
            new_prev[pid] = (ticks, io)
            procs.append({"pid": pid, "name": name, "state": state, "ppid": ppid,
                          "uid": uid, "user": self._user(uid),
                          "cpu": cpu, "mem": rss, "io": io_rate})
        self.prev_procs = new_prev
        self.procs = procs
        me = next((p for p in procs if p["pid"] == self.me), None)
        if me:
            self.self_cpu, self.self_rss = me["cpu"], me["mem"]

    # [RIZQI] Menyusun satu baris data untuk log; kolomnya ditentukan [JESICA] (LOG_FIELDS)
    def record(self):
        """Satu baris data untuk log."""
        top = max(self.procs, key=lambda p: p["cpu"], default=None)
        m, d = self.mem, self.disk
        mb, gb = 1024 ** 2, 1024 ** 3
        return {
            "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
            "interval_s": round(self.dt, 3),
            "cpu_percent": round(self.cpu, 1),
            "ram_total_mb": round(m["total"] / mb),
            "ram_used_mb": round(m["used"] / mb),
            "ram_available_mb": round(m["avail"] / mb),
            "ram_percent": round(m["percent"], 1),
            "disk_total_gb": round(d["total"] / gb, 2),
            "disk_used_gb": round(d["used"] / gb, 2),
            "disk_free_gb": round(d["free"] / gb, 2),
            "disk_percent": round(d["percent"], 1),
            "disk_busy_percent": round(self.disk_busy, 1),
            "disk_read_mbs": round(self.disk_read / mb, 2),
            "disk_write_mbs": round(self.disk_write / mb, 2),
            "process_count": len(self.procs),
            "top_cpu_pid": top["pid"] if top else "",
            "top_cpu_name": top["name"] if top else "",
            "top_cpu_percent": round(top["cpu"], 1) if top else 0,
            "app_cpu_percent": round(self.self_cpu, 2),
            "app_rss_mb": round(self.self_rss / mb, 1),
            "sample_ms": round(self.sample_ms, 2),
        }


# ----------------------------------------------------------------------
# Pencatatan log (CSV / JSON Lines) dengan rotasi ukuran
# ----------------------------------------------------------------------
# [RIZQI] Alur pencatatan log CSV/JSON dengan rotasi ukuran (isi output ditentukan [JESICA])
class Logger:
    def __init__(self, directory, fmt="csv", max_mb=5):
        self.dir, self.fmt = directory, fmt
        self.max_bytes = int(max_mb * 1024 * 1024)
        self.fh = self.writer = None
        self.path = ""
        self.stamp = ""
        self.index = 0
        self.rows = 0

    @property
    def enabled(self):
        return self.fh is not None

    def _open(self):
        os.makedirs(self.dir, exist_ok=True)
        ext = "csv" if self.fmt == "csv" else "jsonl"
        suffix = f"_{self.index}" if self.index else ""
        self.path = os.path.join(self.dir, f"monitor_{self.stamp}{suffix}.{ext}")
        self.fh = open(self.path, "a", newline="")
        if self.fmt == "csv":
            self.writer = csv.DictWriter(self.fh, fieldnames=LOG_FIELDS)
            if self.fh.tell() == 0:
                self.writer.writeheader()

    def start(self):
        if self.enabled:
            return
        self.stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        self.index = 0
        self._open()
        log_event(self.dir, f"Logging dimulai: {self.path}")

    def stop(self):
        if self.fh:
            self.fh.close()
            log_event(self.dir, f"Logging berhenti: {self.path} ({self.rows} baris)")
        self.fh = self.writer = None

    def write(self, rec):
        if not self.enabled:
            return
        if self.fmt == "csv":
            self.writer.writerow(rec)
        else:
            self.fh.write(json.dumps(rec, separators=(",", ":")) + "\n")
        self.fh.flush()
        self.rows += 1
        if self.fh.tell() >= self.max_bytes:         # rotasi agar tidak membengkak
            self.fh.close()
            self.index += 1
            self._open()


# ----------------------------------------------------------------------
# Pengiriman sinyal + validasi
# ----------------------------------------------------------------------
# [NAYLA] Kirim SIGTERM/SIGKILL ke PID lalu validasi hasilnya (berhasil atau gagal)
def send_signal(pid, expected_name, sig):
    """Kirim sinyal ke PID lalu validasi hasilnya. Mengembalikan (berhasil, pesan)."""
    signame = signal.Signals(sig).name
    # [NAYLA] Cek PID masih ada dan namanya sama (menghindari PID yang dipakai ulang)
    cur = proc_info(pid)
    if cur is None:
        return False, f"PID {pid} sudah tidak ada."
    if cur[1] != expected_name:
        return False, f"PID {pid} kini dipakai proses lain ({cur[1]}); dibatalkan."
    # [NAYLA] Kirim sinyal; tangani proses sudah hilang dan izin ditolak
    t0 = time.monotonic()
    try:
        os.kill(pid, sig)
    except ProcessLookupError:
        return True, f"BERHASIL: PID {pid} sudah berhenti."
    except PermissionError:
        return False, f"GAGAL: {signame} ke PID {pid} ditolak (tidak punya hak akses)."
    except OSError as e:
        return False, f"GAGAL: {e}"
    # [NAYLA] Tunggu proses berhenti (SIGTERM 3 dtk, SIGKILL 2 dtk) untuk menentukan berhasil/gagal
    timeout = 3.0 if sig == signal.SIGTERM else 2.0
    while time.monotonic() - t0 < timeout:
        cur = proc_info(pid)
        if cur is None or cur[0] == "Z" or cur[1] != expected_name:
            return True, f"BERHASIL: {expected_name} (PID {pid}) berhenti oleh {signame} " \
                         f"dalam {time.monotonic() - t0:.1f} dtk."
        time.sleep(0.1)
    # [NAYLA] Pesan gagal beserta saran memakai SIGKILL bila SIGTERM tidak cukup
    hint = " Coba SIGKILL (tombol K)." if sig == signal.SIGTERM else ""
    return False, f"GAGAL: PID {pid} masih berjalan {timeout:.0f} dtk setelah {signame}.{hint}"


# ----------------------------------------------------------------------
# Tampilan (curses)
# ----------------------------------------------------------------------
# [RIZQI] Pengaturan tampilan curses: encoding, karakter grafik, dan warna
ENC_UTF = False
BLOCKS = " .:-=+*#@"
ARROW_DN, ARROW_UP = "v", "^"
CP_CPU, CP_MEM, CP_DISK, CP_WARN, CP_ERR, CP_TAB, CP_BAR = 1, 2, 3, 4, 5, 6, 7


# [RIZQI] Fungsi dasar menulis teks ke layar (kerangka tampilan)
def put(win, y, x, text, attr=0):
    h, w = win.getmaxyx()
    if y < 0 or y >= h or x >= w or x < 0:
        return
    try:
        win.addstr(y, x, text[:max(0, w - x)], attr)
    except curses.error:
        pass


# [ZULAIKA] Warna peringatan angka CPU/memori/disk pada tabel proses
def heat(value, lo, hi):
    if value >= hi:
        return curses.color_pair(CP_ERR) | curses.A_BOLD
    if value >= lo:
        return curses.color_pair(CP_WARN)
    return 0


# [RIZQI] Kerangka aplikasi: tab, loop utama, dan hubungan antarfitur
class App:
    # [RIZQI] Tiga tab: Processes ([ZULAIKA]), Performance ([NAUFAL] & [RAYHAN]), Details ([ZULAIKA] & [NAYLA])
    TABS = ["1 Processes", "2 Performance", "3 Details"]

    def __init__(self, scr, args):
        self.scr = scr
        self.args = args
        self.sampler = Sampler()
        self.logger = Logger(args.log_dir, args.format, args.max_log_mb)
        self.interval = args.interval
        self.tab = 0
        self.sel, self.sel_idx, self.scroll = {}, {}, {}
        self.cur_keys = []
        self.sort = {0: "mem", 2: "cpu"}
        self.rev = False
        self.filter = ""
        self.msg = ("", "ok", 0.0)
        self.sample_count = 0

        curses.start_color()
        curses.use_default_colors()
        curses.init_pair(CP_CPU, curses.COLOR_CYAN, -1)
        curses.init_pair(CP_MEM, curses.COLOR_BLUE, -1)
        curses.init_pair(CP_DISK, curses.COLOR_GREEN, -1)
        curses.init_pair(CP_WARN, curses.COLOR_YELLOW, -1)
        curses.init_pair(CP_ERR, curses.COLOR_RED, -1)
        curses.init_pair(CP_TAB, curses.COLOR_BLACK, curses.COLOR_CYAN)
        curses.init_pair(CP_BAR, curses.COLOR_WHITE, curses.COLOR_BLUE)
        self._cursor(0)
        scr.keypad(True)

    @staticmethod
    def _cursor(n):
        try:
            curses.curs_set(n)
        except curses.error:
            pass

    def say(self, text, kind="ok"):
        self.msg = (text, kind, time.monotonic())

    # ---------------- loop utama ----------------
    # [RIZQI] Loop utama: ambil sampel -> catat log -> gambar layar -> baca tombol
    def run(self):
        self.sampler.sample()
        next_t = time.monotonic() + 0.4
        if self.args.log:
            self.logger.start()
        dirty = True
        while not STOP:
            now = time.monotonic()
            if now >= next_t:
                self.sampler.sample()
                self.sample_count += 1
                if self.logger.enabled:
                    self.logger.write(self.sampler.record())
                next_t = now + self.interval
                dirty = True
            if dirty:
                self.draw()
                dirty = False
            wait = max(10, min(250, int((next_t - time.monotonic()) * 1000)))
            self.scr.timeout(wait)
            ch = self.scr.getch()
            if ch == -1:
                continue
            if ch != curses.KEY_RESIZE:
                self.handle_key(ch)
            dirty = True
        self.logger.stop()

    # ---------------- input ----------------
    # [ZULAIKA] Memindahkan pilihan baris pada tabel proses (PID terpilih dipakai [NAYLA] untuk kill)
    def move(self, delta):
        if not self.cur_keys:
            return
        idx = self.sel_idx.get(self.tab, 0) + delta
        idx = max(0, min(len(self.cur_keys) - 1, idx))
        self.sel_idx[self.tab] = idx
        self.sel[self.tab] = self.cur_keys[idx]

    # [RIZQI] Pemetaan tombol ke fitur (hubungan antarfitur)
    def handle_key(self, ch):
        global STOP
        if ch in (ord("q"), ord("Q")):
            STOP = True
        elif ch in (ord("1"), ord("2"), ord("3")):
            self.tab = ch - ord("1")
        elif ch == 9:
            self.tab = (self.tab + 1) % 3
        elif ch == curses.KEY_UP:
            self.move(-1)
        elif ch == curses.KEY_DOWN:
            self.move(1)
        elif ch == curses.KEY_PPAGE:
            self.move(-10)
        elif ch == curses.KEY_NPAGE:
            self.move(10)
        elif ch == curses.KEY_HOME:
            self.move(-10 ** 9)
        elif ch == curses.KEY_END:
            self.move(10 ** 9)
        # [JESICA] Kebutuhan fungsional: tombol +/- mengubah interval pembaruan
        elif ch in (ord("+"), ord("=")):
            self.change_interval(1)
        elif ch in (ord("-"), ord("_")):
            self.change_interval(-1)
        elif ch in (ord("l"), ord("L")):
            self.toggle_log()
        # [ZULAIKA] Tombol / untuk mencari proses (nama/PID/user)
        elif ch == ord("/"):
            self.filter = self.prompt("Cari (nama/PID/user): ")
        elif ch == 27:
            self.filter = ""
        # [ZULAIKA] Tombol r dan c/m/d/n/p/u untuk membalik dan mengurutkan tabel proses
        elif ch == ord("r"):
            self.rev = not self.rev
        elif ch in (ord("c"), ord("m"), ord("d"), ord("n"), ord("p"), ord("u")):
            key = {"c": "cpu", "m": "mem", "d": "io", "n": "name", "p": "pid", "u": "user"}[chr(ch)]
            if self.tab == 0 and key in ("pid", "user"):
                key = "name"
            if self.tab != 1:
                self.sort[self.tab] = key
                self.rev = False
        # [NAYLA] Tombol k = SIGTERM, K = SIGKILL pada PID yang dipilih
        elif ch == ord("k"):
            self.kill_selected(signal.SIGTERM)
        elif ch == ord("K"):
            self.kill_selected(signal.SIGKILL)

    # [JESICA] Kebutuhan fungsional: interval pembaruan dapat diubah saat berjalan
    def change_interval(self, step):
        idx = min(range(len(INTERVALS)), key=lambda i: abs(INTERVALS[i] - self.interval))
        idx = max(0, min(len(INTERVALS) - 1, idx + step))
        self.interval = INTERVALS[idx]
        self.say(f"Interval pembaruan: {self.interval} detik", "ok")

    # [RIZQI] Mengaktifkan/mematikan pencatatan log saat berjalan
    def toggle_log(self):
        if self.logger.enabled:
            self.logger.stop()
            self.say("Logging dimatikan.", "warn")
        else:
            try:
                self.logger.start()
                self.say(f"Logging aktif -> {self.logger.path}", "ok")
            except OSError as e:
                self.say(f"Gagal membuka log: {e}", "err")

    # [ZULAIKA] Kotak input untuk pencarian proses
    def prompt(self, label):
        H, _ = self.scr.getmaxyx()
        self.scr.move(H - 2, 0)
        self.scr.clrtoeol()
        put(self.scr, H - 2, 0, label, curses.A_BOLD)
        curses.echo()
        self._cursor(1)
        self.scr.timeout(-1)
        try:
            raw = self.scr.getstr(H - 2, len(label), 30)
        except curses.error:
            raw = b""
        curses.noecho()
        self._cursor(0)
        return raw.decode(errors="ignore").strip()

    # [NAYLA] Kotak konfirmasi [y]/[n] sebelum sinyal dikirim
    def confirm(self, lines):
        H, W = self.scr.getmaxyx()
        bw = min(W - 2, max(len(l) for l in lines + ["[y] Ya    [n] Batal"]) + 6)
        bh = len(lines) + 4
        win = curses.newwin(bh, bw, max(0, (H - bh) // 2), max(0, (W - bw) // 2))
        win.box()
        for i, line in enumerate(lines):
            put(win, 1 + i, 3, line, curses.A_BOLD if i else 0)
        put(win, bh - 2, 3, "[y] Ya    [n] Batal", curses.color_pair(CP_WARN))
        win.refresh()
        self.scr.timeout(-1)
        ch = self.scr.getch()
        self.scr.clear()
        return ch in (ord("y"), ord("Y"))

    # ---------------- penghentian proses ----------------
    # [NAYLA] Aturan validasi: proses yang tidak boleh dihentikan (PID 1, diri sendiri, induk, kernel, zombie, milik user lain)
    def protection_reason(self, p):
        pid = p["pid"]
        if pid <= 1:
            return "PID 1 / init adalah proses inti sistem"
        if pid == os.getpid():
            return "tidak boleh menghentikan aplikasi monitor ini sendiri"
        if pid == os.getppid():
            return "ini proses induk (shell/terminal) aplikasi ini"
        if pid == 2 or p["ppid"] == 2:
            return "thread kernel tidak boleh dihentikan"
        if p["name"] in PROTECTED_NAMES:
            return f"{p['name']} adalah proses inti sistem"
        if p["state"] == "Z":
            return f"zombie tidak dapat di-kill; hentikan induknya (PPID {p['ppid']})"
        if os.geteuid() != 0 and p["uid"] != os.geteuid():
            return f"milik user '{p['user']}', butuh hak akses root (sudo)"
        return None

    # [NAYLA] Alur: pilih PID -> validasi -> konfirmasi -> kirim sinyal -> tampilkan status berhasil/gagal
    def kill_selected(self, sig):
        if self.tab != 2:
            self.say("Buka tab 3 (Details), pilih PID, lalu tekan k / K.", "warn")
            return
        # [NAYLA] PID diambil dari baris terpilih di tab Details (tabel milik [ZULAIKA])
        pid = self.sel.get(2)
        p = next((x for x in self.sampler.procs if x["pid"] == pid), None)
        if not p:
            self.say("Tidak ada proses yang dipilih.", "warn")
            return
        signame = signal.Signals(sig).name
        reason = self.protection_reason(p)
        if reason:
            self.say(f"DITOLAK: {reason}.", "err")
            log_event(self.args.log_dir, f"{signame} ke PID {pid} ({p['name']}) DITOLAK: {reason}")
            return
        ok_to_go = self.confirm([f"Kirim {signame} ke proses ini?",
                                 f"PID {pid}   {p['name']}   (user {p['user']})"])
        if not ok_to_go:
            self.say("Dibatalkan.", "warn")
            return
        ok, text = send_signal(pid, p["name"], sig)
        self.say(text, "ok" if ok else "err")
        log_event(self.args.log_dir, f"{signame} ke PID {pid} ({p['name']}): {text}")

    # ---------------- penggambaran ----------------
    # [ZULAIKA] Menyaring daftar proses berdasarkan nama, PID, atau user
    def filtered(self):
        f = self.filter.lower()
        procs = self.sampler.procs
        if not f:
            return procs
        return [p for p in procs if f in p["name"].lower() or f == str(p["pid"])
                or f in p["user"].lower()]

    # [RIZQI] Menggambar seluruh layar: bar tab, ringkasan, info aplikasi, isi tab, pesan, dan bantuan tombol
    def draw(self):
        scr = self.scr
        scr.erase()
        H, W = scr.getmaxyx()
        if H < 12 or W < 70:
            put(scr, 0, 0, "Terminal terlalu kecil (minimal 70x12).")
            scr.refresh()
            return
        s = self.sampler
        bar = curses.color_pair(CP_BAR)
        put(scr, 0, 0, " " * W, bar)
        x = 1
        for i, name in enumerate(self.TABS):
            attr = (curses.color_pair(CP_TAB) | curses.A_BOLD) if i == self.tab else bar
            put(scr, 0, x, f" {name} ", attr)
            x += len(name) + 3
        # [NAUFAL & RAYHAN] Ringkasan CPU, RAM, dan DISK pada bar atas
        right = f"CPU {s.cpu:.0f}% | RAM {s.mem['percent']:.0f}% | DISK {s.disk_busy:.0f}% "
        put(scr, 0, W - len(right), right, bar | curses.A_BOLD)

        # [RIZQI] Baris info: waktu, interval, status log, jumlah proses, resource aplikasi sendiri
        log_txt = "ON" if self.logger.enabled else "OFF"
        info = (f" {datetime.now():%H:%M:%S} | interval {self.interval}s | log {log_txt} | "
                f"proses {len(s.procs)} | app: CPU {s.self_cpu:.1f}% RAM {fmt_bytes(s.self_rss)} "
                f"sampling {s.sample_ms:.1f}ms")
        if self.filter:
            info += f" | filter '{self.filter}'"
        put(scr, 1, 0, info, curses.A_DIM)

        top, h = 2, H - 4
        [self.view_processes, self.view_performance, self.view_details][self.tab](top, h, W)

        # [NAYLA] Menampilkan pesan status berhasil/gagal (hijau, kuning, merah)
        text, kind, t = self.msg
        if text and time.monotonic() - t < 10:
            cp = {"ok": CP_DISK, "warn": CP_WARN, "err": CP_ERR}[kind]
            put(scr, H - 2, 1, text, curses.color_pair(cp) | curses.A_BOLD)
        # [RIZQI] Teks bantuan tombol untuk tiap tab
        helps = [
            " 1/2/3 tab | Up/Down pilih | c/m/d/n urut | r balik | / cari | Esc reset | +/- interval | l log | q keluar",
            " 1/2/3 tab | +/- interval | l log on/off | q keluar",
            " Up/Down pilih | k SIGTERM | K SIGKILL | c/m/d/n/p/u urut | r balik | / cari | l log | q keluar",
        ]
        put(scr, H - 1, 0, helps[self.tab].ljust(W), bar)
        scr.refresh()

    # [ZULAIKA] Pengurutan baris tabel proses
    def sort_rows(self, rows, key):
        if key in ("name", "user", "state", "pid"):
            rows.sort(key=lambda r: r[key].lower() if isinstance(r[key], str) else r[key],
                      reverse=self.rev)
        else:
            rows.sort(key=lambda r: r[key], reverse=not self.rev)

    # [ZULAIKA] Menggambar tabel (header, total, baris terpilih, scroll); dipakai tab Processes dan Details
    def draw_table(self, y0, h, W, cols, rows, totals):
        """cols: [(judul, lebar|None, kunci_urut, rata)], rows: [{'key','cells':[(teks,attr)]}]"""
        scr = self.scr
        fixed = sum(c[1] for c in cols if c[1])
        widths = [c[1] or max(10, W - 1 - fixed) for c in cols]
        sort_key = self.sort.get(self.tab)
        x = 0
        for (title, _, skey, align), wd in zip(cols, widths):
            label = title
            if skey == sort_key:
                label += (ARROW_UP if self.rev else ARROW_DN) if skey not in ("name", "user", "pid", "state") \
                    else (ARROW_DN if self.rev else ARROW_UP)
            attr = curses.A_BOLD | (curses.A_UNDERLINE if skey == sort_key else 0)
            put(scr, y0, x, f"{label:<{wd}}" if align == "l" else f"{label:>{wd}}", attr)
            x += wd
        x = 0
        for (title, _, skey, align), wd, tot in zip(cols, widths, totals):
            put(scr, y0 + 1, x, f"{tot:<{wd}}" if align == "l" else f"{tot:>{wd}}", curses.A_DIM)
            x += wd

        keys = [r["key"] for r in rows]
        self.cur_keys = keys
        visible = max(1, h - 2)
        sel = self.sel.get(self.tab)
        if sel in keys:
            idx = keys.index(sel)
        else:
            idx = min(self.sel_idx.get(self.tab, 0), len(keys) - 1) if keys else 0
            self.sel[self.tab] = keys[idx] if keys else None
        self.sel_idx[self.tab] = idx
        sc = self.scroll.get(self.tab, 0)
        if idx < sc:
            sc = idx
        elif idx >= sc + visible:
            sc = idx - visible + 1
        sc = max(0, min(sc, max(0, len(rows) - visible)))
        self.scroll[self.tab] = sc

        for i, row in enumerate(rows[sc:sc + visible]):
            y = y0 + 2 + i
            selected = (sc + i) == idx
            if selected:
                put(scr, y, 0, " " * (W - 1), curses.A_REVERSE)
            x = 0
            for (_, _, _, align), wd, (text, attr) in zip(cols, widths, row["cells"]):
                text = text[:wd - 1] if align == "l" else text[:wd]
                cell = f"{text:<{wd}}" if align == "l" else f"{text:>{wd}}"
                put(scr, y, x, cell, curses.A_REVERSE if selected else attr)
                x += wd
        if not rows:
            put(scr, y0 + 3, 2, "(tidak ada proses yang cocok)", curses.A_DIM)

    # [ZULAIKA] Tab 1 Processes: proses dikelompokkan per nama (jumlah, CPU, memori, I/O disk)
    def view_processes(self, y0, h, W):
        s = self.sampler
        groups = {}
        for p in self.filtered():
            g = groups.setdefault(p["name"], {"name": p["name"], "key": p["name"],
                                              "count": 0, "cpu": 0.0, "mem": 0, "io": 0.0})
            g["count"] += 1
            g["cpu"] += p["cpu"]
            g["mem"] += p["mem"]
            g["io"] += p["io"]
        rows = list(groups.values())
        self.sort_rows(rows, self.sort.get(0, "mem"))
        total_mem = s.mem["total"]
        for g in rows:
            g["cells"] = [
                (f"{g['name']} ({g['count']})" if g["count"] > 1 else g["name"], 0),
                (f"{g['cpu']:.1f}%", heat(g["cpu"], 10, 50)),
                (fmt_bytes(g["mem"]), heat(g["mem"] / total_mem * 100, 3, 10)),
                (f"{g['io'] / 1048576:.1f} MB/s", heat(g["io"] / 1048576, 1, 20)),
            ]
        cols = [("Name", None, "name", "l"), ("CPU", 10, "cpu", "r"),
                ("Memory", 12, "mem", "r"), ("Disk", 12, "io", "r")]
        totals = ["Total", f"{s.cpu:.0f}%", f"{s.mem['percent']:.0f}%", f"{s.disk_busy:.0f}%"]
        self.draw_table(y0, h, W, cols, rows, totals)

    # [ZULAIKA] Tab 3 Details: tabel per PID (nama, PID, status, user, CPU, memori, disk); PID dipilih di sini untuk [NAYLA]
    def view_details(self, y0, h, W):
        s = self.sampler
        rows = [dict(p) for p in self.filtered()]
        self.sort_rows(rows, self.sort.get(2, "cpu"))
        total_mem = s.mem["total"]
        for p in rows:
            p["key"] = p["pid"]
            p["cells"] = [
                (p["name"], 0),
                (str(p["pid"]), 0),
                (STATE_NAMES.get(p["state"], p["state"]), 0),
                (p["user"], 0),
                (f"{p['cpu']:.1f}", heat(p["cpu"], 10, 50)),
                (fmt_bytes(p["mem"]), heat(p["mem"] / total_mem * 100, 3, 10)),
                (f"{p['io'] / 1048576:.1f} MB/s", heat(p["io"] / 1048576, 1, 20)),
            ]
        cols = [("Name", None, "name", "l"), ("PID", 8, "pid", "r"),
                ("Status", 12, "state", "r"), ("User", 13, "user", "r"),
                ("CPU", 7, "cpu", "r"), ("Memory", 11, "mem", "r"), ("Disk", 12, "io", "r")]
        totals = [f"{len(rows)} proses", "", "", "", f"{s.cpu:.0f}%",
                  f"{s.mem['percent']:.0f}%", f"{s.disk_busy:.0f}%"]
        self.draw_table(y0, h, W, cols, rows, totals)

    # [NAUFAL & RAYHAN] Menggambar grafik riwayat (dipakai panel CPU, RAM, dan disk)
    def draw_graph(self, y, x, h, w, data, attr):
        vals = list(data)[-w:]
        pad = w - len(vals)
        for i, v in enumerate(vals):
            eighths = int(round(max(0.0, min(100.0, v)) / 100 * h * 8))
            for r in range(h):
                fill = max(0, min(8, eighths - r * 8))
                if fill:
                    put(self.scr, y + h - 1 - r, x + pad + i, BLOCKS[fill], attr)
                elif r == 0:
                    put(self.scr, y + h - 1, x + pad + i, BLOCKS[1], curses.A_DIM)

    # [NAUFAL & RAYHAN] Tab 2 Performance: tiga panel grafik (CPU, Memory, Disk)
    def view_performance(self, y0, h, W):
        s = self.sampler
        ph = h // 3
        if ph < 4:
            put(self.scr, y0, 1, "Perbesar terminal untuk melihat grafik.")
            return
        ninfo = 2 if ph >= 7 else 1
        gw = W - 2
        span = f"riwayat ~{gw * self.interval:.0f} dtk"
        m, d = s.mem, s.disk
        l1, l5, l15 = os.getloadavg()
        # [NAUFAL] Ringkasan penggunaan per core
        cores = "Core: " + "  ".join(f"{i}:{u:.0f}%" for i, u in enumerate(s.cores))
        panels = [
            # [NAUFAL] Panel CPU: persen, model, jumlah core, bar, status, load average, per core
            (f"CPU {s.cpu:.0f}%", f"{s.model[:W - 40]}  ({s.ncpu} core)", s.cpu_hist,
             curses.color_pair(CP_CPU),
             [f"{create_cpu_bar(s.cpu, 30)}  {get_cpu_status(s.cpu)}  Load {l1:.2f} {l5:.2f} {l15:.2f}", cores]),
            # [RAYHAN] Panel RAM: total, digunakan, tersedia, cache, buffers, swap
            (f"MEMORY {m['used'] / 1073741824:.1f}/{m['total'] / 1073741824:.1f} GB ({m['percent']:.0f}%)",
             "RAM", s.mem_hist, curses.color_pair(CP_MEM) | curses.A_BOLD,
             [f"Total {fmt_bytes(m['total'])}   Digunakan {fmt_bytes(m['used'])}   "
              f"Tersedia {fmt_bytes(m['avail'])}",
              f"Cache {fmt_bytes(m['cached'])}   Buffers {fmt_bytes(m['buffers'])}   "
              f"Swap {fmt_bytes(m['swap_used'])}/{fmt_bytes(m['swap_total'])}"]),
            # [RAYHAN] Panel Disk: aktivitas I/O, kapasitas, ruang terpakai, kecepatan baca/tulis
            (f"DISK {s.disk_busy:.0f}% aktivitas", "grafik = aktivitas I/O", s.disk_hist,
             curses.color_pair(CP_DISK),
             [f"Total {fmt_bytes(d['total'])}   Terpakai {fmt_bytes(d['used'])}   "
              f"Tersedia {fmt_bytes(d['free'])}",
              f"Ruang {create_cpu_bar(d['percent'], 20)}   "
              f"Baca {fmt_rate(s.disk_read)}   Tulis {fmt_rate(s.disk_write)}"]),
        ]
        for i, (title, sub, data, attr, info) in enumerate(panels):
            y = y0 + i * ph
            put(self.scr, y, 1, title, attr | curses.A_BOLD)
            put(self.scr, y, 3 + len(title), sub, curses.A_DIM)
            put(self.scr, y, W - len(span) - 1, span, curses.A_DIM)
            gh = ph - 1 - ninfo
            self.draw_graph(y + 1, 1, gh, gw, data, attr)
            for j in range(ninfo):
                put(self.scr, y + 1 + gh + j, 1, info[j])


# ----------------------------------------------------------------------
# Plot dari file log
# ----------------------------------------------------------------------
# [JESICA] Kebutuhan output: membuat grafik PNG dari file log
def plot_log(path):
    try:
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
    except ImportError:
        print("matplotlib belum terpasang. Jalankan: sudo apt install python3-matplotlib")
        return 1
    with open(path) as f:
        if path.endswith((".json", ".jsonl")):
            rows = [json.loads(l) for l in f if l.strip()]
        else:
            rows = list(csv.DictReader(f))
    if not rows:
        print("Log kosong.")
        return 1
    ts = [datetime.strptime(r["timestamp"], "%Y-%m-%d %H:%M:%S") for r in rows]
    series = [("CPU (%)", "cpu_percent"), ("RAM (%)", "ram_percent"),
              ("Disk aktivitas (%)", "disk_busy_percent"), ("Disk terpakai (%)", "disk_percent")]
    fig, axes = plt.subplots(len(series), 1, sharex=True, figsize=(11, 9))
    for ax, (title, key) in zip(axes, series):
        ax.plot(ts, [float(r[key]) for r in rows])
        ax.set_ylabel(title)
        ax.set_ylim(0, 100)
        ax.grid(True, alpha=0.3)
    axes[0].set_title("Hasil Monitoring Resource Sistem")
    fig.autofmt_xdate()
    fig.tight_layout()
    out = os.path.splitext(path)[0] + ".png"
    fig.savefig(out, dpi=110)
    print(f"Grafik disimpan: {out}")
    return 0


# ----------------------------------------------------------------------
# Mode headless (untuk pengujian) dan main
# ----------------------------------------------------------------------
# [NAYLA] Penanganan sinyal aplikasi sendiri (SIGINT/SIGTERM/SIGHUP) agar berhenti dengan rapi
def on_signal(signum, frame):
    global STOP, LAST_SIGNAL
    STOP = True
    LAST_SIGNAL = signal.Signals(signum).name


# [RIZQI] Mode headless: alur pengambilan data dan log tanpa tampilan (untuk pengujian)
def run_headless(args):
    sampler = Sampler()
    logger = Logger(args.log_dir, args.format, args.max_log_mb)
    logger.start()
    sampler.sample()
    end = time.monotonic() + args.duration
    next_t = time.monotonic() + args.interval
    print(f"Headless: interval {args.interval}s, durasi {args.duration}s, log -> {logger.path}")
    while not STOP and time.monotonic() < end:
        while time.monotonic() < next_t and not STOP:
            time.sleep(min(0.05, max(0.0, next_t - time.monotonic())))
        if STOP:
            break
        sampler.sample()
        rec = sampler.record()
        logger.write(rec)
        print(f"{rec['timestamp']} dt={rec['interval_s']:.3f}s CPU={rec['cpu_percent']:5.1f}% "
              f"RAM={rec['ram_percent']:5.1f}% DISK={rec['disk_percent']:5.1f}% "
              f"| app CPU={rec['app_cpu_percent']:.2f}% RSS={rec['app_rss_mb']}MB "
              f"sampling={rec['sample_ms']}ms")
        next_t += args.interval
    logger.stop()


# ----------------------------------------------------------------------
# Pembangkit beban untuk pengujian (--stress)
# ----------------------------------------------------------------------
# [BERSAMA] Pembangkit beban CPU, RAM, dan disk untuk menguji monitoring (bukan bagian desain tertentu)
def _burn_cpu(end):
    x = 0
    while time.time() < end:
        x = (x * 31 + 7) % 1000003


def _hold_memory(mb, end):
    block = b"x" * (1024 * 1024)
    data = [bytearray(block) for _ in range(mb)]      # benar-benar menyentuh memori
    while time.time() < end:
        time.sleep(0.5)
    del data


def _churn_disk(mb, end):
    chunk = os.urandom(1024 * 1024)
    while time.time() < end:
        with tempfile.NamedTemporaryFile(dir=tempfile.gettempdir(), delete=True) as f:
            for _ in range(mb):
                f.write(chunk)
            f.flush()
            os.fsync(f.fileno())


def run_stress(args):
    # [NAYLA] Opsi --ignore-term: proses kebal SIGTERM untuk menguji eskalasi ke SIGKILL
    if args.ignore_term:
        signal.signal(signal.SIGTERM, signal.SIG_IGN)   # diwarisi proses anak
    end = time.time() + args.duration
    jobs = [mp.Process(target=_burn_cpu, args=(end,)) for _ in range(args.stress_cpu)]
    if args.stress_mem:
        jobs.append(mp.Process(target=_hold_memory, args=(args.stress_mem, end)))
    if args.stress_disk:
        jobs.append(mp.Process(target=_churn_disk, args=(args.stress_disk, end)))
    for j in jobs:
        j.start()
    print(f"STRESS PID {os.getpid()} | cpu={args.stress_cpu} mem={args.stress_mem}MB "
          f"disk={args.stress_disk}MB | {args.duration:.0f}s | ignore-term={args.ignore_term}")
    try:
        while time.time() < end:
            time.sleep(0.5)
    except KeyboardInterrupt:
        pass
    for j in jobs:
        j.terminate()
    print("Stress test selesai.")


# [JESICA] Kebutuhan input: opsi baris perintah (interval, log, headless, plot, stress)
def parse_args():
    ap = argparse.ArgumentParser(description="Linux Resource Monitor (CPU, RAM, Disk, Proses)")
    ap.add_argument("-i", "--interval", type=float, default=1.0, help="interval pembaruan (detik)")
    ap.add_argument("--log", action="store_true", help="aktifkan pencatatan log sejak awal")
    ap.add_argument("--format", choices=["csv", "json"], default="csv", help="format log")
    ap.add_argument("--log-dir", default="monitor_logs", help="folder log")
    ap.add_argument("--max-log-mb", type=float, default=5, help="ukuran maks per file log (MB)")
    ap.add_argument("--headless", action="store_true", help="tanpa tampilan, hanya mencatat log")
    ap.add_argument("--duration", type=float, default=30, help="durasi mode headless (detik)")
    ap.add_argument("--plot", metavar="FILE", help="buat grafik PNG dari file log lalu keluar")
    ap.add_argument("--stress", action="store_true", help="mode pembangkit beban (untuk pengujian)")
    ap.add_argument("--stress-cpu", type=int, default=0, help="jumlah proses penghabis CPU")
    ap.add_argument("--stress-mem", type=int, default=0, help="MB memori yang ditahan")
    ap.add_argument("--stress-disk", type=int, default=0, help="MB file yang ditulis berulang")
    ap.add_argument("--ignore-term", action="store_true", help="(stress) abaikan SIGTERM")
    args = ap.parse_args()
    args.interval = max(0.2, args.interval)
    return args


# [RIZQI] Titik masuk: memilih mode (plot / stress / headless / interaktif) dan menyatukan seluruh modul
def main():
    global ENC_UTF, BLOCKS, ARROW_DN, ARROW_UP
    args = parse_args()
    if args.plot:
        sys.exit(plot_log(args.plot))
    if args.stress:
        run_stress(args)
        return
    # [JESICA] Kebutuhan perangkat: program hanya untuk Linux (membaca /proc)
    if not sys.platform.startswith("linux"):
        sys.exit("Program ini hanya untuk Linux (membaca /proc).")

    locale.setlocale(locale.LC_ALL, "")
    ENC_UTF = "utf" in (locale.getpreferredencoding(False) or "").lower()
    if ENC_UTF:
        BLOCKS = " ▁▂▃▄▅▆▇█"
        ARROW_DN, ARROW_UP = "▼", "▲"
    os.environ.setdefault("ESCDELAY", "25")

    # [NAYLA] Mendaftarkan penanganan sinyal aplikasi
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, on_signal)
    log_event(args.log_dir, f"Aplikasi dimulai (PID {os.getpid()}, interval {args.interval}s)")

    # [RIZQI] Pilih mode headless atau tampilan curses
    if args.headless:
        run_headless(args)
    else:
        curses.wrapper(lambda scr: App(scr, args).run())

    # [NAYLA] Mencatat penyebab berhenti (menerima sinyal atau tombol q)
    reason = f"menerima sinyal {LAST_SIGNAL}" if LAST_SIGNAL else "pengguna keluar (q)"
    log_event(args.log_dir, f"Aplikasi berhenti dengan bersih: {reason}")
    print(f"Monitoring dihentikan ({reason}). Log kejadian: {args.log_dir}/monitor_events.log")


if __name__ == "__main__":
    main()
