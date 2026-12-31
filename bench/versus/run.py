"""Fourteen kernels, the same algorithm in C++, Rust and Kaelo: python -B bench/versus/run.py

Builds in a temporary folder, pins every program to one core and keeps the best
of 27 runs. Results must be equal in all three languages.

The flags are the usual ones of a release. Like Rust's, and unlike the default of Kaelo, `--fast` lets `+ - *` wrap; the last
column is Kaelo as it is by default, which stops when a result does not fit. Every compiler is free to inline and sees the same sizes.
Three kernels measure a library more than a compiler: `sort` (Kaelo has its own, written with AVX2), `tree` (its own heap for
small blocks; the others ask the one of the system) and `hash_*` (std::unordered_map must keep its addresses stable).
"""
import ctypes
import math
import os
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from core.clang import ensure_llvm_path  # noqa: E402

ensure_llvm_path()
KERNELS = "sieve matmul sort hash_i64 text nbody max_f64 collatz hash_str heap float_text tree split sort_text".split()
KAELO = [sys.executable, "-B", HERE.parents[1] / "kaelo.py", "build", HERE / "kernels.klo", "--emit=exe"]
BUILD = {
    "C++": ["clang++", "-O3", "-mavx2", "-std=c++20", HERE / "kernels.cpp", "-o"],
    "Rust": ["rustc", "-Copt-level=3", "-Ctarget-feature=+avx2", "-Ccodegen-units=1", "-Cpanic=abort",
             HERE / "kernels.rs", "-o"],
    "Kaelo": [*KAELO, "--fast", "-o"],
    "checked": [*KAELO, "-o"],
}


def pin_to_one_core():
    if os.name == "nt":
        k = ctypes.WinDLL("kernel32")
        k.GetCurrentProcess.restype = ctypes.c_void_p
        k.SetProcessAffinityMask(ctypes.c_void_p(k.GetCurrentProcess()), ctypes.c_size_t(4))
    elif hasattr(os, "sched_setaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def run_with_peak_mb(exe: Path) -> tuple[list[str], float]:
    """Run `exe` and return (stdout tokens, peak RSS in MB)."""
    if os.name == "nt":
        class PMC(ctypes.Structure):
            _fields_ = [("cb", ctypes.c_uint32), ("PageFaultCount", ctypes.c_uint32),
                        ("PeakWorkingSetSize", ctypes.c_size_t), ("WorkingSetSize", ctypes.c_size_t),
                        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t), ("QuotaPagedPoolUsage", ctypes.c_size_t),
                        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t), ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                        ("PagefileUsage", ctypes.c_size_t), ("PeakPagefileUsage", ctypes.c_size_t)]
        proc = subprocess.Popen([str(exe)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        out, err = proc.communicate()
        if proc.returncode != 0:
            raise subprocess.CalledProcessError(proc.returncode, [str(exe)], out, err)
        pmc = PMC(cb=ctypes.sizeof(PMC))
        ok = ctypes.WinDLL("psapi").GetProcessMemoryInfo(ctypes.c_void_p(int(proc._handle)), ctypes.byref(pmc), pmc.cb)
        peak_mb = pmc.PeakWorkingSetSize / (1024 * 1024) if ok else 0.0
        return out.split(), peak_mb
    if hasattr(os, "wait4"):
        with tempfile.TemporaryFile() as out_f, tempfile.TemporaryFile() as err_f:
            proc = subprocess.Popen([str(exe)], stdout=out_f, stderr=err_f)
            _, status, ru = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            out_f.seek(0)
            err_f.seek(0)
            out = out_f.read().decode("utf-8", "replace")
            err = err_f.read().decode("utf-8", "replace")
        if proc.returncode != 0:
            raise subprocess.CalledProcessError(proc.returncode, [str(exe)], out, err)
        peak_mb = ru.ru_maxrss / (1024 * 1024) if sys.platform == "darwin" else ru.ru_maxrss / 1024.0
        return out.split(), peak_mb
    done = subprocess.run([str(exe)], capture_output=True, text=True, check=True)
    return done.stdout.split(), 0.0


def p95(samples: list[float]) -> float:
    s = sorted(samples)
    return s[min(len(s) - 1, math.ceil(0.95 * len(s)) - 1)]


def main():
    rounds = int(os.environ.get("KAELO_BENCH_ROUNDS", "5"))
    with tempfile.TemporaryDirectory() as tmp:
        exes = {}
        for lang, cmd in BUILD.items():
            exes[lang] = Path(tmp) / f"kernels{len(exes)}.exe"
            subprocess.run([*map(str, cmd), str(exes[lang])], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
        pin_to_one_core()
        vals: dict[str, list[str | None]] = {lang: [None] * len(KERNELS) for lang in exes}
        times: dict[str, list[list[float]]] = {lang: [[] for _ in KERNELS] for lang in exes}
        peaks: dict[str, float] = {lang: 0.0 for lang in exes}
        for _ in range(rounds):
            for lang, exe in exes.items():
                out, mb = run_with_peak_mb(exe)
                peaks[lang] = max(peaks[lang], mb)
                for i, name in enumerate(KERNELS):
                    val, ms = out[2 * i], float(out[2 * i + 1])
                    if vals[lang][i] is not None and vals[lang][i] != val:
                        sys.exit(f"{name} ({lang}): results differ across runs: {vals[lang][i]} vs {val}")
                    vals[lang][i] = val
                    times[lang][i].append(ms)
    print(f"{'ms (min)':9}" + "".join(f"{lang:>9}" for lang in exes) + "   checked/C++  checked/Rust  med(chk)  p95(chk)")
    for i, name in enumerate(KERNELS):
        if len({v[i] for v in vals.values()}) != 1:
            sys.exit(f"{name}: results differ: {[v[i] for v in vals.values()]}")
        c, r, fast, checked = (min(times[lang][i]) for lang in exes)
        med_c, p95_c = statistics.median(times["checked"][i]), p95(times["checked"][i])
        print(f"{name:9}{c:9.2f}{r:9.2f}{fast:9.2f}{checked:9.2f}{checked / c:13.2f}x{checked / r:13.2f}x{med_c:10.2f}{p95_c:10.2f}")
    if any(peaks.values()):
        print("peak RAM (MB): " + ", ".join(f"{lang}={peaks[lang]:.1f}" for lang in exes))


if __name__ == "__main__":
    main()
