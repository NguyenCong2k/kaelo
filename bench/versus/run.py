"""Fourteen kernels, the same algorithm in C++, Rust and Kaelo: python -B bench/versus/run.py

Builds in a temporary folder, pins every program to one core and keeps the best
of 27 runs. Results must be equal in all three languages.

The flags are the usual ones of a release. Like Rust's, and unlike the default of Kaelo, `--fast` lets `+ - *` wrap; the last
column is Kaelo as it is by default, which stops when a result does not fit. Every compiler is free to inline and sees the same sizes.
Three kernels measure a library more than a compiler: `sort` (Kaelo has its own, written with AVX2), `tree` (its own heap for
small blocks; the others ask the one of the system) and `hash_*` (std::unordered_map must keep its addresses stable).
"""
import ctypes
import os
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


def main():
    with tempfile.TemporaryDirectory() as tmp:
        exes = {}
        for lang, cmd in BUILD.items():
            exes[lang] = Path(tmp) / f"kernels{len(exes)}.exe"
            subprocess.run([*map(str, cmd), str(exes[lang])], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
        pin_to_one_core()
        best = {lang: [(None, float("inf"))] * len(KERNELS) for lang in exes}
        for _ in range(3):
            for lang, exe in exes.items():
                out = subprocess.run([str(exe)], capture_output=True, text=True, check=True).stdout.split()
                for i, name in enumerate(KERNELS):
                    val, ms = out[2 * i], float(out[2 * i + 1])
                    old_val, old_ms = best[lang][i]
                    if old_val is not None and old_val != val:
                        sys.exit(f"{name} ({lang}): results differ across runs: {old_val} vs {val}")
                    best[lang][i] = (val, min(old_ms, ms))
    print(f"{'ms':9}" + "".join(f"{lang:>9}" for lang in best) + "   checked/C++  checked/Rust")
    for i, name in enumerate(KERNELS):
        if len({rows[i][0] for rows in best.values()}) != 1:
            sys.exit(f"{name}: results differ: {[rows[i][0] for rows in best.values()]}")
        c, r, _fast, checked = (rows[i][1] for rows in best.values())
        print(f"{name:9}{c:9.2f}{r:9.2f}{_fast:9.2f}{checked:9.2f}{checked / c:13.2f}x{checked / r:13.2f}x")


if __name__ == "__main__":
    main()
