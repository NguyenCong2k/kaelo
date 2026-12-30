"""Four multi-core kernels, the same algorithm in C++, Rust and Kaelo: python -B bench/versus/run_parallel.py

Builds in a temporary folder, uses all hardware threads in every language, and keeps the best of 27 runs.
Results must be equal in all three languages.

On Windows, C++ and Rust disable EcoQoS power throttling on their worker threads just as Kaelo's runtime does,
so all three languages run on all P-cores and E-cores fairly.
"""
import os
import statistics
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
sys.path.insert(0, str(HERE))
from core.clang import ensure_llvm_path  # noqa: E402
from run import p95, run_with_peak_mb  # noqa: E402

ensure_llvm_path()
KERNELS = "matmul nbody primes blur".split()
KAELO = [sys.executable, "-B", HERE.parents[1] / "kaelo.py", "build", HERE / "parallel.klo", "--emit=exe"]
BUILD = {
    "C++": ["clang++", "-O3", "-mavx2", "-fno-math-errno", "-std=c++20", HERE / "parallel.cpp", "-o"],
    "Rust": ["rustc", "-Copt-level=3", "-Ctarget-feature=+avx2", "-Ccodegen-units=1", "-Cpanic=abort",
             HERE / "parallel.rs", "-o"],
    "Kaelo": [*KAELO, "--fast", "-o"],
    "checked": [*KAELO, "-o"],
}


def main():
    rounds = int(os.environ.get("KAELO_BENCH_ROUNDS", "5"))
    with tempfile.TemporaryDirectory() as tmp:
        exes = {}
        for lang, cmd in BUILD.items():
            exes[lang] = Path(tmp) / f"parallel{len(exes)}.exe"
            subprocess.run([*map(str, cmd), str(exes[lang])], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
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
