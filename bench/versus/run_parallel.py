"""Four multi-core kernels, the same algorithm in C++, Rust and Kaelo: python -B bench/versus/run_parallel.py

Builds in a temporary folder, uses all hardware threads in every language, and keeps the best of 27 runs.
Results must be equal in all three languages.

On Windows, C++ and Rust disable EcoQoS power throttling on their worker threads just as Kaelo's runtime does,
so all three languages run on all P-cores and E-cores fairly.
"""
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from core.clang import ensure_llvm_path  # noqa: E402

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
    with tempfile.TemporaryDirectory() as tmp:
        exes = {}
        for lang, cmd in BUILD.items():
            exes[lang] = Path(tmp) / f"parallel{len(exes)}.exe"
            subprocess.run([*map(str, cmd), str(exes[lang])], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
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
