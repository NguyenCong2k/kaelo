"""Phase 11 benchmark: check/build/run time, memory, RSS, MIR coverage, cache stats and corpus.

Run: python -B bench/phase11_bench.py [--repeats N] [--corpus] [--corpus-repeats N]
Uses one representative source and the same host/flags for every measurement; `--corpus` adds
compile-time over tests/samples + tests/programs.  Python timings are medians of untraced runs
with the analysis cache cleared before each run; peak traced memory is measured separately so
tracemalloc overhead does not distort timings.
"""
from __future__ import annotations

import argparse
import collections
import json
import os
import statistics
import subprocess
import sys
import tempfile
import time
import tracemalloc
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from cases import check  # noqa: E402
from codegen import generate  # noqa: E402
from core.config import BuildConfig  # noqa: E402
from core.layout import host_target  # noqa: E402
from mir import bounds_proof  # noqa: E402
from tools.compile import compile_program, plan_contracts  # noqa: E402
from tools.front import Front  # noqa: E402

SOURCE = """fn half(x: int) -> int { x / 2 }
fn add(a: int, b: int) -> int { a + b }
fn calc(x: int) -> int { add(x, 2) * 2 }
fn apply(x: int) -> int { let f = half
  f(x) }
fn checked(n: int) -> int
  require n >= 0
  ensure result == n + 1
{ n + 1 }
fn sum_slice(v: Slice[int]) -> int {
  var s = 0
  for i in 0..v.len { s += v[i] }
  s
}
fn takes_vec(v: [int]) -> int { v.len as int }
struct Pair { x: int
  y: int
  fn total() -> int { self.x + self.y } }
enum Mode { Plain
  Scaled(int) }
fn mode_apply(m: Mode, v: int) -> int { match m { Mode.Plain => v, Mode.Scaled(k) => v * k } }
fn pair_total(p: Pair) -> int { p.total() }
fn array_total(n: int) -> int { var a: [int; 4] = [1, 2, 3, 4]
  a[1] = n
  var s = 0
  for x in a { s += x }
  s + (a.last() ?? 0) }
fn main() -> int { calc(5) + apply(9) + checked(3) + sum_slice([1, 2, 3])
  + pair_total(Pair { x: 4, y: 5 }) + mode_apply(Mode.Scaled(3), 6) + array_total(7) }
"""


def _peak_rss_mb() -> float:
    """Process high-water resident set; on Windows through psapi, elsewhere through getrusage."""
    if os.name == "nt":
        try:
            import ctypes
            from ctypes import wintypes

            class Counters(ctypes.Structure):
                _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD),
                            ("PeakWorkingSetSize", ctypes.c_size_t), ("WorkingSetSize", ctypes.c_size_t),
                            ("QuotaPeakPagedPoolUsage", ctypes.c_size_t), ("QuotaPagedPoolUsage", ctypes.c_size_t),
                            ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t), ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                            ("PagefileUsage", ctypes.c_size_t), ("PeakPagefileUsage", ctypes.c_size_t)]

            kernel32, psapi = ctypes.windll.kernel32, ctypes.windll.psapi
            kernel32.GetCurrentProcess.restype = wintypes.HANDLE
            psapi.GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.c_void_p, wintypes.DWORD]
            psapi.GetProcessMemoryInfo.restype = wintypes.BOOL
            counters = Counters()
            counters.cb = ctypes.sizeof(counters)
            if psapi.GetProcessMemoryInfo(kernel32.GetCurrentProcess(), ctypes.byref(counters), counters.cb):
                return round(counters.PeakWorkingSetSize / (1024 * 1024), 2)
        except Exception:
            pass
        return 0.0
    try:
        import resource
        peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return round(peak / (1024 * 1024 if os.uname().sysname == "Darwin" else 1024), 2)
    except Exception:
        return 0.0


def _median_ms(values: list[float]) -> float:
    return round(statistics.median(values) * 1000, 2)


def _median_run(exe: Path, repeats: int = 5):
    times = []
    out = None
    for _ in range(repeats):
        start = time.perf_counter()
        done = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=120)
        times.append(time.perf_counter() - start)
        out = (done.returncode, done.stdout, done.stderr)
    return statistics.median(times), out


def _ir_report(typed, target: str, pilot: bool, repeats: int) -> dict:
    cfg = BuildConfig(target=target, profile="release", checked=True, clang_flags=(), mir_pilot=pilot)
    plan, _doubts, _calls = plan_contracts(typed, "exe", False, False, cfg)
    bounds_proof.clear_analysis_cache()
    generate(typed, cfg, contract_plan=plan)  # warm lazy imports/caches once
    times, builds, analysis_hits, certificate_hits = [], [], [], []
    for _ in range(repeats):
        bounds_proof.clear_analysis_cache()
        before = bounds_proof.analysis_cache_info()
        t0 = time.perf_counter()
        text, wrong, result = generate(typed, cfg, contract_plan=plan)
        dt = time.perf_counter() - t0
        after = bounds_proof.analysis_cache_info()
        assert not wrong, wrong
        times.append(dt)
        builds.append(after["builds"] - before["builds"])
        analysis_hits.append(after["analysis_hits"] - before["analysis_hits"])
        certificate_hits.append(after["certificate_hits"] - before["certificate_hits"])
    bounds_proof.clear_analysis_cache()
    tracemalloc.start()
    t0 = time.perf_counter()
    text, wrong, result = generate(typed, cfg, contract_plan=plan)
    traced_s = time.perf_counter() - t0
    _cur, peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    assert not wrong, wrong
    report = result.decision_log.report(cfg)
    return {
        "ir_generate_ms": _median_ms(times),
        "ir_generate_min_ms": round(min(times) * 1000, 2),
        "ir_generate_traced_ms": round(traced_s * 1000, 2),
        "peak_events_mb": round(peak / (1024 * 1024), 2),
        "ir_chars": len(text),
        "pilot_mir_functions": sum(1 for v in result.pilot.values() if v == "mir"),
        "pilot_fallback_functions": sum(1 for v in result.pilot.values() if v != "mir"),
        "pilot_reasons": {k: v for k, v in result.pilot.items() if v != "mir"},
        "analysis_builds": int(statistics.median(builds)),
        "analysis_hits": int(statistics.median(analysis_hits)),
        "certificate_hits": int(statistics.median(certificate_hits)),
        "decision_checks": len(report["checks"]),
        "cache_stats": bounds_proof.analysis_cache_info(),
    }


def _corpus_report(target: str, repeats: int) -> dict:
    from sema.names.prelude import of_library

    files = sorted((ROOT / "tests" / "samples").glob("*.klo")) + sorted((ROOT / "tests" / "programs").glob("*.klo"))
    loaded = []
    t0 = time.perf_counter()
    for path in files:
        try:
            loaded.append((path, Front(str(path)).read(mode="release", target=target)))
        except Exception:
            continue
    front_ms = round((time.perf_counter() - t0) * 1000, 2)
    prepared = {"pilot": [], "ast": []}
    for path, checked in loaded:
        typed = checked.typed
        for key, pilot in (("pilot", True), ("ast", False)):
            cfg = BuildConfig(target=target, profile="release", checked=True, clang_flags=(), mir_pilot=pilot,
                              gpu=bool(checked.context.metadata.get("gpu_enabled", False)))
            plan, _doubts, _calls = plan_contracts(typed, "exe", False, False, cfg)
            prepared[key].append((path, checked, cfg, plan))
    out = {"files": len(files), "files_loaded": len(loaded), "front_total_ms": front_ms, "repeats": repeats}
    for key in ("pilot", "ast"):
        times, builds, analysis_hits, certificate_hits = [], [], [], []
        chars = funcs = mir = failed = 0
        reasons = collections.Counter()
        bounds_proof.clear_analysis_cache()
        for _ in range(repeats):
            bounds_proof.clear_analysis_cache()
            before = bounds_proof.analysis_cache_info()
            t0 = time.perf_counter()
            chars = funcs = mir = failed = 0
            reasons = collections.Counter()
            for path, checked, cfg, plan in prepared[key]:
                text, wrong, result = generate(checked.typed, cfg, contract_plan=plan)
                if wrong:
                    failed += 1
                    continue
                chars += len(text)
                funcs += len(result.pilot)
                for name, status in result.pilot.items():
                    if status == "mir":
                        mir += 1
                    elif key == "pilot":
                        reasons[status] += 1
            dt = time.perf_counter() - t0
            after = bounds_proof.analysis_cache_info()
            times.append(dt)
            builds.append(after["builds"] - before["builds"])
            analysis_hits.append(after["analysis_hits"] - before["analysis_hits"])
            certificate_hits.append(after["certificate_hits"] - before["certificate_hits"])
        entry = {
            "ir_generate_total_ms": _median_ms(times),
            "ir_chars": chars,
            "functions": funcs,
            "failed_files": failed,
            "analysis_builds": int(statistics.median(builds)),
            "analysis_hits": int(statistics.median(analysis_hits)),
            "certificate_hits": int(statistics.median(certificate_hits)),
        }
        if key == "pilot":
            library = sum(1 for path, checked, _cfg, _plan in prepared[key]
                          for name in checked.typed.functions if of_library(checked.typed.functions[name].ast.span))
            entry.update({
                "mir": mir,
                "fallback": funcs - mir,
                "mir_ratio": round(mir / funcs, 4) if funcs else 0.0,
                "library_functions_in_typed": library,
                "top_reasons": dict(reasons.most_common(12)),
            })
        out[key] = entry
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeats", type=int, default=5, help="timed repeats for check and per-source IR generation")
    parser.add_argument("--corpus", action="store_true", help="also time IR generation across tests/samples + tests/programs")
    parser.add_argument("--corpus-repeats", type=int, default=1, help="passes for the corpus section")
    ns = parser.parse_args(argv)
    repeats = max(1, ns.repeats)
    folder = Path(tempfile.mkdtemp(prefix="kaelo-phase11-"))
    source = folder / "bench.klo"
    source.write_text(SOURCE, encoding="utf-8", newline="\n")
    target = host_target() or ("win64" if os.name == "nt" else "linux64")
    exe_suffix = ".exe" if os.name == "nt" else ".out"

    # 1) check (parse + sema): one cold traced run for peak memory, then median of warm repeats.
    bounds_proof.clear_analysis_cache()
    tracemalloc.start()
    t0 = time.perf_counter()
    checked = Front(str(source)).read(mode="release", target=target)
    check_cold_s = time.perf_counter() - t0
    _cur, peak_check = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    check_times = []
    for _ in range(repeats):
        t0 = time.perf_counter()
        Front(str(source)).read(mode="release", target=target)
        check_times.append(time.perf_counter() - t0)

    # 2) Python codegen (IR) time with pilot and AST, decision/pilot stats and cache hits.
    typed, errors = check(SOURCE)
    assert not errors, [d.message for d in errors]
    ir_results = {"pilot": _ir_report(typed, target, True, repeats),
                  "ast": _ir_report(typed, target, False, repeats)}

    # 3) native builds + run time (debug/release x pilot/AST).
    native = {}
    for profile in ("debug", "release"):
        for pilot in (True, False):
            out = folder / f"bench_{profile}_{'pilot' if pilot else 'ast'}{exe_suffix}"
            t0 = time.perf_counter()
            checked = Front(str(source)).read(mode=profile, target=target)
            build_s = time.perf_counter() - t0
            t0 = time.perf_counter()
            compile_program(checked, out, "exe", target=target, profile=profile, mir_pilot=pilot)
            compile_s = time.perf_counter() - t0
            run_s, outcome = _median_run(out)
            native[f"{profile}_{'pilot' if pilot else 'ast'}"] = {
                "front_build_ms": round(build_s * 1000, 2),
                "compile_ms": round(compile_s * 1000, 2),
                "run_median_ms": round(run_s * 1000, 2),
                "outcome": outcome,
            }

    report = {
        "repeats": repeats,
        "source_functions": len(typed.functions),
        "check_ms": _median_ms(check_times),
        "check_cold_ms": round(check_cold_s * 1000, 2),
        "check_peak_mb": round(peak_check / (1024 * 1024), 2),
        "ir": ir_results,
        "native": native,
        "analysis_cache_after": bounds_proof.analysis_cache_info(),
    }
    if ns.corpus:
        report["corpus"] = _corpus_report(target, max(1, ns.corpus_repeats))
    report["process_peak_rss_mb"] = _peak_rss_mb()
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
