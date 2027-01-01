"""Phase 11 benchmark: check/build/run time, memory, MIR coverage and cache stats.

Run: python -B bench/phase11_bench.py
Uses one representative source and the same host/flags for every measurement.
"""
from __future__ import annotations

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


def _median_run(exe: Path, repeats: int = 5):
    times = []
    out = None
    for _ in range(repeats):
        start = time.perf_counter()
        done = subprocess.run([str(exe)], capture_output=True, text=True, encoding="utf-8", timeout=120)
        times.append(time.perf_counter() - start)
        out = (done.returncode, done.stdout, done.stderr)
    return statistics.median(times), out


def main() -> int:
    folder = Path(tempfile.mkdtemp(prefix="kaelo-phase11-"))
    source = folder / "bench.klo"
    source.write_text(SOURCE, encoding="utf-8", newline="\n")
    target = host_target() or ("win64" if os.name == "nt" else "linux64")
    exe_suffix = ".exe" if os.name == "nt" else ".out"

    # 1) check (parse + sema) time and memory.
    bounds_proof.clear_analysis_cache()
    tracemalloc.start()
    t0 = time.perf_counter()
    checked = Front(str(source)).read(mode="release", target=target)
    check_s = time.perf_counter() - t0
    _cur, peak_check = tracemalloc.get_traced_memory()
    tracemalloc.stop()

    # 2) Python codegen (IR) time with pilot and AST, decision/pilot stats.
    typed, errors = check(SOURCE)
    assert not errors, [d.message for d in errors]
    # Warm lazy imports/caches once so both measurements include only codegen work.
    _wcfg = BuildConfig(target=target, profile="release", checked=True, clang_flags=(), mir_pilot=True)
    _wplan, _wd, _wc = plan_contracts(typed, "exe", False, False, _wcfg)
    generate(typed, _wcfg, contract_plan=_wplan)
    bounds_proof.clear_analysis_cache()
    ir_results = {}
    for pilot in (True, False):
        cfg = BuildConfig(target=target, profile="release", checked=True, clang_flags=(), mir_pilot=pilot)
        plan, _doubts, _calls = plan_contracts(typed, "exe", False, False, cfg)
        bounds_proof.clear_analysis_cache()
        before_builds = bounds_proof.analysis_cache_info()["builds"]
        tracemalloc.start()
        t0 = time.perf_counter()
        text, wrong, result = generate(typed, cfg, contract_plan=plan)
        dt = time.perf_counter() - t0
        _cur, peak = tracemalloc.get_traced_memory()
        tracemalloc.stop()
        assert not wrong, wrong
        report = result.decision_log.report(cfg)
        ir_results["pilot" if pilot else "ast"] = {
            "ir_generate_ms": round(dt * 1000, 2),
            "peak_events_mb": round(peak / (1024 * 1024), 2),
            "ir_chars": len(text),
            "pilot_mir_functions": sum(1 for v in result.pilot.values() if v == "mir"),
            "pilot_fallback_functions": sum(1 for v in result.pilot.values() if v != "mir"),
            "pilot_reasons": {k: v for k, v in result.pilot.items() if v != "mir"},
            "analysis_builds": bounds_proof.analysis_cache_info()["builds"] - before_builds,
            "decision_checks": len(report["checks"]),
            "cache_stats": bounds_proof.analysis_cache_info(),
        }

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
        "source_functions": len(typed.functions),
        "check_ms": round(check_s * 1000, 2),
        "check_peak_mb": round(peak_check / (1024 * 1024), 2),
        "ir": ir_results,
        "native": native,
        "analysis_cache_after": bounds_proof.analysis_cache_info(),
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
