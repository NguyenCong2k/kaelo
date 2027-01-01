"""Phase 6 evidence benchmark: verify cost with and without bounds evidence.

Run:
    python -B bench/phase6_evidence_bench.py

Compares:
  * a function whose MIR carries only unproven evidence (no CFG certificate
    needed): validate_evidence / verify_program must not build a CFG analysis;
  * the same shape forced through the former unconditional analysis path;
  * a function with one proven certificate and 12 check sites sharing one
    analysis, cold and warm.
"""
from __future__ import annotations

import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from cases import check  # noqa: E402
from mir import lower_program, verify_program  # noqa: E402
from mir import bounds_proof  # noqa: E402


def _median(values):
    ordered = sorted(values)
    return ordered[len(ordered) // 2]


def _time(fn, repeats=30):
    samples = []
    out = None
    for _ in range(repeats):
        start = time.perf_counter()
        out = fn()
        samples.append(time.perf_counter() - start)
    return _median(samples), out


def main() -> int:
    read_src = "fn read(v: Slice[int], i: usize) -> int { v[i] }\n"
    typed, errors = check(read_src)
    assert not errors, [d.message for d in errors]
    program = lower_program(typed, ["read"])
    fn = program.function("read")
    evidence = {site: dict(pairs) for site, pairs in fn.check_evidence}
    assert evidence and all(f["status"] == "unproven" for f in evidence.values())
    zero = {site: {} for site in ()}

    # 1) No evidence needed: validate/verify must not build a CFG analysis.
    bounds_proof.clear_analysis_cache()
    before = bounds_proof.analysis_cache_info()["builds"]
    t_empty, _ = _time(lambda: bounds_proof.validate_evidence(fn, zero), 200)
    t_unproven, _ = _time(lambda: bounds_proof.validate_evidence(fn, evidence), 200)
    verify_program(program)
    after = bounds_proof.analysis_cache_info()["builds"]
    new_builds = after - before

    # 2) Former behavior (forced analysis) for the same unproven function.
    forced_samples = []
    for _ in range(15):
        bounds_proof.clear_analysis_cache()
        start = time.perf_counter()
        bounds_proof._analysis_for(fn)
        bounds_proof.validate_evidence(fn, evidence)
        forced_samples.append(time.perf_counter() - start)
    t_forced = _median(forced_samples)

    # 3) Function with a proven certificate and 12 indexed checks in one loop.
    terms = " + ".join("v[i]" for _ in range(12))
    loop_src = (
        "fn sum(v: Slice[int]) -> int {\n"
        "  var s = 0\n"
        f"  for i in 0..v.len {{ s += {terms} }}\n"
        "  s\n"
        "}\n"
    )
    ltyped, errors = check(loop_src)
    assert not errors, [d.message for d in errors]
    lprogram = lower_program(ltyped, ["sum"])
    lfn = lprogram.function("sum")
    levidence = {site: dict(pairs) for site, pairs in lfn.check_evidence}
    proven = [site for site, facts in levidence.items() if facts["status"] == "proven_sema"]
    assert len(proven) == 12, (len(proven), levidence)
    sites = [(site, levidence[site]) for site in proven]

    bounds_proof.clear_analysis_cache()
    before = bounds_proof.analysis_cache_info()["builds"]
    start = time.perf_counter()
    bounds_proof.validate_evidence(lfn, levidence)
    t_cold = time.perf_counter() - start
    cold_builds = bounds_proof.analysis_cache_info()["builds"] - before
    warm_samples = []
    for _ in range(200):
        start = time.perf_counter()
        bounds_proof.validate_evidence(lfn, levidence)
        warm_samples.append(time.perf_counter() - start)
    t_warm = _median(warm_samples)
    start = time.perf_counter()
    ok = all(bounds_proof.certified_site(lfn, site, facts) for site, facts in sites)
    t_cert = time.perf_counter() - start
    assert ok

    report = {
        "without_evidence": {
            "validate_empty_ms": round(t_empty * 1000, 4),
            "validate_unproven_ms": round(t_unproven * 1000, 4),
            "verify_program_builds": new_builds,
            "forced_old_analysis_ms": round(t_forced * 1000, 4),
        },
        "with_evidence": {
            "sites": len(proven),
            "cold_ms": round(t_cold * 1000, 4),
            "warm_ms": round(t_warm * 1000, 4),
            "cold_builds": cold_builds,
            "certified_site_12_ms": round(t_cert * 1000, 4),
        },
    }
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
