"""Audit which functions the MIR pilot emits and why the rest fall back to AST.

Run: python -B bench/pilot_audit.py [FILE ...]
Default corpus: tests/samples/*.klo and tests/programs/*.klo.
"""
from __future__ import annotations

import collections
import json
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]


def audit(paths: list[Path]) -> dict:
    from codegen import generate
    from core.config import BuildConfig
    from core.layout import host_target
    from sema.names.prelude import of_library
    from tools.compile import plan_contracts
    from tools.front import Front

    target = host_target() or ("win64" if os.name == "nt" else "linux64")
    groups = {name: {"functions": 0, "mir": 0, "fallback": 0} for name in ("library", "user")}
    reasons = {name: collections.Counter() for name in ("library", "user")}
    failed = []
    for path in paths:
        try:
            checked = Front(str(path)).read(mode="release", target=target)
            typed = checked.typed
            cfg = BuildConfig(target=target, profile="release", checked=True, clang_flags=(), mir_pilot=True,
                              gpu=bool(checked.context.metadata.get("gpu_enabled", False)))
            plan, _doubts, _calls = plan_contracts(typed, "exe", False, False, cfg)
            _text, wrong, result = generate(typed, cfg, contract_plan=plan)
            if wrong:
                failed.append({"file": str(path), "error": [d.message for d in wrong][:2]})
                continue
        except Exception as wrong:  # noqa: BLE001 - an audit reports every unreadable file
            failed.append({"file": str(path), "error": f"{type(wrong).__name__}: {str(wrong)[:200]}"})
            continue
        for name, status in result.pilot.items():
            group = "library" if of_library(typed.functions[name].ast.span) else "user"
            groups[group]["functions"] += 1
            if status == "mir":
                groups[group]["mir"] += 1
            else:
                groups[group]["fallback"] += 1
                reasons[group][status] += 1
    total = sum(g["functions"] for g in groups.values())
    mir = sum(g["mir"] for g in groups.values())
    return {
        "files": len(paths),
        "files_failed": len(failed),
        "failures": failed[:10],
        "functions": total,
        "mir": mir,
        "fallback": total - mir,
        "mir_ratio": round(mir / total, 4) if total else 0.0,
        "groups": groups,
        "reasons": {group: dict(counter.most_common()) for group, counter in reasons.items()},
    }


def main(argv: list[str] | None = None) -> int:
    argv = sys.argv[1:] if argv is None else argv
    if argv:
        paths = [Path(a) for a in argv]
    else:
        paths = sorted((ROOT / "tests" / "samples").glob("*.klo")) + sorted((ROOT / "tests" / "programs").glob("*.klo"))
    print(json.dumps(audit(paths), indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
