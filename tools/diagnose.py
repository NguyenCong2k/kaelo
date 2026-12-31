"""kaelo diagnose: single-shot verification, counterexample shrinking, and causal slice replay."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path

from tools.check import examine_with_state
from tools.report import Refused, print_json
from tools.trace import replay_slice


def _replay_finding(checked, raw_f, trace_limit: int) -> dict | None:
    if raw_f is None or not raw_f.target_fn or raw_f.raw_args is None:
        return None
    if raw_f.target_fn not in checked.typed.functions:
        return None
    try:
        return replay_slice(checked, raw_f.target_fn, raw_f.raw_args, slice_target="error", limit=trace_limit)
    except Exception as exc:
        return {"complete": False, "truncated": True, "lines": [], "steps": [], "error": str(exc)}


def diagnose_file(file: str, *, fn_filter: str | None = None, limit: int = 5, trace_limit: int = 40,
                  project: str | None = None, include_dirs=(), enable_exts=(), disable_exts=()) -> dict:
    """Run check + counterexample refutation + in-process causal trace slicing in one structured JSON payload."""
    src_path = Path(file)
    revision = sha256(src_path.read_bytes()).hexdigest()[:16] if src_path.is_file() else ""
    try:
        report, checked, wrong = examine_with_state(
            file, project, include_dirs, copies=False, remember=True, enable=enable_exts, disable=disable_exts
        )
    except Refused as stopped:
        return {
            "ok": False,
            "status": "compile_error",
            "file": str(file),
            "source_revision": revision,
            "summary": {"proven": 0, "counterexamples": 0, "unproven": 0, "vacuous": 0, "holes": 0},
            "findings": [],
            "holes": [],
            "diagnostics": [d.to_dict() for d in stopped.diagnostics],
        }

    raw_by_key: dict[tuple[str, int, str], object] = {}
    for fn_name, pairs in wrong.items():
        for promise, finding in pairs:
            raw_by_key[(fn_name, promise.line, promise.text)] = finding

    counterexamples = []
    unproven = []
    proven_count = 0
    vacuous_count = 0

    for fn in report["functions"]:
        fn_name = fn["name"]
        if fn_filter and fn_filter not in fn_name:
            continue
        for kind, entries in (("ensure", fn["ensure"]), ("call", fn["calls"])):
            for p in entries:
                reason = p.get("reason", "proven" if p["proven"] else "not_proven")
                bad = p.get("wrong_for")
                contract_text = f"ensure {p['text']}" if kind == "ensure" else p["text"]
                if bad is not None:
                    raw_f = raw_by_key.get((fn_name, p["line"], p["text"]))
                    item = {
                        "status": "counterexample",
                        "function": fn_name,
                        "contract": contract_text,
                        "line": p["line"],
                        **({"obligation_id": p["obligation_id"]} if p.get("obligation_id") else {}),
                        "call": bad["call"],
                        "arguments": bad.get("arguments", []),
                        "args_text": bad.get("args_text", ""),
                        "problem": bad["problem"],
                        "certain": bad["certain"],
                        "confirmed": bad.get("confirmed", True),
                        "shrunk": bad.get("shrunk", False),
                        "_raw": raw_f,
                    }
                    if "actual" in bad:
                        item["actual"] = bad["actual"]
                    counterexamples.append(item)
                elif p["proven"] and reason in ("vacuous_require", "unreachable_return"):
                    vacuous_count += 1
                    item = {
                        "status": reason,
                        "function": fn_name,
                        "contract": contract_text,
                        "line": p["line"],
                        **({"obligation_id": p["obligation_id"]} if p.get("obligation_id") else {}),
                    }
                    if "hint" in p:
                        item["hint"] = p["hint"]
                    unproven.append(item)
                elif p["proven"]:
                    proven_count += 1
                else:
                    item = {
                        "status": reason,
                        "function": fn_name,
                        "contract": contract_text,
                        "line": p["line"],
                        **({"obligation_id": p["obligation_id"]} if p.get("obligation_id") else {}),
                    }
                    if "hint" in p:
                        item["hint"] = p["hint"]
                    unproven.append(item)

    for imp in report.get("imported_broken", ()):
        fn_name = imp["function"]
        if fn_filter and fn_filter not in fn_name:
            continue
        bad = imp["wrong_for"]
        raw_f = raw_by_key.get((fn_name, imp["line"], imp["text"]))
        item = {
            "status": "counterexample",
            "file": imp["file"],
            "function": fn_name,
            "contract": imp["text"],
            "line": imp["line"],
            **({"obligation_id": imp["obligation_id"]} if imp.get("obligation_id") else {}),
            "call": bad["call"],
            "arguments": bad.get("arguments", []),
            "args_text": bad.get("args_text", ""),
            "problem": bad["problem"],
            "certain": bad["certain"],
            "confirmed": bad.get("confirmed", True),
            "shrunk": bad.get("shrunk", False),
            "_raw": raw_f,
        }
        if "actual" in bad:
            item["actual"] = bad["actual"]
        counterexamples.append(item)

    counterexamples.sort(key=lambda item: (not item["certain"], item["line"]))
    replayed = 0
    for item in counterexamples:
        raw_f = item.pop("_raw", None)
        if replayed < limit:
            trace = _replay_finding(checked, raw_f, trace_limit)
            if trace is not None:
                item["trace"] = trace
                replayed += 1

    findings = [*counterexamples, *unproven]
    holes = report["holes"]
    status = (
        "counterexample" if report["broken"] or any(c["certain"] for c in counterexamples)
        else "holes" if holes
        else "unproven" if unproven or counterexamples
        else "proven"
    )
    return {
        "ok": report["ok"],
        "status": status,
        "file": report["file"],
        "source_revision": report.get("source_revision", revision),
        "summary": {
            "proven": proven_count,
            "counterexamples": len(counterexamples),
            "unproven": len(unproven) - vacuous_count,
            "vacuous": vacuous_count,
            "holes": len(holes),
        },
        "findings": findings,
        "holes": holes,
        "diagnostics": [],
    }


def diagnose(ns) -> int:
    result = diagnose_file(
        ns.file,
        fn_filter=ns.fn,
        limit=ns.limit,
        trace_limit=ns.trace_limit,
        project=ns.project_path,
        include_dirs=ns.include_dirs,
        enable_exts=ns.enable_exts,
        disable_exts=ns.disable_exts,
    )
    print_json(result)
    return int(not result["ok"])
