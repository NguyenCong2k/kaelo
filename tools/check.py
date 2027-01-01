"""kaelo check: every mistake that can be found without running the program."""
from __future__ import annotations

from functools import partial
from hashlib import sha256
from pathlib import Path

from core.tree import replace
from sema.facts.effects import reached, what_runs
from sema.names.prelude import of_library
from sema.types.contracts import contract_hash
from sema.types.holes import holes_of
from sema.owners.ownership import whole_copies
from tools.front import Front
from tools.prove import Bodiless, Prover
from tools.report import Refused, print_diagnostic, print_json


def examine_with_state(file, project=None, include_dirs=(), copies=False, remember=True, **extensions) -> tuple[dict, object, dict]:
    """Like `examined`, also returning `(checked, wrong_findings)` for in-process callers such as `tools/diagnose.py`."""
    checked = Front(file, project, include_dirs).read(remember=remember and copies is not True, **extensions)
    own = checked.own_functions()
    own_names = {n for n, _ in own}
    extra = ([n for n in sorted(reached({"main"}, what_runs(checked.typed)))
              if n not in own_names and n in checked.typed.functions and not of_library(checked.typed.functions[n].ast.span)]
             if "main" in own_names else [])
    scope = [n for n, _ in own] + extra
    prover = Prover(checked.typed)
    again = partial(examine_with_state, file, project, include_dirs, copies, remember=False, **extensions)
    try:
        promises = {n: prover.promises(n) for n in scope}
    except Bodiless:
        return again()
    doubts = any(not p.proven for found in promises.values() for part in found for p in part)
    vacuous = any(p.reason in ("vacuous_require", "unreachable_return") for found in promises.values() for part in found for p in part)
    holes = holes_of(checked.typed, checked.program)
    if (doubts or holes) and any(tf.before for tf in checked.typed.functions.values()):
        return again()  # what there is to say about them needs every body
    if checked.memory:
        checked.memory.keep(checked.typed, prover, not doubts and not holes and not vacuous)
    if doubts:
        from tools.refute import refuted  # brings the interpreter
        wrong = refuted(checked.typed, checked.program.span.file, prover, scope)
    else:
        wrong = {}

    broken = any(f.certain for found in wrong.values() for _, f in found)
    src_path = Path(checked.path)
    revision = sha256(src_path.read_bytes()).hexdigest()[:16] if src_path.is_file() else ""

    from tools.obligations import identity

    def told(name, kind, index, promise):
        """The promise, and a call that breaks it if one was found."""
        f = next((f for p, f in wrong.get(name, ()) if p is promise), None)
        reason = "counterexample" if f is not None else (promise.reason or ("proven" if promise.proven else "not_proven"))
        hint = None if f is not None else prover.hint(name, promise)
        wrong_info = f and {
            "call": f.call, "problem": f.problem, "certain": f.certain,
            "function": f.function, "arguments": f.arguments, "args_text": f.args_text,
            "shrunk": f.shrunk, "confirmed": True,
            **({"actual": f.actual} if f.actual is not None else {}),
        }
        oid, group, slot = identity(checked.typed, name, kind, index, promise, slots=prover.slot_cache)
        entry = {"line": promise.line, "text": promise.text, "proven": promise.proven, "reason": reason,
                 "wrong_for": wrong_info, "obligation_id": oid}
        if kind == "calls":
            entry["obligation_group"] = group
            entry["obligation_slot"] = slot
        if hint is not None:
            entry["hint"] = hint
        return entry
    imported_broken = []
    for n in extra:
        for kind, plist in (("ensure", promises[n][0]), ("calls", promises[n][1])):
            for i, p in enumerate(plist):
                if any(fp is p and f.certain for fp, f in wrong.get(n, ())):
                    imported_broken.append({"file": checked.typed.functions[n].ast.span.file, "function": n, **told(n, kind, i, p)})
    result = {"ok": not broken and not holes, "broken": broken, "file": checked.path, "source_revision": revision, "holes": holes, "functions": [
        {"name": n, "pub": tf.is_pub, "signature": tf.signature_text, "contract_hash": contract_hash(checked.typed, tf),
         "require": list(tf.requires),
         "ensure": [told(n, "ensure", i, p) for i, p in enumerate(promises[n][0])],
         "calls": [told(n, "calls", i, p) for i, p in enumerate(promises[n][1])]} for n, tf in own],
        "extensions": {"active": [e.name for e in checked.active], "hook_trace": checked.context.hook_trace},
        "diagnostics": whole_copies(checked.typed, in_loops_only=copies == "loops") if copies else []}
    if imported_broken:
        result["imported_broken"] = imported_broken
    return result, checked, wrong


def examined(file, project=None, include_dirs=(), copies=False, remember=True, **extensions) -> dict:
    """Everything there is to say about a file whose checks have all passed; `kaelo check --json` prints it as it is."""
    return examine_with_state(file, project, include_dirs, copies, remember, **extensions)[0]


def remarks(found):
    """(line, what `check` says about it, "wrong" or "warn" or "open" or "proven") for each promise and each `???`."""
    for f in found["functions"]:
        for p in (*f["ensure"], *(p for p in f["calls"] if not p["proven"])):
            bad = p["wrong_for"]
            reason = p.get("reason", "")
            if p in f["calls"] and not (bad and bad.get("certain")):  # who calls `f` may keep it from ever happening, so this is a doubt and no mistake
                yield p["line"], f"not proven for this call: {p['text']}" + (f"; {bad['call']} {bad['problem']}" if bad else ""), "open"
            elif bad:
                yield p["line"], f"wrong for {bad['call']}: {bad['problem']}", "wrong"
            elif p["proven"] and reason == "vacuous_require":
                yield p["line"], f"vacuously proven (contradictory require — no input satisfies it): ensure {p['text']}", "warn"
            elif p["proven"] and reason == "unreachable_return":
                yield p["line"], f"vacuously proven (function never returns normally): ensure {p['text']}", "warn"
            elif p["proven"]:
                yield p["line"], f"proven, whenever the function ends: ensure {p['text']}", "proven"
            elif reason == "fuel_exhausted":
                yield p["line"], f"not proven (proof step limit reached), so 'kaelo test' tries many inputs: ensure {p['text']}", "open"
            elif reason == "unsupported":
                yield p["line"], f"not proven (body uses unfollowed construct), so 'kaelo test' tries many inputs: ensure {p['text']}", "open"
            else:
                yield p["line"], f"not proven, so 'kaelo test' tries many inputs: ensure {p['text']}", "open"
    for h in found["holes"]:
        yield h["line"], hole_text(h), "open"


def check(ns, remember=True) -> int:
    found = examined(ns.file, ns.project_path, ns.include_dirs, bool(ns.copies), remember, enable=ns.enable_exts, disable=ns.disable_exts)
    copies, holes, path = found["diagnostics"], found["holes"], found["file"]
    if copies and ns.copies == "refuse":
        raise Refused(replace(d, severity="error") for d in copies)
    if ns.json_mode:
        print_json({**found, "diagnostics": [d.to_dict() for d in copies]})
        return int(not found["ok"])
    for d in copies:
        print_diagnostic(d)
    for line, says, _ in remarks(found):
        print(f"{path}:{line}: {says}")
    for item in found.get("imported_broken", ()):
        bad = item["wrong_for"]
        print(f"{item['file']}:{item['line']}: wrong for {bad['call']}: {bad['problem']}")
    if ns.copies:
        print(f"{path}: {len(copies)} copies")
    elif holes and not found["broken"]:
        print(f"{path}: {len(holes)} parts are not written yet" if len(holes) > 1 else f"{path}: one part is not written yet")
    else:
        print(f"{path}: " + ("a promise does not hold" if found["broken"] else f"no mistakes ({len(found['functions'])} functions)"))
    return int(not found["ok"])


def hole_text(h) -> str:
    """One `???`: what it has to be, and what there is to make it of."""
    lines = ["'???' has to be " + ("something that nothing here says yet; a type would: 'let x: T = ???'" if h["wants"] is None else
                                  "what happens here" if h["wants"] == "nothing" else h["wants"])]
    if h["names"]:
        lines.append("there is " + ", ".join(f"{'mut ' * n['mut']}{n['name']}: {n['type']}" for n in h["names"]))
    if h["fits"]:
        lines.append("this fits: " + ", ".join(h["fits"]))
    lines += [f"{word} {clause}" for word in ("require", "ensure") for clause in h[word]]
    return "\n  ".join(lines)
