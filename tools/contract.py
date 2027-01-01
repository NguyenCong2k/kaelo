"""kaelo contract: did the contracts of a file change, and would they notice a wrong function?"""
from __future__ import annotations

import copy
import hashlib
from core.layout import INT_TYPES
from itertools import count

from core.diagnostics import Diagnostic, ErrorCode
from core.tree import AssignStmt, Binary, BreakStmt, Field, ForStmt, IfStmt, Index, Lit, RangeExpr, ReturnStmt, Var, WhileStmt, walk, replace
from core.types import slice_elem
from sema import check_program
from sema.types.contracts import contract_hash
from syntax.display import plain_name
from tools import autotest
from tools.front import Front
from tools.refute import hints
from tools.report import print_diagnostic, print_json

FLOATS = ("f32", "f64")


def contract(ns) -> int:
    checked = Front(ns.file, ns.project_path, ns.include_dirs).read()
    own = {n: tf for n, tf in checked.own_functions() if not tf.ast.name == "main"}
    chosen = {n: checked.typed.functions[n] for n in [checked.function_named(ns.fn)]} if ns.fn is not None else own
    hashes = {n: contract_hash(checked.typed, tf) for n, tf in chosen.items()}
    found = hashlib.sha256("\n".join(f"{n}={hashes[n]}" for n in sorted(chosen)).encode()).hexdigest()
    wrong, reports = [], []
    if ns.expect and ns.expect.lower() != found:
        wrong.append(Diagnostic(ErrorCode.E218_CONTRACT_HASH_MISMATCH, f"the contracts are not what they were: {found}, not {ns.expect.lower()}",
                                span=next(iter(chosen.values())).ast.span if len(chosen) == 1 else checked.program.span,
                                suggested_fix="read what changed; if it is meant, keep the new number"))
    for name, tf in chosen.items() if not ns.expect else ():
        if tf.ast.ensures:
            reports.append(strength(checked, name, tf, ns.cases))
    if ns.json_mode:
        print_json({"ok": not wrong, "file": checked.path, "contract_hash": found, "functions": hashes,
                    "strength": reports, "diagnostics": [d.to_dict() for d in wrong]})
        return 1 if wrong else 0
    print(f"contracts: {found}")
    for r in reports:
        if not r["calls"]:
            print(f"{plain_name(r['function'])}: no made-up value passes its 'require', so nothing is known about 'ensure'")
            continue
        print(f"{plain_name(r['function'])}: 'ensure' notices {len(r['noticed'])} of {len(r['noticed']) + len(r['missed'])} wrong versions")
        for what in r["missed"]:
            print(f"  not noticed: {what}")
    for d in wrong:
        print_diagnostic(d)
    return 1 if wrong else 0


def strength(checked, name, tf, cases) -> dict:
    """Breaks the function in simple ways, and looks which of them its `ensure` lets pass."""
    noticed, missed, calls = [], [], 0
    for what, body in broken(checked.program, tf.ast):
        typed, wrong = check_program(replaced(checked.program, tf.ast, body), attribute_policy=checked.front.registry.attribute_policy())
        if wrong or typed is None:
            continue
        search = autotest.find(typed, checked.program.span.file, cases=cases, seconds=2.0, hints=hints(typed), only=lambda n: n == tf.ast.name)
        calls += search.calls - search.refused
        (noticed if any(f.certain for f in search.findings) else missed).append(what)
    return {"function": name, "calls": calls, "noticed": noticed, "missed": missed}


def replaced(program, fn, body):
    def among(functions):
        return tuple(replace(f, body=body) if f.node_id == fn.node_id else f for f in functions)

    def inside(p):
        return replace(p, functions=among(p.functions), impls=tuple(replace(i, methods=among(i.methods)) for i in p.impls))
    program = inside(copy.deepcopy(program))
    return replace(program, modules=tuple(replace(u, program=inside(u.program)) if u.is_root else u for u in program.modules))


def broken(program, fn):
    """(what is wrong with it, body) of versions of a function that do not do its work."""
    ids = count(max(n.node_id for n in walk(program)) + 1)
    gives = fn.return_type
    zero = {**dict.fromkeys(INT_TYPES, 0), **dict.fromkeys(FLOATS, 0.0), "bool": False}

    def node(cls, **parts):
        return cls(span=fn.span, node_id=next(ids), **parts)

    def var(name):
        return node(Var, name=name)
    if gives is None or gives in zero:
        end = (node(ReturnStmt, value=node(Lit, value=zero[gives])),) if gives else ()
        yield "it does nothing" + (f" and returns {str(zero[gives]).lower()}" if gives else ""), end
        lists = [p.name for p in fn.params if p.mode == "inout" and slice_elem(p.type) in zero]
        if lists:
            yield "it fills " + ", ".join(lists) + " with zeros", tuple(node(
                ForStmt, var=f"i_{name}", mutable=False,
                iterable=node(RangeExpr, start=node(Lit, value=0), end=node(Field, obj=var(name), name="len")),
                body=(node(AssignStmt, target=node(Index, obj=var(name), index=var(f"i_{name}")),
                           value=node(Lit, value=zero[slice_elem(p.type)])),)) for p in fn.params for name in [p.name] if name in lists) + end
    once = []

    def no_loop(s):
        if isinstance(s, (ForStmt, WhileStmt)) and not once:
            once.append(s)
            return replace(s, body=(node(BreakStmt, label=None),) if isinstance(s, WhileStmt) else ())

    def one_more(s):
        if isinstance(s, ReturnStmt) and gives in zero and gives != "bool":
            once.append(s)
            return replace(s, value=node(Binary, op="+", left=s.value, right=node(Lit, value=type(zero[gives])(1))))
    for what, change in (("its first loop does nothing", no_loop), ("it returns one more", one_more)):
        once.clear()
        body = changed(fn.body, change)
        if once:
            yield what, body


def changed(body, change):
    out = []
    for s in body:
        new = change(s)
        if new is None and isinstance(s, IfStmt):
            new = replace(s, then_body=changed(s.then_body, change), else_body=s.else_body and changed(s.else_body, change))
        elif new is None and isinstance(s, (ForStmt, WhileStmt)):
            new = replace(s, body=changed(s.body, change))
        out.append(new or s)
    return tuple(out)
