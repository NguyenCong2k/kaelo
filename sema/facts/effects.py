"""What functions do besides computing: `uses io, fs`.

The checked program says it exactly: which operations of the library a function runs, and which functions it calls. A public
function has to write down what it uses, so that a library cannot do it unseen; for the others the compiler knows it.
A `drop` is called where nobody wrote a call: it counts for every function in which such a value ends.

What a C function does nobody here can see: that is `uses ffi`. A call through a variable (`f()` for `f: fn()`) says nothing
of its own: what `f` does counts for whoever named the function or wrote the closure, wherever the call happens later.
"""
from __future__ import annotations

from core.diagnostics import Diagnostic, ErrorCode
from core.ops import BUILTIN_OPS
from core.tree import AssignStmt, BreakStmt, Call, ContinueStmt, ExprStmt, LockStmt, MethodCall, ReturnStmt, StructLit, walk
from syntax.display import readable
from sema.owners.keeps import READ

SHARED = frozenset(kind for kind, spec in BUILTIN_OPS.items() if spec.category == "shared")
OF_KIND = {kind: spec.effect for kind, spec in BUILTIN_OPS.items() if spec.effect}


def calls(tf) -> set[str]:
    """The functions that this one names."""
    return {*tf.call_targets.values(), *(m["callee"] for m in tf.method_calls.values()),
            *(c["canonical"] for c in tf.fn_ptr_calls.values() if c["kind"] == "fn_ref")}


def _made(x, tf, typed) -> set[str]:
    """The `drop` functions of the value that is made here, if one is."""
    return typed.ends_in(tf.expr_types.get(x.node_id)) if typed.ends and isinstance(x, (Call, StructLit, MethodCall)) else set()


def _ended(tf, typed) -> set[str]:
    """The `drop` functions that may run in this one: of what it makes, holds or replaces. What it only looks at ends elsewhere."""
    if not typed.ends:
        return set()
    returned = set()  # the result ends elsewhere, too
    for stmt in walk(tf.ast.body):
        if isinstance(stmt, ReturnStmt):
            value = stmt.value
            while value is not None:  # Some(File { ... }), too
                returned.add(value.node_id)
                first, *others = value.args if value.node_id in tf.enum_inits and value.args else (None,)
                leaves = any(isinstance(x, (ReturnStmt, BreakStmt, ContinueStmt)) or isinstance(x, Call) and x.name == "__try" for other in others for x in walk(other))
                value = None if leaves else first  # what follows may leave the function, and then the first ends here
    lent = {tf.result_decl_id, *(p.node_id for p in tf.ast.params if p.mode in ("inout", READ))}
    types = {t for decl, t in tf.decl_types.items() if decl not in lent} | {
        tf.param_types.get(p.node_id, p.type) for p in tf.ast.params if p.node_id not in lent}
    ended = set().union(*(_made(x, tf, typed) for x in walk((*tf.ast.requires, *tf.ast.ensures, *tf.ast.body)) if x.node_id not in returned))
    for x in walk(tf.ast.body):
        if isinstance(x, MethodCall) and x.node_id in tf.builtin_calls:
            types.add(tf.expr_types.get(x.obj.node_id))
        if isinstance(x, AssignStmt):
            types.add(tf.expr_types.get(x.target.node_id))
        if isinstance(x, ExprStmt):
            types.add(tf.expr_types.get(x.expr.node_id))
    return ended.union(*(typed.ends_in(t) for t in types if t))


def _uses(tf, node_ids=None) -> set[str]:
    """What this function uses itself, or only these places in it."""
    if tf.before and node_ids is None:
        return set(tf.before.uses)

    def of(calls):
        return calls.items() if node_ids is None else [(n, calls[n]) for n in node_ids if n in calls]
    return {OF_KIND[b["kind"]] for _, b in of(tf.builtin_calls) if b.get("kind") in OF_KIND} | (
        {"ffi"} if of(tf.extern_calls) or any(c["kind"] == "c_ref" for _, c in of(tf.fn_ptr_calls)) else set())


def _touches(tf, nodes=None) -> set[str]:
    """What a function, or only these parts of it, reads or changes that others use at the same time."""
    if tf.before and nodes is None:
        return set(tf.before.touches)
    nodes = list(walk(tf.ast.body)) if nodes is None else nodes
    kinds = {tf.builtin_calls.get(x.node_id, {}).get("kind") or "" for x in nodes}
    return {"what other threads use"} if kinds & SHARED or any(isinstance(x, LockStmt) for x in nodes) else set()


def what_runs(typed) -> dict[str, set[str]]:
    """Function -> the functions that may run while it does, one step away."""
    return {name: set(tf.before.runs) if tf.before else calls(tf) | _ended(tf, typed) for name, tf in typed.functions.items()}


def effects(typed, runs=None) -> dict[str, set[str]]:
    """What each checked function uses, itself or through what it calls."""
    return _spread(runs or what_runs(typed), {name: _uses(tf) for name, tf in typed.functions.items()})


def _spread(runs, found) -> dict[str, set[str]]:
    """What is true of a function is true of those that call it."""
    callers: dict[str, set[str]] = {}
    for name, others in runs.items():
        for callee in others:
            callers.setdefault(callee, set()).add(name)
    todo = [name for name, used in found.items() if used]
    while todo:
        name = todo.pop()
        for caller in callers.get(name, ()):
            if not found[name] <= found[caller]:
                found[caller] |= found[name]
                todo.append(caller)
    return found


def _in_contracts(typed, runs, found) -> list[Diagnostic]:
    """A contract only computes. The program does the same whether it is checked or not, so it reaches out nowhere, changes nothing
    that others see, and comes to an end: it does not call the function that it is about."""
    asks = {}  # function -> every part of its contracts
    for name, tf in typed.functions.items():
        for x in (n for clause in (*tf.ast.requires, *tf.ast.ensures) for n in walk(clause)):
            asks.setdefault(name, []).append(x)
    if not asks:
        return []

    def called(name, x) -> set[str]:
        """What may run because of `x`: a function that it calls or hands to another one, the end of a value."""
        tf, at = typed.functions[name], x.node_id
        named = {tf.call_targets.get(at), tf.method_calls.get(at, {}).get("callee"), tf.fn_ptr_calls.get(at, {}).get("canonical")}
        return (named | _made(x, tf, typed)) & typed.functions.keys()  # one with a mistake in it is not there, and nobody knows what it does
    run = reached(set().union(*(called(name, x) for name, nodes in asks.items() for x in nodes)), runs)
    found = _spread(runs, {name: found[name] | (_touches(tf) if name in run else set())
                            for name, tf in typed.functions.items()})
    out = []

    def says(x, what, fix):
        out.append(Diagnostic(ErrorCode.E215_IMPURE_CONTRACT, what, span=x.span, node_id=x.node_id, suggested_fix=fix))
    for name, nodes in asks.items():
        tf = typed.functions[name]
        for x in nodes:
            callees = called(name, x)
            more = (_uses(tf, (x.node_id,)) | _touches(tf, (x,))).union(*(found[c] for c in callees))
            if more:
                says(x, f"a contract only computes, and this uses {', '.join(sorted(more))}", "leave it out: check that in the function itself")
            elif tf.fn_ptr_calls.get(x.node_id, {}).get("kind") == "indirect":
                says(x, "a contract only computes, and what this function does is not known", "call a function by its own name")
            elif unknown := next((c for c in sorted(reached(callees, runs))
                                  if any(info.get("kind") == "indirect"
                                         for info in getattr(typed.functions[c], "fn_ptr_calls", {}).values())), None):
                says(x, f"a contract only computes, and a call through a function value in '{typed.functions[unknown].ast.name}' is not known",
                     "call a function by its own name")
            elif callee := next((c for c in sorted(callees) if name in reached({c}, runs)), None):
                again = "" if callee == name else f", and it calls '{tf.ast.name}' again"
                says(x, f"the contract of '{tf.ast.name}' calls '{typed.functions[callee].ast.name}'{again}: that would never end",
                     "write what the contract compares with as a function of its own")
    return out


def reached(names, runs) -> set[str]:
    """These functions and all that they call, directly or not."""
    seen, todo = set(names), [*names]
    while todo:
        for other in runs.get(todo.pop(), ()):
            if other not in seen:
                seen.add(other)
                todo.append(other)
    return seen


def check_uses(typed) -> list[Diagnostic]:
    """Functions that use more than they say, and contracts that do more than compute."""
    whose = {drop: t for t, drop in typed.ends.items()}
    runs = what_runs(typed)
    found = effects(typed, runs)
    out = _in_contracts(typed, runs, found)
    for name, used in found.items():
        tf = typed.functions[name]
        fn = tf.ast
        if fn.copied:  # what its closures do counts for whoever wrote them
            continue
        outside = fn.is_pub or any(a.name == "export_c" for a in fn.attributes)
        if fn.uses is None and (not outside or fn.name == "main" or tf.module_id == "$std"):
            continue
        more = sorted(used - set(fn.uses or ()))
        if more:
            says = f"'{fn.name}' uses {', '.join(more)}"
            ending = [readable(whose[d]) for d in sorted(_ended(tf, typed)) if found.get(d, set()) & set(more)]
            if ending:
                says += f" when its {ending[0]} ends"
            out.append(Diagnostic(ErrorCode.E234_EFFECT_NOT_SAID, says + (", itself or through a function it calls" if fn.uses is not None
                       else ", and a public function has to say so"), span=fn.span, node_id=fn.node_id,
                       suggested_fix=f"write 'uses {', '.join((*(fn.uses or ()), *more))}' in front of the '{{'"))
    return out
