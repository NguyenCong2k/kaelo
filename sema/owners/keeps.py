"""Which parameters a function only reads.

`fn total(v: Vec[i64])` that never keeps `v` borrows it: the caller still owns the list afterwards. A parameter is kept when its
value changes hands: returned, stored, or given to a function that keeps it. This is worked out after the types: only they say
which function a call means. So no check of types may ask for it. The ownership pass checks the result: moving a borrowed parameter
is an error there.
"""
from __future__ import annotations

from core.tree import (
    Binary, Call, Cast, Compare, Field, ForStmt, Index, Match, MethodCall, Node, OldExpr, TupleIndex, Unary, Var, replace, replaced,
)
from core.types import is_owned_type
from sema.owners.places import is_place, owner

READ = "read"  # Param.mode of an owned parameter that the function gives back
# Calls of the library, by `kind`: those that keep what they are given, and those that use up what they are called on. All others only look.
GIVEN = frozenset("""
    vec_push vec_resize array_of array_fill lib_insert lib_set_insert lib_chan_send lib_unwrap_or lib_box lib_box_into_raw lib_mutex_new lib_try
""".split())
TAKEN = frozenset(("lib_into_inner", "lib_unwrap_or"))


def _handed(call, tf) -> list:
    """The operands of a call that it may keep, each with the function and the position that decide it, or None: it is kept."""
    method = isinstance(call, MethodCall)
    args = (call.obj, *call.args) if method else call.args
    kind = tf.builtin_calls.get(call.node_id, {}).get("kind")
    if kind:
        return [(x, None) for i, x in enumerate(args) if kind in (TAKEN if method and i == 0 else GIVEN)]
    if method:
        meant = tf.method_calls.get(call.node_id)
        return [(x, (meant["callee"], i)) for i, x in enumerate(args)] if meant else []  # else one of a number
    callee = tf.call_targets.get(call.node_id)
    return [(x, callee and (callee, i)) for i, x in enumerate(args)]


def _uses(tree, tf, owns, part_of) -> list:
    """The variables whose values `tree` may keep, each with what `_handed` says. `part_of`: a name for a part of a value -> that value."""
    found, rest = [], [tree]
    while rest:
        at = rest.pop()
        if isinstance(at, tuple):
            rest += at
            continue
        if not isinstance(at, Node):
            continue
        looked = ()
        if isinstance(at, Var):
            found.append((at, None))
        elif isinstance(at, (Field, Index, TupleIndex)):
            looked = (at.obj,)
        elif isinstance(at, ForStmt):
            looked = (at.iterable,)
        elif isinstance(at, (Binary, Compare)):
            looked = (at.left, at.right)
        elif isinstance(at, (Unary, Cast)):
            looked = (at.operand if isinstance(at, Unary) else at.expr,)
        elif isinstance(at, (Call, MethodCall)):
            looked = (at.obj, *at.args) if isinstance(at, MethodCall) else at.args
            found += [both for both in _handed(at, tf) if isinstance(both[0], Var)]
        elif isinstance(at, Match) and isinstance(at.scrutinee, Var):
            looked = (at.scrutinee,)
            part_of |= _parts(at, tf, owns, tf.resolved.get(at.scrutinee.node_id))
        for name in at.PARTS:
            part = getattr(at, name)
            rest += [x for x in (part if isinstance(part, tuple) else (part,)) if not (isinstance(x, Var) and any(x is y for y in looked))]
    out = []
    for use, why in found:
        decl = tf.resolved.get(use.node_id)
        while decl in part_of:  # what happens to a part of the value happens to the value
            decl = part_of[decl]
        out.append((decl, why))
    return out


def _parts(match, tf, owns, whole) -> dict:
    return {b.node_id: whole for arm in match.arms for b in arm.pattern.bindings if owns(tf.decl_types.get(b.node_id, ""))}


def only_looks(match, tf, typed) -> bool:
    """The arms only read the parts of an owned value that has a name, or that a map holds, so it stays where it is."""
    def owns(t):
        return is_owned_type(t, typed.owning_structs)
    value = match.scrutinee
    in_map = tf.builtin_calls.get(value.node_id, {}).get("kind") in ("lib_get", "lib_look")
    if not owns(tf.expr_types.get(value.node_id, "")) or not is_place(value.obj if in_map else value):
        return False
    return not any(decl == match.node_id and (why is None or typed.functions[why[0]].ast.params[why[1]].mode != READ)
                   for decl, why in _uses(match.arms, tf, owns, _parts(match, tf, owns, match.node_id)))


def decide(typed, before: dict):
    """Writes `READ` into every parameter that is only read. `before`: function -> its modes, where the body is not here."""
    kept, waiting = set(), {}  # (function, position); the same -> those that are kept as soon as this one is

    def keep(param):
        todo = [param]
        while todo:
            param = todo.pop()
            if param not in kept:
                kept.add(param)
                todo += waiting.pop(param, ())

    def owns(t):
        return is_owned_type(t, typed.owning_structs)
    owned = {name: {p.node_id: i for i, p in enumerate(tf.ast.params) if not p.mode and owns(p.type)} for name, tf in typed.functions.items()}
    for name, tf in typed.functions.items():
        for call in tf.fn_ptr_calls.values():
            if call["kind"] == "fn_ref":  # a call through a pointer gives every argument away
                for i in owned.get(call["canonical"], {}).values():
                    keep((call["canonical"], i))
        if tf.before:
            for i in owned[name].values():
                if before[name][i] != READ:
                    keep((name, i))
        elif owned[name]:
            for decl, why in _uses(tf.ast.body, tf, owns, {}):
                if decl in owned[name]:
                    param = name, owned[name][decl]
                    if why is None or why in kept or why[0] not in typed.functions:
                        keep(param)
                    else:
                        waiting.setdefault(why, []).append(param)
    for name, tf in typed.functions.items():
        read = {decl for decl, i in owned[name].items() if (name, i) not in kept}
        if read:
            def as_it_is(x):
                """`old(v)` of what nobody changes or takes is `v`, and needs no copy."""
                first = owner(x) if isinstance(x, OldExpr) else None
                return x.expr if isinstance(first, Var) and tf.resolved.get(first.node_id) in read else x
            tf.ast = replace(tf.ast, params=tuple(replace(p, mode=READ) if p.node_id in read else p for p in tf.ast.params),
                             ensures=replaced(tf.ast.ensures, as_it_is))
    for tf in typed.functions.values():
        for call in tf.method_calls.values():
            if call["callee"] in typed.functions:
                call["self_mode"] = typed.functions[call["callee"]].ast.params[0].mode
