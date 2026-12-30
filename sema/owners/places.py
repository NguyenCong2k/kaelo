"""Which storage a place expression names: the only code that takes `a[i].x.0` apart.

Aliasing, ownership, data races, closures and the float facts all ask the same question,
so a new kind of place is added here once.
"""
from __future__ import annotations

from core.tree import AssignStmt, CompoundAssignStmt, Field, InOutArg, Index, MethodCall, Node, OldExpr, TupleIndex, Var, rebuilt, replaced

PARTS = (Field, TupleIndex, Index)


def _inner(expr, views):
    if isinstance(expr, (InOutArg, OldExpr)):  # old(v) is a place too: `v` as it was before the call
        return expr.expr
    if isinstance(expr, PARTS) or isinstance(expr, MethodCall) and views(expr):
        return expr.obj
    return None


def steps(expr, views=lambda call: False):
    """The place and everything it is a part of, from the outside in: a[i].x, a[i], a.

    `views` says which calls only look at their receiver, such as `a.as_slice()`.
    """
    while expr is not None:
        yield expr
        expr = _inner(expr, views)


def owner(expr, views=lambda call: False):
    """The expression that the place is a part of: `a` for `a[i].x.0`."""
    *_, last = steps(expr, views)
    return last


def is_place(expr) -> bool:
    return not isinstance(expr, InOutArg) and isinstance(owner(expr), Var)


def has_index(expr) -> bool:
    """The place lives inside a container element, not in a variable's own slot."""
    return any(isinstance(x, Index) for x in steps(expr, lambda call: True))


def field_path(expr) -> tuple:
    """The parts from the variable to this place, or to the first container on the way: ('x', 0)."""
    out = []
    for x in steps(expr, lambda call: True):
        if isinstance(x, Index):
            out.clear()
        elif isinstance(x, (Field, TupleIndex)):
            out.append(x.name if isinstance(x, Field) else x.index)
    return tuple(reversed(out))


def paths_conflict(a, b) -> bool:
    n = min(len(a), len(b))
    return a[:n] == b[:n]


def before_call(tree, change, inside=False):
    """A condition, with every place that it reads as it was before the call passed through `change`: `old(f.size)` and
    `old(f).size` are both the place `f.size`, so that nobody has to remember all of `f`."""
    if isinstance(tree, tuple):
        return tuple(before_call(x, change, inside) for x in tree)
    if not isinstance(tree, Node):
        return tree
    first, whole = tree, inside
    while isinstance(first, (Field, TupleIndex, OldExpr)):
        whole |= isinstance(first, OldExpr)
        first = _inner(first, None)
    if isinstance(first, Var):
        return change(replaced(tree, lambda x: x.expr if isinstance(x, OldExpr) else x)) if whole else tree
    out = rebuilt(tree, lambda part: before_call(part, change, inside or isinstance(tree, OldExpr)))
    return out.expr if isinstance(out, OldExpr) else out


def written(node):
    """The place that this statement or argument writes to, or None."""
    if isinstance(node, (AssignStmt, CompoundAssignStmt)):
        return node.target
    return node.expr if isinstance(node, InOutArg) else None
