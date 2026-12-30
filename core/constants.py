"""The type of a constant, as far as its value shows it."""
from __future__ import annotations

from .layout import FLOAT_TYPES, NUM_TYPES
from .tree import Binary, BoolOp, Cast, Compare, Lit, Unary, Var


def constant_type(e, known) -> str | None:
    """The type that the value of a constant shows by itself; `known(name)` is the type of another constant."""
    if isinstance(e, (Compare, BoolOp)) or isinstance(e, Unary) and e.op == "not":
        return "bool"
    if isinstance(e, Unary):
        return constant_type(e.operand, known)
    if isinstance(e, Binary):
        return shared_type(e.left, e.right, known)
    if isinstance(e, Cast):
        return e.type
    if isinstance(e, Var):
        return known(e.name)
    if isinstance(e, Lit):
        return e.suffix or {bool: "bool", int: "i64", float: "f64", str: "Str"}[type(e.value)]
    return None


def shared_type(left, right, known) -> str | None:
    """The type of two constants that are used together; a plain number takes the type of the other one."""
    a, b = constant_type(left, known), constant_type(right, known)
    if a == b:
        return a
    for kind, fits in ((int, NUM_TYPES), (float, FLOAT_TYPES)):
        for e, other in ((left, b), (right, a)):
            e = e.operand if isinstance(e, Unary) else e
            if isinstance(e, Lit) and not e.suffix and type(e.value) is kind and other in fits:
                return other
    return None
