"""Where control goes: whether anything behind some statements ever runs."""
from __future__ import annotations

from .tree import HOLE, BreakStmt, Call, ContinueStmt, ExprStmt, ForStmt, IfStmt, Lit, LockStmt, Match, ReturnStmt, UnsafeStmt, WhileStmt, children


def is_catch_all(pattern) -> bool:
    """An arm that accepts every value: `_` or a plain binding, without a guard."""
    if getattr(pattern, "guard", None) is not None:
        return False
    kind = getattr(pattern, "kind", "enum")
    return kind in ("wildcard", "bind") or (kind == "enum" and pattern.variant is None)


def is_panic(stmt) -> bool:
    """Does the program end here?"""
    return isinstance(stmt, ExprStmt) and isinstance(stmt.expr, Call) and stmt.expr.name in ("panic", HOLE)


def _breaks(node, label, nested=False) -> bool:
    """Does a `break` in this loop body leave the loop?"""
    if isinstance(node, BreakStmt):
        return node.label == label if node.label else not nested
    nested = nested or isinstance(node, (ForStmt, WhileStmt))
    return any(_breaks(x, label, nested) for x in children(node))


def _leaves(s) -> bool:
    if isinstance(s, (ReturnStmt, BreakStmt, ContinueStmt)) or is_panic(s):
        return True
    if isinstance(s, (UnsafeStmt, LockStmt)):
        return always_leaves(s.body)
    certain = isinstance(s, (IfStmt, WhileStmt)) and isinstance(s.test, Lit) and s.test.value is True
    if isinstance(s, WhileStmt):
        return certain and not _breaks(s.body, s.label)
    if isinstance(s, IfStmt):
        return always_leaves(s.then_body) and (certain or always_leaves(s.else_body or ()))
    if isinstance(s, ExprStmt) and isinstance(s.expr, Match):
        for arm in s.expr.arms:
            if arm.body_kind == "expr" or not always_leaves(arm.body):
                return False
            if is_catch_all(arm.pattern):
                break
        return bool(s.expr.arms)
    return False


def always_leaves(stmts) -> bool:
    """Nothing behind these statements ever runs: they return, stop, or go to another round of a loop."""
    return any(map(_leaves, stmts))
