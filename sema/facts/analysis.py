"""What is known about numbers without running the program: finite, not negative, inside the list."""
from __future__ import annotations

import math

from core.tree import AssignStmt, BoolOp, Cast, Compare, Field, ForStmt, Index, LetStmt, Lit, MethodCall, Quantifier, Unary, Var, children, walk
from core.types import slice_elem
from sema.owners.places import owner, written


def find_finite_slice_params(checker, fn) -> tuple[str, ...]:
    slices = {p.name for p in fn.params if slice_elem(checker.param_type(p)) == "f64"}
    finite: list[str] = []

    def is_fin_call(node, var_names):
        return (isinstance(node, MethodCall) and node.name == "is_finite"
                and not node.args and isinstance(node.obj, Var) and node.obj.name in var_names)

    def body_implies_finite(body, var_name):
        if is_fin_call(body, {var_name}):
            return True
        if isinstance(body, BoolOp) and body.op == "and":
            return body_implies_finite(body.left, var_name) or body_implies_finite(body.right, var_name)
        return False

    def search(node):
        if isinstance(node, Quantifier) and node.kind == "forall":
            if (isinstance(node.iterable, Var) and node.iterable.name in slices
                    and body_implies_finite(node.body, node.var)):
                if node.iterable.name not in finite:
                    finite.append(node.iterable.name)
        # Only top-level conjuncts are known to hold; anything under `=>`, `not` or
        # `or` may be false while the whole clause is true.
        if isinstance(node, BoolOp) and node.op == "and":
            search(node.left)
            search(node.right)
    for clause in fn.requires:
        search(clause)
    return tuple(finite)


def clean_nodes(fn, resolved, decl) -> set[int]:
    """Nodes that run before the body can first change the elements of `decl`.

    A precondition such as `forall x in a: x.is_finite()` describes the elements
    on entry. Only `a[i]` reads, `a.len` and a read-only `for` keep it true; the
    first top-level statement with any other use of `a` ends the prefix.
    """
    def only_reads(node, allowed=False):
        if isinstance(node, Var):
            return allowed or resolved.get(node.node_id) != decl
        target = written(node)
        if target is not None and resolved.get(owner(target).node_id) == decl:
            return False
        ok = None
        if isinstance(node, Index) or isinstance(node, Field) and node.name == "len":
            ok = node.obj
        elif isinstance(node, ForStmt) and not node.mutable:
            ok = node.iterable
        return all(only_reads(c, c is ok and isinstance(c, Var)) for c in children(node))

    clean: set[int] = set()
    for s in fn.body:
        if not only_reads(s):
            break
        clean.update(x.node_id for x in walk(s))
    return clean


def float_compares(checker, fn, tf) -> tuple[set[int], set[int]]:
    """The comparisons `a < b` of f64 where both sides are known to be finite, and those of them where neither side can
    be below zero or -0.0. Generated code may use faster instructions for them."""
    if "f64" not in tf.expr_types.values():
        return set(), set()
    reads = {p.node_id: clean_nodes(fn, tf.resolved, p.node_id) for p in fn.params
             if p.name in tf.finite_slice_params and slice_elem(checker.param_type(p)) == "f64"}
    values, changed = {}, set()  # variable -> what it is set to; variables that something else changes as well
    for node in walk(fn.body):
        if isinstance(node, LetStmt) and tf.decl_types.get(node.node_id) == "f64":
            values.setdefault(node.node_id, []).append(node.value)
            continue
        target = written(node)
        decl = tf.resolved.get(target.node_id) if isinstance(target, Var) else None
        if decl is not None and tf.decl_types.get(decl) == "f64":
            if isinstance(node, AssignStmt):
                values.setdefault(decl, []).append(node.value)
            else:
                changed.add(decl)

    def known(holds, found):
        """`found` with every variable that is only ever set to values for which `holds`."""
        while True:
            more = {d for d, given in values.items() if d not in found and d not in changed and all(holds(v, found) for v in given)}
            if not more:
                return found
            found |= more

    def is_finite(e, found):
        if isinstance(e, Lit):
            return isinstance(e.value, float) and math.isfinite(e.value)
        if isinstance(e, Var):
            return tf.resolved.get(e.node_id) in found
        if isinstance(e, Index):
            return isinstance(e.obj, Var) and e.node_id in reads.get(tf.resolved.get(e.obj.node_id), ())
        if isinstance(e, MethodCall) and e.name == "abs" and not e.args:
            return is_finite(e.obj, found)
        if isinstance(e, Unary) and e.op == "-":
            return is_finite(e.operand, found)
        return isinstance(e, Cast) and e.type == "f64" and (
            tf.expr_types.get(e.expr.node_id) in ("i32", "i64", "u64", "usize") or is_finite(e.expr, found))

    def not_negative(e, found):
        if isinstance(e, Lit):
            return isinstance(e.value, float) and math.isfinite(e.value) and math.copysign(1.0, e.value) > 0.0
        if isinstance(e, Var):
            return tf.resolved.get(e.node_id) in found
        return isinstance(e, MethodCall) and e.name == "abs" and not e.args or \
            isinstance(e, Cast) and e.type == "f64" and tf.expr_types.get(e.expr.node_id) in ("u64", "usize")

    finite = known(is_finite, {s.node_id for s in walk(fn.body) if isinstance(s, ForStmt) and isinstance(s.iterable, Var)
                               and s.node_id in reads.get(tf.resolved.get(s.iterable.node_id), ())})
    positive = known(not_negative, set())
    compares = [e for e in walk(fn.body) if isinstance(e, Compare) and e.op in ("<", "<=", ">", ">=")
                and tf.expr_types.get(e.left.node_id) == tf.expr_types.get(e.right.node_id) == "f64"
                and is_finite(e.left, finite) and is_finite(e.right, finite)]
    return ({e.node_id for e in compares},
            {e.node_id for e in compares if not_negative(e.left, positive) and not_negative(e.right, positive)})
