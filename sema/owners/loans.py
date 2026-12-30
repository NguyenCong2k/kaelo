"""Backwards may-liveness of bound views. No runtime borrow counters."""
from core.tree import BlockExpr, LockStmt, UnsafeStmt, operands
from core.tree import (Var, LetStmt, TupleLetStmt, ReturnStmt, IfStmt, IfExpr, ForStmt,
                       WhileStmt, BreakStmt, ContinueStmt, Match, DeferStmt,
                       ParallelForStmt, ParallelScopeStmt)


def live_views(tf):
    at = {}
    referenced = set(tf.resolved.values())

    def _resolve_loop(label, loop_stack):
        if not loop_stack:
            return set(), set()
        if label is not None:
            for lbl, brk, cont in reversed(loop_stack):
                if lbl == label:
                    return brk, cont
        return loop_stack[-1][1], loop_stack[-1][2]

    # Views read by a pending defer stay live until the scope is left, by any path.
    pending = []
    left = [set()]  # what is still read after the closure's body, or the function, that a 'return' leaves

    def several(exprs, after, loop_stack):
        """They are read one after the other, so what stands further right is still to come for what stands left."""
        live = set(after)
        for x in reversed(tuple(exprs)):
            live |= uses(x, live, loop_stack)
        return live

    def uses(expr, after, loop_stack):
        if isinstance(expr, Var):
            decl = tf.resolved.get(expr.node_id)
            return {decl} if decl in tf.alias_info else set()
        if isinstance(expr, Match):
            result = set()
            for arm in expr.arms:
                if getattr(arm.pattern, "guard", None) is not None:
                    result |= uses(arm.pattern.guard, after, loop_stack)
                if arm.body_kind == "expr":
                    result |= uses(arm.body, after, loop_stack)
                else:
                    result |= block(arm.body, after, loop_stack)
            return result | uses(expr.scrutinee, result | after, loop_stack)
        if isinstance(expr, IfExpr):
            then_l = uses(expr.then_expr, after, loop_stack) if expr.then_expr is not None else set(after)
            if expr.then_stmts:
                then_l = block(expr.then_stmts, then_l | after, loop_stack)
            else_l = uses(expr.else_expr, after, loop_stack) if expr.else_expr is not None else set(after)
            if expr.else_stmts:
                else_l = block(expr.else_stmts, else_l | after, loop_stack)
            return then_l | else_l | uses(expr.test, then_l | else_l, loop_stack)
        if isinstance(expr, BlockExpr):
            tail = uses(expr.tail, after, loop_stack) if expr.tail is not None else set()
            left.append(set(after))
            result = block(expr.statements, tail | after, loop_stack)
            left.pop()
            return result
        return several(operands(expr), after, loop_stack)

    def block(body, out, loop_stack):
        deferred = set()
        for s in body:
            if isinstance(s, DeferStmt):
                deferred |= several(operands(s), (), ())
        pending.append(deferred)
        try:
            return _block(body, set(out) | deferred, loop_stack)
        finally:
            pending.pop()

    def _block(body, out, loop_stack):
        live = set(out)
        # A named field loan with no last use stays scoped to its block.
        live.update(s.node_id for s in body if isinstance(s, LetStmt)
                    and s.node_id not in referenced and tf.alias_info.get(s.node_id, {}).get("path"))
        for s in reversed(body):
            if isinstance(s, ReturnStmt):
                live = {d for d in live if d not in referenced}.union(left[-1], *pending)
            if isinstance(s, BreakStmt):
                brk, _cont = _resolve_loop(s.label, loop_stack)
                live = set(brk).union(*pending)
            elif isinstance(s, ContinueStmt):
                _brk, cont = _resolve_loop(s.label, loop_stack)
                live = set(cont).union(*pending)
            elif isinstance(s, (LockStmt, UnsafeStmt)):
                live = block(s.body, live, loop_stack)
                if isinstance(s, LockStmt):
                    live |= uses(s.mutex, live, loop_stack)
            elif isinstance(s, IfStmt):
                live = block(s.then_body, live, loop_stack) | block(s.else_body or (), live, loop_stack)
                live |= uses(s.test, live, loop_stack)
            elif isinstance(s, (ForStmt, WhileStmt, ParallelForStmt)):
                test = s.iterable if isinstance(s, (ForStmt, ParallelForStmt)) else s.test
                head = live | uses(test, live, loop_stack)
                if isinstance(s, ParallelForStmt) and s.threads is not None:
                    head |= uses(s.threads, live, loop_stack)
                lbl = s.label
                while True:
                    inner_stack = loop_stack + ((lbl, live, head),)
                    extended = head | block(s.body, head, inner_stack)
                    if extended == head:
                        break
                    head = extended
                live = head
            elif isinstance(s, ParallelScopeStmt):
                acc = set(live)
                for br in s.branches:
                    acc |= block(br.body, live, loop_stack)
                live = acc
            else:
                if isinstance(s, LetStmt):
                    live.discard(s.node_id)
                elif isinstance(s, TupleLetStmt):
                    ids = tf.tuple_lets.get(s.node_id, {})
                    if ids.get("kind") == "tuple_unpack":
                        for did, _nm, _et in ids.get("decls", []):
                            if did is not None:
                                live.discard(did)
                    else:
                        live.difference_update((ids.get("left_decl"), ids.get("right_decl")))
                elif isinstance(s, DeferStmt):
                    live |= block(s.body, live, loop_stack)
                live = several(operands(s), live, loop_stack)
            at[s.node_id] = frozenset(live)
        return live

    block(tf.ast.body, set(), ())
    return at
