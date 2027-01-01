"""Who owns a value, who only looks at it, and where it ends."""
from __future__ import annotations

import re

from sema.names.namespace import ResolutionError
from dataclasses import dataclass, field, replace

from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, Call, Cast, ClosureExpr, Compare, CompoundAssignStmt, ContinueStmt, DeferStmt, EnumInit,
    ExprStmt, Field, ForStmt, IfExpr, IfStmt, Implies, InOutArg, Index, LetStmt, Lit, LockStmt, Match, MethodCall, Node, OldExpr,
    ParallelForStmt, ParallelScopeStmt, Quantifier, RangeExpr, ReturnStmt, StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary,
    UnsafeStmt, Var, WhileStmt, children, operands, render, walk,
)
from core.diagnostics import Diagnostic, ErrorCode
from syntax.display import readable
from sema.owners.loans import live_views
from sema.owners.keeps import READ, only_looks
from core.flow import is_panic
from core.types import is_a, is_owned_type, slice_elem, vec_elem
from sema.common import MUTATING_KINDS, can_clone, is_borrow_type, storage_origins
from sema.names.prelude import UNIT
from sema.owners.places import PARTS, before_call, field_path, has_index, owner, paths_conflict


# Changes that take positions away, which a loop over the positions of a list surely does not mean.
SHORTENS = ("clear", "pop", "remove", "truncate", "assignment", "move")


def check_ref_escape_types(ns) -> list[Diagnostic]:
    """E230_VIEW_KEPT: struct fields / enum payload cannot store borrows."""
    diags: list[Diagnostic] = []
    for tsym in list(ns.type_symbols.values()):
        node = tsym.node
        locs = []
        if tsym.kind == "struct":
            locs = [(f.name, f.type, f) for f in node.fields]
        else:
            for v in node.variants:
                for idx, ptype in enumerate(v.payload):
                    locs.append((f"{v.name}[{idx}]", ptype, v))
        for name, raw_t, subnode in locs:
            try:
                resolved = ns.resolve_type(tsym.module_id, raw_t, node=subnode)
            except ResolutionError:  # said already, where the type is written
                continue
            if is_borrow_type(resolved):
                diags.append(Diagnostic(
                    ErrorCode.E230_VIEW_KEPT,
                    f"'{name}' of {tsym.kind} '{tsym.raw}' cannot keep a view, {resolved}: what it looks at may be gone before it",
                    span=subnode.span, node_id=subnode.node_id,
                    counterexample={"type": tsym.canonical, "field": name, "field_type": resolved},
                    suggested_fix="keep a list or a text of its own"))
    return diags


class FunctionOwnership:
    def owns(self, t):
        return is_owned_type(t, self.typed.owning_structs)

    def __init__(self, tf, typed, copied=frozenset()):
        self.tf = tf
        tf.given_away.clear()
        tf.never_runs.clear()
        self.copied = copied  # uses of a variable that is read again later: each takes a copy
        self.reused: set[int] = set()
        self.typed = typed
        self.diags: list[Diagnostic] = []
        self._seen: set[tuple[int, str]] = set()
        self.names: dict[int, str] = {}
        self.owned: set[int] = set()
        self.decl_types = dict(tf.decl_types)
        self.owned.update(d for d,t in self.decl_types.items() if self.owns(t))
        self.live = live_views(tf)
        self.borrowed_params = {p.node_id for p in tf.ast.params if p.mode in ("inout", READ)}
        self.fixed = {p.node_id for p in tf.ast.params if p.mode != "inout"}  # variables that never change
        self.current_views = ()
        # Storage used by an operand already evaluated in the current expression.
        self.held: list[tuple[frozenset, bool]] = []
        self.element_roots: dict[int, frozenset] = {}
        self.locked: list[tuple[int, tuple]] = []
        self.loops = []
        self.defer_scopes: list[list[DeferStmt]] = []
        self.block_expr_stack: list[dict] = []
        for p in tf.ast.params:
            pt = tf.param_types.get(p.node_id, p.type)
            self.decl_types[p.node_id] = pt
            self.names[p.node_id] = p.name
            if self.owns(pt):
                self.owned.add(p.node_id)
        for s in walk(tf.ast.body):
            if isinstance(s, LockStmt):
                self.names[s.node_id] = s.name
            if isinstance(s, LetStmt):
                typ = tf.decl_types.get(s.node_id, "")
                self.names[s.node_id] = s.name
                if not s.mutable:
                    self.fixed.add(s.node_id)
                if self.owns(typ):
                    self.owned.add(s.node_id)
            elif isinstance(s, TupleLetStmt):
                tl = tf.tuple_lets.get(s.node_id)
                if tl:
                    for nm, did in zip(s.names, (tl.get("left_decl"), tl.get("right_decl"))):
                        if did is not None:
                            self.names[did] = nm
                    self.names.update((did, nm) for did, nm, _t in tl.get("decls", ()) if did is not None)

    def _err(self, code, message, node, counterexample=None, suggested_fix=None):
        key = (getattr(node, "node_id", 0), code)
        if key in self._seen:
            return
        self._seen.add(key)
        self.diags.append(Diagnostic(
            code, message,
            span=node.span if node is not None else None,
            node_id=getattr(node, "node_id", None),
            counterexample=counterexample, suggested_fix=suggested_fix))

    # ---- provenance helpers ----
    def _root_decl(self, decl):
        seen = set()
        cur = decl
        while cur is not None and cur not in seen:
            seen.add(cur)
            ai = self.tf.alias_info.get(cur)
            if not ai:
                break
            base = ai.get("base_decl")
            if base is None or base == cur:
                break
            cur = base
        return cur

    def _borrow(self, expr):
        """The provenance record of a view expression or view variable."""
        decl = self.tf.resolved.get(expr.node_id) if isinstance(expr, Var) else None
        return self.tf.expr_alias.get(expr.node_id) or self.tf.alias_info.get(decl)

    def _roots(self, expr) -> frozenset:
        """Every variable whose storage this place or view expression may reach."""
        while isinstance(expr, InOutArg):
            expr = expr.expr
        info = self._borrow(expr)
        if info is not None:
            return frozenset(s[1] for s in storage_origins(info.get("base_storage")))
        if isinstance(expr, Var):
            decl = self.tf.resolved.get(expr.node_id)
            return self.element_roots.get(decl, frozenset()) | {decl} - {None}
        if isinstance(expr, (Field, Index, TupleIndex, MethodCall)):
            return self._roots(expr.obj)
        if isinstance(expr, TupleLit):
            return frozenset().union(*(self._roots(x) for x in expr.items))
        return frozenset()

    def _is_deep(self, expr):
        info = self._borrow(expr)
        return bool(info and info.get("deep")) or has_index(expr)

    def _path(self, expr) -> tuple:
        """Fields from the root to this place or view: w.a and w.b do not overlap."""
        while isinstance(expr, InOutArg):
            expr = expr.expr
        base = expr
        while self._borrow(base) is None and isinstance(base, (Field, Index, TupleIndex)):
            base = base.obj
        return tuple((self._borrow(base) or {}).get("path", ())) + (field_path(expr) if base is not expr else ())

    def _hold(self, expr):
        self.held.append((self._roots(expr), self._is_deep(expr), self._path(expr)))

    def _check_unread(self, expr, seq, params):
        """The comparison sees two elements; the sequence itself is half sorted."""
        if isinstance(expr, (Var, Field)):
            root = self._root_of_expr(expr)
            if root in params:
                return
            if self._roots(expr) & self._roots(seq) and paths_conflict(self._path(expr), self._path(seq)):
                self._err(ErrorCode.E201_ALIAS_VIOLATION, "a sort_by closure cannot read the sequence being sorted", expr,
                          suggested_fix="copy what the comparison needs into a variable first")
                return
        for child in operands(expr):
            self._check_unread(child, seq, params)

    def _operands(self, pairs, state, active_iters, hold=()):
        """Evaluate operands left to right; earlier views must survive later ones."""
        depth = len(self.held)
        for e in hold:
            self._hold(e)
        try:
            for arg, mode in pairs:
                self._expr(arg, "borrow" if mode == READ else mode, state, active_iters)
                inner = arg.expr if isinstance(arg, InOutArg) else arg
                if (mode == READ or is_borrow_type(self.tf.expr_types.get(inner.node_id, ""))
                        or isinstance(arg, InOutArg) and has_index(inner)):
                    self._hold(inner)
        finally:
            del self.held[depth:]

    def _value_mode(self, e):
        return "move" if self.owns(self.tf.expr_types.get(e.node_id, "")) else "value"

    def _is_view(self, call) -> bool:
        return self.tf.builtin_calls.get(call.node_id, {}).get("kind") == "slice_view"

    def _root_of_expr(self, expr):
        """The variable whose storage a place belongs to."""
        first = owner(expr, self._is_view)
        if isinstance(first, Call) and first.args and self._is_view(first):
            return self._root_of_expr(first.args[0])
        if isinstance(first, MethodCall):
            first = first.obj
        return self._root_decl(self.tf.resolved.get(first.node_id)) if isinstance(first, Var) else None

    def _report_moved(self, decl, node, state):
        info = state["moved"].get(decl) or {}
        if info.get("node") is not None and can_clone(self.decl_types.get(decl), self.typed.structs, self.typed.enums):
            self.reused.add(info["node"])
            del state["moved"][decl]
            return
        name = self.names.get(decl, "value")
        moved_line = info["span"].line if info.get("span") else "?"
        # A value that could be copied would have been: this one is a lock, an arena or the like.
        fix = f"'{name}' cannot be copied: use it before line {moved_line}, or let the function there take 'mut {name}'"
        self._err(ErrorCode.E229_USED_AFTER_MOVE,
                  f"use of moved value '{name}' (moved at line {moved_line})", node,
                  counterexample={"variable": name, "moved_at_line": moved_line},
                  suggested_fix=fix)

    def _use_var(self, decl, node, mode, state):
        if mode == "move" and decl in self.owned:
            self.tf.given_away.add(node.node_id)
        if decl in self.owned:
            if decl in state["moved"]:
                self._report_moved(decl, node, state)
            elif mode == "move":
                state["moved"][decl] = {
                    "name": self.names.get(decl, "value"),
                    "node": getattr(node, "node_id", None),
                    "span": getattr(node, "span", None),
                }

    def _holds_owned(self, decl):
        """The variable owns heap storage, directly or through its elements."""
        typ = self.decl_types.get(decl, "")
        return decl in self.owned or self._can_be_viewed(typ) or bool(slice_elem(typ) and self._can_be_viewed(slice_elem(typ)))

    def _can_be_viewed(self, typ) -> bool:
        """Something may look into a value of this type, so nobody replaces it meanwhile: it owns memory, or holds a list in place."""
        return self.owns(typ) or self.typed.lies_in_memory(typ)

    def _check_invalidation(self, obj, what, node, active_iters):
        """`obj` is about to be moved, replaced or resized.

        Changing a value inside a container (deep) leaves the container's own
        buffer alone, so it only affects views that point into an element.
        """
        what = re.sub(r"call to 'std__(?:list|text)_(\w+?)(?:__\w*)?'", r"\1()", what)
        roots = frozenset(r for r in self._roots(obj) if self._holds_owned(r))
        deep = has_index(obj)
        path = self._path(obj)
        for locked, locked_path in self.locked:
            if locked in (*roots, self._root_of_expr(obj)) and paths_conflict(path, locked_path):
                name = self.names.get(locked, "mutex")
                self._err(ErrorCode.E201_ALIAS_VIOLATION, f"{what} would change '{name}' while its lock is held", node,
                          suggested_fix="change the value through the lock's variable, or do this after the 'lock' block")
                return
        for held_roots, held_deep, held_path in self.held:
            hit = roots & held_roots
            if hit and (not deep or held_deep) and paths_conflict(path, held_path):
                rname = self.names.get(min(hit), "value")
                self._err(ErrorCode.E232_CHANGED_WHILE_VIEWED,
                          f"{what} invalidates '{rname}' while the same expression is still using it", node,
                          counterexample={"container": rname, "operation": what},
                          suggested_fix="store the intermediate result in a variable first")
                return
        root = min(roots) if roots else self._root_of_expr(obj)
        for view in self.current_views:
            info = self.tf.alias_info.get(view, {})
            if deep and not info.get("deep"):
                continue
            reached = {s[1] for s in storage_origins(info.get("base_storage"))}
            reached.add(self._root_decl(view))
            if roots & reached:
                root = min(roots & reached)
                if not paths_conflict(info.get("path", ()), path):
                    continue
                name = self.names.get(view, "slice")
                self._err(ErrorCode.E201_ALIAS_VIOLATION if info.get("path") else ErrorCode.E232_CHANGED_WHILE_VIEWED,
                          f"{what} invalidates live view '{name}' of '{self.names.get(root, 'owner')}'", node,
                          counterexample={"container": self.names.get(root, "owner"), "view": name, "operation": what},
                          suggested_fix=f"finish using '{name}' before {what}, or borrow a new view afterwards")
                return
        for root in sorted(roots):
            refused = None
            for x in active_iters.get(root, ()):  # every one of them, also those around the first
                if not self._iteration_conflicts(x, path, deep):
                    continue
                if isinstance(getattr(x, "iterable", None), RangeExpr) and not any(w in what for w in SHORTENS):  # `for i in 0..v.len`
                    self._check_positions(x.body)
                elif isinstance(x, Match) and can_clone(self.tf.expr_types.get(x.scrutinee.node_id), self.typed.structs, self.typed.enums):
                    self.reused.add(x.node_id)  # look again, with a match on a copy
                else:
                    refused = refused or x
            if refused is None:
                continue
            loop_node = refused
            rname = self.names.get(root, "value")
            walks_table = isinstance(loop_node, ForStmt) and is_a(self.tf.expr_types.get(loop_node.iterable.node_id, ""), "HashMap", "HashSet")
            line = loop_node.span.line if getattr(loop_node, "span", None) else "?"
            fix = ("finish the loop before mutating the container, or collect new values in a "
                   "temporary list and append them after the loop")
            if walks_table:
                every = "keys" if is_a(self.tf.expr_types[loop_node.iterable.node_id], "HashMap") else "to_vec"
                fix = f"go over '{render(loop_node.iterable)}.{every}()', which is a list of its own" + (
                    ", or write 'for (key, mut value) in ...' to change the values" if every == "keys" and not loop_node.mutable else "")
            where = "match" if isinstance(loop_node, Match) else "iteration"
            self._err(ErrorCode.E232_CHANGED_WHILE_VIEWED,
                      f"{what} invalidates the active {where} over '{rname}' ({where.replace('iteration', 'loop')} at line {line})",
                      node,
                      counterexample={"container": rname, "loop_line": line, "operation": what},
                      suggested_fix=fix)

    def _check_positions(self, body):
        """The list is another one now: each position is compared with its length again."""
        indices = [x.node_id for x in walk(body) if isinstance(x, Index)]
        self.tf.bounds_proven.difference_update(indices)
        for node_id in indices:
            self.tf.bounds_evidence.pop(node_id, None)

    def _iteration_conflicts(self, loop, path, deep):
        it = loop.scrutinee if isinstance(loop, Match) else loop.iterable
        if isinstance(loop, Match) and isinstance(it, MethodCall):  # m.get(k)
            it = it.obj
        if isinstance(it, RangeExpr):
            return not deep and path == self._path(it.end.obj)
        if deep and isinstance(loop, ForStmt) and loop.mutable:  # `for (k, mut v) in m` changes the values itself
            return False
        return paths_conflict(path, self._path(it))

    # ---- expressions ----
    def _expr(self, e, mode, state, active_iters):
        if e is None:
            return
        if isinstance(e, Lit):
            return
        if isinstance(e, Var):
            return self._expr_var(e, mode, state, active_iters)
        if isinstance(e, InOutArg):
            self._expr(e.expr, "borrow", state, active_iters)
            return
        if isinstance(e, OldExpr):
            self._expr(e.expr, mode, state, active_iters)
            return
        if isinstance(e, (Unary, Cast)):
            self._expr(e.operand if isinstance(e, Unary) else e.expr, "value", state, active_iters)
            return
        if isinstance(e, (Binary, Compare, BoolOp, Implies)):
            self._expr(e.left, "value", state, active_iters)
            self._expr(e.right, "value", state, active_iters)
            return
        if isinstance(e, Field):
            if mode == "move" and self.owns(self.tf.expr_types.get(e.node_id, "")) and not self._copies(e):
                self._err(ErrorCode.E221_PARTIAL_MOVE, f"'{render(e)}' stays part of its struct and cannot be moved out", e,
                          suggested_fix=f"use '{render(e)}' where it stands: it cannot be copied")
            self._expr(e.obj, "borrow", state, active_iters)
            return
        if isinstance(e, Index):
            return self._expr_index(e, mode, state, active_iters)
        if isinstance(e, Call):
            self._call(e, state, active_iters)
            return
        if isinstance(e, MethodCall):
            self._method_call(e, state, active_iters)
            return
        if isinstance(e, StructLit):
            for fi in e.fields:
                self._expr(fi.value, "move" if self.owns(self.tf.expr_types[fi.value.node_id]) else "value", state, active_iters)
            return
        if isinstance(e, TupleLit):
            self._operands([(x, self._value_mode(x)) for x in e.items], state, active_iters)
            return
        if isinstance(e, TupleIndex):
            if mode == "move" and self.owns(self.tf.expr_types.get(e.node_id, "")) and not self._copies(e):
                self._err(ErrorCode.E221_PARTIAL_MOVE, "cannot move a tuple field", e,
                          suggested_fix="take the whole tuple apart: 'let (a, b) = t'")
            self._expr(e.obj, "borrow", state, active_iters)
            return
        if isinstance(e, ClosureExpr):
            if e.is_block:
                for st in e.body:
                    self._stmt(st, state, active_iters)
            else:
                self._expr(e.body, "value", state, active_iters)
            return
        if isinstance(e, EnumInit):
            for a in e.args:
                at = self.tf.expr_types.get(a.node_id, "")
                self._expr(a, "move" if self.owns(at) else "value", state, active_iters)
            return
        from core.tree import BlockExpr
        if isinstance(e, BlockExpr):
            return self._expr_block_expr(e, mode, state, active_iters)
        if isinstance(e, IfExpr):
            self._expr(e.test, "value", state, active_iters)
            base_moved = dict(state["moved"])
            st_then = {"moved": dict(base_moved)}
            self._run_block_with_tail(e.then_stmts, e.then_expr, mode, st_then, active_iters)
            st_else = {"moved": dict(base_moved)}
            self._run_block_with_tail(e.else_stmts, e.else_expr, mode, st_else, active_iters)
            self._join(state, [st_then, st_else])
            return
        if isinstance(e, Match):
            return self._expr_match(e, mode, state, active_iters)
        if isinstance(e, Quantifier):
            self._expr(e.iterable, "borrow", state, active_iters)
            self._expr(e.body, "value", state, active_iters)
            return
        if isinstance(e, RangeExpr):
            self._expr(e.start, "value", state, active_iters)
            self._expr(e.end, "value", state, active_iters)
            return

    def _copies(self, e) -> bool:
        """A value taken out of a place that keeps it is copied, so every variable has a value of its own."""
        if not can_clone(self.tf.expr_types.get(e.node_id), self.typed.structs, self.typed.enums):
            return False
        self.tf.builtin_calls[e.node_id] = {"kind": "lib_copy"}
        return True

    def _lent(self, key, state) -> bool:
        """The key of a new item is a copy, and what it is copied from stays as it is until the item is put in:
        then only a key that the map does not have yet needs the copy."""
        if isinstance(key, Call) and self.tf.builtin_calls.get(key.node_id, {}).get("kind") == "lib_from_str":
            return isinstance(key.args[0], Lit)
        first = owner(key)
        decl = self.tf.resolved.get(first.node_id) if isinstance(first, Var) and not has_index(key) else None
        return self.tf.builtin_calls.get(key.node_id, {}).get("kind") == "lib_copy" and decl in self.fixed and decl not in state["moved"]

    def _expr_var(self, e, mode, state, active_iters):
        decl = self.tf.resolved.get(e.node_id)
        if decl is not None:
            if mode == "move" and e.node_id in self.copied and self._copies(e):
                return self._use_var(decl, e, "borrow", state)
            if mode == "move" and decl in self.owned:
                if decl not in self.borrowed_params:
                    self._check_invalidation(e, "move", e, active_iters)
                if decl in self.borrowed_params:
                    if self._copies(e):
                        return self._use_var(decl, e, "borrow", state)
                    param = any(p.node_id == decl and p.mode == "inout" for p in self.tf.ast.params)
                    self._err(ErrorCode.E229_USED_AFTER_MOVE,
                              "cannot move the owner out of an mut parameter" if param else
                              f"cannot move borrowed value '{self.names.get(decl, e.name)}' out of its owner", e,
                              suggested_fix="take the owner by value instead of mut" if param else
                              f"use '{e.name}' where it stands: it cannot be copied")
            self._use_var(decl, e, mode, state)

    def _expr_index(self, e, mode, state, active_iters):
        self._expr(e.obj, "borrow", state, active_iters)
        self._operands([(e.index, "value")], state, active_iters, hold=(e.obj,))
        if self.tf.builtin_calls.get(e.node_id, {}).get("kind") == "map_slot":
            self._check_invalidation(e.obj, "a new key", e, active_iters)  # it may move the entries
        if mode == "move":
            et = self.tf.expr_types.get(e.node_id, "")
            if self.owns(et) and not self._copies(e):
                self._err(
                    ErrorCode.E229_USED_AFTER_MOVE,
                    f"this item, {et}, cannot be taken out of its list like this",
                    e,
                    counterexample={"element_type": et},
                    suggested_fix="take it out of the list with '.pop()' or '.remove(i)', or use it where it stands: it cannot be copied",
                )

    def _expr_block_expr(self, e, mode, state, active_iters):
        be = {
            "scope_depth": len(self.defer_scopes),
            "ret_type": self.tf.expr_types.get(e.node_id, ""),
            "returns": [],
        }
        self.block_expr_stack.append(be)
        try:
            self._run_block_with_tail(e.statements, e.tail, mode, state, active_iters)
        finally:
            self.block_expr_stack.pop()
        exits = list(be["returns"])
        if not state.get("terminated"):
            exits.append({"moved": dict(state["moved"])})
        if exits:
            self._join(state, exits)

    def _expr_match(self, e, mode, state, active_iters):
        info = self.tf.match_info.get(e.node_id, {})
        info.setdefault("borrow", only_looks(e, self.tf, self.typed))
        if e.node_id in self.copied:  # an arm changes what the match looks at
            info["borrow"] = False
            self.copied.add(e.scrutinee.node_id)
        borrow = info.get("borrow")
        if self.tf.builtin_calls.get(e.scrutinee.node_id, {}).get("kind") in ("lib_get", "lib_look"):  # m.get(k): what m holds, or a copy
            self.tf.builtin_calls[e.scrutinee.node_id]["kind"] = "lib_look" if borrow else "lib_get"
        self._expr(e.scrutinee, "borrow" if borrow else "move", state, active_iters)
        base_moved = dict(state["moved"])
        roots = self._roots(e.scrutinee) if borrow else ()
        outer_iters, outer_borrowed = active_iters, self.borrowed_params
        branches = []
        for arm in e.arms:
            st = {"moved": dict(base_moved)}
            for b in arm.pattern.bindings:  # new variables each time, also in a loop
                self.names[b.node_id] = b.name
                st["moved"].pop(b.node_id, None)
            guard = getattr(arm.pattern, "guard", None)
            owned = [b for b in arm.pattern.bindings if b.name != "_" and not b.name.startswith("__look")
                     and self.owns(self.decl_types.get(b.node_id, ""))] if borrow else ()
            looked = {**outer_iters, **{r: (*outer_iters.get(r, ()), e) for r in roots}}
            if owned:  # names for parts that the matched value still owns
                active_iters = looked
                self.element_roots.update((b.node_id, roots) for b in owned)
                self.borrowed_params = outer_borrowed | {b.node_id for b in owned}
            if guard is not None:
                # A failed guard passes the value on to the next arm.
                bound = {b.node_id for b in arm.pattern.bindings}
                previous = self.borrowed_params
                self.borrowed_params = previous | bound
                self._expr(guard, "value", st, looked)  # the arms below look at the same value
                self.borrowed_params = previous
                base_moved = dict(st["moved"])
            if arm.body_kind == "expr":
                self._expr(arm.body, mode, st, active_iters)
            else:
                self._run_block(arm.body, st, active_iters)
            branches.append(st)
            active_iters, self.borrowed_params = outer_iters, outer_borrowed
        self._join(state, branches)

    def _call(self, e, state, active_iters):
        bi = self.tf.builtin_calls.get(e.node_id)
        if bi:
            kind = bi.get("kind")
            if kind == "lib_hole":
                self.tf.holes[e.node_id] = replace(self.tf.holes[e.node_id], gone=frozenset(state["moved"]))
                return
            if kind == "lib_box":
                return self._expr(e.args[0], "move", state, active_iters)
            if kind == "lib_take":
                self._expr(e.args[0], "borrow", state, active_iters)
                return self._check_invalidation(e.args[0], "this change", e, active_iters)
            if kind in ("lib_with_box_mut", "lib_with_cstr"):
                arg, clo = e.args
                self._expr(arg, "borrow", state, active_iters)
                self._hold(arg)
                self.borrowed_params.add(clo.node_id)
                self._expr(clo.body, "move" if self.owns(self.tf.expr_types[e.node_id]) else "value", state, active_iters)
                self.borrowed_params.discard(clo.node_id)
                self.held.pop()
                return
            if kind == "lib_sort_by":
                seq, clo = e.args
                self._expr(seq, "borrow", state, active_iters)
                if self._can_be_viewed(self.tf.expr_types.get(seq.expr.node_id, "")):
                    self._check_invalidation(seq, "sort_by()", e, active_iters)
                params = {did for did, _n, _t in bi["params"]}
                for did, nm, _t in bi["params"]:
                    self.names[did] = nm
                    self.element_roots[did] = self._roots(seq)
                self._hold(seq)
                previous = self.borrowed_params
                self.borrowed_params = previous | params
                # The body runs any number of times, so a move inside it repeats.
                outer_moves = set(state["moved"])
                self._expr(clo.body, "value", state, active_iters)
                self._check_unread(clo.body, seq, params)
                own = params | self._declared_inside(clo.body)
                for decl in set(state["moved"]) - outer_moves - own:
                    self._report_moved(decl, clo, state)
                self.borrowed_params = previous
                self.held.pop()
                return
            if kind in ("lib_mutex_new", "lib_box_into_raw"):
                self._expr(e.args[0], "move", state, active_iters)
                return
            if kind == "lib_try":
                self._expr(e.args[0], "move", state, active_iters)
                err_st = {"moved": dict(state["moved"])}
                self._run_defers_from(0, err_st, active_iters)
                return
            self._operands([(a, self._value_mode(a) if kind in ("array_of", "array_fill") else "value") for a in e.args], state, active_iters)
            return
        if e.name == "bit_eq":
            for a in e.args:
                self._expr(a, "value", state, active_iters)
            return
        enum_info = self.tf.enum_inits.get(e.node_id)
        if enum_info is not None:
            for a in e.args:
                self._expr(a, "move", state, active_iters)
            return
        raw = self.typed.functions.get(self.tf.call_targets.get(e.node_id))
        if raw is None:
            # Function pointer or extern call: a by-value owner still changes hands.
            self._operands([(a, self._value_mode(a)) for a in e.args], state, active_iters)
            return
        self._user_args(raw, raw.ast.params, e.args, e, state, active_iters)

    def _user_args(self, raw, params, args, e, state, active_iters, hold=()):
        name = raw.canonical_name or raw.ast.name
        modes = []
        for p, arg in zip(params, args):
            pt = raw.param_types.get(p.node_id, p.type)
            inout = p.mode == "inout" or isinstance(arg, InOutArg)
            modes.append((arg, "borrow" if inout else READ if p.mode == READ else "move" if self.owns(pt) else "value"))
        self._operands(modes, state, active_iters, hold)
        for p, arg in zip(params, args):
            pt = raw.param_types.get(p.node_id, p.type)
            if p.mode == "inout" or isinstance(arg, InOutArg):
                elem = slice_elem(pt)
                if self._can_be_viewed(pt):
                    self._check_call_mutation(arg, args, f"call to '{name}'", e, active_iters)
                elif elem is not None and self._can_be_viewed(elem):
                    self._check_call_mutation(arg, args, f"call to '{name}'", e, active_iters, elements=True)

    def _check_call_mutation(self, arg, args, what, e, active_iters, elements=False):
        """The callee may resize or replace `arg`; other arguments must not view it."""
        depth = len(self.held)
        for other in args:
            if other is not arg and not isinstance(other, InOutArg) and is_borrow_type(
                    self.tf.expr_types.get(other.node_id, "")):
                self._hold(other)
        target = arg.expr if isinstance(arg, InOutArg) else arg
        if elements:
            target = Index(span=target.span, node_id=-1, obj=target, index=None)
        self._check_invalidation(target, what, e, active_iters)
        del self.held[depth:]

    def _method_call(self, e, state, active_iters):
        bi = self.tf.builtin_calls.get(e.node_id)
        if bi:
            kind = bi.get("kind")
            if kind == "lib_into_inner":
                self._expr(e.obj, "move", state, active_iters)
                return
            if kind == "lib_chan_send":
                self._expr(e.obj, "borrow", state, active_iters)
                self._operands([(e.args[0], self._value_mode(e.args[0]))], state, active_iters, hold=(e.obj,))
                return
            if kind in ("lib_insert", "lib_set_insert"):
                self._expr(e.obj, "borrow", state, active_iters)
                self._operands([(a, "move") for a in e.args], state, active_iters, hold=(e.obj,))
                if kind == "lib_insert":
                    self.tf.builtin_calls[e.node_id] = dict(bi, lent_key=self._lent(e.args[0], state))
                self._check_call_mutation(e.obj, e.args, f"{e.name}()", e, active_iters)
                return
            if kind == "lib_unwrap_or":
                ot = self.tf.expr_types.get(e.obj.node_id, "")
                self._expr(e.obj, "move" if self.owns(ot) else "value", state, active_iters)
                for a in e.args:
                    at = self.tf.expr_types.get(a.node_id, "")
                    self._expr(a, "move" if self.owns(at) else "value", state, active_iters)
                return
            if kind in MUTATING_KINDS:
                if not kind.startswith("slice_"):
                    self._check_invalidation(e.obj, f"{e.name}()", e, active_iters)
                self._expr(e.obj, "borrow", state, active_iters)
                owning = kind in ("vec_push", "vec_resize")
                self._operands([(a, self._value_mode(a) if owning else "value") for a in e.args],
                               state, active_iters, hold=(e.obj,))
                if not kind.startswith("slice_") and any(
                        is_borrow_type(self.tf.expr_types.get(a.node_id, "")) for a in e.args):
                    self._check_call_mutation(e.obj, e.args, f"{e.name}()", e, active_iters)
                return
            if kind == "lib_get" and not can_clone(self.tf.expr_types[e.node_id], self.typed.structs, self.typed.enums):
                self._err(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{render(e)}' would copy a value that cannot be copied", e,
                          suggested_fix=f"look at it where it is: 'if let x = {render(e)} {{ ... }}'")
            # slice views and read-only container methods
            self._expr(e.obj, "borrow", state, active_iters)
            self._operands([(a, "value") for a in e.args], state, active_iters, hold=(e.obj,))
            return
        minfo = self.tf.method_calls.get(e.node_id)
        if minfo:
            raw = self.typed.functions.get(minfo["callee"])
            recv_t = minfo.get("receiver_type", "")
            is_self_move = not minfo.get("self_mode") and self.owns(recv_t)
            if is_self_move:
                root = self._root_of_expr(e.obj)
                if root is not None and root in active_iters:
                    self._check_invalidation(e.obj, f"move into '{minfo['callee']}'", e, active_iters)
                self._expr(e.obj, "move", state, active_iters)
            else:
                if minfo.get("self_mode") == "inout" and self._can_be_viewed(recv_t):
                    self._check_invalidation(e.obj, f"call to '{minfo['callee']}'", e, active_iters)
                self._expr(e.obj, "borrow", state, active_iters)
            if raw is not None:
                self._user_args(raw, raw.ast.params[1:], e.args, e, state, active_iters,
                                hold=() if is_self_move else (e.obj,))
                if minfo.get("self_mode") == "inout" and self._can_be_viewed(recv_t):
                    self._check_call_mutation(e.obj, e.args, f"call to '{minfo['callee']}'", e, active_iters)
            else:
                for a in e.args:
                    self._expr(a, "value", state, active_iters)
            return
        # scalar builtin method (abs / max / popcnt / ...)
        self._expr(e.obj, "value", state, active_iters)
        self._operands([(a, "value") for a in e.args], state, active_iters)

    # ---- statements ----
    def _lvalue_read(self, target, state, active_iters):
        if isinstance(target, Var):
            decl = self.tf.resolved.get(target.node_id)
            typ = self.decl_types.get(decl, self.tf.expr_types.get(target.node_id, ""))
            if self.owns(typ) and decl is not None:
                # Assigning a new value into an owned variable re-initializes it.
                return
            return
        if isinstance(target, Index):
            self._expr(target, "borrow", state, active_iters)
            return
        if isinstance(target, (Field, TupleIndex)):
            self._expr(target.obj, "borrow", state, active_iters)
            return

    @staticmethod
    def _join(state, branches):
        # Only paths reaching this point can invalidate an owner here.
        live = [branch["moved"] for branch in branches if not branch.get("terminated")]
        state["moved"] = {decl: info for moved in live for decl, info in moved.items()}
        state["terminated"] = not live

    def _run_defer_list(self, defers, state, active_iters):
        for d in reversed(defers):
            self._run_block(d.body, state, active_iters)

    def _run_defers_from(self, start_depth: int, state, active_iters):
        if start_depth >= len(self.defer_scopes):
            return
        snapshots = [list(sc) for sc in self.defer_scopes[start_depth:]]
        for sc in reversed(snapshots):
            self._run_defer_list(sc, state, active_iters)

    def _run_block(self, stmts, state, active_iters):
        self.defer_scopes.append([])
        for st in stmts:
            self._stmt(st, state, active_iters)
        defers = self.defer_scopes.pop()
        if not state.get("terminated"):
            self._run_defer_list(defers, state, active_iters)

    def _declared_inside(self, node) -> set[int]:
        """Variables declared by statements anywhere inside `node`."""
        found = set()
        for x in walk(node):
            if isinstance(x, (LetStmt, ForStmt, LockStmt)):
                found.add(x.node_id)
            elif isinstance(x, TupleLetStmt):
                info = self.tf.tuple_lets.get(x.node_id, {})
                found |= {d for d, _n, _t in info.get("decls", ())} | {info.get("left_decl"), info.get("right_decl")}
        return found

    def _out_of_turn(self, value, rest):
        """`t == next(mut t)`: the right side got a hidden variable in front of the comparison. `t` stands further left, so it counts
        as read already."""
        turn = value.span
        for x in rest:
            whole = x.span if x is not None else None
            if whole is None or turn is None or whole.file != turn.file or (whole.line, whole.col) >= (turn.line, turn.col) or \
                    whole.length <= turn.line - whole.line + turn.col - (whole.col if whole.line == turn.line else 1):
                continue  # `value` is no part of it: what a closure does comes after its arguments, wherever it is written
            for part in walk(x):
                if isinstance(part, (Var, *PARTS)) and part.span and (whole.line, whole.col) <= (part.span.line, part.span.col) < (turn.line, turn.col):
                    self._hold(part)

    def _run_block_with_tail(self, stmts, tail_expr, tail_mode, state, active_iters):
        self.defer_scopes.append([])
        for i, st in enumerate(stmts):
            depth = len(self.held)
            if isinstance(st, LetStmt) and st.name[:2] == "__":
                self._out_of_turn(st.value, (*stmts[i + 1:], tail_expr))
            self._stmt(st, state, active_iters)
            del self.held[depth:]
        if tail_expr is not None and state.get("terminated"):
            self.tf.never_runs.add(tail_expr.node_id)
        elif tail_expr is not None:
            self._expr(tail_expr, tail_mode, state, active_iters)
        defers = self.defer_scopes.pop()
        if not state.get("terminated"):
            # The tail value is computed before the block's defers run.
            held = tail_expr is not None and is_borrow_type(self.tf.expr_types.get(tail_expr.node_id, ""))
            if held:
                self._hold(tail_expr)
            self._run_defer_list(defers, state, active_iters)
            if held:
                self.held.pop()

    def _loop(self, s, state, active_iters):
        # Monotone may-move analysis. A continue reaches the next test, a break
        # reaches the exit, and neither reaches the following statement.
        head = dict(state["moved"])
        while True:
            body = {"moved": dict(head)}
            if isinstance(s, WhileStmt):
                self._expr(s.test, "value", body, active_iters)
            exits = dict(body["moved"])  # zero iterations or false test
            back = {}
            loop_scope_depth = len(self.defer_scopes)
            self.loops.append((exits, back, s.label, loop_scope_depth))
            try:
                self._run_block(s.body, body, active_iters)
            finally:
                self.loops.pop()
            if not body.get("terminated"):
                back.update(body["moved"])
            if back.keys() <= head.keys():
                state["moved"] = exits
                return
            head.update(back)

    def _stmt(self, s, state, active_iters):
        if state.get("terminated"):
            self.tf.never_runs.add(s.node_id)
            return
        previous = self.current_views
        self.current_views = self.live.get(s.node_id, ())
        try:
            self._check_stmt(s, state, active_iters)
        finally:
            self.current_views = previous

    def _check_stmt(self, s, state, active_iters):
        if isinstance(s, LetStmt):
            typ = self.tf.decl_types.get(s.node_id, "")
            if s.lent and self.owns(typ):  # what the loop goes over still owns it
                self._expr(s.value, "borrow", state, active_iters)
                self.element_roots[s.node_id] = self._roots(s.value)
                self.borrowed_params = self.borrowed_params | {s.node_id}
            else:
                self._expr(s.value, "move" if self.owns(typ) else "value", state, active_iters)
            state["moved"].pop(s.node_id, None)
            return
        if isinstance(s, TupleLetStmt):
            return self._check_tuple_let(s, state, active_iters)
        if isinstance(s, AssignStmt):
            return self._check_assign(s, state, active_iters)
        if isinstance(s, CompoundAssignStmt):
            return self._check_compound_assign(s, state, active_iters)
        if is_panic(s):
            self._expr(s.expr, "value", state, active_iters)
            state["terminated"] = True
            return
        if isinstance(s, ExprStmt):
            owned = self.owns(self.tf.expr_types.get(s.expr.node_id, ""))
            self._expr(s.expr, "move" if owned else "value", state, active_iters)
            return
        if isinstance(s, ReturnStmt):
            return self._check_return(s, state, active_iters)
        if isinstance(s, IfStmt):
            return self._check_if(s, state, active_iters)
        if isinstance(s, WhileStmt):
            self._loop(s, state, active_iters)
            return
        if isinstance(s, ForStmt):
            return self._check_for(s, state, active_iters)
        if isinstance(s, UnsafeStmt):
            self._run_block(s.body, state, active_iters)
            return
        if isinstance(s, LockStmt):
            return self._check_lock(s, state, active_iters)
        if isinstance(s, ParallelForStmt):
            return self._check_parallel_for(s, state, active_iters)
        if isinstance(s, ParallelScopeStmt):
            return self._check_parallel_scope(s, state, active_iters)
        if isinstance(s, DeferStmt):
            if self.defer_scopes:
                self.defer_scopes[-1].append(s)
            return
        if isinstance(s, (BreakStmt, ContinueStmt)):
            if self.loops:
                target_entry = self.loops[-1]
                if s.label is not None:
                    for entry in reversed(self.loops):
                        if len(entry) >= 3 and entry[2] == s.label:
                            target_entry = entry
                            break
                exits, back = target_entry[0], target_entry[1]
                target_depth = target_entry[3] if len(target_entry) >= 4 else 0
                self._run_defers_from(target_depth, state, active_iters)
                target = exits if isinstance(s, BreakStmt) else back
                target.update(state["moved"])
            state["terminated"] = True

    def _check_tuple_let(self, s, state, active_iters):
        tl = self.tf.tuple_lets.get(s.node_id)
        if tl and tl.get("kind") == "tuple_unpack":
            vt = self.tf.expr_types.get(s.value.node_id, "")
            self._expr(s.value, "move" if self.owns(vt) else "value", state, active_iters)
            for did, _nm, _et in tl.get("decls", []):
                if did is not None:
                    state["moved"].pop(did, None)
            return
        if isinstance(s.value, Call) and s.value.args:
            self._expr(s.value.args[0], "borrow", state, active_iters)
            self._operands([(a, "value") for a in s.value.args[1:]], state, active_iters, hold=s.value.args[:1])
        elif isinstance(s.value, MethodCall):
            self._expr(s.value.obj, "borrow", state, active_iters)
            self._operands([(a, "value") for a in s.value.args], state, active_iters, hold=(s.value.obj,))
        if tl:
            state["moved"].pop(tl.get("left_decl"), None)
            state["moved"].pop(tl.get("right_decl"), None)

    def _check_assign(self, s, state, active_iters):
        decl = None
        target_type = self.tf.expr_types.get(s.target.node_id, "")
        if isinstance(s.target, Var):
            decl = self.tf.resolved.get(s.target.node_id)
            if self._can_be_viewed(target_type):
                self._check_invalidation(s.target, "assignment", s, active_iters)
        # The value is computed first, and only then is the place looked up: `v[0] = f(v)` reads v after f took it.
        self._expr(s.value, "move" if self.owns(target_type) else "value", state, active_iters)
        if decl is None:
            self._lvalue_read(s.target, state, active_iters)
            if self._can_be_viewed(target_type):
                self._check_invalidation(s.target, "assignment", s, active_iters)
        if decl is not None and self.owns(target_type):
            state["moved"].pop(decl, None)

    def _check_compound_assign(self, s, state, active_iters):
        if not isinstance(s.target, Var):
            self._lvalue_read(s.target, state, active_iters)
        else:
            self._expr(s.target, "borrow", state, active_iters)
        # x op= y reads x before y, so y must leave x's storage in place.
        hold = (s.target,) if has_index(s.target) else ()
        self._operands([(s.value, "value")], state, active_iters, hold=hold)

    def _check_return(self, s, state, active_iters):
        if self.block_expr_stack:
            be = self.block_expr_stack[-1]
            ret_t = be["ret_type"]
            mode = "move" if ret_t and self.owns(ret_t) else "value"
            self._expr(s.value, mode, state, active_iters)
            self._run_defers_from(be["scope_depth"], state, active_iters)
            be["returns"].append({"moved": dict(state["moved"])})
            state["terminated"] = True
            return
        rt = self.tf.ast.return_type
        res_id = self.tf.result_decl_id
        ret_t = self.tf.decl_types.get(res_id, rt) if res_id is not None else rt
        mode = "move" if ret_t is not None and self.owns(ret_t) else "value"
        self._expr(s.value, mode, state, active_iters)
        self._run_defers_from(0, state, active_iters)
        state["terminated"] = True

    def _check_if(self, s, state, active_iters):
        self._expr(s.test, "value", state, active_iters)
        branches = []
        for block in (s.then_body, s.else_body or ()):
            branch = {"moved": dict(state["moved"])}
            self._run_block(block, branch, active_iters)
            branches.append(branch)
        self._join(state, branches)

    def _check_for(self, s, state, active_iters):
        active2 = dict(active_iters)
        it = s.iterable
        if isinstance(it, RangeExpr):
            self._expr(it.start, "value", state, active_iters)
            self._expr(it.end, "value", state, active_iters)
            if isinstance(it.end, Field) and it.end.name == "len" and not is_a(self.tf.expr_types.get(it.end.obj.node_id, ""), "Array"):
                # Memory-safe (bounds are read once, indexes are checked), but resizing
                # that very container is almost always a mistake.
                for root in self._roots(it.end.obj):
                    active2[root] = (*active_iters.get(root, ()), s)
        else:
            self._expr(it, "borrow", state, active_iters)
            roots = self._roots(it)
            active2.update((root, (*active_iters.get(root, ()), s)) for root in roots)
            # The loop variable names an element that the container still owns.
            self.names[s.node_id] = s.var
            self.element_roots[s.node_id] = roots
            previous = self.borrowed_params
            if self.owns(self.tf.loop_var_types.get(s.node_id, "")):
                self.borrowed_params = previous | {s.node_id}
            self._loop(s, state, active2)
            self.borrowed_params = previous
            return
        self._loop(s, state, active2)

    def _check_lock(self, s, state, active_iters):
        self._expr(s.mutex, "borrow", state, active_iters)
        previous = self.borrowed_params.copy()
        root = self._root_of_expr(s.mutex)
        path = field_path(s.mutex)
        if any(r == root and paths_conflict(p, path) for r, p in self.locked):
            self._err(ErrorCode.E201_ALIAS_VIOLATION,
                      f"'{self.names.get(root, 'mutex')}' is already locked here; locking it again deadlocks", s,
                      suggested_fix="use the binding from the outer lock")
        self.locked.append((root, path))
        self.borrowed_params.update((root, s.node_id))
        self._run_block(s.body, state, active_iters)
        self.locked.pop()
        self.borrowed_params = previous

    def _check_parallel_for(self, s, state, active_iters):
        previous = self.borrowed_params.copy()
        self.borrowed_params.update(self.tf.parallel_info[s.node_id]["captured"])
        self._expr(s.iterable.start, "value", state, active_iters)
        self._expr(s.iterable.end, "value", state, active_iters)
        if s.threads is not None:
            self._expr(s.threads, "value", state, active_iters)
        self._loop(s, state, active_iters)
        self.borrowed_params = previous

    def _check_parallel_scope(self, s, state, active_iters):
        base = dict(state["moved"])
        branches = []
        previous = self.borrowed_params.copy()
        for br, info in zip(s.branches, self.tf.parallel_info[s.node_id]["branches"]):
            self.borrowed_params = previous | set(info["captured"])
            st = {"moved": dict(base)}
            self._run_block(br.body, st, active_iters)
            branches.append(st)
        self.borrowed_params = previous
        if branches:
            self._join(state, branches)

    def _can_be_kept(self, place):
        """`old(...)` remembers the place from before the call."""
        kind = self.tf.expr_types[place.node_id]
        if not can_clone(kind, self.typed.structs, self.typed.enums):
            self._err(ErrorCode.E215_IMPURE_CONTRACT, f"old(...) needs a copy of '{render(place)}' from before the call, and {readable(kind)} cannot be copied",
                      place, suggested_fix="name the part that matters: 'old(x.size)'")
        return place

    def run(self) -> list[Diagnostic]:
        self._state = {"moved": {}}
        # Contracts are read-only views of the entry state.
        borrowed, self.borrowed_params = self.borrowed_params, {self.tf.result_decl_id, *(p.node_id for p in self.tf.ast.params)}
        for clause in list(self.tf.ast.requires) + list(self.tf.ast.ensures):
            st = {"moved": {}}
            self._expr(clause, "borrow", st, {})
        self.borrowed_params = borrowed
        before_call(self.tf.ast.ensures, self._can_be_kept)
        self._state = {"moved": {}}
        self._run_block(self.tf.ast.body, self._state, {})
        return self.diags


@dataclass
class OwnershipPass:
    typed: object
    ns: object
    diagnostics: list[Diagnostic] = field(default_factory=list)

    def run(self) -> list[Diagnostic]:
        self.diagnostics.extend(check_ref_escape_types(self.ns))
        for canonical in self.typed.function_order:
            tf = self.typed.functions[canonical]
            if tf.before:
                continue
            copied = set()
            while True:
                rules = FunctionOwnership(tf, self.typed, copied)
                found = rules.run()
                if not rules.reused:
                    break
                copied |= rules.reused  # look again: other paths may give the same text away
            self.diagnostics.extend(found)
        return self.diagnostics


def run_ownership(typed, ns) -> list[Diagnostic]:
    return OwnershipPass(typed, ns).run()


def whole_copies(typed, *, in_loops_only: bool = False) -> list[Diagnostic]:
    """Where the program copies a whole text, list or the like without the word `clone`."""
    found = {}

    def scan(node, tf, depth: int):
        if isinstance(node, (tuple, list)):
            for child in node:
                scan(child, tf, depth)
            return
        if not isinstance(node, Node):
            return
        next_depth = depth + int(isinstance(node, (ForStmt, WhileStmt, ParallelForStmt)))
        if tf.builtin_calls.get(node.node_id, {}).get("kind") == "lib_copy" and (not in_loops_only or depth > 0):
            typ = tf.expr_types[node.node_id]
            kind = readable(typ)
            elem = vec_elem(typ)
            where = f"inside a loop (depth {depth})" if depth > 0 else "here"
            fix = (f"nothing is wrong; where speed counts, pass a view (Slice[{readable(elem)}]), use the value here for the last time, or let the function only look at it"
                   if elem is not None else "nothing is wrong; where speed counts, use the value here for the last time, or let the function only look at it")
            found.setdefault((node.span.file, node.span.line, node.span.col, kind), Diagnostic(
                ErrorCode.W301_WHOLE_COPY, f"'{render(node)}' is copied {where} ({kind}), because its owner keeps it",
                severity="warning", span=node.span, node_id=node.node_id, suggested_fix=fix))
        for child in children(node):
            scan(child, tf, next_depth)

    for tf in typed.functions.values():
        if tf.module_id == UNIT:
            continue
        for stmt in tf.ast.body:
            scan(stmt, tf, 0)
    return [found[key] for key in sorted(found)]
