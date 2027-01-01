"""Statement, alias/slice, split_at, and bounds checking (Sema Pass 2b)."""
from __future__ import annotations

from core.layout import FLOAT_TYPES, INT_TYPES, NUM_TYPES
from contextlib import contextmanager


from syntax import hints
from syntax.display import readable
from core.tree import LockStmt, UnsafeStmt, replace
from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, Call, ClosureExpr, Compare, CompoundAssignStmt, ContinueStmt, DeferStmt,
    Node, ExprStmt, Field, ForStmt, IfStmt, Index, InOutArg, LetStmt, Lit, MethodCall, ParallelForStmt,
    ParallelScopeStmt, RangeExpr, ReturnStmt, TupleIndex, TupleLetStmt, TupleLit, Unary, Var, WhileStmt, render, replaced, walk,
)
from core.diagnostics import ErrorCode
from sema.names.library import is_map
from core.flow import is_panic
from core.types import args_of, is_a, is_ptr, list_elem, made, own_elem, slice_elem, split_tuple_types, stored_key, vec_elem
from sema.common import is_int_lit, is_none_value, kept_type, NEVER, STATIC_BORROW, OpenVar, VarInfo, _Abort, is_borrow_type, merge_borrows, storage_origins
from sema.common import is_numeric_lit, counts_back
from sema.forms.adapt import _Again
from sema.forms.methods import kind_of
from sema.forms.rewrite import TEXT, has_call
from sema.owners.places import field_path, has_index, owner, steps
from sema.types.parallel import PARALLEL


PLAIN = (Lit, Var, Field, TupleIndex, Unary, Binary, Compare)


def _blocks_in(node):
    """The blocks of statements directly inside `node`."""
    for name, value in node.__dict__.items():
        if isinstance(value, tuple) and value and name in ("body", "then_body", "else_body", "then_stmts", "else_stmts"):
            yield value
        else:
            for x in value if isinstance(value, tuple) else (value,):
                if isinstance(x, Node):
                    yield from _blocks_in(x)


class _StmtsMixin:
    @contextmanager
    def _no_exit(self, where):
        """Inside this body `return`, `?` and the loops around it are out of reach."""
        saved = self.now.loop_labels, self.now.exit_barrier
        self.now.loop_labels, self.now.exit_barrier = [], where
        try:
            yield
        finally:
            self.now.loop_labels, self.now.exit_barrier = saved

    def _check_exit(self, what, node):
        if self.now.exit_barrier:
            self.error(ErrorCode.E219_INVALID_CONTROL_FLOW, f"'{what}' is not allowed inside {self.now.exit_barrier}", node)

    def check_block(self, stmts, scopes, return_type):
        scopes.push()
        starts, i = [], 0
        try:
            while i < len(stmts):
                stmt = stmts[i]
                starts[i:] = [self._here(scopes)]
                i += 1
                try:
                    self.check_stmt(stmt, scopes, return_type)
                except _Again as told:  # go on from the last statement that began before anybody looked at the variable
                    i = next((n for n in reversed(range(i)) if told.may_start(starts[n])), None)
                    if i is None:
                        raise
                    self._settle(told, starts[i], scopes)
                except _Abort:
                    if self.now.unsure is None:
                        if not any(decl not in self.told and var.info.read != NEVER for decl, var in self.now.open.items()):
                            raise
                        self.now.unsure = len(self.diagnostics) - 1
                    # A variable was read whose type is not known yet, so this may be no mistake. Look on, also inside this statement,
                    # for a line that says it; if there is none, this is the error to report.
                    for inner in _blocks_in(stmt):
                        self.check_block(inner, scopes, return_type)
                    del self.diagnostics[self.now.unsure + 1:]
        finally:
            scopes.pop()

    def _bad_redeclare(self, name, scope, node):
        """A new variable may take the name of an older one; two parameters or bindings of one pattern may not."""
        if scope is not None and scope.in_current(name) and not isinstance(node, (LetStmt, TupleLetStmt)):
            self.error(ErrorCode.E217_DUPLICATE_DEFINITION, f"'{name}' is already defined in this scope", node)

    # ---- alias / provenance helpers (5B) ----
    def _bound_desc(self, expr):
        if isinstance(expr, Lit) and isinstance(expr.value, int) and not isinstance(expr.value, bool):
            return {"kind": "const", "value": int(expr.value), "text": str(int(expr.value))}
        if isinstance(expr, Var):
            decl = self.tf.resolved.get(expr.node_id)
            if decl is not None and not self.now.mutable.get(decl):
                return {"kind": "immutable", "decl": decl}
        return {"kind": "expr", "text": render(expr).replace(" ", "")}

    def _alias_storage(self, decl):
        ai = self.tf.alias_info.get(decl)
        if not ai:
            return ("decl", decl), None
        return ai.get("base_storage") or ("decl", decl), ai

    def _looks_into(self, place, decl) -> dict:
        """What a view of `place` looks at. `decl`, the variable it begins with, may be a view itself."""
        storage, src = self._alias_storage(decl)
        return {"base_decl": decl, "base_storage": storage, "deep": self._place_deep(place),
                "path": (src or {}).get("path", ()) + field_path(place)}

    def _place_deep(self, expr):
        """True if a view of this place points inside a container element."""
        first = owner(expr, lambda call: True)
        return has_index(expr) or isinstance(first, Var) and bool(
            self.tf.alias_info.get(self.tf.resolved.get(first.node_id), {}).get("deep"))

    def _borrow_record(self, e):
        """Provenance of a view-valued expression: every owner it may point into.

        This is the only way a borrowed value gets a name, so an expression with
        no rule here is rejected instead of being treated as owner-free.
        """
        while isinstance(e, InOutArg):
            e = e.expr
        ai = self.tf.expr_alias.get(e.node_id)
        if ai is not None:
            return ai
        if isinstance(e, Lit) or self.tf.builtin_calls.get(e.node_id, {}).get("kind") in (
                "constant", "lib_literal", "lib_hole"):
            return STATIC_BORROW
        if isinstance(e, Var):
            decl = self.tf.resolved.get(e.node_id)
            if decl is not None:
                known = self.tf.alias_info.get(decl, {})
                storage, _ = self._alias_storage(decl)
                return {"kind": "view_alias", "base_decl": decl, "base_storage": storage,
                        "path": known.get("path", ()),
                        "readonly": known.get("readonly", False), "deep": known.get("deep", False)}
        if isinstance(e, TupleLit):
            return merge_borrows(self._borrow_record(x) for x in e.items
                                 if is_borrow_type(self.tf.expr_types.get(x.node_id)))
        if isinstance(e, TupleIndex):
            return dict(self._borrow_record(e.obj), readonly=True)
        self.error(ErrorCode.E231_VIEW_RETURNED,
                   f"it is not clear what '{render(e)}' looks at", e,
                   suggested_fix="give that value a name first")

    def _join_borrows(self, node, tails, scopes):
        """Provenance of a value chosen between branches (if / match)."""
        record = merge_borrows(tails)
        outer = {v.decl_id for scope in scopes.stack for v in scope.values()}
        if any(s[1] not in outer for s in storage_origins(record.get("base_storage"))):
            self.error(ErrorCode.E231_VIEW_RETURNED,
                       "this looks at a value that ends with the block it stands in", node,
                       suggested_fix="declare that value in front of the block")
        self.tf.expr_alias[node.node_id] = record

    @staticmethod
    def _bounds_disjoint(a, b):
        def le(x, y):
            if x is None or y is None:
                return False
            if x.get("kind") == "const" and y.get("kind") == "const":
                return x["value"] <= y["value"]
            return x.get("kind") == y.get("kind") == "immutable" and x["decl"] == y["decl"]
        return (le(a.get("hi"), b.get("lo")) or le(b.get("hi"), a.get("lo")))

    def _alias_conflict(self, a, b) -> bool:
        if a == b:
            return True
        sa, ia = self._alias_storage(a)
        sb, ib = self._alias_storage(b)
        if sa != sb:
            from sema.common import storage_origins
            return not set(storage_origins(sa)).isdisjoint(storage_origins(sb))
        if sa is None or sa == ("choice", ()):
            return False
        if ia and ib:
            if (ia.get("kind") == "split_half" and ib.get("kind") == "split_half"
                    and ia.get("tag") == ib.get("tag") and ia.get("side") != ib.get("side")):
                return False
            if ia.get("kind") == "slice_view" and ib.get("kind") == "slice_view":
                if ia.get("base_decl") == ib.get("base_decl") and self._bounds_disjoint(ia, ib):
                    return False
        return True

    def _slice_expr_is_mutable(self, expr, scopes) -> bool:
        while isinstance(expr, InOutArg):
            expr = expr.expr
        ai = self.tf.expr_alias.get(expr.node_id)
        if ai is not None and ai.get("readonly"):
            return False
        if ai is not None and ai.get("kind") in ("if_slice", "static"):
            return not ai.get("readonly", True)
        binfo = self._base_slice_info(expr, scopes)
        if binfo is not None and binfo.get("decl") is not None:
            return bool(self.now.mutable.get(binfo["decl"], False))
        return False

    def _base_slice_info(self, expr, scopes):
        while isinstance(expr, InOutArg):
            expr = expr.expr
        if self._in_constant(expr):
            return {"decl": None, "storage": STATIC_BORROW["base_storage"], "readonly": True, "deep": False, "path": (),
                    "elem": list_elem(self.tf.expr_types[expr.node_id]), "kind": "slice"}
        if isinstance(expr, Var):
            info = scopes.lookup(expr.name)
            if info is None:
                return None
            ve = own_elem(info.type)
            if ve is not None:
                return {"decl": info.decl_id, "storage": ("decl", info.decl_id),
                        "elem": ve, "kind": "vec", "var_decl": info.decl_id}
            se = slice_elem(info.type)
            if se is not None:
                storage, _ = self._alias_storage(info.decl_id)
                return {"decl": info.decl_id, "storage": storage,
                        "path": self.tf.alias_info.get(info.decl_id, {}).get("path", ()),
                        "deep": self.tf.alias_info.get(info.decl_id, {}).get("deep", False),
                        "elem": se, "kind": "slice", "var_decl": info.decl_id}
        if isinstance(expr, (Field, Index, TupleIndex)) and own_elem(self.tf.expr_types.get(expr.node_id, "")):
            root = self._place_root(expr, scopes)
            if root:
                looks = self._looks_into(expr, root[0])
                return dict(decl=root[0], storage=looks["base_storage"], path=looks["path"], deep=looks["deep"],
                            kind="vec", elem=own_elem(self.tf.expr_types[expr.node_id]))
        ai = self.tf.expr_alias.get(expr.node_id)
        if ai:
            return {"decl": ai.get("base_decl"), "storage": ai.get("base_storage"),
                    "readonly": ai.get("readonly", False), "deep": ai.get("deep", False),
                    "path": ai.get("path", ()),
                    "elem": ai.get("elem"),
                    "kind": "slice"}
        return None

    def _check_usize_arg(self, expr, scopes, what, position=False):
        """`position` marks arguments whose bounds check also rejects a negative value."""
        if position:
            t = self._check_index_value(expr, scopes)
        else:
            t = self.check_expr(expr, scopes, expected="usize")
        if t != "usize":
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"{what} must be usize, got {t}", expr,
                       suggested_fix=f"write '{render(expr)} as usize'")
        return t

    def _check_mutable_place(self, expr, scopes, what):
        inner = expr.expr if isinstance(expr, InOutArg) else expr
        root = self._place_root(inner, scopes)
        if root is None:
            self.error(ErrorCode.E202_NOT_A_PLACE,
                       f"{what} changes this, and it is no variable", inner,
                       suggested_fix="give a 'var' or a 'mut' parameter")
        root_decl, root_name = root
        if not self.now.mutable.get(root_decl, False):
            self.error(ErrorCode.E203_IMMUTABLE_PLACE,
                       f"{what} changes '{root_name}', which cannot be changed here", inner,
                       suggested_fix=self._how_to_change(root_name))
        return root

    def _make_slice_alias(self, base, lo_expr, hi_expr, node, elem):
        return {
            "kind": "slice_view", "base_decl": base["decl"],
            "base_storage": base["storage"], "path": base.get("path", ()),
            "readonly": base.get("readonly", False), "deep": base.get("deep", False),
            "lo": self._bound_desc(lo_expr), "hi": self._bound_desc(hi_expr),
            "elem": elem, "expr_node": node.node_id,
        }

    def _check_split_at(self, stmt: TupleLetStmt, scopes):
        if len(stmt.names) != 2:
            self.error(ErrorCode.E210_BAD_CALL,
                       "split_at() gives two parts, and both need a name", stmt,
                       suggested_fix="write 'let (left, right) = split_at(value, mid)'")
        rhs = stmt.value
        if len(rhs.args) != 2:
            self.error(ErrorCode.E210_BAD_CALL, "split_at() takes a list and a position", rhs, suggested_fix="write split_at(mut v, mid)")
        base_expr, mid_expr = rhs.args
        # validate base as place; for Vec/Slice splitting exposes mutable halves.
        inner_base = base_expr.expr if isinstance(base_expr, InOutArg) else base_expr
        base_t = self.check_expr(inner_base, scopes)
        base = self._base_slice_info(inner_base, scopes)
        if base is None or list_elem(base_t) is None:
            self.error(ErrorCode.E210_BAD_CALL,
                       f"split_at() cuts a list, and this is {base_t}", inner_base,
                       suggested_fix="write split_at(mut items, mid)")
        self._check_mutable_place(inner_base, scopes, "split_at base")
        # evaluate mid type
        self._check_usize_arg(mid_expr, scopes, "split_at mid")
        elem = base["elem"]
        alias_base = {
            "kind": "split_half", "base_decl": base["decl"],
            "base_storage": base["storage"], "path": base.get("path", ()),
            "deep": base.get("deep", False),
            "tag": rhs.node_id, "elem": elem,
        }
        decl_ids = []
        for side, name in enumerate(stmt.names):
            self._bad_redeclare(name, scopes, stmt)
            decl_id = self._decl_id(stmt, name)
            scopes.define(name, VarInfo(decl_id, made("Slice", elem), mutable=True,
                                         is_param=False, mode="slice_view", name=name))
            self.tf.decl_types[decl_id] = made("Slice", elem)
            self.now.mutable[decl_id] = True
            ai = dict(alias_base)
            ai["side"] = side
            self.tf.alias_info[decl_id] = ai
            decl_ids.append(decl_id)
        self.tf.tuple_lets[stmt.node_id] = {
            "kind": "split_at", "base_decl": base["decl"], "elem": elem,
            "base_kind": base.get("kind"), "left_decl": decl_ids[0],
            "right_decl": decl_ids[1], "node_id": rhs.node_id,
        }
        self.tf.builtin_calls[rhs.node_id] = {
            "kind": "split_at", "base_decl": base["decl"], "elem": elem,
            "left_decl": decl_ids[0], "right_decl": decl_ids[1],
            "result_type": made("Slice", elem),
        }

    def check_stmt(self, stmt, scopes, return_type):
        start = self._here(scopes)
        while True:
            try:
                return self._check_stmt(stmt, scopes, return_type)
            except _Again as told:
                again = told
            self._settle(again, start, scopes)

    def _check_stmt(self, stmt, scopes, return_type):
        if isinstance(stmt, UnsafeStmt):
            return self._check_unsafe(stmt, scopes, return_type)
        if isinstance(stmt, LockStmt):
            return self._check_lock(stmt, scopes, return_type)
        if isinstance(stmt, LetStmt):
            return self._check_let(stmt, scopes)
        if isinstance(stmt, TupleLetStmt):
            return self._check_tuple_let(stmt, scopes)
        if isinstance(stmt, AssignStmt):
            return self._check_assign(stmt, scopes)
        if isinstance(stmt, CompoundAssignStmt):
            return self._check_compound_assign(stmt, scopes)
        if isinstance(stmt, ForStmt):
            return self._check_for(stmt, scopes, return_type)
        if isinstance(stmt, ParallelForStmt):
            return self._check_parallel_for(stmt, scopes, return_type)
        if isinstance(stmt, ParallelScopeStmt):
            return self._check_parallel_scope(stmt, scopes, return_type)
        if isinstance(stmt, DeferStmt):
            with self._no_exit("defer block"):
                self.check_block(stmt.body, scopes, return_type)
            return
        if isinstance(stmt, WhileStmt):
            return self._check_while(stmt, scopes, return_type)
        if isinstance(stmt, IfStmt):
            return self._check_if(stmt, scopes, return_type)
        if isinstance(stmt, ReturnStmt):
            return self._check_return(stmt, scopes, return_type)
        if isinstance(stmt, (BreakStmt, ContinueStmt)):
            kw = "break" if isinstance(stmt, BreakStmt) else "continue"
            if not self.now.loop_labels:
                self.error(ErrorCode.E219_INVALID_CONTROL_FLOW, f"'{kw}' outside loop", stmt)
            if kw == "break" and self.now.loop_labels[-1] == PARALLEL and not stmt.label:
                self.error(ErrorCode.E219_INVALID_CONTROL_FLOW, "'break' cannot stop a parallel loop: its other numbers are already running", stmt,
                           suggested_fix="write 'continue' to go on with the next number")
            if stmt.label is not None and stmt.label not in self.now.loop_labels:
                self.error(ErrorCode.E219_INVALID_CONTROL_FLOW,
                           f"unknown loop label '{stmt.label}' in '{kw}'", stmt,
                           suggested_fix=f"write '{stmt.label}:' in front of the loop")
            return
        if isinstance(stmt, ExprStmt):
            if is_panic(stmt) and len(stmt.expr.args) == 1 and not isinstance(stmt.expr.args[0], (Lit, Var)):
                name, let = self._bind(stmt, "text", stmt.expr.args[0])  # freed by nobody: the program ends here
                stop = self._new(stmt, ExprStmt, expr=self._new(stmt, Call, name="panic", args=(self._var(stmt, name),)))
                return self._become(stmt, self._scope(stmt, (let, stop)), scopes, return_type)
            typ = self.check_expr(stmt.expr, scopes, expected="void" if is_panic(stmt) else None)
            if is_a(typ, "Result"):
                text = render(stmt.expr)
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the error of '{text}' is lost here", stmt, suggested_fix=f"write '{text}?' to pass it on, "
                           f"'{text} ?? panic(\"why\")' to stop, 'match' to handle it, or 'let _ = {text}' if it does not matter")
            if isinstance(stmt.expr, (Binary, Compare, BoolOp, Lit, Var, Field, Index, Unary)) and typ != "void":
                self.error(ErrorCode.E104_INVALID_SYNTAX, f"the value of '{render(stmt.expr)}' is not used", stmt,
                           suggested_fix=f"to make it the result of the function, write '-> {typ}' before its '{{'; "
                                         f"to keep it, write 'let x = {render(stmt.expr)}'")
            elif isinstance(stmt.expr, Call) and stmt.expr.name in ("__list", "__repeat", "__map") and typ != "void":
                self.error(ErrorCode.E104_INVALID_SYNTAX, f"the value of '{render(stmt.expr)}' is not used", stmt,
                           suggested_fix="write 'let _ = ...' if the value does not matter; "
                                         "if it was meant to index the value on the line above, keep '[' on that line like 'v[0]'")
            return
        self.error(ErrorCode.E104_INVALID_SYNTAX, f"unsupported statement {type(stmt).__name__}", stmt)

    def _check_unsafe(self, stmt, scopes, return_type):
        with self.in_unsafe():
            self.check_block(stmt.body, scopes, return_type)

    def _check_lock(self, stmt, scopes, return_type):
        mt = self.check_expr(stmt.mutex, scopes)
        if is_a(mt, "Mutex") and not isinstance(stmt.mutex, (Var, Field)):
            self.error(ErrorCode.E206_BAD_OPERAND, f"'lock' opens a Mutex that has a name, and '{render(stmt.mutex)}' is none", stmt,
                       suggested_fix="keep each Mutex in a variable or in a field of a struct; one Mutex can hold the whole list")
        if not is_a(mt, "Mutex"):
            self.error(ErrorCode.E204_TYPE_MISMATCH, "'lock' opens a Mutex, and this is none", stmt)
        inner = args_of(mt)[0]
        self.tf.decl_types[stmt.node_id] = inner
        self.now.mutable[stmt.node_id] = True
        scopes.push()
        scopes.define(stmt.name, VarInfo(stmt.node_id, inner, mutable=True, is_param=False,
                                         mode="lock", name=stmt.name))
        try:
            self.check_block(stmt.body, scopes, return_type)
        finally:
            scopes.pop()

    def _check_let(self, stmt, scopes):
        self._bad_redeclare(stmt.name, scopes, stmt)
        if isinstance(stmt.value, ClosureExpr) and stmt.type_ann is None:
            return self._let_closure(stmt, scopes)
        ann = self.validate_type(stmt.type_ann, stmt) if stmt.type_ann is not None else None
        typ = self._type_of_let(stmt, scopes, ann or self.told.get(stmt.node_id), fixed=ann is not None)
        kind = self._open_kind(typ) if ann is None else None
        if not kind and ann is None and self._plain_numbers(stmt.value):
            self.now.plain[stmt.node_id] = stmt
        if ann is not None and typ != ann:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"the variable is {ann}, and the value is {typ}", stmt)
        if typ == "void":
            self.error(ErrorCode.E204_TYPE_MISMATCH, "this gives no value", stmt)
        names = scopes.as_now() if kind else None
        info = self._define_local(stmt, typ, scopes)
        if kind:
            info.read = NEVER
            self.now.open[stmt.node_id] = OpenVar(kind, stmt, info, names)

    def _type_of_let(self, stmt, scopes, wanted=None, fixed=False):
        if wanted or render(stmt.value) != "None" or scopes.lookup("None"):
            typ = self.check_expr(stmt.value, scopes, expected=wanted)
        else:  # `var best = None`: a later line says of what
            typ = self._store(stmt.value, "Option[?]")
        if stmt.mutable and not fixed and kept_type(typ) != typ:  # a view cannot change; a text of its own can
            typ = self.check_expr(stmt.value, scopes, expected=kept_type(typ))
        return typ

    def _define_local(self, stmt, typ, scopes):
        eff_mutable = stmt.mutable
        if slice_elem(typ) is not None:
            # A local Slice view inherits mutability of the borrowed storage
            # (like &mut [T] in Rust); `let` only fixes the binding, not the pointee.
            eff_mutable = self._slice_expr_is_mutable(self._final(stmt.value), scopes)
        info = VarInfo(stmt.node_id, typ, mutable=eff_mutable, name=stmt.name)
        scopes.define(stmt.name, info)
        self.tf.decl_types[stmt.node_id] = typ
        self.now.mutable[stmt.node_id] = eff_mutable
        if typ == "u8" and self._is_char(stmt.value, scopes):
            self.now.chars.add(stmt.node_id)
        if is_borrow_type(typ):
            self.tf.alias_info[stmt.node_id] = dict(
                self._borrow_record(stmt.value), bound_decl=stmt.node_id)
        if not stmt.mutable and self._slice_length(stmt.value) is not None:
            self.now.slice_lengths[stmt.node_id] = stmt.value
        return info

    def _check_tuple_let(self, stmt, scopes):
        rhs = stmt.value
        if isinstance(rhs, Call) and rhs.name == "split_at" and not self._is_function("split_at"):
            return self._check_split_at(stmt, scopes)
        rhs_t = self.check_expr(rhs, scopes)
        elem_types = split_tuple_types(rhs_t)
        if elem_types is None:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"several names take a tuple apart, and this is {rhs_t}", stmt,
                       suggested_fix=None)
        if len(stmt.names) != len(elem_types):
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"the tuple has {len(elem_types)} parts, and here are {len(stmt.names)} names", stmt)
        record = self._borrow_record(rhs) if is_borrow_type(rhs_t) else None
        seen_t: set[str] = set()
        decls: list[tuple[int | None, str, str]] = []
        for nm, et in zip(stmt.names, elem_types):
            if nm == "_":
                decls.append((None, "_", et))
                continue
            if nm in seen_t:
                self.error(ErrorCode.E217_DUPLICATE_DEFINITION, f"'{nm}' stands twice", stmt)
            seen_t.add(nm)
            self._bad_redeclare(nm, scopes, stmt)
            did = self._decl_id(stmt, nm)
            # A view unpacked from a tuple is read-only: the tuple does not
            # record whether its source allowed mutation.
            mut = stmt.mutable and not is_borrow_type(et)
            scopes.define(nm, VarInfo(did, et, mutable=mut, is_param=False, name=nm))
            self.tf.decl_types[did] = et
            self.now.mutable[did] = mut
            if is_borrow_type(et):
                self.tf.alias_info[did] = dict(record, readonly=True, bound_decl=did)
            decls.append((did, nm, et))
        self.tf.tuple_lets[stmt.node_id] = {
            "kind": "tuple_unpack", "elem_types": elem_types, "decls": decls,
        }

    def _is_map_item(self, target, scopes) -> str | None:
        """The type of m, if `target` is m[k]."""
        typ = self.check_expr(target.obj, scopes) if isinstance(target, Index) else None
        if is_map(typ):  # a loop may have named it already
            self.check_expr(target, scopes)
            return None if self._stands_there(target) else typ
        return typ if typ == "HashMap[?,?]" else None

    def _key_first(self, stmt, scopes) -> bool:
        """`m[key()] = v`, `rows[next()][-1] = v`: what is made for the place gets a name."""
        part = stmt.target
        while isinstance(part, (Field, TupleIndex, Index)):
            if isinstance(part, Index) and (counts_back(part.index) and has_call(part.obj) or is_map(self.check_expr(part.obj, scopes))):
                self.check_expr(stmt.target, scopes)
                block = self.now.places.get(self._final(stmt.target).node_id)
                if block is None:
                    return False
                again = replace(stmt, target=block.then_expr, node_id=self._new(stmt, Lit, value=0).node_id)
                self._become(stmt, self._scope(stmt, (*block.then_stmts, again)), scopes, None)
                return True
            part = part.obj
        return False

    def _behind_pointer(self, stmt, scopes) -> bool:
        """`p[1].x = v`, where p came from C: the values that lie there get a name, and then it is a list like any other."""
        first = next((x for x in steps(stmt.target) if isinstance(x, Index) and is_ptr(self.check_expr(x.obj, scopes))), None)
        if first is None:
            return False
        pointer = self.check_expr(first.obj, scopes)
        if is_a(pointer, "CPtr"):
            self.error(ErrorCode.E213_READONLY_MUTATION, f"C gives '{render(first.obj)}' only to be read: it is a {pointer}", first)
        name, let = self._bind(stmt, "items", self._all_behind(first.obj))
        item = self._new(first, Index, obj=self._var(first, name), index=first.index)
        target = replaced(stmt.target, lambda x: item if getattr(x, "node_id", None) == first.node_id else x)
        self._become(stmt, self._scope(stmt, (let, replace(stmt, target=target, node_id=self._new(stmt, Lit, value=0).node_id))), scopes, None)
        return True

    def _check_assign(self, stmt, scopes):
        if self._behind_pointer(stmt, scopes) or self._key_first(stmt, scopes):
            return
        table = self._is_map_item(stmt.target, scopes)
        if table:
            return self._become(stmt, self._set_map_item(stmt, stmt.target), scopes, None)
        lets = []
        if not isinstance(stmt.value, Lit):  # what stands further left is computed first, here as everywhere
            place = self._fixed(stmt.target, lets, (stmt.value,))
        if lets:
            return self._become(stmt, self._scope(stmt, (*lets, self._new(stmt, AssignStmt, target=place, value=stmt.value))), scopes, None)
        ttype = self.check_lvalue(stmt.target, scopes)
        val_t = self.check_expr(stmt.value, scopes, expected=ttype if "?" not in ttype or is_none_value(stmt.value, scopes) else None)
        if val_t != ttype:
            self._learn(stmt.target, val_t)
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"this is {ttype}, and the value is {val_t}", stmt, suggested_fix=self._where_it_starts(stmt.target, val_t))

    def _check_compound_assign(self, stmt, scopes):
        if self._behind_pointer(stmt, scopes) or self._key_first(stmt, scopes):
            return
        if isinstance(stmt.target, Index) and self.check_expr(stmt.target.obj, scopes) == "HashMap[?,?]":
            self._know_map(stmt.target.obj, (stmt.target.index, stmt.value), scopes)
        ttype = self.check_lvalue(stmt.target, scopes)
        if stmt.op in ("+", "-"):
            self._start_entry(stmt.target, ttype)
        if ttype == "String" and stmt.op == "+":
            value = stmt.value
            root = self._place_root(stmt.target, scopes)
            if root in self._roots_in_expr(value, scopes):
                value = self._new(stmt, Call, name="__fmt", args=(value,))  # s += s copies s first
            elif isinstance(value, Call) and value.name == "__fmt" and all(isinstance(x, PLAIN) for x in walk((value.args, stmt.target))) \
                    and not any(isinstance(x, Var) and is_borrow_type(self.check_expr(x, scopes)) for x in walk(value.args)):
                # nothing leaves halfway, and no part looks at the text itself: each goes straight to its end
                return self._become(stmt, self._scope(stmt, self._pushes(stmt, value.args, lambda: self._again(stmt.target), scopes)), scopes, None)
            push = self._new(stmt, MethodCall, obj=stmt.target, name="push_str", args=(value,))
            if self.check_expr(stmt.value, scopes) == "u8":
                return self._become(stmt, self._do(stmt, stmt.target, "push_byte", stmt.value), scopes, None)
            if self.check_expr(stmt.value, scopes) not in ("Str", "String"):
                self.error(ErrorCode.E204_TYPE_MISMATCH, "only text can be added to a String", stmt.value,
                           suggested_fix='write f"{' + render(stmt.value) + '}"')
            self.check_expr(push, scopes)
            self.now.rewrites[stmt.node_id] = [self._new(stmt, ExprStmt, expr=push)]
            return
        if stmt.op == "+" and vec_elem(ttype):
            return self._become(stmt, self._do(stmt, stmt.target, "extend", stmt.value), scopes, None)
        val_t = self.check_expr(stmt.value, scopes, expected=ttype if ttype != "?" else None)
        if ttype == "?" and val_t not in NUM_TYPES:  # the total of `_summed`
            self.error(ErrorCode.E206_BAD_OPERAND, f"sum() adds numbers, and here it gets {readable(val_t)}", stmt,
                       suggested_fix="write '.join(\"\")' to put texts together" if val_t in TEXT else None)
        self._learn(stmt.target, val_t)
        if val_t != ttype and val_t in NUM_TYPES and (fix := self._where_it_starts(stmt.target, val_t)):
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"this is {ttype}, and the value is {val_t}", stmt, suggested_fix=fix)
        rt = self._binary_result(stmt.op, ttype, val_t, stmt)
        if rt != ttype:
            self.error(ErrorCode.E204_TYPE_MISMATCH, "the result has another type than the variable", stmt)

    def _check_for(self, stmt, scopes, return_type):
        plain = self._core_loop(stmt, scopes)
        if plain is not None:
            return self._become(stmt, plain, scopes, return_type)
        iterable = stmt.iterable
        if isinstance(iterable, RangeExpr):
            self._bad_redeclare(stmt.var, scopes, stmt)
            elem_t = self.check_range(iterable, scopes)
            self.tf.loop_var_types[stmt.node_id] = elem_t
            self.tf.decl_types[stmt.node_id] = elem_t
            self.now.mutable[stmt.node_id] = False
            fact = self._range_loop_fact(stmt, iterable, scopes)
            if fact is not None:
                self.now.loop_facts.append(fact)
            scopes.push()
            scopes.define(stmt.var, VarInfo(stmt.node_id, elem_t, mutable=False,
                                            is_param=False, mode="loop", name=stmt.var))
            self.now.loop_labels.append(stmt.label)
            try:
                self.check_block(stmt.body, scopes, return_type)
            finally:
                self.now.loop_labels.pop()
                scopes.pop()
                if fact is not None:
                    self.now.loop_facts.pop()
            return
        it_t = self.check_expr(iterable, scopes)
        table = stmt.node_id in self.now.walks
        elem = stored_key(args_of(it_t)[0]) if table else list_elem(it_t)
        if elem is None:
            self.error(ErrorCode.E206_BAD_OPERAND,
                       "'for' goes over a range, a list, a text, a map or a set", iterable,
                       suggested_fix="write 'for i in 0..n' or 'for x in items'")
        if table or self._parts_of_text(stmt, scopes):
            pass  # each part is looked at where it stands
        elif own_elem(it_t) is not None:
            iterable = self._name_iterable(stmt, it_t, scopes)
        self._bad_redeclare(stmt.var, scopes, stmt)
        self.tf.loop_var_types[stmt.node_id] = elem
        self.tf.decl_types[stmt.node_id] = elem
        self.now.mutable[stmt.node_id] = False
        scopes.push()
        scopes.define(stmt.var, VarInfo(stmt.node_id, elem, mutable=False,
                                        is_param=False, mode="loop", name=stmt.var))
        self.now.loop_labels.append(stmt.label)
        try:
            self.check_block(stmt.body, scopes, return_type)
        finally:
            self.now.loop_labels.pop()
            scopes.pop()

    def _check_while(self, stmt, scopes, return_type):
        t = self.check_expr(stmt.test, scopes, expected="bool")
        if t != "bool":
            self.error(ErrorCode.E207_NON_BOOL_CONDITION, f"'while' needs a bool, got {t}", stmt.test,
                       suggested_fix=hints.condition(t, kind_of(t), render(stmt.test)))
        self.now.loop_labels.append(stmt.label)
        try:
            self.check_block(stmt.body, scopes, return_type)
        finally:
            self.now.loop_labels.pop()

    def _check_if(self, stmt, scopes, return_type):
        t = self.check_expr(stmt.test, scopes, expected="bool")
        if t != "bool":
            self.error(ErrorCode.E207_NON_BOOL_CONDITION, f"'if' needs a bool, got {t}", stmt.test,
                       suggested_fix=hints.condition(t, kind_of(t), render(stmt.test)))
        def eq_pairs(c):
            if isinstance(c, BoolOp) and c.op == "and":
                return [*eq_pairs(c.left), *eq_pairs(c.right)]
            if isinstance(c, Compare) and c.op == "==":
                pair = (self._slice_length(c.left), self._slice_length(c.right))
                return [pair] if None not in pair else []
            return []
        pairs = eq_pairs(stmt.test)
        self.now.equal_lengths.extend(pairs)
        try:
            self.check_block(stmt.then_body, scopes, return_type)
        finally:
            if pairs:
                del self.now.equal_lengths[-len(pairs):]
        if stmt.else_body is not None:
            self.check_block(stmt.else_body, scopes, return_type)

    def _ok(self, at):
        return self._new(at, Call, name="Ok", args=(self._number(at, 0),))

    def _check_return(self, stmt, scopes, return_type):
        self._check_exit("return", stmt)
        in_block_expr = self.now.blocks > 0
        eff_ret = self.now.return_type if in_block_expr else return_type
        nothing = self.current_fn.no_value and not in_block_expr
        if stmt.value is None and nothing:
            return self._become(stmt, replace(stmt, value=self._ok(stmt), node_id=self._new(stmt, Lit, value=0).node_id),
                                scopes, return_type)
        if stmt.value is None:
            if in_block_expr and eff_ret is None:
                self.now.return_type = "void"
                return
            if eff_ret is not None and eff_ret != "void":
                self.error(ErrorCode.E211_RETURN_TYPE,
                           f"the function gives {eff_ret}, and this 'return' has no value", stmt)
            return
        if isinstance(stmt.value, ClosureExpr):
            self.error(ErrorCode.E231_VIEW_RETURNED,
                       "a closure ends with the function that made it, so it cannot be returned", stmt.value,
                       suggested_fix="return a struct that holds the values it uses, with a method that does the work")
        if in_block_expr and eff_ret is None:
            t = self.check_expr(stmt.value, scopes)
            if t == "void":
                self.error(ErrorCode.E211_RETURN_TYPE, "this gives no value", stmt)
            self.now.return_type = t
            return
        if eff_ret is None or eff_ret == "void":
            self.error(ErrorCode.E211_RETURN_TYPE, "cannot return a value without a return type", stmt,
                       suggested_fix=f"write '-> {self.check_expr(stmt.value, scopes, 'expr')}' before the '{{' of the function")
        t = self.check_expr(stmt.value, scopes, expected=eff_ret)
        if t == "void" and nothing:  # the last line of a function that only says Ok or Err
            return self._become(stmt, self._scope(stmt, (
                self._new(stmt, ExprStmt, expr=stmt.value), self._new(stmt, ReturnStmt, value=self._ok(stmt)))), scopes, return_type)
        if t != eff_ret:
            self.error(ErrorCode.E211_RETURN_TYPE, f"the function gives {eff_ret}, and this is {t}", stmt)

    def _slice_length(self, e):
        if isinstance(e, Field) and e.name == "len" and isinstance(e.obj, Var):
            if is_a(self.tf.expr_types.get(e.obj.node_id, ""), "Slice", "Array"):
                return self.tf.resolved.get(e.obj.node_id)
        return None

    def _range_loop_fact(self, stmt: ForStmt, rng: RangeExpr, scopes):
        if rng.inclusive or self.tf.expr_types.get(rng.node_id) != "range<usize>":
            return None
        start = rng.start
        if not (isinstance(start, Lit) and isinstance(start.value, int)
                and not isinstance(start.value, bool) and start.value >= 0):
            return None
        end = rng.end
        if isinstance(end, Var):
            # Only an immutable length of a non-rebindable Slice survives here.
            # A Vec may have changed length since the snapshot.
            snapshot = self.now.slice_lengths.get(self.tf.resolved.get(end.node_id))
            if snapshot is not None:
                decl = self._slice_length(snapshot)
                return (stmt.node_id, decl)
        if isinstance(end, Field) and end.name == "len":
            obj = end.obj
            if isinstance(obj, Var):
                sinfo = scopes.lookup(obj.name)
                if sinfo is not None and list_elem(sinfo.type) is not None:
                    self.tf.resolved[obj.node_id] = sinfo.decl_id
                    return (stmt.node_id, sinfo.decl_id)
        return None

    def check_lvalue(self, target, scopes) -> str:
        typ = self._written_type(target, scopes)
        if is_borrow_type(typ):  # nothing says how long the new value lives
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE,
                       f"'{render(target)}' only looks at a value, so it cannot be set to look at another", target,
                       suggested_fix="use a new 'let', or keep a String or a list of its own")
        return typ

    def _written_type(self, target, scopes) -> str:
        of = owner(target)
        if isinstance(of, Var) and scopes.lookup(of.name) is None and (
                self.constants.built(self.current_module, of) or self.constants.lookup(self.current_module, of)):
            self.error(ErrorCode.E213_READONLY_MUTATION, f"'{of.name}' is a constant and cannot change", target,
                       suggested_fix=f"use a variable: 'var {of.name.lower()} = {of.name}'")
        if isinstance(target, Var):
            info = scopes.lookup(target.name)
            if info is None:
                self.error(ErrorCode.E205_UNDEFINED_NAME, f"there is no '{target.name}' here", target,
                           suggested_fix=self._known_variable(target.name, scopes)
                           or f"declare it first: 'var {target.name} = ...'")
            if not info.mutable and not is_borrow_type(info.type):
                self.error(ErrorCode.E213_READONLY_MUTATION,
                           f"'{target.name}' cannot be changed", target,
                           suggested_fix=f"declare it with 'mut {target.name}: {info.type}'" if info.is_param
                           else f"declare it with 'var {target.name} = ...'")
            self.tf.resolved[target.node_id] = info.decl_id
            self.tf.expr_types[target.node_id] = info.type
            return info.type
        if isinstance(target, (Index, Field, TupleIndex)):
            t = self.check_expr(target, scopes)
            self._no_text(target)
            root = self._place_root(target, scopes)
            if root is None:
                self.error(ErrorCode.E202_NOT_A_PLACE, "this cannot be given a value", target)
            decl, name = root
            if not self.now.mutable.get(decl, False):
                self.error(ErrorCode.E213_READONLY_MUTATION,
                           f"'{name}' cannot be changed here", target,
                           suggested_fix=f"write 'for mut {name} in ...' to change the elements themselves"
                           if (scopes.lookup(name) or self).__dict__.get("mode") == "loop" else self._how_to_change(name))
            return t
        self.error(ErrorCode.E202_NOT_A_PLACE, "unsupported assignment target", target)

    def _no_text(self, target):
        """The bytes of a text are UTF-8 together, so none of them is changed alone."""
        for x in steps(target, lambda call: True):
            if isinstance(x, Index) and self._final_type(x.obj) in ("Str", "String") or isinstance(x, MethodCall) and x.name == "as_bytes":
                self.error(ErrorCode.E213_READONLY_MUTATION, "a text is changed as a whole, not one byte of it", target,
                           suggested_fix="use 'replace', or change a list of bytes and call its 'decode()'")

    def _no_range(self, rng, side, typ):
        text = render(side)
        self.error(ErrorCode.E204_TYPE_MISMATCH, f"a range goes between whole numbers, and '{text}' is {readable(typ)}", side,
                   suggested_fix=f"write '{text if isinstance(side, (Var, MethodCall, Field, Call)) else f'({text})'} as int' to leave out what stands behind the point"
                   if typ in FLOAT_TYPES else None)

    def check_range(self, rng: RangeExpr, scopes, expected=None) -> str:
        if is_int_lit(rng.start) and not is_numeric_lit(rng.end):
            end_t = self.check_expr(rng.end, scopes)
            if end_t not in INT_TYPES:
                self._no_range(rng, rng.end, end_t)
            start_t = self.check_expr(rng.start, scopes, expected=end_t)
        elif is_int_lit(rng.end) and not is_numeric_lit(rng.start):
            start_t = self.check_expr(rng.start, scopes)
            if start_t not in INT_TYPES:
                self._no_range(rng, rng.start, start_t)
            end_t = self.check_expr(rng.end, scopes, expected=start_t)
        else:
            start_t = self.check_expr(rng.start, scopes, expected=expected)
            if start_t not in INT_TYPES:
                self._no_range(rng, rng.start, start_t)
            end_t = self.check_expr(rng.end, scopes, expected=start_t)
        start_t, end_t = self._unify(rng.start, start_t, rng.end, end_t, scopes)
        if start_t != end_t:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"a range goes between two numbers of one type, got {start_t} and {end_t}", rng)
        self.tf.expr_types[rng.node_id] = f"range<{start_t}>"
        return start_t
