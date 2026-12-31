"""Statements, the end of values, threads."""
from __future__ import annotations


from core.layout import INT_TYPES, PRIMITIVES
from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, ClosureExpr, Compare, CompoundAssignStmt, ContinueStmt, DeferStmt, ExprStmt, Field, ForStmt, IfStmt,
    Implies, Index, LetStmt, Lit, LockStmt, MethodCall, ParallelForStmt, ParallelScopeStmt, RangeExpr, ReturnStmt, TupleLetStmt,
    Unary, UnsafeStmt, Var, WhileStmt, operands, render, walk,
)
from core.types import is_a, list_elem, made, slice_elem, vec_elem
from sema import is_unsigned
from sema.owners.places import has_index

from .base import U64_MAX, VarLoc
from .clear import conditions

def _always_there(place, test) -> bool:
    """May what lies here be written back when the answer to `test` is no? A variable, or an element that the test has just read: `if x > a[i] { a[i] = x }`.
    Nobody else can be writing it, for then the test could not read it."""
    return isinstance(place, Var) or isinstance(place, Index) and isinstance(test, Compare) and render(place) in (render(test.left), render(test.right))


def _computes_freely(e, types, checked) -> bool:
    """The value can be computed even when the branch is not taken: it neither stops nor changes anything."""
    if isinstance(e, (Lit, Var)):
        return True
    if isinstance(e, Field):
        return isinstance(e.obj, Var)
    if isinstance(e, Unary):
        stops = e.op == "-"
    elif isinstance(e, Binary):
        stops = e.op in ("+", "-", "*")
        if not stops and e.op not in ("+%", "-%", "*%", "&", "|", "^"):
            return False
    elif isinstance(e, MethodCall):
        stops = e.name == "abs"
        if not stops and e.name not in ("is_finite", "popcnt", "ctz", "clz"):
            return False
    elif isinstance(e, (Compare, BoolOp, Implies)):
        stops = False
    else:
        return False
    if stops and checked and types.get(e.node_id) in INT_TYPES:
        return False
    return all(_computes_freely(x, types, checked) for x in operands(e))


class StatementsMixin:

    def _drop_slot_ptr(self, slot: str, typ: str):
        from .glue import glue
        if self.owns(typ):
            self.emit(f"call void {glue(self, typ)}(ptr {slot})")

    def _drop_owned_var(self, decl: int | str, typ: str):
        self._drop_slot_ptr(decl if isinstance(decl, str) else self.vars[decl].name, typ)

    def _emit_scope_exit_from(self, start_index: int):
        for si in range(len(self.drop_scopes) - 1, start_index - 1, -1):
            if si < len(self.defer_scopes):
                for dbody in reversed(list(self.defer_scopes[si])):
                    self.gen_block(dbody)
            self._end_variables(si)

    def _end_variables(self, scope: int):
        if self.lends and any(not typ.startswith("#") for _, typ in self.drop_scopes[scope]):
            self.lists_come_home()
        for decl, typ in reversed(self.drop_scopes[scope]):
            if typ == "#free":
                self.emit(f"call void @kaelort_free(ptr {decl})")
            elif typ == "#card":
                self.emit("call void @kaelort_gpu_stay(i32 -1)")
            elif typ == "#unlock":
                self.emit(f"call void @mutex_unlock(i64 {decl})")
            else:
                self._drop_owned_var(decl, typ)

    def _register_drop(self, decl: int, typ: str):
        if self.owns(typ):
            self.drop_scopes[-1].append((decl, typ))

    def _lower_tuple_let(self, s: TupleLetStmt):
        tl = self.tf.tuple_lets.get(s.node_id)
        if tl is None:
            self.fail("missing tuple binding metadata", s)
        if tl.get("kind") == "tuple_unpack":
            rhs_t = self.tf.expr_types[s.value.node_id]
            tup_v = self.lower_expr(s.value)
            for idx_t, (did, _nm, et) in enumerate(tl["decls"]):
                ev = self.part(rhs_t, tup_v, idx_t, et)
                if did is None:
                    if self.owns(et):
                        dslot = f"%v_disc_{s.node_id}_{idx_t}"
                        self.put(et, ev, dslot)
                        self._drop_slot_ptr(dslot, et)
                else:
                    self.put(et, ev, f"%v_{did}")
                    self.vars[did] = VarLoc("slot", et, f"%v_{did}")
                    self._register_drop(did, et)
            return
        base_expr, mid_expr = s.value.args
        bp, bl = self.list_parts(base_expr)
        mid = self.lower_expr(mid_expr)
        ok = self.let(f"icmp ule i64 {mid}, {bl}")
        self.guard_ok_if(ok)
        elem = tl.get("elem")
        rp = self.item(elem, bp, mid)
        rl = self.let(f"sub i64 {bl}, {mid}", "rlen")
        ld = tl["left_decl"]; rd = tl["right_decl"]
        self.emit(f"store ptr {bp}, ptr %sp_{ld}, align 8")
        self.emit(f"store i64 {mid}, ptr %sl_{ld}, align 8")
        self.emit(f"store ptr {rp}, ptr %sp_{rd}, align 8")
        self.emit(f"store i64 {rl}, ptr %sl_{rd}, align 8")
        self.vars[ld] = VarLoc("slice_slot", made("Slice", elem))
        self.vars[rd] = VarLoc("slice_slot", made("Slice", elem))

    # ---- statements ----
    def gen_block(self, stmts: tuple):
        self.drop_scopes.append([])
        self.defer_scopes.append([])
        for s in stmts:
            if self.runs(s):
                self.gen_stmt(s)
        if not self.terminated:
            self._emit_scope_exit_from(len(self.drop_scopes) - 1)
        self.drop_scopes.pop()
        self.defer_scopes.pop()

    def lists_stay(self):
        """From here to the end of this block lists may stay on the graphics card."""
        self.emit("call void @kaelort_gpu_stay(i32 1)")
        self.drop_scopes[-1].append(("", "#card"))

    def lists_come_home(self):
        self.emit("call void @kaelort_gpu_home()")

    def gen_stmt(self, s):
        """One statement; around it, what codegen/stay.py wants."""
        card = self.result.card
        if card is None:
            return self._gen_stmt(s)
        stay, before = card.stay, self.lends
        opens = not before and isinstance(s, (ForStmt, WhileStmt)) and stay.work(self.tf, s) and stay.simple(self.tf, (s,)) and stay.worth_it(self.tf, (s,))
        if opens:
            self.drop_scopes.append([])
            self.defer_scopes.append([])
            self.lists_stay()
            self.lends = True
        works, quiet = self.lends and stay.work(self.tf, s), not self.lends or stay.quiet(self.tf, s)
        if not quiet:
            self.lists_come_home()
            self.lends = bool(works)
        self._gen_stmt(s)
        self.lends = before or bool(opens)
        if works and not quiet and not isinstance(s, (ForStmt, WhileStmt, IfStmt)) and not self.terminated:
            self.lists_come_home()  # what was made for this call alone ends now
        if opens:
            if not self.terminated:
                self._end_variables(len(self.drop_scopes) - 1)
            self.drop_scopes.pop()
            self.defer_scopes.pop()
            self.lends = before

    def _gen_stmt(self, s):
        self._cur_node = s
        if isinstance(s, UnsafeStmt):
            self.gen_block(s.body)
            return
        if isinstance(s, LockStmt):
            from codegen.library import read
            h = read(self, s.mutex)
            self.emit(f"call void @mutex_lock(i64 {h}, {self.place_of(s)})")
            p = self.let(f"inttoptr i64 {h} to ptr")
            self.vars[s.node_id] = VarLoc("ref", self.tf.decl_types[s.node_id], p)
            self.drop_scopes.append([(h, "#unlock")])
            self.defer_scopes.append([])
            self.gen_block(s.body)
            if not self.terminated:
                self._emit_scope_exit_from(len(self.drop_scopes)-1)
            self.defer_scopes.pop()
            self.drop_scopes.pop()
            return
        if isinstance(s, LetStmt):
            typ = self.tf.decl_types[s.node_id]
            if slice_elem(typ) is not None:
                ptr, ln = self.lower_slice_value(s.value)
                self.emit(f"store ptr {ptr}, ptr %sp_{s.node_id}, align 8")
                self.emit(f"store i64 {ln}, ptr %sl_{s.node_id}, align 8")
                self.vars[s.node_id] = VarLoc("slice_slot", typ)
            elif s.lent and self.owns(typ):
                self.vars[s.node_id] = VarLoc("val", typ, self.lower_expr(s.value))
            else:
                self.put(typ, self.lower_expr(s.value), f"%v_{s.node_id}")
                self.vars[s.node_id] = VarLoc("slot", typ, f"%v_{s.node_id}")
                self._register_drop(s.node_id, typ)
            self.after_change(s)
            return
        if isinstance(s, TupleLetStmt):
            self._lower_tuple_let(s)
            return
        if isinstance(s, AssignStmt):
            val = self.lower_expr(s.value)
            with self.held(val, self.tf.expr_types.get(s.value.node_id, ""), s.target):
                ptr = self.address(s.target)
            typ = self.tf.expr_types[s.target.node_id]
            self._drop_slot_ptr(ptr, typ)
            self.change(s, typ, val, ptr)
            return
        if isinstance(s, CompoundAssignStmt):
            ptr, typ = self.address(s.target), self.tf.expr_types[s.target.node_id]
            cur, op = self.get(typ, ptr), s.op
            if self.clear is not None and s.target.node_id in self.clear.small:
                self.measure(s.target, cur)
            if self.clear is not None and self.clear.backwards and has_index(s.target):
                op = "-" if op == "+" else "+"
            self.change(s, typ, self.emit_binary(op, cur, self.lower_expr(s.value), typ, s), ptr)
            return
        if isinstance(s, ExprStmt):
            value = self.lower_expr(s.expr)
            typ = self.tf.expr_types.get(s.expr.node_id, "")
            if self.owns(typ):
                self.put(typ, value, f"%v_{s.node_id}")
                self._drop_slot_ptr(f"%v_{s.node_id}", typ)
            self.after_change(s)
            return
        if isinstance(s, DeferStmt):
            self.defer_scopes[-1].append(s.body)
            return
        if isinstance(s, ReturnStmt):
            if self.block_return_stack:
                be = self.block_return_stack[-1]
                if be["slot"] is not None and s.value is not None:
                    v = self.lower_expr(s.value)
                    if not self.terminated:
                        self.put(be['type'], v, be['slot'])
                if not self.terminated:
                    self._emit_scope_exit_from(be["scope_depth"])
                    self.terminate(f"br label %{be['exit_label']}")
                return
            self.leave(None if self.fn.return_type is None else self.lower_expr(s.value))
            return
        if isinstance(s, BreakStmt):
            if not self.loop_stack:
                self.fail("'break' outside loop", s)
            entry = self.loop_stack[-1]
            lbl = s.label
            if lbl is not None:
                entry = next((x for x in reversed(self.loop_stack) if x.get("label") == lbl), entry)
            self._emit_scope_exit_from(entry.get("scope_depth", 0))
            self.terminate(f"br label %{entry['break']}")
            return
        if isinstance(s, ContinueStmt):
            if not self.loop_stack:
                self.fail("'continue' outside loop", s)
            entry = self.loop_stack[-1]
            lbl = s.label
            if lbl is not None:
                entry = next((x for x in reversed(self.loop_stack) if x.get("label") == lbl), entry)
            self._emit_scope_exit_from(entry.get("scope_depth", 0))
            self.terminate(f"br label %{entry['continue']}")
            return
        if isinstance(s, IfStmt):
            self.gen_if(s)
            return
        if isinstance(s, ForStmt):
            self.gen_for(s)
            return
        if isinstance(s, ParallelForStmt):
            self.gen_parallel_for(s)
            return
        if isinstance(s, ParallelScopeStmt):
            self.gen_parallel_scope(s)
            return
        if isinstance(s, WhileStmt):
            self.gen_while(s)
            return
        self.fail(f"unsupported statement {type(s).__name__}", s)

    def change(self, s, typ, value, ptr):
        """What the statement `s` writes lies there now. Every way to write a place goes through here."""
        self.put(typ, value, ptr)
        self.after_change(s, value)

    def _sets(self, body):
        """(the variable, what it becomes) if all that `body` does is to set one number."""
        if len(body) != 1 or not isinstance(body[0], (AssignStmt, CompoundAssignStmt)) or not isinstance(body[0].target, Var) or body[0].node_id in self.tf.never_runs:
            return None
        s = body[0]
        if isinstance(s, CompoundAssignStmt) and (self.sure_of(s) or self.clear is not None and s.node_id in self.clear.flags):
            return None
        return self.tf.resolved[s.target.node_id], s.value if isinstance(s, AssignStmt) else (s.op, s.target, s.value)

    def gen_if(self, s: IfStmt):
        # Pattern: if cond { var = rhs }  -> select / maxnum
        if s.else_body is None and len(s.then_body) == 1 and isinstance(s.then_body[0], AssignStmt) and _always_there(s.then_body[0].target, s.test):
            assign = s.then_body[0]
            tgt = assign.target
            tgt_typ = self.tf.expr_types.get(tgt.node_id)
            if (tgt_typ is not None and slice_elem(tgt_typ) is None and not self.owns(tgt_typ)
                    and tgt_typ not in self.structs and tgt_typ not in self.enums and not self.in_memory(tgt_typ)):
                typ, ty = tgt_typ, self.ll_type(tgt_typ)
                cmp_node = s.test
                if (typ == "f64" and isinstance(cmp_node, Compare)
                        and cmp_node.node_id in self.tf.finite_compare_nodes
                        and cmp_node.node_id in self.tf.nsz_compare_nodes
                        and isinstance(assign.value, Var)
                        and isinstance(cmp_node.left, Var) and isinstance(cmp_node.right, Var)):
                    rhs_decl = self.tf.resolved.get(assign.value.node_id)
                    target_decl = self.tf.resolved.get(tgt.node_id)
                    left_decl = self.tf.resolved.get(cmp_node.left.node_id)
                    right_decl = self.tf.resolved.get(cmp_node.right.node_id)
                    is_max_pattern = (
                        (cmp_node.op == ">" and left_decl == rhs_decl and right_decl == target_decl) or
                        (cmp_node.op == "<" and left_decl == target_decl and right_decl == rhs_decl))
                    if is_max_pattern and self.tf.expr_types.get(cmp_node.node_id) == "bool":
                        rhs = self.lower_expr(assign.value)
                        ptr = self.address(tgt)
                        cur = self.get(typ, ptr)
                        # maxnum may return either zero for (-0.0, +0.0), so it needs nsz.
                        flags = "nnan ninf nsz"
                        self.change(assign, typ, self.let(f"call {flags} double @llvm.maxnum.f64(double {cur}, double {rhs})"), ptr)
                        return
                if _computes_freely(assign.value, self.tf.expr_types, self.checked):
                    cond = self.lower_expr(s.test)
                    rhs, ptr = self.lower_expr(assign.value), self.address(tgt)
                    cur = self.get(typ, ptr)
                    self.change(assign, typ, self.let(f"select i1 {cond}, {ty} {rhs}, {ty} {cur}"), ptr)
                    return
        sets = [self._sets(body) if body is not None else None for body in (s.then_body, s.else_body)]
        if sets[0] and (sets[1] or s.else_body is None) and (sets[1] is None or sets[0][0] == sets[1][0]):
            target, typ = s.then_body[0].target, self.tf.expr_types[s.then_body[0].target.node_id]
            ways = [way[1] for way in sets if way]
            if self._both_ways(ways):
                cond, ptr = self.lower_expr(s.test), self.address(target)

                def compute(body):
                    if body is None:
                        return self.get(typ, ptr)
                    a = body[0]
                    if isinstance(a, AssignStmt):
                        return self.lower_expr(a.value)
                    return self.emit_binary(a.op, self.get(typ, ptr), self.lower_expr(a.value), typ, a)
                bodies = s.then_body, s.else_body
                self.change(s.then_body[0], typ, self._choose_one(cond, typ, [*ways, None][:2], [lambda b=b: compute(b) for b in bodies]), ptr)
                return
        cond = self.lower_expr(s.test)
        l_then = self.fresh_label("if_then")
        l_else = self.fresh_label("if_else")
        l_end = self.fresh_label("if_end")
        self.terminate(f"br i1 {cond}, label %{l_then}, label %{l_else}")
        self.start_block(l_then)
        self.gen_block(s.then_body)
        if not self.terminated:
            self.terminate(f"br label %{l_end}")
        self.start_block(l_else)
        if s.else_body is not None:
            self.gen_block(s.else_body)
        if not self.terminated:
            self.terminate(f"br label %{l_end}")
        self.start_block(l_end)

    def gen_for(self, s: ForStmt):
        it, elem_t = s.iterable, self.tf.loop_var_types[s.node_id]
        if isinstance(it, RangeExpr):
            start, end = self.lower_expr(it.start), self.lower_expr(it.end)
            return self.rounds(s, elem_t, start, end, it.inclusive, lambda idx: VarLoc("ssa", elem_t, idx))
        it_t = self.tf.expr_types.get(it.node_id)
        split = self.tf.builtin_calls.get(it.node_id, {}).get("kind") == "lib_split"
        if list_elem(it_t) and not split:
            ptr, ln = self.list_parts(it)
            return self.rounds(s, "usize", "0", ln, False, lambda idx: VarLoc("val", elem_t, self.get(elem_t, self.item(elem_t, ptr, idx))))
        l_latch, l_end = self.fresh_label("for_latch"), self.fresh_label("for_end")

        def run(place):
            self.vars[s.node_id] = place
            self.loop_stack.append({"label": s.label, "break": l_end, "continue": l_latch,
                                    "scope_depth": len(self.drop_scopes)})
            self.gen_block(s.body)
            self.loop_stack.pop()
            self.vars.pop(s.node_id, None)
            if not self.terminated:
                self.terminate(f"br label %{l_latch}")
        if split:  # one part after the other, without a list
            from codegen.library import read, separator
            text, sep = read(self, it.obj), separator(self, read(self, it.args[0]), it)
            parts, l_body = self.fresh_tmp("parts"), self.fresh_label("for_body")
            self.add_entry_alloca(f"{parts} = alloca [9 x i64], align 8")
            self.emit(f"call void @text_parts(i64 {text}, ptr {parts})")
            self.terminate(f"br label %{l_latch}")
            self.start_block(l_latch)
            more = self.let(f"icmp ne i32 {self.let(f'call i32 @text_next_part(ptr {parts}, i64 {sep})')}, 0")
            self.terminate(f"br i1 {more}, label %{l_body}, label %{l_end}")
            self.start_block(l_body)
            run(VarLoc("val", elem_t, self.let(f"ptrtoint ptr {parts} to i64")))
            self.start_block(l_end)
            return
        if is_a(it_t, "HashMap", "HashSet"):
            from codegen.library import read
            table, l_next, l_body = read(self, it), self.fresh_label("for_next"), self.fresh_label("for_body")
            self.ensure_active()
            before, at = self.current_label, self.fresh_tmp("item")
            self.terminate(f"br label %{l_next}")
            self.start_block(l_next)
            last = self.let(f"phi ptr [ null, %{before} ], [ {at}, %{l_latch} ]")
            self.emit(f"{at} = call ptr @table_next(i64 {table}, ptr {last})")
            self.terminate(f"br i1 {self.let(f'icmp eq ptr {at}, null')}, label %{l_end}, label %{l_body}")
            self.start_block(l_body)
            key = self.get(elem_t, at)
            run(VarLoc("val", elem_t, key, it, self.let(f"getelementptr inbounds i8, ptr {at}, i64 8")))
            self.start_block(l_latch)
            self.terminate(f"br label %{l_next}")
            self.start_block(l_end)
            return
        self.fail(f"a loop over {it_t}", it)

    def count(self, typ, start, end, inclusive, body, latch, done):
        """Run `body` for every number of a range; it goes on at the label `latch` and stops at `done`."""
        ity, order = self.ll_type(typ), "u" if is_unsigned(typ) else "s"
        l_cond, l_body = self.fresh_label("for_cond"), self.fresh_label("for_body")
        # Fresh names: a defer body is emitted once per exit.
        idx, nxt, more = (self.fresh_tmp(f"for_{k}_") for k in ("idx", "next", "more"))
        before = self.current_label
        if not inclusive:
            self.terminate(f"br label %{l_cond}")
            self.start_block(l_cond)
            self.emit(f"{idx} = phi {ity} [ {start}, %{before} ], [ {nxt}, %{latch} ]")
            self.emit(f"{more} = icmp {order}lt {ity} {idx}, {end}")
            self.terminate(f"br i1 {more}, label %{l_body}, label %{done}")
            self.start_block(l_body)
            body(idx)
            self.start_block(latch)
            self.emit(f"{nxt} = add {ity} {idx}, 1")
            self.terminate(f"br label %{l_cond}")
        else:  # the last number may be the largest of its type, so it is compared before counting on
            l_step = self.fresh_label("for_step")
            some = self.let(f"icmp {order}le {ity} {start}, {end}")
            self.terminate(f"br i1 {some}, label %{l_body}, label %{done}")
            self.start_block(l_body)
            self.emit(f"{idx} = phi {ity} [ {start}, %{before} ], [ {nxt}, %{l_step} ]")
            body(idx)
            self.start_block(latch)
            self.emit(f"{more} = icmp ne {ity} {idx}, {end}")
            self.terminate(f"br i1 {more}, label %{l_step}, label %{done}")
            self.start_block(l_step)
            self.emit(f"{nxt} = add {ity} {idx}, 1")
            self.terminate(f"br label %{l_body}")
        self.start_block(done)

    def add_entry_alloca(self, instr: str):
        if self.lines and self.lines[0] == "entry:":
            self.lines.insert(1, "  " + instr)
        else:
            self.allocas.append(instr)

    def _unique_tag(self, tag: str) -> str:
        """Worker symbols are per emission: a defer body is lowered once per exit."""
        uses = self.result.symbol_uses
        key = (self.canonical, tag)
        uses[key] = n = uses.get(key, 0) + 1
        return tag if n == 1 else f"{tag}_x{n}"

    def _build_parallel_ctx(self, tag: str, cap_decls: list[int], changed: set[int]):
        """Put the outer variables that a part of the function uses into one struct, for the function that this part becomes.

        Returns the type of the struct, its address, and of each variable (declaration, type, how it is held, first field)."""
        ctx_ty, ctx_ptr = f"%pctx.{self.canonical}_{tag}", self.fresh_tmp("pctx")
        held, fields = [], []
        for d in cap_decls:
            typ = self.tf.decl_types[d]
            how = "slice" if slice_elem(typ) else "ptr" if d in changed or is_a(typ, "Vec") or typ == "Arena" or self.in_memory(typ) else "val"
            held.append((d, typ, how, len(fields)))
            fields += ["ptr", "i64"] if how == "slice" else ["ptr" if how == "ptr" else self.ll_type(typ)]
        fields += ["ptr"] * bool(self.caller)
        self.extra_types.append(f"{ctx_ty} = type {{ {', '.join(fields or ['i8'])} }}")
        self.add_entry_alloca(f"{ctx_ptr} = alloca {ctx_ty}, align 16")
        if self.caller:
            self.store("ptr", self.caller, self._gep_field(ctx_ty, ctx_ptr, len(fields) - 1), 8)
        for d, typ, how, at in held:
            loc, field = self.vars[d], self._gep_field(ctx_ty, ctx_ptr, at)
            if how == "slice":
                start, length = self.slice_parts_of(d)
                self.store("ptr", start, field, 8)
                self.store("i64", length, self._gep_field(ctx_ty, ctx_ptr, at + 1), 8)
            elif how == "ptr":
                self.store("ptr", loc.name, field, 8)
            else:
                self.put(typ, loc.name if loc.kind in ("ssa", "val") else self.get(typ, loc.name), field)
        return ctx_ty, ctx_ptr, held

    def _read_parallel_ctx(self, ctx_ty: str, held):
        """The other side: give the variables their names again."""
        for d, typ, how, at in held:
            field = self._gep_field(ctx_ty, "%ctx", at)
            if how == "slice":
                length = self.load("i64", self._gep_field(ctx_ty, "%ctx", at + 1), 8)
                self.vars[d] = VarLoc("ssa", typ, self._join_slice((self.load("ptr", field, 8), length)))
            elif how == "ptr":
                self.vars[d] = VarLoc("slot", typ, self.load("ptr", field, 8))
            else:
                self.vars[d] = VarLoc("slot", typ, self.scratch(typ, self.get(typ, field)))

    def _outline(self, ctx_ty, field_specs, body):
        """An emitter for `body` (statements or one expression) in its own function."""
        sub = type(self)(self.tf, self.typed, self.config, self.result)
        sub._allocated_bindings = set()
        (sub._collect_stmt_allocas if isinstance(body, (tuple, list)) else sub._collect_expr_allocas)(body)
        sub.lines += ["entry:", *("  " + a for a in sub.allocas)]
        sub.started = True
        sub.drop_scopes, sub.defer_scopes = [[]], [[]]
        sub._read_parallel_ctx(ctx_ty, field_specs)
        if self.caller:
            last = sum(2 if how == "slice" else 1 for _, _, how, _ in field_specs)
            sub.caller = sub.load("ptr", sub._gep_field(ctx_ty, "%ctx", last), 8)
        return sub

    def outlined(self, tag) -> str:
        """The symbol of a function that is made from a part of this one."""
        name = f"__kaelo_{self.canonical}_{tag}"
        self.result.outlined[name] = self.canonical
        return "@" + name

    def outline_compare(self, node_id, body, params):
        """A sort_by closure as `i1 less(ctx, a, b)`; returns (context pointer, symbol)."""
        used, todo = set(), [body]
        while todo:
            e = todo.pop()
            if isinstance(e, Var):
                used.add(self.tf.resolved.get(e.node_id))
            todo.extend(operands(e))
        captured = sorted(d for d in used if d in self.vars)
        by_ref = {d for d in captured if self.vars[d].kind in ("slot", "ref")}
        tag = self._unique_tag(f"less_{node_id}")
        ctx_ty, ctx_ptr, field_specs = self._build_parallel_ctx(tag, captured, by_ref)
        sub = self._outline(ctx_ty, field_specs, body)
        sub.vars.update(params)
        order = sub.lower_expr(body)
        sub.emit(f"%lt = icmp slt i32 {order}, 0")
        sub._emit_scope_exit_from(0)
        sub.terminate("ret i1 %lt")
        name = self.outlined(tag)
        self.extra_types += sub.extra_types
        self.extra_functions += [*sub.extra_functions, "\n".join(
            [f"define internal i1 {name}(ptr %ctx, ptr %a, ptr %b) alwaysinline nounwind {{", *sub.lines, "}"])]
        return ctx_ptr, name

    def _plain_buffer_elem(self, elem: str, seen=()) -> bool:
        if elem in PRIMITIVES:
            return True
        if elem in seen or elem not in self.typed.structs or elem in self.typed.ends:
            return False
        return all(self._plain_buffer_elem(ft, (*seen, elem)) for _, ft in self.typed.structs[elem])

    def _direct_parallel_buffers(self, s: ParallelForStmt, field_specs, written: set[int]):
        """Captured plain Slice/Vec buffers whose backing pointer can be passed directly with noalias/readonly."""
        nodes = list(walk(s.body))
        if any(isinstance(x, UnsafeStmt) for x in nodes):
            return []
        has_nested = any(isinstance(x, (ParallelForStmt, ParallelScopeStmt, ClosureExpr)) for x in nodes)
        safe_vec_vars: set[int] = set()
        for x in nodes:
            if isinstance(x, Index) and isinstance(x.obj, Var):
                safe_vec_vars.add(x.obj.node_id)
            elif isinstance(x, Field) and x.name == "len" and isinstance(x.obj, Var):
                safe_vec_vars.add(x.obj.node_id)
            elif isinstance(x, MethodCall) and x.name in ("__slice", "as_slice", "as_mut_slice") and isinstance(x.obj, Var):
                safe_vec_vars.add(x.obj.node_id)
            elif isinstance(x, ForStmt) and isinstance(x.iterable, Var):
                safe_vec_vars.add(x.iterable.node_id)
        unsafe_decls = {self.tf.resolved.get(x.node_id) for x in nodes if isinstance(x, Var) and x.node_id not in safe_vec_vars}
        direct = []
        for d, typ, how, at in field_specs:
            elem = slice_elem(typ) or vec_elem(typ)
            if elem is None or not self._plain_buffer_elem(elem):
                continue
            if is_a(typ, "Vec"):
                if has_nested or d in unsafe_decls:
                    continue
                direct.append((d, typ, how, at, d in written))
            elif how == "slice":
                direct.append((d, typ, how, at, d in written))
        return direct

    def _parallel_worker_with_buffers(self, sub, s: ParallelForStmt, worker_sym: str, ctx_ty: str, direct) -> list[str]:
        """Unpack invariant Slice/Vec backing pointers into noalias/readonly parameters so LLVM sees disjoint buffers."""
        inner_sym = f"{worker_sym}_in"
        sub._pinned_vecs = {}
        params = ["ptr %ctx", "i64 %lo", "i64 %hi"]
        wrap = [f"define internal void {worker_sym}(ptr %ctx, i64 %lo, i64 %hi) #0 {{", "entry:"]
        call_args = ["ptr %ctx", "i64 %lo", "i64 %hi"]
        for k, (d, typ, how, at, is_written) in enumerate(direct):
            attr = "noalias" if is_written else "readonly"
            p_arg, l_arg = f"%pb_{k}", f"%lb_{k}"
            params += [f"ptr {attr} {p_arg}", f"i64 {l_arg}"]
            if how == "slice":
                wrap += [
                    f"  %gp_{k} = getelementptr inbounds {ctx_ty}, ptr %ctx, i32 0, i32 {at}",
                    f"  %gl_{k} = getelementptr inbounds {ctx_ty}, ptr %ctx, i32 0, i32 {at + 1}",
                    f"  %wp_{k} = load ptr, ptr %gp_{k}, align 8",
                    f"  %wl_{k} = load i64, ptr %gl_{k}, align 8",
                ]
                sub.vars[d] = VarLoc("ssa", typ, sub._join_slice((p_arg, l_arg)))
            else:
                vt = self.ll_type(typ)
                wrap += [
                    f"  %gv_{k} = getelementptr inbounds {ctx_ty}, ptr %ctx, i32 0, i32 {at}",
                    f"  %vp_{k} = load ptr, ptr %gv_{k}, align 8",
                    f"  %gp_{k} = getelementptr inbounds {vt}, ptr %vp_{k}, i32 0, i32 0",
                    f"  %gl_{k} = getelementptr inbounds {vt}, ptr %vp_{k}, i32 0, i32 1",
                    f"  %wp_{k} = load ptr, ptr %gp_{k}, align 8",
                    f"  %wl_{k} = load i64, ptr %gl_{k}, align 8",
                ]
                sub._pinned_vecs[d] = (p_arg, l_arg)
            call_args += [f"ptr %wp_{k}", f"i64 %wl_{k}"]
        wrap += [f"  tail call void {inner_sym}({', '.join(call_args)})", "  ret void", "}"]
        sub.rounds(s, "usize", "%lo", "%hi", False, lambda idx: VarLoc("ssa", "usize", idx))
        sub._emit_scope_exit_from(0)
        sub.terminate("ret void")
        inner = "\n".join([f"define internal void {inner_sym}({', '.join(params)}) #0 {{", *sub.lines, "}"])
        return [inner, "\n".join(wrap)]

    def gen_parallel_for(self, s: ParallelForStmt):
        from . import card
        pinfo = self.tf.parallel_info.get(s.node_id, {})
        cap_decls = list(pinfo.get("captured", []))
        tag = self._unique_tag(f"pfor_{s.node_id}")
        ctx_ty, ctx_ptr, field_specs = self._build_parallel_ctx(tag, cap_decls, set(pinfo.get("changed", ())))

        worker_sym = self.outlined(tag)
        sub = self._outline(ctx_ty, field_specs, s.body)
        direct = self._direct_parallel_buffers(s, field_specs, set(pinfo.get("written", ())))
        if direct:
            bodies = self._parallel_worker_with_buffers(sub, s, worker_sym, ctx_ty, direct)
        else:
            bodies = [self.loop_body(sub, s, worker_sym)]
        self.extra_types.extend(sub.extra_types)
        self.extra_functions.extend(sub.extra_functions)
        self.extra_functions.extend(bodies)
        loop = None
        if self.result.card is not None and card.on_gpu(self.tf):
            loop = card.add_loop(self, s, ctx_ty, field_specs, tag)

        start_v = self.lower_expr(s.iterable.start)
        end_v = self.lower_expr(s.iterable.end)
        stride, offset = pinfo.get("affine_guard", (1, 0))
        if stride > 1 or offset > 0:
            limit = (U64_MAX - offset) // stride
            nonempty = self.let(f"icmp ult i64 {start_v}, {end_v}")
            over = self.let(f"icmp ugt i64 {end_v}, {limit}")
            self.guard_fail_if(self.let(f"and i1 {nonempty}, {over}"), "index out of bounds", s.iterable.end)
        for s_expr in pinfo.get("stride_guards", ()):
            stride_v = self.lower_expr(s_expr)
            nonempty = self.let(f"icmp ult i64 {start_v}, {end_v}")
            s_ty = self.tf.expr_types.get(s_expr.node_id, "usize")
            pos = self.let(f"icmp {'ugt' if is_unsigned(s_ty) else 'sgt'} i64 {stride_v}, 0")
            active = self.let(f"and i1 {nonempty}, {pos}")
            pair = self.let(f"call {{i64, i1}} @llvm.umul.with.overflow.i64(i64 {end_v}, i64 {stride_v})")
            ov = self.let(f"extractvalue {{i64, i1}} {pair}, 1")
            self.guard_fail_if(self.let(f"and i1 {active}, {ov}"), "index out of bounds", s_expr)
        nthreads_v = "-1"
        if s.threads is not None:
            nthreads_v = self.lower_expr(s.threads)
            self.guard_fail_if(self.let(f"icmp eq i64 {nthreads_v}, 0"), "the number of threads is 1 or more", s.threads)
        span = f"i64 {start_v}, i64 {end_v}, i64 {nthreads_v}"
        self.emit(f"call void @kaelort_gpu_for({span}, ptr {worker_sym}, ptr {ctx_ptr}, ptr {loop}, i32 {int(self.lends)})" if loop else
                  f"call void @kaelort_parallel_for({span}, i32 {int(pinfo["together"])}, ptr {worker_sym}, ptr {ctx_ptr})")

    def loop_body(self, sub, s, symbol) -> str:
        """The rounds from %lo to %hi of a `parallel for`, as a function that `sub` writes."""
        sub.rounds(s, "usize", "%lo", "%hi", False, lambda idx: VarLoc("ssa", "usize", idx))
        sub._emit_scope_exit_from(0)
        sub.terminate("ret void")

        return "\n".join([f"define internal void {symbol}(ptr %ctx, i64 %lo, i64 %hi) #0 {{", *sub.lines, "}"])

    def gen_parallel_scope(self, s: ParallelScopeStmt):
        if not s.branches:
            return
        pinfo = self.tf.parallel_info.get(s.node_id, {})
        branches_meta = pinfo.get("branches", [])
        k = len(s.branches)
        fns_arr = self.fresh_tmp("pfns")
        ctxs_arr = self.fresh_tmp("pctxs")
        self.add_entry_alloca(f"{fns_arr} = alloca [{k} x ptr], align 8")
        self.add_entry_alloca(f"{ctxs_arr} = alloca [{k} x ptr], align 8")
        for bi, br in enumerate(s.branches):
            bmeta = branches_meta[bi] if bi < len(branches_meta) else {"captured": [], "changed": []}
            tag = self._unique_tag(f"pscope_{s.node_id}_{bi}")
            ctx_ty, ctx_ptr, field_specs = self._build_parallel_ctx(
                tag, list(bmeta.get("captured", [])), set(bmeta.get("changed", [])))
            worker_sym = self.outlined(tag)
            sub = self._outline(ctx_ty, field_specs, br.body)
            sub.gen_block(br.body)
            if not sub.terminated:
                sub._emit_scope_exit_from(0)
                sub.terminate("ret void")
            worker_lines = [f"define internal void {worker_sym}(ptr %ctx) #0 {{"]
            worker_lines.extend(sub.lines)
            worker_lines.append("}")
            self.extra_types.extend(sub.extra_types)
            self.extra_functions.extend(sub.extra_functions)
            self.extra_functions.append("\n".join(worker_lines))

            fp = self.let(f"getelementptr inbounds [{k} x ptr], ptr {fns_arr}, i32 0, i32 {bi}", "fslot")
            self.emit(f"store ptr {worker_sym}, ptr {fp}, align 8")
            cp = self.let(f"getelementptr inbounds [{k} x ptr], ptr {ctxs_arr}, i32 0, i32 {bi}", "cslot")
            self.emit(f"store ptr {ctx_ptr}, ptr {cp}, align 8")
        self.emit(f"call void @kaelort_run_parallel_tasks(ptr {fns_arr}, ptr {ctxs_arr}, i64 {k}, i32 {int(pinfo["together"])})")

    def gen_while(self, s: WhileStmt):
        def run(done, more):
            l_cond, l_body = self.fresh_label("while_cond"), self.fresh_label("while_body")
            if more is not None:  # the first part of the test is known; clang understands a loop that counts to a number best
                def body(_idx):
                    for test in conditions(s.test)[1:]:
                        l_next = self.fresh_label("while_next")
                        self.terminate(f"br i1 {self.lower_expr(test)}, label %{l_next}, label %{done}")
                        self.start_block(l_next)
                    self.loop_stack.append({"label": s.label, "break": done, "continue": l_cond, "scope_depth": len(self.drop_scopes)})
                    self.gen_block(s.body)
                    self.loop_stack.pop()
                    if not self.terminated:
                        self.terminate(f"br label %{l_cond}")
                return self.count("usize", "0", more, True, body, l_cond, done)
            self.terminate(f"br label %{l_cond}")
            self.start_block(l_cond)
            if self.lends and not self.result.card.stay.quiet(self.tf, s.test):
                self.lists_come_home()
            cond = self.lower_expr(s.test)
            self.terminate(f"br i1 {cond}, label %{l_body}, label %{done}")
            self.start_block(l_body)
            self.loop_stack.append({"label": s.label, "break": done, "continue": l_cond, "scope_depth": len(self.drop_scopes)})
            self.gen_block(s.body)
            self.loop_stack.pop()
            if not self.terminated:
                self.terminate(f"br label %{l_cond}")
            self.start_block(done)

        def span(plan):
            low, high, equal, closer = plan.span
            types = [self.tf.expr_types[x.node_id] for x in (low, high)]
            values = self.lower_expr(low), self.lower_expr(high)
            if types[0] != types[1]:
                values = [self.let(f"{'z' if is_unsigned(t) else 's'}ext {self.int_ll(t)} {x} to i128") for t, x in zip(types, values)]
                types = ["i128"]
            return types[0], *values, equal, closer
        self.ensure_active()
        self.once_or_twice(s, run, self.fresh_label("while_end"), span)
