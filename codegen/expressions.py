"""Expressions."""
from __future__ import annotations

from contextlib import contextmanager


from core.tree import (
    Binary, BoolOp, Call, Cast, Compare, EnumInit, Field, IfExpr, Implies, Index,
    InOutArg, Lit, Match, MethodCall, OldExpr, Quantifier, RangeExpr, StructLit, TupleIndex,
    TupleLit, Unary, Var, walk,
)
from syntax.display import readable
from sema import int_bits, is_unsigned
from sema.common import int_range, is_block_expr
from core.layout import INT_TYPES, SIGNED_INTS
from core.layout import flat_slot_len as _layout_flat_len, in_box, is_pointer
from core.types import args_of, is_a, is_fn_ptr_type, is_ptr, list_elem, split_tuple_types, vec_elem

from .base import EMPTY, U64_MAX, VarLoc, double_literal, float_literal

FLOAT_CMP = {"==": "oeq", "!=": "une", "<": "olt", "<=": "ole", ">": "ogt", ">=": "oge"}
INT_CMP_SIGNED = {"==": "eq", "!=": "ne", "<": "slt", "<=": "sle", ">": "sgt", ">=": "sge"}
INT_CMP_UNSIGNED = {"==": "eq", "!=": "ne", "<": "ult", "<=": "ule", ">": "ugt", ">=": "uge"}

class ExpressionsMixin:
    def address(self, e) -> str:
        """Where the value of `e` lies. A value that lies nowhere yet is put into new memory."""
        while isinstance(e, InOutArg):
            e = e.expr
        if isinstance(e, Var):
            loc = self.vars.get(self.tf.resolved.get(e.node_id))
            if loc is not None and loc.kind in ("slot", "ref"):
                return loc.name
            if loc is not None and loc.kind in ("val", "ssa"):  # a loop looks at an element
                return self.at(loc.typ, loc.name)
        elif isinstance(e, Index):
            return self.lower_index_ptr(e)[0]
        elif isinstance(e, (Field, TupleIndex)):
            whole = self.tf.expr_types[e.obj.node_id]
            i = e.index if isinstance(e, TupleIndex) else self.field_index(whole, e.name)
            return self._gep_field(self.ll_type(whole), self.address(e.obj), i)
        return self.at(self.tf.expr_types[e.node_id], self.lower_expr(e))

    def _vec_parts(self, expr) -> tuple[str, str]:
        if isinstance(expr, Var) and (pinned := getattr(self, "_pinned_vecs", None)) and (d := self.tf.resolved.get(expr.node_id)) in pinned:
            return pinned[d]
        vt, at = self.ll_type(self.tf.expr_types[expr.node_id]), self.address(expr)
        return self.load("ptr", self._gep_field(vt, at, 0), 8), self.load("i64", self._gep_field(vt, at, 1), 8)

    def list_parts(self, e) -> tuple[str, str]:
        """(start, length) of a list of any kind."""
        while isinstance(e, InOutArg):
            e = e.expr
        t = self.tf.expr_types[e.node_id]
        if is_a(t, "Array"):
            return self.address(e), args_of(t)[1]
        return self._vec_parts(e) if is_a(t, "Vec") else self.lower_slice_value(e)

    def _lower_arena_alloc(self, e, binfo: dict) -> tuple[str, str]:
        elem = binfo.get("elem")
        sz, align = self.elem_size_align(elem)
        dp = self.address(e.obj)
        count = self.lower_expr(e.args[0])
        if sz > 1:
            lim = U64_MAX // sz
            ov = self.let(f"icmp ugt i64 {count}, {lim}")
            self.guard_fail_if(ov)
        if sz != 1:
            bytes_ = self.let(f"mul i64 {count}, {sz}")
        else:
            bytes_ = count
        at = "%arena"
        gused = self.let(f"getelementptr inbounds {at}, ptr {dp}, i32 0, i32 1", "gep")
        gcap = self.let(f"getelementptr inbounds {at}, ptr {dp}, i32 0, i32 2", "gep")
        gbase = self.let(f"getelementptr inbounds {at}, ptr {dp}, i32 0, i32 0", "gep")
        used = self.let(f"load i64, ptr {gused}, align 8")
        cap = self.let(f"load i64, ptr {gcap}, align 8")
        base = self.let(f"load ptr, ptr {gbase}, align 8")
        if align > 1:
            tmp = self.let(f"add i64 {used}, {align - 1}")
            ov1 = self.let(f"icmp ult i64 {tmp}, {used}")
            self.guard_fail_if(ov1)
            aligned = self.let(f"and i64 {tmp}, {-(align)}")
        else:
            aligned = used
        end = self.fresh_tmp()
        ov2 = self.fresh_tmp()
        over = self.fresh_tmp()
        self.emit(f"{end} = add i64 {aligned}, {bytes_}")
        self.emit(f"{ov2} = icmp ult i64 {end}, {aligned}")
        self.guard_fail_if(ov2)
        self.emit(f"{over} = icmp ugt i64 {end}, {cap}")
        self.guard_fail_if(over, "arena capacity overflow", e)
        self.emit(f"store i64 {end}, ptr {gused}, align 8")
        p = self.let(f"getelementptr inbounds i8, ptr {base}, i64 {aligned}", "aptr")
        # The elements are zero, also where the arena is used again.
        self.emit(f"call void @llvm.memset.p0.i64(ptr {p}, i8 0, i64 {bytes_}, i1 false)")
        return p, count

    def pointer_null(self, ptr):
        result = self.let(f"icmp eq ptr {ptr}, null")
        return result

    def slice_parts_of(self, decl, node=None) -> tuple[str, str]:
        """(ptr, len) of a slice variable, whether it has two slots or one aggregate."""
        loc = self.vars.get(decl)
        if loc is None:
            self.fail("unbound slice variable", node)
        if loc.kind == "slice_slot":
            return self.load("ptr", f"%sp_{decl}", 8), self.load("i64", f"%sl_{decl}", 8)
        agg = loc.name if loc.kind in ("ssa", "val") else self.load("{ ptr, i64 }", loc.name, 8)
        return self._split_slice(agg)

    def _split_slice(self, agg: str) -> tuple[str, str]:
        p, l = self.fresh_tmp("ptr"), self.fresh_tmp("len")
        self.emit(f"{p} = extractvalue {{ ptr, i64 }} {agg}, 0")
        self.emit(f"{l} = extractvalue {{ ptr, i64 }} {agg}, 1")
        return p, l

    def _join_slice(self, parts) -> str:
        a, b = self.fresh_tmp("slc"), self.fresh_tmp("slc")
        self.emit(f"{a} = insertvalue {{ ptr, i64 }} poison, ptr {parts[0]}, 0")
        self.emit(f"{b} = insertvalue {{ ptr, i64 }} {a}, i64 {parts[1]}, 1")
        return b

    def _constant_list(self, values, elem) -> str:
        """The global that holds a constant list; the same one for every use."""
        key = elem, repr(values)  # 0.0 and -0.0 are equal, and not the same
        if key not in self.result.constant_lists:
            from codegen.library import text_constant

            def cell(x, t):
                if is_a(t, "Array"):
                    item = args_of(t)[0]
                    return "[" + ", ".join(f"{self.ll_type(item)} {cell(y, item)}" for y in x) + "]"
                parts = split_tuple_types(t)
                if parts:
                    return "{ " + ", ".join(f"{self.ll_type(p)} {cell(y, p)}" for y, p in zip(x, parts)) + " }"
                return text_constant(self.result, x) if isinstance(x, str) else ("true" if x else "false") if t == "bool" \
                    else float_literal(x) if t == "f32" else double_literal(x) if t == "f64" else str(x)
            cells = [cell(x, elem) for x in values]
            ll = self.ll_type(elem)
            name = f"@.list{len(self.result.literals)}"
            body = ", ".join(f"{ll} {c}" for c in cells)
            self.result.literals.append(f"{name} = private constant [{len(cells)} x {ll}] [{body}], align {max(8, self.align_of(elem))}")
            self.result.constant_lists[key] = name
        return self.result.constant_lists[key]

    def lower_slice_value(self, e) -> tuple[str, str]:
        while isinstance(e, InOutArg):
            e = e.expr
        if isinstance(e, (IfExpr, Match, TupleIndex)) or type(e).__name__ == "BlockExpr":
            return self._split_slice(self.lower_expr(e))
        const = self.tf.builtin_calls.get(e.node_id, {})
        if const.get("kind") == "constant":
            return self._constant_list(const["value"], self.tf.expr_types[e.node_id][6:-1]), str(len(const["value"]))
        if isinstance(e, Var):
            return self.slice_parts_of(self.tf.resolved[e.node_id], e)
        if isinstance(e, (Call, MethodCall)):
            binfo = self.tf.builtin_calls.get(e.node_id)
            if binfo is not None:
                kind = binfo.get("kind")
                if kind == "lib_cptr_to_slice":
                    ptr, n = (self.lower_expr(a) for a in e.args)
                    some = self._op(f"icmp ne i64 {n}, 0")
                    self.guard_fail_if(self._op(f"and i1 {self.pointer_null(ptr)}, {some}"), "nothing lies behind this pointer: it is None", e)
                    return ptr, n
                if kind == "lib_as_bytes":
                    from codegen.library import read as _lib_read
                    th = _lib_read(self, e.obj)
                    tp = self.let(f"inttoptr i64 {th} to ptr", "tb")
                    ln = self.load("i64", tp, 8)
                    gp = self.let(f"getelementptr inbounds i8, ptr {tp}, i64 16", "tbp")
                    bp = self.load("ptr", gp, 8)
                    return bp, ln
                if kind == "arena_alloc":
                    return self._lower_arena_alloc(e, binfo)
                if kind == "slice_view":
                    if binfo.get("full"):
                        return self.list_parts(e.obj)
                    lo_node, hi_node = e.args
                    bp, bl = self.list_parts(e.obj)
                    lo = self.lower_expr(lo_node)
                    hi = self.lower_expr(hi_node)
                    ok1 = self.let(f"icmp ule i64 {lo}, {hi}")
                    ok2 = self.let(f"icmp ule i64 {hi}, {bl}")
                    ok = self.let(f"and i1 {ok1}, {ok2}")
                    self.guard_ok_if(ok, "slice bounds out of range", e)
                    elem = binfo.get("elem")
                    p = self.let(f"getelementptr inbounds {self.ll_type(elem)}, ptr {bp}, i64 {lo}", "sptr")
                    l = self.let(f"sub i64 {hi}, {lo}", "slen")
                    return p, l
        self.fail("unsupported Slice expression in LLVM codegen", e)

    def lower_index_ptr(self, e: Index) -> tuple[str, str]:
        base_t = self.tf.expr_types[e.obj.node_id]
        if isinstance(e.obj, Field) and e.obj.name == "__held":  # what a box holds
            return self.load("ptr", self.address(e.obj), 8), vec_elem(base_t)
        if is_a(base_t, "HashMap"):
            from codegen.library import map_item
            return map_item(self, e, base_t)
        elem_t = list_elem(base_t)
        ptr, ln = self.list_parts(e.obj)
        idx = self.lower_expr(e.index)
        if self.profile == "debug" or e.node_id not in self.tf.bounds_proven and not self.sure_of(e):
            c = self.let(f"icmp ult i64 {idx}, {ln}")
            self.guard_ok_if(c, "index out of bounds", e)
        p = self.let(f"getelementptr inbounds {self.ll_type(elem_t)}, ptr {ptr}, i64 {idx}", "gep")
        return p, elem_t

    # ---- enums / struct literals / match ----
    def to_slot(self, value: str, typ: str) -> str:
        if typ in INT_TYPES and int_bits(typ) < 64:
            r=self.fresh_tmp()
            op = "zext" if is_unsigned(typ) else "sext"
            self.emit(f"{r} = {op} {self.int_ll(typ)} {value} to i64")
            return r
        if typ == "f32":
            b = self.let(f"bitcast float {value} to i32")
            r = self.let(f"zext i32 {b} to i64")
            return r
        if typ == "f64":
            r = self.let(f"bitcast double {value} to i64")
            return r
        if typ.startswith("fn("):
            return self.let(f"ptrtoint ptr {value} to i64")
        if typ == "bool":
            r = self.let(f"zext i1 {value} to i64")
            return r
        if typ in self.enums:  # a key: one of the variants that hold nothing
            return self.let(f"zext i32 {self.let(f'extractvalue {self.ll_type(typ)} {value}, 0')} to i64")
        return value

    def lower_struct_value(self, name: str, field_map: dict[str, str]) -> str:
        if in_box(name, self.structs):
            return self.let(f"insertvalue {self.ll_type(name)} {EMPTY}, ptr {field_map['__held']}, 0")
        return self.whole(name, [(t, field_map[field]) for field, t in self.structs[name]])

    def lower_enum_construct(self, enum_name: str, variant_index: int,
                             payload: tuple, args: tuple) -> str:
        return self.pack_enum(enum_name, variant_index,
                              list(zip(payload, self.lower_operands(args))))

    def enum_tag(self, name, value):
        """The number of the variant, an i32."""
        if self.in_memory(name):
            return self.load("i32", value, 4)
        first = self.let(f"extractvalue {self.ll_type(name)} {value}, 0")
        if not is_pointer(name, self.structs, self.enums):
            return first
        return self.let(f"zext i1 {self.let(f'icmp eq ptr {first}, null')} to i32")

    def variant(self, name, tag) -> str:
        """New memory for a value of an enum of which only the number of the variant is known yet."""
        slot = self.scratch(name, None if self.in_memory(name) else EMPTY)
        self.store("i32", str(tag), slot, 4)
        return slot

    def payload(self, name, slot, offset=0) -> str:
        """The address of what a variant holds, `offset` words in. It is aligned to 8 bytes."""
        return self._gep_field(self.ll_type(name), slot, 1 + offset)

    def put_payload(self, name, slot, t, value, offset=0):
        self.put(t, value, self.payload(name, slot, offset), min(8, self.align_of(t)))

    def pack_enum(self, name, tag, values):
        if is_pointer(name, self.structs, self.enums):
            if not values:
                return EMPTY
            (t, value), = values
            return self.let(f"insertvalue {self.ll_type(name)} {EMPTY}, ptr {self.part(t, value, 0, 'ptr')}, 0")
        slot, offset = self.variant(name, tag), 0
        for t, value in values:
            self.put_payload(name, slot, t, value, offset)
            offset += _layout_flat_len(t, self.structs, self.enums)
        return slot if self.in_memory(name) else self.get(name, slot)

    def unpack(self, name, value, t, offset=0):
        if is_pointer(name, self.structs, self.enums):
            return self.let(f"insertvalue {self.ll_type(t)} {EMPTY}, ptr {self.part(name, value, 0, 'ptr')}, 0")
        return self.get(t, self.payload(name, self.at(name, value), offset), min(8, self.align_of(t)))

    def _lower_branch(self, stmts, tail, typ, slot, end, scope=True):
        """One branch of an if/match: run it, keep its value in `slot`, go to `end`."""
        if scope:
            self.drop_scopes.append([])
            self.defer_scopes.append([])
        for s in stmts:
            if self.runs(s) and not self.terminated:
                self.gen_stmt(s)
        if tail is not None and self.runs(tail) and not self.terminated:
            value = self.lower_expr(tail)
            if typ != "void" and not self.terminated:
                self.put(typ, value, slot)
        if not self.terminated:
            self._emit_scope_exit_from(len(self.drop_scopes) - 1)
            self.terminate(f"br label %{end}")
        if scope:
            self.drop_scopes.pop()
            self.defer_scopes.pop()

    def _lower_scalar_match(self, e: Match, info: dict) -> str:
        scr_t = info["scrutinee_type"]
        ity = self.ll_type(scr_t)
        signed = (scr_t in SIGNED_INTS)
        result_type = info["result_type"]
        scrut = self.lower_expr(e.scrutinee)
        end_label = self.fresh_label("smatch_end")
        for ai in info["arms"]:
            arm = e.arms[ai["arm_index"]]
            l_arm = self.fresh_label("smatch_arm")
            l_next = self.fresh_label("smatch_next")
            pk = ai["kind"]
            if pk in ("wildcard", "bind"):
                self.terminate(f"br label %{l_arm}")
            elif pk == "lit":
                lv = "true" if ai["lit_value"] is True else ("false" if ai["lit_value"] is False else str(int(ai["lit_value"])))
                c = self.let(f"icmp eq {ity} {scrut}, {lv}")
                self.terminate(f"br i1 {c}, label %{l_arm}, label %{l_next}")
            elif pk == "range":
                pge = "sge" if signed else "uge"
                ple = "sle" if signed else "ule"
                c1 = self.fresh_tmp(); c2 = self.fresh_tmp(); c3 = self.fresh_tmp()
                self.emit(f"{c1} = icmp {pge} {ity} {scrut}, {int(ai['range_lo'])}")
                self.emit(f"{c2} = icmp {ple} {ity} {scrut}, {int(ai['range_hi'])}")
                self.emit(f"{c3} = and i1 {c1}, {c2}")
                self.terminate(f"br i1 {c3}, label %{l_arm}, label %{l_next}")
            self.start_block(l_arm)
            bid = ai.get("bind_id")
            if bid is not None:
                self.put(scr_t, scrut, f"%v_{bid}")
                self.vars[bid] = VarLoc("slot", scr_t, f"%v_{bid}")
            if arm.pattern.guard is not None:
                gv = self.lower_expr(arm.pattern.guard)
                l_body = self.fresh_label("smatch_gok")
                self.terminate(f"br i1 {gv}, label %{l_body}, label %{l_next}")
                self.start_block(l_body)
            self._lower_branch(*(((), arm.body) if arm.body_kind == "expr" else (arm.body, None)),
                               result_type, f"%match_res_{e.node_id}", end_label)
            if bid is not None:
                self.vars.pop(bid, None)
            self.start_block(l_next)
        # Fallback unreachable trap after exhaustive arms
        self.emit_trap("match_fallthrough", e)
        self.start_block(end_label)
        if result_type != "void":
            return self.get(result_type, f"%match_res_{e.node_id}")
        return ""

    def lower_match(self, e: Match) -> str:
        info = self.tf.match_info.get(e.node_id)
        if info is None:
            self.fail("missing match typing metadata", e)
        if info.get("mode") == "scalar":
            return self._lower_scalar_match(e, info)
        from codegen.library import drop, read
        enum_name = info["enum"]
        result_type = info["result_type"]
        borrow = info.get("borrow")  # the value keeps its parts; nothing is freed here
        scrut = read(self, e.scrutinee) if borrow else self.lower_expr(e.scrutinee)
        tag = self.enum_tag(enum_name, scrut)
        end_label = self.fresh_label("match_end")
        arms_info = info["arms"]
        if not arms_info:
            self.fail("match has no arms", e)
        # Arms are tried in order. Only an unguarded last arm needs no test: the
        # checker proved that every remaining value reaches it.
        for idx, ai in enumerate(arms_info):
            arm = e.arms[ai["arm_index"]]
            guard = arm.pattern.guard
            l_arm = self.fresh_label("match_arm")
            l_next = None
            if guard is not None or idx < len(arms_info) - 1:
                l_next = self.fresh_label("match_next")
            if l_next is None or ai["wildcard"]:
                self.terminate(f"br label %{l_arm}")
            else:
                cmp_v = self.let(f"icmp eq i32 {tag}, {ai['variant_index']}")
                self.terminate(f"br i1 {cmp_v}, label %{l_arm}, label %{l_next}")
            self.start_block(l_arm)
            if guard is not None:
                # The guard only borrows the payload; a failed guard leaves it intact.
                for bind_id, bname, btype, slot_start in ai["bindings"]:
                    if bname != "_":
                        v = self.unpack(enum_name, scrut, btype, slot_start)
                        self.put(btype, v, f"%v_{bind_id}")
                        self.vars[bind_id] = VarLoc("slot", btype, f"%v_{bind_id}")
                with self.held(scrut, "" if borrow else enum_name, guard):
                    ok = self.lower_expr(guard)
                l_body = self.fresh_label("match_gok")
                self.terminate(f"br i1 {ok}, label %{l_body}, label %{l_next}")
                self.start_block(l_body)
            self.drop_scopes.append([])
            self.defer_scopes.append([])
            if not borrow and not any(self.owns(b[2]) for b in ai["bindings"]):
                drop(self,enum_name,scrut)
            bound_ids: list[int] = []
            if ai["wildcard"] is False:
                _, payload = self.enum_variant(enum_name, ai["variant"])
                if not borrow and any(self.owns(b[2]) for b in ai["bindings"]):
                    offset = 0
                    for pt in payload:
                        if self.owns(pt) and not any(b[3] == offset for b in ai["bindings"]):
                            drop(self, pt, self.unpack(enum_name, scrut, pt, offset))
                        offset += _layout_flat_len(pt, self.structs, self.enums)
                for (bind_id, bname, btype, slot_start) in ai["bindings"]:
                    if bname == "_":
                        continue
                    v = self.unpack(enum_name, scrut, btype, slot_start)
                    self.put(btype, v, f"%v_{bind_id}")
                    self.vars[bind_id] = VarLoc("slot", btype, f"%v_{bind_id}")
                    bound_ids.append(bind_id)
                    if not borrow:
                        self._register_drop(bind_id, btype)
            self._lower_branch(*(((), arm.body) if arm.body_kind == "expr" else (arm.body, None)),
                               result_type, f"%match_res_{e.node_id}", end_label, scope=False)
            self.drop_scopes.pop()
            self.defer_scopes.pop()
            for bid in bound_ids:
                self.vars.pop(bid, None)
            if l_next is not None:
                self.start_block(l_next)
        if not self.terminated:
            self.emit_trap("match_fallthrough", e)
        self.start_block(end_label)
        if result_type != "void":
            return self.get(result_type, f"%match_res_{e.node_id}")
        return ""

    # ---- expressions ----
    def lower_expr(self, e) -> str:
        prev_node = self._cur_node
        self._cur_node = e
        try:
            value = self._lower_expr_inner(e)
            if self.clear is not None and e.node_id in self.clear.small:
                self.measure(e, value)
            return value
        finally:
            self._cur_node = prev_node

    @contextmanager
    def plain(self, e):
        """Lower `e` as if nothing had been decided about it."""
        call = self.tf.builtin_calls.pop(e.node_id)
        try:
            yield
        finally:
            self.tf.builtin_calls[e.node_id] = call

    def _lower_expr_inner(self, e) -> str:
        typ = self.tf.expr_types[e.node_id]
        lib = self.tf.builtin_calls.get(e.node_id,{})
        from core.tree import BlockExpr
        if isinstance(e, BlockExpr):
            return self._lower_block_expr(e, typ)
        if lib.get("kind") == "constant" and is_a(typ, "Array"):
            return self._constant_list(lib["value"], args_of(typ)[0])
        if lib.get("kind") == "constant":
            e = Lit(span=e.span, node_id=e.node_id, value=lib["value"])
            if typ == "Str":
                lib = dict(lib, kind="lib_literal")
        if lib.get("kind","").startswith("lib_"):
            from codegen.library import lower
            return lower(self,e,lib,typ)
        if typ.startswith("range<"):
            self.fail("range value is not a scalar expression", e)
        if is_a(typ, "Slice") and not isinstance(e, (IfExpr, Match, TupleIndex, InOutArg)):
            return self._join_slice(self.lower_slice_value(e))
        if isinstance(e, IfExpr):
            return self._lower_if_expr(e, typ)
        if isinstance(e, Match):
            return self.lower_match(e)
        if isinstance(e, MethodCall):
            binfo = self.tf.builtin_calls.get(e.node_id)
            if binfo is not None:
                return self._lower_builtin_method(e, binfo, typ)
        if isinstance(e, Call):
            binfo = self.tf.builtin_calls.get(e.node_id)
            if binfo is not None:
                return self._lower_builtin_call(e, binfo)
        if typ == "void":
            if isinstance(e, Call):
                return self.lower_user_call(e)
            if isinstance(e, MethodCall):
                minfo = self.tf.method_calls.get(e.node_id)
                if minfo is not None:
                    return self.lower_method_call(e, minfo)
            self.fail("void value is not a scalar expression", e)
        if isinstance(e, Lit):
            return self._lower_literal(e, typ)
        if isinstance(e, Var):
            return self._lower_var(e)
        if isinstance(e, TupleLit):
            return self.whole(typ, [(self.tf.expr_types[item.node_id], v) for item, v in zip(e.items, self.lower_operands(e.items))])
        if isinstance(e, TupleIndex):
            return self._lower_part(e)
        if isinstance(e, Unary):
            return self._lower_unary(e, typ)
        if isinstance(e, Binary):
            a = self.lower_expr(e.left)
            b = self.lower_expr(e.right)
            return self.emit_binary(e.op, a, b, typ, e)
        if isinstance(e, Compare):
            return self._lower_compare(e)
        if isinstance(e, BoolOp):
            return self._lower_bool_op(e)
        if isinstance(e, Implies):
            return self._lower_implies(e)
        if isinstance(e, Cast):
            return self.lower_cast(e)
        if isinstance(e, StructLit):
            struct_key = self.tf.expr_types.get(e.node_id, e.name)
            values = self.lower_operands([fi.value for fi in e.fields])
            return self.lower_struct_value(struct_key, {fi.name: v for fi, v in zip(e.fields, values)})
        if isinstance(e, EnumInit):
            return self._lower_enum_init(e)
        if isinstance(e, Field):
            return self._lower_field(e)
        if isinstance(e, MethodCall):
            minfo = self.tf.method_calls.get(e.node_id)
            if minfo is not None:
                return self.lower_method_call(e, minfo)
            return self.lower_method(e)
        if isinstance(e, Index):
            ptr, elem_t = self.lower_index_ptr(e)
            return self.get(elem_t, ptr)
        if isinstance(e, Call):
            return self._lower_call(e)
        if isinstance(e, InOutArg):
            return self.lower_expr(e.expr)
        if isinstance(e, OldExpr):
            self.fail("old(...) outside 'ensure'", e)
        if isinstance(e, Quantifier):
            return self._lower_contract_bool(e)  # the checker lets them stand in contracts only
        if isinstance(e, RangeExpr):
            self.fail("range is not a value expression", e)
        self.fail(f"unsupported expression {type(e).__name__}", e)

    def _lower_block_expr(self, e, typ):
        end_label = self.fresh_label("blk_end")
        scope_depth = len(self.drop_scopes)
        res_slot = None if typ in (None, "void") else f"%blk_res_{e.node_id}"
        self.drop_scopes.append([])
        self.defer_scopes.append([])
        self.block_return_stack.append({
            "slot": res_slot,
            "type": typ,
            "exit_label": end_label,
            "scope_depth": scope_depth,
        })
        for stmt in e.statements:
            if self.runs(stmt) and not self.terminated:
                self.gen_stmt(stmt)
        if (e.tail is None or self.runs(e.tail)) and not self.terminated:
            if e.tail is not None:
                val = self.lower_expr(e.tail)
                if not self.terminated and res_slot is not None:
                    self.put(typ, val, res_slot)
            if not self.terminated:
                self._emit_scope_exit_from(scope_depth)
                self.terminate(f"br label %{end_label}")
        self.block_return_stack.pop()
        self.defer_scopes.pop()
        self.drop_scopes.pop()
        self.start_block(end_label)
        if res_slot is not None:
            return self.get(typ, res_slot)
        return ""

    # ---- a short choice ----
    # The processor guesses which way an `if` goes, and a wrong guess costs more than a few additions. So both ways are computed and
    # one of the results is taken. A check of the way that is not taken must not stop the program: `speculated` keeps the answers.
    speculated = None

    def _effort(self, e) -> int | None:
        """How many steps `e` takes, if it can be computed whether it is needed or not."""
        typ = self.tf.expr_types.get(e.node_id)
        if typ not in INT_TYPES or int_bits(typ) > 64 or e.node_id in self.tf.builtin_calls or \
                self.clear is not None and (e.node_id in self.clear.flags or e.node_id in self.clear.small):
            return None
        if isinstance(e, Lit) or isinstance(e, Var) and self.vars[self.tf.resolved[e.node_id]].kind in ("slot", "ref", "ssa", "val"):
            return 0
        if isinstance(e, Cast):
            return self._effort(e.expr) if not e.checked else None
        if not isinstance(e, Binary):
            return None
        if e.op in ("/", "<<", ">>"):
            by = e.right.value if isinstance(e.right, Lit) else 0
            if not (0 < by < int_bits(typ) if e.op != "/" else by > 1 and by & (by - 1) == 0):
                return None
        elif e.op == "%":
            return None
        left, right = self._effort(e.left), self._effort(e.right)
        return None if None in (left, right) else left + right + (2 if e.op == "/" else 1)

    def _both_ways(self, ways) -> bool:
        """Is it worth it to compute all of these, `(op, left, right)` or an expression?"""
        if self.profile == "debug" or not self.checked or self.bail or self.speculated is not None:
            return False
        efforts = [self._effort(way) if not isinstance(way, tuple) else None if None in (parts := [*map(self._effort, way[1:])]) else sum(parts) + 1 for way in ways]
        checks = any(isinstance(x, tuple) and x[0] in ("+", "-", "*") or isinstance(x, Binary) and x.op in ("+", "-", "*") and not self.sure_of(x)
                     for way in ways for x in ([way] if isinstance(way, tuple) else walk(way)))
        return checks and None not in efforts and max(efforts) <= 2

    def _guess(self, way, compute) -> tuple[str, str]:
        """(the value, whether a check of it failed)"""
        if fits := self._one_question(way):
            var, low, high = fits
            typ = self.tf.expr_types[var.node_id]
            ll, value = self.int_ll(typ), self.lower_expr(var)
            wrong = self.let(f"icmp ugt {ll} {self.let(f'sub {ll} {value}, {low}')}, {high - low}")
            self.checked = False
            value, self.checked = compute(), True
            return value, wrong
        self.speculated = []
        value, failed, self.speculated = compute(), self.speculated, None
        wrong = failed[0] if failed else "false"
        for other in failed[1:]:
            wrong = self.let(f"or i1 {wrong}, {other}")
        return value, wrong

    def _one_question(self, way) -> tuple | None:
        """(a variable, from, to): `3 * x + 1` fits, step for step, if the variable lies in between."""
        if not isinstance(way, Binary) or not any(isinstance(x, Binary) for x in (way.left, way.right)):
            return None
        least, most = int_range(self.tf.expr_types[way.node_id])
        found, low, high = None, least, most

        def line(e):
            """e = factor * variable + rest"""
            nonlocal found, low, high
            if isinstance(e, Lit):
                return 0, e.value
            if isinstance(e, Var):
                if found is not None and self.tf.resolved[found.node_id] != self.tf.resolved[e.node_id]:
                    raise ValueError
                found = e
                return 1, 0
            if not isinstance(e, Binary) or e.op not in ("+", "-", "*"):
                raise ValueError
            (a, b), (c, d) = line(e.left), line(e.right)
            if e.op == "*" and a and c:
                raise ValueError
            factor, rest = (a * d + c * b, b * d) if e.op == "*" else (a + c, b + d) if e.op == "+" else (a - c, b - d)
            if factor > 0:
                low, high = max(low, -((rest - least) // factor)), min(high, (most - rest) // factor)
            elif factor < 0:
                low, high = max(low, -((most - rest) // -factor)), min(high, (rest - least) // -factor)
            elif not least <= rest <= most:
                raise ValueError
            return factor, rest
        try:
            line(way)
        except ValueError:
            return None
        return (found, low, high) if found is not None and low <= high else None

    def _choose_one(self, cond, typ, ways, compute) -> str:
        """The value of `ways[0]` if `cond`, else that of `ways[1]`; `compute[i]` writes way i."""
        ll = self.int_ll(typ)
        (one, bad), (other, bad2) = map(self._guess, ways, compute)
        unsure = [x for x in (bad, bad2) if x != "false"]
        l_slow, l_fine, l_end = (self.fresh_label(x) for x in ("choice_slow", "choice_fine", "choice"))
        rare = self.let(f"call i1 @llvm.expect.i1(i1 {self.let(f'or i1 {bad}, {bad2}') if len(unsure) == 2 else unsure[0]}, i1 false)")
        self.terminate(f"br i1 {rare}, label %{l_slow}, label %{l_fine}")
        self.start_block(l_fine)
        made = [(self.let(f"select i1 {cond}, {ll} {one}, {ll} {other}"), l_fine)]
        self.terminate(f"br label %{l_end}")
        self.start_block(l_slow)  # maybe it is the way that is not taken: this asks again, and says what does not fit, and where
        labels = [self.fresh_label("choice_way") for _ in compute]
        self.terminate(f"br i1 {cond}, label %{labels[0]}, label %{labels[1]}")
        for label, write in zip(labels, compute):
            self.start_block(label)
            value = write()
            if not self.terminated:
                made.append((value, self.current_label))
                self.terminate(f"br label %{l_end}")
        self.start_block(l_end)
        return self.let(f"phi {ll} {', '.join(f'[ {value}, %{label} ]' for value, label in made)}")

    def _lower_if_expr(self, e, typ):
        ways = e.then_expr, e.else_expr
        if typ in INT_TYPES and None not in ways and not e.then_stmts and not e.else_stmts and not is_block_expr(e) and self._both_ways(ways):
            return self._choose_one(self.lower_expr(e.test), typ, ways, [lambda way=way: self.lower_expr(way) for way in ways])
        slot, l_end = f"%if_res_{e.node_id}", self.fresh_label("ifx_end")
        l_then, l_else = self.fresh_label("ifx_then"), self.fresh_label("ifx_else")
        if is_block_expr(e):
            self.terminate(f"br label %{l_then}")
        else:
            self.terminate(f"br i1 {self.lower_expr(e.test)}, label %{l_then}, label %{l_else}")
        self.start_block(l_then)
        self._lower_branch(e.then_stmts, e.then_expr, typ, slot, l_end)
        if not is_block_expr(e):
            self.start_block(l_else)
            self._lower_branch(e.else_stmts, e.else_expr, typ, slot, l_end)
        self.start_block(l_end)
        return "" if typ == "void" else self.get(typ, slot)

    def _lower_literal(self, e, typ):
        if typ == "f32":
            return float_literal(float(e.value))
        if typ == "f64":
            return double_literal(float(e.value))
        if typ == "bool":
            return "true" if e.value else "false"
        if typ in INT_TYPES:
            return str(int(e.value))
        if is_ptr(typ) or is_fn_ptr_type(typ):  # a constant of C, such as SQLITE_TRANSIENT, or None
            return f"inttoptr (i64 {e.value} to ptr)" if e.value else "null"
        self.fail("unsupported literal type", e)

    def _lower_var(self, e):
        fpc = self.tf.fn_ptr_calls.get(e.node_id)
        if fpc and fpc.get("kind") == "fn_ref":
            return f"@kaelo_{fpc['canonical']}"
        if fpc and fpc.get("kind") == "c_ref":
            return self.c_address(fpc["symbol"])
        decl = self.tf.resolved[e.node_id]
        loc = self.vars.get(decl)
        if loc is None:
            self.fail(f"unbound variable '{e.name}'", e)
        if self.owns(loc.typ):
            agg = self.get(loc.typ, loc.name)
            # Its owner is somebody else from here on, so the variable is emptied: nothing is freed twice.
            if e.node_id not in self.tf.given_away:
                self.fail(f"compiler error: '{e.name}' is taken where it only is lent", e)
            if loc.kind == "slot":
                self.put(loc.typ, EMPTY, loc.name)
            return agg
        if loc.kind in ("slot", "ref"):
            return self.get(loc.typ, loc.name)
        if loc.kind in ("ssa", "val"):
            return loc.name
        self.fail(f"variable '{e.name}' is a Slice and cannot be used as a scalar", e)

    def _lower_part(self, e):
        """A field of a struct or of a tuple."""
        if isinstance(e.obj, (Call, MethodCall)) and e.obj.node_id not in self.tf.builtin_calls:
            whole = self.tf.expr_types[e.obj.node_id]
            i = e.index if isinstance(e, TupleIndex) else self.field_index(whole, e.name)
            return self.part(whole, self.lower_expr(e.obj), i, self.tf.expr_types[e.node_id])
        return self.get(self.tf.expr_types[e.node_id], self.address(e))

    def _lower_unary(self, e, typ):
        if (e.op == "-" and typ in INT_TYPES and isinstance(e.operand, Lit)
                and e.operand.node_id not in self.tf.builtin_calls):
            return str(-int(e.operand.value))
        v = self.lower_expr(e.operand)
        if e.op == "not":
            r = self.let(f"xor i1 {v}, true")
            return r
        if e.op == "~":
            ity = self.int_ll(typ)
            r = self.let(f"xor {ity} {v}, -1")
            return r
        if typ in ("f32", "f64"):
            r = self.let(f"fneg {self.ll_type(typ)} {v}")
            return r
        return self.emit_binary("-", "0", v, typ, e)

    def _lower_compare(self, e):
        ltyp = self.tf.expr_types[e.left.node_id]
        a = self.lower_expr(e.left)
        b = self.lower_expr(e.right)
        r = self.fresh_tmp()
        if ltyp in ("f32", "f64"):
            pred = FLOAT_CMP[e.op]
            flags = " nnan ninf" if e.node_id in self.tf.finite_compare_nodes else ""
            self.emit(f"{r} = fcmp{flags} {pred} {self.ll_type(ltyp)} {a}, {b}")
        elif ltyp == "bool":
            pred = "eq" if e.op == "==" else "ne"
            self.emit(f"{r} = icmp {pred} i1 {a}, {b}")
        elif is_unsigned(ltyp):
            self.emit(f"{r} = icmp {INT_CMP_UNSIGNED[e.op]} {self.int_ll(ltyp)} {a}, {b}")
        else:
            ity = self.int_ll(ltyp)
            self.emit(f"{r} = icmp {INT_CMP_SIGNED[e.op]} {ity} {a}, {b}")
        return r

    def _lower_bool_op(self, e):
        left = self.lower_expr(e.left)
        left_label = self.current_label
        if e.op == "and":
            rhs_l = self.fresh_label("and_rhs")
            done_l = self.fresh_label("and_done")
            self.terminate(f"br i1 {left}, label %{rhs_l}, label %{done_l}")
            self.start_block(rhs_l)
            right = self.lower_expr(e.right)
            right_label = self.current_label
            self.terminate(f"br label %{done_l}")
            self.start_block(done_l)
            r = self.let(f"phi i1 [ false, %{left_label} ], [ {right}, %{right_label} ]")
            return r
        rhs_l = self.fresh_label("or_rhs")
        done_l = self.fresh_label("or_done")
        self.terminate(f"br i1 {left}, label %{done_l}, label %{rhs_l}")
        self.start_block(rhs_l)
        right = self.lower_expr(e.right)
        right_label = self.current_label
        self.terminate(f"br label %{done_l}")
        self.start_block(done_l)
        r = self.let(f"phi i1 [ true, %{left_label} ], [ {right}, %{right_label} ]")
        return r

    def _lower_implies(self, e):
        left = self.lower_expr(e.left)
        left_label = self.current_label
        not_left = self.let(f"xor i1 {left}, true")
        rhs_l = self.fresh_label("impl_rhs")
        done_l = self.fresh_label("impl_done")
        self.terminate(f"br i1 {not_left}, label %{done_l}, label %{rhs_l}")
        self.start_block(rhs_l)
        right = self.lower_expr(e.right)
        right_label = self.current_label
        self.terminate(f"br label %{done_l}")
        self.start_block(done_l)
        r = self.let(f"phi i1 [ true, %{left_label} ], [ {right}, %{right_label} ]")
        return r

    def _lower_enum_init(self, e):
        info = self.tf.enum_inits.get(e.node_id)
        if info is not None:
            enum_name, vi, payload = info["enum"], info["variant_index"], info["payload"]
        else:
            enum_name = e.enum_name
            vi, payload = self.enum_variant(enum_name, e.variant)
        if vi is None:
            self.fail(f"unknown enum variant {e.enum_name}::{e.variant}", e)
        return self.lower_enum_construct(enum_name, vi, payload, e.args)

    def _lower_field(self, e):
        obj_t = self.tf.expr_types[e.obj.node_id]
        if obj_t in self.structs:
            return self._lower_part(e)
        if e.name == "cap":
            return self.load("i64", self._gep_field(self.ll_type(obj_t), self.address(e.obj), 2), 8)
        return self.list_parts(e.obj)[1]

    def _lower_call(self, e):
        enum_info = self.tf.enum_inits.get(e.node_id)
        if enum_info is not None:
            return self.lower_enum_construct(enum_info["enum"], enum_info["variant_index"],
                                             enum_info["payload"], e.args)
        return self.lower_user_call(e)

    def too_large(self, what, typ, node) -> str:
        return f"this number does not fit in {readable(node.type)}" if what == "cast" else f"the result of '{'-' if what == 'abs' else what}' does not fit in {readable(typ)}"

    def emit_binary(self, op: str, a: str, b: str, typ: str, node) -> str:
        r = self.fresh_tmp()
        if typ in ("f32", "f64"):
            fty = self.ll_type(typ)
            if op == "/":
                self.emit(f"{r} = fdiv {fty} {a}, {b}")  # strict IEEE, no fast-math flags
                return r
            opmap = {"+": "fadd", "-": "fsub", "*": "fmul"}
            if op not in opmap:
                self.fail(f"unsupported {typ} operator {op}", node)
            self.emit(f"{r} = {opmap[op]} {fty} {a}, {b}")
            return r
        ity = self.int_ll(typ)
        width = int_bits(typ)
        signed = not is_unsigned(typ)
        if self.bail and op in ("+%", "-%", "*%"):
            op = op[0]  # what goes round once does not change evenly
        if op in ("+", "-", "*") and (fast := self.unchecked(op, a, b, typ, node)):
            return fast
        if op in ("+", "-", "*") and (self.checked or self.bail):
            ov_map = {k: ("s" if signed else "u") + v for k, v in zip("+-*", ("add", "sub", "mul"))}
            ov_call = self.fresh_tmp("ovp")
            ov_flag = self.fresh_tmp("ovf")
            self.emit(f"{ov_call} = call {{ {ity}, i1 }} @llvm.{ov_map[op]}.with.overflow.{ity}({ity} {a}, {ity} {b})")
            self.emit(f"{r} = extractvalue {{ {ity}, i1 }} {ov_call}, 0")
            self.emit(f"{ov_flag} = extractvalue {{ {ity}, i1 }} {ov_call}, 1")
            if self.speculated is not None:
                self.speculated.append(ov_flag)
            else:
                self.guard_fail_if(ov_flag, self.too_large(op, typ, node), node)
            return r
        if op in ("+", "-", "*", "+%", "-%", "*%"):
            opmap = {"+": "add", "-": "sub", "*": "mul",
                     "+%": "add", "-%": "sub", "*%": "mul"}
            self.emit(f"{r} = {opmap[op]} {ity} {a}, {b}")
            return r
        if op in ("&", "|", "^"):
            opmap = {"&": "and", "|": "or", "^": "xor"}
            self.emit(f"{r} = {opmap[op]} {ity} {a}, {b}")
            return r
        if op in ("/", "%"):
            bad = self.let(f"icmp eq {ity} {b}, 0")
            if signed:
                least = self.let(f"icmp eq {ity} {a}, {-(1 << (width - 1))}")
                bad = self.let(f"or i1 {bad}, {self.let(f'and i1 {least}, ' + self.let(f'icmp eq {ity} {b}, -1'))}")
            if not self.sure_of(node):
                self.guard_fail_if(bad, "division by zero, or a result that does not fit", node)
            if width < 128 or self.divides_wide:
                self.emit(f"{r} = {'s' if signed else 'u'}{'div' if op == '/' else 'rem'} {ity} {a}, {b}")
                return r
            left, right, out = [self.fresh_tmp("wide") for _ in range(3)]
            for ptr in (left, right, out):
                self.add_entry_alloca(f"{ptr} = alloca i128, align 16")
            self.store("i128", a, left, 16)
            self.store("i128", b, right, 16)
            helper = "div" if op == "/" else "rem"
            self.emit(f"call void @kaelort_{typ}_{helper}(ptr {out}, ptr {left}, ptr {right})")
            return self.load("i128", out, 16)
        if op in ("<<", ">>"):
            rhs = getattr(node, "right", None)
            const_ok = (isinstance(rhs, Lit) and isinstance(rhs.value, int)
                        and not isinstance(rhs.value, bool)
                        and 0 <= rhs.value < width)
            if not const_ok and not self.sure_of(node):
                if signed:
                    neg = self.let(f"icmp slt {ity} {b}, 0")
                    big = self.let(f"icmp sge {ity} {b}, {width}")
                    bad = self.let(f"or i1 {neg}, {big}")
                else:
                    bad = self.let(f"icmp uge {ity} {b}, {width}")
                self.guard_fail_if(bad, "shift amount out of range", node)
            if op == "<<":
                self.emit(f"{r} = shl {ity} {a}, {b}")
            elif signed:
                self.emit(f"{r} = ashr {ity} {a}, {b}")
            else:
                self.emit(f"{r} = lshr {ity} {a}, {b}")
            return r
        self.fail(f"unsupported integer operator {op}", node)

    # 128-bit <-> float conversions are open-coded: LLVM would call compiler-rt,
    # which is not part of a freestanding Windows link.
    def _op(self, text: str) -> str:
        r = self.let(f"{text}", "w")
        return r

    def _float_to_wide(self, v: str, src: str, signed: bool) -> str:
        """Truncate an in-range float: split it at 2^64, which is exact."""
        op = self._op
        if src == "f32":
            v = op(f"fpext float {v} to double")
        mag = op(f"call double @llvm.fabs.f64(double {v})")
        hi = op(f"fptoui double {op(f'fmul double {mag}, 0x3BF0000000000000')} to i64")
        top = op(f"fmul double {op(f'uitofp i64 {hi} to double')}, 0x43F0000000000000")
        lo = op(f"fptoui double {op(f'fsub double {mag}, {top}')} to i64")
        wide = op(f"shl i128 {op(f'zext i64 {hi} to i128')}, 64")
        res = op(f"or i128 {wide}, {op(f'zext i64 {lo} to i128')}")
        if signed:
            neg = op(f"fcmp olt double {v}, 0x0000000000000000")
            res = op(f"select i1 {neg}, i128 {op(f'sub i128 0, {res}')}, i128 {res}")
        return res

    def _wide_to_float(self, v: str, signed: bool, dst: str) -> str:
        """Round once: keep the top 64 bits plus a sticky bit, then scale by 2^k."""
        op = self._op
        neg = None
        if signed:
            neg = op(f"icmp slt i128 {v}, 0")
            v = op(f"select i1 {neg}, i128 {op(f'sub i128 0, {v}')}, i128 {v}")
        lead = op(f"call i128 @llvm.ctlz.i128(i128 {v}, i1 false)")
        cap = op(f"icmp ugt i128 {lead}, 127")
        lead = op(f"select i1 {cap}, i128 127, i128 {lead}")
        norm = op(f"shl i128 {v}, {lead}")
        rest = op(f"icmp ne i64 {op(f'trunc i128 {norm} to i64')}, 0")
        top = op(f"trunc i128 {op(f'lshr i128 {norm}, 64')} to i64")
        top = op(f"or i64 {top}, {op(f'zext i1 {rest} to i64')}")
        ty, ity, bias, frac = ("float", "i32", 127, 23) if dst == "f32" else ("double", "i64", 1023, 52)
        expo = op(f"sub {ity} {bias + 64}, {op(f'trunc i128 {lead} to {ity}')}")
        scale = op(f"bitcast {ity} {op(f'shl {ity} {expo}, {frac}')} to {ty}")
        res = op(f"fmul {ty} {op(f'uitofp i64 {top} to {ty}')}, {scale}")
        if neg:
            res = op(f"select i1 {neg}, {ty} {op(f'fneg {ty} {res}')}, {ty} {res}")
        return res

    def lower_cast(self, e: Cast) -> str:
        dst = e.type
        src = self.tf.expr_types[e.expr.node_id]
        v = self.lower_expr(e.expr)
        if src == dst or is_ptr(dst):
            return v
        if dst in ("f32", "f64"):
            dty = self.ll_type(dst)
            if src == "f32" and dst == "f64":
                r = self.let(f"fpext float {v} to double")
                return r
            if src == "f64" and dst == "f32":
                r = self.let(f"fptrunc double {v} to float")
                return r
            if src in ("i128", "u128"):
                return self._wide_to_float(v, src == "i128", dst)
            if src in SIGNED_INTS:
                r = self.let(f"sitofp {self.int_ll(src)} {v} to {dty}")
                return r
            if is_unsigned(src):
                r = self.let(f"uitofp {self.int_ll(src)} {v} to {dty}")
                return r
            self.fail(f"unsupported cast {src} -> {dst}", e)
        if src in ("f32", "f64"):
            sty = self.ll_type(src)
            flit = float_literal if src == "f32" else double_literal
            dw = int_bits(dst)
            ty = self.int_ll(dst)
            if is_unsigned(dst):
                lo = self.fresh_tmp(); hi = self.fresh_tmp(); ok = self.fresh_tmp(); bad = self.fresh_tmp()
                self.emit(f"{lo} = fcmp oge {sty} {v}, 0x0000000000000000")
                # 2^128 is not a finite f32: there every finite value fits.
                limit = float("inf") if src == "f32" and dw == 128 else float(1 << dw)
                self.emit(f"{hi} = fcmp olt {sty} {v}, {flit(limit)}")
                self.emit(f"{ok} = and i1 {lo}, {hi}")
                self.emit(f"{bad} = xor i1 {ok}, true")
                self.guard_fail_if(bad, f"this number does not fit in {readable(dst)}", e)
                if dw == 128:
                    return self._float_to_wide(v, src, False)
                r = self.let(f"fptoui {sty} {v} to {ty}")
                return r
            lo_d = float(-(1 << (dw - 1)))
            hi_d = float(1 << (dw - 1))
            lo = self.fresh_tmp(); hi = self.fresh_tmp(); ok = self.fresh_tmp(); bad = self.fresh_tmp()
            self.emit(f"{lo} = fcmp oge {sty} {v}, {flit(lo_d)}")
            self.emit(f"{hi} = fcmp olt {sty} {v}, {flit(hi_d)}")
            self.emit(f"{ok} = and i1 {lo}, {hi}")
            self.emit(f"{bad} = xor i1 {ok}, true")
            self.guard_fail_if(bad, f"this number does not fit in {readable(dst)}", e)
            if dw == 128:
                return self._float_to_wide(v, src, True)
            r = self.let(f"fptosi {sty} {v} to {ty}")
            return r
        # int -> int
        sw = int_bits(src)
        dw = int_bits(dst)
        if (e.checked or self.bail) and is_unsigned(src) != is_unsigned(dst) and not self.sure_of(e):
            if self.clear is not None and e.node_id in self.clear.flags:
                self._mark(e.node_id, v)
            else:
                self.guard_fail_if(self.let(f"icmp slt i{sw} {v}, 0"), self.too_large("cast", src, e), e)
        if sw == dw:
            return v
        r = self.fresh_tmp()
        op = "trunc" if dw < sw else ("zext" if is_unsigned(src) else "sext")
        self.emit(f"{r} = {op} i{sw} {v} to i{dw}")
        if (e.checked or self.bail) and dw < sw:
            back = self.let(f"{'z' if is_unsigned(dst) else 's'}ext i{dw} {r} to i{sw}")
            if self.bail:
                self.guard_ok_if(self.let(f"icmp eq i{sw} {back}, {v}"))
            else:
                self.guard_fail_if(self.let(f"icmp ne i{sw} {back}, {v}"), self.too_large("cast", src, e), e)
        return r
