"""Lists and arenas; calls; places that can be written to."""
from __future__ import annotations

from contextlib import contextmanager
import math

from core.layout import PRIMITIVES
from core.tree import Binary, Call, Cast, Compare, Field, Index, InOutArg, Lit, MethodCall, TupleIndex, Unary, Var, walk
from codegen.library import read
from sema.common import may_leave
from sema.forms.params import READ
from core.c_abi import c_ext
from core.types import made, slice_elem
from .numbers import lower_number

from .base import EMPTY, U64_MAX, vec_ll_type

class ContainersMixin:
    @contextmanager
    def count_loop(self, tag: str, start: str, stop: str, hint: str):
        """`for i in start..stop` around the instructions emitted in the with block."""
        cond, body, end = (self.fresh_label(tag + part) for part in "cbe")
        before = self.current_label
        self.terminate(f"br label %{cond}")
        self.start_block(cond)
        i, following = self.fresh_tmp(hint + "i"), self.fresh_tmp(hint + "n")
        self.emit(f"{i} = phi i64 [ {start}, %{before} ], [ {following}, %{body} ]")
        more = self.let(f"icmp ult i64 {i}, {stop}")
        self.terminate(f"br i1 {more}, label %{body}, label %{end}")
        self.start_block(body)
        yield i
        assert self.current_label == body, "the loop body must stay in one block"
        self.emit(f"{following} = add i64 {i}, 1")
        self.terminate(f"br label %{cond}")
        self.start_block(end)

    def _set_capacity(self, cap: str, elem_size: int, gdata: str, gcap: str):
        """Resize a list buffer to exactly `cap` elements."""
        self.guard_fail_if(self.let(f"icmp ugt i64 {cap}, {(U64_MAX - 16) // elem_size}"), "out of memory")
        nbytes = self.let(f"mul i64 {cap}, {elem_size}")
        buf = self._lower_resize_buffer(self.load("ptr", gdata, 8), nbytes)
        self.emit(f"store ptr {buf}, ptr {gdata}, align 8")
        self.emit(f"store i64 {cap}, ptr {gcap}, align 8")

    def _gep_field(self, base_ty: str, ptr: str, idx: int) -> str:
        g = self.let(f"getelementptr inbounds {base_ty}, ptr {ptr}, i32 0, i32 {idx}", "gep")
        return g

    def _lower_alloc_capacity(self, capv: str, elem_size: int) -> str:
        if elem_size > 1:
            lim = U64_MAX // elem_size
            ov = self.let(f"icmp ugt i64 {capv}, {lim}")
            self.guard_fail_if(ov, "out of memory")
            bytes_ = self.let(f"mul i64 {capv}, {elem_size}")
        else:
            bytes_ = capv
        isz = self.let(f"icmp eq i64 {capv}, 0")
        l_zero = self.fresh_label("alloc_zero")
        l_nz = self.fresh_label("alloc_nz")
        l_done = self.fresh_label("alloc_done")
        self.terminate(f"br i1 {isz}, label %{l_zero}, label %{l_nz}")
        self.start_block(l_zero)
        self.terminate(f"br label %{l_done}")
        self.start_block(l_nz)
        p = self.let(f"call ptr @kaelort_alloc(i64 {bytes_})", "heap")
        nz_label = self.current_label
        self.terminate(f"br label %{l_done}")
        self.start_block(l_done)
        res = self.let(f"phi ptr [ null, %{l_zero} ], [ {p}, %{nz_label} ]", "buf")
        return res

    def _lower_resize_buffer(self, old_ptr: str, bytes_val: str) -> str:
        isnull = self.let(f"icmp eq ptr {old_ptr}, null")
        l_alloc = self.fresh_label("buf_alloc")
        l_realloc = self.fresh_label("buf_realloc")
        l_join = self.fresh_label("buf_join")
        self.terminate(f"br i1 {isnull}, label %{l_alloc}, label %{l_realloc}")
        self.start_block(l_alloc)
        p1 = self.let(f"call ptr @kaelort_alloc(i64 {bytes_val})", "heap")
        self.terminate(f"br label %{l_join}")
        self.start_block(l_realloc)
        p2 = self.let(f"call ptr @kaelort_realloc(ptr {old_ptr}, i64 {bytes_val})", "heap")
        self.terminate(f"br label %{l_join}")
        self.start_block(l_join)
        res = self.let(f"phi ptr [ {p1}, %{l_alloc} ], [ {p2}, %{l_realloc} ]", "buf")
        return res

    def _lower_grow_cap(self, cap: str) -> str:
        isz = self.let(f"icmp eq i64 {cap}, 0")
        maxhalf = U64_MAX // 2
        ov = self.let(f"icmp ugt i64 {cap}, {maxhalf}")
        self.guard_fail_if(ov, "out of memory")
        doubled = self.let(f"shl i64 {cap}, 1")
        newcap = self.let(f"select i1 {isz}, i64 4, i64 {doubled}")
        return newcap

    def _lower_builtin_call(self, e, binfo: dict) -> str:
        kind = binfo.get("kind")
        if kind == "vec_new":
            elem = binfo["elem"]
            size, _align = self.elem_size_align(elem)
            if binfo.get("has_capacity"):
                capv = self.lower_expr(e.args[0])
                data = self._lower_alloc_capacity(capv, size)
            else:
                capv = "0"
                data = "null"
            return self.list_value(made("Vec", elem), data, "0", capv)
        if kind == "arena_new":
            if binfo.get("has_capacity"):
                capv = self.lower_expr(e.args[0])
            else:
                capv = "4096"
            if capv == "4096":
                base = self.let("call ptr @kaelort_alloc(i64 4096)", "arena_base")
            else:
                base = self._lower_alloc_capacity(capv, 1)
            return self.list_value("Arena", base, "0", capv)
        typ = self.tf.expr_types[e.node_id]
        if kind == "array_of":
            return self.whole(typ, [(binfo["elem"], v) for v in self.lower_operands(e.args)])
        if kind == "array_fill":
            return self._lower_array_fill(e, typ, binfo["elem"], binfo["len"])
        self.fail(f"unsupported builtin call kind '{kind}'", e)

    def _is_zero(self, e) -> bool:
        """`0`, `0.0`, `false`, or a list of nothing else: zero bytes all through."""
        if isinstance(e, Call) and self.tf.builtin_calls.get(e.node_id, {}).get("kind") == "array_fill":
            return self._is_zero(e.args[0])
        return isinstance(e, Lit) and repr(e.value) in ("0", "0.0", "False")

    def _lower_array_fill(self, e, typ, elem, count) -> str:
        made = self.scratch(typ)
        if self._is_zero(e.args[0]):
            self.put(typ, EMPTY, made)
            return made
        value = self.lower_expr(e.args[0])
        self.put(elem, value, made)
        if count > 1:
            with self.count_loop("fill_", "1", str(count), "f") as i:
                self.put(elem, self.duplicate(made, elem) if self.owns(elem) else value, self.item(elem, made, i))
        return made

    def _lower_builtin_method(self, e: MethodCall, binfo: dict, typ: str) -> str:
        kind = binfo.get("kind")
        if kind == "slice_view":
            self.fail(f"{e.name} result is a Slice; use it in a slice context", e)
        if kind.startswith("slice_"):
            return self._lower_slice_method(e, binfo, kind)
        if kind in ("vec_swap", "vec_reverse", "vec_sort"):  # these know where a list lies, whoever holds it
            data, ln = self.list_parts(e.obj)
            return self._lower_swap(e, binfo["elem"], data, ln) if kind == "vec_swap" else \
                self._lower_reverse(binfo["elem"], data, ln) if kind == "vec_reverse" else self._lower_sort(binfo["elem"], data, ln)
        dp = self.address(e.obj)
        if kind in ("vec_clone", "deep_clone"):
            return self.duplicate(dp, typ)
        if kind.startswith("vec_"):
            return self._lower_vec_method(e, binfo, typ, kind, dp)
        if kind.startswith("arena_"):
            return self._lower_arena_method(e, kind, dp)
        self.fail(f"unsupported builtin method kind '{kind}'", e)

    def _lower_slice_method(self, e, binfo, kind):
        elem = binfo.get("elem")
        ptr, ln = self.lower_slice_value(e.obj)
        if kind in ("slice_first", "slice_last"):
            return self._lower_slice_first(binfo, kind, elem, ptr, ln)
        if kind == "slice_swap":
            return self._lower_swap(e, elem, ptr, ln)
        if kind == "slice_fill":
            return self._lower_slice_fill(e, elem, ptr, ln)
        if kind == "slice_copy_from_slice":
            sptr, sln = self.lower_slice_value(e.args[0])
            eq = self.let(f"icmp eq i64 {ln}, {sln}")
            self.guard_ok_if(eq, "slice bounds mismatch", e)
            esz, _ = self.elem_size_align(elem)
            nbytes = self.let(f"mul i64 {ln}, {esz}")
            self.emit(f"call void @llvm.memmove.p0.p0.i64(ptr {ptr}, ptr {sptr}, i64 {nbytes}, i1 false)")
            return ""

    def _lower_slice_first(self, binfo, kind, elem, ptr, ln):
        opt_t = binfo["opt_type"]
        empty = self.let(f"icmp eq i64 {ln}, 0")
        l_some, l_none, l_end = (self.fresh_label("sl_" + part) for part in ("some", "none", "end"))
        out = self.scratch(opt_t)
        self.terminate(f"br i1 {empty}, label %{l_none}, label %{l_some}")
        self.start_block(l_none)
        self.put(opt_t, self.pack_enum(opt_t, 1, []), out)
        self.terminate(f"br label %{l_end}")
        self.start_block(l_some)
        i = "0" if kind == "slice_first" else self.let(f"sub i64 {ln}, 1")
        self.put(opt_t, self.pack_enum(opt_t, 0, [(elem, self.duplicate(self.item(elem, ptr, i), elem))]), out)
        self.terminate(f"br label %{l_end}")
        self.start_block(l_end)
        return self.get(opt_t, out)

    def item(self, elem, start, i) -> str:
        """The address of the i-th element of a list that begins at `start`."""
        return self.let(f"getelementptr inbounds {self.ll_type(elem)}, ptr {start}, i64 {i}", "gep")

    def _swap_items(self, elem, a, b):
        x, y = self.get(elem, a), self.get(elem, b)
        self.put(elem, y, a)
        self.put(elem, x, b)

    def _lower_swap(self, e, elem, data, ln):
        iv, jv = (self.lower_expr(x) for x in e.args)
        ok1 = self.let(f"icmp ult i64 {iv}, {ln}")
        ok2 = self.let(f"icmp ult i64 {jv}, {ln}")
        self.guard_ok_if(self.let(f"and i1 {ok1}, {ok2}"), "index out of bounds", e)
        self._swap_items(elem, self.item(elem, data, iv), self.item(elem, data, jv))
        return ""

    def _lower_slice_fill(self, e, elem, ptr, ln):
        val = self.lower_expr(e.args[0])
        with self.count_loop("sfill_", "0", ln, "f") as idx:
            self.put(elem, val, self.item(elem, ptr, idx))
        return ""

    def _lower_vec_method(self, e, binfo, typ, kind, dp):
        elem = binfo.get("elem")
        if self.clear is not None and e.node_id in self.clear.pushes:
            return self.push_in_room(e, elem)
        vt = vec_ll_type(elem)
        gdata = self._gep_field(vt, dp, 0)
        glen = self._gep_field(vt, dp, 1)
        gcap = self._gep_field(vt, dp, 2)
        if kind in ("vec_try_pop", "vec_swap_remove", "vec_truncate"):
            return self._lower_vec_try_pop(e, typ, kind, dp, elem, gdata, glen)
        if kind == "vec_reserve":
            return self._lower_vec_reserve(e, elem, gdata, gcap)
        if kind == "vec_push":
            return self._lower_vec_push(e, elem, gdata, glen, gcap)
        if kind == "vec_pop":
            return self._lower_vec_pop(elem, gdata, glen)
        if kind == "vec_clear":
            if self.owns(elem):
                data = self.let(f"load ptr, ptr {gdata}, align 8")
                ln = self.let(f"load i64, ptr {glen}, align 8")
                from .glue import glue
                self.emit(f"call void @slots_apply(ptr {data}, i64 {ln}, i64 {self.elem_size_align(elem)[0]}, ptr {glue(self,elem)})")
            self.emit(f"store i64 0, ptr {glen}, align 8")
            return ""
        if kind == "vec_capacity":
            out = self.let(f"load i64, ptr {gcap}, align 8")
            return out
        if kind == "vec_resize":
            return self._lower_vec_resize(e, elem, gdata, glen, gcap)
        if kind == "vec_extend_from_slice":
            return self._lower_vec_extend_from_slice(e, elem, gdata, glen, gcap)

    def _lower_sort(self, elem, data, ln):
        from .glue import less_glue, sort_call, sort_numbers
        from sema.facts.natural import NUMBERS
        if elem in NUMBERS:
            sort_numbers(self, elem, data, ln)
        else:
            sort_call(self, f"@__kaelo_vec_sort_{elem}", less_glue(self, elem), self.ll_type(elem), self.align_of(elem), data, ln,
                      self.elem_size_align(elem)[0])
        return ""

    def _lower_vec_try_pop(self, e, typ, kind, dp, elem, gdata, glen):
        from .glue import glue
        stride = self.elem_size_align(elem)[0]
        if kind == "vec_truncate":
            n = self.lower_expr(e.args[0])
            self.emit(f"call void @vec_truncate(ptr {dp}, i64 {n}, i64 {stride}, ptr {glue(self,elem)})")
            return ""
        idx = self.lower_expr(e.args[0]) if e.args else None
        n = self.load("i64", glen, 8)
        if idx is None:
            out = self.variant(typ, 1)
            empty = self.let(f"icmp eq i64 {n}, 0")
            take, done = self.fresh_label("take"), self.fresh_label("done")
            self.terminate(f"br i1 {empty}, label %{done}, label %{take}")
            self.start_block(take)
        else:
            self.guard_fail_if(self.let(f"icmp uge i64 {idx}, {n}"), "index out of bounds", e)
        last = self.let(f"sub i64 {n}, 1")
        self.store("i64", last, glen, 8)
        data = self.load("ptr", gdata, 8)
        v = self.get(elem, self.item(elem, data, last))
        if idx is not None:
            p = self.item(elem, data, idx)
            result = self.get(elem, p)
            self.put(elem, v, p)
            return result
        self.put(typ, self.pack_enum(typ, 0, [(elem, v)]), out)
        self.terminate(f"br label %{done}")
        self.start_block(done)
        return self.get(typ, out)

    def _lower_vec_reserve(self, e, elem, gdata, gcap):
        minimum = self.lower_expr(e.args[0])
        cap = self.load("i64", gcap, 8)
        grow, done = self.fresh_label("reserve"), self.fresh_label("reserve_done")
        need = self.let(f"icmp ugt i64 {minimum}, {cap}")
        self.terminate(f"br i1 {need}, label %{grow}, label %{done}")
        self.start_block(grow)
        size, _ = self.elem_size_align(elem)
        self._set_capacity(minimum, size, gdata, gcap)
        self.terminate(f"br label %{done}")
        self.start_block(done)
        return ""

    def _lower_vec_push(self, e, elem, gdata, glen, gcap):
        val = self.lower_expr(e.args[0])
        data = self.let(f"load ptr, ptr {gdata}, align 8")
        ln = self.let(f"load i64, ptr {glen}, align 8")
        cap = self.let(f"load i64, ptr {gcap}, align 8")
        need = self.let(f"icmp uge i64 {ln}, {cap}")
        l_grow = self.fresh_label("vec_grow")
        l_after = self.fresh_label("vec_after")
        self.terminate(f"br i1 {need}, label %{l_grow}, label %{l_after}")
        self.start_block(l_grow)
        newcap = self._lower_grow_cap(cap)
        size, _al = self.elem_size_align(elem)
        if size > 1:
            lim = U64_MAX // size
            ov = self.let(f"icmp ugt i64 {newcap}, {lim}")
            self.guard_fail_if(ov, "out of memory")
            bytes_ = self.let(f"mul i64 {newcap}, {size}")
        else:
            bytes_ = newcap
        newdata = self._lower_resize_buffer(data, bytes_)
        self.emit(f"store ptr {newdata}, ptr {gdata}, align 8")
        self.emit(f"store i64 {newcap}, ptr {gcap}, align 8")
        self.terminate(f"br label %{l_after}")
        self.start_block(l_after)
        data2 = self.let(f"load ptr, ptr {gdata}, align 8")
        ln2 = self.let(f"load i64, ptr {glen}, align 8")
        self.put(elem, val, self.item(elem, data2, ln2))
        ln3 = self.let(f"add i64 {ln2}, 1")
        self.emit(f"store i64 {ln3}, ptr {glen}, align 8")
        return ""

    def _lower_vec_pop(self, elem, gdata, glen):
        ln = self.let(f"load i64, ptr {glen}, align 8")
        zero = self.let(f"icmp eq i64 {ln}, 0")
        self.guard_fail_if(zero, "pop from an empty list")
        nlen = self.let(f"sub i64 {ln}, 1")
        self.emit(f"store i64 {nlen}, ptr {glen}, align 8")
        return self.get(elem, self.item(elem, self.load("ptr", gdata, 8), nlen))

    def _lower_vec_resize(self, e, elem, gdata, glen, gcap):
        esz, _ = self.elem_size_align(elem)
        new_len = self.lower_expr(e.args[0])
        fill_v = self.lower_expr(e.args[1])
        fill_slot = self.at(elem, fill_v) if self.owns(elem) else None
        cur_len = self.load("i64", glen, 8)
        is_shrink = self.let(f"icmp ult i64 {new_len}, {cur_len}")
        l_sh = self.fresh_label("vrs_sh"); l_gr = self.fresh_label("vrs_gr"); l_done = self.fresh_label("vrs_done")
        self.terminate(f"br i1 {is_shrink}, label %{l_sh}, label %{l_gr}")
        self.start_block(l_sh)
        if self.owns(elem):
            data_s = self.load("ptr", gdata, 8)
            with self.count_loop("vrs_s", new_len, cur_len, "s") as si:
                self._drop_slot_ptr(self.item(elem, data_s, si), elem)
            self._drop_slot_ptr(fill_slot, elem)
        self.emit(f"store i64 {new_len}, ptr {glen}, align 8")
        self.terminate(f"br label %{l_done}")
        self.start_block(l_gr)
        is_eq = self.let(f"icmp eq i64 {new_len}, {cur_len}")
        l_eq = self.fresh_label("vrs_eq"); l_add = self.fresh_label("vrs_add")
        self.terminate(f"br i1 {is_eq}, label %{l_eq}, label %{l_add}")
        self.start_block(l_eq)
        if self.owns(elem):
            self._drop_slot_ptr(fill_slot, elem)
        self.terminate(f"br label %{l_done}")
        self.start_block(l_add)
        cap_g = self.load("i64", gcap, 8)
        zero_lit = (elem in PRIMITIVES and isinstance(e.args[1], Lit)
                    and (e.args[1].value == 0 and not isinstance(e.args[1].value, float)
                         or isinstance(e.args[1].value, float) and e.args[1].value == 0.0 and math.copysign(1.0, e.args[1].value) > 0))
        if zero_lit:
            fresh = self.let(f"icmp eq i64 {cap_g}, 0")
            l_zero = self.fresh_label("vrs_zero"); l_norm = self.fresh_label("vrs_norm")
            self.terminate(f"br i1 {fresh}, label %{l_zero}, label %{l_norm}")
            self.start_block(l_zero)
            if esz > 1:
                ov = self.let(f"icmp ugt i64 {new_len}, {U64_MAX // esz}")
                self.guard_fail_if(ov, "out of memory")
                zbytes = self.let(f"mul i64 {new_len}, {esz}")
            else:
                zbytes = new_len
            zp = self.let(f"call ptr @kaelort_alloc_zero(i64 {zbytes})", "zbuf")
            self.store("ptr", zp, gdata, 8)
            self.store("i64", new_len, gcap, 8)
            self.store("i64", new_len, glen, 8)
            self.terminate(f"br label %{l_done}")
            self.start_block(l_norm)
        need_r = self.let(f"icmp ugt i64 {new_len}, {cap_g}")
        l_ra = self.fresh_label("vrs_ra"); l_rf = self.fresh_label("vrs_rf")
        self.terminate(f"br i1 {need_r}, label %{l_ra}, label %{l_rf}")
        self.start_block(l_ra)
        self._set_capacity(new_len, esz, gdata, gcap)
        self.terminate(f"br label %{l_rf}")
        self.start_block(l_rf)
        data_f = self.load("ptr", gdata, 8)
        with self.count_loop("vrs_f", cur_len, new_len, "f") as fi:
            self.put(elem, self.duplicate(fill_slot, elem) if fill_slot else fill_v, self.item(elem, data_f, fi))
        if self.owns(elem):
            self._drop_slot_ptr(fill_slot, elem)
        self.emit(f"store i64 {new_len}, ptr {glen}, align 8")
        self.terminate(f"br label %{l_done}")
        self.start_block(l_done)
        return ""

    def _lower_reverse(self, elem, data, ln):
        has2 = self.let(f"icmp ugt i64 {ln}, 1")
        l_go = self.fresh_label("vrev_go"); l_c = self.fresh_label("vrev_c")
        l_b = self.fresh_label("vrev_b"); l_e = self.fresh_label("vrev_e")
        self.terminate(f"br i1 {has2}, label %{l_go}, label %{l_e}")
        self.start_block(l_go)
        hi0 = self.let(f"sub i64 {ln}, 1")
        self.terminate(f"br label %{l_c}")
        self.start_block(l_c)
        lo = self.fresh_tmp("rlo"); hi = self.fresh_tmp("rhi")
        lon = self.fresh_tmp("rlon"); hin = self.fresh_tmp("rhin")
        self.emit(f"{lo} = phi i64 [ 0, %{l_go} ], [ {lon}, %{l_b} ]")
        self.emit(f"{hi} = phi i64 [ {hi0}, %{l_go} ], [ {hin}, %{l_b} ]")
        cmp_v = self.let(f"icmp ult i64 {lo}, {hi}")
        self.terminate(f"br i1 {cmp_v}, label %{l_b}, label %{l_e}")
        self.start_block(l_b)
        self._swap_items(elem, self.item(elem, data, lo), self.item(elem, data, hi))
        self.emit(f"{lon} = add i64 {lo}, 1")
        self.emit(f"{hin} = sub i64 {hi}, 1")
        self.terminate(f"br label %{l_c}")
        self.start_block(l_e)
        return ""

    def _lower_vec_extend_from_slice(self, e, elem, gdata, glen, gcap):
        esz, _ = self.elem_size_align(elem)
        sptr, sln = self.lower_slice_value(e.args[0])
        has_s = self.let(f"icmp ugt i64 {sln}, 0")
        l_go = self.fresh_label("vext_go"); l_done = self.fresh_label("vext_done")
        self.terminate(f"br i1 {has_s}, label %{l_go}, label %{l_done}")
        self.start_block(l_go)
        cur_len = self.load("i64", glen, 8)
        cur_cap = self.load("i64", gcap, 8)
        new_len = self.let(f"add i64 {cur_len}, {sln}")
        ov1 = self.let(f"icmp ult i64 {new_len}, {cur_len}")
        self.guard_fail_if(ov1, "out of memory")
        need_g = self.let(f"icmp ugt i64 {new_len}, {cur_cap}")
        l_ra = self.fresh_label("vext_ra"); l_cp = self.fresh_label("vext_cp")
        self.terminate(f"br i1 {need_g}, label %{l_ra}, label %{l_cp}")
        self.start_block(l_ra)
        # Grow at least twofold so repeated extends stay amortised O(1).
        dbl = self.let(f"shl i64 {cur_cap}, 1")
        empty = self.let(f"icmp eq i64 {cur_cap}, 0")
        least = self.let(f"select i1 {empty}, i64 4, i64 {dbl}")
        bigger = self.let(f"icmp ugt i64 {new_len}, {least}")
        new_cap = self.let(f"select i1 {bigger}, i64 {new_len}, i64 {least}")
        self._set_capacity(new_cap, esz, gdata, gcap)
        self.terminate(f"br label %{l_cp}")
        self.start_block(l_cp)
        dst_base = self.load("ptr", gdata, 8)
        dst_p = self.item(elem, dst_base, cur_len)
        if self.owns(elem):
            with self.count_loop("ves_", "0", sln, "e") as ei:
                self.put(elem, self.duplicate(self.item(elem, sptr, ei), elem), self.item(elem, dst_p, ei))
        else:
            cbytes = self.let(f"mul i64 {sln}, {esz}")
            self.emit(f"call void @llvm.memmove.p0.p0.i64(ptr {dst_p}, ptr {sptr}, i64 {cbytes}, i1 false)")
        self.emit(f"store i64 {new_len}, ptr {glen}, align 8")
        self.terminate(f"br label %{l_done}")
        self.start_block(l_done)
        return ""

    def _lower_arena_method(self, e, kind, dp):
        at = "%arena"
        gused = self._gep_field(at, dp, 1)
        gcap = self._gep_field(at, dp, 2)
        if kind == "arena_mark":
            out = self.let(f"load i64, ptr {gused}, align 8")
            return out
        if kind == "arena_rewind":
            mark = self.lower_expr(e.args[0])
            used = self.let(f"load i64, ptr {gused}, align 8")
            over = self.let(f"icmp ugt i64 {mark}, {used}")
            self.guard_fail_if(over, "arena rewind mark out of bounds", e)
            self.emit(f"store i64 {mark}, ptr {gused}, align 8")
            return ""
        if kind == "arena_reset":
            self.emit(f"store i64 0, ptr {gused}, align 8")
            return ""
        if kind == "arena_used":
            out = self.let(f"load i64, ptr {gused}, align 8")
            return out
        if kind == "arena_capacity":
            out = self.let(f"load i64, ptr {gcap}, align 8")
            return out
        if kind == "arena_alloc":
            self.fail("arena.alloc[T] returns a Slice; use it in a slice context", e)

    def lower_method(self, e: MethodCall) -> str:
        return lower_number(self, e.name, self.tf.expr_types[e.obj.node_id], [self.lower_expr(x) for x in (e.obj, *e.args)], e)

    @contextmanager
    def held(self, value, typ, *later):
        """While the `later` expressions are evaluated, `value` is freed if one of them leaves."""
        pending = self.drop_scopes[-1]
        depth = len(pending)
        if self.owns(typ) and any(map(may_leave, later)):
            pending.append((self.at(typ, value), typ))
        try:
            yield
        finally:
            del pending[depth:]

    def lower_operands(self, exprs, lower=None, borrowed=()) -> list:
        """Evaluate in order; owned results are dropped if a later operand leaves."""
        pending = self.drop_scopes[-1]
        depth, values = len(pending), []
        for i, e in enumerate(exprs):
            v = (lower or self.lower_expr)(e)
            values.append(v)
            t = self.tf.expr_types.get(e.node_id)
            if t and self.owns(t) and not isinstance(e, InOutArg) and i not in borrowed and any(map(may_leave, exprs[i + 1:])):
                pending.append((self.at(t, v), t))
        del pending[depth:]
        return values

    def _call_function(self, raw, args, e) -> str:
        fn = raw.ast
        params = {id(a): p for a, p in zip(args, fn.params)}

        def stays(arg) -> bool:
            """The place `arg` keeps its value until the call is over, so the callee can read it there."""
            plain = (Var, Lit, Field, Index, TupleIndex, Binary, Compare, Unary, Cast)
            return isinstance(arg, (Var, Field, Index, TupleIndex)) and not any(p.mode == "inout" for p in fn.params) and all(
                isinstance(x, plain) for a in args for x in walk(a))

        def lower(arg):
            param = params[id(arg)]
            pt = raw.param_types.get(param.node_id, param.type)
            if slice_elem(pt) is not None:
                return self.lower_slice_value(arg)
            if param.mode == READ:
                return read(self, arg)
            if param.mode == "inout":
                return self.address(arg)
            return self.address(arg) if self.in_memory(pt) and not self.owns(pt) and stays(arg) else self.lower_expr(arg)

        args_ir: list[str] = []
        borrowed = [i for i, p in enumerate(fn.params) if p.mode in (READ, "inout")]
        for param, v in zip(fn.params, self.lower_operands(args, lower, borrowed)):
            pt = raw.param_types.get(param.node_id, param.type)
            if isinstance(v, tuple):
                args_ir += [f"ptr {v[0]}", f"i64 {v[1]}"]
            else:
                args_ir.append(f"ptr {v}" if param.mode == "inout" else f"{self.register(pt)} {c_ext(pt)}{v}")
        if self.is_told(raw):
            args_ir.append(f"ptr {self.caller_of(e)}")
        return self._emit_call(self.internal_symbol(raw.canonical_name or fn.name, self.needs_c_wrapper(raw)),
                               fn.return_type, args_ir)

    def _emit_call(self, callee, ret_t, args_ir) -> str:
        if ret_t in (None, "void"):
            self.emit(f"call void {callee}({', '.join(args_ir)})")
            return ""
        if self.in_memory(ret_t):  # the callee writes its result there
            out = self.scratch(ret_t)
            self.emit(f"call void {callee}({', '.join([f'ptr {out}', *args_ir])})")
            return out
        return self.let(f"call {c_ext(ret_t)}{self.ll_type(ret_t)} {callee}({', '.join(args_ir)})")

    def lower_method_call(self, e: MethodCall, minfo: dict) -> str:
        raw = self.typed.functions.get(minfo["callee"])
        if raw is None:
            self.fail(f"unknown method target '{minfo['callee']}'", e)
        return self._call_function(raw, (e.obj, *e.args), e)

    def lower_user_call(self, e: Call) -> str:
        fpc = self.tf.fn_ptr_calls.get(e.node_id)
        if fpc and fpc.get("kind") == "indirect":
            loc = self.vars[fpc["decl"]]
            fp = self.load("ptr", loc.name, 8) if loc.kind in ("slot", "ref") else loc.name
            isnull = self.let(f"icmp eq ptr {fp}, null", "cbnull")
            self.guard_fail_if(isnull)
            values = self.lower_operands(e.args)
            return self._emit_call(fp, fpc["ret"], [f"{self.register(t)} {c_ext(t)}{v}"
                                                    for t, v in zip(fpc["params"], values)])
        ex_name = self.tf.extern_calls.get(e.node_id)
        if ex_name is not None:
            ex = self.typed.externs[ex_name]
            return self._lower_extern_c_call(ex_name, ex, e.args)
        raw = self.typed.functions.get(self.tf.call_targets.get(e.node_id))
        if raw is None:
            self.fail(f"unknown function '{e.name}'", e)
        return self._call_function(raw, e.args, e)
