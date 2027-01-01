"""LLVM lowering dispatch for every builtin operation kind.

`CODEGEN_BUILTIN_OPS` is the executable half of `core.ops.BUILTIN_OPS`: every kind is
lowered by one registered handler, and unknown kinds fail at import time.
"""
from __future__ import annotations

from core.ops import BUILTIN_OPS
from core.tree import Lit
from core.types import args_of, is_a, made
from codegen.library import CODEGEN_LIB_OPS, read
from .base import VarLoc, vec_ll_type


def cg_constant(g, e, info, typ):
    if is_a(typ, "Array"):
        return g._constant_list(info["value"], args_of(typ)[0])
    if is_a(typ, "Slice"):
        elem = args_of(typ)[0]
        return g._constant_list(info["value"], elem), str(len(info["value"]))
    lit = Lit(span=e.span, node_id=e.node_id, value=info["value"])
    if typ == "Str":
        return CODEGEN_LIB_OPS["lib_literal"](g, lit, dict(info, kind="lib_literal"), typ)
    return g._lower_literal(lit, typ)


def cg_vec_new(g, e, info, typ):
    elem = info["elem"]
    size, _align = g.elem_size_align(elem)
    if info.get("has_capacity"):
        capv = g.lower_expr(e.args[0])
        data = g._lower_alloc_capacity(capv, size)
    else:
        capv = "0"
        data = "null"
    return g.list_value(made("Vec", elem), data, "0", capv)


def cg_arena_new(g, e, info, typ):
    if info.get("has_capacity"):
        capv = g.lower_expr(e.args[0])
    else:
        capv = "4096"
    if capv == "4096":
        base = g.let("call ptr @kaelort_alloc(i64 4096)", "arena_base")
    else:
        base = g._lower_alloc_capacity(capv, 1)
    return g.list_value("Arena", base, "0", capv)


def cg_array_of(g, e, info, typ):
    return g.whole(typ, [(info["elem"], v) for v in g.lower_operands(e.args)])


def cg_array_fill(g, e, info, typ):
    return g._lower_array_fill(e, typ, info["elem"], info["len"])


# ---- slices ----

def cg_slice_view(g, e, info, typ):
    if info.get("full"):
        return g.list_parts(e.obj)
    lo_node, hi_node = e.args
    bp, bl = g.list_parts(e.obj)
    lo = g.lower_expr(lo_node)
    hi = g.lower_expr(hi_node)
    g.record_builtin_guard_decision(e, "slice_view")
    ok1 = g.let(f"icmp ule i64 {lo}, {hi}")
    ok2 = g.let(f"icmp ule i64 {hi}, {bl}")
    ok = g.let(f"and i1 {ok1}, {ok2}")
    g.guard_ok_if(ok, "slice bounds out of range", e)
    elem = info.get("elem")
    p = g.let(f"getelementptr inbounds {g.ll_type(elem)}, ptr {bp}, i64 {lo}", "sptr")
    ln = g.let(f"sub i64 {hi}, {lo}", "slen")
    return p, ln


def cg_arena_alloc(g, e, info, typ):
    return g._lower_arena_alloc(e, info)


def cg_cptr_to_slice(g, e, info, typ):
    ptr, n = (g.lower_expr(a) for a in e.args)
    some = g._op(f"icmp ne i64 {n}, 0")
    g.guard_fail_if(g._op(f"and i1 {g.pointer_null(ptr)}, {some}"), "nothing lies behind this pointer: it is None", e)
    return ptr, n


def cg_as_bytes(g, e, info, typ):
    th = read(g, e.obj)
    tp = g.let(f"inttoptr i64 {th} to ptr", "tb")
    ln = g.load("i64", tp, 8)
    gp = g.let(f"getelementptr inbounds i8, ptr {tp}, i64 16", "tbp")
    bp = g.load("ptr", gp, 8)
    return bp, ln


def cg_slice_first_last(g, e, info, typ):
    elem = info["elem"]
    ptr, ln = g.lower_slice_value(e.obj)
    return g._lower_slice_first(info, "slice_first" if info["kind"] == "slice_first" else "slice_last", elem, ptr, ln)


def cg_slice_swap(g, e, info, typ):
    ptr, ln = g.lower_slice_value(e.obj)
    g.record_builtin_guard_decision(e, "slice_swap")
    return g._lower_swap(e, info["elem"], ptr, ln)


def cg_slice_fill(g, e, info, typ):
    ptr, ln = g.lower_slice_value(e.obj)
    return g._lower_slice_fill(e, info["elem"], ptr, ln)


def cg_slice_copy(g, e, info, typ):
    elem = info["elem"]
    ptr, ln = g.lower_slice_value(e.obj)
    sptr, sln = g.lower_slice_value(e.args[0])
    eq = g.let(f"icmp eq i64 {ln}, {sln}")
    g.record_builtin_guard_decision(e, "slice_copy_from_slice")
    g.guard_ok_if(eq, "slice bounds mismatch", e)
    esz, _ = g.elem_size_align(elem)
    nbytes = g.let(f"mul i64 {ln}, {esz}")
    g.emit(f"call void @llvm.memmove.p0.p0.i64(ptr {ptr}, ptr {sptr}, i64 {nbytes}, i1 false)")
    return ""


# ---- vectors ----

def _vec_mem(g, e, info):
    dp = g.address(e.obj)
    vt = vec_ll_type(info["elem"])
    gdata = g._gep_field(vt, dp, 0)
    glen = g._gep_field(vt, dp, 1)
    gcap = g._gep_field(vt, dp, 2)
    return dp, gdata, glen, gcap


def cg_vec_swap(g, e, info, typ):
    data, ln = g.list_parts(e.obj)
    g.record_builtin_guard_decision(e, "vec_swap")
    return g._lower_swap(e, info["elem"], data, ln)


def cg_vec_reverse(g, e, info, typ):
    data, ln = g.list_parts(e.obj)
    return g._lower_reverse(info["elem"], data, ln)


def cg_vec_sort(g, e, info, typ):
    data, ln = g.list_parts(e.obj)
    return g._lower_sort(info["elem"], data, ln)


def cg_clone(g, e, info, typ):
    return g.duplicate(g.address(e.obj), typ)


def cg_vec_try_pop(g, e, info, typ):
    dp, gdata, glen, _gcap = _vec_mem(g, e, info)
    if info.get("kind") == "vec_swap_remove":
        g.record_builtin_guard_decision(e, "vec_swap_remove")
    return g._lower_vec_try_pop(e, typ, info["kind"], dp, info["elem"], gdata, glen)


def cg_vec_reserve(g, e, info, typ):
    _dp, gdata, _glen, gcap = _vec_mem(g, e, info)
    return g._lower_vec_reserve(e, info["elem"], gdata, gcap)


def cg_vec_push(g, e, info, typ):
    elem = info["elem"]
    if g.clear is not None and e.node_id in g.clear.pushes:
        return g.push_in_room(e, elem)
    _dp, gdata, glen, gcap = _vec_mem(g, e, info)
    return g._lower_vec_push(e, elem, gdata, glen, gcap)


def cg_vec_pop(g, e, info, typ):
    _dp, gdata, glen, _gcap = _vec_mem(g, e, info)
    return g._lower_vec_pop(info["elem"], gdata, glen)


def cg_vec_clear(g, e, info, typ):
    _dp, gdata, glen, _gcap = _vec_mem(g, e, info)
    elem = info["elem"]
    if g.owns(elem):
        data = g.let(f"load ptr, ptr {gdata}, align 8")
        ln = g.let(f"load i64, ptr {glen}, align 8")
        from .glue import glue
        g.emit(f"call void @slots_apply(ptr {data}, i64 {ln}, i64 {g.elem_size_align(elem)[0]}, ptr {glue(g, elem)})")
    g.emit(f"store i64 0, ptr {glen}, align 8")
    return ""


def cg_vec_capacity(g, e, info, typ):
    _dp, _gdata, _glen, gcap = _vec_mem(g, e, info)
    return g.let(f"load i64, ptr {gcap}, align 8")


def cg_vec_resize(g, e, info, typ):
    _dp, gdata, glen, gcap = _vec_mem(g, e, info)
    return g._lower_vec_resize(e, info["elem"], gdata, glen, gcap)


def cg_vec_extend(g, e, info, typ):
    _dp, gdata, glen, gcap = _vec_mem(g, e, info)
    return g._lower_vec_extend_from_slice(e, info["elem"], gdata, glen, gcap)


# ---- arenas ----

def cg_arena_method(kind):
    def handler(g, e, info, typ):
        return g._lower_arena_method(e, kind, g.address(e.obj))
    return handler


# ---- split_at and map_slot (context markers with their own consumer sites) ----

def cg_split_at(g, s, info, typ):
    tl = g.tf.tuple_lets.get(s.node_id)
    base_expr, mid_expr = s.value.args
    bp, bl = g.list_parts(base_expr)
    mid = g.lower_expr(mid_expr)
    ok = g.let(f"icmp ule i64 {mid}, {bl}")
    g.guard_ok_if(ok)
    elem = tl.get("elem")
    rp = g.item(elem, bp, mid)
    rl = g.let(f"sub i64 {bl}, {mid}", "rlen")
    ld = tl["left_decl"]
    rd = tl["right_decl"]
    g.emit(f"store ptr {bp}, ptr %sp_{ld}, align 8")
    g.emit(f"store i64 {mid}, ptr %sl_{ld}, align 8")
    g.emit(f"store ptr {rp}, ptr %sp_{rd}, align 8")
    g.emit(f"store i64 {rl}, ptr %sl_{rd}, align 8")
    g.vars[ld] = VarLoc("slice_slot", made("Slice", elem))
    g.vars[rd] = VarLoc("slice_slot", made("Slice", elem))
    return ""


def cg_map_slot(g, e, info, typ):
    from codegen.library import map_item
    return map_item(g, e, typ, slot=True)


CODEGEN_BUILTIN_OPS = {
    **CODEGEN_LIB_OPS,
    "constant": cg_constant,
    "array_of": cg_array_of,
    "array_fill": cg_array_fill,
    "slice_view": cg_slice_view,
    "arena_alloc": cg_arena_alloc,
    "slice_first": cg_slice_first_last,
    "slice_last": cg_slice_first_last,
    "slice_swap": cg_slice_swap,
    "slice_fill": cg_slice_fill,
    "slice_copy_from_slice": cg_slice_copy,
    "vec_new": cg_vec_new,
    "arena_new": cg_arena_new,
    "vec_swap": cg_vec_swap,
    "vec_reverse": cg_vec_reverse,
    "vec_sort": cg_vec_sort,
    "vec_clone": cg_clone,
    "deep_clone": cg_clone,
    "vec_try_pop": cg_vec_try_pop,
    "vec_truncate": cg_vec_try_pop,
    "vec_swap_remove": cg_vec_try_pop,
    "vec_reserve": cg_vec_reserve,
    "vec_push": cg_vec_push,
    "vec_pop": cg_vec_pop,
    "vec_clear": cg_vec_clear,
    "vec_capacity": cg_vec_capacity,
    "vec_resize": cg_vec_resize,
    "vec_extend_from_slice": cg_vec_extend,
    "arena_mark": cg_arena_method("arena_mark"),
    "arena_rewind": cg_arena_method("arena_rewind"),
    "arena_reset": cg_arena_method("arena_reset"),
    "arena_used": cg_arena_method("arena_used"),
    "arena_capacity": cg_arena_method("arena_capacity"),
    "split_at": cg_split_at,
    "map_slot": cg_map_slot,
    "lib_cptr_to_slice": cg_cptr_to_slice,
    "lib_as_bytes": cg_as_bytes,
}
# overrides above replace the two slice-producing library stubs too
if set(CODEGEN_BUILTIN_OPS) != set(BUILTIN_OPS):
    raise RuntimeError(f"codegen builtin registry drift: missing={sorted(set(BUILTIN_OPS) - set(CODEGEN_BUILTIN_OPS))} extra={sorted(set(CODEGEN_BUILTIN_OPS) - set(BUILTIN_OPS))}")

_SLICE_RESULT_KINDS = frozenset(("slice_view", "arena_alloc", "lib_as_bytes", "lib_cptr_to_slice", "constant"))


def lower_builtin(g, e, info, typ):
    """Lower one builtin expression; slice-producing handlers return `(ptr, len)` and are joined here."""
    result = CODEGEN_BUILTIN_OPS[info["kind"]](g, e, info, typ)
    return g._join_slice(result) if isinstance(result, tuple) else result


def lower_slice_builtin(g, e, info, typ):
    """Lower a builtin expression whose value is consumed as a slice `(ptr, len)` pair."""
    result = CODEGEN_BUILTIN_OPS[info["kind"]](g, e, info, typ)
    if not isinstance(result, tuple):
        raise AssertionError(f"{info['kind']} is not a slice-producing builtin")
    return result
