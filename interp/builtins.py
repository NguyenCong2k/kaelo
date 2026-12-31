"""Interpreter dispatch for every builtin operation kind.

`INTERP_BUILTIN_OPS` is the executable half of `core.ops.BUILTIN_OPS`: every kind has one
handler here, and the interpreter never guesses an operation from its name.
"""
from __future__ import annotations

from core.ops import BUILTIN_OPS
from core.types import args_of, is_a, is_fn_ptr_type, is_ptr
from interp.library import INTERP_LIB_OPS, REACHES_OUT


def _eval_args(vm, e, tf, env):
    on = (e.obj,) if hasattr(e, "obj") else ()
    args = vm.eval_all((*on, *getattr(e, "args", ())), tf, env)
    obj = args.pop(0) if on else None
    return obj, args


# ---- expressions and methods ----

def eval_constant(vm, e, tf, env, bi):
    from interp.machine import SliceView
    typ = tf.expr_types[e.node_id]
    if is_a(typ, "Slice"):
        # Node ids are local to a syntax tree. Scope each view to its typed function.
        key = (tf.canonical_name, e.node_id)
        view = vm._constant_views.get(key)
        if view is None:
            def cell(x):
                return tuple(map(cell, x)) if isinstance(x, tuple) else x.encode("utf-8") if isinstance(x, str) else x
            data = list(map(cell, bi["value"]))
            view = vm._constant_views[key] = SliceView(data, 0, len(data), args_of(typ)[0])
        return view
    if is_ptr(typ) or is_fn_ptr_type(typ):
        return bi["value"] or None
    return bi["value"].encode("utf-8") if typ == "Str" else vm._coerce(bi["value"], typ, e)


def eval_vec_new(vm, e, tf, env, bi):
    from interp.machine import _KaeloVec
    cap = int(vm.eval_expr(e.args[0], tf, env)) if bi.get("has_capacity") else 0
    return vm._resize(_KaeloVec(bi.get("elem"), cap), e)


def eval_arena_new(vm, e, tf, env, bi):
    from interp.machine import _KaeloArena
    cap = int(vm.eval_expr(e.args[0], tf, env)) if bi.get("has_capacity") else 4096
    return vm._resize(_KaeloArena(cap), e)


def eval_array_of(vm, e, tf, env, bi):
    return [vm._coerce(v, bi["elem"], e) for v in vm.eval_all(e.args, tf, env)]


def eval_array_fill(vm, e, tf, env, bi):
    item = vm._coerce(vm.eval_expr(e.args[0], tf, env), bi["elem"], e)
    return [item, *(vm.duplicate(item, e) for _ in range(1, bi["len"]))]


def eval_slice_view(vm, e, tf, env, bi):
    base = vm.eval_expr(e.obj, tf, env)
    if bi.get("full"):
        return vm._make_slice(base, 0, vm._seq_len(base), bi.get("elem"), e)
    lo = int(vm.eval_expr(e.args[0], tf, env))
    hi = int(vm.eval_expr(e.args[1], tf, env))
    return vm._make_slice(base, lo, hi, bi.get("elem"), e)


def eval_vec_reserve(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    minimum = int(vm.eval_expr(e.args[0], tf, env))
    recv.cap = max(recv.cap, minimum)
    vm._resize(recv, e)
    return None


def eval_vec_push(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    val = vm._coerce(vm.eval_expr(e.args[0], tf, env), bi.get("elem"), e)
    old_cap = recv.cap
    recv.push(val)
    if old_cap != recv.cap:
        vm._resize(recv, e)
    return None


def eval_vec_try_pop(vm, e, tf, env, bi):
    from interp.machine import EnumValue
    recv = vm.eval_expr(e.obj, tf, env)
    t = tf.expr_types[e.node_id]
    return EnumValue(t, "Some", [recv.pop()]) if recv.data else EnumValue(t, "None", [])


def eval_vec_truncate(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    n = vm.eval_expr(e.args[0], tf, env)
    vm.destroy(recv.data[n:])
    del recv.data[n:]
    return None


def eval_vec_swap_remove(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    i = vm.eval_expr(e.args[0], tf, env)
    if i >= len(recv.data):
        raise vm._runtime_error("index out of bounds", e)
    recv.data[i], recv.data[-1] = recv.data[-1], recv.data[i]
    return recv.pop()


def eval_vec_sort(vm, e, tf, env, bi):
    from interp.library import introsort, sort_numbers
    from sema.facts.natural import NUMBERS
    recv = vm.eval_expr(e.obj, tf, env)
    items = vm._items(recv)
    if bi["elem"] in NUMBERS:
        sort_numbers(items)
    else:
        introsort(items, lambda a, b: a < b)
    return None


def eval_vec_pop(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    try:
        return recv.pop()
    except IndexError:
        raise vm._runtime_error("pop from an empty list", e)


def eval_vec_clear(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    vm.destroy(recv.data)
    recv.clear()
    return None


def eval_vec_capacity(vm, e, tf, env, bi):
    return vm.eval_expr(e.obj, tf, env).cap


def eval_clone(vm, e, tf, env, bi):
    return vm.duplicate(vm.eval_expr(e.obj, tf, env), e)


def eval_vec_resize(vm, e, tf, env, bi):
    from interp.library import Text
    recv = vm.eval_expr(e.obj, tf, env)
    elem = bi.get("elem")
    new_len = int(vm.eval_expr(e.args[0], tf, env))
    val = vm._coerce(vm.eval_expr(e.args[1], tf, env), elem, e)
    cur = len(recv.data)
    if new_len < cur:
        vm.destroy(recv.data[new_len:])
        del recv.data[new_len:]
    elif new_len > cur:
        if new_len > recv.cap:
            recv.cap = new_len
            vm._resize(recv, e)
        recv.data.extend(vm.duplicate(val, e) for _ in range(cur, new_len))
    vm.destroy(val)
    return None


def eval_vec_swap(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    i = int(vm.eval_expr(e.args[0], tf, env))
    j = int(vm.eval_expr(e.args[1], tf, env))
    items = vm._items(recv)
    n = len(items)
    if i < 0 or i >= n or j < 0 or j >= n:
        raise vm._runtime_error(f"swap({i}, {j}) is out of bounds for length {n}", e)
    items[i], items[j] = items[j], items[i]
    return None


def eval_vec_reverse(vm, e, tf, env, bi):
    vm._items(vm.eval_expr(e.obj, tf, env)).reverse()
    return None


def eval_vec_extend_from_slice(vm, e, tf, env, bi):
    from interp.library import Text
    recv = vm.eval_expr(e.obj, tf, env)
    src = vm.eval_expr(e.args[0], tf, env)
    n_src = vm._seq_len(src)
    if n_src > 0:
        new_len = len(recv.data) + n_src
        if new_len > recv.cap:
            recv.cap = max(new_len, recv.cap * 2 if recv.cap else 4)
            vm._resize(recv, e)
        for idx_s in range(n_src):
            item = vm._seq_get(src, idx_s, e)
            recv.data.append(vm.duplicate(item, e))
    return None


def eval_slice_first_last(vm, e, tf, env, bi):
    from interp.machine import EnumValue
    from interp.library import Text
    recv = vm.eval_expr(e.obj, tf, env)
    opt_t = bi["opt_type"]
    n = vm._seq_len(recv)
    if n == 0:
        return EnumValue(opt_t, "None", [])
    item = vm._seq_get(recv, 0 if bi["kind"] == "slice_first" else (n - 1), e)
    val = vm.duplicate(item, e)
    return EnumValue(opt_t, "Some", [val])


def eval_slice_swap(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    i = int(vm.eval_expr(e.args[0], tf, env))
    j = int(vm.eval_expr(e.args[1], tf, env))
    n = vm._seq_len(recv)
    if i < 0 or i >= n or j < 0 or j >= n:
        raise vm._runtime_error(f"swap({i}, {j}) is out of bounds for length {n}", e)
    a = vm._copy_value(vm._seq_get(recv, i, e))
    b = vm._copy_value(vm._seq_get(recv, j, e))
    vm._seq_set(recv, i, b, e)
    vm._seq_set(recv, j, a, e)
    return None


def eval_slice_fill(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    val = vm._coerce(vm.eval_expr(e.args[0], tf, env), bi.get("elem"), e)
    n = vm._seq_len(recv)
    for idx_f in range(n):
        vm._seq_set(recv, idx_f, vm._copy_value(val), e)
    return None


def eval_slice_copy(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    src = vm.eval_expr(e.args[0], tf, env)
    n_dst = vm._seq_len(recv)
    n_src = vm._seq_len(src)
    if n_dst != n_src:
        raise vm._runtime_error(f"Slice.copy_from_slice length mismatch: dst={n_dst}, src={n_src}", e)
    snap = [vm._copy_value(vm._seq_get(src, idx_c, e)) for idx_c in range(n_src)]
    for idx_c in range(n_dst):
        vm._seq_set(recv, idx_c, snap[idx_c], e)
    return None


def eval_arena_mark(vm, e, tf, env, bi):
    return vm.eval_expr(e.obj, tf, env).mark()


def eval_arena_rewind(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    mark = int(vm.eval_expr(e.args[0], tf, env))
    try:
        recv.rewind(mark)
    except ValueError:
        raise vm._runtime_error("this mark lies behind what the Arena uses", e)
    return None


def eval_arena_reset(vm, e, tf, env, bi):
    vm.eval_expr(e.obj, tf, env).reset()
    return None


def eval_arena_alloc(vm, e, tf, env, bi):
    recv = vm.eval_expr(e.obj, tf, env)
    count = int(vm.eval_expr(e.args[0], tf, env))
    try:
        return recv.alloc(bi.get("elem"), count, vm.typed)
    except (ValueError, OverflowError):
        raise vm._runtime_error("the Arena is full", e)


def eval_arena_used(vm, e, tf, env, bi):
    return vm.eval_expr(e.obj, tf, env).used_bytes()


def eval_arena_capacity(vm, e, tf, env, bi):
    return vm.eval_expr(e.obj, tf, env).capacity()


def eval_split_at(vm, e, tf, env, bi):
    from core.tree import InOutArg
    whole, mid = e.args
    base = vm.eval_expr(whole.expr if isinstance(whole, InOutArg) else whole, tf, env)
    mid_i, size = int(vm.eval_expr(mid, tf, env)), vm._seq_len(base)
    if mid_i > size:
        raise vm._runtime_error(f"split_at mid {mid_i} out of range for length {size}", e)
    return (vm._make_slice(base, 0, mid_i, bi["elem"], e),
            vm._make_slice(base, mid_i, size, bi["elem"], e))


def eval_map_slot(vm, e, tf, env, bi):
    return vm._indexed(e, tf, env, True)


# ---- unified registry ----

INTERP_BUILTIN_OPS = {
    **INTERP_LIB_OPS,
    "constant": eval_constant,
    "array_of": eval_array_of,
    "array_fill": eval_array_fill,
    "vec_new": eval_vec_new,
    "vec_push": eval_vec_push,
    "vec_pop": eval_vec_pop,
    "vec_try_pop": eval_vec_try_pop,
    "vec_clear": eval_vec_clear,
    "vec_reserve": eval_vec_reserve,
    "vec_resize": eval_vec_resize,
    "vec_truncate": eval_vec_truncate,
    "vec_swap": eval_vec_swap,
    "vec_swap_remove": eval_vec_swap_remove,
    "vec_reverse": eval_vec_reverse,
    "vec_sort": eval_vec_sort,
    "vec_extend_from_slice": eval_vec_extend_from_slice,
    "vec_clone": eval_clone,
    "deep_clone": eval_clone,
    "vec_capacity": eval_vec_capacity,
    "slice_view": eval_slice_view,
    "slice_first": eval_slice_first_last,
    "slice_last": eval_slice_first_last,
    "slice_fill": eval_slice_fill,
    "slice_swap": eval_slice_swap,
    "slice_copy_from_slice": eval_slice_copy,
    "split_at": eval_split_at,
    "map_slot": eval_map_slot,
    "arena_new": eval_arena_new,
    "arena_alloc": eval_arena_alloc,
    "arena_mark": eval_arena_mark,
    "arena_rewind": eval_arena_rewind,
    "arena_reset": eval_arena_reset,
    "arena_used": eval_arena_used,
    "arena_capacity": eval_arena_capacity,
}
if set(INTERP_BUILTIN_OPS) != set(BUILTIN_OPS):
    raise RuntimeError(f"interp builtin registry drift: missing={sorted(set(BUILTIN_OPS) - set(INTERP_BUILTIN_OPS))} extra={sorted(set(INTERP_BUILTIN_OPS) - set(BUILTIN_OPS))}")


def eval_builtin(vm, e, tf, env, bi):
    """The only entry point for evaluating a builtin operation in the interpreter."""
    kind = bi["kind"]
    if kind.startswith("lib_") and kind[4:] in REACHES_OUT:
        vm.reach_out(kind[4:])
    return INTERP_BUILTIN_OPS[kind](vm, e, tf, env, bi)
