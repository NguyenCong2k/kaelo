"""Calls of the library."""
from __future__ import annotations

from contextlib import nullcontext

from core.tree import Call, Field, Index, TupleIndex, Var
from core.ops import BUILTIN_OPS
from core.layout import is_pointer
from core.types import args_of, is_a, list_elem, made, slice_elem, stored_key, vec_elem
from sema.names.library import APIS, is_map

STDLIB_KINDS = frozenset(entry[3] for entry in APIS.values())
from .base import EMPTY, VarLoc

PLAIN_CALLS = {  # library function -> what the runtime returns, its name and what it takes
    "now": ("double", "kaelort_now", ()), "sleep": ("void", "kaelort_sleep", ("double",)), "exit": ("void", "kaelort_exit", ("i32",)),
    "clock_unix": ("i64", "kaelort_clock_unix", ()), "clock_local": ("i64", "kaelort_clock_local", ()),
    "random_unit": ("double", "kaelort_random_unit", ()),
    "secret_differ": ("i64", "secret_differ", ("i64", "i64")), "secret_wipe": ("void", "secret_wipe", ("i64",)),
    "random_between": ("i64", "kaelort_random_between", ("i64", "i64")),
}


def text_constant(result, value) -> str:
    """The handle of a text that is part of the program."""
    data = value.encode("utf-8")
    name = "@.text" + str(len(result.literals))
    raw = "".join("\\%02X" % b for b in (*data, 0))  # C may look at it, and looks for the 0
    result.literals.append(f'{name}b = private constant [{len(data) + 1} x i8] c"{raw}"\n'
                          f'{name} = private constant {{i64, i64, ptr}} {{i64 {len(data)}, i64 {len(data)}, ptr {name}b}}')
    return f"ptrtoint (ptr {name} to i64)"


def separator(g, text, e):
    """The handle of what `split` looks for, which has to be something."""
    size = g.load("i64", g.let(f"inttoptr i64 {text} to ptr"), 8)
    g.guard_fail_if(g.let(f"icmp eq i64 {size}, 0"), "split() needs a separator that is not empty", e)
    return text


def read(g, e):
    if isinstance(e, Var):
        et = g.tf.expr_types[e.node_id]
        loc = g.vars.get(g.tf.resolved.get(e.node_id))
        if loc is None:  # a constant
            return g.lower_expr(e)
        if loc.kind in ("val", "ssa"):  # a loop variable holds the handle itself
            return loc.name
        if et == "String" or is_map(et):
            return g.load("i64", loc.name, 8)
        if g.owns(et):
            return loc.name if g.in_memory(et) else g.get(et, loc.name)
    return g.lower_expr(e)


def kind_of(g, t) -> int:
    """What the runtime has to know about a map or a set: 1 for text keys, 2 for values that own something."""
    from codegen.glue import callbacks
    if is_a(t, "HashSet"):
        return int(stored_key(args_of(t)[0]) == "String")
    k, v = args_of(t)
    return (stored_key(k) == "String") + 2 * (callbacks(g, v)[0] != "null")


def drop(g, typ, value):
    if g.owns(typ):
        g._drop_slot_ptr(g.at(typ, value), typ)


def tagged(g, typ, tag, word):
    return g.whole(typ, [("i32", tag), ("i64", word)])


def lower(g, e, info, typ):
    """Lower one library operation through the explicit handler registry."""
    return CODEGEN_LIB_OPS[info["kind"]](g, e, info, typ)


def _cg_lib_stdlib(g, e, info, typ):
    op = info["kind"][4:]
    return CODEGEN_OPS[op](g, e, info, typ, op, info.get("receiver"))


def _cg_ffi(op):
    def handler(g, e, info, typ):
        return _lower_ffi(g, e, info, typ, op, info.get("receiver"))
    return handler


def _cg_set(kind):
    def handler(g, e, info, typ):
        return _lower_set(g, e, typ, kind, info.get("receiver"))
    return handler


def _cg_slice_aggregate(g, e, info, typ):
    return g.lower_slice_value(e)


def _cg_mutex_new(g, e, info, typ):
    t = args_of(typ)[0]
    val = g.lower_expr(e.args[0])
    h = g.let(f"call i64 @mutex_make(i64 {g.elem_size_align(t)[0]})")
    g.put(t, val, g.let(f"inttoptr i64 {h} to ptr"))
    return h


def _cg_into_inner(g, e, info, typ):
    h = g.lower_expr(e.obj)
    value = g.get(typ, g.let(f"inttoptr i64 {h} to ptr"))
    g.emit(f"call void @mutex_free(i64 {h}, ptr null)")
    return value


def _cg_channel(op):
    def handler(g, e, info, typ):
        return _lower_channel(g, e, typ, op, info.get("receiver"))
    return handler


def _cg_atomic(op):
    def handler(g, e, info, typ):
        return _lower_atomic(g, e, typ, op, info.get("receiver"))
    return handler


def _cg_literal(g, e, info, typ):
    return text_constant(g.result, e.value)


def _cg_try(g, e, info, typ):
    return _lower_try(g, e, info, typ, info.get("receiver"))


def _cg_variant_positive(g, e, info, typ):
    recv = info.get("receiver")
    v = read(g, e.obj)
    tag = g.enum_tag(recv, v)
    if not isinstance(e.obj, (Var, Field, Index, TupleIndex)) and g.owns(recv):
        drop(g, recv, v)
    return g.let(f"icmp eq i32 {tag}, 0")


def _cg_variant_negative(g, e, info, typ):
    recv = info.get("receiver")
    v = read(g, e.obj)
    tag = g.enum_tag(recv, v)
    if not isinstance(e.obj, (Var, Field, Index, TupleIndex)) and g.owns(recv):
        drop(g, recv, v)
    return g.let(f"icmp ne i32 {tag}, 0")


def _cg_unwrap_or(g, e, info, typ):
    return _lower_unwrap_or(g, e, typ, info.get("receiver"))


def _cg_utf8(g, e, info, typ):
    p, n = g.lower_slice_value(e.args[0])
    word = g.let(f"call i64 @text_utf8(ptr {p}, i64 {n})")
    invalid = g.let(f"icmp eq i64 {word}, 0")
    tag = g.let(f"zext i1 {invalid} to i32")
    word = g.let(f"select i1 {invalid}, i64 1, i64 {word}")
    return tagged(g, typ, tag, word)


def _cg_text_fixed(g, e, info, typ):
    value, digits = (g.lower_expr(a) for a in e.args)
    return g.let(f"call i64 @text_fixed(double {value}, i64 {digits}, i64 0)")


def _cg_text_number(op):
    def handler(g, e, info, typ):
        return g.let(f"call i64 @{op}({g.ll_type(op[5:])} {g.lower_expr(e.args[0])}, i64 0)")
    return handler


def _cg_split(g, e, info, typ):
    slot = g.scratch(typ, EMPTY)
    h = read(g, e.obj)
    g.emit(f"call void @text_split(i64 {h}, i64 {separator(g, g.lower_expr(e.args[0]), e)}, ptr {slot})")
    return g.get(typ, slot)


def _cg_trim(g, e, info, typ):
    slot = g.fresh_tmp("trim")
    g.add_entry_alloca(f"{slot} = alloca [3 x i64], align 8")
    return g.let(f"call i64 @text_trim(i64 {read(g,e.obj)}, ptr {slot})")


def _cg_cut(g, e, info, typ):
    slot = g.fresh_tmp("trim")
    g.add_entry_alloca(f"{slot} = alloca [3 x i64], align 8")
    h = read(g, e.obj)
    low, high = (g.lower_expr(a) for a in e.args)
    part = g.let(f"call i64 @text_cut(i64 {h}, i64 {low}, i64 {high}, ptr {slot})")
    g.guard_fail_if(g.let(f"icmp eq i64 {part}, 0"), "text slice out of range or inside a character", e)
    return part


def _cg_hole(g, e, info, typ):
    g.emit_trap("this part is not written yet", e)
    g.start_block(g.fresh_label("dead"))
    return "" if typ == "void" else g.get(typ, g.scratch(typ, EMPTY))


def _cg_panic(g, e, info, typ):
    return _lower_panic(g, e)


def _cg_box(g, e, info, typ):
    size = g.elem_size_align(vec_elem(typ))[0]
    value = g.lower_expr(e.args[0])
    box = g.let(f"call ptr @box_alloc(i64 {size})")
    g.put(vec_elem(typ), value, box)
    return box


def _cg_take(g, e, info, typ):
    place = g.address(e.args[0])
    value = g.get(typ, place)
    g.put(typ, EMPTY, place)
    return value


def _cg_str_parse(op, integer):
    def handler(g, e, info, typ):
        s_v = read(g, e.obj) if hasattr(e, "obj") else g.lower_expr(e.args[0])
        if integer:
            outp = g.fresh_tmp("pi64")
            g.add_entry_alloca(f"{outp} = alloca i64, align 8")
            g.emit(f"store i64 0, ptr {outp}, align 8")
            ok = g.let(f"call i32 @kaelort_str_parse_i64(i64 {s_v}, ptr {outp})")
            bad = g.let(f"icmp eq i32 {ok}, 0")
            tag = g.let(f"zext i1 {bad} to i32")
            val = g.load("i64", outp, 8)
            word = g.let(f"select i1 {bad}, i64 1, i64 {val}")
            return tagged(g, typ, tag, word)
        outp = g.fresh_tmp("pf64")
        g.add_entry_alloca(f"{outp} = alloca double, align 8")
        g.emit(f"store double 0.0, ptr {outp}, align 8")
        ok = g.let(f"call i32 @kaelort_str_parse_f64(i64 {s_v}, ptr {outp})")
        bad = g.let(f"icmp eq i32 {ok}, 0")
        tag = g.let(f"zext i1 {bad} to i32")
        dval = g.load("double", outp, 8)
        ival = g.let(f"bitcast double {dval} to i64")
        word = g.let(f"select i1 {bad}, i64 1, i64 {ival}")
        return tagged(g, typ, tag, word)
    return handler


def _cg_rng_seed(g, e, info, typ):
    return g.lower_expr(e.args[0])


def _cg_rng(op):
    def handler(g, e, info, typ):
        decl = g.tf.resolved[e.obj.node_id]
        rptr = g.vars[decl].name
        if op == "rng_u64":
            return g.let(f"call i64 @kaelort_rng_next_u64(ptr {rptr})")
        if op == "rng_f64":
            return g.let(f"call double @kaelort_rng_next_f64(ptr {rptr})")
        lo_v = g.lower_expr(e.args[0])
        hi_v = g.lower_expr(e.args[1])
        g.guard_ok_if(g.let(f"icmp slt i64 {lo_v}, {hi_v}"), "range_i64(low, high) needs low < high", e)
        return g.let(f"call i64 @kaelort_rng_range_i64(ptr {rptr}, i64 {lo_v}, i64 {hi_v})")
    return handler


def _cg_sort_by(g, e, info, typ):
    return _lower_sort(g, e, info)


def _cg_insert(g, e, info, typ):
    recv = info.get("receiver")
    if info["lent_key"]:
        given = e.args[0]
        with g.plain(given) if not isinstance(given, Call) else nullcontext():
            table, key = read(g, e.obj), read(g, given) if not isinstance(given, Call) else g.lower_expr(given.args[0])
        return _insert(g, recv, "keep", table, key, g.lower_expr(e.args[1]))
    obj = read(g, e.obj)
    args = g.lower_operands(e.args)
    return _insert(g, recv, "insert", obj, g.to_slot(args[0], stored_key(args_of(recv)[0])), args[1])


def _cg_lib_text(op):
    def handler(g, e, info, typ):
        obj = read(g, e.obj) if hasattr(e, "obj") else None
        args = g.lower_operands(getattr(e, "args", ()))
        if op == "len":
            return g.load("i64", g.let(f"inttoptr i64 {obj} to ptr"), 8)
        if op == "as_str":
            return obj
        if op == "new":
            return g.let("call i64 @text_make(ptr null, i64 0)")
        if op == "copy":
            with g.plain(e):
                if typ != "String":
                    return g.duplicate(g.address(e), typ)
                return g.let(f"call i64 @text_copy(i64 {read(g, e)})")
        if op in ("from_str", "str_clone"):
            src_h = args[0] if op == "from_str" else obj
            return g.let(f"call i64 @text_copy(i64 {src_h})")
        if op == "push_str":
            g.emit(f"call void @text_push(i64 {obj}, i64 {args[0]})")
            return ""
        if op in ("push_i64", "push_u64", "push_f64", "push_f32"):
            g.emit(f"call i64 @text_{op[5:]}({g.ll_type(op[5:])} {args[0]}, i64 {obj})")
            return ""
        if op == "push_word":
            g.emit(f"call void @text_push_word(i64 {obj}, i64 {args[0]})")
            return ""
        if op == "word_at":
            return g.let(f"call i64 @text_word_at(i64 {obj}, i64 {args[0]})")
        if op == "push_byte":
            g.emit(f"call void @text_push_byte(i64 {obj}, i8 {args[0]})")
            return ""
        if op == "str_contains":
            r = g.let(f"call i32 @text_contains(i64 {obj}, i64 {args[0]})")
            return g.let(f"icmp ne i32 {r}, 0")
        if op == "str_starts_with":
            r = g.let(f"call i32 @text_starts_with(i64 {obj}, i64 {args[0]})")
            return g.let(f"icmp ne i32 {r}, 0")
        if op == "str_ends_with":
            r = g.let(f"call i32 @text_ends_with(i64 {obj}, i64 {args[0]})")
            return g.let(f"icmp ne i32 {r}, 0")
        if op in ("str_find", "str_find_last"):
            idx = g.let(f"call i64 @text_{op[4:]}(i64 {obj}, i64 {args[0]})")
            miss = g.let(f"icmp slt i64 {idx}, 0")
            tag = g.let(f"zext i1 {miss} to i32")
            val = g.let(f"select i1 {miss}, i64 0, i64 {idx}")
            return tagged(g, typ, tag, val)
        if op in ("cmp", "eq"):
            v = g.let(f"call i32 @text_cmp(i64 {obj}, i64 {args[0]})")
            return v if op == "cmp" else g.let(f"icmp eq i32 {v}, 0")
        raise AssertionError(f"no text handler for {op}")
    return handler


def _cg_map_new(g, e, info, typ):
    from codegen.glue import callbacks
    args = g.lower_operands(getattr(e, "args", ()))
    d, c = callbacks(g, args_of(typ)[1])
    return g.let(f"call i64 @table_new(i64 {args[0] if args else 0}, ptr {d}, ptr {c}, i32 {kind_of(g, typ)})")


def _cg_map(kind):
    def handler(g, e, info, typ):
        recv = info.get("receiver")
        obj = read(g, e.obj)
        args = g.lower_operands(getattr(e, "args", ()))
        return _lower_map(g, typ, kind, recv, obj, args)
    return handler


# ---- explicit registry: every library kind has exactly one handler ----
CODEGEN_LIB_OPS = {
    **{f"lib_{kind}": _cg_lib_stdlib for kind in STDLIB_KINDS},
    "lib_is_null": _cg_ffi("is_null"),
    "lib_c_text": _cg_ffi("c_text"),
    "lib_as_ptr": _cg_ffi("as_ptr"),
    "lib_as_mut_ptr": _cg_ffi("as_mut_ptr"),
    "lib_addr": _cg_ffi("addr"),
    "lib_box_into_raw": _cg_ffi("box_into_raw"),
    "lib_box_from_raw": _cg_ffi("box_from_raw"),
    "lib_with_box_mut": _cg_ffi("with_box_mut"),
    "lib_with_cstr": _cg_ffi("with_cstr"),
    "lib_from_cstr": _cg_ffi("from_cstr"),
    "lib_cptr_to_slice": _cg_slice_aggregate,
    "lib_mutex_new": _cg_mutex_new,
    "lib_into_inner": _cg_into_inner,
    "lib_chan_new": _cg_channel("chan_new"),
    "lib_chan_send": _cg_channel("chan_send"),
    "lib_chan_receive": _cg_channel("chan_receive"),
    "lib_chan_close": _cg_channel("chan_close"),
    "lib_atomic_new": _cg_atomic("atomic_new"),
    "lib_atomic_load": _cg_atomic("atomic_load"),
    "lib_atomic_store": _cg_atomic("atomic_store"),
    "lib_atomic_cmp": _cg_atomic("atomic_cmp"),
    "lib_atomic_swap": _cg_atomic("atomic_swap"),
    "lib_atomic_add": _cg_atomic("atomic_add"),
    "lib_atomic_sub": _cg_atomic("atomic_sub"),
    "lib_atomic_min": _cg_atomic("atomic_min"),
    "lib_atomic_max": _cg_atomic("atomic_max"),
    "lib_literal": _cg_literal,
    "lib_try": _cg_try,
    "lib_opt_is_some": _cg_variant_positive,
    "lib_res_is_ok": _cg_variant_positive,
    "lib_opt_is_none": _cg_variant_negative,
    "lib_res_is_err": _cg_variant_negative,
    "lib_unwrap_or": _cg_unwrap_or,
    "lib_utf8": _cg_utf8,
    "lib_text_fixed": _cg_text_fixed,
    "lib_text_i64": _cg_text_number("text_i64"),
    "lib_text_u64": _cg_text_number("text_u64"),
    "lib_text_f64": _cg_text_number("text_f64"),
    "lib_text_f32": _cg_text_number("text_f32"),
    "lib_split": _cg_split,
    "lib_trim": _cg_trim,
    "lib_cut": _cg_cut,
    "lib_hole": _cg_hole,
    "lib_panic": _cg_panic,
    "lib_box": _cg_box,
    "lib_take": _cg_take,
    "lib_str_parse_i64": _cg_str_parse("str_parse_i64", True),
    "lib_str_parse_f64": _cg_str_parse("str_parse_f64", False),
    "lib_rng_seed": _cg_rng_seed,
    "lib_rng_u64": _cg_rng("rng_u64"),
    "lib_rng_f64": _cg_rng("rng_f64"),
    "lib_rng_range": _cg_rng("rng_range"),
    "lib_sort_by": _cg_sort_by,
    "lib_insert": _cg_insert,
    "lib_set_new": _cg_set("set_new"),
    "lib_set_clear": _cg_set("set_clear"),
    "lib_set_keys": _cg_set("set_keys"),
    "lib_set_insert": _cg_set("set_insert"),
    "lib_set_remove": _cg_set("set_remove"),
    "lib_set_contains": _cg_set("set_contains"),
    "lib_len": _cg_lib_text("len"),
    "lib_as_str": _cg_lib_text("as_str"),
    "lib_as_bytes": _cg_slice_aggregate,
    "lib_new": _cg_lib_text("new"),
    "lib_copy": _cg_lib_text("copy"),
    "lib_from_str": _cg_lib_text("from_str"),
    "lib_str_clone": _cg_lib_text("str_clone"),
    "lib_push_str": _cg_lib_text("push_str"),
    "lib_push_i64": _cg_lib_text("push_i64"),
    "lib_push_u64": _cg_lib_text("push_u64"),
    "lib_push_f64": _cg_lib_text("push_f64"),
    "lib_push_f32": _cg_lib_text("push_f32"),
    "lib_push_word": _cg_lib_text("push_word"),
    "lib_word_at": _cg_lib_text("word_at"),
    "lib_push_byte": _cg_lib_text("push_byte"),
    "lib_str_contains": _cg_lib_text("str_contains"),
    "lib_str_starts_with": _cg_lib_text("str_starts_with"),
    "lib_str_ends_with": _cg_lib_text("str_ends_with"),
    "lib_str_find": _cg_lib_text("str_find"),
    "lib_str_find_last": _cg_lib_text("str_find_last"),
    "lib_cmp": _cg_lib_text("cmp"),
    "lib_eq": _cg_lib_text("eq"),
    "lib_map_new": _cg_map_new,
    "lib_map_clear": _cg_map("map_clear"),
    "lib_map_keys": _cg_map("map_keys"),
    "lib_contains": _cg_map("contains"),
    "lib_remove": _cg_map("remove"),
    "lib_get": _cg_map("get"),
    "lib_look": _cg_map("look"),
}
_LIB_KINDS = frozenset(kind for kind in BUILTIN_OPS if kind.startswith("lib_"))
if set(CODEGEN_LIB_OPS) != _LIB_KINDS:
    raise RuntimeError(f"codegen library registry drift: missing={sorted(_LIB_KINDS - set(CODEGEN_LIB_OPS))} extra={sorted(set(CODEGEN_LIB_OPS) - _LIB_KINDS)}")


def _lower_set(g, e, typ, op, recv):
    k = stored_key(args_of(recv)[0])
    obj = read(g, e.obj) if hasattr(e, "obj") else None
    args = [(read if op in ("set_contains", "set_remove") else lambda g,x:g.lower_expr(x))(g, a) for a in e.args]
    ks = int(k == "String")
    if op == "set_new":
        return g.let(f"call i64 @table_new(i64 {args[0] if args else 0}, ptr null, ptr null, i32 {ks})")
    if op == "set_clear":
        g.emit(f"call void @table_clear(i64 {obj}, i32 {ks})")
        return ""
    if op == "set_keys":
        return _table_keys(g, obj, k, typ)
    key = g.to_slot(args[0], k)
    f = dict(set_insert="set_insert", set_remove="table_remove", set_contains="table_lookup")[op]
    rt = "i64" if op == "set_contains" else "i32"
    r = g.let(f"call {rt} @{f}{ks}(i64 {obj}, i64 {key})")
    return g.let(f"icmp ne {rt} {r}, 0")


def c_text(g, text, e):
    buf = g.let(f"call ptr @kaelort_c_string(i64 {text})")
    g.guard_fail_if(g.pointer_null(buf), "a text for C cannot hold the byte 0", e)
    return buf


def _lower_ffi(g, e, info, typ, op, recv):
    if op == "is_null":
        return g.pointer_null(g.lower_expr(e.obj))
    if op == "c_text":
        arg = e.args[0]
        known = g.tf.builtin_calls.get(arg.node_id, {})
        if known.get("kind") in ("lib_literal", "constant"):
            if "\0" in known["value"]:
                g.fail("a text for C cannot hold the byte 0", e)
            return text_constant(g.result, known["value"]).split()[2] + "b"
        g.c_texts.append(c_text(g, read(g, arg), e))  # C has it until the call is over
        return g.c_texts[-1]
    if op in ("as_mut_ptr", "as_ptr"):
        return g.list_parts(e.obj)[0]
    if op == "addr":
        return g.address(e.args[0])
    if op == "box_into_raw":
        t = g.tf.expr_types[e.args[0].node_id]
        v = g.lower_expr(e.args[0])
        ptr = g.let(f"call ptr @kaelort_alloc(i64 {g.elem_size_align(t)[0]})")
        g.put(t, v, ptr)
        return ptr
    if op == "box_from_raw":
        p = g.lower_expr(e.args[0])
        g.guard_fail_if(g.pointer_null(p), "null box", e)
        v = g.get(typ, p)
        g.emit(f"call void @kaelort_free(ptr {p})")
        return v
    if op in ("with_box_mut", "with_cstr"):
        arg, clo = e.args
        p = read(g, arg)
        g.drop_scopes.append([])
        g.defer_scopes.append([])
        if op == "with_box_mut":
            g.guard_fail_if(g.pointer_null(p), "null box", e)
            loc = VarLoc("ref", info["inner"], p)
        else:
            buf = c_text(g, p, e)
            g.drop_scopes[-1].append((buf, "#free"))
            loc = VarLoc("slot", info["inner"], g.scratch(info["inner"], buf))
        g.vars[clo.node_id] = loc
        result = g.lower_expr(clo.body)
        if not g.terminated:
            g._emit_scope_exit_from(len(g.drop_scopes)-1)
        g.defer_scopes.pop()
        g.drop_scopes.pop()
        return result
    if op == "from_cstr":
        h = g.let(f"call i64 @kaelort_from_cstr(ptr {g.lower_expr(e.args[0])})")
        bad = g.let(f"icmp eq i64 {h}, 0")
        tag = g.let(f"zext i1 {bad} to i32")
        return tagged(g, typ, tag, g.let(f"select i1 {bad}, i64 1, i64 {h}"))


def _lower_channel(g, e, typ, op, recv):
    if op == "chan_new":
        room = g.lower_expr(e.args[0])
        g.guard_fail_if(g.let(f"icmp eq i64 {room}, 0"), "a channel needs room for at least one value", e)
        return g.let(f"call i64 @chan_make(i64 {room}, i64 {g.elem_size_align(args_of(typ)[0])[0]})")
    h, held = read(g, e.obj), args_of(recv)[0]
    if op == "chan_send":
        g.emit(f"call void @chan_send(i64 {h}, ptr {g.at(held, g.lower_expr(e.args[0]))}, {g.place_of(e)})")
    elif op == "chan_close":
        g.emit(f"call void @chan_close(i64 {h})")
    else:
        slot = g.scratch(typ, EMPTY)
        pointer = is_pointer(typ, g.structs, g.enums)  # then the empty one is None
        got = g.let(f"call i32 @chan_receive(i64 {h}, ptr {slot if pointer else g.payload(typ, slot)}, {g.place_of(e)})")
        if not pointer:
            g.store("i32", g.let(f"zext i1 {g.let(f'icmp eq i32 {got}, 0')} to i32"), slot, 4)
        return g.get(typ, slot)
    return ""


def _lower_atomic(g, e, typ, op, recv):
    args = [g.lower_expr(a) for a in e.args]
    if recv == "AtomicBool":
        args = [g.let(f"zext i1 {a} to i64") for a in args]
    if op == "atomic_new":
        p = g.let("call ptr @kaelort_alloc(i64 8)")
        g.store("i64", args[0], p, 8)
        return g.let(f"ptrtoint ptr {p} to i64")
    p = g.let(f"inttoptr i64 {read(g, e.obj)} to ptr")
    if op == "atomic_store":
        g.emit(f"store atomic i64 {args[0]}, ptr {p} seq_cst, align 8")
        return ""
    if op == "atomic_cmp":
        pair = g.let(f"cmpxchg ptr {p}, i64 {args[0]}, i64 {args[1]} seq_cst seq_cst")
        return g.let(f"extractvalue {{ i64, i1 }} {pair}, 1")
    if op == "atomic_load":
        v = g.let(f"load atomic i64, ptr {p} seq_cst, align 8")
    else:
        action = "xchg" if op == "atomic_swap" else op[7:]
        v = g.let(f"atomicrmw {action} ptr {p}, i64 {args[0]} seq_cst")
    return g.let(f"trunc i64 {v} to i1") if typ == "bool" else v


def _lower_try(g, e, info, typ, recv):
    v = g.lower_expr(e.args[0])
    tag = g.enum_tag(recv, v)
    bad = g.let(f"icmp ne i32 {tag}, 0")
    err = g.fresh_label("propagate")
    ok = g.fresh_label("unwrap")
    g.terminate(f"br i1 {bad}, label %{err}, label %{ok}")
    g.start_block(err)
    be = g.block_return_stack[-1] if getattr(g, "block_return_stack", None) else None
    out = be["type"] if be is not None else g.fn.return_type
    if info.get("is_option"):
        result = g.pack_enum(out, 1, [])
    else:
        err_t = info["error"]
        err_val = g.unpack(recv, v, err_t)
        result = g.pack_enum(out, 1, [(err_t, err_val)])
    if be is not None:
        if be["slot"] is not None:
            g.put(out, result, be['slot'])
        g._emit_scope_exit_from(be["scope_depth"])
        g.terminate(f"br label %{be['exit_label']}")
    else:
        g.leave(result)
    g.start_block(ok)
    return g.unpack(recv, v, typ)


def _lower_unwrap_or(g, e, typ, recv):
    v = g.lower_expr(e.obj)
    with g.held(v, recv, e.args[0]):
        default_v = g.lower_expr(e.args[0])
    tag = g.enum_tag(recv, v)
    is_ok = g.let(f"icmp eq i32 {tag}, 0")
    l_ok = g.fresh_label("uor_ok")
    l_def = g.fresh_label("uor_def")
    l_end = g.fresh_label("uor_end")
    out = g.scratch(typ)
    g.terminate(f"br i1 {is_ok}, label %{l_ok}, label %{l_def}")
    g.start_block(l_ok)
    g.put(typ, g.unpack(recv, v, typ), out)
    drop(g, typ, default_v)
    g.terminate(f"br label %{l_end}")
    g.start_block(l_def)
    drop(g, recv, v)
    g.put(typ, default_v, out)
    g.terminate(f"br label %{l_end}")
    g.start_block(l_end)
    return g.get(typ, out)


def _lower_panic(g, e):
    if hasattr(g, "lower_panic"):  # on a graphics card
        g.lower_panic(e)
        return ""
    g.emit(f"call void @kaelort_panic(i64 {g.lower_expr(e.args[0])}, {g.place_of(e)})")
    g.terminate("unreachable")
    return ""


def _lower_sort(g, e, info):
    items, clo = e.args[0].expr, e.args[1]
    elem, p_decls = info["elem"], info["params"]
    ety, eal = g.ll_type(elem), g.align_of(elem)
    ptr, ln = g.list_parts(items)
    from codegen.glue import sort_call, sort_numbers
    if info["natural"]:
        sort_numbers(g, elem, ptr, ln, info["natural"] == "down")
        return ""
    params = {p_decls[0][0]: "%a", p_decls[1][0]: "%b"}
    ctx, less = g.outline_compare(e.node_id, clo.body, {p: VarLoc("slot", elem, v) for p, v in params.items()})
    sort_call(g, less.replace("less", "sort"), less, ety, eal, ptr, ln, g.elem_size_align(elem)[0], ctx)
    return ""


def _table_keys(g, obj, k, typ):
    """The keys of a map or a set as a new list."""
    ksz, _ = g.elem_size_align(k)
    sp = g.fresh_tmp("mk_p"); sl = g.fresh_tmp("mk_l"); sc = g.fresh_tmp("mk_c")
    g.add_entry_alloca(f"{sp} = alloca ptr, align 8")
    g.add_entry_alloca(f"{sl} = alloca i64, align 8")
    g.add_entry_alloca(f"{sc} = alloca i64, align 8")
    g.emit(f"call void @table_keys(i64 {obj}, i32 {int(k == 'String')}, i64 {ksz}, ptr {sp}, ptr {sl}, ptr {sc})")
    vp = g.load("ptr", sp, 8)
    vl = g.load("i64", sl, 8)
    vc = g.load("i64", sc, 8)
    return g.list_value(typ, vp, vl, vc)


def _same_place(g, a, b) -> bool:
    """Whether both are the same part of the same variable."""
    if isinstance(a, Var) and isinstance(b, Var):
        return g.tf.resolved.get(a.node_id) == g.tf.resolved.get(b.node_id) is not None
    if isinstance(a, Field) and isinstance(b, Field) and a.name != b.name or isinstance(a, TupleIndex) and isinstance(b, TupleIndex) and a.index != b.index:
        return False
    return type(a) is type(b) and isinstance(a, (Field, TupleIndex)) and _same_place(g, a.obj, b.obj)


def map_item(g, e, typ, slot=None):
    """(address, type) of the value that `m[key]` names."""
    from codegen.glue import boxed
    if slot is None:
        slot = g.tf.builtin_calls.get(e.node_id, {}).get("kind") == "map_slot"
    base, (k, typ) = typ, args_of(typ)
    key = e.index.obj if g.tf.builtin_calls.get(e.index.node_id, {}).get("kind") == "lib_as_str" else e.index
    at = g.vars.get(g.tf.resolved.get(key.node_id)) if isinstance(key, Var) else None
    if at is not None and at.value and _same_place(g, at.table, e.obj):  # the item at which the loop stands
        return (g.load("ptr", at.value, 8) if boxed(g, typ) else at.value), typ
    k = stored_key(k)
    table = read(g, e.obj)
    key = g.to_slot(g.lower_expr(e.index), k)
    find = f"call i64 @table_lookup{int(k == 'String')}(i64 {table}, i64 {key})"
    at = g.let(find)
    missing = g.let(f"icmp eq i64 {at}, 0")
    if slot:
        old, new, done = g.current_label, g.fresh_label("new_key"), g.fresh_label("slot")
        g.terminate(f"br i1 {missing}, label %{new}, label %{done}")
        g.start_block(new)
        if boxed(g, typ):
            p = g.let(f"call ptr @kaelort_alloc(i64 {g.elem_size_align(typ)[0]})")
            g.put(typ, EMPTY, p)
            start = g.let(f"ptrtoint ptr {p} to i64")
        else:
            start = g.let("call i64 @text_make(ptr null, i64 0)") if typ == "String" else "0"
        own = g.let(f"call i64 @text_copy(i64 {key})") if k == "String" else key
        g.emit(f"call void @table_insert{kind_of(g, base)}(i64 {table}, i64 {own}, i64 {start})")
        made = g.let(find)
        g.terminate(f"br label %{done}")
        g.start_block(done)
        at = g.let(f"phi i64 [ {at}, %{old} ], [ {made}, %{new} ]")
    else:
        g.guard_fail_if(missing, "no such key", e)
    ptr = g.let(f"inttoptr i64 {at} to ptr")
    return (g.load("ptr", ptr, 8) if boxed(g, typ) else ptr), typ


def _insert(g, typ, how, table, key, value):
    """`insert` gives the key away; `keep` lends it, and the table copies it if it is new."""
    from codegen.glue import boxed
    held = args_of(typ)[1]
    if boxed(g, held):
        p = g.let(f"call ptr @kaelort_alloc(i64 {g.elem_size_align(held)[0]})")
        g.put(held, value, p)
        value = g.let(f"ptrtoint ptr {p} to i64")
    else:
        value = g.to_slot(value, held)
    g.emit(f"call void @table_{how}{kind_of(g, typ)}(i64 {table}, i64 {key}, i64 {value})")
    return ""


def _lower_map(g, typ, op, recv, obj, args):
    k, vk = args_of(recv)
    k = stored_key(k)
    kind = kind_of(g, recv)
    if op == "map_clear":
        g.emit(f"call void @table_clear(i64 {obj}, i32 {kind})")
        return ""
    if op == "map_keys":
        return _table_keys(g, obj, k, typ)
    if op == "insert":
        return _insert(g, recv, "insert", obj, g.to_slot(args[0], k), args[1])
    pair = f"i64 {obj}, i64 {g.to_slot(args[0], k)}"
    if op == "remove":
        r = g.let(f"call i32 @table_remove{kind}({pair})")
        return g.let(f"icmp ne i32 {r}, 0")
    ptr = g.let(f"call i64 @table_lookup{kind & 1}({pair})")
    if op == "contains":
        return g.let(f"icmp ne i64 {ptr}, 0")
    missing = g.let(f"icmp eq i64 {ptr}, 0")
    tag = g.let(f"zext i1 {missing} to i32")
    value = g.let(f"call i64 @table_get(i64 {obj}, i64 {ptr})" if kind & 2 and op == "get" else f"call i64 @table_peek(i64 {ptr})")
    from codegen.glue import boxed
    if boxed(g, vk):
        slot = g.variant(typ, tag)
        some, done = g.fresh_label("found"), g.fresh_label("loaded")
        g.terminate(f"br i1 {missing}, label %{done}, label %{some}")
        g.start_block(some)
        ptr = g.let(f"inttoptr i64 {value} to ptr")
        g.put_payload(typ, slot, vk, g.get(vk, ptr))
        if op == "get":
            g.emit(f"call void @kaelort_free(ptr {ptr})")
        g.terminate(f"br label %{done}")
        g.start_block(done)
        return g.get(typ, slot)
    return tagged(g, typ, tag, value)

# ---- standard-library operation handlers (one registry keyed by APIS operation kind) ----

def _cg_plain(g, e, info, typ, op, recv):
    returns, name, types = PLAIN_CALLS[op]
    given = ", ".join(f"{t} {g.lower_expr(a)}" for t, a in zip(types, e.args))
    if returns != "void":
        return g.let(f"call {returns} @{name}({given})")
    g.emit(f"call void @{name}({given})")
    return ""


def _cg_print(g, e, info, typ, op, recv):
    g.emit(f"call void @kaelort_{op}(i64 {g.lower_expr(e.args[0])})")
    return ""


def _cg_ask(g, e, info, typ, op, recv):
    return g.let(f"icmp ne i32 {g.let(f'call i32 @{op}(i64 {g.lower_expr(e.args[0])})')}, 0")


def _cg_env_var(g, e, info, typ, op, recv):
    v = g.let(f"call i64 @env_var(i64 {g.lower_expr(e.args[0])})")
    missing = g.let(f"icmp eq i64 {v}, 0")
    return tagged(g, typ, g.let(f"zext i1 {missing} to i32"), v)


def _cg_eprintln(g, e, info, typ, op, recv):
    g.emit(f"call void @eprintln(i64 {g.lower_expr(e.args[0])})")
    return ""


def _cg_env_args(g, e, info, typ, op, recv):
    slot = g.scratch(typ, EMPTY)
    g.emit(f"call void @env_args(ptr {slot})")
    return g.get(typ, slot)


def _cg_read_line(g, e, info, typ, op, recv):
    v = g.let("call i64 @read_line()")
    missing = g.let(f"icmp eq i64 {v}, 0")
    return tagged(g, typ, g.let(f"zext i1 {missing} to i32"), v)


def _cg_clock_ns(g, e, info, typ, op, recv):
    return g.let("call i64 @kaelort_clock_ns()")


def _cg_work(g, e, info, typ, op, recv):
    first = g.lower_expr(e.args[0])
    # Whatever may fail gives 0 and writes what it has made, or gives the number of what went wrong.
    given = [f"i64 {first}"]
    for a in e.args[1:]:
        if slice_elem(g.tf.expr_types[a.node_id]) or list_elem(g.tf.expr_types[a.node_id]):
            given += [f"{t} {v}" for t, v in zip(("ptr", "i64"), g.lower_slice_value(a))]
        else:
            given.append(f"i64 {g.lower_expr(a)}")
    slot = g.scratch(typ, EMPTY)
    payload = g.payload(typ, slot)
    wrong = g.let(f"call i32 @{op}({', '.join(given)}, ptr {payload})")
    failed = g.let(f"icmp ne i32 {wrong}, 0")
    g.store("i32", g.let(f"zext i1 {failed} to i32"), slot, 4)
    bad, done = g.fresh_label("bad"), g.fresh_label("done")
    g.terminate(f"br i1 {failed}, label %{bad}, label %{done}")
    g.start_block(bad)
    g.store("i32", wrong, payload, 4)
    g.terminate(f"br label %{done}")
    g.start_block(done)
    return g.get(typ, slot)


CODEGEN_OPS = {
    "env_args": _cg_env_args,
    "env_var": _cg_env_var,
    "println_str": _cg_print,
    "print_str": _cg_print,
    "eprintln": _cg_eprintln,
    "read_line": _cg_read_line,
    "fs_read": _cg_work,
    "fs_write": _cg_work,
    "fs_append": _cg_work,
    "fs_list": _cg_work,
    "fs_make_folder": _cg_work,
    "fs_remove": _cg_work,
    "fs_move": _cg_work,
    "fs_copy": _cg_work,
    "fs_size": _cg_work,
    "fs_modified": _cg_work,
    "fs_is_link": _cg_ask,
    "fs_temp_folder": _cg_work,
    "fs_is_folder": _cg_ask,
    "read_bytes": _cg_work,
    "write_bytes": _cg_work,
    "fs_exists": _cg_ask,
    "clock_ns": _cg_clock_ns,
    "clock_unix": _cg_plain,
    "clock_local": _cg_plain,
    "now": _cg_plain,
    "sleep": _cg_plain,
    "proc_run": _cg_work,
    "exit": _cg_plain,
    "random_unit": _cg_plain,
    "random_between": _cg_plain,
    "secret_differ": _cg_plain,
    "secret_wipe": _cg_plain,
}
if set(CODEGEN_OPS) != STDLIB_KINDS:
    raise RuntimeError(f"codegen stdlib registry drift: missing={sorted(STDLIB_KINDS - set(CODEGEN_OPS))} extra={sorted(set(CODEGEN_OPS) - STDLIB_KINDS)}")
