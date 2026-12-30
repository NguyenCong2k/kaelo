"""The types and functions of the library that the compiler knows itself."""
from core.tree import Call, ClosureExpr, EnumInit, InOutArg, Lit, MethodCall, TupleIndex, Unary, Var, render
from core.diagnostics import ErrorCode as E
from sema.common import STATIC_BORROW, VarInfo, is_borrow_type
from core.templates import known
from core.layout import INT_TYPES
from core.types import args_of, is_a, is_ptr, is_shared, list_elem, made, split_tuple_types, stored_key, type_node
from sema.types import shared
from sema.facts.natural import natural_order
from sema.owners.places import is_place

KEYS = {"String", "bool", *INT_TYPES} - {"i128", "u128"}  # what a map or a set finds things by, besides tuples of them and plain enums
APIS = {  # name: (what it uses, parameters, result, operation)
    "env::args": ("env", (), "Vec[String]", "env_args"),
    "env::var": ("env", ("Str",), "Option[String]", "env_var"),
    "io::println_str": ("io", ("Str",), "void", "println_str"),
    "io::print_str": ("io", ("Str",), "void", "print_str"),
    "io::eprintln_str": ("io", ("Str",), "void", "eprintln"),
    "io::read_line": ("io", (), "Option[String]", "read_line"),
    "fs::__read_file": ("fs", ("Str",), "Result[String,i32]", "fs_read"),
    "fs::__write_file": ("fs", ("Str", "Str"), "Result[i32,i32]", "fs_write"),
    "fs::__append_file": ("fs", ("Str", "Str"), "Result[i32,i32]", "fs_append"),
    "fs::__list": ("fs", ("Str",), "Result[Vec[String],i32]", "fs_list"),
    "fs::__make_folder": ("fs", ("Str",), "Result[i32,i32]", "fs_make_folder"),
    "fs::__remove": ("fs", ("Str",), "Result[i32,i32]", "fs_remove"),
    "fs::__move": ("fs", ("Str", "Str"), "Result[i32,i32]", "fs_move"),
    "fs::__copy": ("fs", ("Str", "Str"), "Result[i32,i32]", "fs_copy"),
    "fs::__size": ("fs", ("Str",), "Result[i64,i32]", "fs_size"),
    "fs::__modified": ("fs", ("Str",), "Result[i64,i32]", "fs_modified"),
    "fs::__is_link": ("fs", ("Str",), "bool", "fs_is_link"),
    "fs::__temp_folder": ("fs", ("Str",), "Result[String,i32]", "fs_temp_folder"),
    "fs::is_folder": ("fs", ("Str",), "bool", "fs_is_folder"),
    "fs::__read_bytes": ("fs", ("Str",), "Result[Vec[u8],i32]", "read_bytes"),
    "fs::__write_bytes": ("fs", ("Str", "Slice[u8]"), "Result[i32,i32]", "write_bytes"),
    "fs::exists": ("fs", ("Str",), "bool", "fs_exists"),
    "clock::monotonic_ns": ("clock", (), "u64", "clock_ns"),
    "clock::unix": ("clock", (), "i64", "clock_unix"),
    "clock::__local": ("clock", (), "i64", "clock_local"),  # as `unix`, but what the clock on the wall shows
    "clock::now": ("clock", (), "f64", "now"),  # seconds, only to be compared with each other
    "clock::sleep": ("clock", ("f64",), "void", "sleep"),
    "proc::__run": ("proc", ("Str", "Slice[String]"), "Result[(i32, String, String),i32]", "proc_run"),
    "process::exit": ("proc", ("i32",), "void", "exit"),
    "rand::unit": ("rand", (), "f64", "random_unit"),
    "rand::between": ("rand", ("i64", "i64"), "i64", "random_between"),
    "secret::__differ": (None, ("Str", "Str"), "i64", "secret_differ"),
    "secret::__wipe": (None, ("Str",), "void", "secret_wipe"),
}


def is_pair_key(t) -> bool:
    """A tuple of whole numbers, texts and truths, which may be a key too."""
    parts = split_tuple_types(t)
    return bool(parts) and all(p in KEYS or is_pair_key(p) for p in parts)


def is_map(t) -> bool:
    return is_a(t, "HashMap") and args_of(t)[0] != "?"


def check(c, e, scopes, receiver=None):
    name = e.name
    ctor, _, op = name.rpartition("::") if "::" in name else (name, "", "")
    typ = receiver or ctor
    if not receiver and is_a(ctor, "HashMap", "HashSet", "Mutex", "Channel", "CPtr", "CMutPtr"):
        typ = c.validate_type(ctor, e)
    op = name if receiver else op
    def bad(msg):
        c.error(E.E204_TYPE_MISMATCH, msg, e)
    def done(kind, result, *args):
        if len(args) != len(e.args):
            bad(f"{name} expects {len(args)} argument{'s' * (len(args) != 1)}")
        for value, wanted in zip(e.args,args):
            actual = c.check_expr(value, scopes, expected=wanted)
            if actual != wanted:
                bad(f"{name} expects {wanted}, got {actual}")
        c.tf.builtin_calls[e.node_id] = {"kind":"lib_"+kind, "receiver":typ}
        return c._store(e,result)
    if is_a(typ, "HashSet"):
        return _check_set(c, e, scopes, receiver, op, typ, bad, done)
    if is_ptr(typ):
        if not c._ffi_type(typ):
            c.error(E.E216_UNSUPPORTED_TYPE, "invalid C pointer target", e)
        if op == "null" and not receiver:
            c.error(E.E205_UNDEFINED_NAME, "a pointer to nothing is written 'None'", e)
        if receiver and op == "is_null":
            return done("is_null", "bool")
    if receiver and op in ("as_ptr", "as_mut_ptr"):
        c.require_unsafe(e)
        elem = list_elem(receiver)
        if not elem or not c._ptr_element(elem):
            bad("C can only look at a list of numbers, of pointers or of '@repr_c' structs")
        if op == "as_mut_ptr":
            c._mutable_receiver_prefix(e, scopes, op)
        return done(op, made("CPtr" if op == "as_ptr" else "CMutPtr", elem))
    if name == "String::from_cstr":
        c.require_unsafe(e)
        return done("from_cstr", "Result[String,i32]", "CPtr[u8]")
    if not receiver and ctor == "ffi":
        return _check_ffi(c, e, scopes, op, bad, done)
    if is_shared(typ):
        return shared.check(c, e, receiver, op, typ, bad, done)
    if not receiver and name == "str::parse_i64":
        return done("str_parse_i64", "Result[i64,i32]", "Str")
    if not receiver and name == "str::parse_f64":
        return done("str_parse_f64", "Result[f64,i32]", "Str")
    if not receiver and name == "str::fixed":
        return done("text_fixed", "String", "f64", "usize")
    if name in ("str::from_f64", "str::from_f32", "str::from_u64", "str::from_i64"):
        return done("text_" + name[-3:], "String", name[-3:])
    if not receiver and name in APIS:
        effect, given, returned, kind_name = APIS[name]
        return done(kind_name, returned, *given)
    if not receiver and name == "Rng::from_seed":
        return done("rng_seed", "Rng", "u64")
    if receiver == "Rng":
        return _check_rng(c, e, scopes, op, bad, done)
    if name == "__sort_by":
        return _check_sort(c, e, scopes, bad)
    if name == "__box":
        c.tf.builtin_calls[e.node_id] = {"kind": "lib_box"}
        return c._store(e, made("Vec", c.check_expr(e.args[0], scopes, expected=c.now.boxed.get(e.node_id))))
    if name == "__take" and not receiver:  # the value of a place that is given a new one before anything reads it
        c.tf.builtin_calls[e.node_id] = {"kind": "lib_take", "receiver": typ}
        return c._store(e, c.check_expr(e.args[0], scopes))
    if name in ("io::println", "io::print", "io::eprintln"):
        return _check_print(c, e, scopes, bad)
    if name == "panic" and not receiver:
        return done("panic", "void", "Str")
    if name=="__try":
        return _check_try(c, e, scopes, bad)
    if is_a(receiver, "Option", "Result"):
        is_opt = is_a(receiver, "Option")
        ok_t = c.enums[receiver][0][1][0]
        if is_opt and op in ("is_some", "is_none"):
            return done("opt_" + op, "bool")
        if (not is_opt) and op in ("is_ok", "is_err"):
            return done("res_" + op, "bool")
        if op == "__or":
            given = c.check_expr(e.args[0], scopes, expected=ok_t)
            if given != ok_t:
                c.error(E.E204_TYPE_MISMATCH, f"'??' stands for a value of type {ok_t}, and what follows it is {given}", e.args[0],
                        suggested_fix="write 'match' to do something else instead" if given == "void" else c._conversion(e.args[0], given, ok_t))
            if not (isinstance(e.args[0], (Lit, Var)) or isinstance(e.args[0], Unary) and isinstance(e.args[0].operand, Lit)):
                return c._replace(e, c._otherwise(e), scopes, expected=ok_t)
            return done("unwrap_or", ok_t, ok_t)
        return None
    if typ not in ("String","Str") and not is_map(typ):
        return None
    if receiver and typ!="Str" and not is_place(e.obj):
        bad("give this value a name first: 'let items = ...'")
    if receiver and op in ("insert","remove","clear","push_str","push_byte"):
        if not c.now.mutable.get((c._place_root(e.obj, scopes) or (None,))[0]):
            name = (c._place_root(e.obj, scopes) or (None, render(e.obj)))[1]
            c.error(E.E203_IMMUTABLE_PLACE, f"'{name}' cannot be changed here", e, suggested_fix=c._how_to_change(name))
    if is_map(typ):
        k, vk = args_of(typ)
        if is_borrow_type(vk):
            c.error(E.E230_VIEW_KEPT, f"a map cannot store the borrowed type {vk}", e)
        if not receiver and op in ("new","with_capacity"):
            return done("map_new", typ, *(("usize",) if op=="with_capacity" else ()))
        k = stored_key(k)
        if receiver and op=="insert":
            return done("insert","void",k,vk)
        if receiver and op=="clear":
            return done("map_clear", "void")
        if receiver and op in ("keys", "__keys"):
            return done("map_keys", made("Vec", k))
        if receiver and op in ("get","remove","contains"):
            return done(op,made("Option", vk) if op=="get" else "bool","Str" if k=="String" else k)
    elif not receiver and typ=="String":
        if op=="new":
            return done("new","String")
        if op=="from_str":
            return done("from_str","String","Str")
        if op=="from_utf8":
            return done("utf8", "Result[String,i32]", "Slice[u8]")
    elif receiver:
        if op in ("__parse_i64", "__parse_f64"):
            return done("str_" + op[2:], made("Result", op[-3:], "i32"))
        if op == "split":
            return done("split", "Vec[String]", "Str")
        if op in ("trim", "as_bytes", "cut") or (op == "as_str" and typ == "String"):
            if typ == "Str":
                c.tf.expr_alias[e.node_id] = dict(c._borrow_record(e.obj), readonly=True)
            else:
                owner = e.obj
                while isinstance(owner, TupleIndex):
                    owner = owner.obj
                root = c._place_root(owner, scopes)
                if root is None and c._in_constant(owner):
                    c.tf.expr_alias[e.node_id] = dict(STATIC_BORROW)
                    return done(op, "Slice[u8]" if op == "as_bytes" else "Str")
                if root is None:
                    bad("give this value a name first: 'let items = ...'")
                c.tf.expr_alias[e.node_id] = {"kind": "view_alias", "readonly": True, **c._looks_into(owner, root[0])}
            if op == "cut":
                for bound in e.args:
                    c._check_usize_arg(bound, scopes, "slice bound", position=True)
                c.tf.builtin_calls[e.node_id] = {"kind": "lib_cut", "receiver": typ}
                return c._store(e, "Str")
            return done(op, "Slice[u8]" if op == "as_bytes" else "Str")
        if op=="clone" and typ=="String":
            return done("str_clone","String")
        if op=="push_str" and typ=="String":
            return done("push_str","void","Str")
        if op in ("__push_i64", "__push_u64", "__push_f64", "__push_f32") and typ == "String":
            return done(op[2:], "void", op[-3:])
        if op == "__push_word" and typ == "String":
            return done("push_word", "void", "i64")
        if op == "__word_at":
            return done("word_at", "i64", "usize")
        if op=="push_byte" and typ=="String":
            return done("push_byte","void","u8")
        if op in ("contains","starts_with","ends_with") and typ in ("String","Str"):
            return done("str_" + op, "bool", "Str")
        if op in ("find", "find_last") and typ in ("String","Str"):
            return done("str_" + op, "Option[usize]", "Str")
        if op in ("cmp", "eq"):
            return done(op, "i32" if op == "cmp" else "bool", "Str")
    if receiver:
        c._no_method(e, typ)
    bad("unsupported library operation "+name)


def _check_set(c, e, scopes, receiver, op, typ, bad, done):
    k = args_of(typ)[0]
    k = stored_key(k)
    if not receiver and op in ("new", "with_capacity"):
        return done("set_new", typ, *(("usize",) if op=="with_capacity" else ()))
    if not receiver:
        bad("expected a receiver")
    if op in ("insert", "remove", "clear"):
        c._mutable_receiver_prefix(e, scopes, op)
    if op == "clear":
        return done("set_clear", "void")
    if op == "insert":
        return done("set_insert", "bool", k)
    if op in ("to_vec", "__keys"):
        return done("set_keys", made("Vec", k))
    if op in ("contains", "remove"):
        query = k
        if k == "String" and len(e.args) == 1:
            query = c.check_expr(e.args[0], scopes)
            if query not in ("String", "Str"):
                bad("expected text")
            query = "Str"
        return done("set_"+op, "bool", query)
    c._no_method(e, typ)


def _check_ffi(c, e, scopes, op, bad, done):
    c.require_unsafe(e)
    types = ["void" if t == "void" else c.validate_type(t, e) for t in e.type_args]
    if op in ("addr_of", "addr_of_mut") and len(e.args) == 1:
        arg = e.args[0]
        if op == "addr_of_mut":
            if not isinstance(arg, InOutArg):
                bad("addr_of_mut requires mut")
            c._check_mutable_place(arg, scopes, op)
            arg = arg.expr
        t = c.check_expr(arg, scopes)
        if not c._ptr_element(t):
            bad(f"C does not know how a {t} lies in memory")
        c.tf.builtin_calls[e.node_id] = {"kind":"lib_addr"}
        return c._store(e, ("CMutPtr" if op == "addr_of_mut" else "CPtr") + "[" + t + "]")
    if op == "cptr_to_slice" and len(e.args) == 2:
        t = c.check_expr(e.args[0], scopes)
        if not is_a(t, "CPtr", "CMutPtr") or c._is_opaque(args_of(t)[0]):
            bad(f"this reads values that lie behind a pointer, and what lies behind a {t} is not known")
        c.tf.expr_alias[e.node_id] = dict(STATIC_BORROW, readonly=is_a(t, "CPtr"), elem=args_of(t)[0])
        return done(op, made("Slice", *args_of(t)), t, "usize")
    if op == "text" and len(e.args) == 1:  # made by `_for_c`
        return done("c_text", "CPtr[u8]", "Str")
    if op in ("box_into_raw", "box_from_raw") and len(types) == 1:
        if is_borrow_type(types[0]):
            c.error(E.E230_VIEW_KEPT, "cannot box borrowed data", e)
        return done(op, "RawPtr", types[0]) if op == "box_into_raw" else done(op, types[0], "RawPtr")
    if op in ("with_box_mut", "with_cstr") and len(e.args) == 2:
        arg, clo = e.args
        if not isinstance(clo, ClosureExpr) or len(clo.params) != 1:
            bad("expected an inline closure")
        arg_t = c.check_expr(arg, scopes)
        if op == "with_box_mut":
            if not types or arg_t != "RawPtr":
                bad("expected box type and RawPtr")
            t = types[0]
        else:
            if arg_t not in ("Str","String"):
                bad("expected string")
            t = "CPtr[u8]"
        scopes.push()
        c.tf.decl_types[clo.node_id] = t
        mutable = op == "with_box_mut"
        c.now.mutable[clo.node_id] = mutable
        scopes.define(clo.params[0], VarInfo(clo.node_id, t, mutable=mutable, is_param=False, mode="inline", name=clo.params[0]))
        try:
            if len(types) == 2:
                want = types[1]
            elif op == "with_cstr" and len(types) == 1:
                want = types[0]
            else:
                want = None
            ret = c.check_expr(clo.body, scopes, expected=want)
            if want and ret != want:
                bad("closure result type mismatch")
            if is_borrow_type(ret) or (op == "with_cstr" and is_ptr(ret)):
                c.error(E.E231_VIEW_RETURNED, "cannot return a scoped borrow", clo)
        finally:
            scopes.pop()
        c.tf.builtin_calls[e.node_id] = {"kind":"lib_" + op, "inner": t}
        return c._store(e, ret)
    bad("invalid ffi operation or type arguments")


def _check_rng(c, e, scopes, op, bad, done):
    if not isinstance(e.obj, Var):
        bad("the numbers come from a variable that changes")
    if not c.now.mutable.get((c._place_root(e.obj, scopes) or (None,))[0]):
        c.error(E.E203_IMMUTABLE_PLACE, "this changes the generator, and it cannot be changed here", e,
                suggested_fix="declare the Rng with 'var rng = Rng.from_seed(...)'")
    if op == "next_u64":
        return done("rng_u64", "u64")
    if op == "next_f64":
        return done("rng_f64", "f64")
    if op == "range_i64":
        return done("rng_range", "i64", "i64", "i64")
    bad("unknown Rng method ." + op + "()")


def _check_sort(c, e, scopes, bad):
    """`__sort_by(mut items, |a, b| order)`, which `items.sort_by(...)` stands for; order is below 0 when a comes first."""
    items, clo = e.args[0].expr, e.args[1]
    seq_t = c.check_expr(items, scopes)
    root = c._place_root(items, scopes)
    if root is None or not c.now.mutable.get(root[0], False):
        c.error(E.E203_IMMUTABLE_PLACE, "sort_by() changes the list itself", items, suggested_fix="use sorted_by(...) for a sorted copy")
    elem = list_elem(seq_t)
    if clo.is_block:
        bad("the order of two items is one value, not a block")
    params = []
    scopes.push()
    try:
        for name in clo.params:
            decl = c._decl_id(clo, name)
            scopes.define(name, VarInfo(decl, elem, mutable=False, is_param=False, mode="closure", name=name))
            c.tf.decl_types[decl], c.now.mutable[decl] = elem, False
            params.append((decl, name, elem))
        with c._no_exit("a sort_by closure"):
            order = c.check_expr(clo.body, scopes, expected="i32")
        if order != "i32":
            bad(f"a sort_by closure gives a bool or a number, not {order}")
    finally:
        scopes.pop()
    c.tf.closures[clo.node_id] = {"kind": "sort_by", "elem": elem, "params": params, "ret": "i32"}
    c.tf.builtin_calls[e.node_id] = {"kind": "lib_sort_by", "elem": elem, "seq_type": seq_t, "closure_id": clo.node_id, "params": params,
                                       "natural": natural_order(clo.body, *clo.params, elem)}
    return c._store(e, "void")


def _check_print(c, e, scopes, bad):
    """io::print(anything): the value is turned into text first."""
    if len(e.args) > 1:
        bad(f'{e.name} prints one value; use f"{{a}} {{b}}" for several')
    text = e.args[0] if e.args else c._new(e, Lit, value="")
    if c.check_expr(text, scopes) not in ("Str", "String"):
        text = c._new(text, Call, name="__fmt", args=(text,))
    return c._replace(e, c._new(e, Call, name=e.name + "_str", args=(text,)), scopes)


def _check_try(c, e, scopes, bad):
    if len(e.args) != 1:
        bad("invalid use of ?")
    c._check_exit("?", e)
    src = c.check_expr(e.args[0], scopes)
    dst = c.now.return_type
    if is_a(src, "Option") and is_a(dst, "Option"):
        ok = c.enums[src][0][1][0]
        c.tf.builtin_calls[e.node_id] = {"kind":"lib_try", "receiver":src, "is_option": True, "return_type": dst}
        return c._store(e, ok)
    if is_a(src, "Result") and is_a(dst, "Option"):  # the reason is dropped
        there = c._new(e, MethodCall, obj=e.args[0], name="ok", args=())
        return c._replace(e, c._new(e, Call, name=e.name, args=(there,)), scopes)
    if not is_a(src, "Result") or not is_a(dst, "Result"):
        kind, text = type_node(src).head, render(e.args[0])
        if kind not in ("Option", "Result"):
            c.error(E.E204_TYPE_MISMATCH, f"'?' is for a value that may be missing or an error, and '{text}' is {src}", e,
                    suggested_fix="remove the '?'")
        if is_a(dst, "Result"):
            c.error(E.E204_TYPE_MISMATCH, f"'?' on '{text}' has no error to pass on", e, suggested_fix=f"write '{text} ?? fail \"reason\"'")
        c.error(E.E204_TYPE_MISMATCH, "'?' passes on " + ("an error" if kind == "Result" else "None") + ", and this function returns "
                + (dst if dst and dst != "void" else "nothing"), e,
                suggested_fix=f"let it return '{dst or 'T'}{' or str' if kind == 'Result' else '?'}', or write '{text} ?? other'"
                if dst != "void" or kind != "Result" else f"write 'or str' behind its parameters, or '{text} ?? panic(\"reason\")'")
    ok, err = c.enums[src][0][1][0], c.enums[src][1][1][0]
    if c.enums[dst][1][1] != (err,):
        wants = c.enums[dst][1][1][0]
        reason = c._hidden(e, "reason")
        variants = [name for name, held in c.enums.get(wants, ()) if tuple(held) == (err,)]
        if wants == "String":  # the reason as text
            why = c._new(e, Call, name="__fmt", args=(*((c._new(e, Lit, value="error "),) if err == "i32" else ()), c._var(e, reason)))
        elif len(variants) == 1:
            why = c._new(e, EnumInit, enum_name=known(wants), variant=variants[0], args=(c._var(e, reason),))
        else:
            c.error(E.E204_TYPE_MISMATCH, f"'?' passes on an error of type {err}, and this function gives back {wants}", e,
                    suggested_fix=f"write '{render(e.args[0])}.map_err(|e| ...)?'" + (
                        f", or add a variant with one {err} to {wants}" if wants in c.enums and not variants else ""))
        there = c._new(e, MethodCall, obj=e.args[0], name="map_err", args=(c._new(e, ClosureExpr, params=(reason,), types=(None,), body=why),))
        return c._replace(e, c._new(e, Call, name=e.name, args=(there,)), scopes)
    c.tf.builtin_calls[e.node_id] = {"kind":"lib_try", "receiver":src, "error":err, "is_option": False, "return_type": dst}
    return c._store(e,ok)
