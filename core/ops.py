"""Single contract for builtin operation kinds emitted by `sema/` and consumed by `interp/`, `codegen/`, and `tools/`.

Every kind emitted by sema must be listed here; `interp/builtins.py` and `codegen/builtins.py` build
their dispatch tables from this contract and refuse to import when a handler is missing or extra.
"""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class OpSpec:
    kind: str
    category: str
    mutates_receiver: bool = False
    effect: str | None = None
    may_keep_operands: bool = False    # ownership pass: the callee may store or consume its arguments/receiver
    may_consume_receiver: bool = False  # ownership pass: a method call may take the value out of its receiver
    # MIR ownership roles, aligned with the generic Builtin instruction arguments (including `receiver`).
    # Tokens: "receiver", "read", "move", "share"; ("move*",) means every argument is `move`.
    mir_roles: tuple[str, ...] = ()
    # Rule identity/version referenced by diagnostics and MIR lowering (Phase 7
    # single rule source); complex checks stay in handler functions keyed by kind.
    rule_version: int = 1


MIR_ROLE_TOKENS = frozenset({"receiver", "read", "move", "share", "move*"})

# ---- shared LLVM integer spellings for the AST and MIR code generators ----
INT_PLAIN_OPS = {"+": "add", "-": "sub", "*": "mul", "+%": "add", "-%": "sub", "*%": "mul"}
INT_OVERFLOW_OPS = {"+": "add", "-": "sub", "*": "mul"}
INT_BITWISE_OPS = {"&": "and", "|": "or", "^": "xor"}
INT_DIV_OPS = {"/": "div", "%": "rem"}
DIV_ZERO_TEXT = "division by zero, or a result that does not fit"
SHIFT_RANGE_TEXT = "shift amount out of range"


def next_tmp(owner, prefix: str) -> str:
    owner.tmp_counter += 1
    return f"%{prefix}{owner.tmp_counter}"


def next_label(owner, prefix: str) -> str:
    owner.label_counter += 1
    return f"{prefix}_{owner.label_counter}"


def _spec(kind: str, category: str, mutates_receiver: bool = False, effect: str | None = None,
          *, may_keep_operands: bool = False, may_consume_receiver: bool = False,
          mir_roles: tuple[str, ...] = ()) -> tuple[str, OpSpec]:
    return kind, OpSpec(kind, category, mutates_receiver, effect, may_keep_operands,
                        may_consume_receiver, mir_roles)


_RAW_OPS: tuple[tuple[str, OpSpec], ...] = (
    # ---- Standard library APIS (33 operations, dispatched via CODEGEN_OPS / INTERP_OPS) ----
    _spec("lib_env_args", "stdlib", effect="env"),
    _spec("lib_env_var", "stdlib", effect="env"),
    _spec("lib_println_str", "stdlib", effect="io"),
    _spec("lib_print_str", "stdlib", effect="io"),
    _spec("lib_eprintln", "stdlib", effect="io"),
    _spec("lib_read_line", "stdlib", effect="io"),
    _spec("lib_fs_read", "stdlib", effect="fs"),
    _spec("lib_fs_write", "stdlib", effect="fs"),
    _spec("lib_fs_append", "stdlib", effect="fs"),
    _spec("lib_fs_list", "stdlib", effect="fs"),
    _spec("lib_fs_make_folder", "stdlib", effect="fs"),
    _spec("lib_fs_remove", "stdlib", effect="fs"),
    _spec("lib_fs_move", "stdlib", effect="fs"),
    _spec("lib_fs_copy", "stdlib", effect="fs"),
    _spec("lib_fs_size", "stdlib", effect="fs"),
    _spec("lib_fs_modified", "stdlib", effect="fs"),
    _spec("lib_fs_is_link", "stdlib", effect="fs"),
    _spec("lib_fs_temp_folder", "stdlib", effect="fs"),
    _spec("lib_fs_is_folder", "stdlib", effect="fs"),
    _spec("lib_read_bytes", "stdlib", effect="fs"),
    _spec("lib_write_bytes", "stdlib", effect="fs"),
    _spec("lib_fs_exists", "stdlib", effect="fs"),
    _spec("lib_clock_ns", "stdlib", effect="clock"),
    _spec("lib_clock_unix", "stdlib", effect="clock"),
    _spec("lib_clock_local", "stdlib", effect="clock"),
    _spec("lib_now", "stdlib", effect="clock"),
    _spec("lib_sleep", "stdlib", effect="clock"),
    _spec("lib_proc_run", "stdlib", effect="proc"),
    _spec("lib_exit", "stdlib", effect="proc"),
    _spec("lib_random_unit", "stdlib", effect="rand"),
    _spec("lib_random_between", "stdlib", effect="rand"),
    _spec("lib_secret_differ", "stdlib"),
    _spec("lib_secret_wipe", "stdlib"),

    # ---- Vectors ----
    _spec("vec_new", "vec"),
    _spec("vec_push", "vec", mutates_receiver=True, may_keep_operands=True, mir_roles=("receiver", "move")),
    _spec("vec_pop", "vec", mutates_receiver=True),
    _spec("vec_try_pop", "vec", mutates_receiver=True),
    _spec("vec_clear", "vec", mutates_receiver=True),
    _spec("vec_reserve", "vec", mutates_receiver=True),
    _spec("vec_resize", "vec", mutates_receiver=True, may_keep_operands=True, mir_roles=("receiver", "read", "move")),
    _spec("vec_truncate", "vec", mutates_receiver=True),
    _spec("vec_swap", "vec", mutates_receiver=True),
    _spec("vec_swap_remove", "vec", mutates_receiver=True),
    _spec("vec_reverse", "vec", mutates_receiver=True),
    _spec("vec_sort", "vec", mutates_receiver=True),
    _spec("vec_extend_from_slice", "vec", mutates_receiver=True),
    _spec("vec_clone", "vec"),
    _spec("vec_capacity", "vec"),

    # ---- Slices & views ----
    _spec("slice_view", "slice"),
    _spec("slice_first", "slice"),
    _spec("slice_last", "slice"),
    _spec("slice_fill", "slice", mutates_receiver=True),
    _spec("slice_swap", "slice", mutates_receiver=True),
    _spec("slice_copy_from_slice", "slice", mutates_receiver=True),
    _spec("split_at", "slice"),

    # ---- Arenas ----
    _spec("arena_new", "arena"),
    _spec("arena_alloc", "arena"),
    _spec("arena_mark", "arena"),
    _spec("arena_rewind", "arena", mutates_receiver=True),
    _spec("arena_reset", "arena", mutates_receiver=True),
    _spec("arena_used", "arena"),
    _spec("arena_capacity", "arena"),

    # ---- Maps & Sets ----
    _spec("map_slot", "map"),
    _spec("lib_map_new", "map"),
    _spec("lib_insert", "map", mutates_receiver=True, may_keep_operands=True, mir_roles=("receiver", "move", "move")),
    _spec("lib_get", "map"),
    _spec("lib_look", "map"),
    _spec("lib_remove", "map", mutates_receiver=True),
    _spec("lib_contains", "map"),
    _spec("lib_map_clear", "map", mutates_receiver=True),
    _spec("lib_map_keys", "map"),
    _spec("lib_set_new", "set"),
    _spec("lib_set_insert", "set", mutates_receiver=True, may_keep_operands=True, mir_roles=("receiver", "move")),
    _spec("lib_set_remove", "set", mutates_receiver=True),
    _spec("lib_set_contains", "set"),
    _spec("lib_set_clear", "set", mutates_receiver=True),
    _spec("lib_set_keys", "set"),

    # ---- Strings, parsing, formatting ----
    _spec("lib_new", "text"),
    _spec("lib_from_str", "text"),
    _spec("lib_literal", "text"),
    _spec("lib_utf8", "text"),
    _spec("lib_trim", "text"),
    _spec("lib_cut", "text"),
    _spec("lib_as_str", "text"),
    _spec("lib_as_bytes", "text"),
    _spec("lib_split", "text"),
    _spec("lib_str_clone", "text"),
    _spec("lib_push_str", "text", mutates_receiver=True),
    _spec("lib_push_byte", "text", mutates_receiver=True),
    _spec("lib_push_i64", "text", mutates_receiver=True),
    _spec("lib_push_u64", "text", mutates_receiver=True),
    _spec("lib_push_f64", "text", mutates_receiver=True),
    _spec("lib_push_f32", "text", mutates_receiver=True),
    _spec("lib_push_word", "text", mutates_receiver=True),
    _spec("lib_word_at", "text"),
    _spec("lib_str_contains", "text"),
    _spec("lib_str_starts_with", "text"),
    _spec("lib_str_ends_with", "text"),
    _spec("lib_str_find", "text"),
    _spec("lib_str_find_last", "text"),
    _spec("lib_str_parse_i64", "text"),
    _spec("lib_str_parse_f64", "text"),
    _spec("lib_text_fixed", "text"),
    _spec("lib_text_i64", "text"),
    _spec("lib_text_u64", "text"),
    _spec("lib_text_f64", "text"),
    _spec("lib_text_f32", "text"),
    _spec("lib_cmp", "text"),
    _spec("lib_eq", "text"),
    _spec("lib_len", "text"),

    # ---- Option / Result / control / ownership ----
    _spec("lib_opt_is_some", "control"),
    _spec("lib_opt_is_none", "control"),
    _spec("lib_res_is_ok", "control"),
    _spec("lib_res_is_err", "control"),
    _spec("lib_try", "control", may_keep_operands=True),
    _spec("lib_unwrap_or", "control", may_keep_operands=True, may_consume_receiver=True),
    _spec("lib_panic", "control"),
    _spec("lib_hole", "control"),
    _spec("lib_box", "memory", may_keep_operands=True, mir_roles=("move",)),
    _spec("lib_take", "memory"),
    _spec("lib_copy", "memory"),
    _spec("deep_clone", "memory"),
    _spec("lib_sort_by", "seq"),
    _spec("array_of", "array", may_keep_operands=True, mir_roles=("move*",)),
    _spec("array_fill", "array", may_keep_operands=True, mir_roles=("move", "read")),
    _spec("constant", "const"),

    # ---- RNG ----
    _spec("lib_rng_seed", "rng"),
    _spec("lib_rng_u64", "rng", mutates_receiver=True),
    _spec("lib_rng_f64", "rng", mutates_receiver=True),
    _spec("lib_rng_range", "rng", mutates_receiver=True),

    # ---- Concurrency ----
    _spec("lib_chan_new", "shared"),
    _spec("lib_chan_send", "shared", may_keep_operands=True),
    _spec("lib_chan_receive", "shared"),
    _spec("lib_chan_close", "shared"),
    _spec("lib_mutex_new", "shared", may_keep_operands=True, mir_roles=("move",)),
    _spec("lib_into_inner", "shared", may_consume_receiver=True),
    _spec("lib_atomic_new", "shared"),
    _spec("lib_atomic_load", "shared"),
    _spec("lib_atomic_store", "shared"),
    _spec("lib_atomic_swap", "shared"),
    _spec("lib_atomic_cmp", "shared"),
    _spec("lib_atomic_add", "shared"),
    _spec("lib_atomic_sub", "shared"),
    _spec("lib_atomic_min", "shared"),
    _spec("lib_atomic_max", "shared"),

    # ---- FFI & pointers ----
    _spec("lib_is_null", "ffi"),
    _spec("lib_as_ptr", "ffi"),
    _spec("lib_as_mut_ptr", "ffi"),
    _spec("lib_addr", "ffi"),
    _spec("lib_c_text", "ffi"),
    _spec("lib_from_cstr", "ffi"),
    _spec("lib_cptr_to_slice", "ffi"),
    _spec("lib_box_into_raw", "ffi", may_keep_operands=True),
    _spec("lib_box_from_raw", "ffi"),
    _spec("lib_with_box_mut", "ffi"),
    _spec("lib_with_cstr", "ffi"),
)

BUILTIN_OPS: dict[str, OpSpec] = dict(_RAW_OPS)
MUTATING_KINDS: frozenset[str] = frozenset(kind for kind, spec in BUILTIN_OPS.items() if spec.mutates_receiver)

# Operations the MIR lowering emits for itself, outside the sema builtin vocabulary.
# They still carry the same ownership-role contract as OpSpec.
MIR_INTERNAL_OPS: dict[str, OpSpec] = {
    spec.kind: spec for spec in (
        OpSpec("__len", "mir-internal", mir_roles=("receiver",)),
        OpSpec("__getitem", "mir-internal", mir_roles=("receiver", "read")),
        OpSpec("__setitem", "mir-internal", mutates_receiver=True, mir_roles=("receiver", "read", "move")),
        OpSpec("__iter_item", "mir-internal", mir_roles=("receiver", "read")),
        OpSpec("__clone", "mir-internal", mir_roles=("receiver",)),
        OpSpec("__const_seq", "mir-internal", mir_roles=("move*",)),
        OpSpec("__box_share", "mir-internal", mir_roles=("share",)),
        OpSpec("mutex_get", "mir-internal", mir_roles=("receiver",)),
        OpSpec("mutex_set", "mir-internal", mir_roles=("receiver", "read")),
    )
}


def mir_spec(kind: str) -> OpSpec | None:
    """The declaration for a MIR Builtin kind, whether it came from sema or lowering."""
    return BUILTIN_OPS.get(kind) or MIR_INTERNAL_OPS.get(kind)


def mir_move_operands(kind: str, arg_count: int) -> list[int]:
    """Argument positions that carry ownership into the operation (before checking the type)."""
    spec = mir_spec(kind)
    roles = spec.mir_roles if spec is not None else ()
    if roles == ("move*",):
        return list(range(arg_count))
    return [i for i, role in enumerate(roles[:arg_count]) if role == "move"]


def mir_required_moved(kind: str, arg_owned) -> tuple[int, ...]:
    """Exact `moved` metadata required for the argument types (owned flags) of one Builtin."""
    spec = mir_spec(kind)
    roles = spec.mir_roles if spec is not None else ()
    if roles == ("move*",):
        return tuple(i for i, owned in enumerate(arg_owned) if owned)
    return tuple(i for i, (role, owned) in enumerate(zip(roles, arg_owned))
                 if role == "move" and owned)


def assert_builtin_kinds(typed) -> None:
    """Fail loudly if sema emitted an operation kind that neither dispatch table knows."""
    unknown = sorted({
        info.get("kind")
        for tf in typed.functions.values()
        for info in tf.builtin_calls.values()
        if info.get("kind") not in BUILTIN_OPS
    })
    if unknown:
        raise RuntimeError(f"sema emitted builtin kinds missing from core.ops.BUILTIN_OPS: {unknown}")


@dataclass(frozen=True)
class BuiltinRule:
    """Declarative MIR builtin type signature, interpreted by `mir/builtins.py`.

    receiver: "" (must have no receiver), "any", "vec", "vec_array", "seq", "text", "map", "set",
              "map_set", "mutex", "sized".
    args: patterns: concrete type name, "any", "integer", "text", "number", "elem" (receiver sequence
          element), "seq_elem" (a sequence of the receiver's element), "map_key", "map_value",
          "set_key", "mutex_inner", "map_or_set_key", "u8_seq".
    result: "" (unchecked), "void", concrete type name, "int", "text", "receiver", "vec_elem",
            "option_vec_elem", "seq_elem", "option_seq_elem", "map_value", "option_map_value",
            "map_key_vec", "set_key_vec", "mutex_inner", "mutex_of_arg0", "option_int",
            "slice_u8", "vec_text", "enum_result_2".
    check: name of the custom validator in `mir/builtins.py` for kinds that need metadata or
           element-dependent logic beyond the patterns above.
    """

    receiver: str = ""
    args: tuple[str, ...] = ()
    result: str = ""
    check: str = ""


def _rules(kinds, receiver="", args=(), result="", check=""):
    rule = BuiltinRule(receiver, tuple(args), result, check)
    return [(kind, rule) for kind in kinds]


# The single source of truth for MIR builtin signatures. Every kind in
# `mir/builtins.py::SUPPORTED_KINDS` must appear here exactly once.
BUILTIN_RULES: dict[str, BuiltinRule] = dict([
    *_rules(("__len", "lib_len"), "sized", (), "usize"),
    *_rules(("__getitem",), check="getitem"),
    *_rules(("map_slot",), "map", ("map_key",), "map_value"),
    *_rules(("__setitem",), check="setitem"),
    *_rules(("__iter_item",), check="iter_item"),
    *_rules(("__clone",), "any", (), "receiver"),
    *_rules(("__const_seq",), check="const_seq"),
    *_rules(("lib_box",), check="box"),
    *_rules(("__box_share",), check="box_share"),
    *_rules(("vec_new",), check="vec_new"),
    *_rules(("vec_push",), "vec", ("elem",), "void"),
    *_rules(("vec_pop",), "vec", (), "vec_elem"),
    *_rules(("vec_try_pop",), "vec", (), "option_vec_elem"),
    *_rules(("vec_clear",), "vec", (), "void"),
    *_rules(("vec_reserve",), "vec", ("integer",), "void"),
    *_rules(("vec_capacity",), "vec", (), "usize"),
    *_rules(("vec_resize",), "vec", ("integer", "elem"), "void"),
    *_rules(("vec_truncate",), "vec", ("integer",), "void"),
    *_rules(("vec_swap",), "vec_array", ("integer", "integer"), "void"),
    *_rules(("vec_swap_remove",), "vec", ("integer",), "vec_elem"),
    *_rules(("vec_reverse", "vec_sort"), "vec_array", (), "void"),
    *_rules(("vec_extend_from_slice",), "vec", ("seq_elem",), "void"),
    *_rules(("vec_clone", "deep_clone"), check="clone"),
    *_rules(("lib_sort_by",), check="sort_by"),
    *_rules(("array_of",), check="array_of"),
    *_rules(("array_fill",), check="array_fill"),
    *_rules(("slice_view",), check="slice_view"),
    *_rules(("slice_first", "slice_last"), "seq", (), "option_seq_elem"),
    *_rules(("slice_fill",), "seq", ("elem",), "void"),
    *_rules(("slice_swap",), "seq", ("integer", "integer"), "void"),
    *_rules(("slice_copy_from_slice",), "seq", ("seq_elem",), "void"),
    *_rules(("lib_map_new",), check="map_new"),
    *_rules(("lib_map_clear",), "map", (), "void"),
    *_rules(("lib_insert",), "map", ("map_key", "map_value"), "void"),
    *_rules(("lib_get", "lib_look"), "map", ("map_key",), "option_map_value"),
    *_rules(("lib_contains",), "map_set", ("map_or_set_key",), "bool"),
    *_rules(("lib_remove",), "map", ("map_key",), "bool"),
    *_rules(("lib_map_keys",), "map", (), "map_key_vec"),
    *_rules(("lib_set_new",), check="set_new"),
    *_rules(("lib_set_insert", "lib_set_remove"), "set", ("set_key",), "bool"),
    *_rules(("lib_set_clear",), "set", (), "void"),
    *_rules(("lib_set_keys",), "set", (), "set_key_vec"),
    *_rules(("lib_set_contains",), "set", ("set_key",), "bool"),
    *_rules(("lib_mutex_new",), "", ("any",), "mutex_of_arg0"),
    *_rules(("mutex_get", "lib_into_inner"), "mutex", (), "mutex_inner"),
    *_rules(("mutex_set",), "mutex", ("mutex_inner",), "void"),
    *_rules(("lib_atomic_new",), check="atomic_new"),
    *_rules(("lib_atomic_load", "lib_atomic_store", "lib_atomic_swap", "lib_atomic_cmp",
             "lib_atomic_add", "lib_atomic_sub", "lib_atomic_min", "lib_atomic_max"), check="atomic"),
    *_rules(("lib_new", "lib_from_str"), check="text_new"),
    *_rules(("lib_str_clone", "lib_as_str"), "text", (), "text"),
    *_rules(("lib_as_bytes",), "text", (), "slice_u8"),
    *_rules(("lib_push_str",), "text", ("text",), "void"),
    *_rules(("lib_push_i64",), "text", ("i64",), "void"),
    *_rules(("lib_push_u64",), "text", ("u64",), "void"),
    *_rules(("lib_push_f64",), "text", ("f64",), "void"),
    *_rules(("lib_push_f32",), "text", ("f32",), "void"),
    *_rules(("lib_push_byte", "lib_push_word"), "text", ("integer",), "void"),
    *_rules(("lib_word_at",), "text", ("integer",), "int"),
    *_rules(("lib_str_contains", "lib_str_starts_with", "lib_str_ends_with"), "text", ("text",), "bool"),
    *_rules(("lib_str_find", "lib_str_find_last"), "text", ("text",), "option_int"),
    *_rules(("lib_cmp",), "text", ("text",), "int"),
    *_rules(("lib_eq",), "text", ("text",), "bool"),
    *_rules(("lib_trim",), "text", (), "text"),
    *_rules(("lib_cut",), "text", ("integer", "integer"), "text"),
    *_rules(("lib_split",), "text", ("text",), "vec_text"),
    *_rules(("lib_utf8",), "", ("u8_seq",), "enum_result_2"),
    *_rules(("lib_text_fixed",), "", ("number", "integer"), "text"),
    *_rules(("lib_text_i64",), "", ("i64",), "text"),
    *_rules(("lib_text_u64",), "", ("u64",), "text"),
    *_rules(("lib_text_f64",), "", ("f64",), "text"),
    *_rules(("lib_text_f32",), "", ("f32",), "text"),
    *_rules(("lib_str_parse_i64", "lib_str_parse_f64"), "text", (), "enum_result_2"),
    *_rules(("lib_print_str", "lib_println_str", "lib_eprintln"), "", ("text",), "void"),
])
