"""What all checks share: the checked program and its functions, scopes, facts about types."""
from __future__ import annotations

from dataclasses import dataclass, field
from functools import cached_property, lru_cache
from typing import Any, Callable, NamedTuple

from core.layout import INT_TYPES, PRIM_SIZES, SIGNED_INTS, in_memory
from core.tree import Binary, BlockExpr, Call, Cast, IfExpr, Lit, Match, Var, operands
from core.types import LIVE, args_of, is_a, is_shared

MUTATING_KINDS = frozenset("""
    vec_push vec_pop vec_clear vec_reserve vec_resize vec_swap vec_reverse vec_extend_from_slice
    arena_rewind arena_reset lib_insert lib_remove lib_push_str lib_push_i64 lib_push_u64 lib_push_f64 lib_push_f32
    lib_push_byte lib_map_clear slice_fill slice_swap slice_copy_from_slice
    lib_rng_u64 lib_rng_f64 lib_rng_range
    lib_set_insert lib_set_remove lib_set_clear vec_truncate vec_swap_remove vec_try_pop vec_sort
""".split())

NUMBER_METHODS = {  # name: (the numbers that have it, how many more numbers it takes, what it gives; None: the same type)
    **dict.fromkeys(("sqrt", "floor", "ceil", "round", "sin", "cos", "exp", "ln"), ("float", 0, None)), "pow": ("float", 1, None),
    "abs": ("any", 0, None), "min": ("any", 1, None), "max": ("any", 1, None),
    **dict.fromkeys(("is_nan", "is_inf", "is_finite"), ("float", 0, "bool")), **dict.fromkeys(("popcnt", "ctz", "clz"), ("int", 0, "i64")),
}
ALLOWED_ATTRIBUTES = {"export_c"}  # what the language itself gives; extensions supply an AttributePolicy
ALLOWED_STRUCT_ATTRIBUTES = {"repr_c"}


@dataclass
class AttributePolicy:
    """Single attribute authority passed into sema: extension-owned names, validators and semantic flags.
    Sema does not import extensions and never special-cases their attribute names."""
    names: frozenset[str] = frozenset()
    validators: dict[str, Callable[[Any, Any], list]] = field(default_factory=dict)
    flags: dict[str, frozenset[str]] = field(default_factory=dict)

U64_MAX = (1 << 64) - 1
BINARY_OPS = {"+", "-", "*", "/", "%", "+%", "-%", "*%", "&", "|", "^", "<<", ">>"}
ARENA_TYPE = "Arena"


def is_unsigned(t: str) -> bool:
    return t in INT_TYPES and t not in SIGNED_INTS


def int_bits(t: str) -> int:
    return PRIM_SIZES[t] * 8


@lru_cache(maxsize=64)
def int_range(t: str):
    bits = int_bits(t)
    if is_unsigned(t):
        return 0, (1 << bits) - 1
    return -(1 << (bits - 1)), (1 << (bits - 1)) - 1


def wrap_int(v: int, typ: str) -> int:
    """The bits of `v` that fit into `typ`, as a number of that type."""
    lo, hi = int_range(typ)
    return v if lo <= v <= hi else (v - lo) % (hi - lo + 1) + lo


def bare_index(e):
    """The index without casts to i64 or usize."""
    while isinstance(e, Cast) and e.type in ("i64", "usize"):
        e = e.expr
    return e


def affine_index(e, is_index) -> tuple[int, int] | None:
    """Return (stride, offset) for stride * i + offset. Callers restrict the allowed range."""
    e = bare_index(e)
    if isinstance(e, Var) and is_index(e):
        return 1, 0
    if isinstance(e, Lit) and type(e.value) is int:
        return 0, e.value
    if not isinstance(e, Binary) or e.op not in ("+", "-", "*"):
        return None
    left, right = affine_index(e.left, is_index), affine_index(e.right, is_index)
    if left is None or right is None:
        return None
    a, b = left
    c, d = right
    if e.op == "+":
        return a + c, b + d
    if e.op == "-":
        return a - c, b - d
    if a == 0:
        return b * c, b * d
    if c == 0:
        return d * a, d * b
    return None


class CallSite(NamedTuple):
    """A particular precondition at a particular call, shared by proof and replay."""
    caller: str
    node_id: int
    line: int
    callee: str
    require_id: int


@dataclass
class TypedFunction:
    """A function with what the checker found out about it. The keys are ids of nodes; a variable has the id of where it is declared."""
    ast: Any
    canonical_name: str = ""
    module_id: str = ""
    is_pub: bool = False
    is_method: bool = False
    signature_text: str = ""
    requires: tuple[str, ...] = ()  # as it is written
    ensures: tuple[str, ...] = ()
    kept: tuple[int, ...] = ()      # which of `ensures` a release build checks too; tools/build.py decides
    kept_requires: tuple[int, ...] = ()  # which of `requires` a release build with --keep-contracts checks
    result_decl_id: int | None = None
    param_types: dict[int, str] = field(default_factory=dict)
    decl_types: dict[int, str] = field(default_factory=dict)
    loop_var_types: dict[int, str] = field(default_factory=dict)
    expr_types: dict[int, str] = field(default_factory=dict)
    resolved: dict[int, int] = field(default_factory=dict)  # each use of a variable -> the variable
    # What a call, a struct, a pattern ... stands for.
    call_targets: dict[int, str] = field(default_factory=dict)
    extern_calls: dict[int, str] = field(default_factory=dict)
    fn_ptr_calls: dict[int, dict] = field(default_factory=dict)
    method_calls: dict[int, dict] = field(default_factory=dict)
    builtin_calls: dict[int, dict] = field(default_factory=dict)
    enum_inits: dict[int, dict] = field(default_factory=dict)
    match_info: dict[int, dict] = field(default_factory=dict)
    tuple_lets: dict[int, dict] = field(default_factory=dict)
    closures: dict[int, dict] = field(default_factory=dict)
    parallel_info: dict[int, dict] = field(default_factory=dict)
    # Which memory a view looks at: of a variable, and of an expression.
    alias_info: dict[int, dict] = field(default_factory=dict)
    expr_alias: dict[int, dict] = field(default_factory=dict)
    # What codegen may leave out.
    bounds_proven: set[int] = field(default_factory=set)
    finite_slice_params: tuple[str, ...] = ()
    finite_compare_nodes: set[int] = field(default_factory=set)
    nsz_compare_nodes: set[int] = field(default_factory=set)
    # Who owns what; `sema/owners/ownership.py` writes these.
    given_away: set[int] = field(default_factory=set)  # each use of a variable that takes its value for good
    holes: dict[int, object] = field(default_factory=dict)  # each `???`, a holes.Hole
    before: object = None  # sema.memory.Acts: it had no mistake the last time and is as it was, so its body is not here
    never_runs: set[int] = field(default_factory=set)  # each statement and last value after a return, break, ...
    attribute_flags: frozenset[str] = frozenset()  # semantic flags declared by the extension that owns each attribute

    @cached_property
    def contract_hash(self) -> str:
        """Changes when the name, the types or the promises do."""
        from sema.types.contracts import compute_contract_hash
        return compute_contract_hash(self.ast)

    def call_site(self, call, callee: str, require_id: int) -> CallSite:
        return CallSite(self.canonical_name or self.ast.name, call.node_id, call.span.line, callee, require_id)

    def mutates_receiver(self, call) -> bool:
        return (self.builtin_calls.get(call.node_id, {}).get("kind") in MUTATING_KINDS
                or call.receiver_inout or self.method_calls.get(call.node_id, {}).get("self_mode") == "inout")

    def promised(self, profile) -> list[tuple]:
        """Each `ensure` that is checked when the function ends, with its text."""
        return [both for i, both in enumerate(zip(self.ast.ensures, self.ensures)) if profile == "debug" or i in self.kept]


@dataclass
class OpenVar:
    """A variable whose type is not known yet: `var v = []`."""
    kind: str
    let: Any
    info: Any
    names: Any  # what each name stood for where the variable starts


@dataclass
class Checking:
    """What the checker keeps in mind while it goes through one function once, `Checker.now`. Nobody reads it later."""
    self_type: str | None = None
    return_type: str | None = None
    contract: str = ""  # "require" or "ensure" while that is checked
    blocks: int = 0  # how many blocks with a 'return' of their own are around this place
    mutable: dict[int, bool] = field(default_factory=dict)  # may the variable be changed?
    # What stands for a node after rewriting.
    rewrites: dict[int, list] = field(default_factory=dict)
    swaps: dict[int, dict] = field(default_factory=dict)
    runs: dict[int, int] = field(default_factory=dict)  # each `parallel for` that goes over runs of rounds -> the loop over the rounds of one
    walks: dict[int, object] = field(default_factory=dict)  # each loop over the items of a map or a set in place -> the table
    frames: list = field(default_factory=list)
    places: dict[int, object] = field(default_factory=dict)  # blocks whose value is a part of what they name: see _after
    closures: dict[int, object] = field(default_factory=dict)
    closure_changes: dict[str, set] = field(default_factory=dict)  # name of a closure -> what it changes, by name
    closure_names: dict[int, dict] = field(default_factory=dict)  # what the names in each closure meant where it was written
    open: dict[int, OpenVar] = field(default_factory=dict)  # variables whose type is not known yet
    vague: list[int] = field(default_factory=list)  # expressions whose type has a gap: they use such a variable
    plain: dict[int, object] = field(default_factory=dict)  # the 'let' of each that was given plain numbers, and no type
    known: dict[int, tuple] = field(default_factory=dict)
    users: dict[int, set] = field(default_factory=dict)
    active: list[int] = field(default_factory=list)
    boxed: dict[int, str] = field(default_factory=dict)  # each `__box(e)` -> what `e` is, so that it is not checked anew without that
    repeats: int = 0
    unsure: int | None = None  # the number of an error that may be none, once a later line says what a variable holds
    chars: set[int] = field(default_factory=set)  # variables of type u8 that hold a character of a text
    negated_literal: object = None
    # Loops, and what they prove.
    loop_labels: list = field(default_factory=list)
    exit_barrier: str = ""
    loop_facts: list = field(default_factory=list)
    slice_lengths: dict[int, object] = field(default_factory=dict)
    equal_lengths: list = field(default_factory=list)


@dataclass
class TypedProgram:
    ast: Any
    functions: dict[str, TypedFunction]
    structs: dict[str, tuple[tuple[str, str], ...]] = field(default_factory=dict)
    enums: dict[str, tuple[tuple[str, tuple[str, ...]], ...]] = field(default_factory=dict)
    function_order: tuple[str, ...] = ()
    struct_meta: dict[str, dict] = field(default_factory=dict)   # is_pub, module_id
    enum_meta: dict[str, dict] = field(default_factory=dict)
    namespace: Any = None
    externs: dict[str, dict] = field(default_factory=dict)
    owning_structs: set[str] = field(default_factory=set)
    ends: dict[str, str] = field(default_factory=dict)  # a struct with a `drop` -> that function
    # How it is built; tools/build.py decides.
    target: str = "win64"
    cpu: str = "avx2"
    profile: str = "release"            # or "debug": every contract is checked, and a debugger can follow
    checked: bool = True                # + - * stop the program when the result does not fit
    debug_traps: bool = False           # it says why and where it stops
    takes_stops: bool = False           # an @export_c function that stops itself says so to its caller, if that wants it
    emit_exe: bool = False
    emit_test_runner: bool = False
    lto: bool = False
    sanitize: str | None = None  # "address" or "thread": clang puts checks around every use of memory
    heap_stats: bool = True
    check_entry_contracts: bool = False # also in a release, where C calls an @export_c function
    keep_contracts: bool = False        # keep required entry checks and unproven postconditions in release
    clang_flags: list[str] = field(default_factory=lambda: ["-mavx2"])
    gpu: bool = False                   # the loops of @gpu functions run on a graphics card if there is one
    # What codegen finds out on the way.
    card: Any = None                    # codegen/card.py: what runs there
    runtime_object: str | None = None
    outlined: dict[str, str] = field(default_factory=dict)  # symbol of a function made from a part of another one -> that one
    debug_info: Any = None
    glue: dict = field(default_factory=dict)
    in_memory: dict[str, bool] = field(default_factory=dict)  # the answers of `lies_in_memory`
    literals: list[str] = field(default_factory=list)
    constant_lists: dict = field(default_factory=dict)
    symbol_uses: dict = field(default_factory=dict)

    def checked_requires(self, tf):
        """The exact entry checks seen by code generation and GPU residency analysis."""
        if self.profile == "debug" or self.check_entry_contracts and any(a.name == "export_c" for a in tf.ast.attributes):
            return range(len(tf.requires))
        return tf.kept_requires if self.keep_contracts else ()

    def lies_in_memory(self, t) -> bool:
        """Whether a list of fixed length lies in the values of this type: for a machine they are addresses, see codegen/base.py."""
        known = self.in_memory
        if t not in known:
            known[t] = in_memory(t, self.structs, self.enums)
        return known[t]

    def ends_in(self, t, seen=()) -> set[str]:
        """The `drop` functions that run when a value of this type ends."""
        if t in seen:
            return set()
        parts = [ft for _, ft in self.structs.get(t, ())] + [ft for _, ps in self.enums.get(t, ()) for ft in ps] + list(args_of(t))
        return ({self.ends[t]} if t in self.ends else set()).union(*(self.ends_in(p, (*seen, t)) for p in parts))


@dataclass
class VarInfo:
    decl_id: int
    type: str
    mutable: bool
    is_param: bool = False
    mode: str = ""
    name: str = ""
    read: int = 0  # when it was first looked up, counted by _Scopes.reads; NEVER for one that is still to be watched


NEVER = -1


class _Abort(Exception):
    pass


class _Scopes:
    def __init__(self):
        self.stack: list[dict[str, VarInfo]] = [{}]
        self.reads = 0  # how many variables without a full type have been looked up for the first time
        self.defined: list[tuple] = []  # (scope, name, what the name stood for before), for `back_to`

    def push(self):
        self.stack.append({})

    def pop(self):
        self.stack.pop()

    def in_current(self, name: str) -> bool:
        return name in self.stack[-1]

    def define(self, name: str, info: VarInfo):
        self.defined.append((self.stack[-1], name, self.stack[-1].get(name)))
        self.stack[-1][name] = info

    def here(self):
        """A place that `back_to` can go back to."""
        return self.reads, len(self.stack), len(self.defined)

    def back_to(self, here):
        """Every name stands for what it did at that place."""
        _reads, depth, count = here
        while len(self.defined) > count:
            scope, name, old = self.defined.pop()
            if old is None:
                del scope[name]
            else:
                scope[name] = old
        del self.stack[depth:]

    def as_now(self):
        """The names of this place, for later: what is declared from here on does not change them."""
        kept = _Scopes()
        kept.stack, kept.reads = [{name: info for scope in self.stack for name, info in scope.items()}], self.reads
        return kept

    def known_as(self, name: str) -> VarInfo | None:
        """`lookup` by someone who only asks, and does not use the variable."""
        return next((scope[name] for scope in reversed(self.stack) if name in scope), None)

    def lookup(self, name: str) -> VarInfo | None:
        for scope in reversed(self.stack):
            if name in scope:
                info = scope[name]
                if info.read == NEVER:
                    info.read = self.reads
                    self.reads += 1
                return info
        return None


@lru_cache(maxsize=8192)
def is_borrow_type(t: str | None) -> bool:
    """True if a value of type t is, or contains, a non-owning view."""
    if not t or t == "void" or t.startswith(("range<", "fn(")) or is_a(t, "CPtr", "CMutPtr"):
        return False
    if t == "Str" or is_a(t, "Slice"):
        return True
    if "[" not in t and "(" not in t:
        return False
    return any(map(is_borrow_type, args_of(t)))


def widens(src: str, dst: str) -> bool:
    if src in INT_TYPES and dst in INT_TYPES:
        lo, hi = int_range(src)
        return int_range(dst)[0] <= lo and hi <= int_range(dst)[1]
    return (src, dst) == ("f32", "f64")


def may_leave(e) -> bool:
    """Can evaluating `e` leave through `?`, return, break or continue?"""
    if isinstance(e, (Match, IfExpr, BlockExpr)) or isinstance(e, Call) and e.name == "__try":
        return True
    return any(may_leave(x) for x in operands(e))


def is_block_expr(e) -> bool:
    """`{ stmts; value }` as a match arm: an `if true` without an else branch."""
    return isinstance(e.test, Lit) and e.test.value is True and e.else_expr is None and not e.else_stmts


def merge_borrows(records):
    """Combine the provenance of several candidate views into one record."""
    records = list(records)
    if len(records) == 1:
        return records[0]
    origins = tuple(dict.fromkeys(s for r in records for s in storage_origins(r.get("base_storage"))))
    bases = {r.get("base_decl") for r in records}
    paths = {tuple(r.get("path", ())) for r in records}
    same = len(bases) == 1
    return {
        "kind": "if_slice", "base_decl": bases.pop() if same else None,
        "base_storage": origins[0] if len(origins) == 1 else ("choice", origins),
        "path": paths.pop() if len(paths) == 1 else (),
        "elem": records[0].get("elem") if records else None,
        "readonly": any(r.get("readonly", False) for r in records),
        "deep": any(r.get("deep", False) for r in records),
    }


STATIC_BORROW = {"kind": "static", "base_decl": None, "base_storage": ("choice", ()), "readonly": True}


def storage_origins(storage):
    """Flattened candidate backing stores, including both sides of a slice if."""
    if storage is None:
        return ()
    return storage[1] if storage[0] == "choice" else (storage,)


def can_clone(t, structs, enums, seen=()) -> bool:
    """Whether a value can be copied: not what several threads share, not an arena, and not what has a `drop` that must run once."""
    if t in seen:
        return True
    if t == "Arena" or is_shared(t):
        return False
    if any(name == LIVE for name, _ in structs.get(t, ())):
        return False
    fields = [ft for _, ft in structs.get(t, ())]
    fields.extend(ft for _, ps in enums.get(t, ()) for ft in ps)
    fields.extend(args_of(t))
    return all(can_clone(ft, structs, enums, (*seen, t)) for ft in fields)
