"""What a program is made of. Every node knows where it stands (span) and has a number of its own (node_id)."""
from __future__ import annotations

import json
import sys
from dataclasses import MISSING, dataclass, field, fields
from typing import Any, ClassVar

from core.diagnostics import Span


# Trees are walked by functions that call themselves. How tall a tree gets is up to the parser: `deeper` and `not_too_tall` in syntax/base.py.
sys.setrecursionlimit(max(sys.getrecursionlimit(), 50_000))

PLAIN = ("Span", "str", "str | None", "int", "bool")  # a field of these types never holds a node


def node(cls):
    """A kind of node: its fields stand in the class as in any dataclass. One `exec` instead of the seven of a frozen dataclass, 60 times
    each time Kaelo starts, and a node is made three times as fast. Two nodes are equal if they are the same one."""
    cls = dataclass(init=False, repr=False, eq=False, match_args=False)(cls)
    names, defaults = [f.name for f in fields(cls)], {f"_{f.name}": f.default for f in fields(cls) if f.default is not MISSING}
    takes = ", ".join(f"{n}=_{n}" if f"_{n}" in defaults else n for n in names)
    scope = {}
    cls.PARTS = tuple(f.name for f in fields(cls) if f.type.partition("#")[0].strip() not in PLAIN)
    exec(f"def __init__(self, {takes}):\n    self.__dict__.update({', '.join(f'{n}={n}' for n in names)})", defaults, scope)
    cls.__init__ = scope["__init__"]
    return cls


@node
class Node:
    PARTS: ClassVar[tuple]  # the fields in which other nodes may lie
    span: Span
    node_id: int

    def __setattr__(self, name, value):
        raise AttributeError(f"a node never changes: make another one with replace(..., {name}=...)")
    __delattr__ = __setattr__

    def __repr__(self):
        return f"{type(self).__name__}({', '.join(f'{k}={v!r}' for k, v in self.__dict__.items() if k != 'span')})"


# ---- expressions ----

@node
class Lit(Node):
    value: Any
    suffix: str | None = None
    char: bool = False      # written 'a'


@node
class Var(Node):
    name: str


@node
class Unary(Node):
    op: str
    operand: Any


@node
class Binary(Node):
    op: str
    left: Any
    right: Any


@node
class Compare(Node):
    op: str
    left: Any
    right: Any


@node
class BoolOp(Node):
    op: str
    left: Any
    right: Any


@node
class Implies(Node):
    left: Any
    right: Any


@node
class Cast(Node):
    expr: Any
    type: str
    checked: bool = False  # stop when the integer does not fit (conversions nobody wrote)


@node
class Call(Node):
    name: str
    args: tuple
    type_args: tuple = ()


@node
class InOutArg(Node):
    expr: Any


@node
class NamedArg(Node):
    """`name: value` in a call; the checker puts it in the parameter's place."""
    name: str
    expr: Any


@node
class OldExpr(Node):
    expr: Any


@node
class MethodCall(Node):
    obj: Any
    name: str
    args: tuple
    receiver_inout: bool = False
    type_arg: str | None = None


@node
class Field(Node):
    obj: Any
    name: str


@node
class Index(Node):
    obj: Any
    index: Any


@node
class RangeExpr(Node):
    start: Any
    end: Any
    inclusive: bool = False  # `a..=b`; b + 1 may not fit the type


@node
class Quantifier(Node):
    kind: str          # "forall" or "exists"
    var: str
    iterable: Any
    body: Any


@node
class FieldInit(Node):
    name: str
    value: Any


@node
class StructLit(Node):
    name: str
    fields: tuple      # tuple[FieldInit]


@node
class EnumInit(Node):
    enum_name: str
    variant: str
    args: tuple


@node
class PatternBind(Node):
    name: str


@node
class MatchPattern(Node):
    enum_name: str | None
    variant: str | None    # None => wildcard `_`
    bindings: tuple        # tuple[PatternBind]
    kind: str = "enum"     # "enum" | "wildcard" | "lit" | "range" | "bind" | "tuple" | "fail"
    lit_value: Any = None
    range_lo: Any = None
    range_hi: Any = None
    bind_name: str | None = None
    guard: Any = None
    names: tuple = ()      # `OutOfStock { need, have }`: the parts that the bindings are for


@node
class TupleLit(Node):
    items: tuple


@node
class TupleIndex(Node):
    obj: Any
    index: int


@node
class ClosureExpr(Node):
    params: tuple          # tuple[str, ...]
    body: Any              # expr or tuple[stmt]
    is_block: bool = False
    types: tuple = ()      # the type written after each parameter, or None


@node
class IfExpr(Node):
    test: Any
    then_stmts: tuple      # tuple[Stmt, ...]
    then_expr: Any         # Expr or None
    else_stmts: tuple      # tuple[Stmt, ...]
    else_expr: Any         # Expr or None
    unsafe: bool = False   # `unsafe { ... }` with a value; the test is `true`


@node
class BlockExpr(Node):
    statements: tuple
    tail: Any


@node
class MatchArm(Node):
    pattern: MatchPattern
    body_kind: str         # "expr", "block", "stmt"
    body: Any              # expr node for "expr"; tuple[stmt] for block/stmt


@node
class Match(Node):
    scrutinee: Any
    arms: tuple            # tuple[MatchArm]
    inout: bool = False    # the names in the patterns stand for the parts themselves


# ---- statements ----

@node
class LetStmt(Node):
    name: str
    mutable: bool
    type_ann: str | None
    value: Any
    lent: bool = False  # another name for a part of what a loop goes over, not a copy of it


@node
class TupleLetStmt(Node):
    names: tuple         # tuple[str, ...] (e.g. let (left, right) = split_at(...))
    mutable: bool
    value: Any


@node
class AssignStmt(Node):
    target: Any        # Var, Index or Field
    value: Any


@node
class CompoundAssignStmt(Node):
    target: Any        # Var, Index or Field
    op: str            # += -= *= /= &= |= ^=
    value: Any


@node
class ForStmt(Node):
    var: str
    mutable: bool      # over a map: the body may change the values
    iterable: Any      # a range, a list, a map or a set
    body: tuple
    label: str | None = None
    second: str | None = None  # `for i, x in v`: the name after the comma
    pair: bool = False  # written `for (a, b) in v`: takes elements that are pairs apart
    inout: bool = False  # `for inout x in v`: x is the element itself, not a copy


@node
class ParallelForStmt(Node):
    var: str
    iterable: Any      # RangeExpr
    threads: Any       # optional usize expr or None
    body: tuple
    label: ClassVar[None] = None  # nothing leaves it early


@node
class SpawnBranch(Node):
    body: tuple


@node
class ParallelScopeStmt(Node):
    branches: tuple    # tuple[SpawnBranch, ...]


@node
class DeferStmt(Node):
    body: tuple


@node
class WhileStmt(Node):
    test: Any
    body: tuple
    label: str | None = None


@node
class IfStmt(Node):
    test: Any
    then_body: tuple
    else_body: tuple | None


@node
class ReturnStmt(Node):
    value: Any | None


@node
class BreakStmt(Node):
    label: str | None = None


@node
class ContinueStmt(Node):
    label: str | None = None


@node
class ExprStmt(Node):
    expr: Any


@node
class LockStmt(Node):
    name: str
    mutex: Any
    body: tuple


@node
class UnsafeStmt(Node):
    body: tuple


# What stands in a tree and has no value of its own.
HOLDERS = (LetStmt, TupleLetStmt, AssignStmt, CompoundAssignStmt, ForStmt, ParallelForStmt, SpawnBranch, ParallelScopeStmt, DeferStmt, WhileStmt,
           IfStmt, ReturnStmt, BreakStmt, ContinueStmt, ExprStmt, LockStmt, UnsafeStmt, FieldInit, PatternBind, MatchPattern, MatchArm)


# ---- declarations / program ----

@node
class Attribute(Node):
    name: str
    args: tuple       # tuple of (key, value_string)


@node
class StructField(Node):
    name: str
    type: str
    default: Any = None


@node
class StructDecl(Node):
    name: str
    fields: tuple
    is_pub: bool = False
    attributes: tuple = ()
    type_params: tuple = ()  # ((name, (bound, ...)), ...)
    interfaces: tuple = ()   # what it promises to implement


@node
class EnumVariant(Node):
    name: str
    payload: tuple         # tuple[str] flat primitive / struct types
    names: tuple = ()      # of the parts, for `OutOfStock { need: int }`


@node
class EnumDecl(Node):
    name: str
    variants: tuple        # tuple[EnumVariant]
    is_pub: bool = False
    type_params: tuple = ()
    interfaces: tuple = ()


@node
class InterfaceDecl(Node):
    name: str
    methods: tuple         # tuple[Function] without bodies
    is_pub: bool = False


@node
class ImportDecl(Node):
    path: str
    alias: str
    names: tuple = ()  # ((name, Span), ...): what the file uses of it


@node
class ImplDecl(Node):
    target: str
    methods: tuple         # tuple[Function] (first param is self)


@node
class Param(Node):
    mode: str          # "", "inout"; the checker adds "read" (see sema/forms/params.py)
    name: str
    type: str
    default: Any = None


@node
class Function(Node):
    name: str
    params: tuple
    return_type: str | None
    requires: tuple
    ensures: tuple
    body: tuple
    attributes: tuple = ()
    is_pub: bool = False
    uses: tuple | None = None  # what it does besides computing, if the function says so
    no_value: bool = False  # declared 'fn f() or E': the end of the body is Ok
    type_params: tuple = ()
    copied: bool = False  # made of another one by the compiler: nobody can write into its head


@node
class ExternFuncDecl(Node):
    name: str
    params: tuple      # tuple[Param]
    return_type: str | None
    symbol: str | None = None   # what the linker calls it, if that is another name
    variadic: bool = False      # printf(format, ...)
    through: str | None = None  # C text after which C code can name it: the linker does not know it, as it is `inline`, `static` or no function
    reads: str | None = None    # C type of the value that a call gives, if the name stands for a variable or a macro


@node
class ConstDecl(Node):
    name: str
    typ: str | None  # None: a list, map or struct says it itself
    value: Any
    is_pub: bool


@node
class Program(Node):
    module: str | None
    functions: tuple
    structs: tuple = ()
    enums: tuple = ()
    imports: tuple = ()
    impls: tuple = ()
    modules: tuple = ()
    externs: tuple = ()
    constants: tuple = ()
    interfaces: tuple = ()
    aliases: tuple = ()  # ((name, type), ...): second names of types, from C
    generics: object = field(default=None, compare=False, repr=False)  # core.templates.Templates


def bound_names(pattern) -> list[str]:
    """The variables that a pattern makes."""
    if isinstance(pattern, PatternBind):
        return [pattern.name] if pattern.name != "_" else []
    return ([pattern.bind_name] if pattern.bind_name else []) + [n for b in pattern.bindings for n in bound_names(b)]


def render_attribute_value(value: Any) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, str):
        escaped = value.replace("\\", "\\\\").replace('"', '\\"')
        return f'"{escaped}"'
    return str(value)


def render_attribute(attr: Any) -> str:
    if not attr.args:
        return f"@{attr.name}"
    args = ", ".join(f"{k} = {render_attribute_value(v)}" for k, v in attr.args)
    return f"@{attr.name}({args})"


TIGHTNESS = {op: n for n, ops in enumerate((("implies",), ("or",), ("and",), ("not",), ("==", "!=", "<", "<=", ">", ">="), ("|",), ("^",), ("&",),
                                            ("<<", ">>"), ("+", "-", "+%", "-%"), ("*", "/", "%", "*%"), ("as",), ("-x", "~"))) for op in ops}


def tightness(e) -> int:
    """How strongly the parts of `e` hold together."""
    if isinstance(e, (IfExpr, Match, ClosureExpr, RangeExpr, Quantifier)) or isinstance(e, MethodCall) and e.name == "__or":
        return -1
    if isinstance(e, Unary):
        return TIGHTNESS["-x" if e.op == "-" else e.op]
    if isinstance(e, Call) and e.name == "__in":
        return TIGHTNESS["=="]
    return TIGHTNESS["implies" if isinstance(e, Implies) else e.op if isinstance(e, (Binary, Compare, BoolOp)) else "as"] \
        if isinstance(e, (Implies, Binary, Compare, BoolOp, Cast)) else len(TIGHTNESS)


HOLE = "???"  # the call that stands for a value that is not written yet


def render(e: Any) -> str:
    """`e` as it stands in a program."""
    def part(x, least) -> str:
        return render(x) if tightness(x) >= least else f"({render(x)})"

    def head(x) -> str:
        return part(x, len(TIGHTNESS))
    if isinstance(e, Lit):
        if isinstance(e.value, bool):
            return "true" if e.value else "false"
        return '"' + e.value.replace("\\", "\\\\").replace('"', '\\"') + '"' if isinstance(e.value, str) else repr(e.value)
    if isinstance(e, Var):
        return e.name
    if isinstance(e, Call) and e.name == HOLE:
        return HOLE
    if isinstance(e, Call) and e.name == "__fmt":
        return 'f"' + "".join(p.value if isinstance(p, Lit) and isinstance(p.value, str) else "{" + render(p) + "}" for p in e.args) + '"'
    if isinstance(e, Call) and e.name == "__in":
        return f"{part(e.args[0], tightness(e) + 1)} in {part(e.args[1], tightness(e) + 1)}"
    if isinstance(e, Call) and e.name == "__cut":
        return f"{render(e.args[0])}[{render(e.args[1])}..{render(e.args[2]) if len(e.args) > 2 else ''}]"
    if isinstance(e, Call) and e.name in ("__list", "__repeat"):
        return "[" + ("; " if e.name == "__repeat" else ", ").join(render(a) for a in e.args) + "]"
    if isinstance(e, OldExpr):
        return f"old({render(e.expr)})"
    if isinstance(e, Unary):
        return ("not " if e.op == "not" else e.op) + part(e.operand, tightness(e))
    if isinstance(e, (Binary, Compare, BoolOp)):
        return f"{part(e.left, tightness(e) + isinstance(e, Compare))} {e.op} {part(e.right, tightness(e) + 1)}"
    if isinstance(e, Implies):
        return f"{part(e.left, 1)} implies {part(e.right, 0)}"
    if isinstance(e, Cast):
        return f"{part(e.expr, tightness(e))} as {e.type}"
    if isinstance(e, Call) and e.name == "__try":
        return head(e.args[0]) + "?"
    if isinstance(e, MethodCall) and e.name == "__or":
        return f"{part(e.obj, 1)} ?? {part(e.args[0], 1)}"
    if isinstance(e, Call):
        return f"{e.name}({', '.join(render(a) for a in e.args)})"
    if isinstance(e, InOutArg):
        return f"mut {render(e.expr)}"
    if isinstance(e, NamedArg):
        return f"{e.name}: {render(e.expr)}"
    if isinstance(e, MethodCall):
        return f"{head(e.obj)}.{e.name}({', '.join(render(a) for a in e.args)})"
    if isinstance(e, Field):
        return f"{head(e.obj)}.{e.name}"
    if isinstance(e, Index):
        return f"{head(e.obj)}[{render(e.index)}]"
    if isinstance(e, RangeExpr):
        return f"{render(e.start)}..{'=' * e.inclusive}{render(e.end)}"
    if isinstance(e, Quantifier):
        return f"{e.kind} {e.var} in {render(e.iterable)}: {render(e.body)}"
    if isinstance(e, IfExpr):
        eb = render(e.else_expr) if e.else_expr is not None else ""
        return f"if {render(e.test)} {{ {render(e.then_expr) if e.then_expr is not None else ''} }} else {{ {eb} }}"
    if isinstance(e, StructLit):
        return f"{e.name} {{ " + ", ".join(f"{f.name}: {render(f.value)}" for f in e.fields) + " }"
    if isinstance(e, EnumInit):
        return f"{e.enum_name}.{e.variant}" + ("(" + ", ".join(render(a) for a in e.args) + ")" if e.args else "")
    if isinstance(e, Match):
        return "match " + render(e.scrutinee) + " { ... }"
    if isinstance(e, TupleLit):
        return "(" + ", ".join(render(x) for x in e.items) + ")"
    if isinstance(e, TupleIndex):
        return f"{head(e.obj)}.{e.index}"
    if isinstance(e, ClosureExpr):
        return f"|{', '.join(e.params)}| " + ("{ ... }" if e.is_block else render(e.body))
    return "{ ... }"


def replace(node, **new):
    """The same node with other values."""
    if not new.keys() <= node.__dict__.keys():
        raise TypeError(f"{type(node).__name__} has no {', '.join(new.keys() - node.__dict__.keys())}")
    made = object.__new__(type(node))
    made.__dict__.update(node.__dict__, **new)
    return made


def children(tree):
    """What a node or a tuple holds: nodes, tuples of them, names and values. Every walk through a tree is built on this,
    so a new kind of node needs no change in any of them."""
    if isinstance(tree, (tuple, list)):
        return tree
    return [v for k, v in tree.__dict__.items() if k != "span" and k != "node_id"] if isinstance(tree, Node) else ()


def walk(tree: Any):
    """Every node of a tree, from the outside in."""
    rest = [tree]
    while rest:
        at = rest.pop()
        if isinstance(at, Node):
            yield at
            has = at.__dict__
            for name in reversed(at.PARTS):
                part = has[name]
                if part.__class__ is tuple or isinstance(part, Node):
                    rest.append(part)
        elif isinstance(at, (tuple, list)):
            rest += reversed(at)


def operands(node):
    """The expressions right inside a node, in the order in which they are written. Statements, arms and patterns in
    between are looked through."""
    for part in children(node):
        if isinstance(part, (tuple, HOLDERS)):
            yield from operands(part)
        elif isinstance(part, Node):
            yield part


def mentions(tree, name) -> bool:
    """Whether the variable `name` occurs in the tree."""
    return any(isinstance(x, Var) and x.name == name for x in walk(tree))


def rebuilt(node, change):
    """The node with each of its parts passed through `change`."""
    return replace(node, **{k: change(v) for k, v in node.__dict__.items() if k != "span" and k != "node_id"})


def replaced(tree, change):
    """The tree with every node passed through `change`, parts first."""
    if isinstance(tree, tuple):
        return tuple(replaced(x, change) for x in tree)
    if not isinstance(tree, Node):
        return tree
    return change(rebuilt(tree, lambda part: replaced(part, change)))


def canonical(node: Any) -> Any:
    if isinstance(node, Node):
        result = {"kind": type(node).__name__}
        for f in fields(node):
            if f.name in ("span", "node_id"):
                continue
            result[f.name] = canonical(getattr(node, f.name))
        return result
    if isinstance(node, tuple):
        return [canonical(x) for x in node]
    if isinstance(node, list):
        return [canonical(x) for x in node]
    if isinstance(node, float):
        import struct
        return {"float_bits": struct.pack(">d", node).hex()}
    if isinstance(node, bool):
        return node
    if isinstance(node, (int, str)) or node is None:
        return node
    return None if isinstance(node, Span) else repr(node)


def canonical_json(node: Any) -> str:
    return json.dumps(canonical(node), sort_keys=True, separators=(",", ":"), ensure_ascii=False)
