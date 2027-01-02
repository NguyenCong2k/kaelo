"""Constants of a module.

A number, a text or a `Slice` of them is evaluated here once and stands in the program itself. A list,
map, tuple or struct has storage of its own: the function `__const_NAME` makes it, and a function that uses the
name calls that once, as late as every use allows. The constant of another module is made where it is used.
"""
import hashlib
import operator
from core.constants import constant_type, shared_type
from core.layout import FLOAT_TYPES, INT_TYPES, NUM_TYPES, float_fits, round_float
from core.tree import (
    AssignStmt, Binary, BoolOp, Call, Cast, Compare, EnumInit, ExprStmt, Function, IfExpr, IfStmt, LetStmt, Lit, Match, Quantifier, ReturnStmt, StructLit,
    TupleLit, Unary, Var, children, mentions, walk, replace,
)
from core.diagnostics import ErrorCode
from sema.common import kept_type, _Scopes, int_bits, int_range, wrap_int
from sema.names.namespace import ResolutionError
from core.templates import KNOWN
from core.types import args_of, is_a, is_fn_ptr_type, is_ptr, items_of, split_tuple_types

OPS = {"+": operator.add, "-": operator.sub, "*": operator.mul,
       "<<": operator.lshift, ">>": operator.rshift, "&": operator.and_,
       "|": operator.or_, "^": operator.xor, "==": operator.eq, "!=": operator.ne,
       "<": operator.lt, ">": operator.gt, "<=": operator.le, ">=": operator.ge}


class Constants:
    def __init__(self, ns):
        self.ns = ns
        self.decls = {}
        self.values = {}
        self.pending = set()
        for u in ns.units:
            for d in u.program.constants:
                self.decls.setdefault((u.unit_id, d.name), d)

    def check(self):
        """Every constant has one meaning, whether something uses it or not."""
        for u in self.ns.units:
            for d in u.program.constants:
                if self.decls[u.unit_id, d.name] is not d:
                    raise self._bad(f"two constants have the name '{d.name}'", d, ErrorCode.E217_DUPLICATE_DEFINITION)
        for k in self.decls:
            if not self.is_built(k):
                self.get(k)

    def is_built(self, key) -> bool:
        d = self.decls[key]
        if is_a(d.typ, "Array"):
            return items_of(d.typ) not in NUM_TYPES | {"bool"}
        return d.typ is None or is_a(d.typ, "Vec", "HashMap", "HashSet") or isinstance(d.value, (StructLit, TupleLit))

    def built(self, mod, e):
        """The constant that `e` names, if its value is made in each function."""
        key = self.key(mod, e)
        return key if key is not None and self.is_built(key) else None

    def lookup(self, mod, e):
        key = self.key(mod, e)
        return None if key is None or self.is_built(key) else self.get(key)

    def length(self, mod, written) -> str:
        """The length that `written`, a number or the name of a constant, gives a list of fixed length."""
        value = written
        if not written.isdigit():
            alias, _, name = written.rpartition("::")
            key = self._named(mod, alias, name, None)
            if key is None:
                raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME, f"there is no constant '{written}' here",
                                      suggested_fix=f"declare it: 'const {name} = 16'")
            typ, value = self.get(key) if not self.is_built(key) else ("", None)
            if typ not in INT_TYPES:
                raise self._bad(f"the length of a list is a whole number, and '{written}' is none", None)
        if int(value) < 1:
            raise self._bad(f"a list of fixed length holds at least one item, not {value}", None)
        return str(int(value))

    def key(self, mod, e):
        """(module, name) of the constant that `e` names, or None."""
        if isinstance(e, Var):
            alias, _, name = e.name.rpartition("::")
            return self._named(mod, alias, name, e)
        return self._named(mod, e.enum_name, e.variant, e) if isinstance(e, EnumInit) and not e.args else None

    def _named(self, mod, alias, name, e):
        key = self.ns.module_of(mod, alias), name
        if key not in self.decls:
            return None
        if mod != key[0] and not self.decls[key].is_pub and alias[0] != "$":
            raise self._bad(f"constant '{key[1]}' belongs to another file, which keeps it to itself", e, ErrorCode.E228_PRIVATE)
        return key

    def get(self, key):
        if key in self.pending:
            raise self._bad(f"the value of constant '{key[1]}' needs itself", self.decls[key])
        if key not in self.values:
            self.pending.add(key)
            d = self.decls[key]
            typ = self.ns.resolve_type(key[0], d.typ) if is_a(d.typ, "Array") or _points(d.typ) else d.typ
            try:
                self.values[key] = typ, self.eval(key[0], d.value, typ)
            except (ArithmeticError, TypeError) as exc:  # 1 / 0, or -"a"
                raise self._bad(f"the value of constant '{d.name}' cannot be computed" + ": it divides by zero" * isinstance(exc, ZeroDivisionError), d) from exc
            self.pending.remove(key)
        return self.values[key]

    @staticmethod
    def _bad(message, at, code=ErrorCode.E224_INVALID_CONST):
        return ResolutionError(code, message, at=at)

    def eval(self, mod, e, t):
        def sub(x):
            return self.eval(mod, x, t)

        def known(name):
            return self.decls[mod, name].typ if (mod, name) in self.decls else None
        ref = self.lookup(mod, e)
        if is_a(t, "Slice") and isinstance(e, Call) and e.name == "__list":
            item = {"String": "Str"}.get(args_of(t)[0], args_of(t)[0])
            return tuple(self.eval(mod, x, item) for x in e.args)
        if is_a(t, "Array") and isinstance(e, Call) and e.name in ("__list", "__repeat"):
            item, count = args_of(t)[0], int(args_of(t)[1])
            given = self.eval(mod, e.args[1], "usize") if e.name == "__repeat" else len(e.args)
            if given != count:
                raise self._bad(f"this list has {given} item{'s' * (given != 1)}, and a {t} has {count}", e)
            return tuple(self.eval(mod, x, item) for x in e.args) if e.name == "__list" else (self.eval(mod, e.args[0], item),) * count
        parts = split_tuple_types(t)
        if parts and isinstance(e, TupleLit) and len(parts) == len(e.items):
            return tuple(self.eval(mod, x, {"String": "Str"}.get(p, p)) for x, p in zip(e.items, parts))
        if ref:
            if ref[0] != t and not (ref[0] in INT_TYPES and t in INT_TYPES):  # a whole number that does not fit is refused below
                raise self._bad(f"this is {ref[0]}, and {t} is wanted here", e)
            v = ref[1]
        elif isinstance(e, Lit):
            if e.suffix and t != e.suffix:
                raise self._bad(f"this number is {e.suffix}, and {t} is wanted here", e)
            v = e.value
            if t in FLOAT_TYPES and type(v) is int:
                try:
                    converted = round_float(v, t)
                except (OverflowError, ValueError):
                    raise self._bad(f"this value does not fit in {t}", e) from None
                if not float_fits(converted, t):
                    raise self._bad(f"this value does not fit in {t}", e)
                if int(converted) != v:
                    raise self._bad(f"this number has no exact {t} value", e)
                v = converted
        elif isinstance(e, Unary) and e.op == "-" and isinstance(e.operand, Lit) and t in INT_TYPES:
            if e.operand.suffix and t != e.operand.suffix:
                raise self._bad(f"this number is {e.operand.suffix}, and {t} is wanted here", e)
            v = -e.operand.value
        elif isinstance(e, Unary) and e.op == "~" and t in INT_TYPES:
            v = ~sub(e.operand)
            if int_range(t)[0] == 0:
                v &= int_range(t)[1]
        elif isinstance(e, Unary):
            v = {"-": operator.neg, "~": operator.invert, "not": operator.not_}[e.op](sub(e.operand))
        elif isinstance(e, Compare):
            ty = shared_type(e.left, e.right, known)
            v = OPS[e.op](self.eval(mod, e.left, ty), self.eval(mod, e.right, ty))
        elif isinstance(e, Binary) and t in INT_TYPES | FLOAT_TYPES:
            a, b = sub(e.left), sub(e.right)
            if e.op in ("<<", ">>") and not (0 <= b < int_bits(t)):
                raise self._bad(f"{t} has {int_bits(t)} bits, and this moves them by {b}", e)
            if e.op in ("/", "%") and t in INT_TYPES:
                q = abs(a) // abs(b) * (-1 if (a < 0) != (b < 0) else 1)
                v = q if e.op == "/" else a - b * q
            elif e.op == "/":
                v = a / b
            elif e.op in ("+%", "-%", "*%", "<<"):
                v = wrap_int(OPS[e.op.removesuffix("%")](a, b), t)
            else:
                v = OPS[e.op](a, b)
        elif isinstance(e, Cast) and e.type == t:
            inner = self.eval(mod, e.expr, constant_type(e.expr, known))
            if t == "f32" and type(inner) is int:
                v = round_float(inner, "f32")
            else:
                v = (int if t in INT_TYPES else float)(inner)
        elif isinstance(e, BoolOp):
            v = sub(e.left) and sub(e.right) if e.op == "and" else sub(e.left) or sub(e.right)
        else:
            raise self._bad("a constant is made of plain values and of other constants", e)
        if is_a(t, "Slice", "Array"):
            return v
        if t in INT_TYPES and type(v) is int and int_range(t)[0] <= v <= int_range(t)[1]:
            return v
        if t in FLOAT_TYPES and type(v) is float:
            v = round_float(v, t)
            if not float_fits(v, t):
                raise self._bad(f"this value does not fit in {t}", e)
            return v
        if (_points(t) and type(v) is int or t == "Str" and type(v) is str
                or t == "bool" and type(v) is bool):
            return v
        raise self._bad(f"this is no value of type {t}" if t else "the two sides have different types", e)


BUILT = "__const_"


def default_helper_name(identity: str, name: str) -> str:
    digest = hashlib.sha1(identity.encode("utf-8")).hexdigest()[:10]
    return f"{name}__{digest}"


class _ConstantMixin:
    def _with_constants(self, fn: Function) -> tuple[tuple, tuple]:
        """(`let NAME = ...` in front of the body, the body) with each list, map or struct constant that it names.
        One is made in the body itself, as late as every use of it allows, so that a path without it costs nothing."""
        if not any(map(self.constants.is_built, self.constants.decls)):
            return (), fn.body
        used, own, taken = {}, {p.name for p in fn.params}, set()
        for node in walk(fn.body):
            if isinstance(node, Var) and node.name not in own and (self.current_module, node.name) in self.constants.decls:
                key = self.constants.built(self.current_module, node)
                if key is not None:
                    used.setdefault(key, node)
            for held in children(node) if not isinstance(node, Var) else ():
                taken.update(x for x in (held if isinstance(held, tuple) else (held,)) if isinstance(x, str))
        first, body = [], fn.body
        for key, node in used.items():
            def make(key=key, node=node):
                return self._new(node, LetStmt, name=key[1], mutable=False, type_ann=None, value=self._build(key, node))
            if key[1] in taken:  # a variable of the function has this name as well
                first.append(make())
            else:
                body = self._placed(make, key[1], body)
        return tuple(first), body

    def _placed(self, make, name, stmts) -> tuple:
        """The statements with `make()` in front of the first one that names the constant, or in its branches."""
        at = [i for i, s in enumerate(stmts) if mentions(s, name)]
        inner = self._in_branches(make, name, stmts[at[0]]) if len(at) == 1 else None
        return (*stmts[:at[0]], *((inner,) if inner else (make(), stmts[at[0]])), *stmts[at[0] + 1:])

    def _in_branches(self, make, name, x):
        """`x` with the constant made in those of its branches that need it, or None where it has to be there before."""
        def stmts(body):
            return self._placed(make, name, body) if body and mentions(body, name) else body

        def value(e):
            return e if not mentions(e, name) else self._in_branches(make, name, e) or self._block(e, (make(),), e)
        if any(isinstance(n, AssignStmt) and mentions(n.value, name) for n in walk(x)):  # what looks at it may outlive the branch
            return None
        if isinstance(x, IfStmt) and not mentions(x.test, name):
            return replace(x, then_body=stmts(x.then_body), else_body=stmts(x.else_body))
        if isinstance(x, (ExprStmt, ReturnStmt)):
            part = "expr" if isinstance(x, ExprStmt) else "value"
            inner = self._in_branches(make, name, getattr(x, part)) if isinstance(getattr(x, part), (IfExpr, Match)) else None
            return inner and replace(x, **{part: inner})
        if isinstance(x, IfExpr) and not x.unsafe and not mentions((x.test, x.then_stmts, x.else_stmts), name):
            return replace(x, then_expr=value(x.then_expr), else_expr=value(x.else_expr))
        if isinstance(x, Match) and not mentions((x.scrutinee, tuple(a.pattern for a in x.arms)), name):
            return replace(x, arms=tuple(replace(
                a, body=value(a.body) if a.body_kind == "expr" else stmts(a.body)) for a in x.arms))
        return None

    def _build(self, key, at) -> Call:
        module, name = key
        if BUILT + name not in self.ns.functions_by_module[module]:
            decl, here, fn = self.constants.decls[key], self.current_module, self.current_fn
            if key in self.constants.pending:
                self.error(ErrorCode.E224_INVALID_CONST, f"constant cycle at {name}", decl)
            self.constants.pending.add(key)
            self.current_module = module
            try:
                typ = self.validate_type(decl.typ, decl) if decl.typ else \
                    kept_type(self.check_expr(self._again(decl.value), _Scopes()))
                if "?" in typ:
                    self.error(ErrorCode.E224_INVALID_CONST, f"constant '{name}' needs a type", decl,
                               suggested_fix=f"write 'const {name}: [int] = []' with the type you want")
            finally:
                self.current_module, self.current_fn = here, fn
                self.constants.pending.discard(key)
            self._maker(module, BUILT + name, typ, decl.value)
        return self._new(at, Call, name=f"{self.ns.tag(module)}::{BUILT}{name}", args=())

    def _maker(self, module, name, typ, value):
        """A function `name` of `module` that gives `value`: what the value names is looked up in that file."""
        if name not in self.ns.functions_by_module[module]:
            here, fn, self.current_module = self.current_module, self.current_fn, module
            try:
                self._add_function(module, self._new(
                    value, Function, name=name, params=(), return_type=KNOWN + typ, requires=(), ensures=(),
                    body=(self._new(value, ReturnStmt, value=self._again(value)),), is_pub=True))
            finally:
                self.current_module, self.current_fn = here, fn

    def _default(self, value, typ, module, name, at):
        """The default of the field or parameter `name`. It means what it means in the file that declares it."""
        if module == self.current_module or not any(_names(n) for n in walk(value)):
            return self._again(value)
        key = self.constants.key(module, value)
        if key:
            return self._new(at, Var, name=f"{self.ns.tag(key[0])}::{key[1]}")
        self._maker(module, "__default_" + name, typ, value)
        return self._new(at, Call, name=f"{self.ns.tag(module)}::__default_{name}", args=())


def _points(typ) -> bool:
    return is_ptr(typ) or is_fn_ptr_type(typ)


def _names(node) -> bool:
    """Whether it says the name of something that a file declares."""
    return isinstance(node, (EnumInit, StructLit, Quantifier)) or isinstance(node, Var) and node.name != "None" or \
        isinstance(node, Call) and not node.name.startswith("__")
