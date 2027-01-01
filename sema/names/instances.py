"""Generic functions and types made while checking, when an expression turns out to need them.

`bigger(3, 4)` finds T from its arguments; `m.get(k)` needs Option of whatever the map holds. The body of
an instance is checked only if something that is itself used calls it.
"""
from __future__ import annotations

from contextlib import contextmanager

from core.tree import Call, ClosureExpr, InOutArg, Lit, NamedArg, TupleLit, Var
from core.diagnostics import ErrorCode
from syntax.parser import parse_source
from sema.common import VarInfo, _Abort, is_borrow_type, widens
from core.templates import KNOWN, fill, with_types
from core.types import TypeNode, args_of, is_a, parse_fn_ptr_type, type_node
from sema.names.namespace import ResolutionError


class _InstancesMixin:
    # ---- declarations made while checking ----
    def _ensure_type(self, typ, node):
        """Option[T] and Result[T, E] of a value that turns up: declared, and able to hold what it is asked to."""
        if typ in self.enums or "?" in typ or not is_a(typ, "Option", "Result"):
            return typ
        head, args = type_node(typ).head, args_of(typ)
        for arg in args:
            self._ensure_type(arg, node)
            if is_borrow_type(arg):
                self.error(ErrorCode.E230_VIEW_KEPT, f"'{typ}' cannot store borrowed data", node,
                           suggested_fix="keep a copy that it owns")
        self.ns.std_enum(head, args)
        self._take_fresh()
        for arg in args:
            if arg == "void" or not (self._struct_fields_allowed(arg) or arg in self.enums):
                self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{typ}' cannot store a {arg}", node)
        return typ

    def _take_fresh(self):
        """Look at what the namespace has declared since the last time."""
        while self.ns.fresh:
            parts, self.ns.fresh = self.ns.fresh, []
            if self.ns.diagnostics:
                self.diagnostics += self.ns.diagnostics
                raise _Abort
            reported = len(self.diagnostics)
            self._collect_types(parts)
            if self._functions_known:
                known = len(self.entry_order)
                self._collect_functions(parts)
                fresh = self.entry_order[known:]
                for canonical in fresh:
                    self.entries[canonical]["lazy"] = True
                self._resolve_signatures(fresh)
                for entry in map(self.entries.get, fresh):
                    if "param_types" not in entry:  # said again at the next call: this one may be an attempt that nobody hears of
                        entry["refused"] = self.diagnostics[reported:]
            else:
                self._late += parts
            if len(self.diagnostics) > reported:
                raise _Abort

    def _add_declarations(self, unit_id, **parts):
        self.ns.declare(unit_id, parts)
        self._take_fresh()

    def _add_source(self, unit_id, text, types):
        """Functions written as text; `types` gives the canonical types that stand for its type names."""
        program = parse_source(text, "std/derived.klo", library=True)
        given = {name: KNOWN + typ for name, typ in types.items()}
        self._add_declarations(unit_id, functions=with_types(program.functions, lambda t: fill(t, given)))

    # ---- functions ----
    def _generic(self, name):
        """(module, template name) if `name` is a generic function, type or variant visible here."""
        head, _, last = name.rpartition("::")
        try:
            found = self.ns.template(self.current_module, name)
            if found is None and head and last[:1].isupper():
                owner = self.ns.template(self.current_module, head)
                if owner and self.ns.unit_by_id[owner[0]].program.generics.signature(f"{owner[1]}::{last}"):
                    found = owner[0], f"{owner[1]}::{last}"
        except ResolutionError as exc:
            self._res_err(exc, None)
        return found

    def _generic_arguments(self, e: Call, fn, unit_id: str):
        """(param, expression) pairs in source order for a template call, filling defaults and checking names."""
        params = fn.params
        names = [p.name.removesuffix("__given") for p in params]
        hidden = [p.name for p in params if p.name.startswith("__")]
        plain = [a for a in e.args if not isinstance(a, NamedArg)]
        slots = dict.fromkeys(names)
        short = e.name.rpartition("::")[2]
        if len(plain) > len(names):
            self.error(ErrorCode.E210_BAD_CALL,
                       f"{short} expects {len(params)} argument{'s' * (len(params) != 1)} ({', '.join(names)}), got {len(e.args)}", e)
        for name, a in zip((n for n in names if n not in hidden or len(plain) == len(names)), plain):
            slots[name] = a
        named_tail = e.args[len(plain):] if all(isinstance(a, NamedArg) for a in e.args[len(plain):]) else ()
        for a in named_tail:
            if a.name not in slots:
                self.error(ErrorCode.E210_BAD_CALL, f"there is no parameter '{a.name}'", a,
                           suggested_fix=f"the parameters are {', '.join(n for n in names if n not in hidden)}")
            if slots[a.name] is not None:
                self.error(ErrorCode.E210_BAD_CALL, f"'{a.name}' is given twice", a)
            slots[a.name] = a.expr
        for a in e.args:
            if isinstance(a, NamedArg) and slots.get(a.name) is not a.expr:
                self.error(ErrorCode.E210_BAD_CALL, "arguments with a name come after the others", a)
        missing = [p for p in params if slots[p.name.removesuffix("__given")] is None and p.default is None]
        if missing:
            if any(isinstance(a, NamedArg) for a in e.args):
                wanted = ", ".join(f"'{p.name}'" for p in missing)
                self.error(ErrorCode.E210_BAD_CALL, f"no value for the parameter {wanted}", e)
            self.error(ErrorCode.E210_BAD_CALL,
                       f"{short} expects {len(params)} argument{'s' * (len(params) != 1)} ({', '.join(names)}), got {len(e.args)}", e)
        by_name = {p.name.removesuffix("__given"): p for p in params}
        ordered, plain_i = [], 0
        positional = [by_name[n] for n in names if n not in hidden or len(plain) == len(names)]
        for a in e.args:
            if isinstance(a, NamedArg):
                ordered.append((by_name[a.name], a.expr))
            else:
                ordered.append((positional[plain_i], a.expr if isinstance(a, InOutArg) else a))
                plain_i += 1
        supplied = {p.name for p, _a in ordered}
        for p in params:
            if p.name not in supplied and p.default is not None:
                ordered.append((p, self._default(p.default, p.type, unit_id, f"{fn.name}__{p.name}", e)))
        return ordered

    def _resolve_generic(self, e: Call, where, scopes, expected) -> str:
        """The instance that a call without type arguments means."""
        unit_id, name = where
        generics = self.ns.unit_by_id[unit_id].program.generics
        fn, params = generics.signature(name), generics.params(name)
        found: dict[str, str] = {}
        patterns = [(type_node(p.type), arg) for p, arg in self._generic_arguments(e, fn, unit_id)]
        later = []
        for pattern, arg in patterns:
            if isinstance(arg, ClosureExpr) or self._open_ended(arg):
                later.append((pattern, arg))
            else:
                self._match_type(pattern, self.check_expr(arg, scopes), found, params, arg)
        if expected and fn.return_type:
            guess = dict(found)
            self._match_type(type_node(fn.return_type), expected, guess, params, None)
            found = {**guess, **found}
        settled = set(found)
        for pattern, arg in sorted(later, key=lambda pair: 2 * isinstance(pair[1], ClosureExpr) or not self._is_numeric_lit(pair[1])):
            if isinstance(arg, ClosureExpr):
                self._match_closure(pattern, arg, found, params, scopes)
            elif not _known(pattern, settled if self._is_numeric_lit(arg) else found, params):
                self._match_type(pattern, self.check_expr(arg, scopes), found, params, arg)
        for p in params:
            if p not in found:
                if name[0].isupper() and "::" not in name:
                    raise _NotYet
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the type {p} of '{name}' is not known here", e,
                           suggested_fix="give the variable a type, such as 'let x: [int] = ...'")
        return self._instance(unit_id, name.partition("::")[0], [found[p] for p in params], e)

    def _open_ended(self, e) -> bool:
        """Can `e` have more than one type, so that the other arguments decide?"""
        if self._is_numeric_lit(e) or isinstance(e, TupleLit) and any(self._open_ended(x) for x in e.items):
            return True
        return isinstance(e, Var) and e.name == "None" or isinstance(e, Call) and (
            e.name in ("__list", "__map", "__repeat") and (not e.args or e.name != "__map" and self._open_ended(e.args[0])) or e.name in ("Ok", "Err") or e.name.endswith("::new"))

    def _match_type(self, pattern: TypeNode, actual: str, found, params, arg):
        if pattern.head in params and not pattern.args:
            if "?" in actual:  # an empty list: something else has to say it
                return
            if isinstance(arg, (Lit, TupleLit)):
                actual = self._kept_type(actual)
            before = found.get(pattern.head)
            if before is None or before != actual and (widens(before, actual) or (before, actual) == ("i64", "f64")
                                                      and self._is_numeric_lit(arg)):
                found[pattern.head] = actual
            return
        if pattern.head.startswith("fn("):
            return
        head, args = self.ns.parts(actual)
        kind = pattern.head.rpartition("::")[2]
        lists = {head, kind} <= {"Array", "Slice", "Vec"}  # whether one can stand for the other is said when the argument is checked
        if lists or len(args) == len(pattern.args) and head == kind:
            for inner, part in zip(pattern.args[:1] if lists else pattern.args, args):
                self._match_type(inner, self._box_of(part) or part, found, params, None)

    def _match_closure(self, pattern, closure, found, params, scopes):
        sig = parse_fn_ptr_type(pattern.head)
        if sig is None or len(sig[0]) != len(closure.params) or closure.is_block:
            return
        types = [_fill(type_node(t), found, params) for t in sig[0]]
        if None not in types and sig[1] in params and sig[1] not in found:
            with self._closure_scope(closure, types, scopes):
                self._match_type(type_node(sig[1]), self.check_expr(closure.body, scopes), found, params, closure.body)

    @contextmanager
    def _closure_scope(self, closure, types, scopes):
        """The closure's parameters, with these types."""
        scopes.push()
        try:
            for name, typ in zip(closure.params, types):
                decl = self._decl_id(closure, name)
                scopes.define(name, VarInfo(decl, typ, mutable=False, mode="closure", name=name))
                self.tf.decl_types[decl] = typ
                self.now.mutable[decl] = False
            yield
        finally:
            scopes.pop()

    def _instance(self, unit_id, name, args, node) -> str:
        """The canonical name of a template with these type arguments (canonical names)."""
        try:
            made = self.ns.instance(unit_id, name, args)
        except ResolutionError as exc:
            self._res_err(exc, node)
        self._take_fresh()
        return made


class _NotYet(Exception):
    """A value of a generic struct whose type arguments only a later line gives."""


def _known(pattern: TypeNode, found, params) -> bool:
    return pattern.head in found if pattern.head in params else all(_known(a, found, params) for a in pattern.args)


def _fill(pattern: TypeNode, found, params) -> str | None:
    if not _known(pattern, found, params):
        return None

    def fill(node):
        return TypeNode(found[node.head]) if node.head in params else TypeNode(node.head, tuple(map(fill, node.args)))
    return str(fill(pattern))
