"""Whose method a call means, before any type is checked.

Which parameters a function keeps has to be known before its body is checked, and `l.push(x)` keeps x if `l` is a list, but
perhaps not if it is a struct with a `push` of its own. What is written says which one it is: the types of the parameters, of
the fields and of the variables. Where it does not say so, the answer is None, and then every `push` there is counts.
"""
from __future__ import annotations

from dataclasses import replace

from core.templates import KNOWN, fill, known
from core.tree import (
    Call, ClosureExpr, EnumDecl, Field, ForStmt, Function, IfExpr, Index, InOutArg, LetStmt, LockStmt, Match, MethodCall, Node, ParallelForStmt,
    PatternBind, RangeExpr, StructDecl, StructLit, TupleIndex, TupleLetStmt, Var, children,
)
from core.types import ARITY, args_of, element, is_a, is_fn_ptr_type, list_elem, split_tuple_types, type_node
from sema.names.namespace import BUILT_IN, STD_TYPES, ResolutionError

LIBRARY = ("", "")  # the owner of what lists, tables, texts and the like can do
UNSAID = "?"  # stands for a type parameter


class Receivers:
    """The variables of one function. A type is (the module where it is written, its text)."""

    def __init__(self, ns, module: str, fn: Function, own: str | None):
        self.ns, self.module, self.fn, self.own = ns, module, fn, own  # own: the type of `self`
        self._seen = None

    def owner(self, expr):
        """(module, name) of the struct or the enum that `expr` is, a template without its types; LIBRARY; or None."""
        return self._declared(self._type(expr))[0]

    # ---- types ----
    def _declared(self, typ):
        """The owner, and the declaration if there is one."""
        if typ is None:
            return None, None
        module, text = typ
        if text.startswith(KNOWN):
            text = text.removeprefix(KNOWN)
            symbol = self.ns.type_symbols.get(text)
            if symbol is not None:
                return (symbol.module_id, symbol.made[0] if symbol.made else symbol.raw), symbol.node
        if is_fn_ptr_type(text) or split_tuple_types(text):
            return LIBRARY, None
        try:
            head = type_node(text).head
        except ValueError:  # reported where the type is resolved
            return None, None
        if head in ARITY or head in BUILT_IN:
            return LIBRARY, None
        alias, _, raw = head.rpartition("::")
        target = self.ns.module_of(module, alias)
        if target is None:
            return None, None
        if raw in STD_TYPES and not alias and not self.ns._names_type(target, raw):
            target = "$std"
        if (target, raw) in self.ns.aliases:
            return self._declared((target, self.ns.aliases[target, raw]))
        symbol = self.ns.types_by_module[target].get(raw)
        node = symbol.node if symbol is not None else self.ns.unit_by_id[target].program.generics.declared.get(raw)
        return ((target, raw), node) if node is not None and not isinstance(node, Function) else (None, None)

    @staticmethod
    def _parts(typ) -> tuple:
        """What stands in the brackets of a type of the library, or in a tuple."""
        if typ is None:
            return ()
        module, text = typ
        if text.startswith(KNOWN):
            text = known(text.removeprefix(KNOWN))  # each part can be named everywhere by itself
        parts = split_tuple_types(text) or (args_of(text) if is_a(text, *ARITY) else ())
        return tuple((module, p) for p in parts)

    def _item(self, typ):
        """What `for x in v` and `v[0]` give."""
        return self._parts(typ)[0] if typ and list_elem(typ[1].removeprefix(KNOWN)) else None

    # ---- values ----
    def _type(self, e):
        if isinstance(e, InOutArg):
            return self._type(e.expr)
        if isinstance(e, Var):
            return self.seen.get(e.node_id)
        if isinstance(e, StructLit):
            return self.module, e.name
        if isinstance(e, Field):
            owner, decl = self._declared(self._type(e.obj))
            field = next((f.type for f in decl.fields if f.name == e.name), None) if isinstance(decl, StructDecl) else None
            return field and (owner[0], self._unsaid(field, decl.type_params))
        if isinstance(e, TupleIndex):
            parts = self._parts(self._type(e.obj))
            return parts[e.index] if e.index < len(parts) else None
        if isinstance(e, Index):
            typ = self._type(e.obj)
            if isinstance(e.index, RangeExpr):
                return typ
            return self._parts(typ)[-1] if typ and is_a(typ[1].removeprefix(KNOWN), "HashMap") else self._item(typ)
        if isinstance(e, MethodCall):
            return self._answer(e)
        if isinstance(e, Call):
            return self._given(e)
        return None

    def _answer(self, e: MethodCall):
        """What a method gives."""
        typ = self._type(e.obj)
        owner, _decl = self._declared(typ)
        if owner not in (None, LIBRARY):
            module, name = owner
            templates, symbol = self.ns.unit_by_id[module].program.generics, self.ns.types_by_module[module].get(name)
            if symbol is not None:
                own = self.ns.methods_by_type.get(symbol.canonical, {}).get(e.name)
                fn, type_params = own and own.node, ()
            else:
                own = templates.methods.get(name)
                fn, type_params = next((m for m in own.methods if m.name == e.name), None) if own else None, templates.declared[name].type_params
            if fn is not None:
                return fn.return_type and (module, self._unsaid(fn.return_type, type_params))
        return typ if e.name == "clone" else None

    def _given(self, e: Call):
        """What a call gives."""
        if e.name in ("__list", "__repeat"):
            return self.module, f"Vec[{UNSAID}]"
        if e.name == "__cut":
            return self._type(e.args[0])
        head = e.name.partition("::")[0]
        if is_a(head, "Mutex", "Channel") or head in ("Mutex", "Channel"):
            return self.module, head if "[" in head else f"{head}[{UNSAID}]"
        try:
            found = self.ns.resolve_function(self.module, e.name)
        except ResolutionError:  # one of the library, a template, or a mistake that is reported later
            return None
        return found.node.return_type and (found.module_id, found.node.return_type)

    @staticmethod
    def _unsaid(text, type_params):
        return fill(text, {name: UNSAID for name, _ in type_params}) if type_params else text

    # ---- variables ----
    @property
    def seen(self) -> dict:
        """Each use of a variable -> its type. Two variables of one name, in two blocks, are two."""
        if self._seen is None:
            self._seen = {}
            names = {p.name: (self.module, self.own) if p.type == "__SELF__" and self.own else
                     (self.module, self._unsaid(p.type, self.fn.type_params)) for p in self.fn.params}
            self._visit(self.fn.body, names)
        return self._seen

    def _visit(self, x, names):
        if isinstance(x, tuple):
            names = dict(names)  # a block: what it makes ends with it
            for part in x:
                self._visit(part, names)
                if isinstance(part, LetStmt):
                    names[part.name] = (self.module, part.type_ann) if part.type_ann else self._type(part.value)
                elif isinstance(part, TupleLetStmt):
                    names.update(self._each(part.names, self._parts(self._type(part.value))))
        elif isinstance(x, Var):
            self._seen[x.node_id] = names.get(x.name)
        elif isinstance(x, (ForStmt, ParallelForStmt, LockStmt)):
            for part in children(replace(x, body=())):
                self._visit(part, names)
            self._visit(x.body, {**names, **self._made(x)})
        elif isinstance(x, Match):
            self._visit(x.scrutinee, names)
            whole = self._type(x.scrutinee)
            for arm in x.arms:
                self._visit((arm.pattern, arm.body), {**names, **self._matched(arm.pattern, whole)})
        elif isinstance(x, ClosureExpr):
            self._visit(x.body, {**names, **self._each(x.params, [t and (self.module, t) for t in x.types])})
        elif isinstance(x, IfExpr):
            self._visit(x.test, names)
            self._visit((*x.then_stmts, x.then_expr), names)
            self._visit((*x.else_stmts, x.else_expr), names)
        elif isinstance(x, Node):
            for part in children(x):
                self._visit(part, names)

    @staticmethod
    def _each(names, types) -> dict:
        return dict(zip(names, types if len(types) == len(names) else [None] * len(names)))

    def _made(self, x) -> dict:
        """The variables of a loop or a lock."""
        if isinstance(x, ParallelForStmt):
            return {x.var: None}
        if isinstance(x, LockStmt):
            whole = self._type(x.mutex)
            return {x.name: self._parts(whole)[0] if whole and element(whole[1].removeprefix(KNOWN), "Mutex") else None}
        whole = self._type(x.iterable)
        if x.pair:
            is_map = whole and is_a(whole[1].removeprefix(KNOWN), "HashMap")
            return self._each((x.var, x.second), self._parts(whole if is_map else self._item(whole)))
        return {x.var: self._item(whole)} if x.second is None else {x.var: None, x.second: self._item(whole)}

    def _matched(self, pattern, whole) -> dict:
        """The variables of a pattern for a value of the type `whole`."""
        if isinstance(pattern, PatternBind):
            return {pattern.name: whole}
        found = {pattern.bind_name: whole} if pattern.bind_name else {}
        for i, bind in enumerate(pattern.bindings):
            found.update(self._matched(bind, self._payload(pattern, i, whole)))
        return found

    def _payload(self, pattern, i, whole):
        owner, decl = self._declared(whole)
        if isinstance(decl, EnumDecl):
            variant = next((v for v in decl.variants if v.name == pattern.variant), None)
            types = dict(zip(variant.names, variant.payload)) if variant and pattern.names else dict(enumerate(variant.payload)) if variant else {}
            typ = types.get(pattern.names[i] if pattern.names else i)
            return typ and (owner[0], self._unsaid(typ, decl.type_params))
        parts = self._parts(whole)
        if pattern.kind != "tuple":  # Some, Ok or Err
            i = int(pattern.variant == "Err")
        return parts[i] if i < len(parts) else None
