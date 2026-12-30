"""Whose method a call means, before any type is checked.

Which parameters a function keeps has to be known before its body is checked, and `l.push(x)` keeps x if `l` is a list, but
perhaps not if it is a struct with a `push` of its own. What is written says which one it is: the types of the parameters, of
the fields and of the variables, and what functions and methods give. Where it does not say so, the answer is None, and then
every `push` there is counts.
"""
from __future__ import annotations

from dataclasses import replace

from core.templates import KNOWN
from core.tree import (
    Call, ClosureExpr, EnumDecl, Field, ForStmt, Function, IfExpr, Index, InOutArg, LetStmt, Lit, LockStmt, Match, MatchPattern, MethodCall, Node, ParallelForStmt,
    PatternBind, RangeExpr, ReturnStmt, BreakStmt, ContinueStmt, StructDecl, StructLit, TupleIndex, TupleLit, TupleLetStmt, Var, children,
)
from core.types import ARITY, args_of, element, is_a, is_fn_ptr_type, list_elem, made, type_node
from sema.facts.operations import ASKED, GIVES
from sema.names.namespace import BOX, BUILT_IN, STD_TYPES, ResolutionError
from syntax.patterns import PRESENT

LIBRARY = ("", "")  # the owner of what lists, tables, texts and the like can do
SOME_TYPE = ("", "some type")  # the owner of what a type parameter with an interface can do: a type of the program that has one
UNSAID = "?"  # a type, or a part of one, that nothing says
BOUND = "$bound"  # a type parameter with an interface: some type that implements it, so no list, map or lock
KINDS = {"Vec": "list", "Slice": "list", "Array": "list", "HashMap": "map", "HashSet": "set"}


class Receivers:
    """The variables of one function. Every type here is a text that means the same in every module: `Vec[$u1::Log]`."""

    def __init__(self, ns, module: str, fn: Function, own: str | None):
        self.ns, self.module, self.fn, self.own = ns, module, fn, own  # own: the type of `self`
        self._seen = None

    def owner(self, expr):
        """(module, name) of the struct or the enum that `expr` is, a template without its types; LIBRARY; SOME_TYPE; or None."""
        return self._declared(self._type(expr))[0]

    def has_interface(self) -> bool:
        """Does the type of `self` implement one?"""
        return bool(getattr(self._declared(self.own and self._here(self.module, self.own))[1], "interfaces", ()))

    # ---- types ----
    def _here(self, module, text, given=None) -> str:
        """What module `module` means by `text`; `given` says what its type parameters stand for."""
        if text.startswith(KNOWN):
            text = text.removeprefix(KNOWN)
            symbol = None if is_a(text, *ARITY) else self.ns.type_symbols.get(text)
            if symbol is None:
                return made(type_node(text).head, *(self._here(module, KNOWN + a) for a in args_of(text))) if args_of(text) else text
            name, args = symbol.made or (symbol.raw, ())
            return self._named(symbol.module_id, name, [self._here(module, KNOWN + a) for a in args])
        if is_fn_ptr_type(text):
            return text
        if given and text in given:
            return given[text]
        try:
            head = type_node(text).head
        except ValueError:  # reported where the type is resolved
            return UNSAID
        args = [self._here(module, a, given) for a in args_of(text)]
        if head == "tuple" or head in ARITY or head in BUILT_IN:
            return made(head, *args) if args else head
        alias, _, raw = head.rpartition("::")
        target = self.ns.module_of(module, alias)
        if target is None:
            return UNSAID
        if raw == BOX or raw in STD_TYPES and not alias and not self.ns._names_type(target, raw):
            target = "$std"
        if (target, raw) in self.ns.aliases:
            return self._here(target, self.ns.aliases[target, raw])
        return self._named(target, raw, args) if self.ns._names_type(target, raw) or (target, raw) in self.ns.interfaces else UNSAID

    def _named(self, module, name, args) -> str:
        if name == BOX:  # methods look through it
            return args[0] if args else UNSAID
        full = f"{self.ns.tag(module)}::{name}"
        return made(full, *args) if args else full

    def _declared(self, typ):
        """The owner of the methods, the declaration if there is one, and what its type parameters stand for."""
        head = type_node(typ or UNSAID).head
        if head == "tuple" or head in ARITY or head in BUILT_IN or is_fn_ptr_type(head):
            return LIBRARY, None, {}
        alias, _, raw = head.rpartition("::")
        if not alias:
            return SOME_TYPE if head == BOUND else None, None, {}
        module = self.ns.module_of(self.module, alias)
        symbol = self.ns.types_by_module[module].get(raw)
        if symbol is not None:
            return (module, raw), symbol.node, {}
        templates = self.ns.unit_by_id[module].program.generics
        decl = templates.declared.get(raw) if templates else None
        return (module, raw), decl, self._open(decl.type_params, args_of(typ)) if decl else {}

    @staticmethod
    def _open(type_params, args=()) -> dict:
        """What type parameters stand for: these types as far as they are given."""
        return {name: args[i] if i < len(args) else BOUND if bounds else UNSAID for i, (name, bounds) in enumerate(type_params)}

    def _learn(self, pattern, typ, given):
        """`typ` stands where a declaration says `pattern`: find out what the type parameters in it are."""
        if typ in (None, UNSAID) or not given:
            return
        if pattern in given:
            given[pattern] = typ if given[pattern] in (UNSAID, BOUND) else given[pattern]
        elif type_node(pattern).head == type_node(typ).head or list_elem(pattern) and list_elem(typ):
            for part, found in zip(args_of(pattern), args_of(typ)):
                self._learn(part, found, given)

    # ---- values ----
    def _type(self, e):
        if isinstance(e, InOutArg):
            return self._type(e.expr)
        if isinstance(e, Var):
            return self.seen.get(e.node_id)
        if isinstance(e, Lit):
            return "String" if isinstance(e.value, str) else None
        if isinstance(e, StructLit):
            return self._made_of(self._here(self.module, e.name), [(f.name, f.value) for f in e.fields])
        if isinstance(e, Field):
            owner, decl, given = self._declared(self._type(e.obj))
            field = next((f.type for f in decl.fields if f.name == e.name), None) if isinstance(decl, StructDecl) else None
            return field and self._here(owner[0], field, given)
        if isinstance(e, TupleLit):
            return made("tuple", *(self._type(x) or UNSAID for x in e.items))
        if isinstance(e, TupleIndex):
            parts = args_of(self._type(e.obj) or UNSAID)
            return parts[e.index] if e.index < len(parts) else None
        if isinstance(e, Index):
            typ = self._type(e.obj)
            return typ if isinstance(e.index, RangeExpr) else args_of(typ)[-1] if is_a(typ, "HashMap") else list_elem(typ)
        if isinstance(e, MethodCall):
            return self._answer(e)
        if isinstance(e, Call):
            return self._given(e)
        if isinstance(e, IfExpr):
            return self._one_of([e.then_expr, e.else_expr])
        if isinstance(e, Match):
            leave = (ReturnStmt, BreakStmt, ContinueStmt)
            return self._one_of([a.body for a in e.arms if not (isinstance(a.body, tuple) and a.body and isinstance(a.body[-1], leave))])
        return None

    def _one_of(self, values):
        """The type of a choice, if all of them have the same."""
        types = {self._type(x) for x in values}
        return types.pop() if len(types) == 1 else None

    def _made_of(self, typ, parts):
        """A type whose value is made of these parts: (field or place, value)."""
        owner, decl, given = self._declared(typ)
        if given and isinstance(decl, StructDecl):
            fields = {f.name: f.type for f in decl.fields}
            for name, value in parts:
                if name in fields:
                    self._learn(fields[name], self._type(value), given)
            return self._named(*owner, list(given.values()))
        return typ

    def _answer(self, e: MethodCall):
        """What a method gives."""
        typ = self._asked(e.obj) if e.name in ASKED else self._type(e.obj)
        owner, decl, given = self._declared(typ)
        if owner == LIBRARY:
            return self._of_library(e, typ)
        module, name = owner or ("", None)
        if not module:
            return typ if e.name == "clone" else None
        symbol = self.ns.types_by_module[module].get(name)
        if symbol is not None:
            own = self.ns.methods_by_type.get(symbol.canonical, {}).get(e.name)
            fn = own and own.node
        else:
            templates = self.ns.unit_by_id[module].program.generics
            impl = templates.methods.get(name) if templates else None
            fn = next((m for m in impl.methods if m.name == e.name), None) if impl else None
        if fn is None:
            return typ if e.name == "clone" else None
        return self._result(fn, module, {**given, **self._open(fn.type_params)}, fn.params[1:], e.args)

    def _result(self, fn, module, given, params, args):
        """What a function gives for these arguments."""
        for p, a in zip(params, args):
            self._learn(p.type, self._type(a), given)
        return fn.return_type and self._here(module, fn.return_type, given)

    def _of_library(self, e, typ):
        """What a method of a list, a map, a text ... gives: the library says it, or the table of what the compiler does itself."""
        if e.name == "clone":
            return typ
        head = type_node(typ).head
        kind = KINDS.get(head, "text" if head in ("String", "Str") else head)
        found = GIVES.get(kind, {}).get(e.name)
        if found:
            last = e.args[-1] if e.args else None
            given = {**dict(zip("KV" if kind == "map" else "TE", args_of(typ))),
                     "R": isinstance(last, ClosureExpr) and self._type(last.body) or UNSAID, "A": e.args and self._type(e.args[0]) or UNSAID}
            return self._here(self.module, found, given)
        fn = self.ns.unit_by_id["$std"].program.generics.declared.get(f"{kind}_{e.name}")
        if not isinstance(fn, Function):
            return None
        given = self._open(fn.type_params)
        self._learn(fn.params[0].type, typ, given)
        return self._result(fn, "$std", given, fn.params[1:], e.args)

    def _asked(self, e):
        """The type of a value where the program asks whether it is there: `v.pop()` stops if there is none, or gives an Option."""
        typ = self._type(e)
        if isinstance(e, MethodCall) and e.name == "pop" and typ and self._declared(self._type(e.obj))[0] == LIBRARY:
            return made("Option", typ)
        return typ

    def _given(self, e: Call):
        """What a call gives."""
        if e.node_id in self.seen:  # of a variable
            return None
        first = e.args and self._type(e.args[0]) or UNSAID
        if e.name == "__fmt":
            return "String"
        if e.name == "__map":
            return made("HashMap", first, e.args and self._type(e.args[1]) or UNSAID)
        if e.name in ("__list", "__repeat", "Some"):
            return made("Option" if e.name == "Some" else "Vec", first)
        if e.name == "__cut":
            return first
        if e.name == "__try":
            return element(self._asked(e.args[0]), "Option", "Result") if e.args else None
        maker, _, name = e.name.rpartition("::")
        if maker in BUILT_IN:
            return maker if name in ("new", "with_capacity", "from_seed") else None
        if type_node(maker).head in ARITY:
            head = type_node(maker).head
            return self._here(self.module, maker) if args_of(maker) else made(head, first if head == "Mutex" else UNSAID, *[UNSAID] * (ARITY[head] - 1))
        typ = maker and self._here(self.module, maker)
        owner, decl, given = self._declared(typ)
        if isinstance(decl, EnumDecl):
            for pattern, value in zip(next((v.payload for v in decl.variants if v.name == name), ()), e.args):
                self._learn(pattern, self._type(value), given)
            return self._named(*owner, list(given.values()))
        try:
            template = self.ns.template(self.module, e.name)
            if template:
                fn = self.ns.unit_by_id[template[0]].program.generics.declared[template[1]]
                given = self._open(fn.type_params, [self._here(self.module, t) for t in e.type_args])
                return self._result(fn, template[0], given, fn.params, e.args) if isinstance(fn, Function) else None
            found = self.ns.resolve_function(self.module, e.name)
        except ResolutionError:  # one of the library, or a mistake that is reported later
            return None
        return self._result(found.node, found.module_id, {}, (), ())

    # ---- variables ----
    @property
    def seen(self) -> dict:
        """Each use of a variable, by the id of the node -> its type. Two variables of one name, in two blocks, are two."""
        if self._seen is None:
            self._seen = {}
            own = self.own and self._here(self.module, self.own)
            given = {**self._declared(own)[2], **self._open(self.fn.type_params)}
            names = {p.name: own if p.type == "__SELF__" else self._here(self.module, p.type, given) for p in self.fn.params}
            self._visit(self.fn.body, names)
        return self._seen

    def _visit(self, x, names):
        if isinstance(x, tuple):
            names = dict(names)  # a block: what it makes ends with it
            for part in x:
                self._visit(part, names)
                if isinstance(part, LetStmt):
                    names[part.name] = self._here(self.module, part.type_ann) if part.type_ann else self._type(part.value)
                elif isinstance(part, TupleLetStmt):
                    names.update(self._each(part.names, args_of(self._type(part.value) or UNSAID)))
        elif isinstance(x, Var):
            self._seen[x.node_id] = names.get(x.name)
        elif isinstance(x, (ForStmt, ParallelForStmt, LockStmt)):
            for part in children(replace(x, body=())):
                self._visit(part, names)
            self._visit(x.body, {**names, **self._made(x)})
        elif isinstance(x, Match):
            self._visit(x.scrutinee, names)
            asks = any(a.pattern.variant in (PRESENT, "None") or a.pattern.kind == "fail" for a in x.arms)
            whole = self._asked(x.scrutinee) if asks else self._type(x.scrutinee)
            absent = {(a.pattern.variant, i) for a in x.arms for i, b in enumerate(a.pattern.bindings)
                      if isinstance(b, MatchPattern) and b.variant == "None"}
            for arm in x.arms:
                self._visit((arm.pattern, arm.body), {**names, **self._matched(arm.pattern, whole, absent)})
        elif isinstance(x, MethodCall):
            self._visit(x.obj, names)
            for part in x.args:
                if isinstance(part, ClosureExpr):
                    self._visit(part.body, {**names, **self._written(part), **self._taken(x, part)})
                else:
                    self._visit(part, names)
        elif isinstance(x, Call) and x.name == "ffi::with_box_mut" and x.type_args and isinstance(x.args[-1], ClosureExpr):
            self._visit(x.args[:-1], names)
            self._visit(x.args[-1].body, {**names, x.args[-1].params[0]: self._here(self.module, x.type_args[0])})
        elif isinstance(x, ClosureExpr):
            self._visit(x.body, {**names, **self._written(x)})
        elif isinstance(x, IfExpr):
            self._visit(x.test, names)
            self._visit((*x.then_stmts, x.then_expr), names)
            self._visit((*x.else_stmts, x.else_expr), names)
        elif isinstance(x, Node):
            if isinstance(x, Call) and x.name in names:
                self._seen[x.node_id] = None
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
            return {x.name: element(self._type(x.mutex), "Mutex")}
        whole = self._type(x.iterable)
        item = list_elem(whole) or element(whole, "HashSet")
        if x.pair:
            return self._each((x.var, x.second), args_of(whole if is_a(whole, "HashMap") else item or UNSAID))
        return {x.var: item} if x.second is None else {x.var: None, x.second: item}

    def _matched(self, pattern, whole, absent=()) -> dict:
        """The variables of a pattern for a value of the type `whole`. A pattern of an Option or a Result stands for what is there, as in
        sema/forms/patterns.py. `absent`: (variant, place) of the parts that another arm looks at when they are None."""
        if isinstance(pattern, PatternBind):
            return {pattern.name: whole}
        if pattern.kind == "fail":
            pattern, whole = pattern.bindings[0], args_of(whole)[-1] if is_a(whole, "Result") else None
            return self._matched(pattern, whole)
        if is_a(whole, "Option", "Result"):
            if pattern.variant in (PRESENT, "Some", "Ok", "Err"):
                part = args_of(whole)[-1 if pattern.variant == "Err" else 0]
                return self._matched(pattern.bindings[0], part) if pattern.bindings else {}
            whole = args_of(whole)[0]
            if pattern.kind != "bind":
                return self._matched(pattern, whole)
        if pattern.kind == "bind":
            return {pattern.bind_name: whole}
        found = {}
        for i, (bind, part) in enumerate(zip(pattern.bindings, self._payload(pattern, whole))):
            there = isinstance(bind, PatternBind) and (pattern.variant, i) in absent and element(part, "Option", "Result")
            found.update(self._matched(bind, there or part))
        return found

    def _payload(self, pattern, whole) -> list:
        """The types of the parts that a pattern has."""
        unsaid = [None] * len(pattern.bindings)
        if pattern.kind == "tuple":
            parts = args_of(whole or UNSAID)
            return parts if len(parts) == len(unsaid) else unsaid
        owner, decl, given = self._declared(whole)
        variant = next((v for v in decl.variants if v.name == pattern.variant), None) if isinstance(decl, EnumDecl) else None
        if variant is None:
            return unsaid
        types = dict(zip(variant.names if pattern.names else range(len(variant.payload)), variant.payload))
        parts = [types.get(n) for n in pattern.names or range(len(unsaid))]
        return [p and self._here(owner[0], p, given) for p in parts]

    def _written(self, closure) -> dict:
        types = closure.types or [None] * len(closure.params)
        return {name: self._here(self.module, t) if t else None for name, t in zip(closure.params, types)}

    def _taken(self, e: MethodCall, closure) -> dict:
        """The variables of a closure that a method of the library calls with what the value holds."""
        whole = self._asked(e.obj) if e.name in ASKED else self._type(e.obj)
        if self._declared(whole)[0] != LIBRARY or not args_of(whole):
            return {}
        item = args_of(whole)[int(e.name == "map_err")] if e.name != "map_err" or is_a(whole, "Result") else None
        return dict(zip(closure.params, (self._type(e.args[0]), item) if e.name == "fold" else (item, item)))
