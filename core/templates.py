"""Declarations with type parameters, and the instances that a program needs.

A template is an ordinary declaration whose types name its parameters. An instance is the same tree with
those names replaced. Nothing is made ahead of time: `Namespace.resolve_type` and the checker ask for what
they meet.
"""
from __future__ import annotations

import re
from .types import ARITY, RESOLVED, args_of, is_fn_ptr_type, made, parse_fn_ptr_type, type_node
from dataclasses import dataclass

from .tree import (
    Call, Cast, ClosureExpr, ConstDecl, EnumDecl, EnumInit, EnumVariant, Function, ImplDecl, LetStmt, MethodCall, Node, Param, StructDecl,
    StructField, StructLit, replace,
)

# Where a tree holds the text of a type.
TYPES_IN = {
    Param: ("type",), StructField: ("type",), LetStmt: ("type_ann",), Cast: ("type",), Function: ("return_type",), EnumVariant: ("payload",),
    ClosureExpr: ("types",), Call: ("type_args", "name"), MethodCall: ("type_arg",), ConstDecl: ("typ",), StructLit: ("name",),
    EnumInit: ("enum_name",),
}
KNOWN = RESOLVED


def module_tag(index: int) -> str:
    """A name for the module at this place in the program. It means the same in every file, and no source text can contain it."""
    return f"$u{index}"


def known(typ: str) -> str:
    """A canonical type as a text that means the same in every module; a container keeps its name in front."""
    head = type_node(typ).head
    return made(head, *(KNOWN + a for a in args_of(typ))) if head in ARITY and args_of(typ) else KNOWN + typ


def with_types(node, change):
    """The tree with every type text passed through `change`."""
    if isinstance(node, tuple):
        return tuple(with_types(x, change) for x in node)
    if not isinstance(node, Node):
        return node
    texts = TYPES_IN.get(type(node), ())
    new = {}
    for name in texts:
        old = getattr(node, name)
        if old is not None:
            new[name] = tuple(x and change(x) for x in old) if isinstance(old, tuple) else change(old)
    for name in node.PARTS:
        old = getattr(node, name)
        if name not in texts and isinstance(old, (tuple, Node)):
            new[name] = with_types(old, change)
    return replace(node, **new)


def fill(text: str, given: dict[str, str]) -> str:
    """A type text, or the name `Type::member`, with type parameters replaced."""
    member = re.fullmatch(r"(.*\])(::\w+)", text)
    if member:
        return fill(member[1], given) + member[2]
    if is_fn_ptr_type(text):
        params, ret = parse_fn_ptr_type(text)
        return f"fn({', '.join(fill(p, given) for p in params)}) -> {fill(ret, given)}".removesuffix(" -> void")
    node = type_node(text)
    return made(node.head, *(fill(a, given) for a in args_of(text))) if node.args else given.get(text, text)


@dataclass(frozen=True)
class Templates:
    """What one module declares with type parameters."""
    declared: dict[str, Node]
    methods: dict[str, ImplDecl]  # type -> its functions

    @classmethod
    def of(cls, found: dict[str, list]) -> Templates:
        """Take the templates out of the lists of declarations that a parser has read."""
        declared, methods = {}, {}
        for kind in ("structs", "enums", "functions"):
            declared.update((d.name, d) for d in found[kind] if d.type_params)
            found[kind] = [d for d in found[kind] if not d.type_params]
        for impl in found["impls"]:
            if impl.target in declared:
                methods[impl.target] = impl
        found["impls"] = [i for i in found["impls"] if i.target not in declared]
        return cls(declared, methods)

    def params(self, name) -> dict[str, tuple]:
        """Type parameters, with their bounds, of a function `f`, a type `T`, or a variant `T::V`."""
        return dict(self.declared[name.partition("::")[0]].type_params)

    def signature(self, name) -> Function | None:
        """The template as a function: a struct takes its fields, a variant its parts."""
        owner, _, member = name.partition("::")
        decl = self.declared.get(owner)
        if decl is None or isinstance(decl, Function):
            return decl if decl is not None and not member else None
        if isinstance(decl, StructDecl):
            return None if member else self._as_function(decl, name, decl.fields)
        found = next((v for v in decl.variants if v.name == member), None)
        return self._as_function(decl, name, found.payload) if found else None

    @staticmethod
    def _as_function(decl, name, items) -> Function:
        params = tuple(Param(span=decl.span, node_id=decl.node_id, mode="", name=getattr(x, "name", "value"), type=getattr(x, "type", x),
                             default=getattr(x, "default", None)) for x in items)
        return Function(span=decl.span, node_id=decl.node_id, name=name, params=params, body=(), requires=(), ensures=(),
                        return_type=made(decl.name, *(p for p, _ in decl.type_params)) if decl.type_params else decl.name, is_pub=decl.is_pub)

    def method(self, owner, member) -> Function | None:
        impl = self.methods.get(owner)
        return next((m for m in impl.methods if m.name == member), None) if impl else None

    def instance(self, name, unique, args) -> dict[str, tuple]:
        """The declarations for these type arguments, as fields of a Program."""
        decl = self.declared[name]
        given = {p: KNOWN + a for (p, _), a in zip(decl.type_params, args)}
        def change(text):
            return fill(text, given)
        made = replace(with_types(decl, change), name=unique, type_params=())
        kind = {StructDecl: "structs", EnumDecl: "enums", Function: "functions"}[type(decl)]
        parts = {kind: (made,)}
        if name in self.methods:
            parts["impls"] = (replace(with_types(self.methods[name], change), target=unique),)
        return parts
