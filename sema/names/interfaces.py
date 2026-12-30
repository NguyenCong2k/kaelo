"""Interfaces as the type of a value."""
from __future__ import annotations


from core.templates import KNOWN, fill
from core.tree import EnumDecl, EnumVariant, ImplDecl, walk, replace
from syntax.lexer import tokenize
from syntax.parser import Parser


def value_of_interface(face, users) -> dict[str, tuple]:
    """An interface as the type of a value: an enum of the types that implement it. Its functions pass the call on."""
    raws = [raw for raw, _ in users]
    users = [(f"{raw}_{typ}" if raws.count(raw) > 1 else raw, typ) for raw, typ in users]  # two files may each have a Box
    variants = tuple(EnumVariant(span=face.span, node_id=-i - 1, name=raw, payload=(KNOWN + typ,)) for i, (raw, typ) in enumerate(users))
    methods = []
    for m in face.methods:
        own, *rest = m.params
        given = ", ".join("mut " * (p.mode == "inout") + p.name for p in rest)
        arms = " ".join(f"{raw}(__held0) => __held0.{m.name}({given})" for raw, _ in users)  # a parameter may have any other name
        text = f"{{ match {'mut ' * (own.mode == 'inout')}self {{ {arms} }} }}" if users else '{ panic("no value has this type") }'
        reader = Parser(tokenize(text, face.span.file), library=True)
        reader.next_id = max(x.node_id for x in walk(m))  # the parameters keep theirs
        body = reader.block()
        methods.append(replace(m, body=reader.gives_back(body) if m.return_type else body, is_pub=face.is_pub,
                                           return_type=m.return_type and fill(m.return_type, {"Self": face.name})))
    enum = EnumDecl(span=face.span, node_id=face.node_id, name=face.name, variants=variants, is_pub=True)
    return {"enums": (enum,), "impls": (ImplDecl(span=face.span, node_id=face.node_id, target=face.name, methods=tuple(methods)),)}
