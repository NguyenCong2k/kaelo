"""Types as they are written: `int`, `str`, `[T]`, `[T; 16]`, `Map[K, V]`, `T?`, `T or E`, `(A, B)`, `fn(A) -> B`.

The rest of the compiler knows them by one full name each (`Vec[i64]`, `Option[String]`), which is made here.
"""
from __future__ import annotations

import re

from .old_words import TYPES as OLD_TYPES
from core.tree import render
from core.types import args_of, made, parse_fn_ptr_type, type_node

FULL = {"int": "i64", "float": "f64", "str": "String", "Map": "HashMap", "Set": "HashSet"}
SHORT = {full: short for short, full in FULL.items()}


class TypeParser:
    def type(self, view: bool = False) -> str:
        """A type: `T`, or `T or E` for a value that may have failed. A parameter only looks at a text that it is given,
        so there (`view`) `str` is a view."""
        found = self.plain_type(view)
        return made("Result", "String" if found == "Str" else found, self.plain_type()) if self.accept("or") else found

    def plain_type(self, view: bool = False) -> str:
        """A type where an `or` after it means something else: `x as int or y`."""
        found = self.deeper(lambda: self.one_type(view))
        while self.at("?") and self.goes_on():
            self.i += 1
            found = made("Option", 'String' if found == 'Str' else found)
            self.no_deeper_than(found.count("Option["))
        return found

    def full(self, name) -> str:
        return name if name in self.own_types else FULL.get(name, name)

    def one_type(self, view) -> str:
        start = self.peek()
        if self.accept("("):
            parts = self.commas(")", self.type)
            return parts[0] if len(parts) == 1 else "(" + ", ".join(parts) + ")"
        if self.accept("["):
            item = self.type()
            length = self.fixed_length() if self.accept(";") else None
            self.expect("]")
            return made("Array", item, length) if length else made("Vec", item)
        if self.accept("fn"):
            self.expect("(")
            params = self.commas(")", lambda: self.type(view=True))
            return f"fn({', '.join(params)})" + (f" -> {self.type()}" if self.accept("->") else "")
        name = self.name("a type")
        if name == "Self" and self.self_type:
            return self.self_type
        if name == "str":
            return "Str" if view else "String"
        if name in OLD_TYPES and not self.library and name not in self.own_types and not (name == "Slice" and self.at("[")):
            self.fail(f"there is no type '{name}'", start, fix=f"write '{OLD_TYPES[name]}'")
        if name in self.modules and self.accept("."):
            module, name = name, self.name("a type")
            self.of_c((module, name), self.prev())
            name = f"{module}::{name}"
        name = self.full(name)
        if self.at("[") and self.goes_on():
            return f"{name}[{','.join(self.types_of(name, start))}]"
        return name

    def types_of(self, name, start) -> list[str]:
        """The `[str, int]` behind the name of a type."""
        self.expect("[")
        types = self.commas("]", self.type)
        if not types:
            name = SHORT.get(name, name).replace("::", ".")
            self.fail(f"the brackets behind '{name}' say what it holds, and here they are empty", start,
                      fix=f"write '{name}[{'str, int' if name == 'Map' else 'int'}]' with the types you want")
        return types

    def fixed_length(self) -> str:
        """The 16 of `[int; 16]`, or the name of a constant."""
        start = self.peek()
        written = render(self.expression())
        if not re.fullmatch(r"\d+|[^\W\d]\w*(::[^\W\d]\w*)?", written):
            self.fail("the length of a list is a whole number or the name of a constant", start,
                      fix=f"give it a name in front of the function: 'const SIZE = {written}'")
        return written


def shown(full: str) -> str:
    """A full type name the way it is written in a program."""
    if full.startswith("fn("):
        params, ret = parse_fn_ptr_type(full)
        return f"fn({', '.join(map(shown, params))})" + ("" if ret == "void" else f" -> {shown(ret)}")
    head, args = type_node(full).head, list(map(shown, args_of(full)))
    if head == "Option":
        return f"{args[0]}?" if " or " not in args[0] else f"({args[0]})?"
    if head == "Result":
        return f"{args[0]} or {args[1]}"
    if head == "Vec":
        return f"[{args[0]}]"
    if head == "Array":
        return f"[{args[0]}; {args[1]}]"
    if head == "tuple":
        return f"({', '.join(args)})"
    head = "str" if head == "Str" else SHORT.get(head, head).replace("::", ".")
    return f"{head}[{', '.join(args)}]" if args else head
