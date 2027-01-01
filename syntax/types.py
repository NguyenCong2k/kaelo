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
            parts, comma = [], False
            self.nested += 1
            try:
                while not self.at(")"):
                    parts.append(self.type())
                    if self.accept(","):
                        comma = True
                        if self.at(")"):
                            break
                    else:
                        break
                self.expect(")")
            finally:
                self.nested -= 1
            if len(parts) == 1 and comma:
                self.fail("a tuple type needs at least two parts", start,
                          fix=f"write '{parts[0]}' for grouping, or add another type like '({parts[0]}, int)'")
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


def _shown_parts(full: str):
    """(kind, rendered) with enough context to parenthesize where the type grammar needs it."""
    if full.startswith("fn("):
        params, ret = parse_fn_ptr_type(full)
        text = f"fn({', '.join(shown(p) for p in params)})" + ("" if ret == "void" else f" -> {shown(ret)}")
        return "fn", text
    node = type_node(full)
    head, raw = node.head, list(args_of(full))
    if head == "Option":
        inner_kind, inner = _shown_parts(raw[0])
        if inner_kind in ("Option", "Result", "fn"):
            inner = f"({inner})"
        return "Option", f"{inner}?"
    if head == "Result":
        left_kind, left = _shown_parts(raw[0])
        right_kind, right = _shown_parts(raw[1])
        if left_kind in ("Result", "fn"):
            left = f"({left})"
        if right_kind in ("Result", "fn"):
            right = f"({right})"
        return "Result", f"{left} or {right}"
    if head == "Vec":
        return "Vec", f"[{shown(raw[0])}]"
    if head == "Array":
        return "Array", f"[{shown(raw[0])}; {raw[1]}]"
    if head == "tuple":
        return "tuple", f"({', '.join(shown(a) for a in raw)})"
    head = "str" if head == "Str" else SHORT.get(head, head).replace("::", ".")
    return "other", f"{head}[{', '.join(shown(a) for a in raw)}]" if raw else head


def shown(full: str) -> str:
    """A full type name the way it is written in a program; parsing it again gives the same type."""
    return _shown_parts(full)[1]
