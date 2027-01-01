"""How the compiler's own names look in a program: what a message shows is what may be typed."""
from __future__ import annotations

import re
from dataclasses import replace

from core.diagnostics import Diagnostic
from core.tree import Function, render, render_attribute
from core.types import name_parts, of_symbol
from .types import shown

HEADS = "Vec|Array|Slice|HashMap|HashSet|Option|Result|Mutex|Channel|CPtr|CMutPtr"
WORDS = {"i64": "int", "f64": "float", "String": "str", "Str": "str", "Vec": "list", "HashMap": "Map", "HashSet": "Set", "inout": "mut",
         "parallel_for": "parallel for", "parallel_scope": "parallel"}
HIDDEN = re.compile(r"'__[a-z]+\d+'|\b__[a-z]+\d+\b")  # a variable that the program does not have
WORD = re.compile(r"(?<![\w.])(" + "|".join(WORDS) + r")(?!\w)")
FULL = re.compile(rf"\b(?:{HEADS})\[")


def plain_name(name) -> str:
    """The name of a type or a function as it stands in the program: `Stack.push`."""
    text = readable(name)
    parts = name_parts(text)
    return f"{parts[0]}.{parts[-1]}" if len(parts) > 1 else text


def readable(message: str | None) -> str | None:
    """A message with types, names and marks as a program writes them."""
    if not message:
        return message
    message = re.sub(r"AEGx(?:[0-9a-f]{2})+", lambda m: of_symbol(m[0]), message)
    out, at = [], 0
    while m := FULL.search(message, at):
        end = _closing(message, m.end())
        out += message[at:m.start()], shown(message[m.start():end]) if "]" in message[m.end():end] else message[m.start():end]
        at = end
    message = "".join(out) + message[at:]
    message = re.sub(r"\$=|\$\w+::|\b__c_(?=\w)|(?<=[.:])__(?=[a-z])| -> void\b", "", HIDDEN.sub("this value", message))  # what only the compiler sees
    return WORD.sub(lambda m: WORDS[m[1]], message).replace("::", ".")


def in_words(d: Diagnostic, as_written) -> Diagnostic:
    """A diagnostic about types and variables in the words of the program; `as_written` knows what its own types are called."""
    fix = d.suggested_fix if d.suggested_fix and not HIDDEN.search(d.suggested_fix) else None
    return replace(d, message=readable(as_written(d.message)), suggested_fix=fix and readable(as_written(fix)))


def _closing(text, i) -> int:
    """The place behind the bracket that closes the one before `i`."""
    depth = 1
    while i < len(text) and depth:
        depth += {"[": 1, "]": -1}.get(text[i], 0)
        i += 1
    return i


def signature(fn: Function, name=None, types=None, result=None) -> str:
    """The first line of a function: `pub mut fn sell(name: str, count: int = 1) -> int or OrderError uses io`.

    `types` (by the id of the parameter) and `result` are the full types, where they are known.
    """
    own = fn.params[:1] if fn.params and fn.params[0].name == "self" else ()
    params = []
    for p in fn.params[len(own):]:
        default = f" = {render(p.default)}" if p.default is not None else ""
        params.append("mut " * (p.mode == "inout") + f"{p.name}: {shown((types or {}).get(p.node_id, p.type))}{default}")
    result = result or fn.return_type
    after = "" if not result or result == "void" else f" -> {shown(result)}"
    if fn.no_value:
        after = " or " + after.rpartition(" or ")[2]
    generic = ", ".join(t + (": " + " + ".join(bounds) if bounds else "") for t, bounds in fn.type_params)
    return "".join((*(render_attribute(a) + " " for a in fn.attributes), "pub " * fn.is_pub, "mut " * (bool(own) and own[0].mode == "inout"),
                    "fn ", name or fn.name, f"[{generic}]" if generic else "", f"({', '.join(params)})", readable(after),
                    f" uses {', '.join(fn.uses)}" if fn.uses else ""))
