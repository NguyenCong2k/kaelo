"""What to write instead of a word or a sign that Kaelo does not have."""
from __future__ import annotations

TYPES = {
    "i64": "int", "f64": "float", "String": "str", "Str": "str", "string": "str", "char": "str", "text": "str", "double": "float",
    "boolean": "bool", "Vec": "[T]", "List": "[T]", "list": "[T]", "Array": "[T]", "Slice": "[T]", "Option": "T?", "Optional": "T?",
    "Result": "T or E", "HashMap": "Map[K, V]", "Dict": "Map[K, V]", "dict": "Map[K, V]", "HashSet": "Set[T]", "Box": "T",
}
WORDS = {
    "inout": "mut", "impl": "the functions inside 'struct Name { ... }'", "class": "struct", "trait": "interface", "def": "fn",
    "func": "fn", "function": "fn", "elif": "else if", "loop": "while true", "do": "while true", "switch": "match", "case": "match",
    "println": "print", "eprintln": "eprint", "spec": "'require ...' and 'ensure ...' before the body", "requires": "require",
    "ensures": "ensure", "null": "None", "nil": "None", "True": "true", "False": "false", "throw": "fail", "raise": "fail",
    "try": "'value?' to pass an error on, or 'match'", "Err": "fail", "Ok": "the value itself", "Some": "the value itself",
    "parallel_for": "parallel for", "parallel_scope": "parallel { spawn { ... } }", "dyn": "the name of the interface",
    "static": "const", "async": "parallel", "new": "Name { field: value }", "with": "defer", "del": "nothing: values end by themselves",
}
MODULES = ("str", "math", "string", "Math")  # their functions belong to the values
SIGNS = {
    "::": "'.', as in 'Size.Large'", "&&": "and", "||": "or", "!": "not", ";": "a new line", "++": "x += 1", "--": "x -= 1",
    "**": "x.pow(n)",
}


def instead(parser, tok) -> str | None:
    """A fix for what stands at `tok`, or just before it, if it looks like another language."""
    i = next((k for k in range(max(0, parser.i - 1), len(parser.tokens)) if parser.tokens[k] is tok), parser.i)
    before, after = parser.tokens[max(0, i - 1)], parser.tokens[min(i + 1, len(parser.tokens) - 1)]
    for a, b in ((tok, after), (before, tok)):
        if a.kind == b.kind == "SYM" and a.end == b.pos and a.text + b.text in SIGNS:
            return f"write {SIGNS[a.text + b.text]}"
    if tok.kind == "SYM" and tok.text in SIGNS:
        return f"write {SIGNS[tok.text]}"
    if tok.text == "=" and before.kind != "SYM":
        return "use '==' to compare; declare a variable with 'let x = ...' or 'var x = ...'"
    if tok.text == ":" and parser.in_head or before.text == ":" and before.kind == "SYM" and parser.in_head:
        return "a block stands in braces: '{ ... }'"
    if "lambda" in (tok.text, before.text):
        return "write '|x| x + 1'"
    if tok.text == "&":
        return "write 'mut x' to let a function change x; reading needs no sign"
    if tok.text == "<" and before.text[:1].isupper():
        return f"type arguments stand in square brackets: '{before.text}[T]'"
    for t in (tok, before):
        if t.kind == "IDENT" and t.line == tok.line and t.text in WORDS:
            return f"write {WORDS[t.text]}" if WORDS[t.text][0] == "'" or " " in WORDS[t.text] else f"write '{WORDS[t.text]}'"
    return None
