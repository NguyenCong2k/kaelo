"""JSON: `json.write(value)`, and `let x: Order = json.read(text)?`.

For each type that a program reads or writes there is a function in Kaelo, made here the first time it is needed; std/json.klo
has what they share. A struct is an object, a value that may be missing is null, a variant that holds nothing is its name, and
one that holds something is {"Name": what} or {"Name": [this, that]}.
"""
from __future__ import annotations

import re

from core.diagnostics import ErrorCode
from core.layout import FLOAT_TYPES, INT_TYPES
from core.tree import Call, ExprStmt, InOutArg, Lit
from core.types import LIVE, args_of, element, is_a, list_elem, made, split_tuple_types, symbol
from syntax.display import readable
from sema.common import int_bits, is_unsigned
from sema.names.library import is_map
from sema.names.prelude import UNIT
from sema.forms.rewrite import TEXT

ANY = "Json"
DATES = {"Date": ("to_date", "2026-12-30"), "DateTime": ("to_date_time", "2026-12-30 14:05:09")}  # a text in JSON
TYPE = "TheType"


class _JsonMixin:
    # ---- what a program writes ----
    def _call_json_write(self, e, args, scopes, expected):
        if len(args) != 1:
            self.error(ErrorCode.E210_BAD_CALL, f"{e.name.replace('::', '.')}() takes one value", e)
        name, let = self._bind(e, "json", self._new(e, Lit, value=""), mutable=True)
        add = self._new(e, Call, name="__json_out", args=(args[0], self._new(e, InOutArg, expr=self._var(e, name))))
        return self._block(e, (let, self._new(e, ExprStmt, expr=add)), self._var(e, name))

    def _call_json_pretty(self, e, args, scopes, expected):
        return self._std(e, "json_pretty", self._new(e, Call, name="json::write", args=args))

    def _call_json_read(self, e, args, scopes, expected):
        whole = is_a(expected, "Result") and args_of(expected)[1] == "String"
        made = self._json_of(e, args_of(expected)[0] if whole else expected)
        return made if whole else self._or_stop(e, made)

    def _json_of(self, e, typ):
        """The value of type `typ` in a text, or what is wrong with it."""
        if len(e.args) != 1:
            self.error(ErrorCode.E210_BAD_CALL, "json.read() takes one text", e)
        if not typ or "?" in typ or typ == "void":
            self.error(ErrorCode.E204_TYPE_MISMATCH, "json.read() has to know what to make", e,
                       suggested_fix="write 'let order: Order = json.read(text)?', or 'let any: Json = json.read(text)?'")
        return self._new(e, Call, name=self._json_function(e, typ, "whole"), args=e.args)

    def _mean_try(self, e, scopes, expected, in_old):
        """`json.read(text)?`: what comes behind the '?' says which type it is."""
        want = args_of(expected)[0] if is_a(expected, "Result") else expected
        asked = self._may_fail(e.args[0], scopes, want or "?") if len(e.args) == 1 else None
        return asked and self._new(e, Call, name="__try", args=(asked,))

    # ---- inside the functions that are made ----
    def _mean_json_out(self, e, scopes, expected, in_old):
        typ = self.check_expr(e.args[0], scopes)
        return self._new(e, Call, name=self._json_function(e, "String" if typ == "Str" else typ, "write"), args=e.args)

    def _mean_json_in(self, e, scopes, expected, in_old):
        return self._new(e, Call, name=self._json_function(e, args_of(expected)[0], "read"), args=e.args)

    def _json_function(self, e, typ, what) -> str:
        """The name of the function that writes a value of this type, reads one, or reads one that is the whole text."""
        shape = self.ns.type_symbols.get(typ)
        named = shape is not None and not is_a(typ, "Option", "Result")
        module = shape.module_id if named and what != "whole" else "$std"
        name = f"__json_{what}__{symbol(typ)}"
        full = f"{self.ns.tag(module)}::{name}"
        if (typ, what) in self._json_made:
            return full
        self._json_made.add((typ, what))
        types = {TYPE: typ}

        def known(t):
            """A name for a type in the text of the function."""
            if is_a(t, "Option", "Result"):
                self._ensure_type(t, e)
            types[f"T{len(types)}"] = t
            return f"T{len(types) - 1}"
        if what == "write":
            head, body = f"(a: {TYPE}, mut out: str)", self._json_writes(e, typ)
        elif what == "read":
            head, body = f"(text: str, mut at: usize, deep: int) -> {TYPE} or str", self._json_reads(e, typ, known)
        else:
            head = f"(text: str) -> {TYPE} or str"
            body = f"var at: usize = 0 {self._reads_one('made', typ, known, '0')} __json_end(text, mut at)? made"
        body = re.sub(r"(?<!\?)\? (?!\?)", "?\n", body)  # a statement that ends in '?' ends its line
        self._add_source(module, f"fn {name}{head} {{ {body} }}", types)
        return full

    def _no_json(self, e, typ):
        self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"JSON has nothing for a value of type {readable(typ)}", e,
                   suggested_fix="make a struct of numbers, texts, lists and maps with text or whole numbers as keys")

    def _json_kind(self, e, typ):
        """What it is in JSON."""
        if typ in TEXT:
            return "text"
        if typ in INT_TYPES and int_bits(typ) <= 64:
            return "int"
        if typ in FLOAT_TYPES or typ == "bool":
            return "float" if typ != "bool" else "bool"
        if is_a(typ, "Option"):
            return "option"
        if is_a(typ, "Array"):
            return "array"
        if list_elem(typ) and "?" not in typ:
            return "list"
        if is_a(typ, "HashSet"):
            return "set"
        if is_map(typ) and (args_of(typ)[0] == "String" or args_of(typ)[0] in INT_TYPES and int_bits(args_of(typ)[0]) <= 64):
            return "map"
        if split_tuple_types(typ):
            return "tuple"
        symbol = self.ns.type_symbols.get(typ)
        if symbol is not None and symbol.module_id == UNIT and (symbol.raw == ANY or symbol.raw in DATES):
            return "any" if symbol.raw == ANY else "date"
        if typ in self.structs and all(n != LIVE for n, _ in self.structs[typ]):
            return "struct"
        if typ in self.enums and not is_a(typ, "Result"):
            return "enum"
        self._no_json(e, typ)

    # ---- writing ----
    def _json_writes(self, e, typ) -> str:
        kind = self._json_kind(e, typ)
        items = "out += '[' for i, x in {} {{ if i > 0 {{ out += ',' }} __json_out(x, mut out) }} out += ']'"
        if kind == "text":
            return "__json_quote(a, mut out)"
        if kind in ("int", "bool"):
            return 'out += f"{a}"'
        if kind == "float":
            return 'if a.is_finite() { out += f"{a}" } else { out += "null" }'
        if kind == "option":
            return 'match a { x => { __json_out(x, mut out) }, None => { out += "null" } }'
        if kind in ("list", "array"):
            return items.format("a")
        if kind == "set":
            return "let all = a.to_vec() " + items.format("all")
        if kind == "map":
            key = "k" if args_of(typ)[0] == "String" else 'f"{k}"'
            return ("out += '{' var first = true for (k, v) in a { if not first { out += ',' } first = false "
                    f"__json_quote({key}, mut out) out += ':' __json_out(v, mut out) }} out += '}}'")
        if kind == "tuple":
            return " out += ',' ".join(f"__json_out(a.{i}, mut out)" for i in range(len(split_tuple_types(typ)))).join(("out += '[' ", " out += ']'"))
        if kind == "any":
            return self._any_writes()
        if kind == "date":
            return "__json_quote(a.text(), mut out)"
        if kind == "struct":
            fields = self.structs[typ]
            if fields[0][0] == "__empty":
                return 'out += "{}"'
            if fields[0][0] == "__held":
                return "__json_out(a.__held[0], mut out)"
            return " ".join(f"out += \"{'{' if i == 0 else ','}\\\"{n}\\\":\" __json_out(a.{n}, mut out)" for i, (n, _t) in enumerate(fields)) + " out += '}'"

        def arm(v, payload):
            if not payload:
                return f'{v} => {{ out += "\\"{v}\\"" }}'
            names = [f"x{i}" for i in range(len(payload))]
            many = len(payload) > 1
            inner = " out += ',' ".join(f"__json_out({x}, mut out)" for x in names)
            return f'{v}({", ".join(names)}) => {{ out += "{{\\"{v}\\":{"[" * many}" {inner} out += "{"]" * many}}}" }}'
        return "match a { " + ", ".join(arm(v, p) for v, p in self.enums[typ]) + " }"

    @staticmethod
    def _any_writes() -> str:
        return ('match a { Null => { out += "null" }, Bool(x) => { __json_out(x, mut out) }, Int(x) => { __json_out(x, mut out) }, '
                "Float(x) => { __json_out(x, mut out) }, Text(x) => { __json_out(x, mut out) }, List(x) => { __json_out(x, mut out) }, "
                "Object(x) => { __json_out(x, mut out) } }")

    # ---- reading ----
    def _reads_one(self, name, typ, known, deep="deep + 1") -> str:
        """`let name = ...`, a value of this type. What has no bracket of its own, such as something optional, is no deeper than `deep`."""
        return f"let {name}_r: {known(made('Result', typ, 'String'))} = __json_in(text, mut at, {deep}) let {name} = {name}_r?"

    def _json_reads(self, e, typ, known) -> str:
        kind = self._json_kind(e, typ)
        if kind in ("text", "bool"):
            return f"__json_{kind}(text, mut at)"
        if kind == "float":
            # What lies beyond has no other name in this type than 'inf'.
            return f"__json_float(text, mut at, {'3.4028235677973362e38' if typ == 'f32' else '1.7976931348623157e308'}, \"{readable(typ)}\")? as {readable(typ)}"
        if kind == "int":
            bits, unsigned = int_bits(typ), is_unsigned(typ)
            low, high = (0, 2 ** bits - 1) if unsigned else (-2 ** (bits - 1), 2 ** (bits - 1) - 1)
            return f"__json_whole(text, mut at, {low}, {high}, \"{readable(typ)}\")? as {readable(typ)}"
        if kind == "any":
            return "__json_any(text, mut at, deep)"
        if kind == "date":
            make, like = DATES[self.ns.type_symbols[typ].raw]
            return f'let word = __json_text(text, mut at)? word.{make}() ?? fail __json_bad(text, at, f"\'{{word}}\' is not written like {like}")'
        if kind == "option":
            return f'if __json_word(text, mut at, "null") {{ return None }} {self._reads_one("x", element(typ, "Option"), known, "deep")} x'
        if kind in ("list", "set"):
            item = list_elem(typ) or args_of(typ)[0]
            add = "push" if kind == "list" else "insert"
            return (f"__json_open(text, mut at, deep, '[', \"a list\")? var out: {TYPE} = {'[]' if kind == 'list' else '{}'} var first = true "
                    f"while __json_more(text, mut at, mut first, ']')? {{ {self._reads_one('x', item, known)} out.{add}(x) }} out")
        if kind == "array":
            item, count = args_of(typ)
            few = f'fail __json_bad(text, at, "this list has {count} items")'
            more = f"if not __json_more(text, mut at, mut first, ']')? {{ {few} }} {self._reads_one('x', item, known)}"
            fill = f"{more} var out: {TYPE} = [x; {count}] for i in 1..{count} {{ {more} out[i] = x }}" if int(count) else f"let out: {TYPE} = []"
            return (f"__json_open(text, mut at, deep, '[', \"a list of {count}\")? var first = true {fill} "
                    f"if __json_more(text, mut at, mut first, ']')? {{ {few} }} out")
        if kind == "map":
            key, value = args_of(typ)
            has = 'fail __json_bad(text, at, f"\'{word}\' stands here twice")'
            make = "let key = word.clone()" if key == "String" else (
                f'if word.is_empty() or word[0] <= 32 {{ fail __json_bad(text, at, f"\'{{word}}\' is no whole number") }} var place: usize = 0 let key_r: {known(made("Result", key, "String"))} = __json_in(word, mut place, 0) '
                f'let key = key_r ?? fail __json_bad(text, at, f"\'{{word}}\' is no whole number") if place < word.len {{ fail __json_bad(text, at, f"\'{{word}}\' is no whole number") }}')
            return (f"__json_open(text, mut at, deep, '{{', \"an object\")? var out: {TYPE} = {{}} var first = true "
                    f"while __json_more(text, mut at, mut first, '}}')? {{ let word = __json_key(text, mut at)? {make} "
                    f"if key in out {{ {has} }} {self._reads_one('x', value, known)} out[key] = x }} out")
        if kind == "tuple":
            parts = split_tuple_types(typ)
            return f"__json_open(text, mut at, deep, '[', \"a list of {len(parts)}\")? {self._reads_some(parts, known)} ({', '.join(f'x{i}' for i in range(len(parts)))})"
        return self._struct_reads(typ, known) if kind == "struct" else self._enum_reads(typ, known)

    def _reads_some(self, parts, known) -> str:
        """x0, x1, ... of a list that holds just these."""
        few = f'fail __json_bad(text, at, "this list has {len(parts)} items")'
        reads = [f"if not __json_more(text, mut at, mut first, ']')? {{ {few} }} {self._reads_one(f'x{i}', p, known)}" for i, p in enumerate(parts)]
        return "var first = true " + " ".join(reads) + f" if __json_more(text, mut at, mut first, ']')? {{ {few} }}"

    def _struct_reads(self, typ, known) -> str:
        fields = self.structs[typ]
        if fields[0][0] == "__held":
            return f"{self._reads_one('x', list_elem(fields[0][1]), known, 'deep')} let boxed: {TYPE} = x boxed"
        if fields[0][0] == "__empty":
            fields = ()
        defaults = {f.name for f in getattr(self.ns.type_symbols[typ].node, "fields", ()) if f.default is not None}
        tests = [f"if key == \"{n}\" {{ if f{i}.is_some() {{ fail __json_bad(text, at, \"'{n}' stands here twice\") }} "
                 f"{self._reads_one('x', t, known)} f{i} = x }}" for i, (n, t) in enumerate(fields)]
        given = ", ".join(f"{n}: f{i} ?? " + ("None" if is_a(t, "Option") else f"fail __json_bad(text, at, \"'{n}' is missing in this object\")")
                          for i, (n, t) in enumerate(fields) if n not in defaults)
        later = " ".join(f"if let x = f{i} {{ made.{n} = x }}" for i, (n, _t) in enumerate(fields) if n in defaults)
        return (" ".join(f"var f{i}: {known(made('Option', t))} = None" for i, (_n, t) in enumerate(fields))
                + " __json_open(text, mut at, deep, '{', \"an object\")? var first = true "
                + "while __json_more(text, mut at, mut first, '}')? { let key = __json_key(text, mut at)? "
                + " else ".join([*tests, "{ __json_any(text, mut at, deep + 1)? }"] if tests else ["__json_any(text, mut at, deep + 1)?"]) + " } "
                + (f"var made = {TYPE} {{ {given} }} {later} made" if later else f"{TYPE} {{ {given} }}"))

    def _enum_reads(self, typ, known) -> str:
        variants = self.enums[typ]
        names = ", ".join(v for v, _ in variants)
        none = f"fail __json_bad(text, at, f\"'{{name}}' is none of {names}\")"
        plain = " ".join(f'if name == "{v}" {{ let made: {TYPE} = {v} return made }}' for v, p in variants if not p)
        out = f"if __json_next(text, mut at) == '\"' {{ let name = __json_text(text, mut at)? {plain} {none} }} "
        close = "var last = false if __json_more(text, mut at, mut last, '}')? { fail __json_bad(text, at, \"one name belongs in this object\") }"

        def arm(v, payload):
            if len(payload) == 1:
                reads = self._reads_one("x0", payload[0], known)
            else:
                reads = f"__json_open(text, mut at, deep, '[', \"a list of {len(payload)}\")? {self._reads_some(payload, known)}"
            return f'if name == "{v}" {{ {reads} {close} let made: {TYPE} = {v}({", ".join(f"x{i}" for i in range(len(payload)))}) return made }}'
        return (out + f"__json_open(text, mut at, deep, '{{', \"one of {names}\")? let name = __json_key(text, mut at)? "
                + " ".join(arm(v, p) for v, p in variants if p) + f" {none}")
