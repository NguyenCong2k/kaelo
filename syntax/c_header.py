"""`import "sqlite3.h"`: what a program names of a C header, as declarations of Kaelo.

clang reads the header, so everything means what it means in C. `Header.table` is all that the header declares, in the
words of C; `declarations` turns the names that a program uses, and what they need, into a Program.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import re
import struct

from core.clang import cache_dir, digest, for_target, keep, run_clang
from core.diagnostics import Span
from core.layout import type_size_align
from core.templates import Templates
from core.tree import (
    Attribute, Call, ConstDecl, ExternFuncDecl, FieldInit, Lit, Param, Program, StructDecl, StructField, StructLit, Unary, Var,
)
from core.types import args_of, is_a, is_fn_ptr_type, is_ptr, made
from .base import KEYWORDS

NUMBERS = {
    "char": "i8", "signed char": "i8", "unsigned char": "u8", "short": "i16", "unsigned short": "u16", "int": "i32", "unsigned int": "u32",
    "long long": "i64", "unsigned long long": "u64", "float": "f32", "double": "f64", "_Bool": "bool", "bool": "bool",
}
SIZES = {"size_t": "usize", "__size_t": "usize", "__ptrdiff_t": "isize", "uintptr_t": "usize", "ssize_t": "isize", "ptrdiff_t": "isize", "intptr_t": "isize"}
SAME = {"const", "volatile", "restrict", "__restrict", "__unaligned", "_Nonnull", "_Nullable", "__ptr32", "__ptr64", "_Null_unspecified", "typeof"}
FORMAT = 1


class Unusable(Exception):
    """Why Kaelo cannot use something that C has."""


# ---- the text of a C type ----
# ("name", text, const)  ("ptr", type)  ("array", type, length)  ("fn", result, parameters, variadic)
def c_type(text: str):
    text = re.sub(r"__attribute__\(\((.*?)\)\)", lambda m: "vectorcall" if "vectorcall" in m[1] else "", text)
    if "vectorcall" in text or "^" in text or "__vector" in text:
        raise Unusable(f"'{text}' has no form in Kaelo")
    tokens, i = re.findall(r"\.\.\.|@?[A-Za-z_]\w*|\d+|[*()\[\],]", text), 0

    def at(what):
        return i < len(tokens) and tokens[i] == what

    def base():
        nonlocal i
        words, const = [], False
        while i < len(tokens) and re.match(r"[@A-Za-z_]", tokens[i]):
            const |= tokens[i] == "const"
            words += [tokens[i]] * (tokens[i] not in SAME)
            i += 1
        return "name", " ".join(words), const

    def around(inner):
        nonlocal i
        while at("*"):
            i += 1
            const = False
            while i < len(tokens) and tokens[i] in SAME:
                const |= tokens[i] == "const"
                i += 1
            inner = "ptr", inner, const
        if at("(") and tokens[i + 1] in ("*", "("):  # int (*)(void): what is in here stands around what follows it
            start, depth = i + 1, 0
            while True:
                depth += (tokens[i] == "(") - (tokens[i] == ")")
                i += 1
                if not depth:
                    break
            inner = after(inner)
            end, i = i, start
            inner = around(inner)
            i = end
            return inner
        return after(inner)

    def after(inner):
        nonlocal i
        if at("["):
            length = int(tokens[i + 1]) if tokens[i + 1].isdigit() else 0
            i += 3 if tokens[i + 1] != "]" else 2
            return "array", after(inner), length
        if not at("("):
            return inner
        i += 1
        takes, more = [], False
        while not at(")"):
            if at("..."):
                i, more = i + 1, True
            else:
                takes.append(around(base()))
            if at(","):
                i += 1
        i += 1
        return "fn", inner, [t for t in takes if t[:2] != ("name", "void")], more

    # `around` leaves i behind a group before what follows it was read again, so everything has been read here.
    return around(base())


# ---- everything a header declares ----
def _table(tree: dict) -> dict:
    """What the header declares, by name:

    functions [type, hidden, symbol]   hidden: only C code can call it, because it is `inline` or `static`
    types     type                     `typedef`s
    records   [union, fields, spelled] fields are [name, type, is a bit field], or None if only C knows them; spelled: its type in C
    constants [value, type]            of enums
    variables type

    A type is text of C in which '@name' stands for a struct or a union, and a number type for an enum.
    """
    functions, types, constants, variables = {}, {}, {}, {}
    records, enums, by_id, typedef_of = {}, {}, {}, {}  # records: key -> [union, fields, tag, (key, field, layers) of the type it stands in]

    def inside(node):
        return [x for x in node.get("inner", ()) if not x.get("kind", "").endswith("Comment")]

    def enum(node):
        kind, value = node.get("fixedUnderlyingType", {}).get("qualType", "int"), -1
        for item in inside(node):
            if item["kind"] == "EnumConstantDecl":
                known = inside(item)
                value = int(_value_in(known[0])) if known else value + 1
                constants[item["name"]] = [value, "int" if -2 ** 31 <= value < 2 ** 31 else "unsigned int" if 0 <= value < 2 ** 32 else "long long"]
                if kind == "int" and 2 ** 31 <= value < 2 ** 32:
                    kind = "unsigned int"
        return kind

    def record(node, key, parent=None):
        fields = []
        records[key] = [node.get("tagUsed") == "union", fields, key.partition(" ")[2] and key, parent]
        members(node, key, fields)

    def members(node, key, fields):
        last = None
        for item in inside(node):
            if item["kind"] in ("RecordDecl", "EnumDecl"):
                last = item  # without a name it is the type of the field that comes next
                if item.get("name"):
                    top(item)
            elif item["kind"] == "FieldDecl":
                typ, name = item["type"]["qualType"], item.get("name", "")
                unnamed = r"(?:(?:struct|union|enum) )?(?:[\w:]+::)?\((?:unnamed|anonymous).*? at .*?:\d+:\d+\)"
                if last is not None and not name and not item.get("isBitfield"):  # what it holds counts as fields of the whole
                    if last.get("tagUsed") == "union":
                        fields.append(["", "", False])
                    else:
                        members(last, key, fields)
                    continue
                if last is not None and re.search(unnamed, typ):
                    if last["kind"] == "EnumDecl":
                        inner = enum(last)
                    else:
                        inner = f"{key}__{name}"
                        layers = re.sub(unnamed, "", typ)
                        record(last, inner, (key, name, layers.count("*") + layers.count("[")))
                    typ = re.sub(unnamed, lambda m: inner, typ)
                fields.append([name, typ, bool(item.get("isBitfield"))])

    def top(node):
        kind, name = node["kind"], node.get("name")
        if kind == "RecordDecl":
            key = f"{node.get('tagUsed')} {name}" if name else "@" + node["id"]
            by_id[node["id"]] = key
            if node.get("completeDefinition"):
                record(node, key)
            else:
                records.setdefault(key, [node.get("tagUsed") == "union", None, key, None])
        elif kind == "EnumDecl":
            by_id[node["id"]] = enums["enum " + (name or node["id"])] = enum(node)
        elif kind == "TypedefDecl":
            inner = (inside(node) or [{}])[0]
            owner = by_id.get(inner.get("decl", {}).get("id")) if inner.get("kind") in ("RecordType", "EnumType") else None
            types[name] = owner or node["type"]["qualType"]
            if owner in records:
                typedef_of.setdefault(owner, name)
        elif kind == "FunctionDecl":
            hidden = node.get("storageClass") == "static" or bool(node.get("inline"))
            functions[name] = [node["type"]["qualType"], hidden, node.get("mangledName", name).removeprefix("\x01")]
        elif kind == "VarDecl":
            variables[name] = node["type"]["qualType"]

    for node in inside(tree):
        if node.get("name") or node["kind"] in ("RecordDecl", "EnumDecl"):
            top(node)

    names = {}

    def named(key) -> str:
        """A struct is known by its typedef if it has one, else by its tag."""
        if key not in names:
            parent, tag = records[key][3], key.partition(" ")[2]
            name = f"{named(parent[0])}_{parent[1]}" if parent else typedef_of.get(key) or tag or "_" + key[1:]
            names[key] = name if name not in {**types, **functions} or typedef_of.get(key) == name else key.replace(" ", "_")
        return names[key]

    def spelled(key) -> str:
        _, _, tag, parent = records[key]
        if parent is None:
            return tag or named(key)
        return f"__typeof__({'*' * parent[2]}(({spelled(parent[0])}*)0)->{parent[1]})"

    def text(typ) -> str:
        typ = re.sub(r"\benum \w+", lambda m: enums.get(m[0], "int"), typ)
        return re.sub(r"\b(?:struct|union) \w+|@0x\w+", lambda m: "@" + named(m[0]) if m[0] in records else "@" + m[0].split()[-1], typ)
    for key, (_, _, tag, parent) in records.items():
        if not (tag or parent or key in typedef_of):  # static struct { ... } it: nobody can name this type, C neither
            records[key][1] = None
    tags = {key.partition(" ")[2]: "@" + named(key) for key in records if " " in key and not records[key][3]}
    return {
        "functions": {n: [text(t), hidden, symbol] for n, (t, hidden, symbol) in functions.items()},
        "types": {named(key): "@" + named(key) for key in records} | tags | {n: text(t) for n, t in types.items()},
        "records": {named(key): [r[0], r[1] and [[n, text(t), bits] for n, t, bits in r[1]], spelled(key)] for key, r in records.items()},
        "constants": constants, "variables": {n: text(t) for n, t in variables.items()},
    }


def _value_in(node):
    while "value" not in node:
        node = node["inner"][0]
    return node["value"]


# ---- reading it, once ----
class HeaderError(Exception):
    def __init__(self, message, fix=None):
        super().__init__(message)
        self.fix = fix


class Header:
    def __init__(self, written: str, beside: Path, folders=(), target=None):
        """`written` stands in an import; it means a file next to the importing one, or in one of the folders, or of the system."""
        own = (beside / written).resolve()
        self.file = own if own.is_file() else None
        self.start = f'#include "{own.as_posix()}"\n' if self.file else f"#include <{written}>\n"
        self.flags = [*for_target(target), *(f"-I{Path(f).resolve()}" for f in folders), "-w", "-ferror-limit=0", "-fsyntax-only"]
        self.target, self.written = target or ("win64" if os.name == "nt" else "linux-x64"), written
        self.key = digest(FORMAT, Path(__file__).stat().st_mtime_ns, self.start, self.flags)
        self.table = self._cached()
        if self.file is None:
            self.file = Path(next(iter(self.table["files"])))

    def _cached(self) -> dict:
        place = cache_dir() / f"header_{self.key}.json"
        try:
            table = json.loads(place.read_text(encoding="utf-8"))
            if all(_stamp(file) == stamp for file, stamp in table["files"].items()):
                return table
            place.unlink()
        except (OSError, ValueError):
            pass
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            source, used = Path(folder) / "header.c", Path(folder) / "used"
            source.write_text(self.start, encoding="utf-8")
            done = run_clang(*self.flags, "-MD", "-MF", used, "-Xclang", "-skip-function-bodies", "-Xclang", "-ast-dump=json", source)
            if done.returncode and "skip-function-bodies" in done.stderr:
                done = run_clang(*self.flags, "-MD", "-MF", used, "-Xclang", "-ast-dump=json", source)
            if done.returncode:
                said = done.stderr.strip()
                if self.file is None and "file not found" in said.split("\n")[0]:
                    raise HeaderError(f"there is no header '{self.written}', neither next to this file nor among those of the system",
                                      "say where it is: '-I folder', or 'include_dirs = [\"folder\"]' under [link] in kaelo.toml")
                raise HeaderError(f"clang cannot read '{self.written}':\n" + "\n".join(said.split("\n")[:12]),
                                  "a header that needs another one first: include both, in the right order, in a header of your own")
            files = [f.replace("\\ ", " ") for f in re.split(r"(?<!\\)\s+", used.read_text(encoding="utf-8").replace("\\\n", " ").partition(": ")[2]) if f]
        table = _table(json.loads(done.stdout)) | {"files": {f: _stamp(f) for f in files if Path(f) != source}}
        keep(place, lambda path: path.write_text(json.dumps(table), encoding="utf-8"))
        return table

    def probe(self, lines: list[str]) -> dict[str, dict]:
        """What clang says about declarations that stand after the header: their names begin with 'kaelo_'. A wrong one has no value."""
        place = cache_dir() / f"probe_{digest(self.key, self.table['files'], lines)}.json"

        def ask(path):
            import tempfile
            with tempfile.TemporaryDirectory() as folder:
                source = Path(folder) / "probe.c"
                source.write_text(self.start + "\n".join(lines), encoding="utf-8")
                text = run_clang(*self.flags, "-Xclang", "-ast-dump=json", "-Xclang", "-ast-dump-filter=kaelo_", source).stdout
            found, reader, at = {}, json.JSONDecoder(), text.find("{")
            while at >= 0:
                node, end = reader.raw_decode(text, at)
                found[node.get("name", "")] = node
                at = text.find("{", end)
            path.write_text(json.dumps(found), encoding="utf-8")
        return json.loads(keep(place, ask).read_text(encoding="utf-8"))

    def names(self) -> list[str]:
        return [n for part in ("functions", "types", "constants", "variables") for n in self.table[part]]


def _stamp(file) -> list[int]:
    try:
        now = os.stat(file)
    except OSError:
        return []
    return [now.st_mtime_ns, now.st_size]


# ---- what a program uses of it ----
class Declarations:
    """The names of a header that a program uses, as a Program; `missing` says why some of them are not in it."""
    def __init__(self, header: Header, names):
        self.header, self.table = header, header.table
        self.functions, self.aliases, self.constants, self.missing = [], [], [], {}
        self.structs = {}    # name -> ((field, type), ...), as `core.layout` wants them
        self.unknown = {}    # name -> why there are no values of it in Kaelo, only pointers
        self.waiting = []    # structs whose sizes clang has not said yet
        self.macros = []
        self.shaped = []     # macros that stand for a struct
        self.next_id = 0
        for name in names:
            self._try(name, self._name)
        self._ask_clang()
        for fn in self.functions[:]:
            try:
                self._by_value(fn)
            except Unusable as why:
                self.functions.remove(fn)
                self.missing[fn.name] = str(why)
        self.program = self.node(Program, module=None, generics=Templates({}, {}), functions=(), externs=tuple(self.functions), aliases=tuple(self.aliases),
                                 constants=tuple(self.constants), structs=tuple(self._struct(n) for n in self.structs))

    def node(self, kind, **parts):
        self.next_id += 1
        return kind(span=Span(str(self.header.file), 1, 1, 1), node_id=self.next_id, **parts)

    def _try(self, name, work):
        try:
            work(name)
        except Unusable as why:
            self.missing[name] = str(why)

    def _name(self, name):
        table = self.table
        if name in table["functions"]:
            self._function(name)
        elif name in table["constants"]:
            value, typ = table["constants"][name]
            self._constant(name, self.typ(("name", typ, False)), self.number(value))
        elif name in table["types"]:
            typ = self.pointer(("name", name, False)) if self.bare(("name", name, False))[0][0] == "fn" else self.typ(("name", name, False), "pointer")
            if typ != name:
                self.aliases.append((name, typ))
        elif name in table["variables"]:
            self._reads(name, c_type(table["variables"][name]))
        else:
            self.macros.append(name)

    # ---- types ----
    def typ(self, t, place="value") -> str:
        """The type of Kaelo for a type of C, where a value stands, or a field, or what a pointer leads to."""
        if t[0] == "ptr":
            return self.pointer(t[1])
        if t[0] == "array":
            if place != "field" or not t[2]:
                raise Unusable("it is a list without a length")
            return made("Array", self.typ(t[1], "field"), str(t[2]))
        if t[0] == "fn":
            raise Unusable("it is a function")
        name = t[1]
        if name.startswith("@"):
            return self.record(name[1:], place)
        if name in ("long", "unsigned long"):
            return ("i" if name == "long" else "u") + ("32" if self.header.target == "win64" else "64")
        if name == "long double" and self.header.target in ("win64", "macos-arm64"):
            return "f64"
        if name == "char":
            return "i8" if place == "value" and self.header.target != "linux-arm64" else "u8"  # that system alone has no sign in it
        if name in NUMBERS or name in SIZES:
            return NUMBERS.get(name) or SIZES[name]
        if name in self.table["types"] and name != "va_list":
            return self.typ(c_type(self.table["types"][name]), place)
        raise Unusable(f"Kaelo has no '{name}'")

    def bare(self, t):
        """`t` with the names of `typedef` taken away, and whether it is const."""
        const = t[-1] is True
        while t[0] == "name" and t[1] in self.table["types"] and t[1] not in SIZES:
            t = c_type(self.table["types"][t[1]])
            const |= t[-1] is True and t[0] != "fn"
        return t, const

    def pointer(self, to) -> str:
        to, const = self.bare(to)
        if to[0] == "fn":
            result, takes, more = to[1:]
            try:
                parts = [self.typ(p) for p in takes]
                gives = "" if result[:2] == ("name", "void") else self.typ(result)
            except Unusable:
                return "RawPtr"
            if more or any(t in self.structs for t in (*parts, gives)):
                return "RawPtr"
            return f"fn({', '.join(parts)})" + (gives and f" -> {gives}")
        try:
            if to[:2] == ("name", "void") or to[0] == "array":
                return "RawPtr"
            return made("CPtr" if const else "CMutPtr", self.typ(to, "pointer"))
        except Unusable:
            return "RawPtr"

    def record(self, name, place) -> str:
        if name not in self.structs:
            fields = (self.table["records"].get(name) or (False, None, ""))[1]
            self.structs[name] = ()
            self.waiting += [name] * bool(fields)
            if not fields:
                self.unknown[name] = "only C knows what is in it"
        if place != "pointer" and name in self.unknown:
            raise Unusable(f"'{name}' can only stand behind a pointer: {self.unknown[name]}")
        return name

    def shape(self, name) -> frozenset:
        """The struct with every other one that it leads to: only what is the same all the way down is the same type."""
        known, todo = {}, [name]
        while todo:
            n = todo.pop()
            if n not in known:
                known[n] = self.structs[n]
                todo += {w for _, t in known[n] for w in re.findall(r"\w+", t)} & self.structs.keys()
        return frozenset(known.items())

    # ---- functions ----
    def _function(self, name, of=None):
        typ, hidden, symbol = self.table["functions"][of or name]
        _, result, takes, more = c_type(typ)
        params = [self.typ(t) for t in takes]
        gives = None if self.bare(result)[0][:2] == ("name", "void") else self.typ(result)
        self._extern(name, params, gives, symbol, hidden, variadic=more)

    def _reads(self, name, t):
        """A variable, or a macro whose value is known when the program runs: a function without parameters gives it."""
        many = t[0] == "array"
        self._extern(name, (), self.pointer(t[1]) if many else self.typ(t), name, True, reads=f"__typeof__({'&*' * many}{name})")

    def _extern(self, name, params, gives, symbol, hidden, **more):
        """`hidden`: only C code after this header can name it, so its address gets a name that no other header uses."""
        self.functions.append(self.node(
            ExternFuncDecl, name=name, params=tuple(self.node(Param, mode="", name=f"p{i}", type=t) for i, t in enumerate(params)), return_type=gives,
            symbol=f"{name}_{digest(self.header.start)[:8]}" if hidden else symbol.removeprefix("_" * self.header.target.startswith("macos")),  # LLVM puts that one there itself
            through=self.header.start if hidden else None, **more))

    def _by_value(self, fn):
        """C may pass a struct in registers, chosen by what its fields are (on Windows by its size alone); so all of them must be known."""
        for t in (*(p.type for p in fn.params), fn.return_type):
            why = self.unknown.get(t) or self.header.target != "win64" and t in self.structs and self._partly(t) and "Kaelo cannot see all of its fields"
            if why:
                raise Unusable(f"it takes or gives a '{t}' itself, not a pointer to it: {why}")

    def _partly(self, name) -> bool:
        parts = [args_of(t)[0] if is_a(t, "Array") else t for _, t in self.structs[name]]
        return any(field.startswith("__") for field, _ in self.structs[name]) or any(t in self.structs and self._partly(t) for t in parts)

    # ---- sizes and macros, which clang computes ----
    def _ask_clang(self):
        sizes = {}  # struct -> (size, alignment, [(field, type, offset)])
        while self.waiting or self.macros:
            waiting, macros, self.waiting, self.macros = self.waiting, self.macros, [], []
            lines, fields = [], {}
            for i, name in enumerate(waiting):
                union, parts, spelled = self.table["records"][name]
                lines.append(f"enum {{ kaelo_s{i} = sizeof({spelled}), kaelo_a{i} = _Alignof({spelled}) }};")
                fields[name] = []
                for j, (field, typ, bits) in enumerate(parts):
                    try:
                        known = None if union or bits or not field else self.typ(c_type(typ), "field")
                    except Unusable:
                        continue
                    if known:
                        fields[name].append((field, known, f"kaelo_o{i}_{j}"))
                        lines.append(f"enum {{ kaelo_o{i}_{j} = __builtin_offsetof({spelled}, {field}) }};")
            for i, name in enumerate(macros):
                lines += [f"#ifdef {name}", f"enum {{ kaelo_d{i} = 1 }};", "#endif", f"static __typeof__({name}) kaelo_v{i} = {name};",
                          f"static __typeof__(&({name})) kaelo_f{i} = &({name});",
                          f"enum {{ kaelo_n{i} = (long long)({name}) }};"]
            found = self.header.probe(lines)

            def number(which):
                return int(_value_in(found[which]["inner"][0]))
            for i, name in enumerate(waiting):
                sizes[name] = number(f"kaelo_s{i}"), number(f"kaelo_a{i}"), [(f, t, number(o)) for f, t, o in fields[name]]
            for i, name in enumerate(macros):
                self._try(name, lambda name: self._macro(name, i, found))
        for name in list(sizes):
            self._lay_out(name, sizes)
        for name, typ, node, of_c in self.shaped:
            try:
                self._constant(name, None, self.value(node, typ))
            except Unusable:
                self._try(name, lambda name: self._reads(name, of_c))

    def _lay_out(self, name, sizes):
        """Fields of Kaelo that lie where C puts them, with hidden ones for what Kaelo has no type for."""
        if name not in sizes:
            return
        size, align, fields = sizes.pop(name)
        for _, typ, _ in fields:
            self._lay_out(args_of(typ)[0] if is_a(typ, "Array") else typ, sizes)
        fields = [f for f in fields if (args_of(f[1])[0] if is_a(f[1], "Array") else f[1]) not in self.unknown]
        kinds = {1: "u8", 2: "u16", 4: "u32", 8: "u64"}
        out, at, widest = [], 0, max([type_size_align(t, self.structs)[1] for _, t, _ in fields], default=1)
        lacks = widest < align  # some hidden field has to be as wide as what it stands for

        def room(until):
            nonlocal at, lacks
            first = (at + align - 1) // align * align
            parts = [("u8", first - at), (kinds.get(align), (until - first) // align), ("u8", (until - first) % align)] \
                if lacks and align in kinds and first + align <= until else [("u8", until - at)]
            for unit, count in parts:
                if count:
                    out.append((f"__{len(out)}", made("Array", unit, str(count))))
                    lacks &= unit == "u8"
            at = until
        for field, typ, offset in fields:
            wide, step = type_size_align(typ, self.structs)
            if offset < at or offset % step:  # a packed struct; what it says about this field is left hidden
                continue
            if (at + step - 1) // step * step != offset:
                room(offset)
            out.append((field + "_" if field in KEYWORDS else field, typ))
            at = offset + wide
        if at < size and (lacks or (at + widest - 1) // widest * widest != size):
            room(size)
        self.structs[name] = tuple(out)
        if lacks or type_size_align(name, self.structs) != (size, align):
            self.structs[name], self.unknown[name] = (), f"it lies at multiples of {align} bytes"

    # ---- constants ----
    def _constant(self, name, typ, value):
        self.constants.append(self.node(ConstDecl, name=name, typ=typ, value=value, is_pub=True))

    def _macro(self, name, i, found):
        if f"kaelo_d{i}" not in found:
            from difflib import get_close_matches
            near = get_close_matches(name, self.header.names(), 1)
            raise Unusable("there is no such name in it" + (f"; did you mean '{near[0]}'?" if near else ""))
        what = found.get(f"kaelo_f{i}", {})
        while what.get("kind") in ("VarDecl", "UnaryOperator", "ParenExpr") and what.get("inner"):
            what = what["inner"][0]
        if what.get("referencedDecl", {}).get("kind") == "FunctionDecl":  # #define MessageBox MessageBoxA
            return self._function(name, what["referencedDecl"]["name"])
        made_of = (found.get(f"kaelo_v{i}", {}).get("inner") or [None])[0]
        if made_of is None:
            raise Unusable("it is a macro that is no value; what it does needs a function in a .c file of your own")
        typ = c_type(re.sub(r"\b(?:struct|union) ", "", re.sub(r"\benum \w+", "int", _type_of(found[f"kaelo_v{i}"]))))
        if typ[0] == "array" and self.bare(typ[1])[0][:2] == ("name", "char"):
            while made_of["kind"] != "StringLiteral":
                made_of = made_of["inner"][0]
            try:
                return self._constant(name, "Str", self.node(Lit, value=_text(made_of["value"])))
            except UnicodeDecodeError:
                raise Unusable("it is a text that is not UTF-8") from None
        known = self.typ(typ)
        if known in self.structs:
            return self.shaped.append((name, known, made_of, typ))
        try:
            value = _computed(made_of) if known in ("f32", "f64") else int(_value_in(found[f"kaelo_n{i}"]["inner"][0]))
        except (Unusable, KeyError, IndexError):
            return self._reads(name, typ)
        if known in ("f32", "f64"):
            return self._constant(name, known, self.number(value, known))
        self._constant(name, known, self.number(value % 2 ** 64 if known in ("u64", "usize") else value, known))

    def value(self, node, typ):
        """What clang shows of an initial value, as an expression of the Kaelo type `typ`."""
        while node["kind"] in ("ParenExpr", "CompoundLiteralExpr", "ConstantExpr", "ImplicitCastExpr") and typ in self.structs:
            node = node["inner"][0]
        if typ in self.structs:
            if node["kind"] != "InitListExpr" or self.unknown.get(typ) or self._partly(typ):
                raise Unusable("its value is not known before the program runs")
            return self.node(StructLit, name=typ, fields=tuple(
                self.node(FieldInit, name=f, value=self.value(x, t)) for (f, t), x in zip(self.structs[typ], node["inner"])))
        return self.number(_computed(node), typ)

    def number(self, value, typ="i64"):
        value = float(value) if typ in ("f32", "f64") else bool(value) if typ == "bool" else int(value)
        return self.node(Lit, value=value) if value >= 0 else self.node(Unary, op="-", operand=self.node(Lit, value=-value))

    def zero(self, typ):
        if typ in self.structs:
            return self.node(StructLit, name=typ, fields=())
        if is_a(typ, "Array"):
            item, count = args_of(typ)
            return self.node(Call, name="__repeat", args=(self.zero(item), self.node(Lit, value=int(count))))
        if is_ptr(typ) or is_fn_ptr_type(typ):
            return self.node(Var, name="None")
        return self.node(Lit, value=False if typ == "bool" else 0.0 if typ in ("f32", "f64") else 0)

    def _struct(self, name):
        """Fields that a program leaves out are zero, as in C. A struct without fields is one that only C knows."""
        return self.node(StructDecl, name=name, is_pub=True, attributes=(self.node(Attribute, name="repr_c", args=()),), fields=tuple(
            self.node(StructField, name=f, type=t, default=self.zero(t)) for f, t in self.structs[name]))


def _type_of(node) -> str:
    return node["type"].get("desugaredQualType") or node["type"]["qualType"]


def _computed(node):
    """The number that `node` stands for."""
    kind, inner = node["kind"], node.get("inner", ())
    if "value" in node and kind != "StringLiteral":
        value = node["value"]
        value = float(value) if kind == "FloatingLiteral" or "." in str(value) or "e" in str(value) else int(value)
    elif kind in ("ParenExpr", "ConstantExpr", "ImplicitCastExpr", "CStyleCastExpr") and inner:
        value = _computed(inner[-1])
    elif kind == "UnaryOperator" and node["opcode"] in "+-":
        value = _computed(inner[0]) * (-1 if node["opcode"] == "-" else 1)
    elif kind == "BinaryOperator" and node["opcode"] in "+-*/":
        a, b = (_computed(x) for x in inner)
        whole = not isinstance(a, float) and not isinstance(b, float)
        if node["opcode"] == "/" and not b:
            raise Unusable("it divides by zero")
        value = {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: int(a / b) if whole else a / b}[node["opcode"]]()
    elif kind == "ImplicitValueInitExpr":
        value = 0
    else:
        raise Unusable("its value is not known before the program runs")
    kind = _type_of(node)
    return struct.unpack("f", struct.pack("f", value))[0] if kind == "float" else float(value) if kind == "double" else value


def _text(quoted: str) -> str:
    """The text of a literal as clang prints it: bytes that are no ASCII stand there as \\303."""
    plain = {"n": 10, "t": 9, "r": 13, "a": 7, "b": 8, "f": 12, "v": 11, "0": 0}
    parts = re.findall(r"\\([0-7]{3})|\\(.)|(.)", quoted[1:-1], re.S)
    return b"".join(bytes([int(o, 8)]) if o else bytes([plain.get(e, ord(e))]) if e else c.encode() for o, e, c in parts).decode("utf-8")
