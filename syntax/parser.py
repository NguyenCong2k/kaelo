"""Tokens -> syntax tree: declarations. Statements, expressions, patterns and types have files of their own.

Short forms that need no types (`if let`, `x ?? return`, a value at the end of a block) become core
syntax while they are read; everything that depends on types is left to the checker.
"""
from __future__ import annotations

import re
from pathlib import Path

from core.constants import constant_type
from core.flow import always_leaves
from core.templates import Templates
from core.tree import (
    Attribute, Call, ClosureExpr, ConstDecl, EnumDecl, EnumVariant, ExternFuncDecl, Function, ImplDecl, ImportDecl,
    InterfaceDecl, Lit, LockStmt, Param, Program, ReturnStmt, StructDecl, StructField, StructLit, TupleLit, Var, children, replaced, replace,
)
from core.diagnostics import Diagnostic, ErrorCode, ParseError
from core.types import LIVE, is_a, made
from .base import KEYWORDS, TALLEST, ParserBase
from .expressions import ExpressionParser
from .lexer import tokenize
from .patterns import PatternParser
from .statements import StatementParser
from .types import TypeParser

PARTS = {  # the parts of the library, with the functions that programs call as fs.exists(path)
    "fs": ("read_file", "write_file", "append_file", "read_bytes", "write_bytes", "exists", "is_folder", "list", "make_folder", "remove", "move", "copy", "size", "modified", "walk", "temp_folder", "safe_path",
           "join", "file_name", "stem", "extension", "parent"),
    "json": ("read", "write", "pretty"), "proc": ("run",), "io": ("read_line",), "env": ("args", "var"),
    "clock": ("today", "date_time", "unix", "monotonic_ns"), "math": (), "ffi": None,
}
INNER = {"rand", "secret"}  # only the library itself uses these
USES = ("io", "fs", "env", "proc", "clock", "rand", "ffi")


class Parser(StatementParser, ExpressionParser, PatternParser, TypeParser, ParserBase):
    def __init__(self, tokens, library=False):
        super().__init__(tokens)
        self.library = library  # the library's own source may use names that programs cannot
        if own := None if library else next((t for t in tokens if t.kind == "IDENT" and t.text.startswith("__")), None):
            self.fail(f"names that begin with '__' belong to the compiler: '{own.text}'", own, fix=f"write '{own.text.strip('_') or 'x'}'")
        self.modules = set(PARTS) | (INNER if library else set())
        self.parts = {} if library else PARTS
        self.own_types = {b.text for a, b in zip(tokens, tokens[1:]) if a.kind == "IDENT" and a.text in ("struct", "enum", "interface")}
        self.own_constants = {b.text for a, b in zip(tokens, tokens[1:]) if a.kind == "IDENT" and a.text == "const"}
        self.own_functions = set(self.functions_of_file())
        self.constants = {}  # name -> type

    def functions_of_file(self):
        depth = 0
        for a, b in zip(self.tokens, self.tokens[1:]):
            if a.kind == "SYM":
                depth += (a.text == "{") - (a.text == "}")
            elif depth == 0 and a.text == "fn" and a.kind == "IDENT":
                yield b.text

    # ---- program ----
    def program(self, allow_empty=True) -> Program:
        start = self.peek()
        found = {k: [] for k in ("imports", "structs", "enums", "interfaces", "functions", "impls", "externs", "constants")}
        while self.peek().kind != "EOF":
            decl_start = self.peek()
            attrs, is_pub = self.attributes(), self.accept("pub")
            first = self.peek()
            if attrs and first.text in ("const", "enum", "interface"):
                self.fail(f"unknown {first.text} attribute '@{attrs[0].name}'", decl_start,
                          code=ErrorCode.E105_UNKNOWN_ATTRIBUTE,
                          fix=f"remove '@{attrs[0].name}': {first.text} declarations take no attributes")
            if first.text == "import" and not attrs and not is_pub:
                found["imports"].append(self.import_())
            elif first.text == "const":
                found["constants"].append(self.constant(is_pub))
            elif first.text == "struct":
                self.struct(is_pub, attrs, found)
            elif first.text == "enum":
                self.enum(is_pub, found)
            elif first.text == "interface":
                found["interfaces"].append(self.interface(is_pub))
            elif first.text == "fn":
                found["functions"].append(self.function(attrs, is_pub))
            elif first.text == "extern" and not attrs and not is_pub:
                found["externs"] += self.extern()
            else:
                self.fail(f"expected a declaration, got '{first.text}'", code=ErrorCode.E104_INVALID_SYNTAX, fix={
                    "var": "a variable of the whole program does not exist: put it in a struct that functions get as 'mut', or write 'const'",
                    "let": "write 'const'", "mut": "'mut fn' stands inside a struct; elsewhere write 'fn f(mut x: T)'",
                }.get(first.text))
        if not allow_empty and not any(found.values()):
            self.fail("this file declares nothing", start, code=ErrorCode.E104_INVALID_SYNTAX)
        found["functions"] = [f for fn in found["functions"] for f in (self.main(fn) if fn.name == "main" else (fn,))]
        found["imports"] = [replace(i, names=tuple(self.asked.get(i.alias, {}).items())) for i in found["imports"]]
        templates = Templates.of(found)
        return self.node(Program, start, module=None, generics=templates, **{k: tuple(v) for k, v in found.items()})

    def main(self, fn):
        """An error that leaves main is printed, and the program reports failure."""
        if fn.return_type is None and passes_errors(fn.body):
            fn = replace(fn, return_type="Result[i32,String]", no_value=True, body=self.ends_well(fn.body))
        if not is_a(fn.return_type, "Result"):
            return (fn,)
        text = 'fn main() -> i32 { match __main() { fail e => { eprint(f"error: {e}") return 1 } _ => return 0 } }'
        nested = Parser(tokenize(text, fn.span.file), library=True)
        nested.next_id = self.next_id
        outer = nested.function((), False)
        self.next_id = nested.next_id
        inner = replace(fn, name="__main")
        call = Call(span=fn.span, node_id=0, name="__main",
                    args=tuple(Var(span=fn.span, node_id=self.new_id(), name=p.name) for p in fn.params))
        body = replaced(outer.body, lambda n: replace(call, node_id=n.node_id) if isinstance(n, Call) and n.name == "__main" else n)
        return inner, replace(outer, params=self.fresh(fn.params), body=body, span=fn.span)

    def import_(self) -> ImportDecl:
        start = self.expect("import")
        path = self.peek()
        if path.kind != "STRING":
            self.fail(f"expected the path of a file, got '{path.text}'", fix="write 'import \"file.klo\"'; the standard library needs no import")
        if bad := next((c for c in path.text if c < " " or c in '"<>|?*'), None):  # the path becomes a line of C, or a part of one
            self.fail(f"no file has {bad!r} in its name", path)
        self.i += 1
        alias = self.name("a name for the import") if self.accept("as") else None
        stem = Path(path.text).stem
        is_c = path.text.endswith(".h")
        alias = alias or (re.sub(r"\W", "_", stem).lower() if is_c else stem)
        if not re.fullmatch(r"[a-z_]\w*", alias) or alias in KEYWORDS:
            self.fail(f"'{alias}' cannot stand before a point: such a name begins with a small letter", path,
                      fix=f"write 'import \"{path.text}\" as other_name'", code=ErrorCode.E104_INVALID_SYNTAX)
        self.files.add(alias)
        self.modules |= self.files
        if is_c:
            self.asked.setdefault(alias, {})
        return self.node(ImportDecl, start, path=path.text, alias=alias)

    def constant(self, is_pub) -> ConstDecl:
        start = self.expect("const")
        name = self.name("the name of the constant")
        typ = self.type(view=True) if self.accept(":") else None
        self.expect("=")
        value = self.expression()
        self.not_too_tall(value)
        if typ is None and not (isinstance(value, (StructLit, TupleLit)) or isinstance(value, Call) and value.name in ("__list", "__map")):
            typ = constant_type(value, self.constants.get)
            if typ is None:
                self.fail(f"constant '{name}' needs a type", start, fix=f"say it: 'const {name}: int = ...', or whatever it is", code=ErrorCode.E104_INVALID_SYNTAX)
        self.constants[name] = typ
        return self.node(ConstDecl, start, name=name, typ=typ, value=value, is_pub=is_pub)

    def type_params(self) -> tuple:
        """`[T: Ord + Hash, U]`"""
        if not self.accept("["):
            return ()

        def one():
            name, bounds = self.name("a type parameter"), []
            if self.accept(":"):
                bounds.append(self.interface_name())
                while self.accept("+"):
                    bounds.append(self.interface_name())
            return name, tuple(bounds)
        return tuple(self.commas("]", one))

    def interface_name(self) -> str:
        name = self.name("an interface")
        if name in self.modules and self.accept("."):
            name += "::" + self.name("an interface")
        return name

    # ---- types ----
    def struct(self, is_pub, attrs, found):
        start = self.expect("struct")
        name, params, interfaces = self.type_head()
        fields, methods = [], []
        while not self.at("}"):
            if self.at_function():
                methods.append(self.method())
                continue
            first = self.peek()
            field = self.name("a field, a function or '}'")
            self.expect(":")
            typ = self.type()
            default = self.expression() if self.accept("=") else self.empty_value(first, typ)
            fields.append(self.node(StructField, first, name=field, type=typ, default=default))
            self.accept(",")
        self.expect("}")
        if any(m.name == "drop" for m in methods):
            fields.append(self.node(StructField, start, name=LIVE, type="bool", default=self.node(Lit, start, value=True)))
        if not fields:  # a type has a size
            fields.append(self.node(StructField, start, name="__empty", type="bool", default=self.node(Lit, start, value=False)))
        found["structs"].append(self.node(StructDecl, start, name=name, fields=tuple(fields), is_pub=is_pub, attributes=attrs,
                                          type_params=params, interfaces=interfaces))
        self.methods_of(start, name, methods, found)

    def empty_value(self, start, typ):
        """What a field is when nobody says: nothing, or no items. Other types have to be given."""
        if is_a(typ, "Option"):
            return self.node(Var, start, name="None")
        if is_a(typ, "Vec", "HashMap", "HashSet"):
            return self.node(Call, start, name="__list" if typ[0] == "V" else "__map", args=())
        return None

    def enum(self, is_pub, found):
        start = self.expect("enum")
        name, params, interfaces = self.type_head()
        variants, methods = [], []
        while not self.at("}"):
            if self.at_function():
                methods.append(self.method("enum"))
                continue
            first = self.peek()
            variant = self.name("a variant, a function or '}'")
            if not variant[0].isupper():
                self.fail(f"the variant '{variant}' has to begin with a capital letter", first, fix=f"write '{variant[0].upper()}{variant[1:]}'")
            payload, names = (), ()
            if self.accept("("):
                payload = tuple(self.commas(")", self.type))
            elif self.accept("{"):
                while not self.at("}"):
                    names += (self.name("a part of the variant"),)
                    self.expect(":")
                    payload += (self.type(),)
                    self.accept(",")
                self.expect("}")
            variants.append(self.node(EnumVariant, first, name=variant, payload=payload, names=names))
            self.accept(",")
        self.expect("}")
        found["enums"].append(self.node(EnumDecl, start, name=name, variants=tuple(variants), is_pub=is_pub, type_params=params,
                                        interfaces=interfaces))
        self.methods_of(start, name, methods, found)

    def type_head(self):
        """`Name[T]: Interface {`"""
        tok = self.peek()
        name = self.name("the name of the type")
        if not name[0].isupper() and not self.library:
            self.fail(f"the type '{name}' has to begin with a capital letter", tok, fix=f"write '{name[0].upper()}{name[1:]}'")
        params, interfaces = self.type_params(), []
        self.self_type = f"{name}[{','.join(p for p, _ in params)}]" if params else name
        if self.accept(":"):
            interfaces.append(self.interface_name())
            while self.accept(","):
                interfaces.append(self.interface_name())
        self.expect("{")
        return name, params, tuple(interfaces)

    def methods_of(self, start, name, methods, found):
        self.self_type = None
        if methods:
            found["impls"].append(self.node(ImplDecl, start, target=name, methods=tuple(methods)))

    def interface(self, is_pub) -> InterfaceDecl:
        start = self.expect("interface")
        name = self.name("the name of the interface")
        self.expect("{")
        methods = []
        while not self.at("}"):
            methods.append(self.method("interface"))
        self.expect("}")
        return self.node(InterfaceDecl, start, name=name, methods=tuple(methods), is_pub=is_pub)

    # ---- functions ----
    def at_function(self) -> bool:
        k = 0
        while self.next_is(k, "pub") or self.next_is(k, "mut"):
            k += 1
        return self.next_is(k, "fn") or self.at("@")

    def method(self, of="struct") -> Function:
        attrs, is_pub, start = self.attributes(), self.accept("pub"), self.peek()
        changes = self.accept("mut")
        own = self.node(Param, start, mode="inout" if changes else "", name="self", type="__SELF__")
        fn = self.function(attrs, is_pub, own, of != "interface")
        if fn.name == "drop":
            if of != "struct":
                self.fail(f"only a struct has a 'drop', and this is an {of}", start, fix="put what has to be ended into a struct of its own")
            if not changes or len(fn.params) > 1 or fn.return_type or fn.type_params or fn.requires or fn.ensures:
                self.fail("'drop' runs by itself when a value ends: it takes nothing, gives nothing and asks for nothing", start,
                          fix="write 'mut fn drop() { ... }', or choose another name")
        return fn

    def function(self, attrs, is_pub, own=None, body=True) -> Function:
        began, start = self.i, self.expect("fn")
        name = self.name("the name of the function")
        type_params = self.type_params()
        self.expect("(")
        params = self.commas(")", self.param)
        self.local = self.different(params)
        result, error = None, None
        if self.accept("->"):
            result = self.plain_type()
        if self.accept("or"):
            error = self.plain_type()
        return_type = result if error is None else made("Result", result or "i32", error)
        uses = self.uses() if self.accept("uses") else None
        requires, ensures = [], []
        while self.at("require", "ensure"):
            clauses = requires if self.peek().text == "require" else ensures
            self.i += 1
            clauses.append(self.with_head(True, self.expression))
        stmts, no_value = (), result is None and error is not None
        if body:
            stmts = self.block()
            if self.i - began > TALLEST:  # a shorter one cannot be that tall
                self.not_too_tall(stmts)
            if no_value:
                stmts = self.ends_well(stmts)
            elif return_type is not None:
                stmts = self.gives_back(stmts)
        elif self.at("{"):
            self.fail("an interface only says what its functions take and give back", fix="leave out the body")
        return self.node(Function, start, name=name, params=tuple(params if own is None else (own, *params)), return_type=return_type,
                         requires=tuple(requires), ensures=tuple(ensures), body=stmts, attributes=attrs,
                         is_pub=is_pub, no_value=no_value, uses=uses, type_params=type_params)

    def gives_back(self, stmts) -> tuple:
        """A value at the end of a function is what it gives back."""
        before, value = self.split_tail(stmts)
        if value is not None:
            return (*before, ReturnStmt(span=value.span, node_id=self.new_id(), value=value))
        if stmts and isinstance(stmts[-1], LockStmt):  # the value has to be there before the lock opens again
            return (*stmts[:-1], replace(stmts[-1], body=self.gives_back(stmts[-1].body)))
        return stmts

    def ends_well(self, stmts) -> tuple:
        """The end of a function that can only fail, or give nothing, is success."""
        if always_leaves(stmts):
            return stmts
        ok = self.node(Call, self.prev(), name="Ok", args=(self.node(Lit, self.prev(), value=0),))
        return (*stmts, self.node(ReturnStmt, self.prev(), value=ok))

    def new_id(self) -> int:
        self.next_id += 1
        return self.next_id

    def different(self, params) -> set:
        """The names of the parameters, each of them once."""
        names = [p.name for p in params]
        for p in params:
            if names.count(p.name) > 1:
                raise ParseError(Diagnostic(ErrorCode.E217_DUPLICATE_DEFINITION, f"two parameters have the name '{p.name}'", span=p.span))
        return set(names)

    def param(self) -> Param:
        start = self.peek()
        mode = "inout" if self.accept("mut") else ""
        if self.at("self"):
            before, after = self.tokens[:self.i], self.tokens[self.i + 1:]
            name = next(b.text for a, b in zip(reversed(before[:-1]), reversed(before)) if a.text == "fn")
            rest = "..." if after[0].text == "," and after[1].text != ")" else ""
            self.fail("'self' is not written as a parameter", fix=f"write '{'mut ' * bool(mode)}fn {name}({rest}) {{ ... }}' inside the struct"
                      + ("" if mode else f", or 'mut fn {name}({rest}) {{ ... }}' if it changes the struct"))
        name = self.value_name("a parameter")
        typ = None
        if self.accept(":"):
            typ = self.type(view=not mode)
        elif not self.at("="):
            self.fail(f"parameter '{name}' needs a type", start, fix=f"write '{name}: int'")
        default = self.expression() if self.accept("=") else None
        typ = typ or constant_type(default, self.constants.get)
        if typ is None:
            self.fail(f"parameter '{name}' needs a type", start, fix=f"write '{name}: int = ...'")
        return self.node(Param, start, mode=mode, name=name, type=typ, default=default)

    def uses(self) -> tuple:
        """`uses fs, io`: what the function does besides computing."""
        found = []
        while True:
            tok = self.peek()
            if tok.text not in USES:
                self.fail(f"'{tok.text}' is nothing that a function can use", fix=f"the names are {', '.join(USES)}")
            self.i += 1
            found.append(tok.text)
            if not self.accept(","):
                return tuple(dict.fromkeys(found))

    def extern(self) -> list[ExternFuncDecl]:
        self.expect("extern")
        abi = self.peek()
        if abi.kind != "STRING" or abi.text != "C":
            self.fail("only 'extern \"C\"' is supported", code=ErrorCode.E104_INVALID_SYNTAX)
        self.i += 1
        self.expect("{")
        out = []
        while not self.at("}"):
            start = self.expect("fn")
            name = self.name("the name of the function")
            self.expect("(")
            params = self.commas(")", self.param)
            result = self.type() if self.accept("->") else None
            out.append(self.node(ExternFuncDecl, start, name=name, params=tuple(params), return_type=result))
        self.expect("}")
        return out

    def attributes(self) -> tuple:
        found = []
        while self.at("@"):
            start = self.expect("@")
            name = self.name("an attribute")

            def one():
                key = self.name("a setting")
                self.expect("=")
                tok = self.peek()
                self.i += 1
                if tok.kind == "NUMBER":
                    return key, self.number(tok)
                if tok.kind not in ("IDENT", "STRING"):
                    self.fail("expected a value", tok, code=ErrorCode.E104_INVALID_SYNTAX)
                return key, {"true": True, "false": False}.get(tok.text, tok.text) if tok.kind == "IDENT" else tok.text
            args = self.commas(")", one) if self.accept("(") else []
            found.append(self.node(Attribute, start, name=name, args=tuple(args)))
        return tuple(found)


# ---- questions about trees ----
def passes_errors(node) -> bool:
    """Whether a `?` or a `fail` here leaves the function."""
    rest = [node]
    while rest:
        at = rest.pop()
        if isinstance(at, Call) and at.name in ("__try", "Err"):
            return True
        if not isinstance(at, ClosureExpr):
            rest += children(at)
    return False


def parse_source(source: str, filename: str = "<input>", library=False) -> Program:
    return Parser(tokenize(source, filename), library).program()


def parse_source_with_starts(source: str, filename: str = "<input>", library=False) -> tuple[Program, tuple[int, ...]]:
    """Parse and also return the token start offsets of statements (used by fmt to split adjacent statements)."""
    parser = Parser(tokenize(source, filename), library)
    program = parser.program()
    return program, tuple(parser.statement_starts)


def parse_library(sources) -> Program:
    """Several files, each (its name, its source), as one program."""
    tokens = [tokenize(source, name) for name, source in sources]
    return Parser([*(t for of_file in tokens for t in of_file[:-1]), tokens[-1][-1]], library=True).program()
