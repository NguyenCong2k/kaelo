"""What every part of the parser needs: looking at tokens, making nodes, reporting errors."""
from __future__ import annotations


from core.tree import Call, IfStmt, Lit, Node, Var, children
from core.diagnostics import Diagnostic, ErrorCode, ParseError, Span
from .old_words import instead
from .lexer import Token


TALLEST = 500  # the most steps from a function down to the smallest part of it; every pass goes down that far


class ParserBase:
    MAX_DEPTH = 100  # of what stands inside each other: brackets, blocks, types

    def __init__(self, tokens: list[Token]):
        self.tokens = tokens
        self.i = 0
        self.next_id = 0
        self.depth = 0
        self.bare = None      # the last `a ?? b` that has no parentheses around it
        self.early_or = None  # an early-exit `?? return/continue/...` without parentheses
        self.in_head = False  # between `if`, `while`, `match`, `in` and `{`: there `name {` opens the body
        self.nested = 0       # inside ( ) or [ ], where a new line means nothing
        self.modules = set()  # names that stand for a file or a part of the library
        self.files = set()    # those of them that the program imports
        self.asked = {}       # name of an imported C header -> what the program uses of it: {name: Span}
        self.local = set()    # variables of the function being read
        self.self_type = None
        self.statement_starts: list[int] = []  # source offsets where statements begin (for formatter splitting)

    # ---- tokens ----
    def peek(self, k: int = 0) -> Token:
        at = self.i + k
        return self.tokens[at if at < len(self.tokens) else -1]

    def prev(self) -> Token:
        return self.tokens[self.i - 1]

    def at(self, *texts) -> bool:
        tok = self.peek()
        return tok.kind in ("IDENT", "SYM") and tok.text in texts

    def next_is(self, k: int, text: str) -> bool:
        tok = self.peek(k)
        return tok.kind in ("IDENT", "SYM") and tok.text == text

    def goes_on(self) -> bool:
        """Whether the token here can continue what stands before it: a new line begins something new."""
        return self.nested > 0 or self.peek().line == self.prev().line

    def accept(self, text: str) -> bool:
        if self.at(text):
            self.i += 1
            return True
        return False

    def value_name(self, what: str = "a variable") -> str:
        """A variable/parameter/loop name; UpperCamel names belong to types."""
        tok = self.peek()
        name = self.name(what)
        if name[:1].isupper() and not name.isupper():
            lower = name[0].lower() + name[1:]
            fix = f"write '{lower}'" if lower not in KEYWORDS else "choose a name that begins with a small letter, not a word of the language"
            self.fail(f"the name '{name}' begins like a type; a value's name begins with a small letter", tok, fix=fix)
        return name

    def char_value(self, tok: Token) -> int:
        value = ord(tok.text)
        if value > 255:
            self.fail(f"{tok.text!r} does not fit in one byte (u8)", tok, fix="use text in double quotes",
                      code=ErrorCode.E103_INVALID_LITERAL)
        return value

    def fail(self, message: str, tok: Token | None = None, fix: str | None = None, code=ErrorCode.E101_UNEXPECTED_TOKEN):
        tok = tok or self.peek()
        if tok.kind == "EOF" and code == ErrorCode.E101_UNEXPECTED_TOKEN:
            code = ErrorCode.E102_UNEXPECTED_EOF
        raise ParseError(Diagnostic(code, message, span=tok.span, suggested_fix=fix or instead(self, tok)))

    def expect(self, text: str) -> Token:
        tok = self.peek()
        if not self.at(text):
            self.fail(f"expected '{text}' before the end of the file" if tok.kind == "EOF" else f"expected '{text}', got '{tok.text}'")
        self.i += 1
        return tok

    def name(self, what: str) -> str:
        tok = self.peek()
        if tok.kind != "IDENT" or tok.text in KEYWORDS:
            self.fail(f"expected {what}, got '{tok.text}'" if tok.kind != "EOF" else f"expected {what} before the end of the file",
                      fix=f"'{tok.text}' is a word of the language: choose another name" if tok.text in KEYWORDS else None)
        self.i += 1
        return tok.text

    def of_c(self, parts, tok) -> bool:
        """Whether `parts` name something in a C header, which is noted: only such names are looked for there."""
        if len(parts) != 2 or parts[0] not in self.asked:
            return False
        self.asked[parts[0]].setdefault(parts[1], tok.span)
        return True

    def commas(self, close: str, item) -> list:
        """Items between commas up to `close`, which is read too; a comma may end the list."""
        out = []
        self.nested += 1
        while not self.at(close):
            out.append(item())
            if not self.accept(","):
                break
        self.nested -= 1
        self.expect(close)
        return out

    # ---- nodes ----
    def span_from(self, start: Token) -> Span:
        end = self.prev() if self.i else start
        return Span(start.span.file, start.span.line, start.span.col, max(0, end.end - start.pos))

    def node(self, cls, start: Token, /, **fields):
        self.next_id += 1
        return cls(span=self.span_from(start), node_id=self.next_id, **fields)

    def deeper(self, parse):
        """What `parse` reads, one step further inside. All that can stand in itself is read through this."""
        self.depth += 1
        self.no_deeper_than(self.depth)
        try:
            return parse()
        finally:
            self.depth -= 1

    def no_deeper_than(self, depth):
        if depth > self.MAX_DEPTH:
            self.fail(f"this stands more than {self.MAX_DEPTH} deep inside other parts", fix="give parts of it a name with 'let', or a function of their own",
                      code=ErrorCode.E104_INVALID_SYNTAX)

    def not_too_tall(self, tree):
        """`a + b + c` stands no deeper than `a`, but its tree grows with each operator, and so it does with each 'else if'."""
        rest = [(tree, 0)]
        while rest:
            at, steps = rest.pop()
            if isinstance(at, Node):
                steps += 1
                if steps > TALLEST:
                    raise ParseError(Diagnostic(ErrorCode.E104_INVALID_SYNTAX, f"more than {TALLEST} operators, calls or 'else if' follow each other here",
                                                span=at.span, suggested_fix="give parts of it a name with 'let'; a long list of cases is a 'match' or a Map"))
            rest += [(x, steps) for x in children(at) if isinstance(x, (Node, tuple))]

    def hidden(self, kind: str) -> str:
        """A name that no source text can contain by accident."""
        self.next_id += 1
        return f"__{kind}{self.next_id}"

    def fresh(self, tree, names=None):
        """A copy of a subtree that can stand in a second place; `names` maps variables to what replaces them."""
        if isinstance(tree, tuple):
            return tuple(self.fresh(x, names) for x in tree)
        if not isinstance(tree, Node):
            return tree
        if names and isinstance(tree, Var) and tree.name in names:
            return self.fresh(names[tree.name])
        fields = {k: self.fresh(v, names) for k, v in tree.__dict__.items() if k != "span"}
        if names and isinstance(tree, Call) and isinstance(names.get(tree.name), Var):
            fields["name"] = names[tree.name].name
        self.next_id += 1
        return type(tree)(**{**fields, "span": tree.span, "node_id": self.next_id})

    def var(self, start, name):
        return self.node(Var, start, name=name)

    def scope(self, start, stmts):
        """Statements in a block of their own."""
        return self.node(IfStmt, start, test=self.node(Lit, start, value=True), then_body=tuple(stmts), else_body=None)

    def with_head(self, on: bool, parse):
        """What `parse` reads, where a name before `{` is (not) the end of a head."""
        saved, self.in_head = self.in_head, on
        nested, self.nested = self.nested, 0 if on else self.nested
        try:
            return parse()
        finally:
            self.in_head, self.nested = saved, nested


KEYWORDS = frozenset("""
    and as break const continue defer else enum extern fail false fn for if import in implies interface let match mut not or
    parallel pub return self struct true var while None
""".split())
