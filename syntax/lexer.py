"""Source text -> tokens. Nothing here knows the grammar."""
from __future__ import annotations

import re
import unicodedata
from bisect import bisect_right
from dataclasses import dataclass

from core.diagnostics import Diagnostic, ErrorCode, ParseError, Span

SYMBOLS = (  # longest first
    "???", "..=", "+%=", "-%=", "*%=", "<<=", ">>=",
    "->", "==", "!=", "<=", ">=", "..", "=>", "+=", "-=", "*=", "/=", "&=", "|=", "^=", "%=", "<<", ">>", "+%", "-%", "*%", "??",
    *"+-*/%(){},.:=<>[]&|^~@?!;",
)
ESCAPES = {"n": "\n", "r": "\r", "t": "\t", "0": "\0", "'": "'", '"': '"', "\\": "\\"}
CHAR_HINTS = {"$": "write f\"...{value}...\" to put a value into text",
              "`": "text goes in double quotes", "'": "text goes in double quotes; single quotes hold one character"}
# What turns the direction of text around, what has no width, and four letters that look like nothing. The joiners U+200C and
# U+200D stay: Persian and emoji are written with them, and no name can hold one.
HIDDEN = re.compile("[\u061c\u200b\u200e\u200f\u202a-\u202e\u2060-\u2064\u2066-\u2069\ufeff\u115f\u1160\u3164\uffa0]")
SYMBOL = re.compile("|".join(map(re.escape, SYMBOLS)))
SPACE = re.compile(r"[ \t\r\n]+")
WORD = re.compile(r"[^\W\d]\w*")
HEX_LITERAL = re.compile(r"0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*")
BIN_LITERAL = re.compile(r"0[bB][01](?:_?[01])*")
DECIMAL_LITERAL = re.compile(r"\d(?:_?\d)*(?:\.(?!\.)\d(?:_?\d)*)?(?:[eE][+-]?\d(?:_?\d)*)?")
RADIX_CANDIDATE = re.compile(r"0[xX][0-9A-Za-z_]*|0[bB][0-9A-Za-z_]*")
TUPLE_INDEX = re.compile(r"\d+")


@dataclass(slots=True, eq=False)
class Token:
    kind: str       # IDENT, NUMBER, STRING, CHAR, SYM, EOF
    text: str
    pos: int
    span: Span

    @property
    def line(self) -> int:
        return self.span.line

    @property
    def end(self) -> int:
        return self.pos + self.span.length


def tokenize(source: str, filename: str = "<input>") -> list[Token]:
    source = source.removeprefix("\ufeff")
    lexer = _Lexer(source, filename)
    hidden = HIDDEN.search(source)
    if hidden:  # CVE-2021-42574: what a reader sees is not what is compiled
        lexer.i = hidden.start()
        lexer.fail(f"the invisible character U+{ord(hidden[0]):04X} can make code look different from what it does",
                   code=ErrorCode.E101_UNEXPECTED_TOKEN, fix="delete it, or write chr(...) where a text really needs it")
    out = lexer.tokens()
    out.append(Token("EOF", "", len(source), lexer.span(len(source), 0)))
    return out


def pieces(source: str) -> list[tuple[int, int]]:
    """Where each word, number, text, sign and comment stands, as it is written; for tools/fmt.py."""
    lexer = _Lexer(source, "<input>")
    lexer.tokens()
    return lexer.pieces


class _Lexer:
    def __init__(self, source: str, filename: str):
        self.source, self.filename = source, filename
        self.i = 1 if source.startswith("\ufeff") else 0
        self.pieces = []
        self.stop, self.brace = len(source), None  # inside {...} of an f-string: where it ends at the latest, and where it began
        self.lines = [0, *(m.end() for m in re.finditer("\n", source))]

    def span(self, pos, length) -> Span:
        line = bisect_right(self.lines, pos)
        return Span(self.filename, line, pos - self.lines[line - 1] + 1, length)

    def fail(self, message, pos=None, code=ErrorCode.E103_INVALID_LITERAL, fix=None):
        raise ParseError(Diagnostic(code, message, span=self.span(self.i if pos is None else pos, 1), suggested_fix=fix))

    def tokens(self) -> list[Token]:
        """The tokens from here to the end, or inside an f-string to the brace that closes the code."""
        out, src, depth = [], self.source, 0

        def add(kind, text, start):
            out.append(Token(kind, text, start, self.span(start, self.i - start)))
        while self.i < self.stop:
            start, ch = self.i, src[self.i]
            if ch in " \t\r\n":
                self.i = min(SPACE.match(src, start).end(), self.stop)
            elif ch == "#":
                end = src.find("\n", start)
                self.i = self.stop if end < 0 else min(end, self.stop)
            elif src.startswith("//", start):
                self.fail("a comment starts with '#', not '//'", start,
                          fix="write '#' for a comment; '/' between two whole numbers already gives a whole number")
            elif src.startswith("/*", start):
                self.fail("a comment starts with '#' and ends with the line", fix="write '#' in front of every line of it")
            elif src.startswith(('"""', 'f"""'), start):
                self.several_lines(out, start, ch == "f")
            elif src.startswith('f"', start):
                self.i += 2
                self.format_string(out, start)
            elif ch == '"':
                self.i += 1
                text = self.text(start, '"')
                self.i += 1
                add("STRING", text, start)
            elif ch == "'":
                self.i += 1
                text = self.text(start, "'\n")
                if len(text) != 1 or src[self.i] != "'":
                    self.fail("single quotes hold one character", start, fix=CHAR_HINTS["'"])
                self.i += 1
                add("CHAR", text, start)
            elif found := WORD.match(src, start):
                self.i = found.end()
                add("IDENT", found[0], start)
            elif ch.isdigit():
                # After '.', digits are the place in a tuple: t.0.1 is not the number 0.1.
                after_dot = out and out[-1].text == "." and out[-1].kind == "SYM"
                if after_dot:
                    self.i = TUPLE_INDEX.match(src, start).end()
                    add("NUMBER", src[start:self.i], start)
                else:
                    radix = RADIX_CANDIDATE.match(src, start)
                    if radix is not None:
                        text = radix.group(0)
                        self.i = radix.end()
                        good = HEX_LITERAL if text[1] in "xX" else BIN_LITERAL
                        if len(text) == 2:
                            # ``0x``/``0b`` are also format specs (`{n:0x}`); read the zero here and let the format parser see the letter.
                            self.i = start + 1
                            add("NUMBER", "0", start)
                        else:
                            if not good.fullmatch(text):
                                kind = "hexadecimal" if text[1] in "xX" else "binary"
                                self.i = start
                                self.fail(f"'{text}' is not a valid {kind} literal", start,
                                          fix=("write digits after 0x, with at most one '_' between two digits" if kind == "hexadecimal"
                                               else "write 0 or 1 after 0b, with at most one '_' between two digits"))
                            add("NUMBER", text, start)
                    else:
                        found = DECIMAL_LITERAL.match(src, start)
                        if found is None:
                            self.i = start
                            self.fail(f"unexpected character {ch!r}", code=ErrorCode.E103_INVALID_LITERAL)
                        self.i = found.end()
                        add("NUMBER", src[start:self.i], start)
            else:
                symbol = (found := SYMBOL.match(src, start)) and found[0]
                if symbol is None:
                    if unicodedata.combining(ch):
                        self.fail("a combining accent is written separately from its letter", code=ErrorCode.E101_UNEXPECTED_TOKEN,
                                  fix="write the letter and accent as one character (for example 'é'), or use plain ASCII letters")
                    self.fail(f"unexpected character {ch!r}", code=ErrorCode.E101_UNEXPECTED_TOKEN, fix=CHAR_HINTS.get(ch))
                depth += (symbol == "{") - (symbol == "}")
                if depth < 0 and self.brace is not None:
                    return out
                self.i += len(symbol)
                add("SYM", symbol, start)
            if self.brace is None and not ch.isspace():
                self.pieces.append((start, self.i))
        if self.brace is not None:
            self.never_closed(self.brace)
        return out

    # ---- text ----
    def several_lines(self, out, start, formatted):
        """A text in three quotes. How far its last line is indented is no part of any line, so its end is looked for first."""
        self.i += 3 + formatted
        if self.source.startswith(("\n", "\r\n"), self.i):
            self.i += 1 + (self.source[self.i] == "\r")

        def read(margin):
            if formatted:
                found = []
                self.format_string(found, start, margin)
                return found
            self.skip_margin(margin)
            text = self.text(start, '"', margin)
            self.i += 3
            return [Token("STRING", text, start, self.span(start, max(1, self.i - start)))]
        begin, found = self.i, read(0)
        last = self.source[self.source.rfind("\n", 0, self.i - 3) + 1:self.i - 3]
        if last and not last.strip():
            self.i = begin
            found = read(len(last))
        out += found

    def skip_margin(self, margin):
        while margin > 0 and self.source[self.i:self.i + 1] in (" ", "\t"):
            self.i += 1
            margin -= 1

    def text(self, start, stop: str, margin=None) -> str:
        """Characters up to one of `stop`, with escapes and doubled braces resolved. With a `margin` this is a text of
        several lines: it ends at three quotes, and that many blanks in front of each line are not part of it."""
        src, chars = self.source, []
        while self.i < self.stop:
            c = src[self.i]
            if margin is not None:
                if c == '"' and (not src.startswith('"""', self.i) or src.startswith('""""', self.i)):  # the last three close it
                    chars.append(c)
                    self.i += 1
                    continue
                if c in "\r\n":
                    self.i += 1 + src.startswith("\r\n", self.i)
                    self.skip_margin(margin)
                    if not src.startswith('"""', self.i):  # the last line only closes the text
                        chars.append("\n")
                    continue
            if c == "\\" and self.i + 1 < len(src):
                if src[self.i + 1] not in ESCAPES:
                    self.fail(f"'\\{src[self.i + 1]}' means nothing in a text", fix="write '\\\\' for a backslash, or chr(0x...) for a character by its number")
                chars.append(ESCAPES[src[self.i + 1]])
                self.i += 2
            elif "{" in stop and c in "{}" and src[self.i + 1:self.i + 2] == c:
                chars.append(c)
                self.i += 2
            elif c in stop:
                return "".join(chars)
            else:
                chars.append(c)
                self.i += 1
        self.never_closed(start)

    def format_string(self, out, start, margin=None):
        """f"a{x}b" becomes the tokens  f" "a" { x } "b" f"  for the parser."""
        def add(kind, text, at):
            out.append(Token(kind, text, at, self.span(at, max(1, self.i - at))))
        add("SYM", 'f"', start)
        self.skip_margin(margin or 0)
        while True:
            at = self.i
            text = self.text(start, '"{}', margin)
            if text:
                add("STRING", text, at)
            at, here = self.i, self.source[self.i]
            if here == "}":
                self.fail("unmatched '}' in f-string", fix="write '}}' for a plain brace")
            self.i += 3 if here == '"' and margin is not None else 1
            if here == '"':
                return add("SYM", 'f"', at)
            add("SYM", "{", at)
            out += self.in_braces(at, margin is not None)
            self.i += 1
            add("SYM", "}", self.i - 1)

    def in_braces(self, start, lines) -> list[Token]:
        """The code of `{...}` up to its closing brace. Without `lines` it has to end on this line."""
        outside, self.brace = (self.stop, self.brace), start
        if not lines:
            end = self.source.find("\n", start)
            self.stop = min(self.stop, end) if end >= 0 else self.stop
        found = self.tokens()
        self.stop, self.brace = outside
        return found

    def never_closed(self, start):
        if self.brace is not None:
            self.fail("missing '}' in f-string", self.brace, fix="write '{{' for a plain brace")
        self.fail("this text is never closed", start, fix="close it with '\"', or use \"\"\" for text of several lines")
