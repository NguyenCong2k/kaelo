"""Whatever the text, the compiler answers with an error and never breaks down."""
from __future__ import annotations

import random
import re
import unittest
from pathlib import Path

from cases import check
from codegen import generate
from core.diagnostics import ParseError
from syntax.parser import parse_source

HERE = Path(__file__).resolve().parent
PIECES = re.compile(r'"(?:[^"\\\n]|\\.)*"|\w+|\s+|[^\w\s]')
WORDS = ("fn", "{", "}", "(", ")", "[", "]", ",", ":", "->", "or", "?", "??", "=", "==", ".", "..", "|", "let", "var", "mut", "if", "else", "match", "=>",
         "for", "in", "while", "return", "fail", "struct", "enum", "None", "self", "0", "-1", "1.5", '"x"', "int", "str", "f\"{", "@", "parallel", "lock",
         "unsafe", "as", "!", "&", "*", "\n", "é", "0x", "'", "import", "extern", "interface", "require", "ensure", "defer", "break")
KEPT = ("pub", "require", "ensure", "uses", "const", "and", "or", "not")
VALUES = ("0", "-1", "None", '"x"', "[]", "{}", "(1, 2)", "self", "int", "str", "1.5", "true", "|x| x", "int?", "[int]", "x", "[1]")
PARTS = 4
WHOLE = ("", " \n\t ", "fn", "fn f[", "fn f[T:](x: T) {}", "struct A { x: A }", "struct A { b: B }\nstruct B { a: A }", "enum E {}", "interface A { fn }",
         "fn f() { " + "(" * 400 + "1" + ")" * 400 + " }", "fn f() { " + "[" * 400 + "]" * 400 + " }", "fn f() -> int { " + "-" * 400 + "1 }",
         "fn f() { " + "if true { " * 300 + "}" * 300 + " }", "fn f() -> int { 1" + " + 1" * 3000 + " }", "fn f[T](x: T) { f[[T]]([x]) }\nfn g() { f(1) }",
         "fn f() { f(f) }", "fn f() { let x = x }", "const A = B\nconst B = A\nfn f() { print(A) }", "fn f(x: Map[[int], int]) {}", "fn f() { a.b.c.d() }")


def change_signs(rng, some):
    at, how = rng.randrange(len(some)), rng.randrange(5)
    if how == 0:
        some[at] = " "
    elif how == 1:
        some[at] = rng.choice(WORDS)
    elif how == 2:
        some.insert(at, f" {rng.choice(WORDS)} ")
    elif how == 3:
        some[at], some[at - 1] = some[at - 1], some[at]
    else:
        some[at:at + rng.randrange(40)] = [" "]


def change_names(rng, some):
    """Most of what comes out can be read, so that it is the types that are wrong."""
    names = [i for i, p in enumerate(some) if (p[0].isalnum() or p[0] in '"_') and p not in WORDS + KEPT]
    some[rng.choice(names)] = some[rng.choice(names)] if rng.random() < 0.7 else rng.choice(VALUES)


class BrokenText(unittest.TestCase):
    def answers(self, text: str):
        typed, errors = check(text)
        if not errors:
            from core.config import BuildConfig
            ir, errors, _ = generate(typed, BuildConfig(target="win64", profile="debug", clang_flags=()))
            self.assertTrue(ir and not errors, errors)
        for e in errors:
            self.assertRegex(e.code, r"^E[1-4]\d\d_")
            self.assertTrue(e.message)

    def test_whole(self):
        for text in WHOLE:
            with self.subTest(text[:50]):
                self.answers(text)

    def test_very_deep(self):
        """Whatever can stand in itself ends at the same depth, and says so."""
        for many in (101, 5000):
            for text in ("fn main() { match 1 { " + "(" * many + "x" + ")" * many + " => {} } }", "fn main() { match 1 { " + "fail " * many + "x => {} } }",
                         "fn main() { let x: int" + " ?" * many + " = None }",
                         "fn main() { let x: " + "[" * many + "int" + "]" * many + " = [] }", "fn main() { let x = " + "(" * many + "1" + ")" * many + " }"):
                with self.assertRaises(ParseError, msg=text[:60]) as stopped:
                    parse_source(text)
                self.assertIn("deep inside other parts", str(stopped.exception.diagnostic.message), text[:60])

    def broken(self, part: int, change, times: int):
        """Every program with random changes: an error, or machine code."""
        files = sorted((HERE / "programs").glob("*.klo")) + sorted((HERE / "samples").glob("*.klo"))
        rng = random.Random(part)
        for path in files[part::PARTS]:
            pieces = PIECES.findall(path.read_text(encoding="utf-8")[:12000])
            for _ in range(times):
                some = list(pieces)
                for _ in range(rng.choice((1, 1, 1, 2, 5))):
                    change(rng, some)
                text = "".join(some)
                try:
                    self.answers(text)
                except Exception as e:
                    raise AssertionError(f"{type(e).__name__}: {e}\n--- {path.name} ---\n{text}") from e

    def test_signs_1(self): self.broken(0, change_signs, 10)

    def test_signs_2(self): self.broken(1, change_signs, 10)

    def test_names_1(self): self.broken(0, change_names, 20)

    def test_names_2(self): self.broken(1, change_names, 20)

    def test_names_3(self): self.broken(2, change_names, 20)

    def test_names_4(self): self.broken(3, change_names, 20)


if __name__ == "__main__":
    unittest.main()
