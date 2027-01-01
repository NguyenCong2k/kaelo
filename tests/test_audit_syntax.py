"""Regression tests for the 19fda49 syntax/codegen audit (groups A2, B and supplemental C)."""
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from cases import check


def _run(src: str):
    import mir
    from test_mir_parity import _ast
    typed, errors = check(src)
    if errors:
        return errors, None, None
    return [], _ast(typed, "f", ()), mir.run(mir.lower_program(typed, "f"), "f")


class AuditSyntax(unittest.TestCase):
    def test_named_argument_evaluation_order_matches_source(self):
        bump = "fn bump(mut x: int) -> int { x += 1\n x }\n"
        cases = {
            "fn": "fn three(a:int,b:int,c:int)->int { a*100+b*10+c }\n"
                  "fn f() -> int { var x=0\n three(c: bump(mut x), b: bump(mut x), a: bump(mut x)) }\n",
            "method": "struct Obj { fn three(a:int,b:int,c:int)->int { a*100+b*10+c } }\n"
                      "fn f() -> int { var x=0\n let obj=Obj {}\n obj.three(c: bump(mut x), b: bump(mut x), a: bump(mut x)) }\n",
            "enum": "enum E { Triple { a:int,b:int,c:int } }\n"
                    "fn f() -> int { var x=0\n let p=Triple { c: bump(mut x), b: bump(mut x), a: bump(mut x) }\n"
                    " match p { Triple { a,b,c } => a*100+b*10+c } }\n",
            "struct": "struct P { a:int,b:int,c:int }\n"
                      "fn f() -> int { var x=0\n let p=P { c: bump(mut x), b: bump(mut x), a: bump(mut x) }\n p.a*100+p.b*10+p.c }\n",
        }
        expected = {"fn": 321, "method": 321, "enum": 321, "struct": 321}
        for name, body in cases.items():
            errors, ast, mir_value = _run(bump + body)
            self.assertEqual([], [d.message for d in errors], name)
            self.assertEqual(("ok", expected[name]), ast, name)
            self.assertEqual(expected[name], mir_value, name)
        two = "fn pair(a:int,b:int)->int { 10*a+b }\n" + bump + (
            "fn f() -> int { var x=0\n pair(b: bump(mut x), a: bump(mut x)) }\n")
        errors, ast, mir_value = _run(two)
        self.assertEqual([], [d.message for d in errors])
        self.assertEqual(("ok", 21), ast)
        self.assertEqual(21, mir_value)

    def test_named_argument_keeps_receiver_evaluation_order(self):
        source = (
            "struct P { x: int\n"
            "  fn read(a: int) -> int { self.x * 10 + a }\n"
            "}\n"
            "fn bump(mut p: P) -> int { p.x += 1\n p.x }\n"
            "fn f() -> int {\n"
            "  var p = P { x: 2 }\n"
            "  let plain = p.read(bump(mut p))\n"
            "  var q = P { x: 2 }\n"
            "  plain * 1000 + q.read(a: bump(mut q))\n"
            "}\n"
        )
        errors, ast, mir_value = _run(source)
        self.assertEqual([], [d.message for d in errors])
        self.assertEqual(("ok", 23 * 1000 + 23), ast)
        self.assertEqual(23 * 1000 + 23, mir_value)

    def test_named_arguments_keep_parameter_types_and_generic_mut(self):
        cases = {
            "typed_literals": (
                "fn take(x: i32, a: [int; 2]) -> int { x as int + a[0] * 10 + a[1] * 100 }\n"
                "fn f() -> int { take(x: 1 + 1, a: [2, 3]) }\n",
                322,
            ),
            "generic_named_mut": (
                "fn inc[T](mut x: int, v: T) -> int { x += 1\n x }\n"
                "fn f() -> int { var y = 1\n inc(v: 3, x: mut y) + y }\n",
                4,
            ),
        }
        for name, (source, expected) in cases.items():
            errors, ast, mir_value = _run(source)
            self.assertEqual([], [d.message for d in errors], name)
            self.assertEqual(("ok", expected), ast, name)
            self.assertEqual(expected, mir_value, name)

    def test_main_wrapper_has_unique_node_ids(self):
        from core.tree import walk
        from syntax.parser import parse_source
        source = "fn helper(x: int) -> int { x + 1 }\nfn main() -> int or str { helper(1) }\n"
        program = parse_source(source, "u.klo")
        ids = [n.node_id for n in walk(program)]
        self.assertEqual(len(ids), len(set(ids)))
        self.assertNotIn(0, ids)
        typed, errors = check(source)
        self.assertEqual([], [d.message for d in errors])
        self.assertIn("main", typed.functions)
        self.assertIn("__main", typed.functions)

    def test_mut_in_pattern_is_rejected_with_actionable_error(self):
        for src in ("fn f() -> int { match 5 { mut x => x } }\n",
                    "enum E { A(int) }\nfn f() -> int { match E.A(5) { E.A { mut x } => x } }\n",
                    "fn f() -> int { match (1, 2) { (mut x, y) => x + y } }\n"):
            errors, ast, mir_value = _run(src)
            self.assertIsNone(ast)
            self.assertIsNone(mir_value)
            self.assertTrue(errors)
            self.assertEqual("E101_UNEXPECTED_TOKEN", errors[0].code)
            self.assertIn("'mut' cannot be used in a pattern", errors[0].message)
            self.assertIn("let", errors[0].suggested_fix)
        typed, errors = check("fn f() -> int { var a = [1, 2]\n var s = 0\n for mut x in a { x += 1\n s += x }\n s }\n")
        self.assertEqual([], [d.message for d in errors])

    def test_closure_tuple_destructuring_scopes_and_duplicate_bindings(self):
        bodies = {
            "block_shadow": ("let v=[(2,3)]\nv.map(|(x,y)| { let x=8\n x+y }).sum()", 11),
            "inner_closure_shadow": ("let v=[(2,3)]\nv.map(|(x,y)| [8].map(|x| x+y).sum()).sum()", 11),
            "own_init": ("let v=[(2,3)]\nv.map(|(x,y)| { let x=x+1\n x+y }).sum()", 6),
            "renamed_inner": ("let s=[(2,3)]\ns.map(|(x,y)| [8].map(|z| z+y).sum()).sum()", 11),
            "plain_let_shadow": ("let v=[1]\nv.map(|x| { let x=8\n x }).sum()", 8),
            "plain_own_init": ("let v=[1]\nv.map(|x| { let x=x+1\n x }).sum()", 2),
            "nested_same": ("let v=[1]\nv.map(|x| [2].map(|x| x+1).sum()+x).sum()", 4),
            "tuple_match": ("let v=[(2,3)]\nv.map(|(x,y)| match (10,20) { (x,y) => x+y }).sum()", 30),
            "loop_shadow": ("let v=[(2,3)]\nv.map(|(x,y)| { var s=0\n for x in [10] { s += x }\n s+y }).sum()", 13),
        }
        for name, (body, expected) in bodies.items():
            src = "fn f() -> int {\n  " + body.replace("\n", "\n  ") + "\n}\n"
            errors, ast, mir_value = _run(src)
            self.assertEqual([], [d.message for d in errors], name)
            self.assertEqual(("ok", expected), ast, name)
            self.assertEqual(expected, mir_value, name)
        for dup in ("|x,x| x", "|(x,x)| x"):
            src = f"fn f() -> int {{\n  let v=[(2,3)]\n  v.map({dup}).sum()\n}}\n"
            errors, _, _ = _run(src)
            self.assertTrue(errors, dup)
            self.assertEqual("E217_DUPLICATE_DEFINITION", str(errors[0].code), dup)
        src = "fn f() -> int {\n  match (2,3) { (x,x) => x }\n}\n"
        errors, _, _ = _run(src)
        self.assertEqual("E217_DUPLICATE_DEFINITION", str(errors[0].code))
        for ok in ("v.map(|(_,_)| 1).sum()", "let g = |_,_| 1\n  g(2, 3)"):
            src = f"fn f() -> int {{\n  let v=[(2,3)]\n  {ok}\n}}\n"
            errors, ast, _ = _run(src)
            self.assertEqual([], [d.message for d in errors], ok)

    def test_local_scope_restores_after_blocks_closures_and_loops(self):
        values = {
            "block_module": ("if true { let math = 1 }\nmath.PI as int", 3),
            "closure_param": ("let v=[1]\nv.map(|math| math).sum() + (math.PI as int)", 4),
            "for_var": ("let xs=[1,2]\nfor math in xs { let a=math }\nmath.PI as int", 3),
            "for_iterable": ("var n=0\nfor math in [math.PI as int] { n += math }\nn", 3),
            "if_let_value": ("let xs=[3]\nvar n=0\nif let math = xs.first() { n += math }\nn", 3),
            "let_else": ("let xs=[1]\nlet math = xs.first() else { return math.PI as int }\nmath", 1),
            "match_scrutinee": ("let v = math.PI as int\nmatch v { math => math }", 3),
        }
        for name, (body, expected) in values.items():
            src = "fn f() -> int {\n  " + body.replace("\n", "\n  ") + "\n}\n"
            errors, ast, mir_value = _run(src)
            self.assertEqual([], [d.message for d in errors], name)
            self.assertEqual(("ok", expected), ast, name)
            self.assertEqual(expected, mir_value, name)
        src = ("fn g() -> int { let math = 1\n math }\n"
               "const K: int = math.PI as int\n"
               "fn f() -> int { K }\n")
        typed, errors = check(src)
        self.assertEqual([], [d.message for d in errors])

    def test_minus_ambiguity_negative_literals_and_question_question(self):
        bad = {
            "let_dash": "let width = 1200\nlet side=18\nlet inside=width\n  -side\ninside",
            "let_dash_space": "let width = 1200\nlet side=18\nlet inside=width\n  - side\ninside",
            "return_dash": "let x=1\nreturn x\n-1",
            "return_dash_space": "let x=1\nreturn x\n- 1",
            "unary_q": "let x: int? = None\nlet y = -x ?? 7\ny",
            "unary_q_default": "let x: int? = None\nlet y = -x ?? -7\ny",
            "tilde_q": "let x: int? = None\nlet y = ~x ?? 0\ny",
            "not_q": "let b: bool? = None\nlet y = not b ?? false\ny",
            "unary_q_return": "let x: int? = None\n- x ?? return 0\n0",
        }
        for name, body in bad.items():
            src = "fn f() -> int {\n  " + body.replace("\n", "\n  ") + "\n}\n"
            errors, _, _ = _run(src)
            self.assertTrue(errors, name)
            if "q" in name:
                self.assertIn("??", errors[0].message, name)
                if name == "unary_q":
                    self.assertIn("-(x ?? y)", errors[0].suggested_fix, name)
                    self.assertIn("x ?? -y", errors[0].suggested_fix, name)
        good = {
            "paren_q": ("let x: int? = None\n-(x ?? 7)", -7),
            "paren_q_cont": ("let x: int? = None\nlet y = -(x ?? 7)\ny", -7),
            "default_neg": ("let x: int? = None\nx ?? -7", -7),
            "binary_cont": ("let width=1200\nlet side=18\nlet inside=(width\n  -side)\ninside", 1182),
            "minus_end_line": ("let width=1200\nlet side=18\nlet inside=width -\n  side\ninside", 1182),
        }
        for name, (body, expected) in good.items():
            src = "fn f() -> int {\n  " + body.replace("\n", "\n  ") + "\n}\n"
            errors, ast, mir_value = _run(src)
            self.assertEqual([], [d.message for d in errors], name)
            self.assertEqual(("ok", expected), ast, name)
            self.assertEqual(expected, mir_value, name)
        src = ("fn f() -> int {\n  let v = [[1, 2, 3], [4, 5]]\n"
               "  let row = v\n    [0]\n  row.len as int\n}\n")
        typed, errors = check(src)
        self.assertTrue(errors)
        self.assertIn("v[0]", errors[0].suggested_fix)

    def test_patterns_attributes_slices_and_single_tuples(self):
        pattern_bad = ("match 65 { -'A' => 1, _ => 0 }", "match 8364 { '\u20ac' => 1, _ => 0 }")
        for body in pattern_bad:
            errors, _, _ = _run("fn f() -> int {\n  " + body + "\n}\n")
            self.assertTrue(errors, body)
        for body, expected in (("match 65 { 'A' => 1, _ => 0 }", 1),
                               ("match -65 { -65 => 1, _ => 0 }", 1),
                               ("match -1 { 0 => 1\n -1 => 2\n _ => 3 }", 2)):
            src = "fn f() -> int {\n  " + body.replace("\n", "\n  ") + "\n}\n"
            errors, ast, mir_value = _run(src)
            self.assertEqual([], [d.message for d in errors], body)
            self.assertEqual(("ok", expected), ast)
            self.assertEqual(expected, mir_value)
        for decl in ("@nonsense const SIZE = 3", "@test const SIZE = 3", "@nonsense enum E { A, B }",
                     "@test enum E { A, B }", "@gpu enum E { A }", "@nonsense interface Cost { fn price() -> int }"):
            src = decl + "\nfn f() -> int { 1 }\n"
            errors, _, _ = _run(src)
            self.assertTrue(errors, decl)
            self.assertTrue(str(errors[0].code).startswith("E"), decl)
        for body in ("let v=[2,4,8]\nv[1..=].sum()", "let v=[2,4,8]\nv[..=].sum()"):
            errors, _, _ = _run("fn f() -> int {\n  " + body.replace("\n", "\n  ") + "\n}\n")
            self.assertTrue(errors, body)
            self.assertIn("..=", errors[0].message)
        errors, ast, mir_value = _run("fn f() -> int {\n  let v=[2,4,8]\n  v[1..=2].sum()\n}\n")
        self.assertEqual([], [d.message for d in errors])
        self.assertEqual(("ok", 12), ast)
        self.assertEqual(12, mir_value)
        for src in ("fn f() -> int {\n  let x: (int,) = 18\n  x\n}\n",
                    "fn f() -> int {\n  let p = (18,)\n  p.0\n}\n",
                    "fn f() -> int {\n  match 18 { (x,) => x }\n}\n"):
            errors, _, _ = _run(src)
            self.assertTrue(errors, src)
            self.assertIn("tuple", errors[0].message.lower())
        errors, ast, _ = _run("fn f() -> int {\n  let x: (int) = 18\n  let p = (1, 2)\n  x + p.0\n}\n")
        self.assertEqual([], [d.message for d in errors])
        self.assertEqual(("ok", 19), ast)

    def test_type_display_roundtrip_and_format_stability(self):
        from syntax.lexer import tokenize
        from syntax.parser import Parser
        from syntax.types import shown
        from tools.fmt import formatted
        types = ["(fn(int) -> int)?", "(fn(int) -> int) or str", "(int?)?",
                 "(int or str) or int", "(int or str)?", "int?", "int or str", "fn(int) -> int?"]
        for text in types:
            parsed = Parser(tokenize(text, "x.klo")).type()
            out = shown(parsed)
            self.assertEqual(parsed, Parser(tokenize(out, "x.klo")).type(), (text, out))
        src = "fn f() -> int {\n  let x: int? ? = None\n  1\n}\n"
        once = formatted(src, "x.klo")
        self.assertEqual(once, formatted(once, "x.klo"))
        self.assertEqual(src, once)

    def test_formatter_comments_continuations_and_splits(self):
        from tools.fmt import formatted, same
        src = ("fn f() -> int {\n  let x=1\n  if x > 0 and\n  # keep this comment\n  x < 3 {\n"
               "  x\n  } else {\n  0\n  }\n}\n")
        out = formatted(src, "x.klo")
        self.assertEqual(out, formatted(out, "x.klo"))
        self.assertTrue(same(src, out, "x.klo"))
        lines = out.splitlines()
        self.assertIn("    # keep this comment", lines)
        self.assertIn("  } else {", lines)
        req = formatted("fn f(x: int) -> int\n  require x > 0\n  require x < 10 and\n  x != 5\n{\n  x\n}\n", "x.klo")
        self.assertIn("    x != 5", req.splitlines())
        split = formatted("fn f() -> int {\n  let a=1 let b=2 a+b\n}\n", "x.klo")
        self.assertEqual(split, "fn f() -> int {\n  let a = 1\n  let b = 2\n  a + b\n}\n")
        self.assertEqual(split, formatted(split, "x.klo"))
        inline = "fn f() -> int {\n  if 1 > 0 { return 1 } else { return 2 }\n}\n"
        self.assertEqual(inline, formatted(inline, "x.klo"))
        src = "fn f(x: int) -> int {\n  let x\n  = 2\n  x\n}\n"
        errors, _, _ = _run(src)
        self.assertTrue(errors)
        self.assertIn("same line", errors[0].message)

    def test_contextual_names_binding_names_and_combining_marks(self):
        ok = {
            "lock_var": "fn f() -> int {\n  let lock = 4\n  lock\n}",
            "unsafe_var": "fn f() -> int {\n  let unsafe = 4\n  unsafe\n}",
            "lock_call": "fn f() -> int {\n  let lock = |x: int| x + 1\n  lock(2)\n}",
            "unsafe_call": "fn f() -> int {\n  let unsafe = |x: int| x + 1\n  unsafe(2)\n}",
            "lock_stmt": "fn f() -> int {\n  let m = Mutex.new(1)\n  lock s = m { return s }\n}",
            "all_caps": "fn f(DIRS: [int; 2]) -> int {\n  DIRS[0]\n}",
            "vietnamese_nfc": "fn f() -> int {\n  let chiều_rộng = 1200\n  chiều_rộng - 36\n}",
        }
        for name, src in ok.items():
            if name == "all_caps":
                _typed, errors = check(src)
            else:
                errors, ast, value = _run(src)
                self.assertEqual([], [d.message for d in errors], name)
                expected = 1164 if name == "vietnamese_nfc" else 3 if name.endswith("_call") else None
                if expected is not None:
                    self.assertEqual(("ok", expected), ast, name)
                    self.assertEqual(expected, value, name)
            self.assertEqual([], [d.message for d in errors], name)
        for src, code, words in (
            ("fn f() -> int {\n  let implies = 4\n  implies\n}", "E101", "word of the language"),
            ("fn f() -> int {\n  let Price = [2, 3]\n  Price[0]\n}", "E101", "write 'price'"),
            ("fn f() -> int {\n  let Self = 2\n  Self\n}", "E101", "word of the language"),
            ("fn f() -> int {\n  let e\u0301 = 10\n  e\u0301\n}", "E101", "combining accent"),
            ("fn f() -> int {\n  lock(2)\n}", "E101", "a lock needs no parentheses"),
            ("fn f() -> int {\n  unsafe 2\n}", "E101", "begins a block"),
        ):
            errors, _, _ = _run(src)
            self.assertTrue(errors, src)
            self.assertTrue(str(errors[0].code).startswith(code), str(errors[0].code))
            self.assertIn(words, (errors[0].message or "") + " " + (errors[0].suggested_fix or ""), src)

    def test_lsp_completion_uses_inner_scope(self):
        from tools.lsp import Server, Text, FIELD
        from tools.front import Front
        source = (
            "struct Panel { width: int }\n"
            "struct Cabinet { height: int }\n"
            "fn main() {\n"
            "  let item = Panel { width: 1200 }\n"
            "  if true {\n"
            "    let item = Cabinet { height: 1800 }\n"
            "    print(item.height)\n"
            "  }\n"
            "  print(item.width)\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "scope.klo"
            path.write_text(source, encoding="utf-8", newline="\n")
            text = Text(path.as_uri(), source)
            server = Server(lambda _message: None)
            server.open[text.uri] = text
            server.known[text.uri] = (source, Front(str(path)).read().typed)
            def labels(line, word_column):
                result = server.completion(text, {"line": line - 1, "character": word_column})
                return {x["label"]: x["kind"] for x in result}
            inner_col = source.splitlines()[6].index(".", len("    print(item")) + 1
            outer_col = source.splitlines()[8].index(".", len("  print(item")) + 1
            inner = labels(7, inner_col)
            outer = labels(9, outer_col)
            self.assertIn("height", inner)
            self.assertNotIn("width", inner)
            self.assertIn("width", outer)
            self.assertNotIn("height", outer)
            self.assertEqual(FIELD, inner["height"])


if __name__ == "__main__":
    unittest.main()
