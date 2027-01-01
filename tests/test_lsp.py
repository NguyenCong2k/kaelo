"""kaelo lsp: what an editor asks, and what it hears."""
import json
import re
import runpy
import subprocess
import sys
import tempfile
import unittest
import zipfile
from pathlib import Path

KAELO = Path(__file__).resolve().parents[1] / "kaelo.py"
RIGHT = """struct Sale { shop: str, money: int }
fn half(n: int) -> int require n >= 0 ensure result <= n { n / 2 }
fn main() {
  let sales = [Sale { shop: "Huế 🙂", money: 4 }]
  let first = sales[0].clone()
  print("🙂", first.money, half(8))
}
"""


class Edited(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(folder.cleanup)
        self.file = Path(folder.name).resolve() / "có dấu.klo"
        self.file.write_text("fn main() {}\n", encoding="utf-8")
        self.uri, self.count = self.file.as_uri(), 0
        self.server = subprocess.Popen([sys.executable, "-B", str(KAELO), "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.addCleanup(self.end)
        self.assertTrue(self.ask("initialize", capabilities={})["capabilities"]["hoverProvider"])

    def end(self):
        self.ask("shutdown")
        self.send({"method": "exit"})
        self.server.communicate(timeout=20)
        self.assertEqual(self.server.returncode, 0)

    def send(self, message):
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        self.server.stdin.write(b"Content-Length: %d\r\n\r\n%s" % (len(body), body))
        self.server.stdin.flush()

    def hear(self) -> dict:
        size = 0
        while (line := self.server.stdout.readline()).strip():
            size = int(line.split(b":")[1])
        return json.loads(self.server.stdout.read(size))

    def ask(self, method, **params):
        self.count += 1
        self.send({"id": self.count, "method": method, "params": params})
        while (heard := self.hear()).get("id") != self.count:
            pass
        self.assertIn("result", heard)
        return heard["result"]

    def marks(self, text, method="didChange") -> list:
        """What the editor shows for this text: (line, letter, how bad, the text)."""
        self.send({"method": "textDocument/" + method, "params": {"textDocument": {"uri": self.uri, "text": text}, "contentChanges": [{"text": text}]}})
        while (heard := self.hear()).get("method") != "textDocument/publishDiagnostics":
            pass
        self.assertEqual(heard["params"]["uri"], self.uri)
        return [(d["range"]["start"]["line"], d["range"]["start"]["character"], d["severity"], d["message"]) for d in heard["params"]["diagnostics"]]

    def at(self, text, word, nth=0) -> dict:
        """The middle of a word, as an editor counts."""
        place = -1
        for _ in range(nth + 1):
            place = text.index(word, place + 1)
        before = text[:place].split("\n")
        return {"textDocument": {"uri": self.uri}, "position": {"line": len(before) - 1, "character": len(before[-1].encode("utf-16-le")) // 2 + 1}}

    def test_marks_follow_the_text(self):
        self.assertEqual(self.marks("fn main() {}\n", "didOpen"), [])
        line, letter, bad, says = self.marks('fn main() {\n  print("🙂", x)\n}\n')[0]
        self.assertEqual((line, letter, bad), (1, 14, 1))
        self.assertIn("x", says)
        self.assertEqual(self.marks("fn main() { print(1 }\n")[0][2], 1)  # a text that cannot be read
        self.assertEqual(self.marks(""), [])  # and not what the file holds
        self.assertEqual([m[2] for m in self.marks(RIGHT)], [4])
        wrong = self.marks("fn f(n: int) -> int ensure result < 10 { if n > 10 { 10 } else { 1 } }\nfn main() { print(f(1)) }\n")
        self.assertEqual((wrong[0][0], wrong[0][2]), (0, 1))
        self.assertIn("wrong for f(", wrong[0][3])
        self.assertIn("has to be int", self.marks("fn main() {\n  let n: int = ???\n  print(n)\n}\n")[0][3])
        self.assertEqual(self.file.read_text(encoding="utf-8"), "fn main() {}\n")

    def test_require_from_main(self):
        text = "fn need(n: int) require n > 0 {}\nfn wrap(n: int) { need(n) }\nfn main() { wrap(0) }\n"
        wrong = self.marks(text, "didOpen")
        self.assertEqual([(line, level) for line, _, level, _ in wrong], [(1, 1)])
        self.assertIn("wrong for main()", wrong[0][3])
        self.assertFalse(any(m[2] == 1 for m in self.marks(text.replace("wrap(0)", "wrap(1)"))))

    def test_a_mistake_in_an_imported_file(self):
        other = self.file.with_name("shop.klo")
        other.write_text("pub fn price() -> int { true }\n", encoding="utf-8")
        self.send({"method": "textDocument/didOpen", "params": {"textDocument": {"uri": self.uri, "text": 'import "shop.klo" as shop\nfn main() { print(shop.price()) }\n'}}})
        heard = {m["params"]["uri"]: m["params"]["diagnostics"] for m in (self.hear(), self.hear())}
        self.assertEqual((len(heard[self.uri]), len(heard[other.as_uri()])), (0, 1))
        other.write_text("pub fn price() -> int { 3 }\n", encoding="utf-8")
        self.send({"method": "textDocument/didSave", "params": {"textDocument": {"uri": self.uri}}})
        heard = {m["params"]["uri"]: m["params"]["diagnostics"] for m in (self.hear(), self.hear())}
        self.assertEqual(heard, {self.uri: [], other.as_uri(): []})

    def test_questions(self):
        self.marks(RIGHT, "didOpen")

        def hover(word, nth=0):
            found = self.ask("textDocument/hover", **self.at(RIGHT, word, nth))
            return found and found["contents"]["value"].split("\n")[1:-1]
        self.assertEqual(hover("first", 1), ["first: Sale"])
        self.assertEqual(hover("sales", 0), ["sales: [Sale]"])
        self.assertEqual(hover("half", 1), ["fn half(n: int) -> int", "  require n >= 0", "  ensure result <= n"])
        self.assertEqual(hover("money", 2), ["money: int"])
        self.assertEqual(hover("Sale", 1), ["struct Sale { shop: str, money: int }"])
        self.assertIsNone(hover("{", 0))
        there = self.ask("textDocument/definition", **self.at(RIGHT, "first", 1))
        self.assertEqual((there["uri"], there["range"]["start"]["line"]), (self.uri, 4))
        self.assertEqual(self.ask("textDocument/definition", **self.at(RIGHT, "half", 1))["range"]["start"], {"line": 1, "character": 0})
        typing = RIGHT.replace("half(8)", "half(8), first.")
        self.marks(typing)
        there = self.at(typing, "first.", 1)
        there["position"]["character"] += 5
        self.assertEqual({x["label"] for x in self.ask("textDocument/completion", **there)}, {"shop", "money"})
        typing = RIGHT.replace("half(8)", "half(8), sales.")
        self.marks(typing)
        there = self.at(typing, "sales.")
        there["position"]["character"] += 5
        found = {x["label"]: x["detail"] for x in self.ask("textDocument/completion", **there)}
        self.assertEqual(found["index_of"], "fn index_of(item: T) -> usize?")
        self.assertIn("group_by", found)

    def test_completion_follows_nested_scopes(self):
        first = (
            "struct A { x: int }\n"
            "struct B { y: str }\n"
            "fn main() {\n"
            "  let item = A { x: 1 }\n"
            "  if true {\n"
            "    let item = B { y: \"a\" }\n"
            "    print(item.y)\n"
            "  }\n"
            "  let keep = item.x\n"
            "  print(keep)\n"
            "}\n"
        )
        sibling = (
            "struct A { x: int }\n"
            "struct B { y: str }\n"
            "fn main() {\n"
            "  let outer = A { x: 1 }\n"
            "  if true {\n"
            "    let outer = B { y: \"a\" }\n"
            "    print(outer.y)\n"
            "  }\n"
            "  if true {\n"
            "    print(outer.x)\n"
            "  }\n"
            "}\n"
        )

        def completion(valid, old, new, word):
            self.marks(valid, "didOpen")
            self.ask("textDocument/hover", **self.at(valid, word))
            start = valid.index(old)
            changed = valid.replace(old, new)
            self.marks(changed)
            end = start + new.index(".") + 1
            before = changed[:end]
            there = {"textDocument": {"uri": self.uri},
                     "position": {"line": before.count("\n"), "character": len(before.rsplit("\n", 1)[-1])}}
            return {x["label"] for x in self.ask("textDocument/completion", **there)}

        self.assertEqual(completion(first, "item.x", "item.", "item"), {"x"})
        self.assertEqual(completion(first, "print(item.y)", "print(item.)", "item"), {"y"})
        self.assertEqual(completion(sibling, "print(outer.x)", "print(outer.)", "outer"), {"x"})

    def test_odd_messages(self):
        """What makes no sense is passed over, or gets an error for an answer; the next question is answered as ever."""
        for raw in (b"Content-Length: abc\r\n\r\n", b"Content-Length: 200000\r\n\r\n" + b"[" * 200_000, b"Content-Length: 1\r\n\r\n{}", b"no header at all\r\n\r\n",
                    b"Content-Length: -5\r\n\r\n", b"Content-Length: 2\r\n\r\n[]", b"Content-Length: 3\r\n\r\n\xff\xfe\xfd"):
            self.server.stdin.write(raw)
            self.assertIsNone(self.ask("textDocument/hover", textDocument={"uri": self.uri}, position={"line": 0, "character": 0}))
        self.send({"id": "odd", "method": "textDocument/hover", "params": {"textDocument": {"uri": ["a"]}}})
        self.assertIn("TypeError", self.hear()["error"]["message"])
        self.send({"id": "half", "method": "\ud800"})
        self.assertEqual(self.hear()["error"]["code"], -32601)

    def test_a_message_too_large_is_skipped(self):
        """A message larger than any source file is read and thrown away, never kept in memory; the next one is answered."""
        sys.path.insert(0, str(KAELO.parent))
        from tools.lsp import LONGEST
        payload = b" " * (LONGEST + 1)
        self.server.stdin.write(b"Content-Length: %d\r\n\r\n" % len(payload))
        self.server.stdin.write(payload)
        self.server.stdin.flush()
        self.assertIsNone(self.ask("textDocument/hover", textDocument={"uri": self.uri}, position={"line": 0, "character": 0}))

    def test_the_extension(self):
        """It colours each word of the language, and what an editor installs holds all of its files."""
        sys.path.insert(0, str(KAELO.parent))
        from syntax.base import KEYWORDS
        folder = KAELO.parent / "editors" / "vscode"
        colours = (folder / "kaelo.tmLanguage.json").read_text(encoding="utf-8")
        self.assertEqual([w for w in KEYWORDS if not re.search(rf"[(|:]{w}[)|]", colours) and w != "self"], [])
        out = self.file.with_name("a.vsix")
        made = runpy.run_path(str(folder / "pack.py"))
        made["pack"](out)
        with zipfile.ZipFile(out) as packed:
            self.assertIsNone(packed.testzip())
            about = json.loads(packed.read("extension/package.json"))
            needs = about["main"], about["contributes"]["languages"][0]["configuration"], about["contributes"]["grammars"][0]["path"]
            self.assertLessEqual({"extension" + n[1:] for n in needs}, set(packed.namelist()))
            self.assertEqual(Path(packed.read("extension/compiler.txt").decode()), KAELO)

    def test_layout(self):
        self.marks("fn main() {\nprint( 1 )\n}\n", "didOpen")
        change = self.ask("textDocument/formatting", textDocument={"uri": self.uri}, options={})
        self.assertEqual(change[0]["newText"], "fn main() {\n  print(1)\n}\n")
        self.marks("fn main() { print(1 }\n")
        self.assertIsNone(self.ask("textDocument/formatting", textDocument={"uri": self.uri}, options={}))

    def test_loop_copy_warning_in_editor(self):
        """Whole copies inside loops show up directly as editor warnings with a Slice[T] hint, and broken main() requires as errors."""
        marks = self.marks("""fn keep(xs: [int]) -> [int] { xs }
fn work(xs: [int]) -> int {
  var n = 0
  for i in 0..3 {
    let c = keep(xs)
    n += c.len
  }
  n
}
fn main() { print(work([1, 2])) }
""", "didOpen")
        warns = [m for m in marks if m[2] == 2]
        self.assertEqual(len(warns), 1, marks)
        self.assertIn("inside a loop (depth 1)", warns[0][3])
        self.assertIn("Slice[int]", warns[0][3])
        broken = self.marks("fn need(x: int) -> int require x > 0 { x }\nfn main() { print(need(0)) }\n")
        errs = [m for m in broken if m[2] == 1]
        self.assertEqual(len(errs), 1, broken)
        self.assertIn("wrong for main()", errs[0][3])
        vac = self.marks("fn vac(x: int) -> int\n  require x > 0 and x < 0\n  ensure result == 999\n{ 0 }\n")
        vac_warns = [m for m in vac if m[2] == 2]
        self.assertEqual(len(vac_warns), 1, vac)
        self.assertIn("vacuously proven", vac_warns[0][3])


if __name__ == "__main__":
    unittest.main()
