"""kaelo mcp: what a program that writes code asks, and what it hears."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

KAELO = Path(__file__).resolve().parents[1] / "kaelo.py"


class Asked(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(folder.cleanup)
        self.file = Path(folder.name) / "a.klo"
        self.server = subprocess.Popen([sys.executable, "-B", str(KAELO), "mcp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=folder.name)
        self.addCleanup(self.end)

    def end(self):
        self.server.communicate(timeout=20)  # it closes the input
        self.assertEqual(self.server.returncode, 0)

    def send(self, line: str):
        self.server.stdin.write(line.encode() + b"\n")
        self.server.stdin.flush()

    def ask(self, method, **params) -> dict:
        self.send(json.dumps({"jsonrpc": "2.0", "id": method, "method": method, "params": params}))
        heard = json.loads(self.server.stdout.readline())
        self.assertEqual((heard["jsonrpc"], heard["id"]), ("2.0", method))
        return heard

    def tool(self, tool, /, ok=True, **given) -> str:
        result = self.ask("tools/call", name=tool, arguments=given)["result"]
        text = result["content"][0]["text"]
        self.assertEqual(result["isError"], not ok, text)
        return text

    def test_the_protocol(self):
        self.assertEqual(self.ask("initialize", protocolVersion="2025-06-18", capabilities={}, clientInfo={})["result"]["protocolVersion"], "2025-06-18")
        self.assertEqual(self.ask("initialize", protocolVersion="2999-01-01")["result"]["protocolVersion"], "2025-11-25")
        self.send('{"jsonrpc": "2.0", "method": "notifications/initialized"}')  # no answer: the next one is that of ping
        self.assertEqual(self.ask("ping")["result"], {})
        self.assertEqual(self.ask("server/discover")["error"]["code"], -32601)
        self.assertEqual(self.ask("tools/call", name="fly")["error"]["code"], -32602)
        for line, code in (("{", -32700), ("[]", -32600), ('{"id": 1}', -32600), ("[" * 200_000, -32700), ('{"id": 1, "method": "\\ud800"}', -32601),
                           ('{"id": 1, "method": "tools/call", "params": {"name": ["check"]}}', -32602)):
            self.send(line)
            self.assertEqual(json.loads(self.server.stdout.readline())["error"]["code"], code, line[:80])
        for tool in self.ask("tools/list")["result"]["tools"]:
            self.assertEqual(tool["inputSchema"]["type"], "object")
            self.assertLessEqual(set(tool["inputSchema"]["required"]), tool["inputSchema"]["properties"].keys())

    def test_writing_a_program(self):
        path = str(self.file)
        self.assertIn("- JSON", self.tool("guide"))
        self.assertIn("json.read", self.tool("guide", topic="json"))
        self.assertIn("topics:", self.tool("guide", ok=False, topic="no such thing"))
        self.file.write_text("fn add(a: int, b: int) -> int { ??? }\nfn main() { print(add(1, 2)) }\n", encoding="utf-8")
        self.assertIn("there is b: int, a: int", self.tool("check", ok=False, file=path))
        before = self.file.read_text(encoding="utf-8")
        self.assertIn("return c + b", self.tool("replace_fn", ok=False, file=path, name="add", code="fn add(a: int, b: int) -> int { return c + b }"))
        self.assertEqual(self.file.read_text(encoding="utf-8"), before)
        self.tool("replace_fn", file=path, name="add", code="fn add(a: int, b: int) -> int { a + b }")
        self.assertIn("no mistakes", self.tool("check", file=path))
        self.file.write_text(self.file.read_text(encoding="utf-8").replace("a + b", "a + c"), encoding="utf-8")  # somebody else changes it
        self.assertIn("there is no 'c' here", self.tool("check", ok=False, file=path))

    def test_running_one(self):
        path = str(self.file)
        self.file.write_text('fn twice(n: int) -> int { n * 2 }\nfn main() {\n  print(io.read_line() ?? "nothing")\n  print(env.args())\n  while env.args().len > 1 {}\n}\n',
                             encoding="utf-8")
        self.assertEqual(self.tool("run", file=path), "nothing\n[]")
        self.assertEqual(self.tool("run", file=path, words=["--fn"], input="chào\n"), 'chào\n["--fn"]')
        self.assertIn("stopped after 3 seconds", self.tool("run", ok=False, file=path, words=["a", "b"], seconds=3))
        self.assertIn("42", self.tool("run", file=path, fn="twice", args="21"))
        self.assertIn("needs 'file'", self.tool("run", ok=False))
        self.assertIn("takes no 'files'", self.tool("run", ok=False, files=path))
        self.assertIn("begins with '-'", self.tool("check", ok=False, file="-h"))
        self.assertIn("between 1 and 600", self.tool("run", ok=False, file=path, seconds=0))
        self.assertIn("nothing found", self.tool("test", target=path, filter="twice"))


if __name__ == "__main__":
    unittest.main()
