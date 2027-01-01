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

    def test_require_from_main(self):
        self.file.write_text("fn need(n: int) require n > 0 {}\nfn wrap(n: int) { need(n) }\nfn main() { wrap(0) }\n", encoding="utf-8")
        self.assertIn("wrong for main()", self.tool("check", ok=False, file=str(self.file)))

    def test_trace_nested_calls(self):
        self.file.write_text("""fn descend(n: int) -> int { if n == 0 { 1 } else { 1 + descend(n - 1) } }
fn walk(n: int) -> int {
  var s = 0
  for i in 1..3 {
    var j = 0
    while j < n {
      s += descend(j)
      j += 1
    }
  }
  print(s)
  s
}
""", encoding="utf-8")
        args = dict(file=str(self.file), fn="walk", args="2", watch=["s"])
        trace = json.loads(self.tool("trace", **args))
        self.assertEqual(trace["result"], 6)
        steps = trace["steps"]
        self.assertEqual([(s["rounds"], s["vars"]) for s in steps if "vars" in s],
                         [([], {"s": 0}), ([0, 0], {"s": 1}), ([0, 1], {"s": 3}), ([1, 0], {"s": 4}), ([1, 1], {"s": 6})])
        self.assertEqual([s["depth"] for s in steps if s["event"] == "call"], [0, 1, 1, 2, 1, 1, 2])
        self.assertEqual([s["taken"] for s in steps if s["event"] == "branch"], [True, False, True] * 2)
        first = json.loads(self.tool("trace", **args, limit=7))
        second = json.loads(self.tool("trace", **args, skip=first["next_skip"]))
        self.assertEqual(first["steps"] + second["steps"], steps)
        self.assertIsNone(second["next_skip"])

    def test_trace_parallel_writes(self):
        self.file.write_text("""fn fill(mut a: [int]) {
  parallel for i in 0..a.len { a[i] = (i as int) + 1 }
  a.push(9)
}
""", encoding="utf-8")
        trace = json.loads(self.tool("trace", file=str(self.file), fn="fill", args="[0,0,0,0,0,0,0,0]"))
        writes = [s for s in trace["steps"] if s["event"] == "set"]
        self.assertEqual(writes[0]["vars"]["a"]["first"], [1, 0, 0, 0, 0, 0])
        self.assertEqual([(s["rounds"], s["index"], s["value"]) for s in writes[:-1]], [([i], i, i + 1) for i in range(8)])
        self.assertEqual(writes[-1]["vars"]["a"]["length"], 9)
        self.assertEqual(trace["after"]["a"], writes[-1]["vars"]["a"])

    def test_trace_recursive_condition(self):
        for branch in ("if flip(n - 1) { return false } return true",
                       "if flip(n - 1) { false } else { true }"):
            self.file.write_text("""fn flip(n: int) -> bool {
  if n <= 0 { return true }
  """ + branch + """
}
fn main() { print(flip(4)) }
""", encoding="utf-8")
            trace = json.loads(self.tool("trace", file=str(self.file), fn="main"))
            steps = [(s["depth"], s["taken"]) for s in trace["steps"] if s["event"] == "branch" and s["line"] == 3]
            self.assertEqual(steps, [(4, True), (3, False), (2, True), (1, False)])

    def test_trace_waiting_branches(self):
        self.file.write_text("""fn send(c: Channel[int], i: int) { c.send(i) }
fn gather() -> int {
  let c: Channel[int] = Channel.new(1)
  var total = 0
  parallel {
    spawn { parallel for i in 0..4 threads 4 { send(c, i as int) }
            c.close() }
    spawn { for x in c { total += x } }
  }
  total
}
""", encoding="utf-8")
        trace = json.loads(self.tool("trace", file=str(self.file), fn="gather"))
        self.assertEqual(trace["result"], 6)
        calls = [s for s in trace["steps"] if s["event"] == "call" and s["fn"] == "send"]
        self.assertEqual([(s["depth"], s["rounds"], s["vars"]["i"]) for s in calls], [(1, [i], i) for i in range(4)])

        hit = json.loads(self.tool("trace", file=str(self.file), fn="gather", until="x == 2", limit=1, seconds=6))
        self.assertEqual(hit["stopped"], "condition")
        self.assertEqual(hit["steps"][0]["vars"], {"x": 2})

    def test_trace_until(self):
        path = str(self.file)
        self.file.write_text("""fn divide(n: int) -> int { 12 / n }
fn identity(n: int) -> int { n }
fn walk(n: int) -> int {
  var s = 0
  for i in 0..n {
    s += i
    if i == 1000 { return identity(divide(i - 1000)) }
  }
  s
}
fn forever() { var n = 0
  while true { n += 1 } }
""", encoding="utf-8")
        args = dict(file=path, fn="walk", args="2000", limit=4)
        failed = json.loads(self.tool("trace", **args, until="error", ok=False))
        self.assertEqual(failed["stopped"], "error")
        self.assertEqual(failed["failed_at"], dict(fn="divide", depth=1, line=1, rounds=[1000]))
        self.assertEqual(failed["callers"], [dict(fn="walk", line=7)])
        self.assertEqual([s["seq"] for s in failed["steps"]], list(range(failed["total"] - 3, failed["total"] + 1)))
        hit = json.loads(self.tool("trace", **args, until="divide::n == 0", watch=["s"]))
        self.assertEqual(hit["stopped"], "condition")
        self.assertEqual(hit["steps"][-1]["vars"], {"n": 0})
        self.assertNotIn("result", hit)
        self.assertIsNone(hit["next_skip"])
        early = json.loads(self.tool("trace", file=path, fn="forever", until="n >= 10000", limit=1, seconds=6))
        self.assertEqual(early["steps"][0]["rounds"], [9999])
        missed = json.loads(self.tool("trace", file=path, fn="walk", args="3", until="s < 0", limit=2))
        self.assertEqual((missed["stopped"], missed["result"]), ("return", 3))
        self.assertIn("without skip", self.tool("trace", **args, until="error", skip=1, ok=False))
        for invalid in ("n", "n == f()", "n == 1 or true", "n > true", "n < 1e999", "n < []"):
            self.assertFalse(json.loads(self.tool("trace", **args, until=invalid, ok=False))["ok"])

    def test_trace_first_list_difference(self):
        path = str(self.file)
        self.file.write_text("""fn same(a: [int], b: [int]) -> bool { a == b }
fn check_lists(a: [int], b: [int])
  ensure a == b
{}
""", encoding="utf-8")
        a = "[0,1,2,3,4,5,6,7,8]"
        bad = json.loads(self.tool("trace", file=path, fn="check_lists", args=a + ",[0,1,2,3,4,5,6,9,0]", until="error", limit=1, ok=False))
        self.assertEqual(bad["diagnostics"][0]["code"], "E302_ENSURE_FAILED")
        step, = bad["steps"]
        self.assertEqual((step["event"], step["index"], step["left"], step["right"]), ("difference", 7, 7, 9))
        short = json.loads(self.tool("trace", file=path, fn="same", args=a + ",[0]"))
        diff, = [s for s in short["steps"] if s["event"] == "difference"]
        self.assertEqual((diff["left_length"], diff["right_length"]), (9, 1))
        same = json.loads(self.tool("trace", file=path, fn="same", args=a + "," + a))
        self.assertTrue(same["result"])
        self.assertFalse(any(s["event"] == "difference" for s in same["steps"]))

    def test_trace_two_indexed_writes(self):
        self.file.write_text("""fn setboth(mut p: int, mut q: int) {
  p += 4
  q += 5
}
fn useboth() {
  var a = [0; 9]
  var b = [0; 9]
  setboth(mut a[8], mut b[0])
}
""", encoding="utf-8")
        args = dict(file=str(self.file), fn="useboth", watch=["a", "b"])
        hit = json.loads(self.tool("trace", **args, until="a[8] == 4", limit=1))
        self.assertEqual(hit["stopped"], "condition")
        self.assertEqual(hit["steps"][0]["value"], 4)
        done = json.loads(self.tool("trace", **args))
        self.assertEqual([(s["index"], s["value"]) for s in done["steps"] if "index" in s], [(8, 4), (0, 5)])

    def test_trace_failed_contract(self):
        self.file.write_text("""fn expected(n: int) -> int { n + 1 }
fn wrong(n: int) -> int
  ensure result == expected(n)
{ n }
""", encoding="utf-8")
        trace = json.loads(self.tool("trace", file=str(self.file), fn="wrong", args="4", ok=False))
        self.assertEqual(trace["diagnostics"][0]["code"], "E302_ENSURE_FAILED")
        self.assertEqual(trace["failed_at"]["line"], 3)
        self.assertTrue(any(s["fn"] == "expected" and s.get("result") == 5 for s in trace["steps"]))

    def test_trace_error_and_limits(self):
        path = str(self.file)
        self.file.write_text("""fn divide(n: int) -> int { 12 / n }
fn outer() -> int {
  var s = 0
  for i in 0..3 { s += divide(1 - i) }
  s
}
fn many() { for i in 0..1500 { print(i) } }
fn input() { print(io.read_line()) }
""", encoding="utf-8")
        bad = json.loads(self.tool("trace", file=path, fn="outer", limit=1, ok=False))
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["failed_at"], dict(fn="divide", line=1, depth=1, rounds=[1]))
        self.assertEqual(bad["diagnostics"][0]["code"], "E303_RUNTIME_ERROR")
        self.assertEqual(bad["next_skip"], 1)
        self.assertIn("cannot repeat", self.tool("trace", file=path, fn="input", ok=False))
        self.assertIn("between 1 and 500", self.tool("trace", file=path, fn="many", limit=0, ok=False))
        first = json.loads(self.tool("trace", file=path, fn="many", limit=500))
        self.assertEqual(first["total"], 1502)
        self.assertEqual(first["next_skip"], len(first["steps"]))
        self.assertLess(first["next_skip"], 500)
        last = json.loads(self.tool("trace", file=path, fn="many", skip=1500))
        self.assertEqual(last["steps"][0]["vars"], {"i": 1499})
        self.assertIsNone(last["next_skip"])

    def test_trace_dynamic_backward_slice(self):
        """`trace` with `slice` extracts only causally relevant steps, dropping unrelated loop noise."""
        path = str(self.file)
        self.file.write_text("""fn bump(v: int) -> int { v + 5 }
fn calc(x: int, flag: bool) -> int {
  var noise = 0
  for i in 0..40 { noise += i }
  var a = x * 2
  if flag { a = bump(a) }
  var more_noise = noise * 3
  let _ = more_noise
  a + 1
}
fn boom(x: int) -> int {
  var noise = 0
  for i in 0..30 { noise += i }
  let d = x - 3
  100 / d
}
""", encoding="utf-8")
        res = json.loads(self.tool("trace", file=path, fn="calc", args="4, true", slice="result"))
        self.assertTrue(res["ok"])
        self.assertEqual(res["result"], 14)
        self.assertEqual(res["slice"]["target"], "result")
        self.assertLess(res["slice"]["kept"], 15)
        self.assertGreater(res["slice"]["recorded"], 80)
        names_in_slice = {k for s in res["steps"] for k in s.get("vars", {})}
        self.assertIn("a", names_in_slice)
        self.assertNotIn("noise", names_in_slice)
        self.assertNotIn("more_noise", names_in_slice)
        self.assertTrue(any(s["event"] == "branch" and s.get("taken") is True for s in res["steps"]))
        self.assertTrue(any(s["fn"] == "bump" and s["event"] == "return" and s.get("result") == 13 for s in res["steps"]))

        err = json.loads(self.tool("trace", file=path, fn="boom", args="3", slice="error", ok=False))
        self.assertFalse(err["ok"])
        self.assertEqual(err["slice"]["target"], "error")
        self.assertLess(err["slice"]["kept"], 10)
        err_vars = {k for s in err["steps"] for k in s.get("vars", {})}
        self.assertIn("d", err_vars)
        self.assertNotIn("noise", err_vars)

    def test_trace_slice_shadowing_overwrite_branch_and_long_trace(self):
        """Slicing tracks decl_id across shadowed scopes, ignores unrelated containers, drops overwritten defs, keeps untaken early-exit branches, and retains tail steps beyond 50k events."""
        path = str(self.file)
        self.file.write_text("""fn shadowed(x: int) -> int {
  let y = x * 2
  if true {
    let y = 22
    let _ = y
  }
  y
}
fn unrelated(x: int) -> int {
  var junk = [1, 2]
  junk.push(3)
  let y = x + 5
  y
}
fn overwritten(x: int) -> int {
  var y = x + 1
  y = 7
  y
}
fn branch(x: int) -> int {
  if x > 5 { return 0 }
  x + 1
}
fn deep(n: int) -> int {
  var s = 0
  for i in 0..n { s += 1 }
  let ans = n + 1
  ans
}
""", encoding="utf-8")
        sh = json.loads(self.tool("trace", file=path, fn="shadowed", args="3", slice="result"))
        self.assertEqual([s.get("vars") for s in sh["steps"] if s["event"] == "set"], [{"y": 6}])
        un = json.loads(self.tool("trace", file=path, fn="unrelated", args="1", slice="result"))
        self.assertEqual([s.get("vars") for s in un["steps"] if s["event"] == "set"], [{"y": 6}])
        ov = json.loads(self.tool("trace", file=path, fn="overwritten", args="1", slice="result"))
        self.assertEqual([s.get("vars") for s in ov["steps"] if s["event"] == "set"], [{"y": 7}])
        br = json.loads(self.tool("trace", file=path, fn="branch", args="1", slice="result"))
        self.assertTrue(any(s["event"] == "branch" and s.get("taken") is False for s in br["steps"]))
        lg = json.loads(self.tool("trace", file=path, fn="deep", args="26000", slice="result", limit=20))
        self.assertEqual(lg["result"], 26001)
        self.assertEqual([s["event"] for s in lg["steps"]], ["call", "set", "return"])
        self.assertTrue(lg["slice"]["truncated"])
        self.assertGreater(lg["slice"]["evicted"], 0)
        self.assertEqual(lg["slice"]["missing"], 0)

    def test_diagnose_structured_check_and_float_refutation(self):
        """R1/R2/R4/R5: structured check JSON, single-shot diagnose with causal trace replay, float boundary counterexamples, and unproven hints."""
        path = str(self.file)
        self.file.write_text("""fn shelf_width(width: int, side: int) -> int
  require side > 0
  ensure result > 0
{
  let inner = width - 2 * side
  inner
}
fn add_gt(x: float, y: float) -> float
  require x > 0.0 and y > 0.0
  ensure result > x
{
  x + y
}
fn with_defer(x: int) -> int
  ensure result == x
{
  defer { let _ = x }
  x
}
""", encoding="utf-8")
        chk = json.loads(self.tool("check", ok=False, file=path, json=True))
        self.assertTrue(chk["broken"])
        self.assertTrue(chk["source_revision"])
        fns = {f["name"]: f for f in chk["functions"]}
        sw_bad = fns["shelf_width"]["ensure"][0]["wrong_for"]
        self.assertTrue(sw_bad["confirmed"])
        self.assertEqual(len(sw_bad["arguments"]), 2)
        self.assertIn("actual", sw_bad)
        self.assertLessEqual(sw_bad["actual"], 0)
        # R4: float absorption counterexample (e.g. x=1e20, y=1.0) caught automatically
        ag_bad = fns["add_gt"]["ensure"][0]["wrong_for"]
        self.assertIsNotNone(ag_bad)
        self.assertTrue(ag_bad["certain"])
        # R5: unproven construct includes actionable hint
        self.assertIn("DeferStmt", fns["with_defer"]["ensure"][0]["hint"])

        diag = json.loads(self.tool("diagnose", ok=False, file=path))
        self.assertEqual(diag["status"], "counterexample")
        self.assertEqual(diag["source_revision"], chk["source_revision"])
        by_fn = {f["function"]: f for f in diag["findings"]}
        self.assertIn("shelf_width", by_fn)
        sw = by_fn["shelf_width"]
        self.assertEqual(sw["status"], "counterexample")
        self.assertTrue(sw["confirmed"])
        self.assertIn("trace", sw)
        self.assertTrue(sw["trace"]["complete"])
        self.assertTrue(sw["trace"]["lines"])
        self.assertTrue(sw["trace"]["steps"])
        self.assertIn("add_gt", by_fn)
        self.assertEqual(by_fn["add_gt"]["status"], "counterexample")
        self.assertIn("with_defer", by_fn)
        self.assertEqual(by_fn["with_defer"]["status"], "unsupported")
        self.assertIn("hint", by_fn["with_defer"])

    def test_replace_fn_contract_guardrails(self):
        """R3: replace_fn rejects contract-breaking bodies, silent contract edits, and strict proof regressions."""
        path = str(self.file)
        initial = "fn same(n: int) -> int\n  ensure result == n\n{\n  n\n}\n"
        self.file.write_text(initial, encoding="utf-8")
        # 1. Breaking implementation is refused and file stays untouched
        err1 = self.tool("replace_fn", ok=False, file=path, name="same", code="fn same(n: int) -> int\n  ensure result == n\n{ 0 }")
        self.assertIn("breaks a contract", err1)
        self.assertEqual(self.file.read_text(encoding="utf-8"), initial)
        # 2. Silently removing `ensure` is refused
        err2 = self.tool("replace_fn", ok=False, file=path, name="same", code="fn same(n: int) -> int { 0 }")
        self.assertIn("contract of 'same' changed", err2)
        self.assertEqual(self.file.read_text(encoding="utf-8"), initial)
        # 3. Silently tightening `require` to dodge failing inputs is refused
        err3 = self.tool("replace_fn", ok=False, file=path, name="same", code="fn same(n: int) -> int\n  require n == 0\n  ensure result == n\n{ 0 }")
        self.assertIn("contract of 'same' changed", err3)
        self.assertEqual(self.file.read_text(encoding="utf-8"), initial)
        # 4. Strict mode refuses a patch that loses an existing proof
        err4 = self.tool("replace_fn", ok=False, file=path, name="same", strict=True,
                         code="fn same(n: int) -> int\n  ensure result == n\n{\n  defer { let _ = n }\n  n\n}")
        self.assertIn("lost proof", err4)
        self.assertEqual(self.file.read_text(encoding="utf-8"), initial)
        # 5. Valid contract-preserving replacement succeeds
        self.tool("replace_fn", file=path, name="same", strict=True,
                  code="fn same(n: int) -> int\n  ensure result == n\n{\n  n + 0\n}")
        self.assertIn("n + 0", self.file.read_text(encoding="utf-8"))
        # 6. Explicit allow_contract_change permits changing the contract
        self.tool("replace_fn", file=path, name="same", allow_contract_change=True,
                  code="fn same(n: int) -> int\n  require n >= 0\n  ensure result == n\n{\n  n\n}")
        self.assertIn("require n >= 0", self.file.read_text(encoding="utf-8"))
        # 7. A function with only `uses` (no require/ensure) cannot silently gain an effect
        only_uses = "fn look(p: str) -> bool uses fs { fs.exists(p) }\n"
        self.file.write_text(only_uses, encoding="utf-8")
        err5 = self.tool("replace_fn", ok=False, file=path, name="look",
                         code="fn look(p: str) -> bool uses fs, env { let _ = env.args()\n  fs.exists(p) }")
        self.assertIn("contract of 'look' changed", err5)
        self.assertEqual(self.file.read_text(encoding="utf-8"), only_uses)
        self.tool("replace_fn", file=path, name="look", allow_contract_change=True,
                  code="fn look(p: str) -> bool uses fs, env { let _ = env.args()\n  fs.exists(p) }")
        self.assertIn("uses fs, env", self.file.read_text(encoding="utf-8"))
        # 8. A function without contracts cannot silently gain a `require`
        self.file.write_text("fn pure(n: int) -> int { n }\n", encoding="utf-8")
        err6 = self.tool("replace_fn", ok=False, file=path, name="pure",
                         code="fn pure(n: int) -> int require n > 0 { n }")
        self.assertIn("contract of 'pure' changed", err6)
        self.assertEqual(self.file.read_text(encoding="utf-8"), "fn pure(n: int) -> int { n }\n")
        # 9. A mistake in the old program, in the function itself or elsewhere, is no way around its contract
        promise = "fn same(n: int) -> int\n  ensure result == n\n"
        for broken in (promise + "{ n + nothing }\n", promise + "{ n }\nfn other() -> int { \"no\" }\n"):
            for strict in (False, True):
                self.file.write_text(broken, encoding="utf-8")
                err7 = self.tool("replace_fn", ok=False, file=path, name="same", strict=strict, code="fn same(n: int) -> int { n }")
                self.assertIn("contract of 'same' changed", err7)
                self.assertEqual(self.file.read_text(encoding="utf-8"), broken)
        self.file.write_text(promise + "{ n + nothing }\n", encoding="utf-8")
        self.tool("replace_fn", file=path, name="same", strict=True, code=promise + "{ n }")
        # 10. Nor is a function with type parameters, which is checked only where it is used
        generic = "fn head[T](v: [T]) -> T\n  require v.len > 0\n{ v[0] }\nfn main() { print(head([1])) }\n"
        self.file.write_text(generic, encoding="utf-8")
        err8 = self.tool("replace_fn", ok=False, file=path, name="head", code="fn head[T](v: [T]) -> T { v[0] }")
        self.assertIn("contract of 'head' changed", err8)
        self.assertEqual(self.file.read_text(encoding="utf-8"), generic)

    def test_mcp_build_keep_contracts_and_cert(self):
        """R1: MCP build supports keep_contracts/cert flags and MCP cert verifies the resulting binary."""
        path = str(self.file)
        out = str(self.file.with_suffix(".exe"))
        self.file.write_text("pub fn inc(n: int) -> int\n  require n >= 0\n  ensure result > n\n{ n + 1 }\nfn main() { print(inc(5)) }\n", encoding="utf-8")
        built = self.tool("build", file=path, out=out, keep_contracts=True, cert=True)
        self.assertIn("wrote", built)
        verified = json.loads(self.tool("cert", file=out))
        self.assertTrue(verified["ok"])
        self.assertEqual(verified["differs"], [])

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
