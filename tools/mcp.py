"""kaelo mcp: a program that writes code asks the compiler, over the Model Context Protocol.

One JSON message stands on each line of the input and of the output; the input ends when nobody asks any more. The compiler stays
in memory, so 'check' takes a few hundredths of a second. What only reads and checks is done in here; what runs a program is done
by another process, which can be stopped.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from tools import wire
from tools.wire import wrong

ROOT = Path(__file__).resolve().parents[1]
GUIDES = ROOT / "docs" / "GUIDE.md", ROOT / "docs" / "ADVANCED.md"
VERSIONS = "2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"
LONGEST = 40_000  # letters of one answer: nobody reads more
MOST = 64 << 20  # bytes that a program may print: they lie in a file until it ends
INTRODUCTION = """Kaelo is a programming language; its files end in .klo. You have hardly seen any of it, and it looks more like others than it is:
read 'guide' before you write some. Then: 'check' after every change says what is wrong, where, and how to put it right (pass json=true for structured output).
Leave '???' where you do not know what to write, and 'check' says what fits there.
Use 'diagnose' for a single-shot JSON report with proven/unproven status, shrunk typed counterexamples, and causal backward trace slices.
'replace_fn' changes one function atomically and refuses edits that break contracts or silently alter require/ensure/uses (pass strict=true to forbid losing proofs or introducing ??? holes).
'test' runs the tests and calls every function with made-up values. 'diff' says for which input a new version behaves differently.
Use 'trace' with a function name and arguments to see calls, branch decisions, loop rounds and variable changes.
'build' supports keep_contracts, keep_ensure, debug, fast, and cert; 'cert' verifies a built file against its .cert.json certificate."""


def _text(says):
    return {"type": "string", "description": says}


def _bool(says):
    return {"type": "boolean", "description": says}


FILE = _text("a .klo file, or a folder with a kaelo.toml")
PLACES = "file", "target", "name", "old", "new", "out"  # what stands in a command without a '--word=' in front
SECONDS = {"type": "integer", "minimum": 1, "maximum": 600, "description": "stop it after so many seconds (60)"}

# name: (what it does, what it takes, what of it must be there, what it does to files)
READS, WRITES, RUNS = {"readOnlyHint": True, "openWorldHint": False}, {"readOnlyHint": False, "destructiveHint": False, "openWorldHint": False}, {"readOnlyHint": False}
TOOLS = {
    "guide": ("How Kaelo is written. Without 'topic': what topics there are; 'all': all of the first guide.", {"topic": _text("the title of a topic, or a part of it")}, (), READS),
    "check": ("Look for mistakes, without building. Says for which input a promise ('ensure') does not hold, and what fits where '???' stands.",
              {"file": FILE, "json": _bool("return structured JSON with proof reasons, typed counterexamples, hints, and holes")}, ("file",), READS),
    "diagnose": ("Verify contracts, find and shrink counterexamples, replay each with a causal backward trace slice, and return one structured JSON report.",
                 {"file": FILE, "fn": _text("only functions whose name contains this"),
                  "limit": {"type": "integer", "minimum": 1, "maximum": 20, "description": "maximum counterexamples to replay (5)"},
                  "trace_limit": {"type": "integer", "minimum": 1, "maximum": 200, "description": "maximum causal trace steps per counterexample (40)"},
                  "seconds": SECONDS}, ("file",), RUNS),
    "outline": ("What the files of a folder offer: types and signatures, without the bodies.", {"target": _text("a .klo file or a folder")}, ("target",), READS),
    "replace_fn": ("Put a new function in the place of one. Refuses if the program fails to compile, breaks a contract, or silently changes require/ensure/uses.",
                   {"file": FILE, "name": _text("the function, or Type.function"), "code": _text("the whole new function: fn name(...) { ... }"),
                    "allow_contract_change": _bool("allow changing require, ensure, or uses clauses"),
                    "strict": _bool("also refuse if any previously proven obligation becomes unproven or new ??? holes appear")}, ("file", "name", "code"), WRITES),
    "fmt": ("Lay out a file, or all files of a folder, in the one way there is.", {"target": _text("a .klo file or a folder")}, ("target",), WRITES),
    "diff": ("Call the functions of two versions of a file with many inputs, and say where they behave differently.",
             {"old": _text("the old .klo file"), "new": _text("the new one")}, ("old", "new"), RUNS),
    "test": ("Run the tests, and call every function with made-up values.",
             {"target": FILE, "filter": _text("only tests and functions with this in their name"), "seconds": SECONDS}, ("target",), RUNS),
    "run": ("Run a program, or one function of a file.",
            {"file": FILE, "fn": _text("only this function"), "args": _text('what the function takes, such as: 2, [1.5, 3], "text"'),
             "words": {"type": "array", "items": {"type": "string"}, "description": "what the program finds in env.args()"},
             "input": _text("what the program reads from its input"), "seconds": SECONDS}, ("file",), RUNS),
    "trace": ("Run one interpreted call. Returns JSON with nested calls, loop rounds and writes. Each request runs again.",
              {"file": FILE, "fn": _text("function"), "args": _text("as for run"),
               "watch": {"type": "array", "items": {"type": "string"}, "description": "only show these variable names"},
               "until": _text("Keep the last steps up to 'error' or the first matching input, loop variable or write, e.g. 'sum < 0', 'blur::out[7] == 9'. Omit skip."),
               "slice": _text("Dynamic backward slice keeping only causally relevant steps: 'error', 'result', or a variable name (e.g. 'total', 'calc::out'). Omit skip."),
               "skip": {"type": "integer", "minimum": 0, "maximum": 2147483647, "description": "use next_skip for the next page"},
               "limit": {"type": "integer", "minimum": 1, "maximum": 500, "description": "maximum events (default 100)"},
               "seconds": SECONDS}, ("file", "fn"), RUNS),
    "build": ("Make a program or a library.",
              {"file": FILE, "out": _text("what to write; the ending says what it is: .exe .dll .so .o .ll"),
               "keep_contracts": _bool("keep unproven require and ensure checks in the built binary"),
               "keep_ensure": _bool("keep unproven ensure checks in the built binary"),
               "cert": _bool("write a .cert.json certificate next to the built file"),
               "debug": _bool("build a debug binary with all contract checks"),
               "fast": _bool("wrapping arithmetic without overflow checks")}, ("file", "out"), RUNS),
    "cert": ("Verify a built binary and its .cert.json certificate against its source.",
             {"file": _text("the built file or its .cert.json note"), "seconds": SECONDS}, ("file",), RUNS),
}


class Unfit(Exception):
    """The arguments of a call are not those that the tool takes."""


def listed() -> list[dict]:
    return [{"name": name, "description": does, "annotations": kind,
             "inputSchema": {"type": "object", "properties": takes, "required": list(needs), "additionalProperties": False}}
            for name, (does, takes, needs, kind) in TOOLS.items()]


def fitting(name, given) -> dict:
    """The arguments, if they are what the tool takes."""
    _does, takes, needs, _kind = TOOLS[name]
    if not isinstance(given, dict):
        raise Unfit("the arguments have to be an object")
    kinds = {"string": str, "integer": int, "array": list, "boolean": bool}
    for key, value in given.items():
        if key not in takes:
            raise Unfit(f"'{name}' takes no '{key}', but: {', '.join(takes)}")
        kind = takes[key]
        if (not isinstance(value, kinds[kind["type"]])
                or (kind["type"] != "boolean" and isinstance(value, bool))
                or kind["type"] == "array" and not all(isinstance(x, str) for x in value)):
            raise Unfit(f"'{key}' has to be of the type {kind['type']}")
        if key in PLACES and isinstance(value, str) and value.startswith("-"):
            raise Unfit(f"'{key}' begins with '-', like an option" + ("" if key == "name" else f": write './{value}'"))
        if kind["type"] == "integer" and not kind["minimum"] <= value <= kind["maximum"]:
            raise Unfit(f"'{key}' has to be between {kind['minimum']} and {kind['maximum']}")
    if missing := [key for key in needs if key not in given]:
        raise Unfit(f"'{name}' needs {', '.join(repr(x) for x in missing)}")
    return given


def guide(topic=None) -> tuple[str, bool]:
    texts = [path.read_text(encoding="utf-8") for path in GUIDES]
    if topic == "all":
        return texts[0], True
    parts = [part for text in texts for part in re.split(r"(?m)^(?=## )", text)[1:]]
    title = [part.split("\n", 1)[0].removeprefix("## ") for part in parts]
    found = [part for name, part in zip(title, parts) if topic and topic.lower() in name.lower()]
    return "\n".join(found) if found else "topics:\n" + "\n".join("- " + name for name in title), bool(found) or not topic


def in_here(command, text="") -> tuple[str, bool]:
    """A command of `kaelo`, without a new process."""
    from tools.cli import main
    says, before = io.StringIO(), sys.stdin
    sys.stdin = io.StringIO(text)
    try:
        with contextlib.redirect_stdout(says), contextlib.redirect_stderr(says):
            fine = main(command) == 0
    except SystemExit as end:
        fine = not end.code
    finally:
        sys.stdin = before
    return says.getvalue(), fine


def outside(command, text="", seconds=60, *, as_json=False) -> tuple[str, bool]:
    """The same in a process of its own. What it starts ends with it if it takes too long."""
    with tempfile.TemporaryFile() as given, tempfile.TemporaryFile() as says:
        given.write(text.encode())
        given.seek(0)
        until, late = time.monotonic() + seconds, ""
        started = subprocess.Popen([sys.executable, "-B", str(ROOT / "kaelo.py"), *command], stdin=given, stdout=says, stderr=subprocess.STDOUT, start_new_session=os.name != "nt")
        while started.poll() is None and not late:
            with contextlib.suppress(subprocess.TimeoutExpired):
                started.wait(min(0.25, max(until - time.monotonic(), 0)))
            if started.poll() is None:
                late = f"\nstopped after {seconds} seconds" if time.monotonic() >= until else \
                    f"\nstopped after more than {MOST >> 20} MB of output" if os.fstat(says.fileno()).st_size > MOST else ""
        if late:
            if os.name == "nt":
                subprocess.run(["taskkill", "/T", "/F", "/PID", str(started.pid)], capture_output=True)
            else:
                os.killpg(started.pid, signal.SIGKILL)
            started.wait()
        says.seek(0)
        found = says.read(4 * LONGEST + 4).decode("utf-8", "replace")
        if len(found) > LONGEST:
            if as_json:
                return json.dumps({"ok": False, "truncated": True, "error": "reply too large"}), False
            return shortened(found) + late, started.returncode == 0
        return found + late, started.returncode == 0


def shortened(says) -> str:
    return says if len(says) <= LONGEST else f"{says[:LONGEST]}\n... and more"


def bounded(says: str, fine: bool, *, as_json: bool = False) -> tuple[str, bool]:
    if len(says) <= LONGEST:
        return says, fine
    if as_json:
        return json.dumps({"ok": False, "truncated": True, "error": "reply too large"}), False
    return shortened(says), fine


def call(name, given) -> dict:
    """What a tool answers."""
    try:
        a = fitting(name, given)
        flag = [f"--{key}={a[key]}" for key in ("filter", "fn", "args") if key in a]
        if name == "guide":
            says, fine = guide(a.get("topic"))
        elif name == "check":
            says, fine = in_here(["check", a["file"], *(["--json"] if a.get("json") else [])])
            says, fine = bounded(says, fine, as_json=bool(a.get("json")))
        elif name == "diagnose":
            dflags = [*(f"--{k.replace('_', '-')}={a[k]}" for k in ("fn", "limit", "trace_limit") if k in a)]
            says, fine = outside(["diagnose", a["file"], *dflags], seconds=a.get("seconds", 60), as_json=True)
        elif name in ("outline", "fmt"):
            says, fine = in_here([name, *a.values()])
            says, fine = bounded(says, fine)
        elif name == "replace_fn":
            rflags = [*(["--allow-contract-change"] if a.get("allow_contract_change") else []),
                      *(["--strict"] if a.get("strict") else [])]
            says, fine = in_here(["replace-fn", a["file"], a["name"], *rflags], a["code"])
        elif name == "diff":
            says, fine = outside(["diff", a["old"], a["new"]])
        elif name == "trace":
            flag += [f"--watch={v}" for v in a.get("watch", ())]
            flag += [f"--{k}={a[k]}" for k in ("skip", "limit", "until", "slice") if k in a]
            says, fine = outside([name, a["file"], *flag], seconds=a.get("seconds", 60), as_json=True)
        elif name == "build":
            bflags = [f"--{k.replace('_', '-')}" for k in ("keep_contracts", "keep_ensure", "cert", "debug", "fast") if a.get(k)]
            says, fine = outside(["build", a["file"], "-o", a["out"], *bflags], seconds=300)
        elif name == "cert":
            says, fine = outside(["cert", a["file"], "--json"], seconds=a.get("seconds", 120), as_json=True)
        else:
            says, fine = outside([name, a["file" if name == "run" else "target"], *flag, *["--"] * ("words" in a), *a.get("words", ())], a.get("input", ""), a.get("seconds", 60))
    except Unfit as why:
        says, fine = str(why), False
    return {"content": [{"type": "text", "text": says.replace("\r\n", "\n").strip() or ("done" if fine else "it failed and says nothing")}], "isError": not fine}


def answer(message) -> dict | None:
    """The answer to one message; None if it wants none."""
    if not isinstance(message, dict) or not isinstance(message.get("method"), str):
        return None if isinstance(message, dict) and ("result" in message or "error" in message) else wrong(None, -32600, "this is no request")
    if "id" not in message:
        return None
    method, wants, at = message["method"], message.get("params") or {}, message["id"]
    if not isinstance(wants, dict):
        return wrong(at, -32602, "'params' has to be an object")
    if method == "initialize":
        asked = wants.get("protocolVersion")
        result = {"protocolVersion": asked if asked in VERSIONS else VERSIONS[0], "capabilities": {"tools": {}},
                  "serverInfo": {"name": "kaelo", "version": "2"}, "instructions": INTRODUCTION}
    elif method == "ping":
        result = {}
    elif method == "tools/list":
        result = {"tools": listed()}
    elif method == "tools/call":
        if not isinstance(wants.get("name"), str) or wants["name"] not in TOOLS:
            return wrong(at, -32602, f"there is no tool {wants.get('name')!r}, but: {', '.join(TOOLS)}")
        result = call(wants["name"], wants.get("arguments") or {})
    else:
        return wrong(at, -32601, f"nothing here is called '{method}'")
    return {"id": at, "result": result}


def serve(_ns) -> int:
    questions, answers = wire.pipes()
    for line in questions:
        if not line.strip():
            continue
        message = None
        try:
            message = wire.read(line)
            says = answer(message)
        except wire.NoMessage:
            says = wrong(None, -32700, "this is no JSON")
        except Exception as why:  # a mistake of the compiler, or an odd message: the next question may still find an answer
            says = wrong(message.get("id") if isinstance(message, dict) else None, -32603, why)
        if says is not None:
            answers.write(wire.written(says) + b"\n")
            answers.flush()
    return 0
