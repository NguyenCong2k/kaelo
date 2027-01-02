"""kaelo lsp: what an editor asks while somebody types, over the Language Server Protocol.

The editor sends the whole text of a file after each change. As soon as nothing more arrives, the file is checked as it stands in the
editor, and the editor hears of everything that `kaelo check` says about it. Only the compiler answers; nothing here runs a program,
except that a promise which cannot be proven is tried out, as `kaelo check` does.
"""
from __future__ import annotations

import contextlib
import os
import queue
import re
import threading
from pathlib import Path
from urllib.parse import unquote, urlsplit

from core.diagnostics import ParseError, Span
from core.tree import (
    BlockExpr, ClosureExpr, DeferStmt, ForStmt, Function, IfExpr, IfStmt, LetStmt, LockStmt, Match, MatchArm,
    ParallelForStmt, Param, PatternBind, Quantifier, SpawnBranch, TupleLetStmt, UnsafeStmt, Var, WhileStmt, replace, walk,
)
from core.types import is_a, list_elem
from sema.forms.functions import FILES, PRELUDE
from sema.names.library import APIS
from sema.names.prelude import of_library, prelude_unit
from syntax.display import readable, signature
from syntax.hints import HAS
from syntax.modules import instead
from tools import wire
from tools.check import examined, remarks
from tools.fmt import formatted
from tools.front import Front
from tools.report import Refused

QUIET = 0.15  # seconds without a new letter: then the file is checked
LONGEST = 16 << 20  # bytes: a message larger than any source file is read and thrown away, never kept in memory
ERROR, WARNING, INFORMATION, HINT = 1, 2, 3, 4
METHOD, FUNCTION, FIELD = 2, 3, 5  # kinds of what can be put in
WORD = re.compile(r"\w+")


def path_of(uri: str) -> Path:
    parts = urlsplit(uri)
    path = unquote(parts.path)
    if parts.netloc not in ("", "localhost"):  # on another computer: file://server/share/x.klo
        return Path(f"//{parts.netloc}{path}")
    return Path(path[1:] if os.name == "nt" else path).resolve()


class Text:
    """An open file. An editor counts letters in halves of UTF-16, and lines and letters from 0."""
    def __init__(self, uri, text):
        text = text.removeprefix("\ufeff")  # the compiler reads no BOM either
        self.uri, self.path, self.text = uri, path_of(uri), text
        self.lines = text.split("\n")

    def place(self, line, col) -> dict:
        """A place as the compiler counts, for the editor."""
        line = min(line, len(self.lines))
        return {"line": line - 1, "character": len(self.lines[line - 1][:col - 1].encode("utf-16-le")) // 2}

    def range(self, line, col=1, length=None) -> dict:
        row = self.lines[line - 1] if line <= len(self.lines) else ""
        if length is None:  # the whole line, without the space in front
            col, length = len(row) - len(row.lstrip()) + 1, len(row.strip())
        return {"start": self.place(line, col), "end": self.place(line, min(col + max(length, 1), len(row) + 1))}

    def col(self, at) -> int:
        """The letter of a place that the editor names, from 0."""
        row = self.lines[at["line"]] if at["line"] < len(self.lines) else ""
        return len(row.encode("utf-16-le")[:2 * at["character"]].decode("utf-16-le", "ignore"))

    def word(self, at) -> tuple[str, int, int]:
        """(the word there, where it begins, where it ends)"""
        col, row = self.col(at), self.lines[at["line"]] if at["line"] < len(self.lines) else ""
        return next(((m[0], m.start(), m.end()) for m in WORD.finditer(row) if m.start() <= col <= m.end()), ("", col, col))


def _line_offsets(source: str) -> list[int]:
    starts = [0]
    for line in source.split("\n"):
        starts.append(starts[-1] + len(line) + 1)
    return starts


def _brace_pairs(source: str) -> list[tuple[int, int]]:
    """Offsets of matched braces, skipping comments and text literals."""
    pairs, stack, i, n = [], [], 0, len(source)
    while i < n:
        ch = source[i]
        if ch == "#":
            while i < n and source[i] != "\n":
                i += 1
        elif ch in ('"', "'"):
            quote = ch
            i += 1
            while i < n:
                if source[i] == "\\":
                    i += 2
                elif source[i] == quote:
                    i += 1
                    break
                else:
                    i += 1
        elif ch == "{":
            stack.append(i)
            i += 1
        elif ch == "}":
            if stack:
                pairs.append((stack.pop(), i))
            i += 1
        else:
            i += 1
    return pairs


_SCOPE_NODES = (Function, ClosureExpr, MatchArm, Match, BlockExpr, IfStmt, IfExpr, WhileStmt, ForStmt,
                ParallelForStmt, Quantifier, LockStmt, UnsafeStmt, DeferStmt, SpawnBranch)


def _variable_bindings(tf, source: str) -> list[tuple[int, tuple[int, ...], int, str, str]]:
    """(where it starts, the braces around it, where its block ends, name, type) for the variable declarations of a function."""
    starts = _line_offsets(source)
    pairs = _brace_pairs(source)

    def offset(span):
        if span is None or not 1 <= span.line < len(starts):
            return None
        return starts[span.line - 1] + span.col - 1

    def finish(span):
        at = offset(span)
        return None if at is None else at + span.length

    def path(at):
        return tuple(o for o, c in pairs if o < at <= c)

    virtual = []
    for node in walk(tf.ast):
        if isinstance(node, _SCOPE_NODES):
            a, b = offset(node.span), finish(node.span)
            if a is not None and b is not None and b > a:
                virtual.append((a, b))
    resolved_types = {}
    for node in walk(tf.ast):
        if isinstance(node, Var):
            decl = tf.resolved.get(node.node_id)
            if decl is not None and node.node_id in tf.expr_types:
                resolved_types.setdefault(decl, tf.expr_types[node.node_id])
    found = []

    def add(name, node, active, typ=None):
        if not isinstance(name, str) or not name or name.startswith("__") or active is None:
            return
        ends = [c for o, c in pairs if o < active <= c] + [b for a, b in virtual if a <= active < b] or [len(source)]
        kind = typ or tf.decl_types.get(node.node_id) or tf.param_types.get(node.node_id) or resolved_types.get(node.node_id)
        found.append((active, path(active), min(ends), name, kind or ""))

    for node in walk(tf.ast):
        if isinstance(node, Param):
            add(node.name, node, offset(node.span), tf.param_types.get(node.node_id) or tf.decl_types.get(node.node_id))
        elif isinstance(node, LetStmt):
            add(node.name, node, offset(node.span), tf.decl_types.get(node.node_id))
        elif isinstance(node, TupleLetStmt):
            for name in node.names:
                add(name, node, offset(node.span))
        elif isinstance(node, PatternBind):
            add(node.name, node, offset(node.span), tf.decl_types.get(node.node_id))
        elif isinstance(node, ForStmt):
            for name in (node.var, node.second):
                add(name, node, offset(node.span), tf.decl_types.get(node.node_id))
        elif isinstance(node, (ParallelForStmt, Quantifier)):
            add(node.var, node, offset(node.span), tf.decl_types.get(node.node_id))
        elif isinstance(node, LockStmt):
            add(node.name, node, offset(node.span), tf.decl_types.get(node.node_id))
    return found


def kind_of(typ: str) -> str | None:
    """Which of the lists of methods in syntax/hints.py is for this type?"""
    return "text" if typ in ("String", "Str") else "list" if list_elem(typ) else "map" if is_a(typ, "HashMap") else "set" if is_a(typ, "HashSet") \
        else "number" if re.fullmatch(r"[iuf]\d+|usize|isize", typ) else None


def of_kind(kind, name) -> str | None:
    """The first line of a method that the library has for all values of a kind."""
    declared = prelude_unit().program.generics.declared
    fn = next((declared[x] for x in (f"{kind}_{name}", f"{kind}_{name}_number", f"{kind}_{name}_text") if x in declared), None)
    return fn and signature(replace(fn, params=fn.params[1:], type_params=(), is_pub=False), name)


class Server:
    def __init__(self, send):
        self.send = send  # takes a message for the editor
        self.open: dict[str, Text] = {}
        self.told: dict[str, set] = {}  # an open file -> the files that have marks because of it
        self.changed: list[str] = []  # not checked yet
        self.known: dict[str, tuple] = {}  # an open file -> (its text, the program), the last one without a mistake
        self.ended = self.leaves = False

    # ---- checking ----
    def look(self, uri):
        """Checks one open file, and tells the editor what there is to say."""
        text = self.open.get(uri)
        if text is None:
            return
        marks = {uri: []}
        try:
            self.as_open()
            found = examined(str(text.path), copies="loops")
            for line, says, kind in remarks(found):
                marks[uri].append({"range": text.range(line), "severity": {"wrong": ERROR, "warn": WARNING, "open": INFORMATION, "proven": HINT}[kind], "source": "kaelo", "message": says})
            for item in found.get("imported_broken", ()):
                bad = item["wrong_for"]
                there, at = self.where(Span(item["file"], item["line"], 1, 1), text)
                marks.setdefault(there, []).append({"range": at, "severity": ERROR, "source": "kaelo", "message": f"wrong for {bad['call']}: {bad['problem']}"})
            for d in found["diagnostics"]:
                there, at = self.where(d.span, text)
                marks.setdefault(there, []).append({
                    "range": at, "severity": WARNING, "source": "kaelo", "code": str(d.code),
                    "message": readable(d.message) + (f"\nfix: {d.suggested_fix}" if d.suggested_fix else "")})
        except (Refused, ParseError) as no:
            for d in no.diagnostics if isinstance(no, Refused) else [no.diagnostic]:
                there, at = self.where(d.span, text)
                marks.setdefault(there, []).append({
                    "range": at, "severity": ERROR, "source": "kaelo", "code": str(d.code), "message": readable(d.message) + (f"\nfix: {d.suggested_fix}" if d.suggested_fix else "")})
        for gone in self.told.get(uri, set()) - set(marks):
            marks[gone] = []
        self.told[uri] = {there for there, found in marks.items() if found}
        for there, found in marks.items():
            self.send({"method": "textDocument/publishDiagnostics", "params": {"uri": there, "diagnostics": found}})

    def as_open(self):
        """What stands in the editor counts, not what the files hold."""
        instead.clear()
        instead.update({t.path: t.text for t in self.open.values()})

    def where(self, span, text) -> tuple[str, dict]:
        """(the file, the range) of a place that the compiler names."""
        if span is None or of_library(span):
            return text.uri, text.range(1)
        path = Path(span.file).resolve()
        there = text if path == text.path else next((t for t in self.open.values() if t.path == path), None)
        if there is None:
            try:
                there = Text(path.as_uri(), path.read_text(encoding="utf-8"))
            except (OSError, ValueError):
                return text.uri, text.range(1)
        return there.uri, there.range(span.line, span.col, span.length)

    # ---- questions ----
    def _revision(self, text, paths):
        parts = [(text.uri, text.text)]
        for uri, other in sorted(self.open.items()):
            if uri != text.uri:
                parts.append((uri, other.text))
        root = str(text.path)
        for path in sorted(set(paths) - {root}):
            try:
                st = Path(path).stat()
                parts.append((path, st.st_mtime_ns, st.st_size))
            except OSError:
                parts.append((path, None))
        return tuple(parts)

    def program(self, text, now=True):
        """The checked program, with every body. `now`: only if it is that of the text as it stands."""
        known = self.known.get(text.uri)
        if known is not None and known[0] == text.text:
            if len(known) == 2:
                return known[1]
            if len(known) == 4 and known[1] == self._revision(text, known[2]):
                return known[3]
        try:
            self.as_open()
            typed = Front(str(text.path)).read().typed
            deps = sorted({str(Path(unit.path)) for unit in typed.namespace.units
                           if getattr(unit, "path", None) is not None})
            known = self.known[text.uri] = (text.text, self._revision(text, deps), deps, typed)
        except (Refused, ParseError):
            return None if now or known is None else (known[1] if len(known) == 2 else known[3])
        return known[3]

    @staticmethod
    def around(typed, text, line) -> list:
        """The functions of the file, the one around this line first."""
        root = typed.namespace.root_unit.unit_id
        own = [f for f in typed.functions.values() if f.module_id == root and not of_library(f.ast.span)]
        return sorted(own, key=lambda f: (f.ast.span.line > line, abs(line - f.ast.span.line)))

    def meant(self, text, at):
        """(what the word there stands for, as a line of Kaelo; where it is declared)"""
        typed, (word, begin, _) = self.program(text), text.word(at)
        if typed is None or not word:
            return None, None
        line, row = at["line"] + 1, text.lines[at["line"]]
        for sort, there in (("struct", typed.structs), ("enum", typed.enums)):
            if word in there:
                parts = [f"{n}: {readable(t)}" if sort == "struct" else f"{n}({', '.join(map(readable, t))})" if t else n for n, t in there[word]]
                declared = next((x for u in typed.namespace.units for x in (*u.program.structs, *u.program.enums) if x.name == word), None)
                return f"{sort} {word} {{ {', '.join(parts)} }}", declared and declared.span
        for tf in self.around(typed, text, line):
            decls = {x.node_id: x for x in walk(tf.ast)}
            here = [x for x in decls.values() if x.span and x.span.line <= line and getattr(x, "name", None) == word
                    and (x.span.line, x.span.col) <= (line, begin + 1) and not isinstance(x, Function)]
            here = [x for x in here if x.span.line == line and begin < x.span.col + x.span.length]
            for x in sorted(here, key=lambda x: x.span.length):
                called = tf.method_calls.get(x.node_id) or tf.call_targets.get(x.node_id)
                called = typed.functions.get(called["callee"] if hasattr(called, "get") else called)
                if called is not None:
                    return self.says(called), None if of_library(called.ast.span) else called.ast.span
                if isinstance(x, Var):
                    declared = decls.get(tf.resolved.get(x.node_id))
                    return f"{word}: {readable(tf.expr_types.get(x.node_id, '?'))}", declared and declared.span
                typ = tf.param_types.get(x.node_id) if isinstance(x, Param) else tf.decl_types.get(x.node_id) or tf.expr_types.get(x.node_id)
                if typ and typ != "void":
                    return f"{word}: {readable(typ)}", x.span
        if row[:begin].endswith("."):  # a method that became something else, such as a loop
            found = next((s for kind in HAS if (s := of_kind(kind, word))), None)
            return found, None
        own = next((f for f in typed.functions.values() if f.ast.name == word and not of_library(f.ast.span)), None)
        if own is not None:
            return self.says(own), own.ast.span
        return None, None

    @staticmethod
    def says(tf) -> str:
        return "\n".join([tf.signature_text, *(f"  require {x}" for x in tf.requires), *(f"  ensure {x}" for x in tf.ensures)])

    def hover(self, text, at):
        says, _ = self.meant(text, at)
        return says and {"contents": {"kind": "markdown", "value": f"```kaelo\n{says}\n```"}}

    def definition(self, text, at):
        _, span = self.meant(text, at)
        if span is None:
            return None
        uri, there = self.where(span, text)
        return {"uri": uri, "range": there}

    def completion(self, text, at):
        """What can stand behind `x.`: the text is seldom right at this moment, so the last right one says what `x` is."""
        found = re.search(r"(\w+)\.\w*$", text.lines[at["line"]][:text.col(at)])
        if not found:
            return []
        name, out = found[1], {}
        declared = prelude_unit().program.generics.declared
        for api in (*APIS, *FILES, *PRELUDE):
            part, _, word = api.partition("::")
            if part == name and word[:2] != "__":
                out[word] = FUNCTION, f"{part}.{word}({FILES[api][0] if api in FILES else ', '.join(p.name for p in declared[PRELUDE[api]].params) if api in PRELUDE else ''})"
        typed = self.program(text, now=False)
        if typed and not out:
            line_at, col_at = at["line"] + 1, text.col(at)

            def describe(typ):
                members = {n: (FIELD, f"{n}: {readable(t)}") for n, t in typed.structs.get(typ, ())}
                members |= {f.ast.name: (METHOD, f.signature_text) for n, f in typed.functions.items() if f.is_method and n.startswith(typ + "__")}
                if kind := kind_of(typ):
                    members |= {"len": (FIELD, "len: usize")} if kind != "number" else {}
                    members |= {n: (METHOD, of_kind(kind, n) or "") for n in HAS[kind].split(", ")}
                return members

            cached = self.known.get(text.uri)
            cached_typed = cached[3] if cached and len(cached) == 4 else cached[1] if cached and len(cached) == 2 else None
            source = cached[0] if cached and cached_typed is typed else text.text
            lines = source.split("\n")
            starts = _line_offsets(source)
            if 1 <= line_at <= len(lines):
                cursor = starts[line_at - 1] + min(col_at, len(lines[line_at - 1]))
                braces = _brace_pairs(source)
                cursor_path = tuple(o for o, c in braces if o < cursor <= c)
                for tf in self.around(typed, text, line_at):
                    visible = [(len(path), active, typ) for active, path, end, bname, typ in _variable_bindings(tf, source)
                               if bname == name and typ and active <= cursor < end and cursor_path[:len(path)] == path]
                    if visible:
                        out = describe(max(visible, key=lambda item: (item[0], item[1]))[2])
                        break
            if not out:
                for tf in self.around(typed, text, line_at):
                    best = None
                    for x in walk(tf.ast):
                        if not isinstance(x, Var) or x.name != name or x.span is None:
                            continue
                        end = (x.span.line, x.span.col - 1 + x.span.length)
                        if end > (line_at, col_at) or (end[0] == line_at and end[1] > col_at):
                            continue
                        if best is None or end > best[0]:
                            best = (end, x)
                    if best is None:
                        continue
                    x = best[1]
                    typ = tf.expr_types.get(x.node_id)
                    if not typ:
                        decl = tf.resolved.get(x.node_id)
                        typ = tf.decl_types.get(decl) or tf.param_types.get(decl)
                    if not typ:
                        continue
                    out = describe(typ)
                    break
        return [{"label": n, "kind": kind, "detail": says} for n, (kind, says) in out.items()]

    def formatting(self, text, _at):
        try:
            new = formatted(text.text, text.path)
        except (Refused, ParseError):
            return None
        return [] if new == text.text else [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": len(text.lines), "character": 0}}, "newText": new}]

    QUESTIONS = {"textDocument/hover": hover, "textDocument/definition": definition, "textDocument/completion": completion, "textDocument/formatting": formatting}

    # ---- messages ----
    def hear(self, message):
        method, wants, at = message.get("method"), message.get("params") or {}, message.get("id")
        if method is None:  # an answer: nothing was asked
            return
        about = wants.get("textDocument", {}).get("uri") if isinstance(wants, dict) else None
        if method == "initialize":
            result = {"serverInfo": {"name": "kaelo", "version": "2"}, "capabilities": {
                "textDocumentSync": {"openClose": True, "change": 1, "save": True}, "hoverProvider": True, "definitionProvider": True,
                "documentFormattingProvider": True, "completionProvider": {"triggerCharacters": ["."]}}}
        elif method == "shutdown":
            self.ended, result = True, None
        elif method == "exit":
            self.leaves = True
            return
        elif method in self.QUESTIONS:
            text = self.open.get(about)
            result = text and self.QUESTIONS[method](self, text, wants.get("position"))
        elif method in ("textDocument/didOpen", "textDocument/didChange"):
            whole = wants["textDocument"]["text"] if method.endswith("Open") else wants["contentChanges"][-1]["text"]
            self.open[about] = Text(about, whole.replace("\r\n", "\n"))
            self.wants_a_look(about)
            return
        elif method == "textDocument/didSave":  # others may import it
            for uri in self.open:
                self.wants_a_look(uri)
            return
        elif method == "textDocument/didClose":
            self.open.pop(about, None)
            self.known.pop(about, None)
            for there in self.told.pop(about, set()) | {about}:
                self.send({"method": "textDocument/publishDiagnostics", "params": {"uri": there, "diagnostics": []}})
            return
        elif at is None:
            return
        else:
            self.send(wire.wrong(at, -32601, f"nothing here is called '{method}'"))
            return
        self.send({"id": at, "result": result})

    def wants_a_look(self, uri):
        if uri in self.changed:
            self.changed.remove(uri)
        self.changed.append(uri)


SIZE = re.compile(rb"content-length: *(\d{1,9})\s*$", re.I)  # wherever in the line: it may follow a message that was longer than it said


def _skip(stream, size):
    """Reads and throws away `size` bytes, so a message that is too large costs no memory."""
    while size > 0:
        part = stream.read(min(size, 1 << 20))
        if not part:
            return
        size -= len(part)


def _messages(stream, out):
    """Puts each message into the queue `out`, and None at the end, whatever that end is."""
    try:
        while line := stream.readline():
            size = 0
            while line.strip():
                if found := SIZE.search(line):
                    size = int(found[1])
                line = stream.readline()
            if size > LONGEST:
                _skip(stream, size)
            elif size:
                with contextlib.suppress(wire.NoMessage):
                    out.put(wire.read(stream.read(size)))
    finally:
        out.put(None)


def serve(_ns) -> int:
    questions, answers = wire.pipes()

    def send(message):
        body = wire.written(message)
        answers.write(b"Content-Length: %d\r\n\r\n%s" % (len(body), body))
        answers.flush()
    heard, server = queue.Queue(), Server(send)
    threading.Thread(target=_messages, args=(questions, heard), daemon=True).start()
    while not server.leaves:
        message = None
        try:
            message = heard.get(timeout=QUIET if server.changed else None)
            if message is None:
                break
            server.hear(message)
        except queue.Empty:
            try:
                server.look(server.changed.pop(0))
            except Exception as why:  # a mistake of the compiler: the next text may be fine
                send({"method": "window/logMessage", "params": {"type": 1, "message": f"{type(why).__name__}: {why}"}})
        except Exception as why:
            if isinstance(message, dict) and "id" in message:
                send(wire.wrong(message["id"], -32603, why))
    return 0 if server.ended or not server.leaves else 1
