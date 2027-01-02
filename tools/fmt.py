"""kaelo fmt: one way to lay out a program, with nothing to choose. kaelo replace-fn: one function in place of another.

The author decides where a line ends; the rest follows: two blanks for each open bracket, one blank or none between two
words, at most one empty line. What comes out is read again: it has to be the same program.
"""
from __future__ import annotations

import os
import re
import sys
import dataclasses
from dataclasses import dataclass
from pathlib import Path

from core.diagnostics import ErrorCode, ParseError
from core.tree import canonical_json
from syntax.base import KEYWORDS
from syntax.lexer import pieces
from syntax.modules import instead, read_source
from syntax.parser import parse_source, parse_source_with_starts
from tools.front import Front
from tools.report import print_json, refuse

STEP = 2
LIBRARY = Path(__file__).resolve().parents[1] / "std"
OPEN, CLOSE = {"(": ")", "[": "]", "{": "}"}, {")", "]", "}"}
VALUES = {"self", "true", "false", "None"}
ASKING = (KEYWORDS - VALUES - {"fn"}) | {"elif", "match", "implies", "require", "ensure", "uses", "step", "threads", "with"}  # a value follows
MAYBE_UNARY = {"-", "~"}
SIGNS = {"=", "==", "!=", "<", ">", "<=", ">=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "<<", ">>", "+%", "-%", "*%", "??", "->", "=>",
         "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=", "+%=", "-%=", "*%="}
CLAUSES = ("require", "ensure", "uses")
GOES_ON = SIGNS | {".", "and", "or", "as", "implies", *CLAUSES} - {"~"}  # a line that begins so belongs to the one before
ASKS_ON = SIGNS | {"and", "or", "as", "in", "implies", "."}  # a line that ends so goes on in the next one
HEADS = {"if", "elif", "else", "while", "for", "match", "fn", "pub", "mut", "lock", "parallel", "unsafe", "struct", "enum", "interface",
         "extern", "}", "import", "spawn", "test", "bench"}


@dataclass
class Piece:
    text: str
    start: int
    end: int
    unary: bool = False    # a sign in front of a value
    bar: str = ""          # "open" and "close" of |x|
    holds: bool = False    # the { of a map or a set, or its }

    @property
    def is_word(self):
        return self.text[0].isalnum() or self.text[0] in "_\"'"

    @property
    def is_comment(self):
        return self.text.startswith("#")

    @property
    def ends_value(self):
        return self.text in (")", "]", "}", "?", "???") or self.is_word and self.text not in ASKING and self.bar == ""


@dataclass
class Row:
    pieces: list
    empty_before: bool = False


def rows_of(source: str) -> list[Row]:
    rows, last = [], 0
    for start, end in pieces(source):
        lines = source.count("\n", last, start)
        if not rows or lines:
            rows.append(Row([], lines > 1 and bool(rows)))
        rows[-1].pieces.append(Piece(source[start:end].rstrip("\r"), start, end))
        last = end
    return rows


def marked(rows):
    """Says of each sign whether it stands in front of a value, and which bars belong to a closure."""
    before, bars, depth, open_ = None, [], 0, []
    parens = 0
    for row in rows:
        for i, p in enumerate(row.pieces):
            if p.is_comment:
                continue
            new = before is None or not before.ends_value
            in_parens = parens > 0
            if p.text in (")", "]"):
                parens = max(0, parens - 1)
            depth += (p.text in OPEN) - (p.text in CLOSE)
            if p.text == "{":
                p.holds = before is not None and (before.text in SIGNS - {"=>"} or before.text in ("(", "[", ",", ":", "return", "in", "fail", "and", "or"))
            if p.text in OPEN:
                open_.append(p)
            elif p.text in CLOSE:
                p.holds = open_.pop().holds
            if p.text == "|":
                if bars and bars[-1] == depth:
                    p.bar = "close"
                    bars.pop()
                elif new:
                    p.bar = "open"
                    bars.append(depth)
            elif p.text in MAYBE_UNARY:
                after = row.pieces[i + 1] if i + 1 < len(row.pieces) else None
                p.unary = new or i == 0 and not in_parens and after is not None and after.start == p.end
            if p.text in ("(", "["):
                parens += 1
            before = p


def brackets(rows) -> dict:
    """Each opening bracket -> (its row, the closing piece, the row of that)."""
    found, open_ = {}, []
    for row in rows:
        for p in row.pieces:
            if p.text in OPEN:
                open_.append((p, row))
            elif p.text in CLOSE:
                start, at = open_.pop()
                found[id(start)] = (at, p, row)
    return found


def cut(rows) -> list[Row]:
    """A `{` whose `}` is on another line ends its line, and that `}` begins one. `{` stands behind what it belongs to, and
    on a line of its own below `require` and `ensure`; `else` stands behind the `}` before it."""
    pairs, out = brackets(rows), []
    ends = {id(close) for start, (at, close, row) in pairs.items() if at is not row and close.text == "}"}
    for row in rows:
        out.append(Row([], row.empty_before))
        for i, p in enumerate(row.pieces):
            here = out[-1].pieces
            opens = p.text == "{" and pairs[id(p)][0] is not pairs[id(p)][2]
            if here and (id(p) in ends or opens and here[0].text in CLAUSES):
                out.append(Row([]))
            out[-1].pieces.append(p)
            if opens and i + 1 < len(row.pieces) and not row.pieces[i + 1].is_comment:
                out.append(Row([]))
    joined = []
    for row in out:
        first, above = row.pieces[0].text, joined[-1].pieces if joined else [Piece("#", 0, 0)]
        if not above[-1].is_comment and (first in ("else", "elif") and above[0].text == "}" or first == "{" and len(row.pieces) == 1
                                         and above[0].text not in CLAUSES and above[-1].text not in SIGNS | {",", "(", "[", "{", "}"}
                                         and above[0].text in HEADS):
            above += row.pieces
        else:
            joined.append(row)
    return joined


def gap(before: Piece, p: Piece) -> str:
    a, b = before.text, p.text
    if p.is_comment:
        return "  "
    if a.endswith("?") and b.startswith("?"):
        return " "  # keep option marks apart from '??'/'???'
    if b in (",", ";", ")", "]", ":", "?") or a in ("(", "[", "@", ".") or a + b == "{}" \
            or a == "{" and before.holds or b == "}" and p.holds:
        return ""
    if a in (",", ";", ":", "{") or b in ("}", "{"):
        return " " if not before.unary else ""
    if b == ".":
        return "" if before.ends_value else " "
    if b in ("..", "..="):
        return "" if before.ends_value else " "
    if a in ("..", "..="):
        return ""
    if before.unary or before.bar == "open" or p.bar == "close":
        return ""
    if b in ("(", "["):
        return "" if before.ends_value and a != "}" or a == "fn" else " "
    if before.is_word and p.is_word and before.end == p.start:
        return ""
    return " "


def _split_statements(rows, starts) -> list[Row]:
    """Put adjacent statements that share a line on rows of their own, except inside same-line brackets."""
    if not starts:
        return rows
    start_set = set(starts)
    open_ranges: dict[int, list[tuple[int, int]]] = {}
    for row in rows:
        stack = []
        for p in row.pieces:
            if p.text in OPEN:
                stack.append(p)
            elif p.text in CLOSE and stack:
                op = stack.pop()
                open_ranges.setdefault(id(row), []).append((op.start, p.end))
    out: list[Row] = []
    for row in rows:
        ranges = open_ranges.get(id(row), ())
        current: list[Piece] = []
        first_part = True
        for p in row.pieces:
            inside = any(a < p.start and p.start < b for a, b in ranges)
            if current and p.start in start_set and not p.is_comment and not inside \
                    and any(not q.is_comment for q in current):
                out.append(Row(current, row.empty_before if first_part else False))
                first_part = False
                current = []
            current.append(p)
        if current:
            out.append(Row(current, row.empty_before if first_part else False))
    return out


def laid_out(source: str, starts=None) -> str:
    rows = rows_of(source)
    if starts:
        rows = _split_statements(rows, set(starts))
    marked(rows)
    rows = cut(rows)
    out, open_, base, before = [], [], 0, None  # open_: the indent of what each open bracket holds, less one step
    beside = []  # (indent, number of the line, length without its comment) of lines in a row that end with a comment
    for n, row in enumerate(rows):
        first = row.pieces[0]
        inside = open_[-1] + STEP if open_ else 0
        if first.text in CLOSE:
            indent = open_[-1]
        elif first.is_comment:
            asks = before is not None and before.text in ASKS_ON and not before.bar
            after_row = next((r for r in rows[n + 1:] if any(not q.is_comment for q in r.pieces)), None)
            next_first = next((q for q in after_row.pieces if not q.is_comment), None) if after_row else None
            if asks:
                indent = base + STEP
            elif next_first is not None and next_first.text in CLAUSES:
                indent = inside + STEP
            elif next_first is not None and next_first.text == "{" and base > inside:
                indent = base
            elif next_first is not None and next_first.text in GOES_ON and not next_first.unary and next_first.text not in CLOSE:
                indent = base + STEP
            else:
                indent = inside
        else:
            clause = first.text in CLAUSES
            goes_on = before is not None and (first.text in GOES_ON and not first.unary or before.text in ASKS_ON and not before.bar)
            if first.text == "{" and before is not None and before.text not in SIGNS | {",", "{", "(", "["}:
                goes_on = False
            if clause:
                indent = inside + STEP
            elif goes_on:
                indent = base + STEP
            else:
                indent = inside
            if clause or not goes_on:
                base = indent
        if first.text in CLOSE:
            base = indent
        if row.empty_before and out and not (before is not None and before.text == "{" and before is rows[n - 1].pieces[-1]) and first.text not in CLOSE:
            out.append("")
        line = " " * indent + first.text
        for a, b in zip(row.pieces, row.pieces[1:]):
            if b.is_comment:
                if not beside or beside[-1][:2] != (indent, len(out) - 1):
                    beside = []
                beside.append((indent, len(out), len(line)))
            line += gap(a, b) + b.text
        out.append(line)
        if len(row.pieces) > 1 and row.pieces[-1].is_comment:
            margin = max(length for _, _, length in beside)
            for _, at, length in beside:
                out[at] = out[at][:length] + " " * (margin - length) + "  " + out[at][length:].lstrip()
        for i, p in enumerate(row.pieces):
            if p.text in OPEN:
                ends_head = p.text == "{" and all(x.is_comment for x in row.pieces[i + 1:]) and _head(rows, n, indent, base)
                open_.append(base if ends_head else indent)
            elif p.text in CLOSE:
                open_.pop()
        before = next((p for p in reversed(row.pieces) if not p.is_comment), before)
    return "\n".join(out) + "\n" if out else ""


def _head(rows, n, indent, base) -> bool:
    """Does the `{` at the end of this row belong to an `if`, a `for`, .. that began some rows above?"""
    if indent == base:
        return False
    def first_code(row):
        return next((p for p in row.pieces if not p.is_comment), None)
    def last_code(row):
        return next((p for p in reversed(row.pieces) if not p.is_comment), None)
    while True:
        cur = first_code(rows[n])
        prev = n - 1
        while prev >= 0 and first_code(rows[prev]) is None:
            prev -= 1
        if prev < 0:
            break
        prev_last = last_code(rows[prev])
        if cur is not None and cur.text in GOES_ON and not cur.unary or prev_last is not None and prev_last.text in ASKS_ON and not prev_last.bar:
            n = prev
            continue
        break
    cur = first_code(rows[n])
    return cur is not None and cur.text in HEADS


def same(a: str, b: str, path, library=False) -> bool:
    """Are these two texts the same program? Names that the parser makes up tell where they were made."""
    def read(text):
        program = parse_source(text, str(path), library=library)
        kinds = program.generics
        return re.sub(r"__\w+", "__", canonical_json((dataclasses.replace(program, generics=None), *kinds.declared.values(), *kinds.methods.values())))
    return read(a) == read(b)


def formatted(source: str, path) -> str:
    try:
        return _formatted(source, path)
    except RecursionError:
        refuse(f"'{path}' is nested too deeply")


def _formatted(source: str, path) -> str:
    library = Path(path).resolve().parent == LIBRARY
    _program, starts = parse_source_with_starts(source, str(path), library=library)
    out = laid_out(source.removeprefix("\ufeff"), starts)
    try:
        ok = same(source, out, path, library)
    except ParseError:
        ok = False
    if not ok:
        refuse(f"'{path}' is left as it was: laid out it would be another program", "this is a mistake of 'kaelo fmt'", code=ErrorCode.E104_INVALID_SYNTAX)
    return out


def files_of(target: str) -> list[Path]:
    path = Path(target)
    found = sorted(p for p in path.rglob("*.klo") if not any(part.startswith(".") for part in p.relative_to(path).parts)) if path.is_dir() else [path]
    if not found or not found[0].is_file():
        refuse(f"there is no .klo file '{target}'" if not path.is_dir() else f"there is no .klo file in '{target}'")
    return found


def place_of(source: str, name: str) -> tuple[int, int] | None:
    """Where the function `name`, or `Type.name`, begins, with its attributes, and where it ends."""
    found = [Piece(source[a:b], a, b) for a, b in pieces(source) if not source.startswith("#", a)]
    owner, depth, begin = None, 0, None
    for i, p in enumerate(found):
        if begin is None:
            if depth == 0 and p.text in ("struct", "enum", "interface"):
                owner = found[i + 1].text
            here = found[i + 1].text if p.text == "fn" and i + 1 < len(found) else None
            if here and name in ((here,) if depth == 0 else (f"{owner}.{here}",) if depth == 1 else ()):
                while i and found[i - 1].text in ("pub", "mut"):
                    i -= 1
                begin, outside = found[_attributes(found, i)].start, depth
        depth += (p.text in OPEN) - (p.text in CLOSE)
        if begin is not None and p.text == "}" and depth == outside and _one_function(source[begin:p.end], name):
            return begin, p.end
    return None


def _attributes(found, i) -> int:
    """Where the attributes begin that stand in front of piece `i`."""
    while True:
        k = i - 1
        if k > 0 and found[k].text == ")":
            while k > 0 and found[k].text != "(":
                k -= 1
            k -= 1
        if k < 1 or found[k - 1].text != "@":
            return i
        i = k - 1


def _parsed_functions(text: str, name: str):
    owner = name.rpartition(".")[0]
    try:
        program = parse_source(f"struct {owner} {{\n{text}\n}}" if owner else text, "<function>")
    except ParseError:
        return None
    return [m for i in program.impls for m in i.methods] if owner else [
        *program.functions, *(d for d in program.generics.declared.values() if type(d).__name__ == "Function")]


def _one_function(text: str, name: str) -> bool:
    """Is this the whole of one function of that name, and nothing else?"""
    functions = _parsed_functions(text, name)
    return functions is not None and [f.name for f in functions] == [name.rpartition(".")[2]]


def _find_tf(checked, name: str):
    """Locate the TypedFunction for `name` (plain function or `Type.method`) inside `checked`."""
    from syntax.display import plain_name
    from core.types import name_parts
    for canonical, tf in checked.own_functions():
        short = canonical.rpartition("::")[2]
        if short == name or canonical == name or tf.ast.name == name or plain_name(short) == name:
            return canonical, tf
        parts = name_parts(short)
        if tf.is_method:
            if len(parts) >= 2 and f"{parts[0]}.{parts[-1]}" == name:
                return canonical, tf
        elif parts and parts[0] == name:
            return canonical, tf
    return None, None


def _function_node(text: str, name: str):
    """The parsed Function/method node for one function text, or None when it cannot be read."""
    functions = _parsed_functions(text, name)
    last = name.rpartition(".")[2]
    return next((f for f in functions or () if f.name == last), None)


def _contract_parts(node):
    """The parts of a function declaration that replace-fn may not silently change."""
    attributes = canonical_json(tuple(getattr(node, "attributes", ()) or ()))
    requires = tuple(canonical_json(c) for c in node.requires)
    ensures = tuple(canonical_json(c) for c in node.ensures)
    uses = tuple(sorted(node.uses or ()))
    return attributes, requires, ensures, uses


def _broken_lines(report: dict) -> list[str]:
    """Certain contract failures of a check report, own functions and imported ones alike."""
    return [
        f"{fn['name']}: {p['wrong_for']['call']} — {p['wrong_for']['problem']}"
        for fn in report.get("functions", ())
        for kind in ("ensure", "calls")
        for p in fn.get(kind, ())
        if p.get("wrong_for") and p["wrong_for"].get("certain")
    ] + [
        f"{imp['function']}: {imp['wrong_for']['call']} — {imp['wrong_for']['problem']}"
        for imp in report.get("imported_broken", ())
    ]


def replace_fn(ns) -> int:
    """Nothing is written unless the program is right with the new function and contracts stay intact."""
    path = Path(ns.file)
    resolved = path.resolve()
    source = read_source(path)
    try:
        original_bytes = path.read_bytes()
    except OSError:
        original_bytes = None
    if ns.new:
        new = read_source(Path(ns.new))
    else:
        binary = getattr(sys.stdin, "buffer", None)
        if binary is not None:  # stdin is bytes from a pipe: read it as UTF-8, BOM and all, on every Windows language
            try:
                new = binary.read().decode("utf-8-sig")
            except UnicodeDecodeError as wrong:
                refuse(f"the new function is not valid UTF-8 (byte {wrong.start})", "save it as UTF-8")
        else:
            new = sys.stdin.read().removeprefix("\ufeff")
    new = new.strip()
    parse_source(source, str(path))
    place = place_of(source, ns.name)
    if place is None:
        refuse(f"'{path}' has no function '{ns.name}'", "a function of a type is called 'Type.name'; 'kaelo outline' lists them", code=ErrorCode.E205_UNDEFINED_NAME)
    if not _one_function(new, ns.name):
        parse_source(new, "<new function>")
        refuse(f"the new text is not one function '{ns.name}'", f"give 'fn {ns.name.rpartition('.')[2]}(...) {{ ... }}' and nothing else")
    old = source[place[0]:place[1]]
    if not new.startswith("@") and old.startswith("@"):  # who says nothing about them wants to keep them
        found = [Piece(old[a:b], a, b) for a, b in pieces(old)]
        begin = next(p.start for i, p in enumerate(found) if p.text in ("pub", "mut", "fn") and _attributes(found, i) == 0)
        new = old[:begin] + new
    out = formatted(source[:place[0]] + new + source[place[1]:], path)
    allow_change = bool(getattr(ns, "allow_contract_change", False))
    strict = bool(getattr(ns, "strict", False))

    from tools.check import examined
    from tools.obligations import describe_loss, strict_losses

    before_checked = None
    try:
        before_checked = Front(ns.file, ns.project_path, ns.include_dirs).read()
    except Exception:
        before_checked = None
    before_report = (examined(ns.file, ns.project_path, ns.include_dirs, remember=False)
                     if strict and before_checked is not None else None)

    instead[resolved] = out  # the file changes only once all is well; kept on Refused so diagnostics show the candidate line
    after_checked = Front(ns.file, ns.project_path, ns.include_dirs).read()
    if not allow_change:
        old_node, new_node = _function_node(old, ns.name), _function_node(new, ns.name)
        if old_node is not None and new_node is not None:
            changed = _contract_parts(old_node) != _contract_parts(new_node)
        elif before_checked is not None:
            _, old_tf = _find_tf(before_checked, ns.name)
            _, new_tf = _find_tf(after_checked, ns.name)
            changed = old_tf is not None and new_tf is not None and (
                old_tf.requires != new_tf.requires or old_tf.ensures != new_tf.ensures
                or set(old_tf.ast.uses or ()) != set(new_tf.ast.uses or ())
                or repr(old_tf.ast.attributes) != repr(new_tf.ast.attributes))
        else:
            changed = False
        if changed:
            refuse(
                f"contract of '{ns.name}' changed (require, ensure, uses or attributes cannot be silently altered)",
                "keep the existing require/ensure/uses clauses and attributes, or pass --allow-contract-change to change them explicitly",
            )

    # The candidate is validated with the same obligation scope as `kaelo check`: own functions, calls to
    # imported functions with requires, indirect calls and reachable imported contracts (F-001).
    after_report = examined(ns.file, ns.project_path, ns.include_dirs, remember=False)
    if after_report["broken"] or after_report.get("imported_broken"):
        bad = _broken_lines(after_report)
        refuse(
            f"replacement for '{ns.name}' breaks a contract: {bad[0] if bad else 'counterexample found'}",
            "fix the implementation so all contracts hold before replacing",
        )
    if strict:
        if before_report is not None:
            lost = strict_losses(before_report, after_report)
            if lost:
                refuse(
                    f"replacement for '{ns.name}' lost proof of {describe_loss(lost[0])}",
                    "preserve existing proofs under --strict, or omit --strict if an unproven contract is intended",
                )
            before_holes, after_holes = len(before_report.get("holes", ())), len(after_report.get("holes", ()))
            if after_holes > before_holes:
                refuse(
                    f"replacement for '{ns.name}' introduces ??? holes under --strict ({before_holes} -> {after_holes})",
                    "finish the implementation before replacing under --strict, or omit --strict for a draft",
                )
    own = path.with_name(f".{path.name}.{os.getpid()}")
    try:
        own.write_text(out, encoding="utf-8", newline="\n")
        try:
            current_bytes = path.read_bytes()
        except OSError:
            current_bytes = None
        if current_bytes != original_bytes:
            instead.pop(resolved, None)
            refuse(f"'{path}' changed while the replacement was being checked", "run it again with the current file")
        instead.pop(resolved, None)  # success: the candidate is no longer needed for diagnostics
        os.replace(own, path)
    finally:
        own.unlink(missing_ok=True)
    print_json({"ok": True, "file": str(path), "function": ns.name, "diagnostics": []}) if ns.json_mode else print(f"{path}: '{ns.name}' is new")
    return 0


def fmt(ns) -> int:
    changed = []
    for path in files_of(ns.target):
        source = read_source(path)
        out = formatted(source, path)
        if out != source:
            changed.append(str(path))
            if not ns.check:
                path.write_text(out, encoding="utf-8", newline="\n")
    if ns.json_mode:
        print_json({"ok": not (ns.check and changed), "changed": changed, "diagnostics": []})
    else:
        for path in changed:
            print(f"{path}: " + ("is laid out differently" if ns.check else "laid out"))
    return int(ns.check and bool(changed))
