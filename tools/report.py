"""How a command says that something is wrong."""
from __future__ import annotations

import json
from pathlib import Path

from core.diagnostics import Diagnostic, ErrorCode, ParseError
from syntax.modules import read_source


class Refused(Exception):
    """The command stops here. `more` goes into the JSON answer."""
    def __init__(self, diagnostics, **more):
        self.diagnostics = [diagnostics] if isinstance(diagnostics, Diagnostic) else list(diagnostics)
        self.more = more


def refuse(message: str, fix: str | None = None, code: str = ErrorCode.E104_INVALID_SYNTAX, span=None):
    raise Refused(Diagnostic(code, message, span=span, suggested_fix=fix))


def print_json(answer: dict):
    print(json.dumps(answer, ensure_ascii=False, indent=2))


def print_diagnostic(d: Diagnostic, file=None):
    where = f" {d.span.file}:{d.span.line}:{d.span.col}" if d.span else ""
    print(f"{'warning' if d.severity == 'warning' else 'error'}[{d.code}]{where}: {d.message}", file=file)
    line = _source_line(d.span) if d.span else None
    if line:
        print(line, file=file)
    if d.suggested_fix:
        print(f"  fix: {d.suggested_fix}", file=file)


def _source_line(span) -> str | None:
    """The line an error points at, with a marker under the exact place."""
    try:
        line = read_source(Path(span.file)).split("\n")[span.line - 1].rstrip()
    except (ParseError, IndexError):
        return None
    width = max(1, min(span.length, len(line) - span.col + 1))
    lead = "".join("\t" if c == "\t" else " " for c in line[:span.col - 1])
    return f"  | {line}\n  | {lead}{'^' * width}"
