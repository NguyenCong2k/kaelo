"""How a command says that something is wrong."""
from __future__ import annotations

import json
import math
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


def _json_safe(x):
    if isinstance(x, float) and not math.isfinite(x):
        return "nan" if math.isnan(x) else "inf" if x > 0 else "-inf"
    if isinstance(x, list):
        return [_json_safe(y) for y in x]
    if isinstance(x, tuple):
        return [_json_safe(y) for y in x]
    if isinstance(x, dict):
        return {k: _json_safe(v) for k, v in x.items()}
    return x


def print_json(answer: dict):
    print(json.dumps(_json_safe(answer), ensure_ascii=False, indent=2, allow_nan=False))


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
