"""Compare check decisions recorded by two builds (`kaelo decisions before.json after.json`)."""
from __future__ import annotations

import json
from pathlib import Path

from core.decisions import compare_reports
from tools.report import print_json, refuse


def _report(path: str) -> dict:
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
    except OSError as wrong:
        refuse(f"cannot read '{wrong.filename}': {wrong.strerror}",
               "pass a 'kaelo build --json' report or a .cert.json note")
    except ValueError:
        refuse(f"'{path}' is not JSON",
               "pass a 'kaelo build --json' report or a .cert.json note")
    if isinstance(data, dict) and isinstance(data.get("check_decisions"), dict):
        return data["check_decisions"]
    if isinstance(data, dict) and isinstance(data.get("checks"), list):
        return data
    refuse(f"'{path}' has no check_decisions report",
           "build with 'kaelo build --json' or 'kaelo build --cert' to record decisions")


def compare(ns) -> int:
    result = compare_reports(_report(ns.before), _report(ns.after))
    if ns.json_mode:
        print_json(result)
        return 0
    for change in result["changes"]:
        before, after = change["before"], change["after"]
        print(f"{change['function']}:{change['line']}: {change['kind']} {change['text']}: "
              f"{change['classification']} ({before['outcome']}/{before['reason']} -> "
              f"{after['outcome']}/{after['reason']})")
        print(f"  {change['detail']}")
    for item in result["unmatched_before"]:
        print(f"{item['function']}:{item['line']}: {item['kind']} {item['text']}: unmatched before "
              f"({item['reason']})")
    for item in result["unmatched_after"]:
        print(f"{item['function']}:{item['line']}: {item['kind']} {item['text']}: unmatched after "
              f"({item['reason']})")
    print(f"{result['unchanged']} unchanged, {len(result['changes'])} changed, "
          f"{len(result['unmatched_before'])} unmatched before, {len(result['unmatched_after'])} unmatched after")
    return 0
