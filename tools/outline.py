"""`kaelo outline`: what each file offers, without the bodies of its functions."""
from __future__ import annotations

import json
from pathlib import Path

from core.tree import render
from core.diagnostics import Diagnostic, ErrorCode, ParseError
from syntax.modules import read_source
from syntax.display import signature
from syntax.parser import parse_source
from syntax.types import shown
from tools.report import Refused, print_json


def _function(fn) -> dict:
    return {"name": fn.name, "pub": fn.is_pub, "signature": signature(fn), "uses": list(fn.uses or ()),
            "require": [render(c) for c in fn.requires], "ensure": [render(c) for c in fn.ensures]}


def _fields(items) -> list:
    return [[f.name, shown(f.type)] for f in items]


def outline_file(path: Path) -> dict:
    program = parse_source(read_source(path), str(path))
    declared = list(program.generics.declared.values())
    methods = {impl.target: impl.methods for impl in (*program.impls, *program.generics.methods.values())}

    def of(kind, plain):
        return sorted((*plain, *(d for d in declared if type(d).__name__ == kind)), key=lambda d: d.span.line)
    return {
        "file": str(path),
        "imports": [{"path": i.path, "name": i.alias} for i in program.imports],
        "constants": [{"name": c.name, "pub": c.is_pub, "value": render(c.value)} for c in program.constants],
        "structs": [{"name": s.name, "pub": s.is_pub, "interfaces": list(s.interfaces), "fields": _fields(s.fields),
                     "functions": [_function(m) for m in methods.get(s.name, ())]} for s in of("StructDecl", program.structs)],
        "enums": [{"name": e.name, "pub": e.is_pub, "variants": [[v.name, [shown(t) for t in v.payload]] for v in e.variants],
                   "functions": [_function(m) for m in methods.get(e.name, ())]} for e in of("EnumDecl", program.enums)],
        "interfaces": [{"name": i.name, "pub": i.is_pub, "functions": [_function(m) for m in i.methods]} for i in program.interfaces],
        "functions": [_function(f) for f in of("Function", program.functions)],
    }


def collect_outline(target: str | Path) -> tuple[dict | None, list[Diagnostic]]:
    p = Path(target)
    files = sorted(p.rglob("*.klo")) if p.is_dir() else [p] if p.is_file() else None
    if files is None:
        return None, [Diagnostic(ErrorCode.E104_INVALID_SYNTAX, f"there is no file or folder '{target}'")]
    try:
        modules = [outline_file(f) for f in files]
    except ParseError as exc:
        return None, [exc.diagnostic]
    source = sum(f.stat().st_size for f in files)
    size = len(json.dumps(modules, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    return {"ok": True, "root": str(p), "modules": modules, "source_bytes": source, "outline_bytes": size}, []


def format_outline_human(payload: dict) -> str:
    lines = []

    def functions(found, indent):
        for f in found:
            lines.append(indent + f["signature"])
            lines.extend(f"{indent}  {word} {clause}" for word in ("require", "ensure") for clause in f[word])
    for m in payload["modules"]:
        lines.append(f"// {m['file']}")
        lines += [f"import \"{i['path']}\"" + f" as {i['name']}" * (i["name"] != Path(i["path"]).stem) for i in m["imports"]]
        lines += ["pub " * c["pub"] + f"const {c['name']} = {c['value']}" for c in m["constants"]]
        for s in m["structs"]:
            after = ": " + ", ".join(s["interfaces"]) if s["interfaces"] else ""
            lines.append("pub " * s["pub"] + f"struct {s['name']}{after} {{ " + ", ".join(f"{n}: {t}" for n, t in s["fields"]) + " }")
            functions(s["functions"], "  ")
        for e in m["enums"]:
            parts = ", ".join(v + (f"({', '.join(held)})" if held else "") for v, held in e["variants"])
            lines.append("pub " * e["pub"] + f"enum {e['name']} {{ {parts} }}")
            functions(e["functions"], "  ")
        for i in m["interfaces"]:
            lines.append("pub " * i["pub"] + f"interface {i['name']}")
            functions(i["functions"], "  ")
        functions(m["functions"], "")
    return "\n".join(lines)


def outline(ns) -> int:
    found, wrong = collect_outline(ns.target)
    if wrong:
        raise Refused(wrong)
    print_json(found) if ns.json_mode else print(format_outline_human(found))
    return 0
