"""Writing `.cert.json` notes and collecting the source files of a build."""
from __future__ import annotations

import json
import os
from hashlib import sha256
from pathlib import Path

from core.clang import clang, digest
from core.tree import UnsafeStmt, walk
from extensions.registry import build_default_registry
from sema.facts.effects import effects
from sema.names.prelude import UNIT
from syntax.c_header import Header
from tools.compile import compiler
from tools.prove import Prover
from tools.report import refuse

# the options that decide what is in the file
SAYS_HOW = ("target", "cpu", "emit", "fast", "keep_ensure", "keep_contracts", "bindgen", "debug_traps", "no_heap_stats", "unchecked_entry",
            "enable_exts", "disable_exts", "libs")
FILES, FOLDERS = ("link_files",), ("include_dirs", "search_dirs")


def says_how(registry=None) -> tuple[str, ...]:
    return SAYS_HOW + (registry or build_default_registry()).cert_options()


def note_of(out: Path) -> Path:
    return out.with_name(out.name + ".cert.json")


def trust_root(folder: Path) -> Path:
    """Where a note lying in `folder` may look: the project that holds it, or that folder alone."""
    here = Path(folder).resolve()
    for above in (here, *here.parents):
        if (above / "kaelo.toml").is_file():
            return above
    return here


def headers(units, folders, target) -> list[str]:
    """The C headers that these files import, with all that those include. Not what belongs to the system: that is another one on each machine."""
    asked = [(Path(u.path).parent / b.path, Path(b.target_path)) for u in units for b in u.imports if b.path.endswith(".h")]
    own = [*(there.parent for beside, there in asked if beside.is_file()), *(Path(f).resolve() for f in folders)]
    found = dict.fromkeys(there for _, there in asked)
    return [f for there in found for f in (str(there), *Header(str(there), there.parent, folders, target).table["files"]) if any(Path(f).resolve().is_relative_to(d) for d in own)]


def sources(checked, ns) -> list[str]:
    """Every file of the user that this program is made from."""
    units = [u for u in checked.typed.namespace.units if u.unit_id != UNIT and Path(u.path).is_file()]
    own, project = [u for u in units if not u.path.endswith(".h")], checked.front.project
    files = [*(u.path for u in own), *headers(own, checked.front.include_dirs, ns.target), *ns.link_files, *(project.files if project else ()), *([project.toml_path] if project else ()),
             *(c for u in units if u.path.endswith(".h") and (c := Path(u.path).with_suffix(".c")).is_file())]
    return list(dict.fromkeys(map(str, files)))


def written(program) -> tuple:
    """Everything that stands in a file, with the functions and methods that have type parameters."""
    generics = program.generics
    return (program, *generics.declared.values(), *(m for impl in generics.methods.values() for m in impl.methods)) if generics else (program,)


def certificate(checked, ns, out: Path, made: dict) -> dict:
    """What there is to say about `out`, which was just built: of what the file itself offers, and of whatever others can call in the library."""
    typed, found, prover, here = checked.typed, effects(checked.typed), Prover(checked.typed, checked=not ns.fast), out.resolve().parent
    root = Path(ns.cert_root) if getattr(ns, "cert_root", None) else trust_root(here)

    def place(path):
        """Seen from where the note lies, so that it does not say where on this machine."""
        there = Path(path).resolve()
        try:
            seen = Path(os.path.relpath(there, here)).as_posix()
        except ValueError:  # another drive
            refuse(f"'{path}' lies on another drive than '{out}'", "build it on the same one: the note says where the source is, seen from there")
        if not there.is_relative_to(root):
            refuse(f"'{path}' lies outside '{root}', so a note there could not reach it", "build it beside its source or inside a project, or leave out --cert")
        return seen
    functions = []
    own = dict(checked.own_functions())
    for name, tf in {**own, **typed.functions}.items():
        if any(a.name == "export_c" for a in tf.ast.attributes) or name in own and (tf.is_pub or tf.ast.name == "main"):
            promises, calls = prover.promises(name)
            functions.append({"name": name, "signature": tf.signature_text, "uses": sorted(found[name]), "require": list(tf.requires),
                              "ensure": [{"text": p.text, "proven": p.proven, "reason": p.reason or ("proven" if p.proven else "not_proven")} for p in promises],
                              "not_shown": list(dict.fromkeys(p.text for p in calls if not p.proven))})
    units = [u for u in typed.namespace.units if u.unit_id != UNIT and Path(u.path).is_file() and not u.path.endswith(".h")]
    project = checked.front.project
    how = {name: value for name in says_how(checked.front.registry) if (value := getattr(ns, name, None)) not in (None, False, [])}
    how |= checked.front.registry.cert_how(ns, checked.context, made, checked.active)
    how |= {name: [place(x) for x in getattr(ns, name)] for name in FILES + FOLDERS if getattr(ns, name)}
    if getattr(ns, "project_path", None):  # an explicit project manifest is part of how this build was made
        how["project_path"] = place(ns.project_path)
    return {
        "format": 2, "file": out.name, "sha256": sha256(out.read_bytes()).hexdigest(),
        "check_decisions": made.get("check_decisions", {"format": 1, "checks": []}),
        "uses": sorted(set().union(*(f["uses"] for f in functions))),
        "unsafe": sorted(f"{place(u.path)}:{x.span.line}" for u in units for x in walk(written(u.program)) if getattr(x, "unsafe", isinstance(x, UnsafeStmt))),
        "functions": functions,
        "built": {"from": place(checked.front.path if not checked.front.is_project else project.toml_path), "how": how, "compiler": compiler(), "clang": digest(Path(clang()).read_bytes())},
        "sources": {place(f): sha256(Path(f).read_bytes()).hexdigest() for f in sources(checked, ns)},
    }


def write(checked, ns, out: Path, made: dict) -> Path:
    note = note_of(out)
    note.write_text(json.dumps(certificate(checked, ns, out, made), indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    return note
