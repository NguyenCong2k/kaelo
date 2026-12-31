"""kaelo build --cert, and kaelo cert: what a built file promises, and whether that is so.

The note next to a library says what it uses (files, other programs, C), what is proven of it, and from which source and how
it was made. Nobody has to believe the note: the same source always gives the same bytes, so `kaelo cert` builds the library
again and compares. Without the source it can only say whether this is the file that the note is about.
"""
from __future__ import annotations

import contextlib
import io
import json
import os
import tempfile
from hashlib import sha256
from pathlib import Path

from core.clang import clang, digest
from core.diagnostics import ErrorCode
from core.tree import UnsafeStmt, walk
from extensions.registry import build_default_registry
from sema.facts.effects import effects
from sema.names.prelude import UNIT
from syntax.c_header import Header
from tools.prove import Prover
from tools.report import print_json, refuse
from tools.tests import compiler

# the options that decide what is in the file
SAYS_HOW = ("target", "cpu", "emit", "fast", "keep_ensure", "keep_contracts", "bindgen", "debug_traps", "no_heap_stats", "unchecked_entry",
            "enable_exts", "disable_exts", "libs")
FILES, FOLDERS = ("link_files",), ("include_dirs", "search_dirs")


def says_how(registry=None) -> tuple[str, ...]:
    return SAYS_HOW + (registry or build_default_registry()).cert_options()


def note_of(out: Path) -> Path:
    return out.with_name(out.name + ".cert.json")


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
    typed, found, prover, here = checked.typed, effects(checked.typed), Prover(checked.typed), out.resolve().parent

    def place(path):
        """Seen from where the note lies, so that it does not say where on this machine."""
        try:
            return Path(os.path.relpath(Path(path).resolve(), here)).as_posix()
        except ValueError:  # another drive
            refuse(f"'{path}' lies on another drive than '{out}'", "build it on the same one: the note says where the source is, seen from there")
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
    return {
        "format": 2, "file": out.name, "sha256": sha256(out.read_bytes()).hexdigest(),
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


def options(how: dict) -> list[str]:
    """The words of a command line for what a note says. It goes through the parser again: a note may come from anybody."""
    from tools.cli import parser
    known = {x.dest: x for x in parser()._subparsers._group_actions[0].choices["build"]._actions}
    out = []
    for name, value in how.items():
        flag, takes = known[name].option_strings[-1], known[name].nargs != 0
        for x in value if isinstance(value, list) else [value]:
            if takes != isinstance(x, str) or not takes and x is not True:
                refuse(f"the note says {name} = {x!r}, and there is no such way to build")
            out.append(flag if not takes else f"{flag}={x}" if flag.startswith("--") else flag + x)
    return out


def again(says: dict, note: Path) -> dict:
    """Builds it once more, and says what there is to say about that."""
    from tools.build import build
    from tools.cli import parser
    here, how = note.resolve().parent, {name: value for name, value in says["built"]["how"].items() if name in says_how() + FILES + FOLDERS}
    how |= {name: [str(here / x) for x in how[name]] for name in FILES + FOLDERS if name in how}
    source = here / says["built"]["from"]
    with tempfile.TemporaryDirectory(prefix="kaelo-cert-", dir=here) as tmp:  # beside the note, so that the source lies where it says
        ns = parser().parse_args(["build", str(source), "-o", str(Path(tmp) / says["file"]), "--cert", *options(how)])
        ns.with_test = None  # to look at a file must not run what is in it
        with contextlib.redirect_stdout(io.StringIO()):
            build(ns)
        now = json.loads(note_of(Path(ns.out)).read_text(encoding="utf-8"))

    def moved(path):  # it was seen from that folder
        return Path(os.path.relpath((Path(tmp) / path).resolve(), here)).as_posix()
    now["sources"] = {moved(f): is_now for f, is_now in now["sources"].items()}
    now["unsafe"] = sorted(f"{moved(x.rpartition(':')[0])}:{x.rpartition(':')[2]}" for x in now["unsafe"])
    return now


def cert(ns) -> int:
    note = Path(ns.file)
    note = note if note.name.endswith(".cert.json") else note_of(note)
    try:
        says = json.loads(note.read_text(encoding="utf-8"))
        known = says["format"] == 2 and Path(says["file"]).name == says["file"]
        built = note.parent / says["file"]
        same = known and sha256(built.read_bytes()).hexdigest() == says["sha256"]
        sources = says["sources"].items()
    except OSError as wrong:
        refuse(f"cannot read '{wrong.filename}': {wrong.strerror}", "'kaelo build --cert' writes such a note next to what it builds")
    except (ValueError, KeyError, TypeError, AttributeError):
        known = False
    if not known:
        refuse(f"'{note}' is not a note of 'kaelo build --cert'")
    if not same:
        refuse(f"'{built.name}' is not the file that the note is about", "build it again, or get both from where they come from", code=ErrorCode.E402_CODEGEN_ERROR)
    here = note.parent
    missing = [f for f, _ in sources if not (here / f).is_file()]
    changed = [f for f, was in sources if f not in missing and sha256((here / f).read_bytes()).hexdigest() != was]
    differs = []
    if not missing and not changed:
        now = again(says, note)
        differs = [key for key in ("uses", "functions", "unsafe", "sources") if now[key] != says[key]]
        other = any(now["built"][x] != says["built"][x] for x in ("compiler", "clang"))
        if now["sha256"] != says["sha256"]:
            differs.append("compiler" if other and not differs else "sha256")
    proven = not missing and not changed and not differs
    if ns.json_mode:
        print_json({"ok": proven, "file": str(built), "missing": missing, "changed": changed, "differs": differs, "says": says, "diagnostics": []})
        return int(not proven)
    print(f"{built.name}: this is the file that the note is about")
    if proven:
        print("  built again from its source: the same file, and all of this is so")
    elif missing or changed:
        print(f"  not checked, because the source is {'not here' if missing else 'not what it was'}: {', '.join(missing or changed)}")
    elif differs == ["compiler"]:
        print("  another version of Kaelo or clang built it, and this one makes other bytes; what the note says of the source is so")
    else:
        print(f"  its source gives something else: {', '.join(differs)}")
    print("  uses " + (", ".join(says["uses"]) or "nothing but memory and the processor") + (f"; 'unsafe' at {', '.join(says['unsafe'])}" if says["unsafe"] else ""))
    for f in says["functions"]:
        print(f"  {f['signature']}" + (f"  (uses {', '.join(f['uses'])})" if f["uses"] and " uses " not in f["signature"] else ""))
        for text in f["require"]:
            print(f"    asks for: {text}")
        for p in f["ensure"]:
            reason = p.get("reason", "proven" if p["proven"] else "not_proven")
            if p["proven"] and reason == "vacuous_require":
                print(f"    vacuously proven (contradictory require): ensure {p['text']}")
            elif p["proven"] and reason == "unreachable_return":
                print(f"    vacuously proven (never returns normally): ensure {p['text']}")
            else:
                print(f"    {'proven' if p['proven'] else 'not proven'}: ensure {p['text']}")
        for text in f["not_shown"]:
            print(f"    not proven: {text}")
    if says["built"]["how"].get("unchecked_entry"):
        print("  built with --unchecked-entry: nobody looks whether a caller keeps what a function asks for")
    return int(not proven)
