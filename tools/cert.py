"""kaelo cert: verify what a built file promises against its `.cert.json` note and source."""
from __future__ import annotations

import contextlib
import io
import json
import os
import tempfile
from hashlib import sha256
from pathlib import Path

from core.diagnostics import ErrorCode
from tools.build import build
from tools.cert_note import FILES, FOLDERS, note_of, says_how
from tools.cli import parser
from tools.report import print_json, refuse


def options(how: dict) -> list[str]:
    """The words of a command line for what a note says. It goes through the parser again: a note may come from anybody."""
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
    here, how = note.resolve().parent, {name: value for name, value in says["built"]["how"].items() if name in says_how() + FILES + FOLDERS + ("project_path",)}
    how |= {name: [str(here / x) for x in how[name]] for name in FILES + FOLDERS if name in how}
    if "project_path" in how:
        if not isinstance(how["project_path"], str):
            refuse(f"the note says project_path = {how['project_path']!r}, and there is no such way to build")
        how["project_path"] = str(here / how["project_path"])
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


def _comparable_functions(now_fns: list[dict], old_fns: list[dict]) -> tuple[list[dict], list[dict]]:
    """Normalize legacy format-2 notes that omitted `reason` on `ensure` entries."""
    ensures = [p for f in old_fns for p in f.get("ensure", ())]
    if not ensures or any("reason" in p for p in ensures):
        return now_fns, old_fns

    def strip(fns):
        return [{**f, "ensure": [{k: v for k, v in p.items() if k != "reason"} for p in f.get("ensure", ())]} for f in fns]
    return strip(now_fns), strip(old_fns)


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
        now_fns, says_fns = _comparable_functions(now["functions"], says["functions"])
        now_cmp, says_cmp = {**now, "functions": now_fns}, {**says, "functions": says_fns}
        keys = ["uses", "functions", "unsafe", "sources"]
        if "check_decisions" in says:
            keys.append("check_decisions")
        differs = [key for key in keys if now_cmp.get(key) != says_cmp.get(key)]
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
