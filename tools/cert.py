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
from tools.cert_note import FILES, FOLDERS, note_of, says_how, trust_root
from tools.cli import parser
from tools.report import print_json, refuse


def _inside(here: Path, root: Path, value, what: str) -> Path:
    """A path a note speaks of, seen from `here`, within what the note may reach: nothing outside of it is read."""
    if not isinstance(value, str) or "\x00" in value:
        refuse(f"the note says {what} = {value!r}, and there is no such way to build")
    try:
        path = (here / value).resolve()
    except (OSError, ValueError):
        refuse(f"the note says {what} = {value!r}, and there is no such file or folder")
    if not path.is_relative_to(root):
        refuse(f"the note says {what} = {value!r}, which lies outside '{root}'", "a note reaches only the folder it lies in, or the project around it")
    return path


def options(how: dict) -> list[str]:
    """The words of a command line for what a note says. It goes through the parser again: a note may come from anybody."""
    known = {x.dest: x for x in parser()._subparsers._group_actions[0].choices["build"]._actions}
    out = []
    for name, value in how.items():
        if name not in known:
            refuse(f"the note says {name} = {value!r}, and there is no such way to build")
        flag, takes = known[name].option_strings[-1], known[name].nargs != 0
        for x in value if isinstance(value, list) else [value]:
            if takes != isinstance(x, str) or not takes and x is not True:
                refuse(f"the note says {name} = {x!r}, and there is no such way to build")
            if takes and known[name].choices is not None and x not in known[name].choices:
                refuse(f"the note says {name} = {x!r}, and there is no such way to build")
            out.append(flag if not takes else f"{flag}={x}" if flag.startswith("--") else flag + x)
    return out


def again(says: dict, note: Path, root: Path) -> dict:
    """Builds it once more, and says what there is to say about that."""
    here = note.resolve().parent
    how = {name: value for name, value in says["built"]["how"].items() if name in says_how() + FILES + FOLDERS + ("project_path",)}
    for name in FILES + FOLDERS:
        if name in how:
            value = how[name]
            if not isinstance(value, list) or not all(isinstance(x, str) for x in value):
                refuse(f"the note says {name} = {value!r}, and there is no such way to build")
            how[name] = [str(_inside(here, root, x, name)) for x in value]
    if "project_path" in how:
        how["project_path"] = str(_inside(here, root, how["project_path"], "project_path"))
    source = _inside(here, root, says["built"]["from"], "from")
    with tempfile.TemporaryDirectory(prefix="kaelo-cert-", dir=here) as tmp:  # beside the note, so that the source lies where it says
        words = ["build", str(source), "-o", str(Path(tmp) / says["file"]), "--cert", *options(how)]
        with contextlib.redirect_stderr(io.StringIO()):
            try:
                ns = parser().parse_args(words)
            except SystemExit:
                refuse("the note says how this was built in a way that can no longer be built")
        ns.with_test = None  # to look at a file must not run what is in it
        with contextlib.redirect_stdout(io.StringIO()):
            build(ns)
        now = json.loads(note_of(Path(ns.out)).read_text(encoding="utf-8"))

    def moved(path):  # it was seen from that folder
        return Path(os.path.relpath((Path(tmp) / path).resolve(), here)).as_posix()
    now["sources"] = {moved(f): is_now for f, is_now in now["sources"].items()}
    now["unsafe"] = sorted(f"{moved(x.rpartition(':')[0])}:{x.rpartition(':')[2]}" for x in now["unsafe"])
    return now


def _texts(x) -> bool:
    return isinstance(x, list) and all(isinstance(v, str) for v in x)


def _is_note(says) -> bool:
    """Whether what was read has the shape of a note, before any of it is believed."""
    if not isinstance(says, dict):
        return False
    name, built, sources, functions = says.get("file"), says.get("built"), says.get("sources"), says.get("functions")
    if not (type(says.get("format")) is int and says["format"] == 2 and isinstance(name, str) and name not in ("", ".", "..")
            and Path(name).name == name and isinstance(says.get("sha256"), str)
            and isinstance(sources, dict) and all(isinstance(k, str) and isinstance(v, str) for k, v in sources.items())
            and _texts(says.get("uses")) and _texts(says.get("unsafe"))
            and isinstance(built, dict) and isinstance(built.get("how"), dict)
            and all(isinstance(built.get(k), str) for k in ("from", "compiler", "clang"))
            and isinstance(functions, list)):
        return False
    for f in functions:
        if not (isinstance(f, dict) and isinstance(f.get("name"), str) and isinstance(f.get("signature"), str)
                and _texts(f.get("uses")) and _texts(f.get("require")) and _texts(f.get("not_shown")) and isinstance(f.get("ensure"), list)):
            return False
        for p in f["ensure"]:
            if not (isinstance(p, dict) and isinstance(p.get("text"), str) and isinstance(p.get("proven"), bool)
                    and ("reason" not in p or isinstance(p["reason"], str))):
                return False
    return True


def _comparable_functions(now_fns: list[dict], old_fns: list[dict]) -> tuple[list[dict], list[dict]]:
    """Normalize legacy format-2 notes that omitted `reason` on `ensure` entries."""
    ensures = [p for f in old_fns for p in f.get("ensure", ())]
    if not ensures or any("reason" in p for p in ensures):
        return now_fns, old_fns

    def strip(fns):
        return [{**f, "ensure": [{k: v for k, v in p.items() if k != "reason"} for p in f.get("ensure", ())]} for f in fns]
    return strip(now_fns), strip(old_fns)


_LEGACY_ENSURE_FIELDS = ("status", "proof", "proof_reason", "sema_proof", "reason", "explanation")
_LEGACY_EVIDENCE_KEYS = ("plan_proof_reason", "plan_content_proof")


def _comparable_decisions(now: dict | None, old: dict | None) -> tuple[dict | None, dict | None]:
    """Normalize notes whose ensure decisions predate the prover reason and proof state fields."""
    checks = old.get("checks") if isinstance(old, dict) else None
    legacy = isinstance(checks, list) and any(
        isinstance(entry, dict) and entry.get("kind") == "ensure" and "proof_reason" not in entry
        for entry in checks)
    if not legacy:
        return now, old

    def normalized(report):
        if not isinstance(report, dict) or not isinstance(report.get("checks"), list):
            return report
        entries = []
        for entry in report["checks"]:
            if not isinstance(entry, dict) or entry.get("kind") != "ensure":
                entries.append(entry)
                continue
            entry = {k: v for k, v in entry.items() if k not in _LEGACY_ENSURE_FIELDS}
            evidence = entry.get("evidence")
            if isinstance(evidence, dict):
                entry["evidence"] = {k: v for k, v in evidence.items() if k not in _LEGACY_EVIDENCE_KEYS}
            assumptions = entry.get("assumptions")
            if isinstance(assumptions, list):
                entry["assumptions"] = [
                    fact for fact in assumptions
                    if not (isinstance(fact, str) and fact.startswith(tuple(k + "=" for k in _LEGACY_EVIDENCE_KEYS)))]
            entries.append(entry)
        return {**report, "checks": entries}
    return normalized(now), normalized(old)


def cert(ns) -> int:
    note = Path(ns.file)
    note = note if note.name.endswith(".cert.json") else note_of(note)
    try:
        says = json.loads(note.read_text(encoding="utf-8"))
        known = _is_note(says)
        built = note.parent / says["file"] if known else note
        same = known and sha256(built.read_bytes()).hexdigest() == says["sha256"]
    except OSError as wrong:
        refuse(f"cannot read '{wrong.filename}': {wrong.strerror}", "'kaelo build --cert' writes such a note next to what it builds")
    except (ValueError, KeyError, TypeError, AttributeError):
        known = False
    if not known:
        refuse(f"'{note}' is not a note of 'kaelo build --cert'")
    if not same:
        refuse(f"'{built.name}' is not the file that the note is about", "build it again, or get both from where they come from", code=ErrorCode.E402_CODEGEN_ERROR)
    here = note.resolve().parent
    root = trust_root(here)
    if getattr(ns, "root", None):
        root = Path(ns.root).resolve()
        if not root.is_dir():
            refuse(f"'{ns.root}' is not a folder", "name the folder that holds the source the note speaks of")
    entries = [(f, was, _inside(here, root, f, "sources")) for f, was in says["sources"].items()]
    missing = [f for f, _, path in entries if not path.is_file()]
    changed = []
    for f, was, path in entries:
        if f in missing:
            continue
        try:
            digest = sha256(path.read_bytes()).hexdigest()
        except OSError:
            digest = None
        if digest != was:
            changed.append(f)
    differs = []
    if not missing and not changed:
        now = again(says, note, root)
        now_fns, says_fns = _comparable_functions(now["functions"], says["functions"])
        now_cmp, says_cmp = {**now, "functions": now_fns}, {**says, "functions": says_fns}
        keys = ["uses", "functions", "unsafe", "sources"]
        if "check_decisions" in says:
            now_cd, says_cd = _comparable_decisions(now.get("check_decisions"), says.get("check_decisions"))
            now_cmp = {**now_cmp, "check_decisions": now_cd}
            says_cmp = {**says_cmp, "check_decisions": says_cd}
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
