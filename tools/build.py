"""kaelo build: a checked program becomes LLVM text, an object, a library or a program."""
from __future__ import annotations

from pathlib import Path

from core.diagnostics import Diagnostic, ErrorCode
from sema.types.holes import holes_of
from tools.bindgen import generate_bindings
from tools.cert_note import sources, write
from tools.compile import KINDS, compile_program, suffix
from tools.front import Front
from tools.report import Refused, print_json, refuse


def build(ns) -> int:
    if ns.cert and (ns.debug or ns.sanitize):
        refuse("--cert is for what others get, not for a build with --debug or --sanitize", "leave them out: such a file holds the names of folders of this machine, so nobody can build it again")
    front = Front(ns.file, ns.project_path, ns.include_dirs)
    project, target = front.project, ns.target  # --project applies to a single file as well as to a project entry
    profile = "debug" if ns.debug else "release"
    ext_enable, ext_disable, ext_options = front.registry.prepare_build(ns, profile, project)
    if ns.with_test is not None and (ns.with_test or project and project.test_before_release and profile == "release"):  # None: nothing of the project may run
        from tools import tests
        answer = tests.run(front, None if front.is_project else front.path, auto=False)
        if not answer["ok"]:
            if not ns.json_mode:
                tests.show(answer)
            raise Refused(Diagnostic(ErrorCode.E402_CODEGEN_ERROR, f"nothing is built: {answer['failed']} test(s) failed"), test_results=answer)
    out = Path(ns.out) if ns.out else project.default_output_path(profile, target) if project else None
    checked = front.read(mode=profile, target=target, enable=[*ns.enable_exts, *ext_enable],
                         disable=[*ns.disable_exts, *ext_disable], **ext_options,
                         out_path=str(out or Path(front.path).with_suffix("")))
    if holes := profile == "release" and holes_of(checked.typed, checked.program):
        refuse(f"{checked.path}:{holes[0]['line']}: this part is not written yet", "'kaelo check' says what belongs there; 'kaelo build --debug' builds it all the same",
               code=ErrorCode.E236_NOT_WRITTEN_YET)
    is_program = "main" in checked.typed.functions
    kind = ns.emit or (KINDS.get(out.suffix) if ns.out else None) or (project.emit if project else "exe" if is_program else "dll")
    if kind == "exe" and not is_program:
        refuse("a program needs a 'main'", "write 'fn main() { ... }', or build a library with --emit=dll")
    if ns.emit and not ns.out and out is not None:
        out = out.with_suffix(suffix(kind, target))
    out = out or Path(front.path).with_suffix(suffix(kind, target))
    languages = [x for x in ("cs", "py") if x in (ns.bindgen.split(",") if ns.bindgen else project.bindgen_targets if project else ())]
    if ns.bindgen and len(languages) != len(set(ns.bindgen.split(","))):
        refuse(f"no bindings for '{ns.bindgen}'", "write --bindgen=py, --bindgen=cs or --bindgen=py,cs")
    counted = project.heap_stats if project else None  # counting every allocation is for tests; a finished program does not pay for it
    cpu = ns.cpu or (project.build_cpu if project and not (target.endswith("arm64") and project.build_cpu == "avx2") else None)
    heap_stats = ns.sanitize == "address" or not ns.no_heap_stats and (counted if counted is not None else kind != "exe" or profile == "debug")
    try:
        made = compile_program(checked, out, kind, target=target, cpu=cpu, profile=profile, fast=ns.fast, heap_stats=heap_stats, sanitize=ns.sanitize,
                               check_entry=not ns.unchecked_entry, keep_contracts=ns.keep_contracts, keep_ensure=ns.keep_ensure,
                               debug_traps=ns.debug_traps,
                               with_bindings=bool(languages),
                               link=(ns.search_dirs, ns.libs, ns.link_files))
        if languages:
            base = project.bindgen_output_base() if project and not ns.bindgen else out.with_suffix("")
            base.parent.mkdir(parents=True, exist_ok=True)
            library = out.name if kind in ("dll", "so") else out.with_suffix(suffix("dll", target)).name
            abi_session = checked.context.metadata.get("abi_session") or {"enabled": False}
            made["bindgen"] = generate_bindings(checked.typed, base, library, languages, gate_info=abi_session,
                                                target=target, takes_stops=made["takes_stops"])
    except ValueError as wrong:  # what a function takes or gives has no form in that language
        refuse(str(wrong), code=ErrorCode.E402_CODEGEN_ERROR)
    context = checked.context
    answer = {
        "ok": True, "file": front.path, "out": str(out), "emit": kind, "profile": profile, "target": target, "cpu": made["cpu"],
        "heap_stats": heap_stats, **made,
        "gpu": context.metadata.get("gpu_info"), "extensions": {"active": [e.name for e in checked.active], "hook_trace": context.hook_trace},
        "functions": [{"name": n, "signature": f.signature_text, "contract_hash": f.contract_hash} for n, f in checked.own_functions()],
        "diagnostics": [],
    }
    if ns.cert:
        answer["cert"] = str(write(checked, ns, out, made))
    if ns.json_mode:
        print_json(answer | {"sources": [str(Path(f).resolve()) for f in sources(checked, ns)]})
        return 0
    for key, field, flag in (("not_proven", "ensure", "--keep-ensure"), ("unproven_calls", "require", "--keep-contracts")):
        seen = dict.fromkeys((p["file"], p["line"], p[field]) for p in made[key] if not p["checked"])
        for file, line, text in seen:
            detail = f"ensure {text}" if field == "ensure" else text
            print(f"{file}:{line}: warning: not proven, and nothing checks it in this build: {detail}")
        if seen:
            print(f"  'kaelo test' tries it with many inputs. Use {flag} to keep these checks in the finished program.")
    print(f"wrote {out}")
    if ns.cert:
        print(f"  what it uses and what is proven of it: {answer['cert']}")
    for line in front.registry.report_build(context, made, checked.active):
        print(f"  {line}")
    for file in made.get("bindgen", {}).get("files", {}).values():
        print(f"  bindings: {file}")
    for needed in [*made.get("c_objects", ()), *[made["runtime_object"]] * bool(made["runtime_object"])] if kind in ("ll", "obj") else ():
        print(f"  link it with {needed}")
    return 0
