"""Puts the LLVM text of a program together: its types, its functions, its entry, and the runtime it needs."""
from __future__ import annotations

import os
import re
from pathlib import Path

from core.codegen_result import CodegenResult
from core.config import BuildConfig, ContractPlan
from core.decisions import DecisionLog
from core.diagnostics import Diagnostic, ErrorCode
from core.layout import TRIPLES, enum_slot_count, in_box, is_pointer, ll_type
from sema import TypedProgram
from . import heap
from .base import BaseMixin, CodegenAbort, heap_types, vec_ll_type
from .c_abi import CMixin, declaration
from .clear import ClearMixin
from .containers import ContainersMixin
from .debug_info import DebugInfoBuilder
from .expressions import ExpressionsMixin
from .mir_pilot import try_emit as try_mir_pilot
from .statements import StatementsMixin
import runtime.cache as runtime_cache
from runtime.cache import cached_runtime

def _intrinsics() -> str:
    out = [f"declare {ll} @llvm.{name}.{t}({ll})" for t, ll in (("f64", "double"), ("f32", "float"))
           for name in ("fabs", "sqrt", "floor", "ceil", "round", "sin", "cos", "exp", "log")]
    out += [f"declare {ll} @llvm.pow.{t}({ll}, {ll})" for t, ll in (("f64", "double"), ("f32", "float"))]
    out.append("declare double @llvm.maxnum.f64(double, double)")
    out += [f"declare {t} @llvm.abs.{t}({t}, i1 immarg)" for t in ("i32", "i64")]
    out += [f"declare {t} @llvm.{name}.{t}({t}, {t})" for t in ("i32", "i64") for name in ("smin", "smax", "umin", "umax", "uadd.sat")]
    out += [f"declare {t} @llvm.{name}.{t}({t}, i1 immarg)" for t in ("i32", "i64") for name in ("cttz", "ctlz")]
    out += ["declare i128 @llvm.ctlz.i128(i128, i1 immarg)"]
    out += [f"declare {t} @llvm.ctpop.{t}({t})" for t in ("i32", "i64")]
    out += ["declare void @llvm.trap()", "declare i1 @llvm.expect.i1(i1, i1)",
            "declare void @llvm.dbg.declare(metadata, metadata, metadata)",
            *(f"declare void @llvm.{name}.p0.p0.i64(ptr, ptr, i64, i1 immarg)" for name in ("memmove", "memcpy"))]
    out += [f"declare {{ i{n}, i1 }} @llvm.{op}.with.overflow.i{n}(i{n}, i{n})" for n in (8, 16, 32, 64, 128)
            for op in ("sadd", "ssub", "smul", "uadd", "usub", "umul")]
    return "\n".join(out)


INTRINSICS = _intrinsics()
_COMMENT_RE = re.compile(r";[^\n]*")
_NAME_RE = re.compile(r"@([A-Za-z]\w*)")
_DEFINE_RE = re.compile(r"^define [^\n]*?@(\w+)\(", re.M)


class FunctionEmitter(BaseMixin, ClearMixin, CMixin, ExpressionsMixin, ContainersMixin, StatementsMixin):
    """Writes one function."""


def generate(typed: TypedProgram, config: BuildConfig | None = None,
             contract_plan: ContractPlan | None = None) -> tuple[str | None, list[Diagnostic], CodegenResult]:
    cfg = config or typed.build
    if cfg.keep_contracts and cfg.profile != "debug" and contract_plan is None:
        raise ValueError("release codegen with keep_contracts requires an explicit contract_plan")
    plan = contract_plan or ContractPlan()
    result = CodegenResult(decision_log=DecisionLog())
    result.debug_info = DebugInfoBuilder(typed.ast.span.file, target=cfg.target) if cfg.profile == "debug" else None
    from . import card
    result.card = card.Card(typed, cfg, result, plan) if cfg.gpu and cfg.target in card.TARGETS else None
    parts, inner_types, wrong = [], [], []
    pilot_cache = {} if cfg.mir_pilot else None
    for name in typed.function_order:
        emitter = FunctionEmitter(typed.functions[name], typed, cfg, result, plan)
        try:
            if cfg.mir_pilot:
                pilot_lines, pilot_status = try_mir_pilot(emitter, pilot_cache)
            else:
                pilot_lines, pilot_status = None, "pilot disabled"
            result.pilot[name] = pilot_status
            if pilot_lines is not None:
                parts.append("\n".join(pilot_lines))
            else:
                parts += ["\n".join(emitter.generate()), *emitter.extra_functions]
                inner_types += emitter.extra_types
        except CodegenAbort as why:
            wrong.append(why.diagnostic)
    if not wrong and result.card and result.card.loops:
        try:
            result.literals += result.card.descriptions()
        except CodegenAbort as why:
            wrong.append(why.diagnostic)
    if wrong:
        return None, wrong, result
    parts += result.glue.values()
    parallel = any(tf.parallel_info for tf in typed.functions.values())
    externs = {name: declaration(name, ex, typed, cfg.target) for name, ex in typed.externs.items()}

    # The runtime is linked when the code names something that only the runtime has. 128-bit division is a call that clang adds later.
    bare = _COMMENT_RE.sub("", "\n\n".join(parts))
    named = set(_NAME_RE.findall(bare))
    own = set(_DEFINE_RE.findall(bare))
    library = bool(named - own - set(externs) - heap.FUNCTIONS - {"llvm"}) or any(
        t in ("i128", "u128") for tf in typed.functions.values() for t in tf.expr_types.values())
    runtime = library or parallel or cfg.debug_traps or cfg.takes_stops or cfg.profile == "debug" or cfg.emit_test_runner

    if cfg.emit_test_runner:
        parts.append(_test_entry(typed, parallel, result))
    elif cfg.emit_exe:
        parts.append(_program_entry(typed, parallel, runtime))
    memory = heap_types(typed, cfg, plan)
    vec_lists = sorted(set(memory["lists"]) | set(result.pilot_vec_elems))
    containers = [*(f"{vec_ll_type(t)} = type {{ ptr, i64, i64 }}" for t in vec_lists), *["%arena = type { ptr, i64, i64 }"] * memory["arena"]]
    if runtime or named & heap.FUNCTIONS:
        own_heap = library and cfg.target == "win64" and not cfg.heap_stats and cfg.emit_exe
        containers.append(heap.heap(cfg.target, cfg.heap_stats, own_heap))
    head = [*(f'target triple = "{x}"' for x in [TRIPLES.get(cfg.target)] if x), INTRINSICS, *_kept(typed, cfg), *externs.values(),
            *_types(typed), *containers, *inner_types, *result.literals]
    text = "\n".join(head) + "\n\n" + "\n\n".join(parts)
    attributes = "nounwind"
    if cfg.target.startswith("linux") and any(typed.lies_in_memory(t) for t in typed.structs):
        attributes += ' "probe-stack"="inline-asm"'  # a large frame must not step over the page that guards the stack; Windows checks by itself
    if cfg.sanitize:
        attributes += f" sanitize_{cfg.sanitize}"
    if runtime:
        try:
            text, attributes = _with_runtime(result, typed, cfg, text, attributes)
        except (OSError, ValueError) as why:
            return None, [Diagnostic(ErrorCode.E402_CODEGEN_ERROR, str(why))], result
    text += f"\n\nattributes #0 = {{ {attributes} }}\n"
    if result.debug_info is not None:
        text += "\n".join(result.debug_info.render_footer()) + "\n"
    for name, line in externs.items():  # the runtime may know the same C function: malloc, getenv, ...
        if len(re.findall(rf"^(?:declare|define)\b[^\n]*?@{re.escape(name)}\(", text, re.M)) > 1:
            text = text.replace(line + "\n", "", 1)
    return text, [], result


def _kept(typed, cfg: BuildConfig) -> list[str]:
    """A file without an entry is built to be looked at: its functions stay, but nobody outside sees them."""
    if not typed.functions or "main" in typed.functions or cfg.emit_test_runner or any(
            a.name in ("export_c", "test") for tf in typed.functions.values() for a in tf.ast.attributes):
        return []
    names = [f"ptr @kaelo_{name}" for name in typed.function_order]
    return [f'@llvm.compiler.used = appending global [{len(names)} x ptr] [{", ".join(names)}], section "llvm.metadata"']


def _types(typed) -> list[str]:
    structs, enums = typed.structs, typed.enums
    parts = {ll_type(name, structs): ["ptr"] if in_box(name, structs) else [ll_type(t, structs, enums) for _, t in fields] for name, fields in structs.items()}
    for name in enums:
        parts[ll_type(name, (), enums)] = ["ptr"] if is_pointer(name, structs, enums) else ["i32", *["i64"] * enum_slot_count(name, enums, structs)]
    return [f"{name} = type {{ {', '.join(fields)} }}" for name, fields in parts.items()]


def _main(lines, parallel) -> str:
    return "\n".join(["define i32 @main(i32 %argc, ptr %argv) #0 {", *("  " + x for x in lines), *["  call void @kaelort_pool_shutdown()"] * parallel,
                      "  ret i32 %code", "}"])


def _program_entry(typed, parallel, runtime) -> str:
    gives = typed.functions["main"].ast.return_type
    ends = ["call void @kaelo_main()", "%code = add i32 0, 0"] if gives is None else ["%code = call i32 @kaelo_main()"] if gives == "i32" else \
        ["%long = call i64 @kaelo_main()", "%code = trunc i64 %long to i32"]
    return _main([*["call void @store_args(i32 %argc, ptr %argv)"] * runtime, *ends], parallel)


def _test_entry(typed, parallel, result) -> str:
    root, tests = typed.namespace.root_unit.unit_id, []
    for name, tf in typed.functions.items():
        mark = next((a for a in tf.ast.attributes if a.name == "test"), None)
        if mark and tf.module_id == root and (mark.args or not tf.ast.params):  # tools/autotest.py calls one with arguments
            data, label = (tf.ast.name + "\0").encode(), f"@.test{len(tests)}"
            result.literals.append(f'{label} = private constant [{len(data)} x i8] c"{"".join(f"\\{b:02X}" for b in data)}"')
            tests.append(f"{{ ptr, i64, ptr }} {{ ptr {label}, i64 {dict(mark.args).get('fuzz', 0)}, ptr @kaelo_{name} }}")
    result.literals.append(f"@.tests = private constant [{len(tests)} x {{ ptr, i64, ptr }}] [ {', '.join(tests)} ]")
    return _main([f"%code = call i32 @kaelort_test_worker_main(i32 %argc, ptr %argv, ptr @.tests, i64 {len(tests)})"], parallel)


_RUNTIME_MEMO: dict[tuple, tuple[str, str]] = {}


def _runtime_key(cfg: BuildConfig) -> tuple:
    from core.clang import cache_dir, clang as find_clang
    clang = find_clang()
    root = runtime_cache.SOURCE.parent
    sources = sorted((*root.glob("*.c"), Path(runtime_cache.__file__)))
    stamp = tuple((str(p), st.st_mtime_ns, st.st_size) for p in sources if (st := p.stat()))
    return (clang, os.stat(clang).st_mtime_ns, str(cache_dir()), cfg.target, cfg.profile, cfg.sanitize,
            cfg.heap_stats, cfg.emit_exe, cfg.lto, tuple(cfg.clang_flags), stamp)


def _with_runtime(result, typed, cfg: BuildConfig, text, attributes) -> tuple[str, str]:
    try:
        key = _runtime_key(cfg)
    except OSError:
        key = None
    found = _RUNTIME_MEMO.get(key) if key is not None else None
    if found is None or not Path(found[1]).is_file() or not Path(found[1]).with_suffix(".ll").is_file():
        found = cached_runtime(typed, cfg)
        if key is not None:
            _RUNTIME_MEMO[key] = found
    result.runtime_object = found[1]
    if cfg.lto:  # the linker has no -mavx2: every function carries its CPU features
        attributes += " " + found[0].split("\n", 1)[0].removeprefix("; cpu ")
    return text + "\n\n" + found[0], attributes
