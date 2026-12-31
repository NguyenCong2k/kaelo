"""@gpu: which functions a graphics card can run, and what they are written as."""
from __future__ import annotations

from core.layout import PRIMITIVES
from pathlib import Path
from typing import Any

from core.tree import DeferStmt, IfStmt, LockStmt, Match, ParallelForStmt, ParallelScopeStmt, TupleLetStmt, TupleLit, UnsafeStmt, walk
from core.diagnostics import Diagnostic, ErrorCode
from core.types import is_fn_ptr_type, is_owned_type, slice_elem, vec_elem
from syntax.display import readable
from extensions.registry import KaeloExtension, ExtensionContext

_GPU_FORBIDDEN_CALL_PREFIXES = (
    "vec_", "arena_",
    "lib_new", "lib_from_str", "lib_str_clone", "lib_str_from_i64",
    "lib_utf8", "lib_map_", "lib_insert", "lib_remove", "lib_fs_",
    "lib_clock_", "lib_print", "lib_println", "lib_push_str", "lib_push_byte",
)


def _is_gpu_scalar_or_repr_c_struct(typ: str, typed, seen=None) -> tuple[bool, str]:
    if typ in PRIMITIVES:
        return True, ""
    if typ in typed.structs:
        seen = set(seen or ())
        if typ in seen:
            return False, f"recursive struct '{typ}'"
        seen.add(typ)
        meta = getattr(typed, "struct_meta", {}).get(typ, {})
        attrs = meta.get("attributes", ())
        is_repr_c = ("repr_c" in attrs) or bool(meta.get("is_repr_c"))
        if not is_repr_c:
            # Also check AST directly in case struct_meta didn't mirror repr_c
            ns = getattr(typed, "namespace", None)
            tsym = ns.type_symbols.get(typ) if ns is not None else None
            if tsym is not None and any(a.name == "repr_c" for a in getattr(tsym.node, "attributes", ())):
                is_repr_c = True
        if not is_repr_c:
            return False, f"struct '{typ}' must be annotated with '@repr_c' to cross the @gpu boundary"
        for fname, ftype in typed.structs[typ]:
            ok, why = _is_gpu_scalar_or_repr_c_struct(ftype, typed, seen)
            if not ok:
                return False, f"field '{fname}' of struct '{typ}': {why}"
        return True, ""
    return False, f"type '{readable(typ)}' is not allowed in @gpu kernels"


def _can_hold(typ: str, typed) -> bool:
    """A variable of a kernel is a number, a bool, a struct of them, or a view of the caller's list."""
    typ = slice_elem(typ) or typ
    return typ in PRIMITIVES or typ in typed.structs and all(_can_hold(t, typed) for _, t in typed.structs[typ])


BACKENDS = ("card", "cpu", "wgsl")  # a graphics card if there is one, the threads of the processor, the text for WebGPU
NOT_THERE = {
    UnsafeStmt: ("'unsafe'", "write what it does without a pointer"), LockStmt: ("'lock'", "let every round write to a place of its own"),
    DeferStmt: ("'defer'", "write it at the end"), Match: ("'match'", "write 'if ... elif ... else'"),
    TupleLetStmt: ("a tuple", "give each value a variable of its own"), TupleLit: ("a tuple", "give each value a variable of its own"),
}


def _validate_gpu_body(tf, typed, is_kernel: bool, diags: list[Diagnostic], checked_helpers: set[str]):
    fn = tf.ast
    cname = tf.canonical_name or fn.name
    adds = next((s for s in walk(fn.body) if tf.parallel_info.get(s.node_id, {}).get("gathers")), None)
    if adds is not None:
        diags.append(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, "WGSL cannot add up what all rounds of a 'parallel for' find; the code for NVIDIA cards can",
                                span=adds.span, node_id=adds.node_id, suggested_fix="leave '--gpu-backend=wgsl' out, or write each number into a list and add them up outside"))
        return

    # Check parameter types
    if is_kernel:
        if fn.return_type is not None:
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu kernel '{cname}' cannot return '{fn.return_type}' by value",
                span=fn.span, node_id=fn.node_id,
                suggested_fix="write results into an 'mut Slice[T]' buffer parameter and omit the return type",
            ))
        for p in fn.params:
            pt = tf.param_types.get(p.node_id, p.type)
            if is_fn_ptr_type(pt):
                diags.append(Diagnostic(
                    ErrorCode.E216_UNSUPPORTED_TYPE,
                    f"@gpu kernel '{cname}' cannot accept function pointer callback '{pt}'",
                    span=p.span, node_id=p.node_id,
                    suggested_fix="remove callback parameter from @gpu kernel or run with CPU fallback",
                ))
                continue
            se = slice_elem(pt)
            if se is not None:
                ok, why = _is_gpu_scalar_or_repr_c_struct(se, typed)
                if not ok:
                    diags.append(Diagnostic(
                        ErrorCode.E216_UNSUPPORTED_TYPE,
                        f"@gpu kernel '{cname}' parameter '{p.name}: {pt}' invalid: {why}",
                        span=p.span, node_id=p.node_id,
                        suggested_fix="use Slice[T] where T is a scalar primitive or @repr_c flat struct",
                    ))
                continue
            if is_owned_type(pt) or pt in ("Str", "Arena", "Rng") or vec_elem(pt) is not None:
                diags.append(Diagnostic(
                    ErrorCode.E216_UNSUPPORTED_TYPE,
                    f"@gpu kernel '{cname}' cannot accept heap/host type '{pt}' for parameter '{p.name}'",
                    span=p.span, node_id=p.node_id,
                    suggested_fix="take 'Slice[T]' or 'mut x: Slice[T]'",
                ))
                continue
            ok, why = _is_gpu_scalar_or_repr_c_struct(pt, typed)
            if not ok:
                diags.append(Diagnostic(
                    ErrorCode.E216_UNSUPPORTED_TYPE,
                    f"@gpu kernel '{cname}' parameter '{p.name}': {why}",
                    span=p.span, node_id=p.node_id,
                    suggested_fix="use scalar primitives, @repr_c flat structs, or Slice[T]",
                ))

    # Recursion check
    from codegen.card import calls_itself
    cyc = calls_itself(cname, typed)
    if cyc is not None:
        diags.append(Diagnostic(
            ErrorCode.E216_UNSUPPORTED_TYPE,
            f"@gpu function '{cname}' uses recursion ({' -> '.join(cyc)}), which is forbidden on GPU",
            span=fn.span, node_id=fn.node_id,
            suggested_fix="replace recursion with an explicit bounded for/while loop",
        ))

    # Local variable / expression type checks
    for dt in tf.decl_types.values():
        if is_fn_ptr_type(dt):
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu function '{cname}' cannot use function pointer type '{dt}'",
                span=fn.span, node_id=fn.node_id,
                suggested_fix="inline the operation directly inside the @gpu kernel",
            ))
            break
        if is_owned_type(dt) or dt in ("Str", "Arena") or vec_elem(dt) is not None:
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu function '{cname}' cannot allocate or hold heap type '{dt}'",
                span=fn.span, node_id=fn.node_id,
                suggested_fix="write into a 'mut x: Slice[T]' that the caller gives",
            ))
            break

        if not _can_hold(dt, typed):
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu function '{cname}' cannot hold a value of type {readable(dt)}",
                span=fn.span, node_id=fn.node_id,
                suggested_fix="use numbers, bools and structs of them",
            ))
            break
    for x in walk(fn.body):
        if type(x) in NOT_THERE:
            what, instead = NOT_THERE[type(x)]
            diags.append(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"{what} does not exist in the @gpu function '{cname}'",
                                    span=x.span, node_id=x.node_id, suggested_fix=instead))
            break

    for x in walk(fn.body):
        if isinstance(x, ParallelScopeStmt):
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu function '{cname}' cannot use 'parallel {{ ... }}'",
                span=x.span, node_id=x.node_id,
                suggested_fix="write 'parallel for i in 0..n { ... }'",
            ))
        bi = tf.builtin_calls.get(x.node_id)
        if bi:
            kind = bi.get("kind", "")
            if any(kind.startswith(p) for p in _GPU_FORBIDDEN_CALL_PREFIXES):
                code = ErrorCode.E234_EFFECT_NOT_SAID if ("fs_" in kind or "clock_" in kind or "print" in kind) else ErrorCode.E216_UNSUPPORTED_TYPE
                diags.append(Diagnostic(
                    code,
                    f"@gpu function '{cname}' cannot invoke host/heap operation '{kind}'",
                    span=x.span, node_id=x.node_id,
                    suggested_fix="remove heap allocations and I/O calls from @gpu functions",
                ))
        if x.node_id in tf.fn_ptr_calls:
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu function '{cname}' cannot invoke function pointer callbacks",
                span=x.span, node_id=x.node_id,
                suggested_fix="replace indirect callback calls with direct arithmetic or helper functions",
            ))
        if x.node_id in tf.extern_calls:
            diags.append(Diagnostic(
                ErrorCode.E216_UNSUPPORTED_TYPE,
                f"@gpu function '{cname}' cannot call host extern \"C\" function '{tf.extern_calls[x.node_id]}'",
                span=x.span, node_id=x.node_id,
                suggested_fix="call extern \"C\" functions only from CPU host code",
            ))

    if not is_kernel:
        for p in fn.params:
            if p.mode == "inout" and slice_elem(p.type) is None:
                diags.append(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{fn.name}' runs in a @gpu kernel, and there 'mut {p.name}' would change a copy",
                                        span=p.span, node_id=p.node_id, suggested_fix="give the new value back with 'return'"))
    loops = [s for s in walk(fn.body) if isinstance(s, ParallelForStmt)] if is_kernel else ()
    last = fn.body
    while last and isinstance(last[-1], IfStmt):  # what every number does ends the kernel, also inside an 'if'
        last = last[-1].then_body if any(s in loops for s in walk(last[-1].then_body)) else last[-1].else_body or ()
    if loops and (len(loops) > 1 or not last or last[-1] is not loops[0]):
        at = loops[1] if len(loops) > 1 else loops[0]
        diags.append(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"the 'parallel for' of the @gpu kernel '{cname}' is the last thing it does",
                                span=at.span, node_id=at.node_id, suggested_fix="make a kernel of each 'parallel for'"))
    if is_kernel and not loops:
        diags.append(Diagnostic(
            ErrorCode.E216_UNSUPPORTED_TYPE,
            f"@gpu kernel '{cname}' has no 'parallel for'",
            span=fn.span, node_id=fn.node_id,
            suggested_fix="write what happens to one element inside 'parallel for i in 0..out.len { ... }'",
        ))

    # Validate any helper functions called from this GPU function
    for tgt in tf.call_targets.values():
        if tgt not in checked_helpers and tgt in typed.functions:
            checked_helpers.add(tgt)
            _validate_gpu_body(typed.functions[tgt], typed, is_kernel=False, diags=diags, checked_helpers=checked_helpers)


def _gpu_on_sema(typed, ctx: ExtensionContext):
    names = [name for name in typed.function_order if "gpu" in typed.functions[name].attribute_flags]
    if not names:
        return typed
    from codegen.card import check
    backend = ctx.cli_args.get("gpu_backend") or ctx.ext_config("gpu").get("backend") or "card"
    if backend not in BACKENDS:
        ctx.diagnostics.append(Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, f"there is no gpu backend '{backend}'", suggested_fix="write " + ", ".join(BACKENDS)))
        return None
    if backend == "wgsl":
        diags: list[Diagnostic] = []
        helpers = set(names)
        for name in names:
            _validate_gpu_body(typed.functions[name], typed, is_kernel=True, diags=diags, checked_helpers=helpers)
    else:
        diags = check(typed)
    if diags:
        ctx.diagnostics.extend(diags)
        return None
    ctx.metadata["gpu_enabled"] = backend == "card" and ctx.mode != "test"  # a test runs where every machine can run it
    info: dict[str, Any] = {"backend": backend, "functions": names}
    if backend == "wgsl" and ctx.mode in ("release", "debug"):
        from extensions.gpu_ext import wgsl as _wgsl
        out = Path(ctx.cli_args.get("gpu_out") or ctx.cli_args.get("out_path") or "kaelo_gpu_out")
        try:
            made, wrong = _wgsl.emit_wgsl_artifacts(typed, names, out.with_suffix("") if out.suffix else out)
        except ValueError as why:  # what only this kind of card lacks
            made, wrong = {}, [Diagnostic(ErrorCode.E216_UNSUPPORTED_TYPE, str(why), span=getattr(why, "span", typed.functions[names[0]].ast.span))]
        if wrong:
            ctx.diagnostics.extend(wrong)
            return None
        info.update(made)
    ctx.metadata["gpu_info"] = info
    return typed


def _gpu_add_build_args(p):
    p.add_argument("--gpu-backend", choices=BACKENDS, help="where the loops of @gpu functions run")
    p.add_argument("--gpu-out", metavar="FILE", help="where the GPU code goes")


def _gpu_prepare_build(ns, profile, project):
    return {"options": {"gpu_backend": ns.gpu_backend, "gpu_out": ns.gpu_out}}


EXTENSION = KaeloExtension(
    name="gpu",
    attributes=("gpu",),
    priority=30,
    default_modes=("release", "debug", "test", "check"),
    on_sema=_gpu_on_sema,
    add_build_args=_gpu_add_build_args,
    cert_options=("gpu_backend",),
    prepare_build=_gpu_prepare_build,
    attribute_flags={"gpu": ("gpu", "math_opaque")},
)
