"""kaelo run: a program runs natively; one function, or --interp, runs in the interpreter, which checks every contract."""
from __future__ import annotations

import json
import math
import random
import tempfile
from core.layout import INT_TYPES, float_fits
from pathlib import Path

from core import child
from core.diagnostics import KaeloDiagnosticError, Diagnostic, ErrorCode
from core.types import args_of, is_a, list_elem
from interp.machine import Interpreter
from sema.common import int_range
from syntax.display import readable
from tools import autotest, tests
from tools.compile import compile_program
from tools.front import Front
from tools.project import child_env
from tools.report import Refused, print_json, refuse


def run(ns) -> int:
    front = Front(ns.file, ns.project_path, ns.include_dirs)
    if ns.fn is not None:
        return run_function(front.read(), ns)
    checked = front.read(mode="debug")
    if "main" not in checked.typed.functions:
        names = [tf.ast.name for _, tf in checked.own_functions()]
        refuse(f"'{Path(front.path).name}' has no 'main'", f"call one function with --fn {names[0]}, or write 'fn main() {{ ... }}'" if names else None)
    if ns.interp:
        vm = Interpreter(checked.typed, verbose=True)
        vm.argv = list(ns.program_args)
        return int(interpreted(lambda: vm.call_function("main", [])) or 0)
    with tempfile.TemporaryDirectory(prefix="kaelo-run-", ignore_cleanup_errors=True) as tmp:
        exe = Path(tmp) / "main.exe"
        compile_program(checked, exe, "exe", target=tests.host(), profile="debug", quick=True,
                        link=(ns.search_dirs, ns.libs, ns.link_files))
        return child.run([exe, *ns.program_args], env=child_env(front.project, ns.search_dirs)).returncode


def interpreted(work, **more):
    try:
        return autotest.on_deep_stack(work)
    except KaeloDiagnosticError as stopped:
        raise Refused(stopped.diagnostic, **more) from None
    except RecursionError:
        raise Refused(Diagnostic(ErrorCode.E303_RUNTIME_ERROR, "stack overflow, usually a recursion that never ends",
                                 suggested_fix="without --interp a program has more room"), **more) from None


def arguments(checked, ns, vm):
    typed = checked.typed
    name = checked.function_named(ns.fn)
    tf = typed.functions[name]
    kinds = [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]
    try:
        given = json.loads(f"[{ns.args}]", parse_constant=lambda s: (_ for _ in ()).throw(ValueError(s)))
    except (ValueError, RecursionError):
        given = None
    if given is None or len(given) != len(kinds):
        refuse(f"'{ns.fn}' takes ({', '.join(f'{p.name}: {readable(k)}' for p, k in zip(tf.ast.params, kinds))})",
               'write the values in this order, such as --args "2, [1.5, 3], \\"text\\""')
    values = autotest.Values(typed, (), (), random.Random(0))
    args = [values.give(vm, value(x, k, typed), k) for x, k in zip(given, kinds)]
    return name, tf, args


def run_function(checked, ns) -> int:
    vm = Interpreter(checked.typed, verbose=True)
    name, tf, args = arguments(checked, ns, vm)
    result = interpreted(lambda: autotest.plain(vm.call_function(name, args, [p.mode == "inout" for p in tf.ast.params])), function=ns.fn)
    after = {p.name: autotest.plain(a) for p, a in zip(tf.ast.params, args) if p.mode == "inout"}
    if ns.json_mode:
        print_json({"ok": True, "file": checked.path, "function": ns.fn, "result": written(result), "after": written(after), "diagnostics": []})
        return 0
    if tf.ast.return_type is not None:
        print("result:", json.dumps(written(result), ensure_ascii=False, allow_nan=False))
    for name, x in after.items():
        print(f"{name}: {json.dumps(written(x), ensure_ascii=False, allow_nan=False)}")
    return 0


def value(x, kind, typed):
    """What JSON holds, as a value of this type."""
    elem = list_elem(kind)
    number = isinstance(x, (int, float)) and not isinstance(x, bool)
    if elem and isinstance(x, list) and (not is_a(kind, "Array") or len(x) == int(args_of(kind)[1])):
        return [value(y, elem, typed) for y in x]
    if kind in INT_TYPES and isinstance(x, int) and not isinstance(x, bool) and int_range(kind)[0] <= x <= int_range(kind)[1]:
        return x
    if kind in ("f64", "f32") and number:
        try:
            converted = float(x)
        except OverflowError:
            refuse(f"this number is too large for '{readable(kind)}'", code=ErrorCode.E204_TYPE_MISMATCH)
        if math.isfinite(converted) and float_fits(converted, kind):
            return converted
    if kind == "bool" and isinstance(x, bool):
        return x
    if kind in ("Str", "String") and isinstance(x, str):
        try:
            x.encode("utf-8")
        except UnicodeEncodeError:
            refuse("this text is not valid UTF-8", code=ErrorCode.E204_TYPE_MISMATCH)
        return x
    if kind in typed.structs and isinstance(x, dict) and [n for n, _ in typed.structs[kind]] == list(x):
        return autotest.Struct(kind, tuple(value(x[n], t, typed) for n, t in typed.structs[kind]))
    shown = str(x) if isinstance(x, float) and not math.isfinite(x) else json.dumps(x, ensure_ascii=False)
    return refuse(f"{shown} is not a '{readable(kind)}'", code=ErrorCode.E204_TYPE_MISMATCH)


def written(x):
    if isinstance(x, (bytes, bytearray)):
        return bytes(x).decode("utf-8", "replace")
    if isinstance(x, float) and not math.isfinite(x):
        return "nan" if math.isnan(x) else "inf" if x > 0 else "-inf"
    if isinstance(x, (list, tuple)):
        return [written(y) for y in x]
    if isinstance(x, dict):
        return {str(written(k)): written(v) for k, v in x.items()}
    return x if x is None or isinstance(x, (bool, int, float, str)) else str(x)
