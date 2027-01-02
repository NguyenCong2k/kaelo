"""Diagnostic analysis of error stops (panic, overflow, division by zero, shift, cast, bounds).

This is deliberately separate from contract proofs: a proven `ensure` says what holds when a
function returns, while this asks whether a function can stop with a runtime error at all.
It is only a diagnostic signal, never a promise the compiler preserves.  Results have three
states: `counterexample` (a concrete input reaches a stop), `safe` (every reached path was
followed and no stop was found) and `unknown` (a construct, callee, FFI/GPU call or solver
limit leaves part of the function unchecked).
"""
from __future__ import annotations

import random
from itertools import islice

from core.layout import INT_TYPES
from core.tree import ParallelForStmt, walk
from sema.common import int_range
from tools.linear import Fuel, GiveUp, negated, solutions
from tools.proof.constants import FEW, NOT_FOLLOWED, QUESTION, SHORT
from tools.proof.engine import _Walk
from tools.proof.state import State, _giveup_reason
from tools.prove import Prover

KIND_TEXT = {
    "panic": "panic() may stop the program",
    "overflow": "an integer operation may overflow",
    "division_by_zero": "division or remainder by zero may stop the program",
    "shift": "a shift count may be out of range",
    "cast": "a checked cast may not fit its target type",
    "bounds": "an index or slice may be out of bounds",
}


def _plain(value):
    from tools.autotest import _json_safe
    return _json_safe(value)


def _text(value) -> str:
    if isinstance(value, str):
        return repr(value)
    return str(_plain(value))


class _SafetyWalk(_Walk):
    def __init__(self, prover, name):
        super().__init__(prover, name, trust=False)
        self.helped = True
        self.errors: list[dict] = []
        self.unknowns: list[dict] = []
        self._nodes: list = []
        self._seen_errors: set = set()
        self._seen_unknowns: set = set()
        self._confirm_cache: dict[tuple, str | None] = {}

    def eval(self, e, state):
        self._nodes.append(e)
        try:
            return super().eval(e, state)
        finally:
            self._nodes.pop()

    def stmt(self, s, state):
        self._nodes.append(s)
        try:
            return super().stmt(s, state)
        finally:
            self._nodes.pop()

    def _line(self) -> int:
        for node in reversed(self._nodes):
            span = getattr(node, "span", None)
            if span is not None and getattr(span, "line", None) is not None:
                return int(span.line)
        return int(self.tf.ast.span.line)

    def _record_unknown(self, kind: str, detail: str):
        key = (self._line(), kind, detail)
        if key in self._seen_unknowns:
            return
        self._seen_unknowns.add(key)
        self.unknowns.append({"kind": kind, "line": self._line(), "detail": detail})

    def _record_error(self, kind: str, args: list, message: str, line: int):
        key = (line, kind, repr(args))
        if key in self._seen_errors or len(self.errors) >= 32:
            return
        self._seen_errors.add(key)
        params = [p.name for p in self.root.ast.params]
        plain = [_plain(v) for v in args]
        self.errors.append({
            "kind": kind,
            "line": line,
            "problem": KIND_TEXT.get(kind, f"{kind} may stop the program"),
            "arguments": plain,
            "args_text": ", ".join(f"{p}={_text(v)}" for p, v in zip(params, plain)),
            "witness": dict(zip(params, plain)),
            "runtime": message,
        })

    def _simple_candidates(self) -> list[list]:
        fn, tf = self.root.ast, self.root
        types = [tf.param_types.get(p.node_id, p.type) for p in fn.params]
        if not types or not all(t in INT_TYPES or t == "bool" for t in types):
            return []
        choices, extremes = [], []
        for t in types:
            if t == "bool":
                choices.append((False, True))
                extremes.append((False, True))
            else:
                lo, hi = int_range(t)
                choices.append(tuple(dict.fromkeys((0, 1, -1, hi, lo, 2, -2, hi - 1, lo + 1))))
                extremes.append((lo, hi))
        out = [[0 if t != "bool" else False for t in types]]
        for i, values in enumerate(choices):
            for value in values:
                args = list(out[0])
                args[i] = value
                out.append(args)
        if len(types) <= 3:
            corners = [[]]
            for low, high in extremes:
                corners = [*[row + [low] for row in corners], *[row + [high] for row in corners]]
            out += corners
        seen, kept = set(), []
        for args in out:
            key = repr(args)
            if key not in seen:
                seen.add(key)
                kept.append(args)
            if len(kept) >= 32:
                break
        return kept

    def _model_candidates(self, formulas: list) -> list[list]:
        from tools.autotest import Values
        from tools.refute import _Input, _TooLong
        values = Values(self.typed, (), (), random.Random(0))
        fn, tf = self.root.ast, self.root
        param_types = [tf.param_types.get(p.node_id, p.type) for p in fn.params]
        out, seen = [], set()
        try:
            for numbers in islice(solutions(self.limited(formulas, True), Fuel(QUESTION)), 8):
                one = _Input(self, values, numbers)
                try:
                    args = [one.value(self.root_entry.env.get(p.node_id), t)
                            for p, t in zip(fn.params, param_types)]
                except _TooLong:
                    continue
                key = repr(args)
                if key not in seen:
                    seen.add(key)
                    out.append(args)
        except (GiveUp, RecursionError):
            pass
        return out

    def _confirm(self, args: list) -> tuple[str, int | None] | None:
        key = repr(args)
        if key in self._confirm_cache:
            return self._confirm_cache[key]
        result = None
        line = None
        try:
            import time
            from core.diagnostics import KaeloDiagnosticError
            from interp.machine import ContractViolation
            from tools.autotest import _Endless, _Machine, _ReachesOut, _Stop, Values
        except Exception:
            self._confirm_cache[key] = None
            return None
        values = Values(self.typed, (), (), random.Random(0))
        vm = _Machine(self.typed, time.perf_counter() + 1.0, most=5_000, may_reach_out=False)
        vm.random, vm.slept = random.Random(0), 0
        tf = self.root
        kinds = [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]
        try:
            given = [values.give(vm, a, k) for a, k in zip(args, kinds)]
            vm.call_function(self.name, given, [p.mode == "inout" for p in tf.ast.params])
        except ContractViolation:
            result = None
        except KaeloDiagnosticError as stopped:
            message = stopped.diagnostic.message
            if not ("expected" in message and "got" in message):
                result = message
                span = getattr(stopped.diagnostic, "span", None)
                line = getattr(span, "line", None)
        except (_Endless, _Stop, _ReachesOut, RecursionError, MemoryError):
            result = None
        except Exception:
            result = None
        self._confirm_cache[key] = None if result is None else (result, line)
        return self._confirm_cache[key]

    @staticmethod
    def _runtime_kind(message: str, fallback: str) -> str:
        if message.startswith("panic:"):
            return "panic"
        if "out of bounds" in message:
            return "bounds"
        if "division by zero" in message or "remainder by zero" in message:
            return "division_by_zero"
        if "shift" in message:
            return "shift"
        if "does not fit" in message:
            return "cast" if fallback == "cast" else "overflow"
        return fallback

    def safety_guard(self, state, condition, kind):
        if self.phase.contract is not None or state is None or kind is None:
            return
        try:
            if self.proven(state, condition, wide=True):
                return
        except (GiveUp, RecursionError):
            self._record_unknown(kind, "the arithmetic question ran out of budget")
            return
        violation = negated(condition)
        line = self._line()
        candidates = self._model_candidates([*state.facts, violation])
        for args in candidates:
            found = self._confirm(args)
            if found is not None:
                message, where = found
                actual = self._runtime_kind(message, kind)
                self._record_error(actual, args, message, where or line)
                return
        for args in self._simple_candidates():
            found = self._confirm(args)
            if found is not None:
                message, where = found
                actual = self._runtime_kind(message, kind)
                self._record_error(actual, args, message, where or line)
                return
        if candidates:
            self._record_unknown(kind, "a candidate input did not reproduce the stop")
        else:
            self._record_unknown(kind, "could not decide whether this step can stop")

    def helper(self, name, callee, before):
        if callee.before or any(p.mode == "inout" for p in callee.ast.params) \
                or sum(1 for s in callee.ast.body for _ in walk(s)) > SHORT:
            return None
        try:
            ways = self.computed(name, callee, before)
        except GiveUp:
            return None
        return ways if ways is not None and len(ways) <= FEW else None

    def safety_may_stop(self, state, kind, detail):
        if self.phase.contract is not None or state is None or kind is None:
            return
        self._record_unknown(kind, detail or f"{kind} may stop the program")

    def run_safety(self):
        fn, tf = self.tf.ast, self.tf
        if tf.before:
            raise GiveUp("the function body is not available")
        if not self.prover.checked:
            raise GiveUp("--fast arithmetic")
        if tf.extern_calls:
            raise GiveUp("extern call")
        if any("Ptr[" in t or "RawPtr" in t for t in tf.expr_types.values()):
            raise GiveUp("raw pointer")
        if "gpu" in tf.attribute_flags:
            raise GiveUp("GPU function")
        for s in fn.body:
            for n in walk(s):
                if isinstance(n, NOT_FOLLOWED):
                    raise GiveUp(type(n).__name__)
                if isinstance(n, ParallelForStmt):
                    raise GiveUp("ParallelForStmt")
                if getattr(n, "unsafe", False):
                    raise GiveUp("unsafe")
        self.entry = state = State({p.node_id: self.fresh(tf.param_types.get(p.node_id, p.type))
                                    for p in fn.params})
        for clause in fn.requires:
            state = state and self.trusting(clause, state)
            if state is None:
                return
        self.root_entry = self.entry
        self.block(fn.body, state)

    def result(self) -> dict:
        status = "counterexample" if self.errors else "unknown" if self.unknowns else "safe"
        return {"function": self.name, "status": status,
                "errors": self.errors, "unknown": self.unknowns}


def analyze_function(typed, name: str) -> dict:
    if name not in typed.functions:
        return {"function": name, "status": "unknown", "errors": [],
                "unknown": [{"kind": "missing", "line": 0, "detail": "function is not in the typed program"}]}
    walk = _SafetyWalk(Prover(typed), name)
    try:
        walk.run_safety()
    except (GiveUp, RecursionError) as exc:
        walk._record_unknown(_giveup_reason(exc), str(exc) or type(exc).__name__)
    return walk.result()


def analyze_program(typed, names=None) -> list[dict]:
    if names is None:
        root = typed.namespace.root_unit.unit_id
        names = [name for name in (typed.function_order or typed.functions)
                 if typed.functions[name].module_id == root and not typed.functions[name].ast.name.startswith("__")]
    return [analyze_function(typed, name) for name in names]


def safety(ns) -> int:
    from tools.front import Front
    from tools.report import print_json
    checked = Front(ns.file, ns.project_path, ns.include_dirs).read(
        remember=False, enable=ns.enable_exts, disable=ns.disable_exts)
    names = [name for name, _ in checked.own_functions()]
    if getattr(ns, "fn", None):
        names = [name for name in names if ns.fn in name]
    entries = analyze_program(checked.typed, names)
    if ns.json_mode:
        print_json({"ok": True, "file": checked.path, "analysis": "error_stops_v1", "functions": entries})
        return 0
    for entry in entries:
        name = entry["function"]
        if entry["status"] == "counterexample":
            for error in entry["errors"]:
                where = f" at {error['args_text']}" if error["args_text"] else ""
                print(f"{checked.path}:{error['line']}: {name} may stop ({error['kind']}){where}: {error['problem']}")
        elif entry["status"] == "unknown":
            for item in entry["unknown"]:
                print(f"{checked.path}:{item['line']}: {name}: error stops unknown "
                      f"({item['kind']}): {item['detail']}")
        else:
            print(f"{checked.path}: {name}: no error stops found")
    return 0
