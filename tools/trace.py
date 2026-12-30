"""A bounded record of one interpreted call. No expression is evaluated a second time to show it."""
from __future__ import annotations

import json
import math
import re
import threading
from collections import deque
from itertools import count, islice

from core.diagnostics import KaeloDiagnosticError
from core.tree import Call, ForStmt, IfExpr, IfStmt, InOutArg, Index, LetStmt, MethodCall, ParallelForStmt, TupleLetStmt, Var, WhileStmt
from interp.crew import Crew
from interp.library import Table, Text
from interp.machine import CMP_FUNCS, EnumValue, Interpreter, SliceView, _KaeloVec
from sema.common import MUTATING_KINDS
from sema.names.prelude import of_library
from sema.owners.places import owner, written
from syntax.display import plain_name
from tools.front import Front
from tools.report import Refused, refuse
from tools.run import arguments, interpreted, written as scalar


def preview(x, depth=0):
    """Copy a small value now, before the next write or drop."""
    if x is None or type(x) in (bool, int, float):
        return scalar(x)
    if isinstance(x, (Text, _KaeloVec)):
        x = x.data
    if isinstance(x, (bytes, bytearray, str)):
        return scalar(x[:96]) + ("…" if len(x) > 96 else "")
    if depth >= 2:
        return "…"
    if isinstance(x, EnumValue):
        return {"variant": x.variant, "fields": preview(x.fields, depth + 1)}
    if isinstance(x, Table):
        return {"size": len(x.items), "items": [preview(item, depth + 1) for item in islice(x.items.values(), 6)]}
    if isinstance(x, (list, tuple, SliceView)):
        items = [preview(v, depth + 1) for v in islice(x, 6)]
        return items if len(x) <= 6 else {"length": len(x), "first": items}
    return f"<{type(x).__name__}>"


class _Matched(Exception):
    """Stop the interpreter here, even if the rest of the program would never return."""


def condition(text):
    """One literal comparison against a value already observed. Never run an expression from the client."""
    if text is None or text == "error":
        return None
    match = re.fullmatch(r"(?:(\w+(?:\.\w+)*)::)?([^\W\d]\w*)(?:\[([0-9]{1,20})\])?\s*(==|!=|<=|>=|<|>)\s*(.+)", text.strip())
    if not match:
        refuse("until expects 'error' or a comparison such as 'sum < 0' or 'fill::out[7] == 9'")
    fn, name, at, op, literal = match.groups()
    try:
        expected = json.loads(literal)
    except (ValueError, RecursionError):
        expected = None
    if not (type(expected) is int or type(expected) is float and math.isfinite(expected)
            or type(expected) is bool and op in ("==", "!=")):
        refuse("compare with a finite number, or use == or != with true or false")
    index = int(at) if at is not None else None

    def matches(tf, key, value, more):
        if key != name or fn and fn != plain_name(tf.canonical_name or tf.ast.name):
            return False
        if index is not None:
            if index != more.get("index"):
                return False
            value = more["value"]
        if type(value) not in (bool, int, float) or isinstance(value, bool) != isinstance(expected, bool):
            return False
        return CMP_FUNCS[op](value, expected)
    return matches


class _Path(threading.local):
    def __init__(self):
        self.depth = -1
        self.loops = []
        self.calls = []
        self.site = None
        self.indexed = {}
        self.conditions = set()


class _Crew(Crew):
    """Waiting parallel branches take turns on separate threads. Each inherits its own path."""
    def __init__(self, path):
        super().__init__()
        self.path = path

    def _start(self, work):
        depth, loops, calls = self.path.depth, self.path.loops.copy(), self.path.calls.copy()

        def branch():
            self.path.depth, self.path.loops, self.path.calls = depth, loops, calls
            work()
        return super()._start(branch)


def compact(x):
    return json.dumps(x, ensure_ascii=False, allow_nan=False, separators=(",", ":"))


class _Trace(Interpreter):
    def __init__(self, typed, ns):
        super().__init__(typed)
        self.slept = 0.0  # Use the simulated clock, as in tests.
        self.path = _Path()
        self.crew = _Crew(self.path)
        self.watch, self.skip, self.limit = set(ns.watch), ns.skip, ns.limit
        self.until, self.matches = ns.until, condition(ns.until)
        self.steps, self.total, self.room = deque(), 0, 30000
        self.callers = []
        self.failure = None

    def reach_out(self, what):
        if what != "sleep":
            raise self._runtime_error(f"trace cannot repeat '{what}' safely")

    def write(self, text, line):
        # Keep the JSON stream separate from the program's output.
        pass

    def location(self, tf, span):
        return {"fn": plain_name(tf.canonical_name or tf.ast.name), "line": span.line, "depth": self.path.depth,
                "rounds": [index for _, _, index in self.path.loops if index >= 0]}

    def event(self, kind, tf, span, pairs=(), **more):
        if of_library(tf.ast.span):
            return
        selected, hit = {}, False
        for k, v in pairs:
            if k.startswith("__"):
                continue
            matched = self.matches and self.matches(tf, k, v, more)
            if matched or not self.watch or k in self.watch:
                selected[k] = v
            if matched:
                hit = True
        if kind == "set" and not selected:
            return
        self.total += 1
        if not self.until and (self.total <= self.skip or len(self.steps) >= self.limit or not self.room):
            return
        step = {"seq": self.total, "event": kind, **self.location(tf, span)}
        step.update({k: preview(v) for k, v in more.items()})
        if selected:
            step["vars"] = {k: preview(v) for k, v in selected.items()}
        size = len(compact(step)) + 1
        if size > 3500:
            step = {"seq": self.total, "event": kind, "line": span.line, "depth": self.path.depth, "omitted": True}
            size = len(compact(step)) + 1
        if self.until:
            while self.steps and (len(self.steps) >= self.limit or size > self.room):
                self.room += self.steps.popleft()[0]
        elif size > self.room:
            self.room = 0
            return
        self.steps.append((size, step))
        self.room -= size
        if hit:
            self.callers = self.stack()
            raise _Matched

    def stack(self):
        return [{"fn": plain_name(tf.canonical_name or tf.ast.name)[:100], "line": e.span.line}
                for tf, e, _ in self.path.calls[-16:]]

    def failed(self, tf, span):
        if self.failure is None and not of_library(tf.ast.span):
            self.failure = self.location(tf, span)
            self.callers = self.stack()

    def call_function(self, name, args, inout_flags=None):
        tf = self.typed.functions[name]
        # Only enter the caller stack once the arguments have finished evaluating.
        site, self.path.site = self.path.site, None
        if site:
            self.path.calls.append(site)
        self.path.depth += 1
        try:
            result = super().call_function(name, args, inout_flags)
            self.event("return", tf, tf.ast.span, result=result)
        except KaeloDiagnosticError as e:
            self.failed(tf, e.diagnostic.span or tf.ast.span)
            raise
        finally:
            self.path.depth -= 1
            if site:
                caller, call, index = self.path.calls.pop()
        if site and result is False and call.name == "$std::equal_lists":
            a, b = args
            if len(a) != len(b):
                self.event("difference", caller, call.span, left_length=len(a), right_length=len(b))
            elif index is not None:
                self.event("difference", caller, call.span, index=index, left=a[index], right=b[index])
        return result

    def _holds(self, kind, clauses, texts, tf, env):
        if kind == "require":
            self.event("call", tf, tf.ast.span, ((p.name, env[p.node_id]) for p in tf.ast.params))
        super()._holds(kind, clauses, texts, tf, env)

    def _match_body(self, arm, tf, env, bind_id=None):
        # Channel iteration and while-let also bind their values through a match arm.
        pairs = [(arm.pattern.bind_name, env[bind_id])] if bind_id is not None else [
            (b.name, env[b.node_id]) for b in arm.pattern.bindings or () if b.node_id in env]
        if pairs:
            self.event("set", tf, arm.span, pairs)
        return super()._match_body(arm, tf, env, bind_id)

    def _exec_loop_body(self, body, tf, env, label=None):
        loops = self.path.loops
        stmt, numbers, _ = loops[-1]
        loops[-1] = stmt, numbers, next(numbers)
        pairs = () if isinstance(stmt, WhileStmt) else [(stmt.var, env[stmt.node_id])]
        self.event("loop", tf, stmt.span, pairs)
        action = super()._exec_loop_body(body, tf, env, label)
        loops[-1] = stmt, numbers, -1  # A while test between rounds is outside both bodies.
        return action

    def _seq_set(self, obj, idx, value, node=None):
        super()._seq_set(obj, idx, value, node)
        if isinstance(node, Index):
            # The element may lie outside the preview. Do not evaluate its index again.
            self.path.indexed[id(node)] = {"index": idx, "value": value}

    def changed(self, target, tf, env, span):
        element = self.path.indexed.pop(id(target), {})
        root = owner(target)
        if isinstance(root, Var) and (key := tf.resolved.get(root.node_id)) in env:
            self.event("set", tf, span, [(root.name, env[key])], **element)

    def eval_expr(self, e, tf, env):
        # Claim the marker before a recursive call can evaluate the same test again.
        condition = id(e) in self.path.conditions
        if condition:
            self.path.conditions.remove(id(e))
        # Lowering print and list literals introduces blocks with a synthetic true test.
        if isinstance(e, IfExpr) and e.test.span != e.span:
            self.path.conditions.add(id(e.test))
        if isinstance(e, (Call, MethodCall)):
            outer, self.path.site = self.path.site, (tf, e, None)
            try:
                value = super().eval_expr(e, tf, env)
            finally:
                self.path.site = outer
        else:
            value = super().eval_expr(e, tf, env)
        if condition:
            self.event("branch", tf, e.span, taken=bool(value))
        if isinstance(e, (Call, MethodCall)):
            for a in e.args:
                if isinstance(a, InOutArg):
                    self.changed(a.expr, tf, env, e.span)
            if isinstance(e, MethodCall):
                kind = tf.builtin_calls.get(e.node_id, {}).get("kind")
                mode = tf.method_calls.get(e.node_id, {}).get("self_mode")
                if kind in MUTATING_KINDS or mode == "inout" or e.receiver_inout:
                    self.changed(e.obj, tf, env, e.span)
        return value

    def exec_stmt(self, stmt, tf, env):
        loop = isinstance(stmt, (ForStmt, WhileStmt, ParallelForStmt))
        if loop:
            self.path.loops.append((stmt, count(), -1))
        elif isinstance(stmt, IfStmt):
            self.path.conditions.add(id(stmt.test))
        try:
            super().exec_stmt(stmt, tf, env)
        except KaeloDiagnosticError as e:
            self.failed(tf, e.diagnostic.span or stmt.span)
            raise
        finally:
            if loop:
                self.path.loops.pop()
                # std/lists.klo returns from its loop on the first unequal pair.
                # Keep that index so custom equality never has to run a second time.
                if isinstance(stmt, ForStmt) and of_library(tf.ast.span) and self.path.calls:
                    caller, call, _ = self.path.calls[-1]
                    if call.name == "$std::equal_lists":
                        self.path.calls[-1] = caller, call, env.get(stmt.node_id)
        if isinstance(stmt, LetStmt):
            self.event("set", tf, stmt.span, [(stmt.name, env[stmt.node_id])])
        elif isinstance(stmt, TupleLetStmt):
            info = tf.tuple_lets[stmt.node_id]
            ids = [d for d, _, _ in info["decls"]] if "decls" in info else [info["left_decl"], info["right_decl"]]
            self.event("set", tf, stmt.span, ((n, env[d]) for n, d in zip(stmt.names, ids) if d in env))
        elif (target := written(stmt)) is not None:
            self.changed(target, tf, env, stmt.span)


def trace(ns):
    if ns.skip < 0 or not 1 <= ns.limit <= 500:
        refuse("skip must be nonnegative and limit must be between 1 and 500")
    if ns.until is not None and ns.skip:
        refuse("use until without skip")
    checked = Front(ns.file, ns.project_path, ns.include_dirs).read()
    vm = _Trace(checked.typed, ns)
    name, tf, args = arguments(checked, ns, vm)
    modes = [p.mode == "inout" for p in tf.ast.params]
    answer = {"ok": True, "function": ns.fn, "diagnostics": []}
    try:
        result = interpreted(lambda: vm.call_function(name, args, modes))
        answer["result"] = preview(result)
        answer["after"] = {p.name: preview(a) for p, a, mut in zip(tf.ast.params, args, modes) if mut}
    except _Matched:
        answer["stopped"] = "condition"
    except Refused as stopped:
        answer.update(ok=False, failed_at=vm.failure, diagnostics=[d.to_dict() for d in stopped.diagnostics])
    answer["steps"] = [step for _, step in vm.steps]
    if ns.until:
        answer.setdefault("stopped", "return" if answer["ok"] else "error")
    if vm.callers:
        answer["callers"] = vm.callers
    end = ns.skip + len(vm.steps)
    answer.update(total=vm.total, next_skip=end if not ns.until and end < vm.total else None)
    text = compact(answer)
    if len(text) > 39000:  # Leave room below the MCP reply limit even for a large counterexample.
        answer.pop("after", None)
        answer.pop("result", None)
        answer["omitted"] = True
        answer["diagnostics"] = [{"code": d["code"], "message": d["message"][:512]} for d in answer["diagnostics"]]
        text = compact(answer)
    print(text)
    return int(not answer["ok"])
