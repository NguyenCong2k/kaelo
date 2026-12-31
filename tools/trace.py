"""A bounded record of one interpreted call. No expression is evaluated a second time to show it."""
from __future__ import annotations

import json
import math
import re
import threading
from collections import OrderedDict, deque
from itertools import count, islice

from core.diagnostics import KaeloDiagnosticError
from core.tree import (
    AssignStmt, BreakStmt, Call, CompoundAssignStmt, ContinueStmt, ExprStmt, ForStmt, IfExpr, IfStmt, InOutArg, Index,
    LetStmt, MethodCall, ParallelForStmt, ReturnStmt, TupleLetStmt, Var, WhileStmt, walk,
)
from interp.crew import Crew
from interp.library import Table, Text
from interp.machine import CMP_FUNCS, EnumValue, Interpreter, SliceView, _KaeloVec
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


SLICE_CAP = 50_000


def _read_decls(node, tf) -> set[int]:
    """Every resolved local/parameter `decl_id` read inside an AST expression/statement (zero re-evaluation)."""
    if node is None:
        return set()
    return {tf.resolved[n.node_id] for n in walk(node) if isinstance(n, Var) and n.node_id in tf.resolved}


def _has_early_exit(stmts) -> bool:
    return any(isinstance(n, (ReturnStmt, BreakStmt, ContinueStmt)) for n in walk(stmts))


class _Path(threading.local):
    def __init__(self):
        self.depth = -1
        self.loops = []
        self.calls = []
        self.site = None
        self.indexed = {}
        self.conditions = set()
        self.frames = []  # stack of [frame_id, ctrl_stack, pending_ret_seqs, tail_deps]
        self.cur_stmt = None
        self.pending_call_deps = None


class _Crew(Crew):
    """Waiting parallel branches take turns on separate threads. Each inherits its own path."""
    def __init__(self, path):
        super().__init__()
        self.path = path

    def _start(self, work):
        depth, loops, calls = self.path.depth, self.path.loops.copy(), self.path.calls.copy()
        frames = [[fid, ctrl.copy(), [], set()] for fid, ctrl, _, _ in self.path.frames]

        def branch():
            self.path.depth, self.path.loops, self.path.calls = depth, loops, calls
            self.path.frames = frames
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
        self.slice_target = getattr(ns, "slice_target", None)
        self.steps, self.total, self.room = deque(), 0, 30000
        self.callers = []
        self.failure = None
        # Dynamic backward slicing state (active only when --slice is requested)
        self._frame_ids = count(1)
        self.records: OrderedDict[int, dict] = OrderedDict()
        self.pinned: dict[int, dict] = {}
        self.deps: dict[int, set[int]] = {}
        self.evicted = 0
        self.frame_defs: dict[int, dict[int, int]] = {}
        self.obj_defs: dict[int, int] = {}
        self.var_last_seq: dict[tuple[str, str], int] = {}
        self.any_var_last_seq: dict[str, int] = {}
        self.top_return_seq: int | None = None
        self.error_seed: set[int] = set()
        self.matched_seq: int | None = None

    def _cur_frame(self):
        return self.path.frames[-1] if self.path.frames else None

    def _deps_of(self, decls: set[int], env=None, tf=None, *, consume_rets: bool = False) -> set[int]:
        if not self.slice_target:
            return set()
        fr = self._cur_frame()
        if fr is None:
            return set()
        fid, ctrl, rets, _ = fr
        out = set(ctrl)
        defs = self.frame_defs.get(fid, {})
        for d in decls:
            if (seq := defs.get(d)) is not None:
                out.add(seq)
            if env is not None and d in env:
                val = env[d]
                if not isinstance(val, (bool, int, float, type(None))) and (oseq := self.obj_defs.get(id(val))) is not None:
                    out.add(oseq)
        if rets:
            out.update(rets)
            if consume_rets:
                rets.clear()
        return out

    def _record_def(self, tf, decl_id: int | None, name: str, seq: int, val=None) -> None:
        if not self.slice_target or not seq:
            return
        fr = self._cur_frame()
        if fr is not None and decl_id is not None:
            self.frame_defs.setdefault(fr[0], {})[decl_id] = seq
        fn = plain_name(tf.canonical_name or tf.ast.name)
        self.var_last_seq[(fn, name)] = seq
        self.any_var_last_seq[name] = seq
        if val is not None and not isinstance(val, (bool, int, float, type(None))):
            self.obj_defs[id(val)] = seq

    def _store_slice_event(self, seq: int, step: dict, dep_seqs, *, pin: bool = False) -> None:
        if pin:
            self.pinned[seq] = step
        else:
            if len(self.records) + len(self.pinned) >= SLICE_CAP and self.records:
                old_seq, _ = self.records.popitem(last=False)
                self.deps.pop(old_seq, None)
                self.evicted += 1
            self.records[seq] = step
        if dep_seqs:
            self.deps[seq] = set(dep_seqs) - {seq}

    def reach_out(self, what):
        if what != "sleep":
            raise self._runtime_error(f"trace cannot repeat '{what}' safely")

    def write(self, text, line):
        # Keep the JSON stream separate from the program's output.
        pass

    def location(self, tf, span):
        return {"fn": plain_name(tf.canonical_name or tf.ast.name), "line": span.line, "depth": self.path.depth,
                "rounds": [index for _, _, index in self.path.loops if index >= 0]}

    def event(self, kind, tf, span, pairs=(), *, dep_seqs=None, **more) -> int:
        if of_library(tf.ast.span):
            return 0
        selected, hit = {}, False
        for k, v in pairs:
            if k.startswith("__"):
                continue
            matched = self.matches and self.matches(tf, k, v, more)
            if matched or not self.watch or k in self.watch:
                selected[k] = v
            if matched:
                hit = True
        if kind == "set" and not selected and not self.slice_target:
            return 0
        self.total += 1
        seq = self.total
        if self.slice_target:
            step = {"seq": seq, "event": kind, **self.location(tf, span)}
            step.update({k: preview(v) for k, v in more.items()})
            if selected:
                step["vars"] = {k: preview(v) for k, v in selected.items()}
            elif pairs:
                vis = {k: preview(v) for k, v in pairs if not k.startswith("__")}
                if vis:
                    step["vars"] = vis
            if len(compact(step)) + 1 > 3500:
                step = {"seq": seq, "event": kind, "line": span.line, "depth": self.path.depth, "omitted": True}
            self._store_slice_event(seq, step, dep_seqs, pin=(kind == "call" and self.path.depth == 0))
            if hit:
                self.matched_seq = seq
                self.callers = self.stack()
                raise _Matched
            return seq
        if not self.until and (self.total <= self.skip or len(self.steps) >= self.limit or not self.room):
            return seq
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
            return seq
        self.steps.append((size, step))
        self.room -= size
        if hit:
            self.callers = self.stack()
            raise _Matched
        return seq

    def stack(self):
        return [{"fn": plain_name(tf.canonical_name or tf.ast.name)[:100], "line": e.span.line}
                for tf, e, _ in self.path.calls[-16:]]

    def failed(self, tf, span):
        if self.failure is None and not of_library(tf.ast.span):
            self.failure = self.location(tf, span)
            self.callers = self.stack()
            if self.slice_target:
                fr = self._cur_frame()
                if fr is not None:
                    self.error_seed.update(fr[1])
                    self.error_seed.update(fr[2])
                    self.error_seed.update(fr[3])
                    if self.path.cur_stmt is not None:
                        self.error_seed.update(self._deps_of(_read_decls(self.path.cur_stmt, tf)))
                    for seq in self.frame_defs.get(fr[0], {}).values():
                        if not self.error_seed:
                            self.error_seed.add(seq)

    def call_function(self, name, args, inout_flags=None):
        tf = self.typed.functions[name]
        # Only enter the caller stack once the arguments have finished evaluating.
        site, self.path.site = self.path.site, None
        call_deps = None
        if self.slice_target:
            call_deps = self.path.pending_call_deps
            self.path.pending_call_deps = None
            if call_deps is None and site:
                call_deps = self._deps_of(_read_decls(site[1], site[0]), consume_rets=True)
        if site:
            self.path.calls.append(site)
        self.path.depth += 1
        fid = next(self._frame_ids) if self.slice_target else 0
        if self.slice_target:
            self.path.frames.append([fid, [], [], set()])
            self.path.pending_call_deps = call_deps
        ret_seq = 0
        try:
            result = super().call_function(name, args, inout_flags)
            ret_deps = None
            if self.slice_target:
                fr = self._cur_frame()
                ret_deps = set(fr[1]) | set(fr[2]) | set(fr[3]) if fr else set()
            ret_seq = self.event("return", tf, tf.ast.span, dep_seqs=ret_deps, result=result)
            if self.slice_target and self.path.depth == 0 and ret_seq:
                self.top_return_seq = ret_seq
        except KaeloDiagnosticError as e:
            self.failed(tf, e.diagnostic.span or tf.ast.span)
            raise
        finally:
            self.path.depth -= 1
            if self.slice_target:
                self.path.frames.pop()
                if ret_seq and self.path.frames:
                    self.path.frames[-1][2].append(ret_seq)
            if site:
                caller, call, index = self.path.calls.pop()
        if site and result is False and call.name == "$std::equal_lists":
            a, b = args
            if len(a) != len(b):
                dseq = self.event("difference", caller, call.span, left_length=len(a), right_length=len(b))
            elif index is not None:
                dseq = self.event("difference", caller, call.span, index=index, left=a[index], right=b[index])
            else:
                dseq = 0
            if self.slice_target and dseq:
                self.error_seed.add(dseq)
        return result

    def _holds(self, kind, clauses, texts, tf, env):
        if kind == "require":
            cdeps = self.path.pending_call_deps if self.slice_target else None
            self.path.pending_call_deps = None
            pairs = [(p.name, env[p.node_id]) for p in tf.ast.params]
            cseq = self.event("call", tf, tf.ast.span, pairs, dep_seqs=cdeps)
            if self.slice_target and cseq:
                fr = self._cur_frame()
                if fr is not None:
                    fr[1].append(cseq)
                for p, (_, v) in zip(tf.ast.params, pairs):
                    self._record_def(tf, p.node_id, p.name, cseq, v)
        try:
            super()._holds(kind, clauses, texts, tf, env)
        except KaeloDiagnosticError:
            if self.slice_target:
                for clause in clauses:
                    self.error_seed.update(self._deps_of(_read_decls(clause, tf), env, tf))
            raise

    def _match_body(self, arm, tf, env, bind_id=None):
        # Channel iteration and while-let also bind their values through a match arm.
        bound = [(bind_id, arm.pattern.bind_name, env[bind_id])] if bind_id is not None else [
            (b.node_id, b.name, env[b.node_id]) for b in arm.pattern.bindings or () if b.node_id in env]
        if bound:
            pairs = [(name, val) for _, name, val in bound]
            dseqs = self._deps_of(set(), env, tf, consume_rets=True) if self.slice_target else None
            sseq = self.event("set", tf, arm.span, pairs, dep_seqs=dseqs)
            for decl_id, name, val in bound:
                self._record_def(tf, decl_id, name, sseq, val)
        return super()._match_body(arm, tf, env, bind_id)

    def _exec_loop_body(self, body, tf, env, label=None):
        loops = self.path.loops
        stmt, numbers, _ = loops[-1]
        loops[-1] = stmt, numbers, next(numbers)
        pairs = () if isinstance(stmt, WhileStmt) else [(stmt.var, env[stmt.node_id])]
        ldeps = None
        if self.slice_target:
            hdr = stmt.test if isinstance(stmt, WhileStmt) else stmt.iterable
            ldeps = self._deps_of(_read_decls(hdr, tf), env, tf, consume_rets=True)
        lseq = self.event("loop", tf, stmt.span, pairs, dep_seqs=ldeps)
        pushed = False
        if self.slice_target and lseq:
            if not isinstance(stmt, WhileStmt):
                self._record_def(tf, stmt.node_id, stmt.var, lseq, env[stmt.node_id])
            fr = self._cur_frame()
            if fr is not None:
                fr[1].append(lseq)
                pushed = True
        try:
            action = super()._exec_loop_body(body, tf, env, label)
        finally:
            if pushed:
                self._cur_frame()[1].pop()
            loops[-1] = stmt, numbers, -1  # A while test between rounds is outside both bodies.
        return action

    def _seq_set(self, obj, idx, value, node=None):
        super()._seq_set(obj, idx, value, node)
        if isinstance(node, Index):
            # The element may lie outside the preview. Do not evaluate its index again.
            self.path.indexed[id(node)] = {"index": idx, "value": value}

    def changed(self, target, tf, env, span, rhs_decls=None):
        element = self.path.indexed.pop(id(target), {})
        root = owner(target)
        if isinstance(root, Var) and (key := tf.resolved.get(root.node_id)) in env:
            dseqs = self._deps_of(rhs_decls or set(), env, tf, consume_rets=True) if self.slice_target else None
            sseq = self.event("set", tf, span, [(root.name, env[key])], dep_seqs=dseqs, **element)
            self._record_def(tf, key, root.name, sseq, env[key])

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
            if self.slice_target:
                self.path.pending_call_deps = self._deps_of(_read_decls(e, tf), env, tf)
            try:
                value = super().eval_expr(e, tf, env)
            finally:
                self.path.site = outer
                self.path.pending_call_deps = None
        else:
            value = super().eval_expr(e, tf, env)
        if condition:
            bdeps = self._deps_of(_read_decls(e, tf), env, tf, consume_rets=True) if self.slice_target else None
            bseq = self.event("branch", tf, e.span, dep_seqs=bdeps, taken=bool(value))
            if self.slice_target and bseq and (fr := self._cur_frame()) is not None:
                if isinstance(self.path.cur_stmt, IfStmt) and e is self.path.cur_stmt.test:
                    fr[1].append(bseq)
                else:
                    fr[3].add(bseq)
        if isinstance(e, (Call, MethodCall)):
            call_reads = _read_decls(e, tf) if self.slice_target else None
            for a in e.args:
                if isinstance(a, InOutArg):
                    self.changed(a.expr, tf, env, e.span, call_reads)
            if isinstance(e, MethodCall) and tf.mutates_receiver(e):
                self.changed(e.obj, tf, env, e.span, call_reads)
        return value

    def exec_stmt(self, stmt, tf, env):
        loop = isinstance(stmt, (ForStmt, WhileStmt, ParallelForStmt))
        if loop:
            self.path.loops.append((stmt, count(), -1))
        elif isinstance(stmt, IfStmt):
            self.path.conditions.add(id(stmt.test))
        prev_stmt = self.path.cur_stmt
        self.path.cur_stmt = stmt
        ctrl_mark = len(self._cur_frame()[1]) if self.slice_target and self._cur_frame() else 0
        keep_branch_ctrl = self.slice_target and isinstance(stmt, IfStmt) and _has_early_exit((stmt.then_body, stmt.else_body))
        try:
            super().exec_stmt(stmt, tf, env)
        except KaeloDiagnosticError as e:
            self.failed(tf, e.diagnostic.span or stmt.span)
            raise
        except BaseException:
            if self.slice_target and isinstance(stmt, ReturnStmt) and (fr := self._cur_frame()) is not None:
                fr[3] = self._deps_of(_read_decls(stmt.value, tf), env, tf, consume_rets=True)
            raise
        finally:
            self.path.cur_stmt = prev_stmt
            if self.slice_target and not keep_branch_ctrl and (fr := self._cur_frame()) is not None and len(fr[1]) > ctrl_mark:
                del fr[1][ctrl_mark:]
            if loop:
                self.path.loops.pop()
                # std/lists.klo returns from its loop on the first unequal pair.
                # Keep that index so custom equality never has to run a second time.
                if isinstance(stmt, ForStmt) and of_library(tf.ast.span) and self.path.calls:
                    caller, call, _ = self.path.calls[-1]
                    if call.name == "$std::equal_lists":
                        self.path.calls[-1] = caller, call, env.get(stmt.node_id)
        if isinstance(stmt, LetStmt):
            dseqs = self._deps_of(_read_decls(stmt.value, tf), env, tf, consume_rets=True) if self.slice_target else None
            sseq = self.event("set", tf, stmt.span, [(stmt.name, env[stmt.node_id])], dep_seqs=dseqs)
            self._record_def(tf, stmt.node_id, stmt.name, sseq, env[stmt.node_id])
        elif isinstance(stmt, TupleLetStmt):
            info = tf.tuple_lets[stmt.node_id]
            ids = [d for d, _, _ in info["decls"]] if "decls" in info else [info["left_decl"], info["right_decl"]]
            dseqs = self._deps_of(_read_decls(stmt.value, tf), env, tf, consume_rets=True) if self.slice_target else None
            bound = [(d, n, env[d]) for n, d in zip(stmt.names, ids) if d in env]
            sseq = self.event("set", tf, stmt.span, [(n, v) for _, n, v in bound], dep_seqs=dseqs)
            for d, n, v in bound:
                self._record_def(tf, d, n, sseq, v)
        elif (target := written(stmt)) is not None:
            if self.slice_target:
                rhs = stmt.value if isinstance(stmt, (AssignStmt, CompoundAssignStmt)) else None
                if isinstance(stmt, AssignStmt) and isinstance(target, Var):
                    rhs_decls = _read_decls(rhs, tf)
                else:
                    rhs_decls = _read_decls(rhs, tf) | _read_decls(target, tf)
            else:
                rhs_decls = None
            self.changed(target, tf, env, stmt.span, rhs_decls)
        elif self.slice_target and isinstance(stmt, ReturnStmt) and (fr := self._cur_frame()) is not None:
            fr[3] = self._deps_of(_read_decls(stmt.value, tf), env, tf, consume_rets=True)
        elif self.slice_target and isinstance(stmt, ExprStmt) and (fr := self._cur_frame()) is not None:
            fr[3] = self._deps_of(_read_decls(stmt.expr, tf), env, tf, consume_rets=True)

    def build_slice(self) -> tuple[list[dict], dict]:
        """Compute backward dynamic slice from `self.slice_target` over recorded dependency edges."""
        target = self.slice_target
        seeds: set[int] = set()
        if target == "error":
            seeds = set(self.error_seed)
            if not seeds and self.matched_seq is not None:
                seeds.add(self.matched_seq)
        elif target == "result":
            if self.top_return_seq is not None:
                seeds.add(self.top_return_seq)
        else:
            if "::" in target:
                fn, var = target.split("::", 1)
                if (seq := self.var_last_seq.get((fn, var))) is not None:
                    seeds.add(seq)
            elif (seq := self.any_var_last_seq.get(target)) is not None:
                seeds.add(seq)
            if self.matched_seq is not None and not seeds:
                seeds.add(self.matched_seq)
        reachable: set[int] = set()
        stack = list(seeds)
        while stack:
            cur = stack.pop()
            if cur in reachable:
                continue
            reachable.add(cur)
            for parent in self.deps.get(cur, ()):
                if parent not in reachable:
                    stack.append(parent)
        missing = sum(1 for s in reachable if s not in self.records and s not in self.pinned)
        ordered = [rec for s in sorted(reachable) if (rec := self.records.get(s) or self.pinned.get(s)) is not None]
        if len(ordered) > self.limit:
            ordered = ordered[-self.limit:]
        # Enforce the 30KB room budget, keeping the most recent causal steps
        kept: list[dict] = []
        used = 0
        for step in reversed(ordered):
            sz = len(compact(step)) + 1
            if used + sz > 30000 and kept:
                break
            kept.append(step)
            used += sz
        kept.reverse()
        meta = {
            "target": target, "kept": len(kept), "causal": len(reachable),
            "recorded": len(self.records) + len(self.pinned), "truncated": bool(self.evicted or missing),
            "evicted": self.evicted, "missing": missing,
        }
        return kept, meta


def replay_slice(checked, fn_name: str, raw_args: list, *, slice_target: str = "error", limit: int = 40) -> dict:
    """Run one interpreted call in-process with dynamic backward slicing using typed `raw_args`."""
    import random
    from types import SimpleNamespace
    from tools.autotest import Values

    tf = checked.typed.functions[fn_name]
    ns = SimpleNamespace(watch=(), skip=0, limit=limit, until=None, slice_target=slice_target)
    vm = _Trace(checked.typed, ns)
    values = Values(checked.typed, set(), set(), random.Random(0))
    kinds = [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]
    args = [values.give(vm, a, k) for a, k in zip(raw_args, kinds)]
    modes = [p.mode == "inout" for p in tf.ast.params]
    error_diag = None
    try:
        interpreted(lambda: vm.call_function(fn_name, args, modes))
    except _Matched:
        pass
    except Refused as stopped:
        error_diag = [d.to_dict() for d in stopped.diagnostics]
    steps, meta = vm.build_slice()
    lines = list(dict.fromkeys(s["line"] for s in steps if "line" in s))
    out = {
        "complete": not meta["truncated"] and meta["kept"] == meta["causal"],
        "truncated": meta["truncated"],
        "lines": lines,
        "causal": meta["causal"],
        "kept": meta["kept"],
        "evicted": meta["evicted"],
        "missing": meta["missing"],
        "steps": steps,
    }
    if vm.failure is not None:
        out["failed_at"] = vm.failure
    if vm.callers:
        out["callers"] = vm.callers
    if error_diag:
        out["error"] = error_diag[0]["message"]
    return out


def trace(ns):
    if ns.skip < 0 or not 1 <= ns.limit <= 500:
        refuse("skip must be nonnegative and limit must be between 1 and 500")
    slice_target = getattr(ns, "slice_target", None)
    if (ns.until is not None or slice_target is not None) and ns.skip:
        refuse("use until or slice without skip")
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
    if slice_target is not None:
        answer["steps"], answer["slice"] = vm.build_slice()
    else:
        answer["steps"] = [step for _, step in vm.steps]
    if ns.until:
        answer.setdefault("stopped", "return" if answer["ok"] else "error")
    if vm.callers:
        answer["callers"] = vm.callers
    end = ns.skip + len(vm.steps)
    answer.update(total=vm.total, next_skip=end if not ns.until and slice_target is None and end < vm.total else None)
    text = compact(answer)
    if len(text) > 39000:  # Leave room below the MCP reply limit even for a large counterexample.
        answer.pop("after", None)
        answer.pop("result", None)
        answer["omitted"] = True
        answer["diagnostics"] = [{"code": d["code"], "message": d["message"][:512]} for d in answer["diagnostics"]]
        text = compact(answer)
    print(text)
    return int(not answer["ok"])
