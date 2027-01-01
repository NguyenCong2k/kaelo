"""Public Prover orchestration: promise discovery, caching, trust, hints, and identity."""
from __future__ import annotations

from core.layout import FLOAT_TYPES
from core.tree import ForStmt, ParallelForStmt, WhileStmt, walk
from sema.names.prelude import of_library
from tools.linear import GiveUp
from tools.proof.engine import _Walk
from tools.obligations import ClauseSlots
from tools.proof.state import Bodiless, Promise, _callee, _giveup_reason

class Prover:
    def __init__(self, typed, checked: bool | None = None):
        self.typed, self.done, self.busy = typed, {}, set()
        self.checked = typed.build.checked if checked is None else checked
        self.same_lists = {name for name, tf in typed.functions.items() if tf.module_id == "$std" and tf.ast.name.startswith("equal_lists__")}
        self.relied = {}  # name -> the functions whose contract or body had a part in what was found out about it
        self.walks = {}  # name -> the walk that `done` comes from
        self.giveup_detail = {}  # name -> construct string when GiveUp raised
        self.slot_cache = ClauseSlots()
        self._indirect_req_sigs = None
        self._mir_facts = {}
        self._mir_call_results = {}
        self._mir_session = None

    def mir_call_matches(self, name: str, site) -> bool | None:
        """Whether MIR facts confirm the direct call site `site` of `name` names the same callee."""
        if site is None or getattr(site, "callee", "*") == "*":
            return None
        key = (name, site.node_id, site.callee)
        if key not in self._mir_call_results:
            facts = self.mir_contract_facts(name)
            if facts is None:
                self._mir_call_results[key] = None
            else:
                from mir.facts import call_sites_by_site
                self._mir_call_results[key] = call_sites_by_site(facts).get(site.node_id) == site.callee
        return self._mir_call_results[key]

    def mir_contract_facts(self, name: str):
        """MIR facts for a function when lowering succeeds; None when it is outside MIR."""
        if name not in self._mir_facts:
            tf = self.typed.functions.get(name)
            facts = None
            if tf is not None and not of_library(tf.ast.span):
                try:
                    from mir.ir import MirError
                    from mir.lower import LoweringSession
                    from mir.facts import function_facts
                except Exception:
                    MirError = ()
                if MirError:
                    try:
                        if self._mir_session is None:
                            self._mir_session = LoweringSession(self.typed)
                        facts = function_facts(self._mir_session.lower(name))
                    except (MirError, KeyError):
                        facts = None
            self._mir_facts[name] = facts
        return self._mir_facts[name]

    @staticmethod
    def called(tf) -> set:
        return {c for t in (tf.call_targets, tf.method_calls) for c in map(_callee, t.values())}

    def indirect_require_sigs(self) -> set[tuple]:
        """Signatures `(params, ret)` of functions with `require` that are taken as first-class values."""
        if self._indirect_req_sigs is None:
            sigs = set()
            for tf in self.typed.functions.values():
                for canonical, params, ret in tf.fn_refs():
                    target = self.typed.functions.get(canonical)
                    if target and target.requires and not of_library(target.ast.span):
                        sigs.add((params, ret))
            self._indirect_req_sigs = sigs
        return self._indirect_req_sigs

    def indirect_calls(self, tf):
        """Indirect calls through function variables whose signature matches a referenced function with `require`."""
        sigs = self.indirect_require_sigs()
        if not sigs:
            return
        for n in walk((tf.ast.requires, tf.ast.body, tf.ast.ensures)):
            info = tf.fn_ptr_calls.get(n.node_id)
            if info and info.get("kind") == "indirect" and (tuple(info["params"]), info["ret"]) in sigs:
                yield tf.call_site(n, "*", 0), f"indirect call '{n.name}': target may have a require"

    def has(self, name) -> bool:
        """Is there anything to prove?"""
        tf = self.typed.functions[name]
        return (bool(tf.ast.ensures)
                or (name == "main" and bool(tf.ast.requires))
                or any(c in self.typed.functions and self.typed.functions[c].ast.requires for c in self.called(tf))
                or any(True for _ in self.indirect_calls(tf)))

    def _identified(self, name: str, kind: str, index: int, p: Promise) -> Promise:
        """Attach the stable obligation identity once, for cold and warm (memory-cached) results alike."""
        if p.obligation_id:
            return p
        if kind == "ensure":
            facts = self.mir_contract_facts(name)
            if facts is not None:
                from mir.facts import obligation_ids_by_site
                tf = self.typed.functions.get(name)
                clauses = tf.ast.ensures if tf is not None else ()
                if 0 <= index < len(clauses):
                    oid = obligation_ids_by_site(facts).get(("ensure", clauses[index].node_id))
                    if oid:
                        return p._replace(obligation_id=oid)
        callee_require = ""
        if kind == "calls":
            site = getattr(p, "call_site", None)
            if site is not None and getattr(site, "callee", "*") != "*":
                # Only trust the caller's MIR facts for the callee obligation id when they do not
                # contradict the source call site; otherwise identity falls back to AST slots.
                confirmed = self.mir_call_matches(name, site)
                callee_tf = self.typed.functions.get(site.callee)
                if confirmed is not False and callee_tf is not None and callee_tf.ast.requires:
                    clause = next((i for i, c in enumerate(callee_tf.ast.requires)
                                   if c.node_id == site.require_id), None)
                    callee_facts = self.mir_contract_facts(site.callee)
                    if clause is not None and callee_facts is not None:
                        from mir.facts import obligation_ids_by_site
                        callee_require = obligation_ids_by_site(callee_facts).get(
                            ("require", callee_tf.ast.requires[clause].node_id), "")
        from tools.obligations import identity
        oid, group, slot = identity(self.typed, name, kind, index, p, slots=self.slot_cache,
                                    callee_require=callee_require)
        return p._replace(obligation_id=oid, obligation_group=group, obligation_slot=slot)

    def promises(self, name) -> tuple[list[Promise], list[Promise]]:
        """(each `ensure`, each `require` of a function it calls)"""
        tf = self.typed.functions[name]
        if tf.before:
            sigs = tf.indirect_sigs()
            if tf.before.ensures is None or (sigs and any(sig in self.indirect_require_sigs() for sig in sigs)):
                raise Bodiless(name)
            parts = []
            for kind, part in (("ensure", tf.before.ensures), ("calls", tf.before.calls)):
                entries = []
                for i, item in enumerate(part):
                    down, text = item[0], item[1]
                    oid, group, slot = (item[2], item[3], item[4]) if len(item) >= 5 else ("", "", "")
                    p = Promise(tf.ast.span.line + down, text, True, "proven", None, oid, group, slot)
                    entries.append(p if oid else self._identified(name, kind, i, p))
                parts.append(tuple(entries))
            return parts[0], parts[1]
        if not self.has(name):
            return [], []
        if name not in self.done:
            self.busy.add(name)
            try:
                own, calls = self.shown(name, trust=True)
                if not all(p.proven for p in own) and name in self.called(tf):
                    own, calls = self.shown(name, trust=False)  # it may not count on itself
            except (GiveUp, RecursionError) as exc:
                why = _giveup_reason(exc)
                if why == "unsupported" and str(exc):
                    self.giveup_detail[name] = str(exc)
                own, calls = [Promise(c.span.line, text, False, why) for c, text in zip(tf.ast.ensures, tf.ensures)], self._unproven_calls(tf, why)
            own = tuple(self._identified(name, "ensure", i, p) for i, p in enumerate(own))
            calls = tuple(self._identified(name, "calls", i, p) for i, p in enumerate(calls))
            self.busy.discard(name)
            self.done[name] = own, calls
        return self.done[name]

    def required_calls(self, tf):
        """The calls still in the typed tree. Rewriting an expression can leave the old
        node in call_targets as well as the new one, e.g. in print(f(x))."""
        if tf.canonical_name == "main" and tf.requires:
            for clause, req in zip(tf.ast.requires, tf.requires, strict=True):
                yield tf.call_site(clause, "main", clause.node_id), f"main: require {req}"
        for n in walk((tf.ast.requires, tf.ast.body, tf.ast.ensures)):
            name = _callee(tf.call_targets.get(n.node_id) or tf.method_calls.get(n.node_id))
            callee = self.typed.functions.get(name)
            if callee and callee.requires:
                for clause, req in zip(callee.ast.requires, callee.requires, strict=True):
                    yield tf.call_site(n, name, clause.node_id), f"{callee.ast.name}: require {req}"
        yield from self.indirect_calls(tf)

    def _unproven_calls(self, tf, reason: str = "unsupported") -> list[Promise]:
        """Every direct obligation when the body was not followed."""
        return [Promise(site.line, text, False, reason, site) for site, text in self.required_calls(tf)]

    def shown(self, name, trust):
        """What one walk through the function shows. If that is not all, and it calls short functions that promise nothing, a second
        one follows these into their bodies; that takes longer and may be too much, so what the first one has shown stays."""
        first = _Walk(self, name, trust)
        err = None
        try:
            own, calls = first.run()
        except (GiveUp, RecursionError) as exc:
            own, err = None, exc
        self.walks[name] = first
        if own is not None and all(p.proven for p in (*own, *calls.values())) or not first.helpers:
            if own is None:
                raise err
            return own, [*calls.values()]
        second = _Walk(self, name, trust, helped=True)
        try:
            more, found = second.run()
        except (GiveUp, RecursionError):
            if own is None:
                raise
            return own, [*calls.values()]
        self.walks[name] = second
        if own is not None:
            more = [a if a.proven else b for a, b in zip(own, more)]
            found = {key: p if p.proven else found.get(key, p._replace(proven=True, reason="proven")) for key, p in calls.items()}  # else it is never called there
        return more, [*found.values()]

    def holds(self, name) -> bool:
        """May a caller count on what this function promises?"""
        return name not in self.busy and all(p.proven for p in self.promises(name)[0])

    def hint(self, name: str, promise: Promise) -> str | None:
        """Actionable explanation for why a promise was not proven or was proven vacuously."""
        reason = promise.reason or ("proven" if promise.proven else "not_proven")
        if reason == "proven":
            return None
        if reason == "vacuous_require":
            return "preconditions are contradictory (no input can satisfy all require clauses)"
        if reason == "unreachable_return":
            return "function never returns normally along any feasible path"
        if reason == "fuel_exhausted":
            return "proof step limit reached; simplify branching or extract helper functions with contracts"
        if reason == "unsupported":
            detail = self.giveup_detail.get(name)
            return f"body uses unfollowed construct ({detail}); extract pure logic into a helper function" if detail else "body uses an unfollowed construct; extract pure logic into a helper function"
        if promise.call_site is not None and promise.call_site.callee == "*":
            return "indirect function-pointer call may reach a target with a require; add runtime guard or direct call"
        tf = self.typed.functions.get(name)
        if tf is not None:
            param_types = [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]
            if any(t in FLOAT_TYPES for t in param_types) and not any("is_finite" in r for r in tf.requires):
                return "float inputs may be NaN, infinite, or lose precision; add require x.is_finite() and bounded ranges"
            if promise.call_site is not None:
                return f"caller preconditions do not imply '{promise.text}'; strengthen require on '{tf.ast.name}'"
            if any(isinstance(n, (WhileStmt, ForStmt, ParallelForStmt)) for n in walk(tf.ast.body)):
                return "loop invariant or reduction bound could not be closed; add tighter require bounds or simplify loop updates"
        return "missing precondition or intermediate contract; add tighter require bounds or helper ensure clauses"
