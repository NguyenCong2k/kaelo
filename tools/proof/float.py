"""Float interval refinement and comparison facts mixed into the symbolic walker."""
from __future__ import annotations

from tools import floats as fl
from tools.floats import FVal
from tools.linear import FALSE, TRUE, negated
from tools.proof.state import State


class FloatProofs:
    def _narrow_f(self, v: FVal, state: State | None) -> FVal:
        if state is not None and state.fbounds and v.expr in state.fbounds:
            return fl.meet(v, state.fbounds[v.expr])
        return v

    def _apply_f(self, state: State, formula) -> State | None:
        if formula[0] == "and":
            for part in formula[1]:
                state = self._apply_f(state, part)
                if state is None:
                    return None
            return state
        if (info := self.float_facts.preds.get(formula)) is not None:
            truth = True
        elif (info := self.float_facts.preds.get(negated(formula))) is not None:
            truth = False
        else:
            return state
        if info[0] == "pred":
            _, kind, a = info
            a2 = fl.refine_pred(kind, self._narrow_f(a, state), truth)
            return None if a2 is None else state.with_fbounds({a2.expr: a2})
        _, op, a, b = info
        res = fl.refine_compare(op, self._narrow_f(a, state), self._narrow_f(b, state), truth)
        if res is None:
            return None
        return state.with_fbounds({res[0].expr: res[0], res[1].expr: res[1]})

    def _refine_add(self, state: State, formula) -> State | None:
        s = state.add(formula)
        return None if s is None else self._apply_f(s, formula)

    def _f_compare(self, op: str, a: FVal, b: FVal, state: State | None):
        a, b = self._narrow_f(a, state), self._narrow_f(b, state)
        if not a.may_nan and not b.may_nan and self.float_facts.diffs.get((a.expr, b.expr)) == 0.0:
            return TRUE if op in ("==", "<=", ">=") else FALSE
        dec = fl.compare(op, a, b)
        if dec is not None:
            return TRUE if dec else FALSE
        fb = self.some_bool()
        self.float_facts.preds[fb] = ("cmp", op, a, b)
        return fb

    def _f_pred(self, kind: str, a: FVal, state: State | None):
        a = self._narrow_f(a, state)
        dec = fl.test_pred(kind, a)
        if dec is not None:
            return TRUE if dec else FALSE
        fb = self.some_bool()
        self.float_facts.preds[fb] = ("pred", kind, a)
        return fb
