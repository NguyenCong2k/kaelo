"""Where lists stay on the graphics card from one loop to the next.

Between two loops of @gpu functions a program often does nothing but count. Then the lists need not come home in between, and
nobody waits for the card. runtime/gpu.c keeps them there while `kaelort_gpu_stay` is on, and `kaelort_gpu_home` brings them back.

The rule that makes this safe: something is on the card only while the program runs statements that this file knows to touch
nothing but plain numbers. Before any other statement, and before the end of a variable that owns memory, everything comes home.
"""
from __future__ import annotations

from core.tree import (
    AssignStmt, Binary, BoolOp, BreakStmt, Call, Cast, Compare, CompoundAssignStmt, ContinueStmt, ExprStmt, Field, ForStmt, IfStmt, InOutArg,
    LetStmt, Lit, MethodCall, ParallelForStmt, RangeExpr, ReturnStmt, StructLit, TupleIndex, Unary, UnsafeStmt, Var, WhileStmt, operands,
)
from core.config import ContractPlan
from core.layout import PRIMITIVES

VIEWS = ("as_slice", "as_mut_slice", "__slice")


def on_gpu(tf) -> bool:
    return "gpu" in tf.attribute_flags


class Stay:
    """Knows it for one program."""
    def __init__(self, typed, config=None, contract_plan: ContractPlan | None = None):
        self.typed, self.config, self.known = typed, config or typed.build, {}
        self.contract_plan = contract_plan or ContractPlan()

    def lends(self, name) -> bool:
        """Whether lists may stay on the card during the function: it says where they have to come home."""
        if name not in self.known:
            tf = self.typed.functions[name]
            checked = (*(tf.ast.requires[i] for i in self.contract_plan.checked_requires(self.typed, tf, self.config)), *(ens for ens, _ in self.contract_plan.promised(tf, self.config.profile)))
            self.known[name] = False  # while it is looked at
            self.known[name] = on_gpu(tf) and self.simple(tf, tf.ast.body) and all(self.quiet(tf, x) for x in checked)
        return self.known[name]

    # ---- the loops that run on the card, and the calls of functions that have some ----
    def _call(self, tf, x) -> bool:
        return isinstance(x, Call) and (name := tf.call_targets.get(x.node_id)) in self.typed.functions and self.lends(name)

    def work(self, tf, tree) -> set[int]:
        """All of them in a tree."""
        if isinstance(tree, ParallelForStmt):
            return {tree.node_id} if on_gpu(tf) else set()
        if isinstance(tree, tuple):
            return set().union(*(self.work(tf, x) for x in tree))
        if not hasattr(tree, "node_id"):
            return set()
        inside = (getattr(tree, name) for name in tree.__dataclass_fields__ if name not in ("span", "node_id"))
        return set().union({tree.node_id} if self._call(tf, tree) else (), *(self.work(tf, x) for x in inside if isinstance(x, tuple) or hasattr(x, "node_id")))

    def _call_of(self, tf, s):
        """The call that is all that a statement does."""
        value = s.expr if isinstance(s, ExprStmt) else s.value if isinstance(s, (LetStmt, AssignStmt)) else None
        return value if self._call(tf, value) else None

    def _reached(self, tf, stmts) -> set[int]:
        found = set()
        for s in stmts or ():
            if isinstance(s, ParallelForStmt):
                found |= self.work(tf, s)
            elif call := self._call_of(tf, s):
                found.add(call.node_id)
            elif isinstance(s, (ForStmt, WhileStmt, UnsafeStmt)):
                found |= self._reached(tf, s.body)
            elif isinstance(s, IfStmt):
                found |= self._reached(tf, s.then_body) | self._reached(tf, s.else_body)
        return found

    def simple(self, tf, stmts) -> bool:
        """Whether each of them is a statement, and not somewhere in the middle of one."""
        return self.work(tf, tuple(stmts)) == self._reached(tf, stmts)

    def worth_it(self, tf, stmts) -> bool:
        """Whether a loop finds here what the one before it left on the card. If all comes home in between, it is better sent in pieces."""
        met = []
        self._there(tf, stmts, False, met)
        return bool(met)

    def _there(self, tf, stmts, there, met) -> bool:
        """Can something be on the card after these statements? `there`: could it before them? `met`: work that finds something."""
        for s in stmts or ():
            quiet = self.quiet(tf, s)
            there = there and quiet
            if isinstance(s, ParallelForStmt) or self._call_of(tf, s):
                if there:
                    met.append(s)
                there = quiet or isinstance(s, ParallelForStmt)
            elif isinstance(s, IfStmt):
                there = self._there(tf, s.then_body, there, met) | self._there(tf, s.else_body, there, met)
            elif isinstance(s, UnsafeStmt):
                there = self._there(tf, s.body, there, met)
            elif isinstance(s, (ForStmt, WhileStmt)):
                asks = isinstance(s, WhileStmt) and not self.quiet(tf, s.test)  # this brings all home, each time
                once = self._there(tf, s.body, there and not asks, met)
                there = not asks and (self._there(tf, s.body, once, met) or there)
        return there and not any(isinstance(s, LetStmt) and not self._plain(tf.decl_types.get(s.node_id)) for s in stmts or ())

    # ---- what the processor does in between ----
    def quiet(self, tf, x) -> bool:
        """Does this touch nothing but plain numbers? For a statement with work for the card in it: what stands around the work."""
        if x is None:
            return True
        if isinstance(x, tuple):
            return all(self.quiet(tf, y) for y in x)
        if isinstance(x, ParallelForStmt):
            return on_gpu(tf) and self.quiet(tf, (x.iterable, *[x.threads] * (x.threads is not None)))
        if isinstance(x, (LetStmt, AssignStmt, ExprStmt)) and (call := self._call_of(tf, x)):
            return all(self._lent(tf, a) for a in call.args) and (isinstance(x, ExprStmt) or self._plain(tf.expr_types.get(call.node_id))) \
                and (not isinstance(x, AssignStmt) or isinstance(x.target, Var))
        inner = bool(self.work(tf, x))
        if isinstance(x, IfStmt):
            return self.quiet(tf, x.test) and (inner or self.quiet(tf, x.then_body) and self.quiet(tf, x.else_body))
        if isinstance(x, (ForStmt, WhileStmt)):
            if isinstance(x, WhileStmt) and inner:
                return True  # its test is asked for each time
            return self.quiet(tf, x.iterable if isinstance(x, ForStmt) else x.test) and (inner or self.quiet(tf, x.body))
        if isinstance(x, UnsafeStmt):
            return inner or self.quiet(tf, x.body)
        if isinstance(x, LetStmt):
            return self._plain(tf.decl_types.get(x.node_id)) and self.quiet(tf, x.value)
        if isinstance(x, (AssignStmt, CompoundAssignStmt)):
            return isinstance(x.target, Var) and self.quiet(tf, (x.target, x.value))
        if isinstance(x, ReturnStmt):
            return self.quiet(tf, x.value)
        if isinstance(x, (BreakStmt, ContinueStmt, Lit)):
            return True
        if isinstance(x, RangeExpr):
            return self.quiet(tf, (x.start, x.end))
        if isinstance(x, Field) and x.name == "len" and isinstance(x.obj, Var):
            return True
        if not self._plain(tf.expr_types.get(x.node_id)):
            return False
        if isinstance(x, Var):
            return True
        if isinstance(x, MethodCall) and (x.node_id in tf.method_calls or tf.expr_types.get(x.obj.node_id) not in PRIMITIVES):
            return False
        return isinstance(x, (Unary, Binary, Compare, BoolOp, Cast, Field, MethodCall, StructLit)) and all(self.quiet(tf, y) for y in operands(x))

    def _plain(self, t) -> bool:
        from .card import goes_there
        return bool(t) and goes_there(self.typed, t) and not self.typed.lies_in_memory(t)

    def _lent(self, tf, x) -> bool:
        """An argument that is a plain value, or a variable: a list that is made for the call alone ends with it."""
        while isinstance(x, (InOutArg, Field, TupleIndex)) or isinstance(x, MethodCall) and x.name in VIEWS:
            if isinstance(x, MethodCall) and not self.quiet(tf, x.args):
                return False
            x = x.expr if isinstance(x, InOutArg) else x.obj
        return isinstance(x, Var) or self.quiet(tf, x)
