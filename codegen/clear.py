"""Loops that need no check while they run.

A check inside a loop costs more than its own time: the processor can no longer take several rounds at once. Most of them ask
the same thing in every round, so they can be asked once, before the loop:

- `y * w + x - 1` grows or falls evenly with the variable of the loop. If it fits in the first round and in the last one, it
  fits in between. The same holds for `a[y * w + x - 1]`: both ends inside the list, all of it inside.
- `count += 1`, `total += x as int`: each round adds little, so the number of rounds says whether it can get too large.
- `n = n * 10 + digit` where a large `n` becomes 0 again: if it starts between 0 and that limit it stays there.
- `best[i] = best[i - n] + x`: does a round need what the last few wrote? Not if `n` is large enough, or if the loop goes down. LLVM cannot
  find that out, and then takes the rounds one by one even without any check.
- whether that sum fits is known from the largest number in `best`, which the program keeps in mind: see codegen/tops.py.

Others are asked while the loop runs, without leaving it:

- `total += x * 3 + 1` in a loop that writes nothing else: was every x small enough? How small it has to be follows from the
  number of rounds. If one was not, nothing is lost: the loop starts again. It is the same if all that it writes is
  `out[i] += x * y`, since that can be taken back. What is known to be small is also multiplied as something small, so such a
  loop can be faster than one that never asks.
- `out[i] = a[i] + b[i]`: was there any sum that did not fit?

`list.push(x)` in every round asks whether there is room. The room for all of them is made before the loop.

`plan` finds out which check is of which kind. `ClearMixin` writes the loop twice: without these checks, and as it is written.
The second one runs when a question has a wrong answer, so a program stops in the same place and with the same words as ever,
and one that is right is never stopped. The questions of the second group are only worth it if the processor can then take
several rounds at once: not if one round needs what the last one wrote, and not if some other check stays in the loop.
"""
from __future__ import annotations

from dataclasses import dataclass, field, replace
from functools import lru_cache

from core.layout import FLOAT_TYPES, INT_TYPES, NUM_TYPES, sizeof_bytes
from core.tree import (
    AssignStmt, Binary, BlockExpr, BoolOp, BreakStmt, Cast, Compare, CompoundAssignStmt, ContinueStmt, ExprStmt, Field, FieldInit, ForStmt, IfExpr, IfStmt, Index,
    LetStmt, Lit, MethodCall, ParallelForStmt, RangeExpr, StructLit, TupleIndex, TupleLetStmt, TupleLit, Unary, Var, WhileStmt, operands, render, walk,
)
from core.types import args_of, is_a, list_elem
from sema.common import NUMBER_METHODS, int_bits, int_range, is_unsigned
from sema.owners.places import field_path, has_index, owner, paths_conflict, written

from . import tops
from .tops import number
from .base import VarLoc, vec_ll_type

LARGEST_BODY = 400  # nodes; such a loop is written twice
LEAST_ROOM = 12     # numbers below 2 ** 12 are small enough anyway; it is not worth it to look for smaller ones
FAR = 1 << 48       # no two places in a list are so far apart
TRIES = 24          # so often a range may grow before it counts as endless
NEAR = 16           # so many rounds may go through the processor at once
FEW_ROUNDS = 8      # clang writes them out one by one and sees everything itself


class Stays(Exception):
    """This loop keeps its checks."""


@dataclass
class Sum:
    """A number that the loop only adds to."""
    target: object
    typ: str
    up: int = 0        # what a round adds at most
    down: int = 0      # what a round takes away at most
    parts: dict = field(default_factory=dict)  # those of which nothing is known before: node of the sum -> (that node, what is added)
    counter: int | None = None  # what every round adds, if it is always the same


@dataclass
class Plan:
    free: set[int] = field(default_factory=set)          # nodes that need no check
    flags: dict[int, tuple] = field(default_factory=dict)  # nodes of which a flag says afterwards that something did not fit: (node, type, what, its known factor or signs)
    tried: list[tuple] = field(default_factory=list)     # what is asked in the first and in the last round: (kind, node, the counters that have counted)
    sums: dict[tuple, Sum] = field(default_factory=dict)
    changed: dict[tuple, object] = field(default_factory=dict)  # the variables outside that the loop writes
    repeats: bool = True                                 # it writes nothing else, so it can be run again from the start
    undoes: bool = False                                 # it only adds to elements, so it can be taken back, and then run again
    small: dict[int, object] = field(default_factory=dict)  # numbers of which the loop finds out whether all of them were small
    rooms: tuple = ()                                    # how small: less than 2 ** rooms[n], if there are no more than 2 ** n rounds
    short: set[int] = field(default_factory=set)         # products of 64 bits whose two sides fit into 32: one instruction instead of eight
    pushes: dict[int, object] = field(default_factory=dict)  # `list.push(x)` in every round: the room for all of them is made before the loop
    span: tuple = ()                                     # of a `while`: the lower side of its test, the higher one, may they be equal, how much closer they get
    growth: object = None                                # codegen/tops.py: how much larger the numbers in some lists can get
    beyond: list = field(default_factory=list)           # of a `while`: a side of its test that changes. It is computed once more than there are rounds
    starts: tuple = ()                                   # (variable, from, to): if it starts in there it never leaves it
    apart_by: dict[int, tuple] = field(default_factory=dict)  # variable -> (its node, how large it must be so that places it sets apart are not too near)
    backwards: bool = False                              # this is the loop that takes everything back
    apart: bool = True                                   # no round needs another one, and no check is left in the loop

    @property
    def asks(self) -> bool:
        grows = self.growth and (self.growth.fits or any(self.growth.adds + self.growth.sets))
        return bool(self.flags or self.small or self.pushes or self.beyond or self.apart_by or self.starts or grows) or any(kind != "let" for kind, *_ in self.tried) or any(x.up or x.down or x.parts for x in self.sums.values())


class Look:
    """Goes through the body of one loop once."""
    def __init__(self, tf, typed, loop, checked, tracked=frozenset()):
        self.tf, self.typed, self.loop, self.checked, self.tracked, self.plan = tf, typed, loop, checked, tracked, Plan()
        self.values = {}  # what a `let` of the loop stands for
        self.reached = set()  # the places of lists that are asked for before the loop
        self.known = {}  # what `limit` found out, as long as nothing else is assumed
        self.even, self.limits, self.assumed = {}, {}, {}  # what `let` names in the loop: does it change evenly? what can it be?
        self.follows, self.seen, self.starts = {}, {}, ()  # variables with a range of their own, and that range at each place where one is read
        self.inside, self.counted, self.unsure = set(), frozenset(), False
        self.steps = {}  # variables that are the same in every round, and by which places in a list may be apart
        self.anyway = False
        self.long_products = False  # is there one of which no flag can say whether it fits?
        if isinstance(getattr(loop, "iterable", None), RangeExpr):
            low, high = self.limit(loop.iterable.start), self.limit(loop.iterable.end)
            self.even[loop.node_id] = True
            self.limits[loop.node_id] = low[0], max(low[0], high[1] - (not loop.iterable.inclusive))

    def typ(self, e):
        return self.tf.expr_types.get(e.target.node_id if isinstance(e, CompoundAssignStmt) else e.node_id)

    # ---- the whole ----
    def look(self) -> Plan | None:
        nodes = list(walk(self.loop.body))
        if len(nodes) > LARGEST_BODY or any(x.node_id in self.tf.never_runs for x in nodes):
            return None
        self.inside = {x.node_id for x in nodes if isinstance(x, (LetStmt, TupleLetStmt))}
        for s in nodes:
            if isinstance(s, TupleLetStmt):
                self.inside |= {d for d, _name, _type in self.tf.tuple_lets.get(s.node_id, {}).get("decls", ())}
        try:
            self._writes(nodes)
            self._counters()
            self._states()
            if isinstance(self.loop, WhileStmt):
                self._test()
            self.statements(self.loop.body, False)
        except Stays:
            return None
        plan = self.plan
        plan.apart = plan.apart and plan.changed.keys() == plan.sums.keys() and self._own_places(nodes)
        plan.growth = self.tracked and tops.growth(self, nodes, self.tracked) or None
        if plan.apart and not plan.repeats:
            if self._overwrites():  # it can be run again, too; is that better than a flag for everything?
                plan.repeats = self._measured(None if self.long_products else len(plan.flags) * 3 // 2)
            elif self.long_products:
                plan.undoes = self._can_undo(nodes) and self._measured()
            plan.apart = plan.repeats or not self.long_products or plan.undoes
        elif plan.apart:
            plan.apart = self._measured()
        if not plan.apart:
            plan.flags, plan.apart_by = {}, {}
            if plan.growth:
                plan.growth.again = True  # nobody asks whether the places are apart
        for total in plan.sums.values():
            if not plan.apart:
                total.parts = {}
            if total.parts and not (plan.repeats or plan.undoes):  # what it was before is known, but not what the rest of the memory was
                for node, (at, _value) in total.parts.items():
                    plan.flags[node] = at, total.typ, at.op, self.signs(at)
                total.parts = {}
        if plan.apart:
            self._short_products(nodes)
        return plan if plan.free or plan.flags or plan.small or plan.pushes or plan.growth else None

    # ---- a `while` that counts ----
    def _test(self):
        """`while i < n` ends in time if every round brings the two sides together by the same amount."""
        first, *others = parts = conditions(self.loop.test)
        if not isinstance(first, Compare) or first.op not in ("<", "<=", ">", ">="):
            raise Stays
        # numbers of two types are compared as i128
        low, high = [x.expr if isinstance(x, Cast) and int_wide(x.type) else x for x in ((first.left, first.right) if first.op[0] == "<" else (first.right, first.left))]
        if not number(self.typ(low)) or not number(self.typ(high)):
            raise Stays
        steps = self._step(low), self._step(high)
        if None in steps or steps[0] <= steps[1]:
            raise Stays
        self.plan.span = low, high, len(first.op) == 2, steps[0] - steps[1]
        for side, step in zip((low, high), steps):
            if step == 0:
                self.expr(side, True)
            elif not isinstance(side, Var):
                self.plan.beyond.append(side)
        for part in others:
            self.expr(part, True)
        self.unsure = len(parts) > 1 and any(self.varies(x) for x in others)

    def _step(self, e) -> int | None:
        """By how much this number grows in a round."""
        if self.evenly(e) == 0:
            return 0
        if isinstance(e, Var):
            total = self.plan.sums.get(self._key(e))
            return total.counter if total else None
        if isinstance(e, Binary) and e.op in ("+", "-"):
            left, right = self._step(e.left), self._step(e.right)
            return None if None in (left, right) else left + right if e.op == "+" else left - right
        return None

    def _measured(self, most=None) -> bool:
        """Finds the numbers from which all else is computed, no more than `most`, and how small they must be so that all of it fits."""
        plan, small, even, named = self.plan, {}, {}, set()
        added = [(at, value, total) for total in plan.sums.values() for at, value in total.parts.values()]
        known = {node: at for node, (at, _typ, what, _factor) in plan.flags.items() if what != "cast"}

        def find(e):
            if self.constant(e) is not None:
                return
            if isinstance(e, Var) and (decl := self.tf.resolved.get(e.node_id)) in self.values:
                if decl not in named:
                    named.add(decl)
                    find(self.values[decl])
                return
            if e.node_id in plan.flags and isinstance(e, (Binary, Unary)):
                for part in sides(e) if isinstance(e, Binary) else (e.operand,):
                    find(part)
            elif max(map(abs, self.limit(e))) >= 1 << LEAST_ROOM:
                if (parts := self._shorter(e)) is not None and len(parts) == 1:
                    find(parts[0])
                elif isinstance(e, (Var, Field)) and self.evenly(e) is not None and self._key(e)[0] not in self.inside:
                    even[e.node_id] = e
                else:
                    small[e.node_id] = e

        def look(room):
            """Does everything fit if these numbers are that small? How much does each sum then get in a round?"""
            self._assume(small | even, room)
            fits = all(self.fits(at) if not isinstance(at, MethodCall) else self.limit(at.obj)[0] > int_range(self.typ(at))[0] for at in known.values())
            sizes = [(total, max(map(abs, self.limit(value)))) for _at, value, total in added]
            self._assume({}, 0)
            return fits, [sum(size for other, size in sizes if other is total) + max(total.up, total.down) for total in plan.sums.values() if total.parts]
        for at in known.values():
            for part in sides(at) if isinstance(at, (Binary, CompoundAssignStmt)) else (at.operand if isinstance(at, Unary) else at.obj,):
                if part.node_id not in known:
                    find(part)
        for _at, value, _total in added:
            find(value)
        if not small and not even:
            return not known and not added
        if most is not None and len(small) > most:
            return False
        enoughs = [enough(total.typ) for total in plan.sums.values() if total.parts]
        rooms, looks = [], {room: look(room) for room in range(LEAST_ROOM, 63)}
        for n in range(65):
            fine = [room for room, (fits, sizes) in looks.items() if fits and all(size << n <= limit for size, limit in zip(sizes, enoughs))]
            rooms.append(max(fine, default=0))
        if not any(rooms[8:]):
            return False  # not even for 256 rounds
        plan.small, plan.rooms = small, tuple(rooms)
        plan.tried += [("small", e, frozenset()) for e in even.values()]
        plan.free |= known.keys() | {at.node_id for at, *_ in added}
        plan.flags = {node: flag for node, flag in plan.flags.items() if node not in known}
        self._assume(small | even, max(rooms))
        return True

    def _assume(self, small, room):
        self.known, self.assumed = {}, {node: (0 if is_unsigned(self.typ(e)) else -1 << room, (1 << room) - 1) for node, e in small.items()}

    def _short_products(self, nodes):
        def short(e):
            low, high = self.limit(e)
            return 0 <= low and high < 1 << 32 if is_unsigned(self.typ(e)) else -1 << 31 <= low and high < 1 << 31
        self.plan.short = {x.node_id for x in nodes if x.node_id in self.plan.free and isinstance(x, (Binary, CompoundAssignStmt)) and x.op == "*"
                           and int_bits(self.typ(x)) == 64 and all(map(short, sides(x)))}

    def _own_places(self, nodes) -> bool:
        """Can several rounds go through the processor at once, although they read from the lists that the loop writes?"""
        def name(e):
            return (self.tf.resolved.get(owner(e).node_id), field_path(e.obj))
        written_to = {}
        for s in nodes:
            place = written(s)
            while isinstance(place, (Field, TupleIndex)):
                place = place.obj
            if isinstance(place, Index):
                written_to.setdefault(name(place), {})[render(place.index)] = place
        return all(self._far(place, x) for places in written_to.values() for place in places.values()
                   for x in nodes if isinstance(x, Index) and name(x) in written_to and written_to[name(x)] is places)

    def _far(self, place, other) -> bool:
        """What a round writes to `place` is not what one of the next few finds at `other`."""
        if render(place.index) == render(other.index):
            return True
        if has_index(place.obj) or None in (self.evenly(place.index), self.evenly(other.index)):
            return False
        far, ahead = self._weighed(place.index), self._weighed(other.index)
        apart = {x: ahead.get(x, 0) - far.get(x, 0) for x in far.keys() | ahead.keys()}
        by, step = apart.pop("", 0), far.get(self.loop.node_id, 0)
        if apart.pop(self.loop.node_id, 0) or not step:
            return False
        apart = {x: n for x, n in apart.items() if n}
        if not apart:
            return by % step != 0 or not 0 < -by // step < NEAR
        steps = {x: self.steps.get(x) for x in apart}
        if None in steps.values() or by and (by > 0) != (min(apart.values()) > 0) or min(apart.values()) < 0 < max(apart.values()):
            return True  # known only when the program runs: LLVM asks then
        # It finds what a later round writes if they are apart at all, and what an earlier one wrote if it is not too near.
        least = 1 if (min(apart.values()) > 0) == (step > 0) else NEAR
        for x, var in steps.items():
            self.plan.apart_by[x] = var, max(least, self.plan.apart_by.get(x, (var, 1))[1])
        return True

    def _weighed(self, e) -> dict:
        """How often each variable is part of this sum: {variable: factor}, and the number that is added under ""."""
        value = self.constant(e)
        if value is not None:
            return {"": value}
        if isinstance(e, Var) and (decl := self.tf.resolved.get(e.node_id)) in self.values:
            return self._weighed(self.values[decl])
        if isinstance(e, Var) and decl != self.loop.node_id and self.evenly(e) == 0 and int_bits(self.typ(e)) == 64:
            self.steps[decl] = e
        if isinstance(e, Cast):
            return self._weighed(e.expr)
        if isinstance(e, Unary) and e.op == "-":
            return {x: -n for x, n in self._weighed(e.operand).items()}
        if isinstance(e, Binary) and e.op[0] in "+-*":
            left, right = self._weighed(e.left), self._weighed(e.right)
            if e.op[0] != "*":
                sign = 1 if e.op[0] == "+" else -1
                return {x: left.get(x, 0) + sign * right.get(x, 0) for x in left.keys() | right.keys()}
            for one, by in ((left, right), (right, left)):
                if by.keys() == {""}:
                    return {x: n * by[""] for x, n in one.items()}
        return {self.tf.resolved.get(e.node_id) if isinstance(e, Var) else render(e): 1}

    def _overwrites(self) -> bool:
        """Does it set the same elements when it runs again, to numbers that do not come from them?"""
        places = [s.target for s in self._in_every_round(self.loop.body) if isinstance(s, AssignStmt) and has_index(s.target)]
        lists = [self.tf.resolved.get(owner(p).node_id) for p in places]
        nodes = list(walk(self.loop.body))
        return sum(written(x) is not None and has_index(written(x)) for x in nodes) == len(places) and not any(isinstance(x, (BreakStmt, ContinueStmt)) for x in nodes) \
            and all(sum(isinstance(x, Var) and self.tf.resolved.get(x.node_id) == a for x in nodes) == lists.count(a) for a in lists)

    def _can_undo(self, nodes) -> bool:
        """Is `list[i] += x` all that it does to memory, where x is the same when it is computed again? Then `list[i] -= x` takes it back."""
        places = [s for s in nodes if written(s) is not None and self._key(written(s)) is None]
        if self.plan.pushes or any(isinstance(x, BreakStmt) for x in nodes) or not all(isinstance(s, CompoundAssignStmt) and s.op in ("+", "-") and number(self.typ(s)) for s in places):
            return False
        lists = [self.tf.resolved.get(owner(s.target).node_id) for s in places]
        read = [x for x in nodes if isinstance(x, Var)]
        if any(sum(self.tf.resolved.get(x.node_id) == a for x in read) != 1 for a in lists):
            return False
        own = {x.node_id for s in nodes if (key := self._key(written(s)) if written(s) is not None else None) in self.plan.sums and (added := self._added(s, key))
               for side in (written(s), *([x for x in sides(added[0]) if x is not added[1]])) for x in walk(side)}
        return not any(self.tf.resolved.get(x.node_id) in {key[0] for key in self.plan.changed} and x.node_id not in own for x in read)

    def _shorter(self, e) -> list | None:
        """The numbers of a shorter type from which `e` is computed, if there is nothing else in it: more of them go through the processor at once."""
        if isinstance(e, Cast) and self.typ(e.expr) in INT_TYPES and int_bits(self.typ(e.expr)) < int_bits(e.type):
            return [e.expr]
        if isinstance(e, Binary) and e.op in ("+", "-", "*"):
            parts = [[] if self.constant(x) is not None else self._shorter(x) for x in sides(e)]
            return None if None in parts else parts[0] + parts[1]
        return None

    def _key(self, place):
        """(variable, fields) of a number that lies in a variable, or None."""
        root = owner(place)
        return (self.tf.resolved.get(root.node_id), field_path(place)) if isinstance(root, Var) and not has_index(place) else None

    def _writes(self, nodes):
        writes = {}
        for s in nodes:
            place = written(s)
            if place is None:
                continue
            if not isinstance(s, (AssignStmt, CompoundAssignStmt)) or not isinstance(owner(place), Var):
                raise Stays
            key = self._key(place)
            if key is None:
                self.plan.repeats = False
            elif self.typ(place) not in PLAIN:
                raise Stays
            elif key[0] not in self.inside:
                writes.setdefault(key, []).append(s)
                self.plan.changed[key] = place
        for key, given in writes.items():
            typ = self.typ(self.plan.changed[key])
            if number(typ) and all(self._added(s, key) for s in given):
                self.plan.sums[key] = Sum(self.plan.changed[key], typ)

    def _added(self, s, key):
        """(the node that adds, what is added) if the statement only adds to the variable or takes away."""
        if isinstance(s, CompoundAssignStmt):
            return (s, s.value) if s.op in ("+", "-") else None
        if isinstance(s.value, Binary) and s.value.op in ("+", "-"):
            if self._same(s.value.left, key):
                return s.value, s.value.right
            if s.value.op == "+" and self._same(s.value.right, key):
                return s.value, s.value.left
        return None

    def _same(self, e, key) -> bool:
        return isinstance(e, (Var, Field, TupleIndex)) and self._key(e) == key

    def _counters(self):
        """Variables that change by the same number in every round, such as the `i` of `for i, x in list`."""
        def visit(stmts):
            for s in stmts:
                if isinstance(s, IfStmt) and isinstance(s.test, Lit) and s.test.value is True:
                    if not visit(s.then_body):
                        return False
                elif isinstance(s, CompoundAssignStmt) and (key := self._key(s.target)) in self.plan.sums and isinstance(s.target, Var):
                    alone = sum(written(x) is not None and self._key(written(x)) == key for x in walk(self.loop.body)) == 1
                    if alone and isinstance(s.value, Lit) and s.value.value << 4 <= enough(self.typ(s.target)):
                        self.plan.sums[key].counter = s.value.value if s.op == "+" else -s.value.value
                if any(isinstance(x, ContinueStmt) for x in walk(s)):
                    return False
            return True
        visit(self.loop.body)

    # ---- between which numbers a variable stays ----
    def _states(self):
        """`n = n * 10 + digit` with `if n > 9999 { n = 0 }` behind it never leaves 0 ... 9999, if it starts there. The body is followed with
        a range for each variable, from the numbers that are written in the program, until no range grows any more."""
        def flat(stmts):
            for s in stmts or ():
                yield s
                if isinstance(s, IfStmt):
                    yield from (*flat(s.then_body), *flat(s.else_body))
        plain = {id(s) for s in flat(self.loop.body)}
        self.follows = {key[0]: place for key, place in self.plan.changed.items() if key not in self.plan.sums and isinstance(place, Var) and number(self.typ(place))}
        given = {decl: [n for n in (self.constant(_first_values(self.tf.ast).get(decl) or place),) if n is not None] for decl, place in self.follows.items()}
        for s in walk(self.loop.body):
            decl = self.tf.resolved.get(s.target.node_id) if isinstance(s, (AssignStmt, CompoundAssignStmt)) and isinstance(s.target, Var) else None
            if decl in self.follows:
                if id(s) not in plain:
                    del self.follows[decl]
                elif isinstance(s, AssignStmt) and (n := self.constant(s.value)) is not None:
                    given[decl].append(n)
        if not self.follows:
            return
        outside, test = self.limits, getattr(self.loop, "test", None)
        start = {decl: (min(given[decl], default=0), max(given[decl], default=0)) for decl in self.follows}

        def round_from(state):
            self.limits, self.next_rounds = {**outside, **state}, []
            if test is not None:
                self._saw(test)
            if (test is None or self._given(test, True)) and self._goes_through(self.loop.body):
                self.next_rounds.append(self.limits)
            return {decl: _hull([state[decl], *(after[decl] for after in self.next_rounds)]) for decl in state}
        tries = 0
        while (after := round_from(start)) != start:
            tries += 1
            start = {decl: after[decl] if tries < TRIES or after[decl] == start[decl] else int_range(self.typ(place)) for decl, place in self.follows.items()}
        self.limits = outside
        self.starts = tuple((place, *start[decl]) for decl, place in self.follows.items() if start[decl] != int_range(self.typ(place)))

    def _saw(self, tree):
        for x in walk(tree):
            if isinstance(x, Var) and (decl := self.tf.resolved.get(x.node_id)) in self.follows:
                self.seen[x.node_id] = self.limits[decl]

    def _goes_through(self, stmts) -> bool:
        """Follows the statements; False if what stands behind them does not run."""
        for s in stmts or ():
            if isinstance(s, IfStmt):
                self._saw(s.test)
                before, after = self.limits, []
                for body, answer in ((s.then_body, True), (s.else_body, False)):
                    self.limits = dict(before)
                    if self._given(s.test, answer) and self._goes_through(body):
                        after.append(self.limits)
                if not after:
                    return False
                self.limits = {decl: _hull([one[decl] for one in after]) for decl in before}
                continue
            self._saw(s)
            if not isinstance(s, ContinueStmt) and any(isinstance(x, ContinueStmt) for x in walk(s)):  # in the middle of an expression
                self.next_rounds.append(dict(self.limits))
            if isinstance(s, (AssignStmt, CompoundAssignStmt)) and isinstance(s.target, Var) and (decl := self.tf.resolved.get(s.target.node_id)) in self.follows:
                self.limits[decl] = self.limit(s.value if isinstance(s, AssignStmt) else s)
            elif isinstance(s, LetStmt) and not s.mutable and number(typ := self.tf.decl_types[s.node_id]) and typ == self.typ(s.value):
                self.limits[s.node_id] = self.limit(s.value)
            elif isinstance(s, ContinueStmt):
                self.next_rounds.append(self.limits)
            if isinstance(s, (ContinueStmt, BreakStmt)):
                return False
        return True

    def _given(self, test, answer) -> bool:
        """What follows for the ranges if this is the answer to `test`; False if it never is."""
        if isinstance(test, Lit):
            return test.value is answer
        if isinstance(test, Unary) and test.op == "not":
            return self._given(test.operand, not answer)
        if isinstance(test, BoolOp):
            return test.op != ("and" if answer else "or") or self._given(test.left, answer) and self._given(test.right, answer)
        if not isinstance(test, Compare) or not number(self.typ(test.left)) or self.typ(test.left) != self.typ(test.right):
            return True
        op = test.op if answer else {"<": ">=", ">=": "<", ">": "<=", "<=": ">", "==": "!=", "!=": "=="}[test.op]
        if op == "!=":
            return True
        (low, most), (least, high) = self.limit(test.left), self.limit(test.right)
        if op[0] == "<":
            most, least = min(most, high - (op == "<")), max(least, low + (op == "<"))
        elif op[0] == ">":
            low, high = max(low, least + (op == ">")), min(high, most - (op == ">"))
        else:
            low = least = max(low, least)
            most = high = min(most, high)
        for side, (a, b) in ((test.left, (low, most)), (test.right, (least, high))):
            if a > b:
                return False
            if isinstance(side, Var) and (decl := self.tf.resolved.get(side.node_id)) in self.limits:
                self.limits[decl] = a, b
        return True

    # ---- what an expression can be ----
    def steady(self, e) -> bool:
        """Is this list the same one, and as long, in every round?"""
        if isinstance(e, Var):
            decl = self.tf.resolved.get(e.node_id)
            return decl != self.loop.node_id and decl not in self.inside
        if isinstance(e, (Field, TupleIndex)):
            return self.steady(e.obj)
        return isinstance(e, Index) and self.steady(e.obj) and self.evenly(e.index) == 0

    def evenly(self, e) -> int | None:
        """0: the same in every round. 1: from one round to the next it changes by the same amount. None: neither, or nobody knows."""
        if not number(self.typ(e)):
            return None
        if e.node_id in self.tf.builtin_calls:
            return 0 if self.constant(e) is not None else None
        if isinstance(e, Lit):
            return 0
        if isinstance(e, Field) and e.name == "len" and list_elem(self.typ(e.obj)):
            return 0 if self.steady(e.obj) else None
        if isinstance(e, (Var, Field, TupleIndex)):
            key = self._key(e)
            if key is None or key[0] in self.inside or key[0] == self.loop.node_id:
                return self.even.get(key[0]) if key and isinstance(e, Var) else None
            if (total := self.plan.sums.get(key)) and total.counter is not None:
                return 1
            return None if any(k[0] == key[0] and paths_conflict(k[1], key[1]) for k in self.plan.changed) else 0
        if isinstance(e, Cast):
            return self.evenly(e.expr)
        if isinstance(e, Unary) and e.op == "-":
            return self.evenly(e.operand)
        if isinstance(e, Binary):
            left, right = self.evenly(e.left), self.evenly(e.right)
            if left is None or right is None:
                return None
            if e.op[0] in "+-":
                return max(left, right)
            return 0 if left == right == 0 else 1 if e.op[0] == "*" and left + right == 1 else None
        return None

    def constant(self, e):
        call = self.tf.builtin_calls.get(e.node_id, {})
        value = call.get("value") if call.get("kind") == "constant" else e.value if isinstance(e, Lit) else None
        return value if isinstance(value, int) and not isinstance(value, bool) else None

    def limit(self, e) -> tuple[int, int]:
        """The least and the largest number that this can be."""
        least, most = whole = int_range(self.typ(e))
        given = self._limit(e)
        if e.node_id in self.assumed:
            low, high = self.assumed[e.node_id]
            return max(low, least, given[0] if given else low), min(high, most, given[1] if given else high)
        return whole if given is None or given[0] < least or given[1] > most else given

    def limit_anyway(self, e) -> tuple[int, int]:
        """The same, but without what is only asked for the loop without checks."""
        before, self.starts, self.known, self.anyway = self.starts, (), {}, True
        found = self.limit(e)
        self.starts, self.known, self.anyway = before, {}, False
        return found

    def _limit(self, e):
        value = self.constant(e)
        if value is not None:
            return value, value
        if isinstance(e, Var):
            decl = self.tf.resolved.get(e.node_id)
            if (self.assumed or self.anyway) and decl in self.values:
                if decl not in self.known:
                    self.known[decl] = self.limit(self.values[decl])
                return self.known[decl]
            if e.node_id in self.seen and self.starts:
                self.plan.starts = self.starts
                return self.seen[e.node_id]
            return self.limits.get(decl)
        if isinstance(e, Field) and e.name == "len" and (elem := list_elem(self.typ(e.obj))):
            size = sizeof_bytes(elem, self.typed.structs, self.typed.enums)
            return (0, ((1 << 63) - 1) // size) if size else None
        if isinstance(e, Cast):
            source = self.typ(e.expr)
            return self.limit(e.expr) if source in INT_TYPES else (0, 1) if source == "bool" else None
        if isinstance(e, Unary):
            if e.op != "-":
                return None
            low, high = self.limit(e.operand)
            return -high, -low
        if isinstance(e, IfExpr):
            if e.then_expr is None or e.else_expr is None:
                return None
            one, other = self.limit(e.then_expr), self.limit(e.else_expr)
            return min(one[0], other[0]), max(one[1], other[1])
        if isinstance(e, MethodCall):
            if e.name in ("popcnt", "ctz", "clz"):
                return 0, 128
            if e.name == "clone" and not e.args:
                return self.limit(e.obj)
            if e.name not in ("min", "max", "abs") or self.typ(e.obj) not in INT_TYPES:
                return None
            low, high = self.limit(e.obj)
            if e.name == "abs":
                return (0 if low <= 0 <= high else min(abs(low), abs(high))), max(abs(low), abs(high))
            pick, (low2, high2) = min if e.name == "min" else max, self.limit(e.args[0])
            return pick(low, low2), pick(high, high2)
        if not isinstance(e, (Binary, CompoundAssignStmt)):
            return None
        (a, b), (c, d) = map(self.limit, sides(e))
        if e.op[0] == "+":
            return a + c, b + d
        if e.op[0] == "-":
            return a - d, b - c
        if e.op[0] == "*":
            ends = a * c, a * d, b * c, b * d
            return min(ends), max(ends)
        if e.op == "%" and c == d != 0:
            most = abs(c) - 1
            return max(a, -most) if a < 0 else 0, min(b, most) if b > 0 else 0
        if e.op == "/" and c == d > 0:
            return -(-a // c) if a < 0 else a // c, -(-b // c) if b < 0 else b // c
        if e.op == "&" and (a >= 0 or c >= 0):
            return 0, min(x for low, x in ((a, b), (c, d)) if low >= 0)
        if e.op in ("|", "^") and a >= 0 and c >= 0:
            return 0, (1 << max(b, d).bit_length()) - 1
        if e.op == ">>" and c == d and 0 <= c < 128:
            return a >> c, b >> c
        if e.op == "<<" and c == d and 0 <= c < 128:
            return a << c, b << c
        return None

    def fits(self, e) -> bool:
        """The result of `+ - *` or `-x` always fits its type."""
        low, high = self._limit(e) or (-1 << 200, 0)
        least, most = int_range(self.typ(e))
        return least <= low and high <= most

    def _keeps(self, cast) -> bool:
        """The number is the same after the change of its type."""
        (low, high), (least, most) = self.limit(cast.expr), int_range(self.typ(cast))
        return least <= low and high <= most

    # ---- the checks ----
    def ask(self, kind, e):
        """It is asked before the loop, in the first round and in the last one."""
        self.plan.tried.append((kind, e, self.counted))

    def flag(self, e, typ, what):
        if not number(typ):
            self.plan.apart = False
        else:
            self.long_products |= what == "*" and int_bits(typ) > 32 and not self.plan.repeats and self.factor(e) is None
            self.plan.flags[e.node_id] = e, typ, what, self.factor(e) if what == "*" else self.signs(e) if what in "+-" and not isinstance(e, Unary) else None

    def signs(self, e):
        """Of the two sides of a sum: "+" if that is never negative, "-" if it always is, "same" if it is one of both in all rounds, or None."""
        return tuple("+" if low >= 0 else "-" if high < 0 else "same" if self.evenly(x) == 0 else None
                     for x, (low, high) in ((x, self.limit(x)) for x in sides(e)))

    def factor(self, e):
        """The known number that a product has on its right."""
        low, high = self.limit(sides(e)[1])
        return low if low == high > 0 else None

    def _asked(self, e, sure) -> bool:
        """The whole of `e` is asked before the loop, if that can be done."""
        if not sure or self.evenly(e) is None:
            return False
        nodes = [x for x in walk(e) if isinstance(x, (Binary, Unary)) or isinstance(x, Cast) and x.checked]
        if not all(map(self._harmless, nodes)):
            self.ask("number", e)
        self.plan.free |= {x.node_id for x in nodes}
        return True

    def _harmless(self, x) -> bool:
        if isinstance(x, Cast):
            return self._keeps(x)
        return not self.checked or self.fits(x) if isinstance(x, Unary) or x.op in ("+", "-", "*") else x.op in ("+%", "-%", "*%", "&", "|", "^")

    def list_of(self, e, sure):
        """The list `e`, of which a part is used."""
        if isinstance(e, Var):
            if self.tf.resolved.get(e.node_id) in self.inside:
                raise Stays
        elif isinstance(e, (Field, TupleIndex)):
            self.list_of(e.obj, sure)
        elif isinstance(e, Index):
            self.index(e, sure)
        elif not (e.node_id in self.tf.builtin_calls and self.tf.builtin_calls[e.node_id].get("kind") == "constant"):
            raise Stays

    def index(self, e, sure):
        typ = self.typ(e.obj)
        if not list_elem(typ) or isinstance(e.obj, Field) and e.obj.name == "__held":
            raise Stays
        self.list_of(e.obj, sure)
        least, most = self.limit(e.index)
        if is_a(typ, "Array") and 0 <= least and most < int(args_of(typ)[1]):
            self.plan.free.add(e.node_id)
        elif e.node_id not in self.tf.bounds_proven:
            place = render(e), tuple(self.tf.resolved.get(x.node_id) for x in walk(e) if isinstance(x, Var)), self.counted
            if place in self.reached or sure and self.steady(e.obj) and self.evenly(e.index) is not None:
                if place not in self.reached:
                    self.ask("index", e)
                self.reached.add(place)
                self.plan.free |= {x.node_id for x in walk(e)}
                return
            self.plan.apart = False
        if not self._asked(e.index, sure):
            self.expr(e.index, sure)

    def expr(self, e, sure):
        """Looks at every check in `e`. `sure`: it is computed in the first and in the last round."""
        typ, tf = self.typ(e), self.tf
        if typ not in PLAIN and not self._simple(typ):
            raise Stays
        if e.node_id in tf.builtin_calls and tf.builtin_calls[e.node_id].get("kind") not in ("constant", "deep_clone"):
            raise Stays
        if isinstance(e, Lit) or e.node_id in tf.builtin_calls and tf.builtin_calls[e.node_id].get("kind") == "constant":
            return
        if isinstance(e, (Binary, Unary, Cast)) and self._asked(e, sure):
            return
        if isinstance(e, Var):
            return
        if isinstance(e, Index):
            return self.index(e, sure)
        if isinstance(e, Field) and list_elem(self.typ(e.obj)):
            if e.name != "len":
                raise Stays
            return self.list_of(e.obj, sure)
        if isinstance(e, (Field, TupleIndex)):
            return self.expr(e.obj, sure)
        if isinstance(e, Binary):
            self._binary(e, typ, sure)
        elif isinstance(e, Unary):
            if typ in INT_TYPES and e.op == "-" and self.checked:
                self.plan.free.add(e.node_id) if self.fits(e) else self.flag(e, typ, "-")
        elif isinstance(e, Cast):
            self._cast(e, typ)
        elif isinstance(e, Compare):
            if self.typ(e.left) not in PLAIN:
                raise Stays
        elif isinstance(e, BoolOp):
            self.expr(e.left, sure)
            return self.expr(e.right, sure and not self.varies(e.left))
        elif isinstance(e, IfExpr):
            if e.unsafe:
                raise Stays
            self.expr(e.test, sure)
            inside = sure and not self.varies(e.test)
            for stmts, last in ((e.then_stmts, e.then_expr), (e.else_stmts, e.else_expr)):
                self.statements(stmts, not inside)
                if last is not None:
                    self.expr(last, inside)
            return
        elif isinstance(e, MethodCall):
            source = self.typ(e.obj)
            if e.node_id in tf.method_calls or e.name != "clone" and (e.name not in NUMBER_METHODS or source not in NUM_TYPES):
                raise Stays
            if e.name == "abs" and source in INT_TYPES and not is_unsigned(source) and self.checked:
                low = self.limit(e.obj)[0]
                self.plan.free.add(e.node_id) if low > int_range(source)[0] else self.flag(e, source, "abs")
        elif isinstance(e, BlockExpr):
            self.statements(e.statements, not sure)
            return self.expr(e.tail, sure)
        elif not isinstance(e, (TupleLit, StructLit)):
            raise Stays
        for part in operands(e):
            self.expr(part.value if isinstance(part, FieldInit) else part, sure)

    def _binary(self, e, typ, sure):
        """`a op b`, or `a op= b`."""
        if typ not in INT_TYPES:
            return
        amount = sides(e)[1]
        if e.op in ("+", "-", "*"):
            if self.checked:
                self.plan.free.add(e.node_id) if self.fits(e) else self.flag(e, typ, e.op)
        elif e.op in ("/", "%", "<<", ">>"):
            low, high = self.limit(amount)
            shift = e.op in ("<<", ">>")
            if (0 <= low and high < int_bits(typ)) if shift else (low > 0 or high < -1):
                self.plan.free.add(e.node_id)
            elif sure and self.evenly(amount) == 0:
                self.ask("shift" if shift else "divisor", e)
                self.plan.free.add(e.node_id)
            else:
                self.plan.apart = False

    def _cast(self, e, typ):
        source = self.typ(e.expr)
        if int_wide(source) or int_wide(typ) or source in FLOAT_TYPES and typ in INT_TYPES:
            self.plan.apart = False
            return
        if e.checked and is_unsigned(source) != is_unsigned(typ) and source in INT_TYPES:
            self.plan.free.add(e.node_id) if self._keeps(e) else self.flag(e, source, "cast")

    def _simple(self, typ) -> bool:
        """Structs and tuples of numbers."""
        return bool(typ) and not self.typed.lies_in_memory(typ) and not is_a(typ, "Vec", "Slice", "HashMap", "HashSet") and _plain_struct(typ, self.typed)

    def varies(self, test) -> bool:
        """Does the answer depend on which round it is? Then what follows may well be left out in the first round or in the last. What a list
        says about a round is no such answer."""
        if isinstance(test, Index):
            return False
        return isinstance(test, Var) and self.evenly(test) == 1 or any(map(self.varies, operands(test)))

    # ---- statements ----
    def statements(self, stmts, unsure):
        for s in stmts or ():
            sure = not unsure and not self.unsure
            if isinstance(s, LetStmt):
                typ = self.tf.decl_types[s.node_id]
                if typ not in PLAIN and not self._simple(typ):
                    raise Stays
                self.expr(s.value, sure)
                if number(typ) and not s.mutable and typ == self.typ(s.value):
                    self.limits[s.node_id] = self.limit(s.value)
                    if self.typ(s.value) in INT_TYPES:
                        self.values[s.node_id] = s.value
                    if sure and (even := self.evenly(s.value)) is not None:
                        self.even[s.node_id] = even
                        self.ask("let", s)
            elif isinstance(s, TupleLetStmt):
                if self.tf.tuple_lets.get(s.node_id, {}).get("kind") != "tuple_unpack":
                    raise Stays
                self.expr(s.value, sure)
            elif isinstance(s, (AssignStmt, CompoundAssignStmt)):
                self._assign(s, sure)
            elif isinstance(s, IfStmt):
                always = isinstance(s.test, Lit)
                self.expr(s.test, sure)
                inside = unsure or not always and self.varies(s.test)
                self.statements(s.then_body, inside)
                self.statements(s.else_body, inside)
                if not always and any(isinstance(x, (ContinueStmt, BreakStmt)) for x in walk(s)):
                    self.unsure |= self.varies(s.test)
            elif isinstance(s, ExprStmt):
                self._push(s.expr, sure)
            elif not isinstance(s, (ContinueStmt, BreakStmt)) or s.label not in (None, self.loop.label):
                raise Stays

    def _in_every_round(self, stmts):
        for s in stmts:
            yield s
            if isinstance(s, IfStmt) and isinstance(s.test, Lit) and s.test.value is True:
                yield from self._in_every_round(s.then_body)

    def _push(self, e, sure):
        """A list that only grows. What lies behind its end does not count yet, so the loop can always be run again."""
        info = self.tf.builtin_calls.get(e.node_id, {})
        key = self._key(e.obj) if isinstance(e, MethodCall) and info.get("kind") == "vec_push" else None
        test = getattr(self.loop, "test", None)
        nodes = [*walk(self.loop.body), *walk(test or ())]
        if key is None or key[0] in self.inside or info["elem"] not in PLAIN and not self._simple(info["elem"]) \
                or sum(isinstance(x, Var) and self.tf.resolved.get(x.node_id) == key[0] for x in nodes) != 1:
            raise Stays
        if not sure or not any(isinstance(s, ExprStmt) and s.expr is e for s in self._in_every_round(self.loop.body)) \
                or any(isinstance(x, (BreakStmt, ContinueStmt)) for x in nodes) or test is not None and len(conditions(test)) > 1:
            raise Stays  # there may be fewer of them than there are rounds
        self.expr(e.args[0], sure)
        self.plan.pushes[e.node_id] = e

    def _assign(self, s, sure):
        key = self._key(s.target)
        if key is None:
            place = s.target
            while not isinstance(place, Index):
                place = place.obj
            if self.typ(s.target) not in PLAIN and not self._simple(self.typ(s.target)):
                raise Stays
            self.index(place, sure)
        total = self.plan.sums.get(key)
        if total is None:
            self.expr(s.value, sure)
            if isinstance(s, CompoundAssignStmt):
                self._binary(s, self.typ(s), sure)
            return
        at, value = self._added(s, key)
        self.expr(value, sure)
        if not self.checked and total.counter is None:
            return
        low, high = self.limit(value)
        if at.op == "-":
            low, high = -high, -low
        if max(-low, high) << 4 <= enough(total.typ):  # else a few rounds would be too many
            total.up += max(high, 0)
            total.down += max(-low, 0)
            self.plan.free.add(at.node_id)
        elif is_unsigned(total.typ) and at.op == "-":
            self.flag(at, total.typ, "-")
        else:
            total.parts[at.node_id] = at, value
        if total.counter is not None:
            self.counted |= {key}


PLAIN = NUM_TYPES | {"bool"}


def sides(e):
    return (e.target, e.value) if isinstance(e, CompoundAssignStmt) else (e.left, e.right)


def _hull(ranges):
    return min(low for low, _ in ranges), max(high for _, high in ranges)


@lru_cache(maxsize=1)
def _first_values(fn) -> dict:
    """What the variables of a function are set to where they are declared."""
    return {s.node_id: s.value for s in walk(fn.body) if isinstance(s, LetStmt)}


def int_wide(typ) -> bool:
    return typ in INT_TYPES and int_bits(typ) > 64


def _plain_struct(typ, typed) -> bool:
    from .card import goes_there
    return goes_there(typed, typ)


def enough(typ) -> int:
    """If a number starts within this, and changes by no more than this, it fits."""
    return 1 << (int_bits(typ) - (1 if is_unsigned(typ) else 2))


def plan(tf, typed, loop, checked, tracked=frozenset()) -> Plan | None:
    """What to do with the checks of an innermost loop, or None if it stays as it is."""
    if any(isinstance(x, (ForStmt, ParallelForStmt, WhileStmt)) for x in walk(loop.body)):
        return None
    it = getattr(loop, "iterable", None)
    if isinstance(it, RangeExpr):
        look = Look(tf, typed, loop, checked, tracked)
        low, high = look.constant(it.start), look.constant(it.end)
        if low is not None and high is not None and high - low <= FEW_ROUNDS or not number(tf.loop_var_types.get(loop.node_id, "usize")):
            return None
        return look.look()
    return Look(tf, typed, loop, checked, tracked).look()


def conditions(test) -> list:
    """All that has to hold for `a and b and c`."""
    return conditions(test.left) + conditions(test.right) if isinstance(test, BoolOp) and test.op == "and" else [test]


class ClearMixin(tops.TopsMixin):
    clear = None  # the plan of the loop that is being written without its checks
    bail = None   # where to go if a check fails that is only a question

    def plan_for(self, s) -> Plan | None:
        if self.profile == "debug":
            return None
        return self.tops.plans[s.node_id] if self.tops and s.node_id in self.tops.plans else plan(self.tf, self.typed, s, self.checked)

    def rounds(self, s, typ, start, end, inclusive, place):
        """The loop `s` over the numbers from `start` to `end`; `place(idx)` says where its variable lies in round `idx`."""
        l_end = self.fresh_label("for_end")

        def run(done, _more):
            l_latch = self.fresh_label("for_latch")

            def body(idx):
                self.vars[s.node_id] = place(idx)
                self.loop_stack.append({"label": s.label, "break": done, "continue": l_latch, "scope_depth": len(self.drop_scopes)})
                self.gen_block(s.body)
                self.loop_stack.pop()
                self.vars.pop(s.node_id, None)
                if not self.terminated:
                    self.terminate(f"br label %{l_latch}")
            self.count(typ, start, end, inclusive, body, l_latch, done)
        self.ensure_active()
        self.once_or_twice(s, run, l_end, lambda _plan: (typ, start, end, inclusive, 1))

    def once_or_twice(self, s, run, l_end, span):
        """Writes the loop `s`; `run(done, more)` writes it once: then it goes on at `done`, and `more` rounds follow the first one, if that
        is known. `span(plan)`: (type, from, to, may they be equal, how much closer they get in a round)."""
        plan = self.plan_for(s)
        if plan is None or not plan.asks:
            before, self.clear = self.clear, plan
            if plan and plan.growth:
                self.ask_tops(plan.growth)
            run(l_end, None)
            self.clear = before
            return
        l_ask, l_slow, l_after = (self.fresh_label(x) for x in ("for_ask", "for_checked", "for_after"))
        self.bail, self.slots, self.middles = l_slow, {}, {}
        typ, start, end, inclusive, closer = span(plan)
        ity, order = self.ll_type(typ), "u" if is_unsigned(typ) else "s"
        some = self.let(f"icmp {order}l{'e' if inclusive else 't'} {ity} {start}, {end}")
        self.terminate(f"br i1 {some}, label %{l_ask}, label %{l_end}")
        self.start_block(l_ask)
        last = end if inclusive else self.let(f"sub {ity} {end}, 1")
        more = self.let(f"sub {ity} {last}, {start}")  # how many rounds follow the first
        if int_bits(typ) < 64:
            more = self.let(f"zext {ity} {more} to i64")
        if int_bits(typ) > 64:
            self.guard_ok_if(self.let(f"icmp ult i128 {more}, {1 << 64}"))
            more = self.let(f"trunc i128 {more} to i64")
        if closer > 1:
            more = self.let(f"udiv i64 {more}, {closer}")
        lower = self.ask_tops(plan.growth, more, (typ, start, last)) if plan.growth else {}
        kept = self._ask_first(s, plan, typ, start, last, more)
        if plan.pushes:
            self.guard_ok_if(self.let(f"icmp ult i64 {more}, {1 << 48}"))
        far = {decl: self._apart(var, least) for decl, (var, least) in plan.apart_by.items()}
        self.bail = None
        self.counts = {node: self._make_room(e, self.let(f"add i64 {more}, 1")) for node, e in plan.pushes.items()}
        for node, (_at, t, what, _factor) in plan.flags.items():
            self._slot(node, "i1" if what == "*" or what in "+-" and is_unsigned(t) else self.int_ll(t))
        for t in dict.fromkeys(self.tf.expr_types[e.node_id] for e in plan.small.values()):
            self._slot(t, self.int_ll(t))
            self._made_plain("0", t)
        before, self.clear, self.unmeasured = self.clear, plan, set(plan.small)
        names, self.vars = self.vars, {**self.vars, **far}
        run(l_after, more)
        self.clear, self.vars = before, names
        self._ask_after(s, plan, run, kept, more, l_slow, l_end, lower)
        self.start_block(l_slow)
        run(l_end, None)

    def _make_room(self, e, rounds):
        """Room for one more element in every round. Returns where the elements lie, and where the loop counts them: the list itself only
        hears of them at the end."""
        elem = self.tf.builtin_calls[e.node_id]["elem"]
        gdata, glen, gcap = (self._gep_field(vec_ll_type(elem), self.address(e.obj), n) for n in range(3))
        ln, cap = self.load("i64", glen, 8), self.load("i64", gcap, 8)
        need = self.let(f"add i64 {ln}, {rounds}")
        grow, done = self.fresh_label("room"), self.fresh_label("room_done")
        self.terminate(f"br i1 {self.let(f'icmp ugt i64 {need}, {cap}')}, label %{grow}, label %{done}")
        self.start_block(grow)
        start = self.let(f"select i1 {self.let(f'icmp eq i64 {cap}, 0')}, i64 4, i64 {cap}")  # it is as large as if it had been doubled again and again
        times = self.let(f"udiv i64 {self.let(f'sub i64 {need}, 1')}, {start}")
        self._set_capacity(self.let(f"shl i64 {start}, {self.let(f'sub i64 64, {self._zeros(times)}')}"), self.elem_size_align(elem)[0], gdata, gcap)
        self.terminate(f"br label %{done}")
        self.start_block(done)
        count = self.fresh_tmp("count")
        self.add_entry_alloca(f"{count} = alloca i64, align 8")
        self.store("i64", ln, count, 8)
        return self.load("ptr", gdata, 8), count, glen

    def push_in_room(self, e, elem):
        data, count, _glen = self.counts[e.node_id]
        value, ln = self.lower_expr(e.args[0]), self.load("i64", count, 8)
        self.put(elem, value, self.item(elem, data, ln))
        self.store("i64", self.let(f"add i64 {ln}, 1"), count, 8)
        return ""

    def _slot(self, key, ll):
        slot = self.fresh_tmp("flag")
        self.add_entry_alloca(f"{slot} = alloca {ll}, align 8")
        self.store(ll, "0" if ll != "i1" else "false", slot, 8)
        self.slots[key] = slot, ll

    def _mark(self, key, value):
        """`value` or-ed to what was there."""
        slot, ll = self.slots[key]
        self.store(ll, self.let(f"or {ll} {self.load(ll, slot, 8)}, {value}"), slot, 8)

    def _ask_first(self, s, plan, typ, first, last, more):
        """Asks what can be asked before the loop; returns what the variables were that it changes. With `--fast` a sum that does not fit is a question
        here as well: only of numbers that fit it is true that what holds in the first round and in the last one holds in between."""
        checked, self.checked = self.checked, True
        kept = {key: self.get(self.tf.expr_types[place.node_id], self.address(place)) for key, place in plan.changed.items()} if plan.repeats or plan.sums else {}
        for var, low, high in plan.starts:
            t = self.tf.expr_types[var.node_id]
            ll = self.int_ll(t)
            self.guard_ok_if(self.let(f"icmp ule {ll} {self.let(f'sub {ll} {self.lower_expr(var)}, {low}')}, {high - low}"))
        self._ask_sums(plan, kept, more)
        if plan.rooms:
            table = f"@.rooms{len(self.typed.literals)}"
            self.typed.literals.append(f"{table} = private constant [65 x i64] [{', '.join(f'i64 {x}' for x in plan.rooms)}]")
            rounds = self.let(f"sub i64 64, {self._zeros(more)}")  # there are no more than 2 ** this
            self.how_small = self.load("i64", self.let(f"getelementptr inbounds [65 x i64], ptr {table}, i64 0, i64 {rounds}"), 8)
            self.guard_fail_if(self.let(f"icmp eq i64 {self.how_small}, 0"))
        tried = plan.tried
        turns = [(first, "0", tried), (last, more, tried)]
        if plan.beyond:
            turns.append((last, self.let(f"add i64 {more}, 1"), [("number", side, frozenset()) for side in plan.beyond]))
        for at, rounds, asked in turns:
            before = dict(self.vars)
            if isinstance(getattr(s, "iterable", None), RangeExpr):
                self.vars[s.node_id] = VarLoc("ssa", typ, at)
            counts = {}
            for key, total in plan.sums.items():
                if total.counter is not None:
                    ll = self.int_ll(total.typ)
                    n = rounds if ll == "i64" or rounds == "0" else self.let(f"trunc i64 {rounds} to {ll}")
                    now = self.let(f"add {ll} {kept[key]}, {self.let(f'mul {ll} {n}, {total.counter}')}")
                    counts[key] = total.typ, now, self.let(f"add {ll} {now}, {total.counter}")
            for kind, node, counted in asked:
                for key, (t, now, then) in counts.items():
                    self.vars[key[0]] = VarLoc("ssa", t, then if key in counted else now)
                self._ask_one(kind, node)
            self.vars = before
        self.checked = checked
        return kept

    def _ask_one(self, kind, node):
        if kind == "let":
            self.vars[node.node_id] = VarLoc("ssa", self.tf.decl_types[node.node_id], self.lower_expr(node.value))
        elif kind == "index":
            self.lower_index_ptr(node)
        elif kind == "number":
            self.lower_expr(node)
        elif kind == "small":
            t = self.tf.expr_types[node.node_id]
            self.guard_ok_if(self._is_small(self._made_plain(self._unseen(self.lower_expr(node), t), t), t))
        else:
            by = sides(node)[1]
            t, value = self.tf.expr_types[by.node_id], self.lower_expr(by)
            ll = self.int_ll(t)
            if kind == "shift":
                self.guard_ok_if(self.let(f"icmp ult {ll} {value}, {int_bits(t)}"))
            else:
                self.guard_fail_if(self.let(f"icmp eq {ll} {value}, 0"))
                self.guard_fail_if(self.let(f"icmp eq {ll} {value}, -1"))

    def _apart(self, var, least) -> VarLoc:
        """The same number, of which LLVM knows that it is positive. Then it sees that `a[i - n]` is not what the next rounds write to `a[i]`;
        else it would ask whether the two parts of the list overlap, and they always do."""
        typ = self.tf.expr_types[var.node_id]
        value = self.lower_expr(var)
        self.guard_ok_if(self.let(f"icmp ult i64 {self.let(f'sub i64 {value}, {least}')}, {FAR}"))
        return VarLoc("ssa", typ, self._unseen(value, typ, f", !range !{{i64 {least}, i64 {least + FAR}}}"))

    def _unseen(self, value, typ, known="") -> str:
        """The same number, of which LLVM knows nothing but what is `known`. If it saw this question it would drop `trunc` and `sext` in the loop as useless, and
        forget why: then a product of 64 bits takes eight instructions again."""
        ll, slot = self.int_ll(typ), self.fresh_tmp("unseen")
        self.add_entry_alloca(f"{slot} = alloca {ll}, align 8")
        self.emit(f"store volatile {ll} {value}, ptr {slot}, align 8")
        return self.let(f"load volatile {ll}, ptr {slot}, align 8{known}")

    def _ask_sums(self, plan, kept, more):
        """Is there room for all that the rounds add?"""
        for key, total in plan.sums.items():
            if not (total.up or total.down or total.parts):
                continue
            ll, room, value = self.int_ll(total.typ), enough(total.typ), kept[key]
            if is_unsigned(total.typ):
                if total.up or total.parts:
                    self.guard_ok_if(self.let(f"icmp ult {ll} {value}, {room}"))
                if total.down:
                    wide = value if ll == "i64" else self.let(f"zext {ll} {value} to i64")
                    self.guard_ok_if(self.let(f"icmp ult i64 {more}, {self.let(f'udiv i64 {wide}, {total.down}')}"))
            else:
                self.guard_ok_if(self.let(f"icmp ult {ll} {self.let(f'add {ll} {value}, {room}')}, {room * 2}"))
            if most := max(total.up, total.down):
                self.guard_ok_if(self.let(f"icmp ult i64 {more}, {room // most}"))

    def _ask_after(self, s, plan, run, kept, more, l_slow, l_end, lower):
        """What the flags say. If something did not fit, the loop runs again as it is written, or the program stops here."""
        wrong = []
        for node, (at, typ, what, _factor) in plan.flags.items():
            slot, ll = self.slots[node]
            value = self.load(ll, slot, 8)
            wrong.append((value if ll == "i1" else self.let(f"icmp slt {ll} {value}, 0"), at, typ, what))
        for t in dict.fromkeys(self.tf.expr_types[e.node_id] for e in plan.small.values()):
            slot, ll = self.slots[t]
            wrong.append((self.let(f"xor i1 {self._is_small(self.load(ll, slot, 8), t)}, true"), None, None, None))
        if self.unmeasured:  # this cannot happen; if it does, nobody knows whether they are small
            wrong.append(("true", None, None, None))
        l_right = self.fresh_label("for_right")
        if not wrong:
            self.terminate(f"br label %{l_right}")
            return self._went_well(l_right, l_end, lower)
        some = wrong[0][0]
        for flag, *_ in wrong[1:]:
            some = self.let(f"or i1 {some}, {flag}")
        l_wrong = self.fresh_label("for_wrong")
        self.terminate(f"br i1 {some}, label %{l_wrong}, label %{l_right}")
        self._went_well(l_right, l_end, lower)
        self.start_block(l_wrong)
        if plan.repeats or plan.undoes:
            if plan.undoes:
                self._put_back(plan, kept)
                before, self.clear = self.clear, replace(plan, free=plan.free | plan.flags.keys(), small={}, flags={}, backwards=True)
                run(self.fresh_label("for_back"), more)
                self.clear = before
            self._put_back(plan, kept)
            self.terminate(f"br label %{l_slow}")
            return
        for i, (flag, at, typ, what) in enumerate(wrong):
            others = [other for j, (other, *_) in enumerate(wrong) if j != i]
            alone = flag
            for other in others:
                alone = self.let(f"and i1 {alone}, {self.let(f'xor i1 {other}, true')}")
            self.guard_fail_if(alone, self.too_large(what, typ, at), at)
        self.emit_trap("a number in this loop does not fit in its type", s)

    def _went_well(self, l_right, l_end, lower):
        """The lists hear how long they are now, and their tops get as low as they can."""
        self.start_block(l_right)
        for decl, top in lower.items():
            self.set_top(decl, top)
        for _data, count, glen in self.counts.values():
            self.store("i64", self.load("i64", count, 8), glen, 8)
        self.terminate(f"br label %{l_end}")

    def _put_back(self, plan, kept):
        for key, place in plan.changed.items():
            self.put(self.tf.expr_types[place.node_id], kept[key], self.address(place))

    def _room_in(self, typ) -> str:
        return self.how_small if int_bits(typ) == 64 else self.let(f"call i64 @llvm.smin.i64(i64 {self.how_small}, i64 {int_bits(typ) - (not is_unsigned(typ))})")

    def _made_plain(self, value, typ) -> str:
        """-2 ** room ... 2 ** room - 1 becomes 0 ... 2 ** (room + 1) - 1."""
        if is_unsigned(typ):
            return value
        ll = self.int_ll(typ)
        if typ not in self.middles:
            bits = self._room_in(typ)
            self.middles[typ] = self.let(f"shl {ll} 1, {bits if ll == 'i64' else self.let(f'trunc i64 {bits} to {ll}')}")
        return self.let(f"add {ll} {value}, {self.middles[typ]}")

    def _is_small(self, value, typ) -> str:
        """Asks it of a number, or of many that are or-ed, after `_made_plain`."""
        ll, bits = self.int_ll(typ), self._room_in(typ)
        if not is_unsigned(typ):
            bits = self.let(f"add i64 {bits}, 1")
        if ll != "i64":
            value = self.let(f"zext {ll} {value} to i64")
        return self.let(f"icmp eq i64 {self.let(f'lshr i64 {value}, {bits}')}, 0")

    def measure(self, e, value):
        """`value` is that of `e`, one of the numbers that have to be small."""
        typ = self.tf.expr_types[e.node_id]
        self._mark(typ, self._made_plain(value, typ))
        self.unmeasured.discard(e.node_id)

    def _zeros(self, value) -> str:
        return self.let(f"call i64 @llvm.ctlz.i64(i64 {value}, i1 false)")

    def sure_of(self, node) -> bool:
        """This check was made before the loop."""
        return self.clear is not None and node is not None and node.node_id in self.clear.free

    def unchecked(self, op, a, b, typ, node) -> str | None:
        """`a op b` in a loop without checks; None if this one is checked as usual."""
        if self.clear is None or node is None:
            return None
        ll, at = self.int_ll(typ), node.node_id
        plain = {"+": "add", "-": "sub", "*": "mul"}[op]
        if at in self.clear.short:
            a, b = (self.let(f"{'z' if is_unsigned(typ) else 's'}ext i32 {self.let(f'trunc i64 {x} to i32')} to i64") for x in (a, b))
        if at in self.clear.free:
            return self.let(f"{plain} {ll} {a}, {b}")
        if at not in self.clear.flags:
            return None
        if op == "*" and int_bits(typ) == 64:
            (least, most), factor = int_range(typ), self.clear.flags[at][3]  # it fits from least / factor to most / factor
            low = -(-least // factor)
            self._mark(at, self.let(f"icmp ugt i64 {self.let(f'sub i64 {a}, {low}')}, {most // factor - low}"))
            return self.let(f"mul i64 {a}, {b}")
        if op == "*":
            kind, wide = "z" if is_unsigned(typ) else "s", f"i{int_bits(typ) * 2}"
            whole = self.let(f"mul {wide} {self.let(f'{kind}ext {ll} {a} to {wide}')}, {self.let(f'{kind}ext {ll} {b} to {wide}')}")
            made = self.let(f"trunc {wide} {whole} to {ll}")
            self._mark(at, self.let(f"icmp ne {wide} {whole}, {self.let(f'{kind}ext {ll} {made} to {wide}')}"))
            return made
        made = self.let(f"{plain} {ll} {a}, {b}")
        if is_unsigned(typ):
            self._mark(at, self.let(f"icmp ult {ll} {made}, {a}" if op == "+" else f"icmp ult {ll} {a}, {b}"))
        else:
            self._mark(at, self._wrong_sign(op, ll, a, b, made, *self.clear.flags[at][3] or (None, None)))
        return made

    def _wrong_sign(self, op, ll, a, b, made, sign_a, sign_b) -> str:
        """Negative if `made` is not `a op b`: its sign is wrong, that of both numbers was another one. That takes three instructions, or two if
        one of the signs is known."""
        def both(x, y):
            """Negative if both are; `~` in front of a name stands for the other sign."""
            x, y = (self.let(f"xor {ll} {n[1:]}, -1") if n[0] == "~" else n for n in (x, y))
            return self.let(f"and {ll} {x}, {y}")
        large, small = ("~" + a, made), (a, "~" + made)  # what happens if something is added, or taken away
        if op == "-":
            large, small = small, large
        if sign_b in ("+", "-"):
            return both(*(large if sign_b == "+" else small))
        if sign_a in ("+", "-"):
            return both(b if (sign_a == "+") == (op == "-") else "~" + b, made if sign_a == "+" else "~" + made)
        if sign_b == "same":  # LLVM writes one loop for each sign
            return self.let(f"select i1 {self.let(f'icmp slt {ll} {b}, 0')}, {ll} {both(*small)}, {ll} {both(*large)}")
        if sign_a == "same" and op == "+":
            return self._wrong_sign(op, ll, b, a, made, sign_b, sign_a)
        return both(self.let(f"xor {ll} {a}, {made if op == '+' else b}"), self.let(f"xor {ll} {b if op == '+' else a}, {made}"))
