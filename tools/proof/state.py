"""Immutable proof state, symbolic values, exceptions, and stable promise records."""
from __future__ import annotations

from collections.abc import Mapping
from typing import NamedTuple

from sema.common import CallSite
from tools.linear import FALSE, TRUE, both

class Promise(NamedTuple):
    line: int
    text: str
    proven: bool
    reason: str = ""
    call_site: CallSite | None = None
    obligation_id: str = ""
    obligation_group: str = ""
    obligation_slot: str = ""


def _giveup_reason(exc: Exception) -> str:
    if isinstance(exc, RecursionError):
        return "fuel_exhausted"
    return "fuel_exhausted" if str(exc) in ("it takes too many steps", "too many ways") else "unsupported"


class Stops(Exception):
    """A contract may stop the program instead of saying yes or no; with what is true where it does."""


class Obj:
    """A value with parts: of a struct, a tuple, an enum, a list. It never changes; `part` finds out about a part when somebody asks."""
    def __init__(self, typ, parts=(), base=None):
        self.typ, self.parts, self.base = typ, dict(parts), base

    def part(self, key, make):
        at = self
        while at is not None:
            if key in at.parts:
                return at.parts[key]
            last, at = at, at.base
        last.parts[key] = made = make()
        return made

    def itself(self):
        """What a view without parts of its own looks at."""
        return self if self.base is None or self.parts else self.base.itself()

    def having(self, parts):
        return Obj(self.typ, parts, self)


_KEEP = object()


class State:
    """What the variables hold on one way through the function, and what is true on it."""
    __slots__ = ("env", "facts", "age", "fbounds")

    def __init__(self, env, facts=(), age=0, fbounds=None):
        self.env, self.facts, self.age, self.fbounds = env, facts, age, fbounds  # age: how often somebody wrote through a slice

    def replace(self, *, env=_KEEP, facts=_KEEP, age=_KEEP, fbounds=_KEEP) -> State:
        """Copy this state, keeping every field that is not explicitly updated."""
        return State(
            self.env if env is _KEEP else env,
            self.facts if facts is _KEEP else facts,
            self.age if age is _KEEP else age,
            self.fbounds if fbounds is _KEEP else fbounds,
        )

    def put(self, decl, value):
        return self.replace(env={**self.env, decl: value})

    def add(self, *formulas):
        """None when that cannot be true."""
        more = both(*formulas)
        return None if more == FALSE else self if more == TRUE else self.replace(facts=(*self.facts, more))

    def with_fbounds(self, updates: dict):
        return self.replace(fbounds={**(self.fbounds or {}), **updates})


class Bodiless(Exception):
    """The body of this function is needed, and `kaelo check` left it out (sema/facts/memory.py): then the program is read again with all of them."""

def _callee(target):
    return target.get("callee") if isinstance(target, Mapping) else target
