"""Which promises of a program hold for every input? Decided by reading the function, without running it.

A function is followed along all of its ways at once: a number is a sum of unknowns, and a way is the list of what has to
be true to be on it. A promise is proven when "on this way, and the promise is broken" has no solution in whole numbers.
A loop is followed once, from any state that its invariants allow; the invariants are guessed, and those that do not
hold are dropped until the rest keeps itself.

"Proven" is about functions that come back: + - * stop the program when the result does not fit, and so does an index
outside of a list. A contract itself has to be computed without such a stop; only its + - * are those of mathematics,
without a largest number. What is not followed (what a text says, floats, closures, threads) gives an unknown value or no
answer, never a wrong one.

`forall x in v` is shown for one number of an element that nobody knows anything about: `self.at`. What was shown for it holds for
every number; so a `forall` that is counted on may stand only where `each_alike` says so, and not under a `not`.
"""
from __future__ import annotations

from tools.proof.contracts import Prover
from tools.proof.engine import _Walk
from tools.proof.state import Bodiless, Obj, Promise, State

__all__ = ["Bodiless", "Obj", "Promise", "Prover", "State", "_Walk"]
