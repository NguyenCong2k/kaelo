"""Which parameters a function only reads.

`fn total(v: Vec[i64])` that never keeps `v` borrows it: the caller still owns the list
afterwards. A parameter is kept when its name appears where a value changes hands:
returned, stored, matched, or passed to a function that keeps it. The ownership pass
checks the result: moving a borrowed parameter is an error there.
"""
from __future__ import annotations


from core.tree import (
    Binary, Call, Cast, Compare, Field, ForStmt, Function, Index, Match, MethodCall, Node, TupleIndex, Var, bound_names, children,
)

from core.templates import KNOWN
from core.types import is_a
from sema.facts.operations import OPTION_READS, TAKES
from sema.forms.receivers import LIBRARY, SOME_TYPE, Receivers

READ = "read"  # Param.mode of an owned parameter that the function gives back
POINTED = "__fn"  # functions made to be pointed to: a call through a pointer gives every argument away
READING_CALLS = {"__fmt", "split_at", "println", "print", "eprintln", "panic", "__in", "__cut", "__spec",
                 "max", "min", "abs", "__json_out", "__json_quote"}
OPERATORS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}  # methods that a struct may have
READING_MODULES = ("io::", "fs::", "proc::", "env::", "str::", "math::", "clock::", "rand::", "secret::", "test::", "json::")
STORES = frozenset("push push_front insert resize fill send replace".split())  # methods of the library that keep what they are given


def _uses(node, reads, out):
    """Collect (variable name, reason): None if it is kept, else the call position that decides: (kind, function, position). A method is
    (owner, name), where the owner is None if nothing says whose it is."""
    if isinstance(node, tuple):
        for x in node:
            _uses(x, reads, out)
        return
    if not isinstance(node, Node):
        return
    if isinstance(node, Var):
        out.append((node.name, None))
        return
    safe = ()
    if isinstance(node, Match) and isinstance(node.scrutinee, Var):
        inside: list = []
        _uses(node.arms, reads, inside)
        bound = {n for arm in node.arms for b in arm.pattern.bindings or (arm.pattern,) if reads.may_own(arm.pattern, b)
                 for n in bound_names(b)}
        # What happens to a part of the value happens to the value.
        out += [(node.scrutinee.name, why and ("method", *why[1:]) if why and why[0] == "own method" else why)
                if name in bound else (name, why) for name, why in inside]
        return
    if isinstance(node, (Field, Index, TupleIndex)):
        safe = (node.obj,)
    elif isinstance(node, ForStmt):
        safe = (node.iterable,)
    elif isinstance(node, Binary):
        safe = _decided((node.left, node.right), "operator", (None, OPERATORS.get(node.op)), 0, out)
    elif isinstance(node, Compare):
        safe = (node.left, node.right)
    elif isinstance(node, Cast):
        safe = (node.expr,)
    elif isinstance(node, MethodCall):
        method = reads.owner(node), node.name
        out += [(node.obj.name, ("own method", method, 0))] if isinstance(node.obj, Var) else []
        safe = (node.obj, *_decided(node.args, "method", method, 1, out))
    elif isinstance(node, Call):
        own = reads.called(reads.module, node.name)
        if node.name in READING_CALLS and not own or node.name.startswith(READING_MODULES):
            safe = node.args
        else:
            safe = _decided(node.args, "function", own or node.name, 0, out)
    for value in children(node):
        for x in value if isinstance(value, tuple) else (value,):
            if not (isinstance(x, Var) and any(x is s for s in safe)):
                _uses(x, reads, out)


def _decided(args, kind, name, first, out):
    direct = [(i, a) for i, a in enumerate(args) if isinstance(a, Var)]
    out += [(a.name, (kind, name, i + first)) for i, a in direct]
    return [a for _i, a in direct]


class ReadParams:
    """The answer for every function of a program; more can be added later (generic instances)."""

    def __init__(self):
        self.kept: dict[tuple, set[int]] = {}  # (kind, name) -> positions that it keeps
        self.groups: dict[tuple, list] = {}  # a method -> the keys in `kept` for all of its name, and for those of types with an interface
        self.waiting: dict[tuple, list] = {}  # (function, position) -> the parameters that are kept as soon as this one is
        self.module = self.called = None  # where the tree in hand stands, and (module, name) -> the function that a call there means
        self.receivers = None  # what is known of the variables there
        self.owned_parts: dict[str, set[int]] = {}  # variant -> payload positions that may own something

    def may_own(self, pattern, bind) -> bool:
        owned = self.owned_parts.get(pattern.variant)
        return owned is None or bind is pattern or bool(pattern.names) or next(i for i, b in enumerate(pattern.bindings) if b is bind) in owned

    def owner(self, call: MethodCall):
        """The type whose method this is. It only matters if a type of the program has a method of this name."""
        return self.receivers.owner(call.obj) if ("method", (None, call.name)) in self.kept else None

    def keeps_part(self, match, module, receivers) -> bool:
        """Does an arm of this match keep an owned part of the value?"""
        self.module, self.receivers = module, receivers
        found: list = []
        _uses((match,), self, found)
        return any(name == match.scrutinee.name and self._keeps(why) for name, why in found)

    def add(self, functions: list[tuple[Function, tuple, Receivers]], called):
        self.called = called
        for _fn, key, receivers in functions:
            if key[0] == "method" and key not in self.groups:
                self.groups[key] = [("method", (owner, key[1][1])) for owner in (None, *[SOME_TYPE] * receivers.has_interface())]
            for k in (key, *self.groups.get(key, ())):
                self.kept.setdefault(k, set())
        for fn, key, self.receivers in functions:
            self.module = self.receivers.module
            if fn.name.startswith(POINTED):
                for i in range(len(fn.params)):
                    self._keep(key, i)
            params = {p.name: (i, is_a(p.type.removeprefix(KNOWN), "Option", "Result")) for i, p in enumerate(fn.params)}
            found: list = []
            _uses(fn.body, self, found)
            for name, why in found:
                if name in params:
                    i, optional = params[name]
                    if why and why[0] == "own method":
                        why = None if optional and why[1][1] not in OPTION_READS else ("method", *why[1:])
                    if self._keeps(why):
                        self._keep(key, i)
                    else:
                        self.waiting.setdefault((self._function(why), why[2]), []).append((key, i))

    def _keep(self, key, i):
        todo = [(key, i)]
        while todo:
            key, i = todo.pop()
            if i not in self.kept[key]:
                self.kept[key].add(i)
                todo += self.waiting.pop((key, i), ())
                todo += [(group, i) for group in self.groups.get(key, ())]

    def _function(self, why):
        """The key in `kept`. A method that nothing says whose it is, or that its type does not have, counts as one of any type."""
        kind, name, _i = why
        if kind == "function":
            return kind, name
        return ("method", name) if name[0] == LIBRARY or ("method", name) in self.kept else ("method", (None, name[1]))

    def _keeps(self, why) -> bool:
        if why is None:
            return True
        kind, name, i = why
        known = self.kept.get(self._function(why))
        if known is None:  # a library operation
            return kind == "function" or kind != "operator" and (i > 0 or name[1] in TAKES)
        return i in known or kind == "method" and i > 0 and name[0] is None and name[1] in STORES  # it may be that of a list

    def is_read(self, function, i: int) -> bool:
        return i not in self.kept[function[1]]
