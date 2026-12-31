"""kaelo diff: what became different between two versions of a file, and for which input a function gives something else."""
from __future__ import annotations

import json
import random
import time
from dataclasses import dataclass, field

from core.tree import canonical, walk
from core.diagnostics import KaeloDiagnosticError
from core.types import args_of, is_a
from interp.machine import ContractViolation
from sema.facts.effects import reached, what_runs, effects
from syntax.display import plain_name
from tools import autotest
from tools.autotest import Values, Variant, _Endless, _Machine, _Stop, on_deep_stack, plain
from tools.front import Front
from tools.refute import hints
from tools.report import print_json

SECONDS = 4.0    # for one function
SMALLER = 400    # calls to make a difference simpler


@dataclass
class Difference:
    function: str
    what: list = field(default_factory=list)  # (kind, text): "gone", "new", "signature", "contract", "effect", "behaviour", "not compared"
    inputs: int = 0

    @property
    def breaks(self):
        return any(kind in ("gone", "signature", "behaviour") for kind, _ in self.what)


class _Side:
    """One of the two versions."""
    def __init__(self, checked):
        self.typed, self.path = checked.typed, checked.path
        self.mine = dict(checked.own_functions())
        self.runs = what_runs(checked.typed)
        self.uses = effects(checked.typed, self.runs)
        numbers, words = set(), set()
        for tf in self.mine.values():
            autotest._literals(tf.ast, numbers, words)
        self.numbers, self.words = numbers, words
        self.shown = []  # what the last call that went well gave, as it is written in a program

    def text_of(self, name) -> list:
        """The function with everything that runs because of it, also at the end of a value: if this is the same, so is what it does."""
        return sorted((tf.canonical_name, repr(canonical(tf.ast)),
                       repr([tf.builtin_calls[n.node_id].get("value") for n in walk(tf.ast) if tf.builtin_calls.get(n.node_id, {}).get("kind") == "constant"]))
                      for tf in map(self.typed.functions.get, reached({name}, self.runs)) if tf)

    def kinds(self, tf):
        return [tf.param_types.get(p.node_id, p.type) for p in tf.ast.params]

    def shape(self, t, seen=()) -> object:
        """What a type is made of, so that two of the same name can be compared."""
        if t in seen:
            return t
        held = self.typed.structs.get(t) or [x for v, ps in self.typed.enums.get(t, ()) for x in [(v, v), *((v, p) for p in ps)]]
        return t, [(n, self.shape(x, (*seen, t))) for n, x in held]

    def outcome(self, name, args, values, end):
        """("gives", result, the arguments that it may change, what it printed), ("stops", why), ("refuses", which require), or None if nobody can say."""
        tf, kinds = self.typed.functions[name], self.kinds(self.typed.functions[name])
        vm = _Machine(self.typed, end)
        try:
            given = [values.give(vm, a, k) for a, k in zip(args, kinds)]
            result = vm.call_function(name, given, [p.mode == "inout" for p in tf.ast.params])
            after = [(p.name, k, plain(a)) for p, k, a in zip(tf.ast.params, kinds, given) if p.mode == "inout"]
            self.shown = [_result(values, values.taken(result, tf.ast.return_type), tf.ast.return_type)] if tf.ast.return_type else []
            self.shown += [f"{p.name} is {values.text(values.taken(a, k), k)} afterwards" for p, k, a in zip(tf.ast.params, kinds, given) if p.mode == "inout"]
            return "gives", plain(result), after, "".join(vm.printed)
        except ContractViolation as found:
            kind, text, depth = vm.clause.kind, vm.clause.text, vm.clause.depth
            return ("refuses", text) if kind == "require" and depth == 1 else ("stops", f"'{kind} {text}' does not hold")
        except _Endless as found:
            return "stops", found.what
        except (_Stop, RecursionError, MemoryError):
            return None
        except KaeloDiagnosticError as found:
            return "stops", found.diagnostic.message.removeprefix("panic: ")


def _differ(a, b) -> bool:
    if a is None or b is None or a[0] == "refuses":
        return False
    return a[0] != b[0] or a[0] == "gives" and a != b and repr(a) != repr(b)  # repr: a NaN is no other value than a NaN


def _result(values, x, t) -> str:
    if isinstance(x, Variant) and is_a(t, "Option", "Result") and x.fields:
        return ("fails with " if x.name == "Err" else "gives ") + values.text(x.fields[0], args_of(t)[x.name == "Err"])
    return "gives " + values.text(x, t)


def _says(outcome, shown) -> str:
    kind, *rest = outcome
    if kind == "refuses":
        return f"does not take it: require {rest[0]}"
    if kind == "stops":
        return f"stops: {rest[0]}"
    return ", ".join(shown + [f"prints {json.dumps(rest[2], ensure_ascii=False)}"] * bool(rest[2])) or "does nothing"


def compare(old: _Side, new: _Side, name, cases, seed) -> Difference:
    a, b = old.typed.functions[name], new.typed.functions[name]
    found = Difference(plain_name(b.ast.name) if not b.is_method else plain_name(name))
    if a.signature_text != b.signature_text:
        found.what.append(("signature", f"{a.signature_text}  ->  {b.signature_text}"))
    for word, was, now in (("require", a.requires, b.requires), ("ensure", a.ensures, b.ensures)):
        found.what += [("contract", f"no longer '{word} {x}'") for x in was if x not in now] + [("contract", f"now '{word} {x}'") for x in now if x not in was]
    was, now = old.uses.get(name, set()), new.uses.get(name, set())
    found.what += [("effect", f"it uses {x} now") for x in sorted(now - was)] + [("effect", f"it no longer uses {x}") for x in sorted(was - now)]
    kinds = new.kinds(b)
    if list(map(old.shape, old.kinds(a))) != list(map(new.shape, kinds)):
        if a.signature_text == b.signature_text:
            found.what.append(("not compared", "a type that it takes is made of other parts now"))
        return found
    if old.text_of(name) == new.text_of(name):
        return found
    rnd = random.Random(seed)
    numbers, words = old.numbers | new.numbers, sorted(old.words | new.words)
    make, give_old = Values(new.typed, numbers, words, rnd), Values(old.typed, numbers, words, rnd)
    if not all(map(make.possible, kinds)):
        found.what.append(("not compared", "nobody can make up what it takes"))
        return found
    end = time.perf_counter() + SECONDS

    def both(args):
        return old.outcome(name, args, give_old, end + 1), new.outcome(name, args, make, end + 1)

    def inputs():
        for side in (old, new):
            yield from hints(side.typed)(name, make)
        for size in range(cases if kinds else 1):
            args = [make.make(k, min(size, 6)) for k in kinds]
            yield args
            if a.ast.requires or b.ast.requires:
                yield from make.closer(args, kinds)
    for args in inputs():
        if time.perf_counter() > end:
            break
        was, now = both(args)
        if _differ(was, now):
            end = time.perf_counter() + SECONDS
            args = _simpler(args, kinds, make, lambda x: _differ(*both(x)))
            was, now = both(args)
            call = autotest.AutoTest.written(_Shown(new, make), [(name, args)])
            found.what.append(("behaviour", f"{call}: the old one {_says(was, old.shown)}; the new one {_says(now, new.shown)}"))
            return found
        found.inputs += was is not None and now is not None and was[0] != "refuses"
    if not found.inputs:
        found.what.append(("not compared", "it reaches out of the program, or no made-up input is one that it takes"))
    return found


class _Shown:
    """What `AutoTest.written` needs to write a call."""
    def __init__(self, side, values):
        self.typed, self.values, self.kinds = side.typed, values, side.kinds


def _simpler(args, kinds, values, still):
    left, moved = SMALLER, True
    while moved and left > 0:
        moved = False
        for i, k in enumerate(kinds):
            for y in values.smaller(args[i], k):
                left -= 1
                tried = [*args[:i], y, *args[i + 1:]]
                if left > 0 and still(tried):
                    args, moved = tried, True
                    break
    return args


def differences(old: _Side, new: _Side, cases=300, seed=1337) -> list[Difference]:
    out = []
    for name in [*new.mine, *(n for n in old.mine if n not in new.mine)]:
        tf = (new.mine if name in new.mine else old.mine)[name]
        shown = plain_name(name) if tf.is_method else plain_name(tf.ast.name)
        if name not in new.mine:
            out.append(Difference(shown, [("gone", "it is no longer there")]))
        elif name not in old.mine:
            out.append(Difference(shown, [("new", "it is new")]))
        else:
            out.append(compare(old, new, name, cases, seed))
    return out


def diff(ns) -> int:
    old, new = (_Side(Front(f, ns.project_path, ns.include_dirs).read()) for f in (ns.old, ns.new))
    found = on_deep_stack(lambda: differences(old, new, ns.cases))
    broken = any(d.breaks for d in found)
    if ns.json_mode:
        print_json({"ok": not broken, "old": old.path, "new": new.path, "functions": [
            {"name": d.function, "breaks": d.breaks, "inputs": d.inputs, "differences": [{"kind": k, "text": t} for k, t in d.what]} for d in found],
            "diagnostics": []})
        return int(broken)
    for d in found:
        for _, text in d.what:
            print(f"{d.function}: {text}")
        if d.inputs and not d.breaks:
            print(f"{d.function}: written differently, and the same for {d.inputs} inputs")
    same = sum(not d.what and not d.inputs for d in found)
    print(f"{same} of {len(found)} functions are the same")
    return int(broken)
