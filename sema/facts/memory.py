"""What `kaelo check` keeps in mind from one time to the next, so that it looks again only at functions that may say something new.

A function that had no mistake has none now if nothing changed that its checking looks at:

- the text of the function itself;
- the head of each function that it names (what stands in front of the body), and the heads of those that such a head names;
- everything else in the program that is no function body: structs, methods as they are declared, constants, imports, templates;
- the compiler.

`Memory` makes one key of all that for each function. If it is the one from the last time, the checker takes the function as it is
declared (`TypedFunction.before`) and leaves its body alone. What the body does besides computing is remembered with the key, since
others need to know: `sema/facts/effects.py`.

Which parameters a function only reads counts for those that call it, too, but is only known after its body was looked at
(`sema/owners/keeps.py`). So these answers are remembered as well (`Memory.modes`), and if one of them is another one now, the program is
checked again as a whole.

It only ever says "no mistake". As soon as there is one anywhere, the program is checked again as a whole, so every message comes from
there; so does whatever `check` says about a promise that it cannot prove, or about a `???`. A build does not ask the memory at all.
Never remembered are functions whose bodies somebody follows: those that a contract calls (`tools/prove.py`), those that an extension looks at
after the check, such as `@gpu`, and whatever these call: `lacks` says when one of them is missing. Nor are those that make an instance
of a template of the file itself, as `check` tells about each of these.
"""
from __future__ import annotations

import marshal
import re
from pathlib import Path
from typing import NamedTuple

from core.kept import compiler, digest, load, save
from core.tree import Call, MethodCall, Var, walk
from sema.facts.effects import calls, reached, what_runs, _ended, _touches, _uses

WORD, LINE = re.compile(r"[^\W\d]\w*"), re.compile("\n")
BEFORE = re.compile(r"(?:@\w+(?:\([^()]*\))?\s*)*(?:\bpub\s*)?$")  # what belongs to the function that comes next
COMMENT = re.compile(r'''"""[\s\S]*?"""|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'|#[^\n]*''')


class Acts(NamedTuple):
    """What a function does besides computing, with what the instances of templates do that it calls."""
    uses: tuple
    touches: tuple
    runs: tuple  # the other functions of the program that may run while it does
    ensures: tuple | None  # what it promises, and what those that it calls ask for, all of it proven: (how many lines down, text). None: nobody
    # asked, as `check` only tells about the promises of the file itself and of what that counts on
    calls: tuple | None
    relied: tuple  # whatever the proofs look at: (names, digest of the texts)
    fn_refs: tuple  # referenced functions taken as values: (canonical, params, ret)
    indirect_sigs: tuple  # indirect call signatures: (params, ret)


def _code(text: str) -> list:
    """The words of each line without the comments."""
    if 'f"' not in text:  # inside of such a text there may be other texts
        text = COMMENT.sub(lambda m: "" if m[0].startswith("#") else m[0], text)
    return [line.split() for line in text.split("\n") if line and not line.isspace()]


class Memory:
    def __init__(self, path: str, about=(), followed=()):
        """`about`: what else the answer depends on. `followed`: attributes of functions that an extension looks at after the check."""
        self.about, self.followed, self.file = about, frozenset(followed), f"checked_{digest(str(Path(path).resolve())).hex()}.bin"
        self.made_from = compiler("core", "syntax", "sema", "tools", "std", "extensions")
        self.keys: dict[str, bytes] = {}  # function -> its key
        self.looked_at = set()  # the functions of `followed`, and what they call
        try:
            self.known, self.modes = marshal.loads(load(self.file, self.made_from) or b"")  # function -> (its key, *Acts); -> those of its parameters
        except (EOFError, ValueError, TypeError):  # not there yet, or not whole
            self.known, self.modes = {}, {}

    def look(self, checker):
        """Makes the keys, as soon as the checker knows what each function takes and gives."""
        entries = checker.entries
        self.plain = {name for name, entry in entries.items() if not entry.get("lazy")}
        self.texts = {}  # function -> all of it
        about = [self.about, [m[:2] for m in checker.ns.more]]  # an instance that became the value of an interface counts for all who use that
        rest, heads, asked = [], {}, set()  # what is no function; plain name -> the heads of such functions; whose bodies somebody follows
        for unit in checker.ns.units:
            if unit.unit_id == "$std":
                continue
            about.append((unit.unit_id, unit.path, [(b.alias, b.target_id) for b in unit.imports]))
            text, at = unit.text, 0
            if not text:  # from C
                about.append(repr(unit.program))
                continue
            lines = [0, *(m.end() for m in LINE.finditer(text))]

            def place(span):
                return lines[span.line - 1] + span.col - 1
            own = [(place(entries[name]["ast"].span), name) for name in self.plain if entries[name]["module_id"] == unit.unit_id]
            for start, name in sorted(own):
                entry = entries[name]
                fn, end = entry["ast"], start + entry["ast"].span.length
                first = min((p for s in fn.body if start < (p := place(s.span)) < end), default=end)
                body = text.rfind("{", start, first)
                if first == end or _code(text[body + 1:first]):  # nobody wrote that statement: then all of it is the head
                    body = end
                head = unit.unit_id, text[start:body], fn.is_pub, repr(fn.attributes)
                if entry["is_method"]:  # it is found by the type of a value: nobody can say from the text who means it
                    rest.append(repr(head))
                else:
                    heads.setdefault(fn.name, []).append(head)
                for x in walk((*fn.requires, *fn.ensures)):
                    if isinstance(x, (Call, MethodCall, Var)):  # `ap(one, a)`: `one` is followed, too
                        asked.add(x.name.rpartition("::")[2])
                self.texts[name] = text[start:end]
                rest += _code(BEFORE.sub("", text[at:start]))
                at = max(at, end)
            rest += _code(text[at:])
        words = {name: set(WORD.findall(text)) for name, text in self.texts.items()}
        in_heads = {name: set(WORD.findall(repr(found))) & heads.keys() for name, found in heads.items()}

        def named(names) -> list:
            """The heads of these functions, and of those that they name."""
            names, new = set(), names & heads.keys()
            while new:
                names |= new
                new = set().union(*(in_heads[n] for n in new)) - names
            return [heads[n] for n in sorted(names)]
        around = digest(about, rest, named(set(WORD.findall(repr(rest)))))
        followed = set()
        while new := {name for name in self.texts.keys() - followed if entries[name]["ast"].name in asked}:
            followed |= new
            asked = set().union(*(words[name] for name in new))
        for name, text in self.texts.items():
            entry = entries[name]
            if name not in followed and entry["ast"].name not in ("main", "__main"):
                self.keys[name] = digest(around, name, text, entry["ast"].is_pub, repr(entry["ast"].attributes), named(words[name]))

    def lacks(self, typed) -> bool:
        """Is the body of a function not there that an extension looks at? Then the program is read again with all of them."""
        first = [name for name, tf in typed.functions.items() if any(a.name in self.followed for a in tf.ast.attributes)]
        self.looked_at = reached(first, what_runs(typed)) if first else set()
        return any(name in self.looked_at and tf.before for name, tf in typed.functions.items())

    def outdated(self, typed) -> bool:
        """Did a function that is new here keep other parameters the last time? Then those that call it may say something else."""
        now = self._modes(typed)
        return any(tf.before for tf in typed.functions.values()) and any(now[name] != old for name, old in self.modes.items() if name in now)

    def _modes(self, typed) -> dict:
        return {name: tuple(p.mode for p in tf.ast.params) for name, tf in typed.functions.items() if name in self.plain}

    def before(self, name) -> Acts | None:
        """What the function did the last time, if nothing changed since."""
        key, *acts = self.known.get(name, (None,))
        if key is None or key != self.keys.get(name) or len(acts) != len(Acts._fields):
            return None
        loaded = Acts(*acts)
        return loaded if loaded.relied == self._relied(loaded.relied[0]) else None

    def _relied(self, names) -> tuple:
        return tuple(sorted(names)), digest([self.texts.get(name) for name in sorted(names)])

    def keep(self, typed, prover, useful):
        """After a program without any mistake. `useful`: there is nothing else to say about it either; else it is looked at as a whole the next time, too."""
        known = {}

        def relied(name) -> set:
            """Every function that the proofs of this one look at. One may count on another only because that one counts on a third."""
            found, todo = set(), [name]
            while todo:
                one = todo.pop()
                f = typed.functions.get(one)  # an instance may be missing: then only a function that is as it was looked at it
                new = (set(f.before.relied[0]) if f and f.before else prover.relied.get(one, set())) - found
                found |= new
                todo += new
            return found
        root = typed.namespace.root_unit.unit_id
        told = {name for name, tf in typed.functions.items() if name not in self.plain and tf.module_id == root and not tf.ast.name.startswith("__")}
        for name, key in self.keys.items() if useful else ():
            tf = typed.functions[name]
            if name in self.looked_at:
                continue
            if tf.before:
                known[name] = key, *tf.before
                continue
            uses, touches, runs, fn_refs, indirect_sigs, todo, met = set(), set(), set(), set(), set(), [name], set()
            while todo:  # with the instances that it calls: next time they may not be there
                f = typed.functions[todo.pop()]
                uses |= _uses(f)
                touches |= _touches(f)
                for info in f.fn_ptr_calls.values():
                    if info.get("kind") == "fn_ref":
                        fn_refs.add((info["canonical"], tuple(info["params"]), info["ret"]))
                    elif info.get("kind") == "indirect":
                        indirect_sigs.add((tuple(info["params"]), info["ret"]))
                for other in (calls(f) | _ended(f, typed)) - met:
                    met.add(other)
                    if other in self.plain:
                        runs.add(other)
                    elif other in typed.functions:
                        todo.append(other)
            if met & told:
                continue
            promises = prover.done.get(name) if prover.has(name) else ((), ())
            if promises and not all(p.proven for part in promises for p in part):  # in a file that the program imports
                continue
            promises = [tuple((p.line - tf.ast.span.line, p.text, p.obligation_id, p.obligation_group, p.obligation_slot) for p in part)
                        for part in promises] if promises else (None, None)
            known[name] = (key, *(tuple(sorted(x)) for x in (uses, touches, runs)), *promises,
                           self._relied(relied(name)), tuple(sorted(fn_refs)), tuple(sorted(indirect_sigs)))
        modes = self._modes(typed) if known else {}
        if (known, modes) != (self.known, self.modes):
            save(self.file, self.made_from, marshal.dumps((known, modes)))
