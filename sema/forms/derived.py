"""Text of any value, and `==` and `<` for values that are not numbers or text."""
from __future__ import annotations

from core.tree import Call, Compare, Lit, Match, MatchArm, MatchPattern, MethodCall, PatternBind, TupleIndex, Unary
from core.types import LIVE, args_of, is_a, list_elem, split_tuple_types, symbol
from sema.names.library import is_map
from sema.forms.rewrite import TEXT, is_place


class _DerivedMixin:
    def _shown_any(self, e, typ):
        """`e`, of a type without text of its own, as text."""
        elem = list_elem(typ)
        parts = split_tuple_types(typ)
        if parts:
            if not is_place(e):
                name, let = self._bind(e, "tuple", e)
                return self._block(e, (let,), self._new(e, Call, name="__fmt", args=(self._var(e, name),)))
            items = []
            for i, part in enumerate(parts):
                items += [self._new(e, Lit, value=", " if i else "(")]
                items += self._quoted(self._new(e, TupleIndex, obj=self._again(e), index=i), part)
            return self._new(e, Call, name="__fmt", args=(*items, self._new(e, Lit, value=")")))
        if elem and elem != "?":
            return self._std(e, "show_list_text" if elem == "String" else "show_list", e)
        if is_map(typ):
            texts = [t in TEXT for t in args_of(typ)]
            return self._std(e, "show_map" + "_text" * any(texts), e, *(self._new(e, Lit, value=x) for x in texts if any(texts)))
        if is_a(typ, "HashSet"):
            return self._std(e, "show_set", self._new(e, MethodCall, obj=e, name="to_vec", args=()))
        if "?" in typ:
            self._not_known_yet(e, e, typ)
        if is_a(typ, "Option", "Result"):  # what it holds, None, or fail with the reason
            good, bad = ("Some", "None") if is_a(typ, "Option") else ("Ok", "Err")
            held = dict(self.enums[typ])
            arms = []
            for variant in (good, bad):
                name = self._hidden(e, variant.lower())
                binds = tuple(self._new(e, PatternBind, name=name) for _ in held[variant])
                parts = [self._var(e, name)] if binds else [self._new(e, Lit, value="None")]
                if variant == "Err":
                    parts = [self._new(e, Lit, value="fail "), *parts]
                arms.append(self._new(e, MatchArm, body_kind="expr", body=self._new(e, Call, name="__fmt", args=tuple(parts)), pattern=self._new(
                    e, MatchPattern, enum_name=None, variant=variant, bindings=binds)))
            return self._new(e, Match, scrutinee=e, arms=tuple(arms))
        if typ in self.structs or typ in self.enums:
            return self._new(e, Call, name=self._derived(typ, "say" if self._says_itself(typ) else "show"), args=(e,))
        return None

    def _says_itself(self, typ) -> bool:
        """Whether the type has `fn text() -> str`. In there, `f"{self}"` is what it would be without."""
        name = f"{typ}__text"
        entry = self.entries.get(name)
        return bool(entry) and self.tf.canonical_name != name and entry["return_type"] == "String" and [p.mode for p in entry["ast"].params] == [""]

    def _quoted(self, e, typ):
        """Text inside a larger value is shown with its quotes."""
        return [self._std(e, "quoted", e) if typ in TEXT else e]

    def _equal(self, e: Compare, typ):
        """`a == b` and `a < b` for values that are not numbers or text, or None."""
        equality = e.op in ("==", "!=")
        test = self._compared_by(e, typ, "eq" if equality else "cmp", e.left, e.right)
        if test is None or e.op == "==":
            return test
        return self._new(e, Unary, op="not", operand=test) if equality else self._new(e, Compare, op=e.op, left=test, right=self._number(e, 0))

    def _compared_by(self, e, typ, name, a, b):
        """`a.eq(b)` or `a.cmp(b)`: the function of the type itself, or the one that follows from what it is made of."""
        if self._has_method(typ, name):
            return self._new(e, MethodCall, obj=a, name=name, args=(b,))
        if name == "eq" and (is_map(typ) or is_a(typ, "HashSet")):
            return self._std(e, "equal_maps" if is_map(typ) else "equal_sets", a, b)
        if list_elem(typ):
            return self._std(e, "equal_lists" if name == "eq" else "order_of_lists", a, b)
        if split_tuple_types(typ) or typ in self.enums or typ in self.structs and not (name == "cmp" and self._box_of(typ)):
            return self._new(e, Call, name=self._derived(typ, "equal" if name == "eq" else "order"), args=(a, b))
        return None

    def _derived(self, typ, what) -> str:
        """The function that shows or compares a struct, an enum or a tuple; written the first time it is needed."""
        items = split_tuple_types(typ)
        module = "$std" if items else self.ns.type_symbols[typ].module_id
        name = f"__{what}__{symbol(typ)}"
        full = f"{self.ns.tag(module)}::{name}"
        if (typ, what) in self._derivations:
            return full
        self._derivations.add((typ, what))
        write = {"say": None, "show": _show, "equal": _equal, "order": _order}[what]
        if write is None:
            body = "a.text()"
        elif items or typ in self.structs:
            held = self._box_of(typ)  # a box is one pointer, not a list: only what it holds can be asked for
            body = write.struct(self.ns.parts(typ)[0], [(HELD, held)] if held else list(enumerate(items)) if items else self.structs[typ])
        else:
            # Circle(Circle { r: 1 }), and a value of an interface, are shown as what they hold.
            alone = {v for v, held in self.enums[typ] if len(held) == 1 and held[0] in self.ns.type_symbols
                     and (typ in self.ns.interface_of or self.ns.type_symbols[held[0]].raw == v)}
            body = write.enum(alone, self.enums[typ])
        head = f"(a: {TYPE}) -> str" if what in ("say", "show") else f"(a: {TYPE}, b: {TYPE}) -> {'bool' if what == 'equal' else 'i32'}"
        self._add_source(module, f"fn {name}{head} {{ {body} }}", {TYPE: typ})
        return full


TYPE = "TheType"
HELD = "__held[0]"


def _part(value, typ) -> str:
    """A part of a larger value, inside a text with {...}."""
    return f"{{__quoted({value})}}" if typ in TEXT else f"{{{value}}}"


class _show:
    @staticmethod
    def struct(name, fields):
        if fields[0][0] == "__empty":
            return f'"{name}"'
        if fields[0][0] == HELD:
            return f'f"{{a.{HELD}}}"'
        items = ", ".join(f"{n}: {_part(f'a.{n}', t)}" for n, t in fields if n != LIVE)
        return f'f"{name} {{{{ {items} }}}}"'

    @staticmethod
    def enum(alone, variants):
        def arm(v, payload):
            if not payload:
                return f'{v} => "{v}".clone()'
            if v in alone:
                return f'{v}(x) => f"{{x}}"'
            names = [f"x{i}" for i in range(len(payload))]
            items = ", ".join(map(_part, names, payload))
            return f'{v}({", ".join(names)}) => f"{v}({items})"'
        return "match a { " + ", ".join(arm(v, p) for v, p in variants) + " }"


class _equal:
    @staticmethod
    def struct(name, fields):
        return " and ".join(f"a.{n} == b.{n}" for n, _t in fields)

    @staticmethod
    def enum(_alone, variants):
        def arm(v, payload):
            if not payload:
                return f"{v} => match b {{ {v} => true, _ => false }}"
            xs, ys = ([f"{c}{i}" for i in range(len(payload))] for c in "xy")
            test = " and ".join(f"{x} == {y}" for x, y in zip(xs, ys))
            rest = ", _ => false" if len(variants) > 1 else ""
            return f"{v}({', '.join(xs)}) => match b {{ {v}({', '.join(ys)}) => {test}{rest} }}"
        return "match a { " + ", ".join(arm(v, p) for v, p in variants) + " }"


class _order:
    """Field by field, and a variant before those that are declared after it."""
    @staticmethod
    def parts(pairs):
        *firsts, last = [f"{x}.cmp({y})" for x, y in pairs]
        return " ".join(f"let c{i} = {test} if c{i} != 0 {{ return c{i} }}" for i, test in enumerate(firsts)) + " " + last

    @staticmethod
    def struct(name, fields):
        return _order.parts((f"a.{n}", f"b.{n}") for n, _t in fields)

    @staticmethod
    def enum(_alone, variants):
        def place(x):
            return f"let at_{x} = match {x} {{ " + ", ".join(
                (f"{v}({', '.join('_' for _ in p)})" if p else v) + f" => {i}" for i, (v, p) in enumerate(variants)) + " } "
        arms = [f"{v}({', '.join(f'x{i}' for i in range(len(p)))}) => match b {{ {v}({', '.join(f'y{i}' for i in range(len(p)))}) => {{ "
                f"{_order.parts((f'x{i}', f'y{i}') for i in range(len(p)))} }}{', _ => 0' if len(variants) > 1 else ''} }}" for v, p in variants if p]
        rest = ", _ => 0" if len(arms) < len(variants) else ""
        return place("a") + place("b") + "if at_a != at_b { return if at_a < at_b { -1 } else { 1 } } " + (
            "match a { " + ", ".join(arms) + rest + " }" if arms else "0")
