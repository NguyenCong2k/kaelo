"""Methods of numbers, texts, lists, maps, sets and optional values.

Most are functions in std/: `text.lines()` calls `text_lines`, `v.zip(w)` calls `list_zip`. A name that is there
with the kind of the value in front is a method, and nothing here has to know it. What takes a closure is a loop written
out in place (loops.py); what is left is built in (names/library.py and types/calls.py).
"""
from __future__ import annotations


from core.layout import FLOAT_TYPES, NUM_TYPES
from core.tree import (
    AssignStmt, Call, Cast, ClosureExpr, Compare, ExprStmt, Field, InOutArg, Index, LetStmt, Lit, Match, MatchArm, MatchPattern, MethodCall, PatternBind, TupleIndex, replace,
)
from core.diagnostics import ErrorCode
from core.templates import known
from core.types import is_a, list_elem, slice_elem, split_tuple_types, vec_elem
from sema.common import held_type, NUMBER_METHODS
from sema.names.library import is_map
from sema.forms.rewrite import TEXT, is_place

LIST_LOOPS = ("map", "filter", "any", "all", "find", "position", "count", "fold", "sort_by", "sort_by_key")
OPTION_METHODS = ("map", "and_then", "map_err", "ok")


def kind_of(typ) -> str | None:
    """What the library calls a type: the first part of the names of its functions."""
    if typ in TEXT:
        return "text"
    if typ in NUM_TYPES:
        return "number"
    return "list" if list_elem(typ) else "map" if is_map(typ) else "set" if is_a(typ, "HashSet") else None


class _MethodMixin:
    def _library_method(self, e: MethodCall, typ, scopes):
        """The tree that a method of a built-in type stands for, or None if it is built in."""
        if is_a(typ, "Option", "Result"):
            return self._option_method(e, typ, scopes)
        kind = kind_of(typ)
        if e.name == "is_empty" and not e.args and kind not in (None, "number"):
            return self._new(e, Compare, op="==", left=self._new(e, Field, obj=e.obj, name="len"), right=self._number(e, 0))
        if e.name == "to_string" and not e.args and (kind == "number" or typ == "bool" or kind == "text"):
            return self._new(e, MethodCall, obj=e.obj, name="clone", args=()) if kind == "text" else self._new(e, Call, name="__fmt", args=(e.obj,))
        rule = kind and getattr(self, f"_{kind}_method", None)
        meant = rule and rule(e, typ, scopes)
        return meant or kind and self._prelude_method(e, typ, kind, scopes)

    def _prelude_method(self, e, typ, kind, scopes):
        """A method that std/ has; it may have a version of its own for bytes, numbers or texts."""
        known = self.ns.unit_by_id["$std"].program.generics.declared
        elem = list_elem(typ)
        names = [f"byte_{e.name}"] if typ == "u8" else []
        names += [f"{kind}_{e.name}_{'text' if elem == 'String' else 'number'}"] if elem == "String" or elem in NUM_TYPES else []
        name = next((n for n in (*names, f"{kind}_{e.name}") if n in known and known[n].is_pub), None)
        if name is None:
            return None
        own, *params = known[name].params
        if len(e.args) != len(params):
            self.error(ErrorCode.E210_BAD_CALL, f".{e.name}() takes {len(params)} argument{'s' * (len(params) != 1)}, got {len(e.args)}", e)
        if own.mode != "inout":
            return self._std(e, name, e.obj, *e.args)
        if typ == "Str" or is_a(typ, "Slice", "Array"):
            return None
        self._mutable_receiver_prefix(e, scopes, f"{e.name}()")
        return self._std(e, name, self._new(e, InOutArg, expr=e.obj), *e.args)

    # ---- numbers and texts ----
    def _number_method(self, e, typ, scopes):
        name, args = e.name, e.args
        if typ not in FLOAT_TYPES and NUMBER_METHODS.get(name, "?")[0] == "float" and name != "pow":  # 2.sqrt()
            return self._new(e, MethodCall, obj=self._new(e, Cast, expr=e.obj, type="f64"), name=name, args=args)
        if name in ("min", "max") and len(args) == 1:
            self._common_type((e.obj, args[0]), scopes)
        if name == "clamp" and len(args) == 2:
            return self._new(e, MethodCall, obj=self._new(e, MethodCall, obj=e.obj, name="max", args=args[:1]), name="min", args=args[1:])
        if name == "pow" and len(args) == 1:
            if typ not in FLOAT_TYPES and self.check_expr(args[0], scopes) not in FLOAT_TYPES:
                return self._std(e, "int_pow", e.obj, *args)
            self._common_type((e.obj, args[0]), scopes)
        return None

    def _text_method(self, e, typ, scopes):
        """`s.split('a')`: one character may be given where a text is wanted."""
        if e.args and isinstance(e.args[0], Lit) and e.args[0].suffix == "u8" and e.name != "push_byte":
            return self._new(e, MethodCall, obj=e.obj, name=e.name, args=(self._new(e.args[0], Lit, value=chr(e.args[0].value)), *e.args[1:]))
        return None

    # ---- lists ----
    def _range_loop(self, e, scopes):
        """`(0..n).map(f)` and the like go over the numbers; no list of them is made."""
        if e.name not in LIST_LOOPS or e.name.startswith("sort") or not e.args or isinstance(e.args[-1], Lit):
            return None
        elem = self.check_range(e.obj, scopes)
        if e.name == "count" and held_type(e.args[0], scopes) == elem:
            return None
        return self._list_loop(e, e.name, e.args, elem, scopes)

    def _pipeline(self, e, scopes):
        """`v.map(f).filter(g).sum()` as one loop, or None. No list is made in between, so none is checked either: `f` and `g` are
        looked at once, however deep such lines stand in each other."""
        if e.name == "find" or e.name.startswith("sort") or not (
                e.name in LIST_LOOPS and e.args and isinstance(e.args[-1], ClosureExpr) or e.name == "sum" and not e.args):
            return None
        source, stages, elem = self._stages(e.obj, scopes)
        if not stages:
            return None
        if any(kind == "map" for kind, _ in stages):
            elem = None  # what the closure gives
        return self._summed(e, source, stages) if e.name == "sum" else self._list_loop(e, e.name, e.args, elem, scopes)

    def _list_method(self, e, typ, scopes):
        name, args, elem, owned = e.name, e.args, list_elem(typ), not slice_elem(typ)

        def call(new, *given, on=e.obj):
            return self._new(e, MethodCall, obj=on, name=new, args=given)
        if elem == "?":
            return None
        if name in ("first", "last") and owned:
            if is_place(e.obj):
                return call(name, *args, on=call("as_slice"))
            hidden, let = self._bind(e, "list", e.obj)
            return self._block(e, (let,), call(name, *args, on=call("as_slice", on=self._var(e, hidden))))
        if name in ("sorted", "sorted_by", "sorted_by_key"):
            hidden, let = self._bind(e, "sorted", self._std(e, "copy_of_list", e.obj), mutable=True)
            return self._block(e, (let, self._do(e, self._var(e, hidden), name.replace("sorted", "sort"), *args)), self._var(e, hidden))
        if name == "sort" and owned and elem not in NUM_TYPES | {"bool"} and not args:
            a, b = self._var(e, "__a"), self._var(e, "__b")
            return call("sort_by", self._new(e, ClosureExpr, params=("__a", "__b"), body=call("cmp", b, on=a)))
        if name in ("max_by_key", "min_by_key") and len(args) == 1:
            lets = []
            items = self._named(e.obj, lets, later=args)
            at, let = self._bind(e, "at", self._std(e, "place_of_largest" if name[:3] == "max" else "place_of_least", call("map", *args, on=items)))
            return self._block(e, (*lets, let), self._std(e, "list_get", self._again(items), self._var(e, at)))
        if name == "retain" and vec_elem(typ) and len(args) == 1:
            lets = []
            items = self._fixed(e.obj, lets, args)
            kept = self._new(e, AssignStmt, target=self._again(items), value=call("filter", *args, on=items))
            return self._on_bool(e, self._new(e, Lit, value=True), (*lets, kept), ())
        if name == "filter_map" and len(args) == 1:
            held = self._hidden(e, "held")
            kept = call("filter", self._new(e, ClosureExpr, params=(held,), body=call("is_some", on=self._var(e, held))), on=call("map", *args))
            return call("map", self._new(e, ClosureExpr, params=(held,), body=call("__unwrap", on=self._var(e, held))), on=kept)
        if name in ("group_by", "partition") and len(args) == 1:
            lets = []
            items = self._named(e.obj, lets, later=args)
            made = self._std(e, "grouped" if name == "group_by" else "parted", items, call("map", *args, on=self._again(items)))
            return self._block(e, lets, made) if lets else made
        if name in LIST_LOOPS and not (name == "count" and len(args) == 1 and (
                isinstance(args[0], Lit) or held_type(args[0], scopes) == elem)):
            return self._list_loop(e, name, args, elem, scopes)
        if name == "decode" and elem == "u8" and not args:  # bytes as text, if they are UTF-8
            return call("ok", on=self._new(e, Call, name="String::from_utf8", args=(e.obj,)))
        if name == "to_vec" and not vec_elem(typ) or name == "clone" and slice_elem(typ) or name == "to_list":
            return self._std(e, "copy_of_list", e.obj)
        if name == "extend" and vec_elem(typ) and not self.owns(elem):
            return call("extend_from_slice", *args)
        if name in ("to_set", "to_map") and not args:
            return self._gathered(e, typ, name)
        return None

    def _gathered(self, e, typ, name):
        """A list as a set, or a list of pairs as a map."""
        item = self._hidden(e, "item")
        given = (self._var(e, item),)
        if name == "to_map":
            if len(split_tuple_types(list_elem(typ)) or ()) != 2:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"a map is made of pairs (key, value), not of {list_elem(typ)}", e)
            given = tuple(self._new(e, TupleIndex, obj=self._var(e, item), index=i) for i in (0, 1))
        out, let = self._bind(e, "out", self._new(e, Call, name="HashSet::new" if name == "to_set" else "HashMap::new", args=()), mutable=True)
        return self._block(e, (let, self._loop_over(e, item, e.obj, self._do(e, self._var(e, out), "insert", *given))), self._var(e, out))

    # ---- sets ----
    def _set_method(self, e, typ, scopes):
        return self._new(e, MethodCall, obj=e.obj, name="to_vec", args=()) if e.name == "to_list" and not e.args else None

    # ---- optional values ----
    def _option_method(self, e, typ, scopes):
        """map, and_then, map_err, ok, take and replace, written as what they stand for."""
        name, args = e.name, e.args
        if name in ("take", "replace") and len(args) == (name == "replace") and is_a(typ, "Option") and is_place(e.obj):
            lets = []
            held = self._fixed(e.obj, lets, args)
            if args:  # it may read the old value, so it is there first
                name, let = self._bind(e, "new", args[0], typ=typ)
                lets.append(let)
            new = self._var(e, name if args else "None")
            taken, let = self._bind(e, "taken", self._new(e, Call, name="__take", args=(held,)))
            return self._block(e, (*lets, let, self._new(e, AssignStmt, target=self._again(held), value=new)), self._var(e, taken))
        if name == "__unwrap":
            return self._unwrapped(e, typ)
        if name not in OPTION_METHODS or len(args) != (name != "ok"):
            return None
        ok, bad = ("Some", "None") if is_a(typ, "Option") else ("Ok", "Err")
        good, wrong = self._hidden(e, "good"), self._hidden(e, "bad")
        head, held = self.ns.parts(typ)
        held = list(held)
        if name in ("map", "map_err"):
            closure, at = self._closure_of(args[0], scopes, 1), int(name == "map_err")
            with self._closure_scope(closure, (held[at],), scopes):
                held[at] = self.check_expr(closure.body, scopes) if not closure.is_block else None
        held = ["String" if t == "Str" else t for t in held]
        if name == "ok":
            head, held = "Option", held[:1]
        full = "" if None in held else known(self._ensure_type(self.ns.std_enum(head, held), e)) + "::"

        def arm(variant, bind, body):
            binds = (self._new(e, PatternBind, name=bind),) if bind else ()
            return self._new(e, MatchArm, body_kind="expr", body=body, pattern=self._new(
                e, MatchPattern, enum_name=None, variant=variant, bindings=binds))

        def made(variant, value=None):
            return self._new(e, Call, name=full + variant, args=(value,)) if value is not None else self._var(e, variant)

        def called():
            return self._body(self._closure_of(args[0], scopes, 1), self._var(e, wrong if name == "map_err" else good))
        kept = made(bad, self._var(e, wrong)) if bad == "Err" else made(bad)
        yes, no = {
            "map": lambda: (made(ok, called()), kept), "and_then": lambda: (called(), kept),
            "map_err": lambda: (made(ok, self._var(e, good)), made("Err", called())), "ok": lambda: (made("Some", self._var(e, good)), made("None")),
        }[name]()
        return self._new(e, Match, scrutinee=e.obj, arms=(arm(ok, good, yes), arm(bad, wrong if bad == "Err" else None, no)))

    def _unwrapped(self, e, typ):
        name = self._hidden(e, "value")
        good = self._new(e, MatchPattern, enum_name=None, variant="Some" if is_a(typ, "Option") else "Ok", bindings=(self._new(e, PatternBind, name=name),))
        stop = self._new(e, ExprStmt, expr=self._new(e, Call, name="panic", args=(self._new(e, Lit, value="there is no value"),)))
        return self._new(e, Match, scrutinee=e.obj, arms=(
            self._new(e, MatchArm, pattern=good, body_kind="expr", body=self._var(e, name)),
            self._new(e, MatchArm, pattern=self._blank(e), body_kind="block", body=(stop,))))

    def _on_bool(self, at, test, yes, no) -> Match:
        """A statement-like `if` where an expression is needed."""
        arms = [self._new(at, MatchArm, body_kind="block", body=body, pattern=self._new(
            at, MatchPattern, enum_name=None, variant=None, bindings=(), kind="lit", lit_value=value))
            for value, body in ((True, yes), (False, no))]
        return self._new(at, Match, scrutinee=test, arms=tuple(arms))

    # ---- maps ----
    def _set_map_item(self, stmt, target: Index):
        """`m[k] = v` puts a new or another value at the key."""
        return self._do(stmt, target.obj, "insert", target.index, stmt.value)

    # ---- match on text ----
    def _text_match(self, e: Match):
        """`match name { "a" => ..., other => ... }` as a match on the number of the first equal text."""
        lets, arms, tests = [], [], []
        subject = self._named(e.scrutinee, lets, later=tuple(a.body for a in e.arms))
        for arm in e.arms:
            pattern, body = arm.pattern, arm.body
            if pattern.kind == "lit" and not isinstance(pattern.lit_value, bool):
                tests.append(pattern.lit_value if isinstance(pattern.lit_value, str) else chr(pattern.lit_value % 128))  # 'a'
                pattern = replace(pattern, lit_value=len(tests) - 1)
            elif pattern.kind == "bind":
                name = {pattern.bind_name: subject}
                if self._changed_by((body,), subject):
                    let = self._new(arm, LetStmt, name=pattern.bind_name, mutable=False, type_ann=None,
                                    value=self._new(arm, MethodCall, obj=self._again(subject), name="clone", args=()))
                    body = self._block(arm, (let,), body) if arm.body_kind == "expr" else (let, *body)
                else:
                    body = self._again(body, name)
                pattern = replace(self._blank(pattern), guard=self._again(pattern.guard, name))
            elif pattern.kind != "wildcard":
                self.error(ErrorCode.E204_TYPE_MISMATCH, "text is matched with text", pattern,
                           suggested_fix='write \'"text" => ...\', or \'_ => ...\' for everything else')
            arms.append(self._new(arm, MatchArm, pattern=pattern, body_kind=arm.body_kind, body=body))
        number = self._number(e, len(tests))
        for i in reversed(range(len(tests))):
            same = self._new(e, Compare, op="==", left=self._again(subject), right=self._new(e, Lit, value=tests[i]))
            number = self._choose(e, same, self._number(e, i), number)
        new = self._new(e, Match, scrutinee=number, arms=tuple(arms))
        return self._block(e, lets, new) if lets else new
