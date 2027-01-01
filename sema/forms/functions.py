"""Library functions that are called by name, and what the calls with a reserved name stand for.

The parser writes short forms as such calls: `x in v` is `__in(x, v)`, a text with values in it is `__fmt(...)`. They are
replaced here, once the types of their operands are known.
"""
from __future__ import annotations

from sema.common import is_int_lit

import re

from core.layout import INT_TYPES, NUM_TYPES
from core.tree import (
    AssignStmt, BoolOp, Binary, Call, Cast, Compare, ExprStmt, Field, InOutArg, Index, Lit, Match, MatchArm, MatchPattern,
    MethodCall, PatternBind, RangeExpr, Unary, render, replace,
)
from core.diagnostics import ErrorCode
from syntax.expressions import SPEC
from core.templates import known
from core.types import element, is_a, list_elem, made, own_elem
from sema.names.library import is_map
from sema.names.prelude import UNIT
from sema.forms.rewrite import TEXT, has_call, is_place

CONSOLE = ("println", "print", "eprintln")
FILES = {  # name: (what it takes, what the system refuses if it fails, what makes the result of it)
    "fs::read_file": ("path", "read", "file_result"), "fs::write_file": ("path, text", "written", "file_result"),
    "fs::append_file": ("path, text", "written", "file_result"), "fs::read_bytes": ("path", "read", "file_result"),
    "fs::write_bytes": ("path, bytes", "written", "file_result"), "fs::list": ("folder", "listed", "list_result"),
    "fs::make_folder": ("path", "made", "file_result"), "fs::remove": ("path", "removed", "file_result"),
    "fs::move": ("path, new_path", "moved", "file_result"),
    "fs::copy": ("path, new_path", "copied", "file_result"), "fs::size": ("path", "looked at", "file_result"),
    "fs::modified": ("path", "looked at", "modified_result"), "fs::walk": ("folder", None, "walked"),
    "fs::temp_folder": ("name", "made", "file_result"), "proc::run": ("program, words", "run", "run_result"),
}
PRELUDE = {
    "fs::safe_path": "path_inside", "fs::join": "path_joined", "fs::file_name": "path_name", "fs::stem": "path_stem",
    "fs::extension": "path_extension", "fs::parent": "path_parent", "clock::today": "today", "clock::date_time": "date_time",
    "same_secret": "same_secret", "wipe": "wipe", "chr": "text_of_code",
}
PLAIN = {"sleep": "clock::sleep", "now": "clock::now", "exit": "process::exit"}
MOST_DIGITS = 60  # what `text_fixed` has room for


class _FunctionMixin:
    def _core_call(self, e: Call, scopes, expected, in_old):
        """What a library call or a reserved one stands for, or None."""
        name, args = e.name, e.args
        if name.startswith("__"):
            rule = getattr(self, "_mean" + name[1:], None)
            if rule is None and name.startswith("__json_"):  # sema/forms/json.py writes functions that call these
                return self._std(e, name[2:], *args)
            return rule and rule(e, scopes, expected, in_old)
        if self._is_function(name) or self._generic(name) or scopes.lookup(name):
            return None
        if name in CONSOLE:
            return self._printed(e)
        if name in FILES:
            wanted = FILES[name][0].count(",") + 1
            if len(args) != wanted:
                self.error(ErrorCode.E210_BAD_CALL, f"{name} takes {wanted} value{'s' * (wanted > 1)}, got {len(args)}", e,
                           suggested_fix=f"write '{name.replace('::', '.')}({FILES[name][0]})'")
            made = self._of_file(e)
            return made if is_a(expected, "Result") else self._or_stop(e, made)
        if name in PRELUDE:
            takes = ", ".join(p.name for p in self.ns.unit_by_id[UNIT].program.generics.declared[PRELUDE[name]].params)
            if len(args) != (len(takes.split(", ")) if takes else 0):
                self.error(ErrorCode.E210_BAD_CALL, f"{name} takes ({takes}), got {len(args)}", e, suggested_fix=f"write '{name.replace('::', '.')}({takes})'")
            return self._std(e, PRELUDE[name], *args)
        if name in PLAIN:
            return self._new(e, Call, name=PLAIN[name], args=args or ((self._number(e, 0),) if name == "exit" else ()))
        rule = getattr(self, "_call_" + name.replace("::", "_"), None)
        return rule and rule(e, args, scopes, expected)

    def _printed(self, e):
        args = e.args
        if len(args) > 1 and isinstance(args[0], Lit) and isinstance(args[0].value, str):
            hole = next((p for p in (r"\{[^}]*\}", r"%[-0-9.]*[dfsx]") if re.search(p, args[0].value)), None)
            if hole:
                parts = iter(render(a) for a in args[1:])
                self.error(ErrorCode.E210_BAD_CALL, "values stand inside the text", e, suggested_fix="write f\"" + re.sub(
                    hole, lambda m: "{" + next(parts, "...") + "}", args[0].value) + "\"")
        if len(args) > 1:
            parts = [x for a in args for x in (self._new(e, Lit, value=" "), a)][1:]
            args = (self._new(e, Call, name="__fmt", args=tuple(parts)),)
        return self._new(e, Call, name="io::" + e.name, args=args)

    def _of_file(self, e):
        """A file operation whose error is a text that names the file."""
        _takes, refused, rule = FILES[e.name]
        if refused is None:  # it does several things, and says itself what goes wrong
            return self._std(e, rule, *e.args)
        lets = []
        path = self._named(e.args[0], lets, later=e.args[1:])
        done = self._new(e, Call, name=e.name.replace("::", "::__"), args=(path, *e.args[1:]))
        made = self._std(e, rule, done, self._again(path), self._new(e, Lit, value=refused))
        return self._block(e, lets, made) if lets else made

    def _or_stop(self, e, result):
        """The value of a result, or the end of the program with its error."""
        good, why = self._hidden(e, "good"), self._hidden(e, "why")

        def arm(variant, name, **body):
            bound = (self._new(e, PatternBind, name=name),)
            return self._new(e, MatchArm, pattern=self._new(e, MatchPattern, enum_name=None, variant=variant, bindings=bound), **body)
        stop = self._new(e, ExprStmt, expr=self._new(e, Call, name="panic", args=(self._var(e, why),)))
        return self._new(e, Match, scrutinee=result, arms=(
            arm("Ok", good, body_kind="expr", body=self._var(e, good)), arm("Err", why, body_kind="block", body=(stop,))))

    # ---- numbers ----
    def _call_abs(self, e, args, scopes, expected):
        return self._new(e, MethodCall, obj=args[0], name="abs", args=()) if len(args) == 1 else None

    def _call_min(self, e, args, scopes, expected):
        """`min(a, b, c)`; the smallest of a list is `items.min()`."""
        if len(args) < 2:
            if args and list_elem(self.check_expr(args[0], scopes)):
                self.error(ErrorCode.E210_BAD_CALL, f"{e.name}() compares values, not the items of a list", e,
                           suggested_fix=f"write '{render(args[0])}.{e.name}()'")
            return None
        if len(args) > 2:
            return self._new(e, Call, name=e.name, args=(self._new(e, Call, name=e.name, args=args[:2]), *args[2:]))
        lt, rt = self._check_pair(*args, scopes, NUM_TYPES, False, expected)
        if lt not in NUM_TYPES:
            return self._std(e, "smaller" if e.name == "min" else "larger", *args)
        self._unify(args[0], lt, args[1], rt, scopes)
        return self._new(e, MethodCall, obj=args[0], name=e.name, args=args[1:])
    _call_max = _call_min

    def _common_type(self, pair, scopes, expected=None):
        """Bring two numbers to one type, as an operator would."""
        lt, rt = self._check_pair(*pair, scopes, NUM_TYPES, False, expected)
        self._unify(pair[0], lt, pair[1], rt, scopes)

    def _call_random(self, e, args, scopes, expected):
        """`random()` is in 0.0..1.0, `random(1..=6)` one of these numbers, `random(items)` one of a list."""
        if not args:
            return self._new(e, Call, name="rand::unit", args=())
        x = args[0]
        if isinstance(x, RangeExpr):
            return self._std(e, "random_to" if x.inclusive else "random_between", x.start, x.end)
        if len(args) > 1 or not is_place(x):
            self.error(ErrorCode.E210_BAD_CALL, "random() needs a range or the name of a list", e,
                       suggested_fix="write 'random()' for 0.0 to 1.0, 'random(1..=6)' for a whole number, 'random(items)' for one of a list")
        lets = []
        x = self._fixed(x, lets, ())
        at, let = self._bind(e, "at", self._std(e, "random_between", self._number(e, 0), self._new(e, Field, obj=self._again(x), name="len")))
        return self._block(e, (*lets, let), self._new(e, MethodCall, obj=self._new(e, Index, obj=x, index=self._var(e, at)), name="clone", args=()))

    # ---- texts ----
    def _call_ord(self, e, args, scopes, expected):
        """The number of a character."""
        if len(args) != 1:
            return None
        return self._std(e, "code_of", args[0]) if self.check_expr(args[0], scopes) in TEXT else self._new(e, Cast, expr=args[0], type="i64")

    def _call_input(self, e, args, scopes, expected):
        """`input("name? ")`: a line that the user types, or "" at the end."""
        asked = [self._new(e, ExprStmt, expr=self._new(e, Call, name="print", args=args))] if args else []
        line = self._new(e, MethodCall, obj=self._new(e, Call, name="io::read_line", args=()), name="__or", args=(self._new(e, Lit, value=""),))
        return self._block(e, asked, line)

    # ---- the rest ----
    def _call_Mutex_new(self, e, args, scopes, expected):
        """`Mutex.new(value)`"""
        if len(args) != 1:
            self.error(ErrorCode.E210_BAD_CALL, "a Mutex holds one value", e, suggested_fix="write 'Mutex.new(value)'")
        held = element(expected, "Mutex") or self._list_element(
            self._new(e, Call, name="__list", args=args), scopes)
        return self._new(e, Call, name=f"{known(made("Mutex", held))}::new", args=args)

    def _call_Channel_new(self, e, args, scopes, expected):
        """`Channel.new(room)`"""
        held = element(expected, "Channel")
        if held is None or len(args) != 1:
            self.error(ErrorCode.E210_BAD_CALL, "Channel.new() takes one number: how many wait in it at most" if len(args) != 1 else "nothing says what this Channel carries", e,
                       suggested_fix="write 'let jobs: Channel[int] = Channel.new(16)'")
        return self._new(e, Call, name=f"{known(expected)}::new", args=args)

    def _call_swap(self, e, args, scopes, expected):
        """`swap(mut a, mut b)`"""
        if len(args) != 2 or not all(isinstance(a, InOutArg) and is_place(a.expr) for a in args):
            self.error(ErrorCode.E210_BAD_CALL, "swap() exchanges two variables", e, suggested_fix="write 'swap(mut a, mut b)'")
        lets = []
        a, b = (self._fixed(x.expr, lets, args) for x in args)
        kept, let = self._bind(e, "kept", self._new(e, Call, name="__take", args=(a,)))
        steps = (*lets, let, self._new(e, AssignStmt, target=self._again(a), value=self._new(e, Call, name="__take", args=(self._again(b),))),
                 self._new(e, AssignStmt, target=self._again(b), value=self._var(e, kept)))
        return self._on_bool(e, self._new(e, Lit, value=True), steps, ())

    def _call_assert(self, e, args, scopes, expected):
        """`assert(test)`, and `assert(test, "what is wrong")`"""
        if not 1 <= len(args) <= 2:
            self.error(ErrorCode.E210_BAD_CALL, "assert() takes a test and, if you like, a text", e, suggested_fix="write 'assert(x > 0, \"what is wrong\")'")
        if len(args) == 1:
            args = (*args, self._new(e, Lit, value=f"this is not true: {render(args[0])}"))
        return self._on_bool(e, args[0], (), (self._new(e, ExprStmt, expr=self._new(e, Call, name="panic", args=args[1:])),))

    def _call_assert_eq(self, e, args, scopes, expected):
        if len(args) != 2:
            self.error(ErrorCode.E210_BAD_CALL, "assert_eq() takes two values", e, suggested_fix="write 'assert_eq(found, wanted)'")
        lets = []
        a, b = (self._named(x, lets, typ=t if (own_elem(t) or t in self.enums) and "?" not in t else None, later=args[i + 1:])
                for i, (x, t) in enumerate(zip(args, self._compared(*args, scopes))))
        text = self._new(e, Call, name="__fmt", args=(a, self._new(e, Lit, value=" is not "), b))
        test = self._new(e, Compare, op="==", left=self._again(a), right=self._again(b))
        check = self._new(e, Call, name="assert", args=(test, text))
        return self._block(e, lets, check) if lets else check

    def _call_assert_near(self, e, args, scopes, expected):
        """`assert_near(a, b)`, or with the distance that is allowed: `assert_near(a, b, 0.001)`"""
        if not 2 <= len(args) <= 3:
            self.error(ErrorCode.E210_BAD_CALL, "assert_near() takes two numbers and the distance between them", e,
                       suggested_fix="write 'assert_near(found, wanted, 0.001)'")
        lets = []
        self._common_type(args[:2], scopes)
        a, b = (self._named(x, lets, later=args[i + 1:]) for i, x in enumerate(args[:2]))
        apart = self._new(e, MethodCall, obj=self._new(e, Binary, op="-", left=self._again(a), right=self._again(b)), name="abs", args=())
        test = self._new(e, Compare, op="<=", left=apart, right=args[2] if args[2:] else self._new(e, Lit, value=1e-9))
        text = self._new(e, Call, name="__fmt", args=(a, self._new(e, Lit, value=" is not near "), b))
        check = self._new(e, Call, name="assert", args=(test, text))
        return self._block(e, lets, check) if lets else check

    # ---- reserved names ----
    def _mean_in(self, e, scopes, expected, in_old):
        item, where = e.args
        if not isinstance(where, RangeExpr):
            if self.check_expr(where, scopes) in TEXT and self.check_expr(item, scopes) == "u8":
                return self._std(e, "has_byte", where, item)
            lets = []
            if has_call(where):
                self.check_expr(item, scopes)
                item = self._named(item, lets, later=(where,))
            test = self._new(e, MethodCall, obj=where, name="contains", args=(item,))
            return self._block(e, lets, test) if lets else test
        lets = []
        self.check_expr(item, scopes)
        item = self._named(item, lets, later=(where.start, where.end))
        test = self._new(e, BoolOp, op="and", left=self._new(e, Compare, op=">=", left=item, right=where.start),
                         right=self._new(e, Compare, op="<=" if where.inclusive else "<", left=self._again(item), right=where.end))
        return self._block(e, lets, test) if lets else test

    def _mean_quoted(self, e, scopes, expected, in_old):
        return self._std(e, "quoted", *e.args)

    def _mean_cut(self, e, scopes, expected, in_old):
        base, low, *rest = e.args
        typ = self.check_expr(base, scopes)
        lets = []
        if is_place(base):
            base = self._fixed(base, lets, (low, *rest))
        low, *rest = (self._from_end(base, x) for x in (low, *rest))
        if typ not in TEXT and not list_elem(typ):
            self.error(ErrorCode.E206_BAD_OPERAND, f"{typ} has no parts to slice with [a..b]", e)
        if not is_place(base):
            owned = typ == "String" or own_elem(typ)
            base = self._named(base, lets) if not isinstance(base, Lit) else base
            if owned:  # a part of a value that ends here is a copy of it
                part = self._new(e, Call, name="__cut", args=(base, low, *rest))
                return self._block(e, lets, self._new(e, MethodCall, obj=part, name="clone", args=()))
        high = rest[0] if rest else self._new(e, Field, obj=self._again(base), name="len")
        part = self._new(e, MethodCall, obj=base, name="cut", args=(low, high)) if typ in TEXT else \
            self._new(e, MethodCall, obj=base, name="__slice", args=(low, high))
        return self._block(e, lets, part) if lets else part

    def _mean_map(self, e, scopes, expected, in_old):
        if expected and is_a(expected, "HashSet") and not e.args:
            return self._empty(e, expected)
        typ = expected if expected and is_map(expected) else None
        if typ is None:
            if not e.args:
                self._store(e, "HashMap[?,?]")
                return e
            typ = made("HashMap", *(self._list_element(self._new(e, Call, name="__list", args=part), scopes)
                                    for part in (e.args[::2], e.args[1::2])))
        name, let = self._bind(e, "map", self._empty(e, typ), mutable=True)
        adds = [self._do(k, self._var(e, name), "insert", k, v) for k, v in zip(e.args[::2], e.args[1::2])]
        return self._block(e, (let, *adds), self._var(e, name))

    def _mean_spec(self, e, scopes, expected, in_old):
        """`{value:spec}` in a text."""
        value, spec, *asked = e.args
        align, zero, width, commas, digits, base = SPEC.fullmatch(spec.value).groups()
        typ = self.check_expr(value, scopes)
        number = typ in NUM_TYPES
        if (commas or digits or base or zero) and not number or base and (commas or typ not in INT_TYPES):
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"the format ':{spec.value}' needs a number, got {typ}", value)
        if digits:
            if int(digits) > MOST_DIGITS:
                self.error(ErrorCode.E206_BAD_OPERAND, f"at most {MOST_DIGITS} digits stand behind the point", spec)
            text = self._new(e, Call, name="str::fixed", args=(value, self._number(spec, int(digits), "usize")))
        elif base == "c":
            text = self._std(e, "text_of_byte", value)
        elif base:
            text = self._std(e, "int_digits", self._new(e, Cast, expr=value, type="u64"),
                             self._number(e, 2 if base == "b" else 16), self._new(e, Lit, value=base == "X"))
        else:
            text = value if typ in TEXT else self._new(e, Call, name="__fmt", args=(value,))
        if commas:
            text = self._std(e, "with_commas", text)
        if width:
            side = "0" if zero and not align else align or (">" if number else "<")
            text = self._std(e, "pad", text, asked[0] if asked else self._number(e, int(width)), self._number(e, ord(side), "u8"))
        return text

    def _numbers_of(self, rng, scopes, expected=None):
        """A range used as a value: the list of the numbers a `for` over it would give, of the same type."""
        typ = self.check_range(rng, scopes, expected and list_elem(expected))
        return self._std(rng, "int_list_to" if rng.inclusive else "int_list", *(
            replace(x, suffix=typ, node_id=self._new(x, Lit, value=0).node_id) if isinstance(x, Lit) else x
            for x in (rng.start, rng.end)))

    def _counts_back(self, index) -> bool:
        return isinstance(index, Unary) and index.op == "-" and is_int_lit(index.operand)

    def _from_end(self, obj, index):
        """`v[-1]` is `v[v.len - 1]`."""
        if not self._counts_back(index) or has_call(obj):
            return index
        return self._new(index, Binary, op="-", left=self._new(index, Field, obj=self._again(obj), name="len"),
                         right=self._number(index, index.operand.value))
