"""Loops over anything that can be walked, and list methods that take a closure, as plain loops."""
from __future__ import annotations

from sema.common import pair_key


from core.layout import NUM_TYPES, SIGNED_INTS
from core.tree import (
    AssignStmt, Binary, BreakStmt, Call, Cast, ClosureExpr, Compare, CompoundAssignStmt, ExprStmt, Field, ForStmt, InOutArg,
    Index, LetStmt, Lit, Match, MatchArm, MatchPattern, MethodCall, PatternBind, RangeExpr, TupleIndex, Unary, Var, WhileStmt, render, replace,
)
from core.diagnostics import ErrorCode
from core.templates import KNOWN
from core.types import is_a, list_elem, made, slice_elem, split_tuple_types
from sema.names.library import is_map
from sema.forms.rewrite import TEXT, is_place


class _LoopMixin:
    def _core_loop(self, stmt: ForStmt, scopes):
        """The plain `for` behind `for i, x in v`, `for (a, b) in pairs`, `.rev()` and `.step_by(n)`, or None."""
        it = stmt.iterable
        if stmt.inout:
            return self._changing_loop(stmt, scopes)
        if stmt.pair and isinstance(it, MethodCall) and it.name == "zip" and len(it.args) == 1:
            return self._zipped(stmt, it.obj, *it.args)
        if isinstance(it, MethodCall) and isinstance(it.obj, RangeExpr) and it.name in ("rev", "step_by"):
            return self._stepped(stmt, it, scopes)
        if isinstance(it, RangeExpr) and stmt.second is None:
            return None
        lets, chars = [], False

        def loop(var, iterable, *first):
            return self._new(stmt, ForStmt, var=var, mutable=stmt.mutable, iterable=iterable,
                             body=(*first, *stmt.body), label=stmt.label)

        def let(name, value, lent=False):
            return self._new(stmt, LetStmt, name=name, mutable=False, type_ann=None, value=value, lent=lent)
        if not isinstance(it, RangeExpr):
            typ = self.check_expr(it, scopes)
            if is_place(it) and (stmt.second or is_a(typ, "HashSet")):
                it = self._fixed(it, lets, stmt.body)
            if is_a(typ, "Channel"):
                return self._receiving(stmt, it)
            if is_map(typ):
                if not stmt.pair:
                    if stmt.second is None and stmt.node_id in self.now.walks:
                        return None
                    self.error(ErrorCode.E204_TYPE_MISMATCH, "a map holds pairs", stmt,
                               suggested_fix=f"write 'for (key, value) in {render(it)}', or 'for key in {render(it)}.keys()'")
                table = self._named(it, lets)
                key, first = self._walked(stmt, stmt.var, typ)
                if stmt.second != "_":
                    first = (*first, let(stmt.second, self._new(stmt, Index, obj=self._again(table), index=self._var(stmt, key)), lent=True))
                return self._scope(stmt, (*lets, self._walk_of(loop(key, table, *first))))
            if stmt.pair:
                if len(split_tuple_types(list_elem(typ) or "") or ()) != 2:
                    self.error(ErrorCode.E204_TYPE_MISMATCH, f"the items of '{render(it)}' are not pairs: it is {typ}", stmt,
                               suggested_fix=f"write 'for i, x in {render(it)}' to count along")
                name = self._hidden(stmt, "pair")
                parts = [let(n, self._new(stmt, TupleIndex, obj=self._var(stmt, name), index=i), lent=True)
                         for i, n in enumerate((stmt.var, stmt.second)) if n != "_"]
                return self._scope(stmt, (*lets, loop(name, it, *parts)))
            if is_a(typ, "HashSet"):
                if stmt.node_id in self.now.walks:
                    return None
                if stmt.second is None:
                    key, first = self._walked(stmt, stmt.var, typ)
                    it = self._named(it, lets)
                    return self._scope(stmt, (*lets, self._walk_of(loop(key, it, *first))))
                it = self._new(stmt, MethodCall, obj=it, name="to_vec", args=())
            elif typ in TEXT:
                text = it if typ == "Str" else self._named(it, lets)
                it = self._new(stmt, MethodCall, obj=text, name="as_bytes", args=())
                chars = True
            elif stmt.second is None:
                return None
        if stmt.second is None:
            made = loop(stmt.var, it)
            if chars:
                self.now.chars.add(made.node_id)
            return self._scope(stmt, (*lets, made))
        at, count = self._bind(stmt, "at", self._number(stmt, 0, "usize"), mutable=True)
        step = self._new(stmt, CompoundAssignStmt, target=self._var(stmt, at), op="+", value=self._number(stmt, 1))
        made = loop(stmt.second, it, let(stmt.var, self._var(stmt, at)), step)
        if chars:
            self.now.chars.add(made.node_id)
        return self._scope(stmt, (*lets, count, made))

    def _receiving(self, stmt, channel):
        """`for x in channel`: until it is closed and empty."""
        if stmt.pair or stmt.second is not None:
            self.error(ErrorCode.E204_TYPE_MISMATCH, "a channel gives one value after the other", stmt,
                       suggested_fix=f"write 'for x in {render(channel)}'")
        came = self._new(stmt, MethodCall, obj=channel, name="receive", args=())
        held = self._new(stmt, PatternBind, name=stmt.var)
        some = self._new(stmt, MatchPattern, enum_name=None, variant="Some", bindings=(held,))
        none = self._new(stmt, MatchPattern, enum_name=None, variant=None, bindings=(), kind="wildcard")
        arms = (self._new(stmt, MatchArm, pattern=some, body_kind="block", body=stmt.body),
                self._new(stmt, MatchArm, pattern=none, body_kind="block", body=(self._new(stmt, BreakStmt, label=stmt.label),)))
        step = self._new(stmt, ExprStmt, expr=self._new(stmt, Match, scrutinee=came, arms=arms))
        return self._new(stmt, WhileStmt, test=self._new(stmt, Lit, value=True), body=(step,), label=stmt.label)

    def _walk_of(self, loop):
        """`loop` goes over the items of a table as they stand there; its variable is the key."""
        self.now.walks[loop.node_id] = loop.iterable
        return loop

    def _walked(self, stmt, name, typ):
        """(the variable for the key as the table holds it, what makes `name` of it)"""
        paired = pair_key(typ)
        if not paired:
            return (self._hidden(stmt, "key") if name == "_" else name), ()
        text = self._hidden(stmt, "text")
        steps, key = self._unpacked(stmt, text, paired)
        return text, () if name == "_" else (*steps, self._new(stmt, LetStmt, name=name, mutable=False, type_ann=None, value=key))

    def _zipped(self, stmt, left, right):
        """`for (a, b) in x.zip(y)` runs as long as both have an element."""
        lets = []
        left, right = self._named(left, lets, later=(right, *stmt.body)), self._named(right, lets, later=stmt.body)
        at = self._hidden(stmt, "at")

        def length(x):
            return self._new(stmt, Field, obj=self._again(x), name="len")

        def item(name, x):
            value = self._new(stmt, Index, obj=self._again(x), index=self._var(stmt, at))
            return self._new(stmt, LetStmt, name=name, mutable=False, type_ann=None,
                             value=self._new(stmt, MethodCall, obj=value, name="clone", args=()))
        shorter = self._choose(stmt, self._new(stmt, Compare, op="<", left=length(left), right=length(right)),
                               length(left), length(right))
        loop = self._new(stmt, ForStmt, var=at, mutable=False, label=stmt.label, iterable=self._new(
            stmt, RangeExpr, start=self._number(stmt, 0), end=shorter), body=(
                item(stmt.var, left), item(stmt.second, right), *stmt.body))
        return self._scope(stmt, (*lets, loop))

    def _changing_loop(self, stmt, scopes):
        """`for mut x in v`: x is another name for v[i]; for a map, `for (k, mut x) in m`."""
        it = stmt.iterable
        if isinstance(it, Call) and it.name == "__cut" and is_place(it.args[0]):
            part, let = self._bind(stmt, "part", it, mutable=True)
            return self._scope(stmt, (let, replace(stmt, iterable=self._var(stmt, part), node_id=self._new(stmt, Lit, value=0).node_id)))
        if not is_place(it):
            self.error(ErrorCode.E202_NOT_A_PLACE, "'for mut' changes the elements of a variable", it,
                       suggested_fix="bind the list to a variable first: 'var items = ...'")
        typ = self.check_expr(it, scopes)
        by_key = is_map(typ) and stmt.second is not None
        if not by_key and not list_elem(typ):
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"{typ} has no elements to change with 'for mut'", it)
        if not slice_elem(typ):
            self._mutable_receiver_prefix(self._new(it, MethodCall, obj=it, name="", args=()), scopes, "'for mut'")
        lets, first = [], ()
        it = self._fixed(it, lets, stmt.body)
        name = stmt.second or stmt.var
        at = stmt.var if stmt.second else self._hidden(stmt, "at")
        if by_key:
            steps = self._again(it)
            at, first = self._walked(stmt, at, typ)
        else:
            steps = self._new(stmt, RangeExpr, start=self._number(stmt, 0), end=self._new(stmt, Field, obj=self._again(it), name="len"))
        item = self._new(stmt, Index, obj=it, index=self._var(stmt, at))
        loop = self._new(stmt, ForStmt, var=at, mutable=by_key, iterable=steps, label=stmt.label,
                         body=(*first, *self._again(stmt.body, {name: item})))
        return self._scope(stmt, (*lets, self._walk_of(loop) if by_key else loop))

    def _apart(self, at, low, high, typ):
        """high - low for low <= high, as a number without a sign: it always fits there."""
        way = self._new(at, Binary, op="-%", left=high, right=low)
        return self._new(at, Cast, expr=way, type="u" + typ[1:]) if typ in SIGNED_INTS else way

    def _stepped(self, stmt, it: MethodCall, scopes):
        rng = it.obj
        if len(it.args) != (it.name == "step_by"):
            self.error(ErrorCode.E206_BAD_OPERAND, f"wrong number of arguments for '.{it.name}()' of a range", it,
                       suggested_fix="use '(a..b).rev()' or '(a..b).step_by(n)'")
        low_type = self.check_range(rng, scopes)
        low, let_low = self._bind(stmt, "low", rng.start, typ=low_type)
        high, let_high = self._bind(stmt, "high", rng.end, typ=low_type)
        k = self._hidden(stmt, "k")

        def v(name):
            return self._var(stmt, name)

        def op(sign, left, right):
            return self._new(stmt, Binary, op=sign, left=left, right=right)
        lets, one = [let_low, let_high], self._number(stmt, 1)
        if it.name == "rev":  # wrapping: a step in between may not fit the type, the result does
            steps = self._new(stmt, RangeExpr, start=v(low), end=v(high), inclusive=rng.inclusive)
            back = op("-%", v(k), v(low))
            value = op("-%", v(high), back if rng.inclusive else op("+%", back, one))
        else:
            by, let_by = self._bind(stmt, "by", it.args[0], typ=low_type)
            lets += [let_by, self._when(stmt, self._new(stmt, Compare, op="<=", left=v(by), right=self._number(stmt, 0)),
                                        self._new(stmt, ExprStmt, expr=self._new(stmt, Call, name="panic", args=(
                                            self._new(stmt, Lit, value="step_by needs a step above 0"),))))]
            way, wide = self._apart(stmt, v(low), v(high), low_type), low_type in SIGNED_INTS
            step = self._new(stmt, Cast, expr=v(by), type="u" + low_type[1:]) if wide else v(by)
            last = op("/", way if rng.inclusive else op("-", way, one), step)  # the number of the last step
            steps = self._new(stmt, RangeExpr, start=self._number(stmt, 0), end=last, inclusive=True)
            value = op("+%", v(low), self._new(stmt, Cast, expr=op("*", v(k), step), type=low_type)) if wide else op("+", v(low), op("*", v(k), step))
        item = self._new(stmt, LetStmt, name=stmt.var, mutable=False, type_ann=None, value=value)
        loop = self._new(stmt, ForStmt, var=k, mutable=False, iterable=steps, body=(item, *stmt.body), label=stmt.label)
        some = self._new(stmt, Compare, op="<=" if rng.inclusive else "<", left=v(low), right=v(high))
        return self._scope(stmt, (*lets, self._when(stmt, some, loop)))

    # ---- lists and closures ----
    def _list_loop(self, e, name, args, elem, scopes):
        """map, filter and the like, written out as a loop."""
        wanted = 2 if name == "fold" else 1
        if len(args) != wanted:
            self.error(ErrorCode.E210_BAD_CALL, f".{name}() expects {wanted} argument(s), got {len(args)}", e)
        closure = self._closure_of(args[-1], scopes, 2 if name in ("fold", "sort_by") else 1)
        if name in ("sort_by", "sort_by_key"):
            return self._sorted_by(e, closure, elem, name == "sort_by_key", scopes)
        (source, stages, _), lets = self._stages(e.obj, scopes), []
        if name == "map" and not any(kind == "filter" for kind, _ in stages):
            source, room = self._with_room(e, source, self.check_range(source, scopes) if isinstance(source, RangeExpr) else None, lets)
        else:
            room = None
        item = self._hidden(e, "item")
        here = self._var(e, item)

        def owned():
            return self._new(e, MethodCall, obj=self._var(e, item), name="clone", args=())
        out = self._hidden(e, "out")

        def result():
            return self._var(e, out)

        def assign(value):
            return self._new(e, AssignStmt, target=result(), value=value)

        def lit(value):
            return self._new(e, Lit, value=value)

        def start(value, annotation=None):
            return self._new(e, LetStmt, name=out, mutable=True, type_ann=annotation, value=value)

        def option(inner):
            annotation = made("Option", inner)
            self._ensure_type(annotation, e)
            return start(self._var(e, "None"), KNOWN + annotation)

        def some(value):
            return assign(self._new(e, Call, name="Some", args=(value,)))
        leave = self._new(e, BreakStmt)
        if name == "fold":
            return self._block(e, (start(args[0]), self._through(e, item, source, stages, assign(self._body(closure, result(), here)))), result())
        body = self._body(closure, here)
        if name == "map":
            first = start(self._new(e, Call, name="Vec::with_capacity" if room else "Vec::new", args=(room,) if room else ()))
            step = self._do(e, result(), "push", body)
        elif name == "filter":
            first = start(self._empty(e, made("Vec", elem)) if elem else self._new(e, Call, name="Vec::new", args=()))
            step = self._when(e, body, self._do(e, result(), "push", owned()))
        elif name in ("any", "all"):
            test = body if name == "any" else self._new(e, Unary, op="not", operand=body)
            first, step = start(lit(name == "all")), self._when(e, test, assign(lit(name == "any")), leave)
        elif name == "find":
            first, step = option(elem), self._when(e, body, some(owned()), leave)
        else:
            one = self._new(e, CompoundAssignStmt, target=None, op="+", value=self._number(e, 1))
            if name == "count":
                first = start(self._number(e, 0, "usize"))
                step = self._when(e, body, replace(one, target=result()))
            else:
                at, let = self._bind(e, "at", self._number(e, 0, "usize"), mutable=True)
                lets, first = [let], option("usize")
                loop = self._through(e, item, source, stages, self._when(e, body, some(self._var(e, at)), leave),
                                     replace(one, target=self._var(e, at)))
                return self._block(e, (*lets, first, loop), result())
        return self._block(e, (*lets, first, self._through(e, item, source, stages, step)), result())

    def _stages(self, source, scopes):
        """(`v`, [(filter, f), (map, g)], what `v` holds) of `v.filter(f).map(g)`: one loop takes each item through all of them, and
        no list is made in between. (source, [], None) for anything else."""
        whole, stages = source, []
        while isinstance(source, MethodCall) and source.name in ("map", "filter") and len(source.args) == 1:
            stages.insert(0, (source.name, source.args[0]))
            source = source.obj
        elem = (self.check_range(source, scopes) if isinstance(source, RangeExpr) else list_elem(self.check_expr(source, scopes))) if stages else None
        if elem in (None, "?"):
            return whole, [], None
        return source, [(kind, self._closure_of(f, scopes, 1)) for kind, f in stages], elem

    def _through(self, e, item, source, stages, *body):
        """`body` for each item of `source` that comes through the stages, by the name `item`."""
        names = [self._hidden(e, "item") for kind, _ in stages if kind == "map"] + [item]
        first = names[0]
        for kind, closure in reversed(stages):
            if kind == "map":
                value = self._body(closure, self._var(e, names[-2]))
                body = self._new(e, LetStmt, name=names.pop(), mutable=False, type_ann=None, value=value), *body
            else:
                body = self._when(e, self._body(closure, self._var(e, names[-1])), *body),
        return self._loop_over(e, first, source, *body)

    def _summed(self, e, source, stages):
        """`v.map(f).sum()`, without the list."""
        item, total = self._hidden(e, "item"), self._hidden(e, "total")
        first = self._new(e, LetStmt, name=total, mutable=True, type_ann=None, value=self._new(e, Call, name="__zero", args=()))
        add = self._new(e, CompoundAssignStmt, target=self._var(e, total), op="+", value=self._var(e, item))
        return self._block(e, (first, self._through(e, item, source, stages, add)), self._var(e, total))

    def _with_room(self, e, over, elem, lets):
        """(what a `map` goes over, how many there are); a list or a range that has no name gets one in `lets`."""
        if not isinstance(over, RangeExpr):
            source = self._named(over, lets)
            return source, self._new(e, Field, obj=self._again(source), name="len")
        (low, let_low), (high, let_high) = (self._bind(e, k, x, typ=elem) for k, x in (("low", over.start), ("high", over.end)))
        lets += [let_low, let_high]
        low, high = self._var(e, low), self._var(e, high)
        count = self._new(e, Cast, expr=self._apart(e, low, high, elem), type="usize")
        some = self._choose(e, self._new(e, Compare, op="<", left=self._again(low), right=self._again(high)), count, self._number(e, 0))
        # A long range may be left early: only the first million gets its room at once.
        room = self._new(e, MethodCall, obj=some, name="min", args=(self._number(e, 1_000_000),))
        return replace(over, start=self._again(low), end=self._again(high), node_id=self._var(e, "").node_id), room

    def _sorted_by(self, e, closure, elem, by_key, scopes):
        """sort_by with an order given as -1/0/1, as any number, as `a < b`, or by a key.

        A key is computed once for each item, and items with equal keys stay in their order. Only numbers that are their own keys are
        sorted as what they are: equal ones look the same."""
        if by_key and elem in NUM_TYPES and isinstance(closure.body, Var) and closure.body.name in closure.params:
            return self._new(e, MethodCall, obj=e.obj, name="sort", args=())
        if by_key:
            lets = []
            items = self._fixed(e.obj, lets, e.args)
            order, let = self._bind(e, "order", mutable=True, value=self._std(e, "order_of", self._new(e, MethodCall, obj=self._again(items), name="map", args=e.args)))
            put = self._new(e, ExprStmt, expr=self._std(e, "put_in_order", *(self._new(e, InOutArg, expr=x) for x in (items, self._var(e, order)))))
            return self._on_bool(e, self._new(e, Lit, value=True), (*lets, let, put), ())
        first = self._body(closure, *(self._var(e, n) for n in closure.params))
        sorting = self._new(e, ClosureExpr, params=closure.params, body=first)

        with self._no_exit("a sort_by closure"), self._closure_scope(sorting, (elem, elem), scopes):  # the same names when `sorting` itself is checked: `first` is known then
            typ = self.check_expr(first, scopes)
        if typ == "bool":
            order = self._choose(e, first, self._number(e, -1), self._number(e, 0))
        elif typ in NUM_TYPES - {"i32"}:
            order = self._choose(e, self._new(e, Compare, op="<", left=first, right=self._number(e, 0)), self._number(e, -1), self._number(e, 0))
        else:
            order = first
        sorting = replace(sorting, body=order)
        return self._new(e, Call, name="__sort_by", args=(self._new(e, InOutArg, expr=e.obj), sorting))
