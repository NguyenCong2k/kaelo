"""Short spellings, rewritten into the core language while types are checked.

`check_expr` infers a type and, when the context wants another one, looks for a conversion
that cannot change the value: a wider number, a view of an owner, text made from a literal.
The conversion becomes an ordinary AST node, so the ownership pass, the interpreter and the
code generator only ever see core Kaelo. Everything else is still a type error, with a fix.

A variable that starts empty (`var v = []`, `var best = None`) has no full type yet. The first line
that says it settles it: whatever has looked at the variable since is checked again, and nothing else.
"""
from __future__ import annotations


from core.layout import FLOAT_TYPES, INT_TYPES, NUM_TYPES, SIGNED_INTS
from core.tree import (
    Binary, BoolOp, Call, Cast, Compare, EnumDecl, EnumInit, ExprStmt, Field, FieldInit, IfExpr, IfStmt, InOutArg, Index, LetStmt, Lit,
    Match, MatchArm, MatchPattern, MethodCall, Node, PatternBind, StructLit, TupleIndex, TupleLit, Unary, Var, render, walk, replace,
)
from core.diagnostics import ErrorCode
from core.templates import KNOWN, known
from core.types import args_of, element, is_a, is_ptr, list_elem, made, own_elem, slice_elem, split_tuple_types, type_node, vec_elem
from syntax.types import shown
from sema.names.namespace import BOX
from sema.forms.rewrite import TEXT, has_call, is_place
from sema.common import NEVER, int_bits, int_range, is_borrow_type, widens

WORDS = ("i64", "isize", "usize")  # converted into each other, with a check that the value fits
UNKNOWN = {"Vec[?]": "list", "HashMap[?,?]": "map", "HashSet[?]": "set"}  # containers without an element yet
MAX_ROUNDS = 500  # how often a whole function is checked again
MAX_REPEATS = 200_000  # expressions looked at again, per function
FIRST_NODE_ID = 200_000_000  # the parser counts from 1, the checker from here


class _Again(Exception):
    """The type of a variable is known now. The innermost expression or statement that began before anybody looked at the
    variable settles it and goes on from there; if there is none, the function is checked again."""

    def __init__(self, decl, want, since):
        self.decl, self.want, self.since = decl, want, since

    def may_start(self, start) -> bool:
        """Had nobody looked at the variable before this place?"""
        (reads, _depth, _count), *_ = start
        return self.since >= reads


def divides(e) -> bool:
    """Is a whole-number division part of this arithmetic? Its remainder is already lost."""
    return isinstance(e, Binary) and (e.op == "/" or divides(e.left) or divides(e.right)) \
        or isinstance(e, Unary) and divides(e.operand)


def contains(tree, node) -> bool:
    wanted = node.node_id
    for x in walk(tree):
        if x.node_id == wanted:
            return True
    return False


def common_type(a, b) -> str | None:
    """The one type that holds values of both types, or None."""
    parts = split_tuple_types(a), split_tuple_types(b)
    if a == b or b == "?":
        return a
    if a == "?":
        return b
    if {a, b} == {"Str", "String"}:
        return "String"
    for view, own in ((a, b), (b, a)):
        if slice_elem(view) and slice_elem(view) == vec_elem(own):
            return own
    if a in NUM_TYPES and b in NUM_TYPES:
        return "f64" if {a, b} & {"f32", "f64"} else "i64" if all(widens(t, "i64") or t in WORDS for t in (a, b)) \
            else a if widens(b, a) else b if widens(a, b) else None
    if all(parts) and len(parts[0]) == len(parts[1]):
        each = [common_type(x, y) for x, y in zip(*parts)]
        return None if None in each else f"({', '.join(each)})"
    return None


class _Frame:
    """The expression being checked and, for a call, the temporaries its borrowed arguments need."""

    def __init__(self, call):
        self.args = call.args if isinstance(call, (Call, MethodCall)) else ()
        self.lets: list[LetStmt] = []
        self.swaps: dict[int, Node] = {}  # argument id -> what the call receives instead


class _AdaptMixin:
    # ---- checking with conversions ----
    def _uses_hint(self, e) -> bool:
        """Can the wanted type change how `e` itself is typed?"""
        if isinstance(e, Call):
            return "::" in e.name or e.name in ("__list", "__repeat", "__map", "__try", "__json_in", "__zero", "Some", "Ok", "Err") \
                or e.name[:2] != "__" and not self._is_function(e.name)
        if isinstance(e, StructLit):  # one without type parameters is what its name says
            return not self.ns.is_plain_struct(self.current_module, e.name)
        return e.name == "__or" if isinstance(e, MethodCall) else not isinstance(e, (Field, Index, Compare, BoolOp, Cast, TupleIndex))

    def _hint(self, e, want):
        """What `e` itself should be where `want` is wanted: a plain value for something optional, or that may fail, or that is in a box."""
        while is_a(want, "Option", "Result") and self._is_plain(e, want):
            want = args_of(want)[0]
        return self._box_of(want) or want

    @staticmethod
    def _is_plain(e, want) -> bool:
        if isinstance(e, (Var, Call)):
            last = e.name.rpartition("::")[2]
            return is_a(want, "Result") if e.name == "None" else e.name in ("__list", "__map", "__repeat", "__fmt") or \
                last[:1].isupper() and last not in ("Some", "Ok", "Err")
        return isinstance(e, (Lit, TupleLit, StructLit, Binary, Unary)) or isinstance(e, EnumInit) and not is_a(e.enum_name, "Option", "Result")

    def check_expr(self, e, scopes, expected=None, in_old=False, exact=False, operand=False) -> str:
        """The type of `e`. Unless `exact`, `e` is converted to `expected` where that is safe.

        For an `operand`, `expected` is only a guess: the other operand decides too, so a
        conversion that can fail or lose something is left to `_unify`.
        """
        typ = self._typed(e, scopes, self._hint(e, expected) if self._uses_hint(e) else None, in_old)
        if expected is None or typ == expected:
            return typ
        exact = exact or operand and typ in INT_TYPES and (expected in FLOAT_TYPES or typ in WORDS and expected in WORDS)
        if exact:
            self._learn(e, expected)
            return typ
        return self._fit(e, typ, expected, scopes, in_old)

    def _typed(self, e, scopes, hint, in_old) -> str:
        """`_infer`, remembered: a rewritten expression is looked at more than once."""
        key, nid = (hint, in_old), e.node_id
        self._forget_users(nid)  # they used `e` in its previous state
        if self.now.active:
            self.now.users.setdefault(nid, set()).add(self.now.active[-1])
        known = self.now.known.get(nid)
        if known and self._means_others(e, scopes):
            known = None
        if known and (known[0] == key or known[0] == (None, in_old) and known[1] == hint):  # what it is by itself is wanted
            _key, typ, rewrites, alias = known
        else:
            self._count_repeat(e)
            start = self._here(scopes)
            while True:
                self.now.rewrites.pop(nid, None)
                self.now.swaps.pop(nid, None)
                frame = _Frame(e)
                self.now.active.append(nid)
                self.now.frames.append(frame)
                try:
                    typ = self._infer(e, scopes, hint, in_old)
                    break
                except _Again as told:
                    again = told
                finally:
                    self.now.frames.pop()
                    self.now.active.pop()
                self._settle(again, start, scopes)
            if "?" in typ:
                self.now.vague.append(nid)
            if frame.lets:
                typ = self._bind_temporaries(e, frame, typ)
            rewrites, alias = tuple(self.now.rewrites.get(nid, ())), self.tf.expr_alias.get(nid)
            self.now.known[nid] = key, typ, rewrites, alias
        if rewrites:
            self.now.rewrites[nid] = list(rewrites)
        else:
            self.now.rewrites.pop(nid, None)
        if alias is None:
            self.tf.expr_alias.pop(nid, None)
        else:
            self.tf.expr_alias[nid] = alias
        return self._store(e, typ)

    def _means_others(self, e, scopes) -> bool:
        """Whether a name in `e` stands for another variable than when `e` was looked at last: what is around `e` was made anew."""
        def other(x):
            nonlocal found
            if isinstance(x, Var) and not found and (was := self.tf.resolved.get(x.node_id)) is not None:
                now = scopes.known_as(x.name)
                found = now is not None and now.decl_id != was
        found = False
        self._outer(e, other)
        return found

    def _forget_users(self, *nodes):
        """What was found out with these expressions as they were does not hold any more."""
        todo = list(nodes)
        while todo:
            for user in self.now.users.get(todo.pop(), ()):
                if self.now.known.pop(user, None):
                    todo.append(user)

    def _count_repeat(self, e):
        self.now.repeats += e.node_id in self.tf.expr_types
        if self.now.repeats > MAX_REPEATS:
            self.error(ErrorCode.E104_INVALID_SYNTAX, "this expression is nested too deeply", e,
                       suggested_fix="bind its parts to variables with 'let'")

    def _fit(self, e, typ, want, scopes, in_old=False) -> str:
        self._learn(e, want)
        if typ == "u8" and want in TEXT and self._is_char(e, scopes):
            return self._fit_char(e, want, scopes, in_old)
        if typ in NUM_TYPES and want in NUM_TYPES:
            const = self.tf.builtin_calls.get(e.node_id, {})
            constant = const.get("kind") == "constant" and want in INT_TYPES and typ in INT_TYPES
            if constant and int_range(want)[0] <= const["value"] <= int_range(want)[1]:
                return self._cast(e, want)
            if widens(typ, want):
                return self._cast(e, want)
            if typ in WORDS and want in WORDS and not constant:
                return self._cast(e, want, checked=True)
            if typ in INT_TYPES and want in FLOAT_TYPES and not divides(e):
                return self._cast(e, want)
        elif is_ptr(typ) and (want == "RawPtr" or typ != "RawPtr" and want == made("CPtr", *args_of(typ))):  # as in C
            return self._cast(e, want)
        elif (inner := self._box_of(want)) and (typ == inner or self._variant_for(typ, inner)) or self._box_of(typ) == want:
            if inner:
                held = self._new(e, Call, name="__box", args=(e,))
                self.now.boxed[held.node_id] = inner
                new = self._new(e, StructLit, name=KNOWN + want, fields=(
                    self._new(e, FieldInit, name="__held", value=held),))
            else:
                new = self._unboxed(e)
            return self._replace(e, new, scopes, in_old, want)
        elif is_a(typ, "Slice", "Array") and list_elem(typ) == vec_elem(want) and self.can_clone(list_elem(typ)):
            return self._replace(e, self._new(e, MethodCall, obj=e, name="to_vec", args=()), scopes, in_old, want)
        elif split_tuple_types(typ) and split_tuple_types(want) and common_type(typ, want) == want:
            lets = []
            if isinstance(e, TupleLit):
                new = self._again(e)
            else:
                whole = self._named(e, lets)
                new = self._new(e, TupleLit, items=tuple(
                    self._new(e, TupleIndex, obj=self._again(whole), index=i) for i in range(len(split_tuple_types(want)))))
            return self._replace(e, self._block(e, tuple(lets), new) if lets else new, scopes, in_old, want)
        elif self._variant_for(typ, want):
            variant = f"{KNOWN}{want}::{self._variant_for(typ, want)}"
            return self._replace(e, self._new(e, Call, name=variant, args=(e,)), scopes, in_old, want)
        elif isinstance(e, MethodCall) and e.name == "collect" and vec_elem(typ) and (
                want == "String" or is_a(want, "HashSet", "HashMap")):
            name = "to_text" if want == "String" else "to_set" if is_a(want, "HashSet") else "to_map"
            return self._replace(e, self._new(e, MethodCall, obj=e.obj, name=name, args=()), scopes, in_old, want)
        elif (typ, want) == ("Str", "String"):
            return self._replace(e, self._new(e, Call, name="String::from_str", args=(e,)), scopes)
        elif (typ, want) == ("String", "Str") or own_elem(typ) and slice_elem(want) == own_elem(typ):
            view = "as_str" if want == "Str" else "as_slice"
            if is_place(e):
                return self._replace(e, self._new(e, MethodCall, obj=e, name=view, args=()), scopes, in_old)
            owner = self._name_temporary(e, typ, scopes)
            if owner is not None:
                borrowed = self._new(e, MethodCall, obj=owner, name=view, args=())
                self.now.frames[-1].swaps[e.node_id] = borrowed
                return self.check_expr(borrowed, scopes)
        inner = element(want, "Option", "Result")
        if inner and typ != "void" and (typ == inner or type_node(typ).head != type_node(want).head):
            asked = self._may_fail(e, scopes) if is_a(want, "Option") else None
            if asked is not None:
                return self._replace(e, asked, scopes, in_old, want)
            if typ == inner or self._fit(e, typ, inner, scopes, in_old) == inner:
                return self._wrap(e, want)
        elif type_node(typ).head == type_node(want).head and args_of(typ)[1:] == args_of(want)[1:]:
            a, b = (*args_of(typ), None)[0], (*args_of(want), None)[0]
            if is_a(typ, "Option", "Result", "Vec") and (self._variant_for(a, b) or is_a(typ, "Option") and (self._box_of(a) == b or self._box_of(b) == a)):
                return self._replace(e, self._each_as(e, typ, want), scopes, in_old, want)
            self.ns.needs_value(a, b)
        self.ns.needs_value(typ, want)
        self._fix = (typ, want, self._conversion(e, typ, want))
        return typ

    def _each_as(self, e, typ, want):
        """`e` as a `want` that holds the same in another form: a struct as a value of its interface, or in a Box."""
        name = self._hidden(e, "held")
        if vec_elem(typ):
            out = self._hidden(e, "out")
            return self._block(e, (
                self._new(e, LetStmt, name=out, mutable=True, type_ann=KNOWN + want, value=self._empty(e, want)),
                self._loop_over(e, name, e, self._do(e, self._var(e, out), "push", self._var(e, name)))), self._var(e, out))

        def arm(variant, held):
            return self._new(e, MatchArm, body_kind="expr", body=self._new(e, Call, name=f"{known(want)}::{variant}", args=held) if held else self._var(e, variant),
                             pattern=self._new(e, MatchPattern, enum_name=None, variant=variant, bindings=tuple(self._new(e, PatternBind, name=x.name) for x in held)))
        return self._new(e, Match, scrutinee=e, arms=tuple(arm(v, (self._var(e, name),) if payload else ()) for v, payload in self.enums[want]))

    def _variant_for(self, typ, want) -> str | None:
        """`enum Shape { Circle(Circle) }`: the variant that is made for a struct of its own name."""
        symbol = self.ns.type_symbols.get(typ)
        return next((v for v, payload in self.enums.get(want, ()) if len(payload) == 1 and typ in (payload[0], self._box_of(payload[0])) and symbol and v in (symbol.raw, f"{symbol.raw}_{typ}")), None)

    def _optional(self, held, node) -> str:
        """Option of a canonical type; of one that contains itself it holds a Box."""
        if self.ns.contains_itself(held):
            held = self._instance("$std", BOX, [held], node)
        return self._ensure_type(made("Option", held), node)

    def _box_of(self, typ) -> str | None:
        """The type of the value in a Box."""
        fields = self.structs.get(typ, ())
        return vec_elem(fields[0][1]) if len(fields) == 1 and fields[0][0] == "__held" else None

    def _unboxed(self, e):
        return self._new(e, Index, obj=self._new(e, Field, obj=e, name="__held"), index=self._number(e, 0, "usize"))

    def _fit_char(self, e, want, scopes, in_old) -> str:
        text = self._char_text(e)
        typ = self._replace(e, text, scopes, in_old)
        return typ if typ == want else self._fit(text, typ, want, scopes, in_old)

    def _wrap(self, e, want) -> str:
        """A plain value where something optional, or that may fail, is wanted."""
        variant, payload = self.enums[self._ensure_type(want, e)][0]
        some = self._new(e, Call, name=f"{known(want)}::{variant}", args=(e,))
        self.tf.enum_inits[some.node_id] = {"enum": want, "variant": variant, "variant_index": 0, "payload": payload}
        return self._record(e, some, want)

    def _conversion(self, e, typ, want) -> str | None:
        """What to write to turn `e` into a `want`, when that is a decision for the author."""
        text = render(e)
        if typ in self.structs and self.structs.get(want) and set(self.structs[want]) <= set(self.structs[typ]):
            return (f"'extends' only copies fields and functions, {typ} and {want} stay two types: "
                    f"write an 'interface' with the shared functions, name it behind both types, and use it as the type")
        if typ in INT_TYPES and want in FLOAT_TYPES:
            return "this divides whole numbers and drops the remainder; write 'a as float / b' to keep it"
        wraps = any(isinstance(x, Binary) and x.op in ("+%", "-%", "*%", "<<") for x in walk(e))
        if (wraps or list_elem(typ)) and (fix := self._where_it_starts(e, want)):
            return fix
        if typ in NUM_TYPES and want in NUM_TYPES:
            other = self._where_it_starts(e, want) if isinstance(e, Var) and self.now.mutable.get(self.tf.resolved.get(e.node_id)) else None
            return f"write '{f'({text})' if isinstance(e, (Binary, Unary)) else text} as {want}'" + (f", or {other}" if other else "")
        if (typ, want) == ("String", "Str"):
            return "bind the text to a variable first: 'let text = ...'"
        if want == "String" and typ in NUM_TYPES | {"bool"}:
            return 'write f"{' + text + '}"'
        if want == made("Option", typ):
            return f"write '{text}'"
        if typ == made("Option", want):
            return f"write '{text} ?? other', or '{text}?' to pass on that there is none"
        if slice_elem(typ) and slice_elem(typ) == vec_elem(want):
            return f"write '{text}.to_vec()' for a copy, or let the parameter be 'Slice[{slice_elem(typ)}]'"
        if is_a(want, "Array") and list_elem(typ):
            return f"a list can have any length: make 'var items: {shown(want)} = [value; {args_of(want)[1]}]' and fill it, as with 'items.copy_from_slice({text})'"
        if own_elem(typ) and slice_elem(want) == own_elem(typ):
            return "bind the list to a variable first: 'let items = ...'"
        return None

    def _unify(self, left, lt, right, rt, scopes, compare=False) -> tuple[str, str]:
        """Bring two operands to one type; `compare` may also widen both to i128."""
        if "?" in (lt, rt):
            self._learn(left, rt)
            self._learn(right, lt)
        if lt == rt or lt not in NUM_TYPES or rt not in NUM_TYPES:
            return lt, rt
        for e, src, dst in ((left, lt, rt), (right, rt, lt)):
            const = self.tf.builtin_calls.get(e.node_id, {}).get("kind") == "constant"
            if (widens(src, dst) or const) and self._fit(e, src, dst, scopes) == dst:
                return dst, dst
        if lt in INT_TYPES and rt in INT_TYPES and not compare and all(widens(t, "i64") or t in WORDS for t in (lt, rt)):
            return self._fit(left, lt, "i64", scopes), self._fit(right, rt, "i64", scopes)
        if compare and widens(lt, "i128") and widens(rt, "i128"):
            return self._cast(left, "i128"), self._cast(right, "i128")
        to_float = lt not in INT_TYPES or rt not in INT_TYPES
        if to_float:
            e, src, dst = (left, lt, rt) if lt in INT_TYPES else (right, rt, lt)
            if src in INT_TYPES and self._fit(e, src, dst, scopes) == dst:
                return dst, dst
        narrow = (left, lt, rt) if (lt in INT_TYPES if to_float else lt not in SIGNED_INTS) else (right, rt, lt)
        self._fix = (lt, rt, self._conversion(*narrow))
        return lt, rt

    def _check_index_value(self, e, scopes, in_old=False) -> str:
        """A position may be any integer: one that is negative or too large fails the bounds check."""
        if isinstance(e, Unary) and e.op == "-" and self._is_int_lit(e.operand):
            self.error(ErrorCode.E208_INDEX_NOT_USIZE, "positions count from 0 and cannot be negative", e,
                       suggested_fix=f"count from the end with 'v[v.len - {e.operand.value}]'")
        typ = self.check_expr(e, scopes, expected="usize", in_old=in_old, exact=True)
        if typ != "usize" and typ in INT_TYPES and int_bits(typ) <= 64:
            return self._cast(e, "usize")
        return typ

    # ---- variables that start without a type ----
    @staticmethod
    def _open_kind(typ) -> str | None:
        """What a new variable is of which not all of the type is known yet."""
        return UNKNOWN.get(typ) or ("generic" if typ and "?" in typ else None)

    def _plain_numbers(self, e) -> bool:
        """Numbers of which nobody has said a type: they are `int`."""
        if isinstance(e, Call) and e.name in ("__list", "__repeat"):
            return bool(e.args) and all(map(self._plain_numbers, e.args[:1] if e.name == "__repeat" else e.args))
        number = e.operand if isinstance(e, Unary) and e.op == "-" else e
        return self._is_int_lit(number) and not number.suffix

    def _learn(self, e, want):
        """`e` is of the type `want`, says this place. If it is a variable of which that was not known, go back to where it matters.

        A type that is known never changes: what a line means does not depend on the lines below it.
        """
        decl = self.tf.resolved.get(e.node_id) if isinstance(e, Var) else None
        var = self.now.open.get(decl)
        if var is None or decl in self.told:
            return
        if list_elem(want) and not is_a(want, "Array"):  # whoever takes a view of a list takes the list
            want = made("Vec", list_elem(want))
        fits = {"list": vec_elem(want), "map": is_a(want, "HashMap"), "set": is_a(want, "HashSet"), "generic": True}
        if not fits.get(var.kind):
            return
        if self.tf.decl_types.get(decl) == "Option[?]" and not is_a(want, "Option"):
            want = self._ensure_type(made("Option", "String" if want == "Str" else want), e)
        if self.rounds >= MAX_ROUNDS:
            self.error(ErrorCode.E204_TYPE_MISMATCH, "the types here depend on each other in a circle", e,
                       suggested_fix="give the variables a type, such as 'var v: [int] = []'")
        raise _Again(decl, want, NEVER if is_borrow_type(want) else var.info.read)

    def _here(self, scopes):
        """A place that `_settle` can go back to."""
        return scopes.here(), len(self.diagnostics), self.now.unsure

    def _settle(self, told, start, scopes):
        """Give the variable its type and go on from `start`, if nobody had looked at the variable before that."""
        here, reported, unsure = start
        if not told.may_start(start):
            raise told
        scopes.back_to(here)
        del self.diagnostics[reported:]
        self.now.unsure = unsure
        var = self.now.open.pop(told.decl)
        self.told[told.decl] = told.want
        for node in self.now.vague:
            self.now.known.pop(node, None)
        self._forget_users(*self.now.vague)
        self.now.vague.clear()
        around = self.now.active, self.now.frames
        self.now.active, self.now.frames = [], []
        try:
            var.info.type = self.tf.decl_types[told.decl] = typ = self._type_of_let(var.let, var.names.as_now(), told.want)
        finally:
            self.now.active, self.now.frames = around
        if self._open_kind(typ):  # not all of it is known even now, and nobody will say more
            self.now.open[told.decl] = var

    def _where_it_starts(self, e, want) -> str | None:
        """What to write where a variable starts that was given plain numbers, for it to hold a `want`."""
        while isinstance(e, Index):
            e, want = e.obj, made("Vec", want)
        for x in walk(e):
            let = self.now.plain.get(self.tf.resolved.get(x.node_id)) if isinstance(x, Var) else None
            if let is None or (list_elem(want) is None) == isinstance(let.value, Call):
                continue
            want = want if is_a(want, "Array") or not list_elem(want) else made("Vec", list_elem(want))
            if want in INT_TYPES - SIGNED_INTS and isinstance(let.value, Unary):
                continue
            says = f" = {render(let.value)}.0" if want == "f64" else f": {shown(want)} = {render(let.value)}"
            return f"say it where '{let.name}' starts: '{'var' if let.mutable else 'let'} {let.name}{says}'"
        return None

    def _check_with_inference(self, entry):
        """check_function, repeated while what a later line says of an empty list, map or None is learned."""
        self.told = {}  # variable: the type that a later line gave it; it holds however often the variable's own line is looked at
        self._new_ids = {}
        self.rounds = 0
        reported = len(self.diagnostics)
        while True:
            self._new_count = {}
            try:
                return self.check_function(entry)
            except _Again as told:
                self.told[told.decl] = told.want
                self.rounds += 1
                del self.diagnostics[reported:]

    # ---- rewriting ----
    def _new(self, at, cls, **fields):
        """A node with an id that is the same each time the function is checked."""
        count = self._new_count[at.node_id] = self._new_count.get(at.node_id, 0) + 1
        return cls(span=at.span, node_id=self._made_id(at.node_id, count), **fields)

    def _made_id(self, *key) -> int:
        """The id of something that the parser did not write; the same one for the same key while a function is checked."""
        if key not in self._new_ids:
            self._next_node += 1
            self._new_ids[key] = self._next_node
        return self._new_ids[key]

    def _record(self, e, new, typ) -> str:
        """`new` takes the place of `e`; when it contains `e`, that keeps its own type."""
        self.now.rewrites.setdefault(e.node_id, []).append(new)
        if not contains(new, e):
            self._store(e, typ)
        return self._store(new, typ)

    def _cast(self, e, typ, checked=False) -> str:
        return self._record(e, self._new(e, Cast, expr=e, type=typ, checked=checked), typ)

    def _replace(self, e, new, scopes, in_old=False, expected=None) -> str:
        typ = self.check_expr(new, scopes, expected=expected, in_old=in_old, exact=True)
        alias = self.tf.expr_alias.get(new.node_id)
        if alias is not None:
            self.tf.expr_alias[e.node_id] = alias
        return self._record(e, new, typ)

    def _final(self, e):
        """What `e` is after rewriting, for code that looks at its shape."""
        while self.now.rewrites.get(e.node_id):
            e = self.now.rewrites[e.node_id][-1]
        return e

    def _rewritten(self, node):
        """`node` with every recorded replacement in place."""
        def build(x, done):
            if isinstance(x, tuple):
                out = tuple(build(y, done) for y in x)
                return x if all(a is b for a, b in zip(x, out)) else out
            if not isinstance(x, Node):
                return x
            if x.node_id in done:
                return done[x.node_id]
            steps = self.now.rewrites.get(x.node_id, ())
            first = max((k for k, new in enumerate(steps) if not contains(new, x)), default=None)
            if first is None:
                swaps = self.now.swaps.get(x.node_id, {})
                changed = {}
                for name in x.PARTS:
                    was = getattr(x, name)
                    old = tuple(swaps.get(a.node_id, a) for a in was) if swaps and name == "args" else swaps.get(name, was)
                    if isinstance(old, (Node, tuple)):
                        old = build(old, done)
                    if old is not was:
                        changed[name] = old
                out, first = replace(x, **changed) if changed else x, -1
            else:
                out = build(steps[first], done)
            for new in steps[first + 1:]:
                out = build(new, {**done, x.node_id: out})
            return out
        return build(node, {}) if self.now.rewrites else node

    # ---- temporaries ----
    def _name_temporary(self, e, typ, scopes):
        """Bind an argument that has no name, so that the call can borrow it."""
        frame = self.now.frames[-1] if self.now.frames else None
        if frame is None or not any(a is e for a in frame.args):
            return None
        before = frame.args[:next(i for i, a in enumerate(frame.args) if a is e)]
        for i, arg in enumerate(before):
            if arg.node_id not in frame.swaps and not isinstance(arg, InOutArg) and (has_call(arg) or self._read_late(arg, (*before[i + 1:], e))):
                frame.swaps[arg.node_id] = self._let(frame, arg, self._final_type(arg), scopes)
        return self._let(frame, e, typ, scopes)

    def _name_owner(self, e, typ, scopes):
        """The callee may only read this owner: a value made on the spot gets a name, so it is freed here unless the callee keeps it."""
        if not is_place(self._final(e)):
            owner = self._name_temporary(e, typ, scopes)
            if owner is not None:
                self.now.frames[-1].swaps[e.node_id] = owner

    def _on_named_receiver(self, e, scopes, in_old) -> str:
        """`make().total()` is `{ let value = make(); value.total() }`."""
        name = f"__self{self._new(e, Var, name='').node_id}"
        let = self._new(e, LetStmt, name=name, mutable=False, type_ann=None, value=e.obj)
        call = self._new(e, MethodCall, obj=self._new(e, Var, name=name), name=e.name, args=e.args)
        return self._replace(e, self._block(e, (let,), call), scopes, in_old)

    def _name_iterable(self, loop, typ, scopes):
        """A list made in the loop header lives in a variable around the loop."""
        if is_place(loop.iterable):
            return loop.iterable
        frame = _Frame(self._new(loop, Call, name="", args=()))
        here = self._let(frame, loop.iterable, typ, scopes)
        self._around_loop(loop, frame, here)
        return here

    def _around_loop(self, loop, frame, iterable):
        test = self._new(loop, Lit, value=True)
        self._store(test, "bool")
        self.now.swaps[loop.node_id] = {"iterable": iterable}
        self.now.rewrites[loop.node_id] = [self._new(loop, IfStmt, test=test, then_body=(*frame.lets, loop), else_body=None)]

    def _parts_of_text(self, loop, scopes) -> bool:
        """`for word in text.split(" ")` makes no list. The text and the separator are copied, unless nothing in the loop
        can change them: the parts look into them."""
        it = self._final(loop.iterable)
        if loop.mutable or self.tf.builtin_calls.get(it.node_id, {}).get("kind") != "lib_split":
            return False
        frame = _Frame(self._new(loop, Call, name="", args=()))

        def still(x):
            x = self._final(x)
            info = scopes.lookup(x.name) if isinstance(x, Var) else None
            if isinstance(x, Lit) or info and info.is_param and info.type == "Str":
                return x
            copy = self._new(x, MethodCall, obj=x, name="clone", args=()) if self._final_type(x) == "String" else self._new(
                x, Call, name="String::from_str", args=(x,))
            self.check_expr(copy, scopes)
            return self._let(frame, copy, "String", scopes)
        parts = self._new(it, MethodCall, obj=still(it.obj), name="split", args=(still(it.args[0]),))
        self.check_expr(parts, scopes)
        self._around_loop(loop, frame, parts)
        return True

    def _final_type(self, e) -> str:
        return self.tf.expr_types[self._final(e).node_id]

    def _let(self, frame, e, typ, scopes) -> Var:
        name = f"__tmp{self._next_node}"
        let = self._new(e, LetStmt, name=name, mutable=False, type_ann=None, value=e)
        self._define_local(let, typ, scopes)
        frame.lets.append(let)
        here = self._new(e, Var, name=name)
        self.check_expr(here, scopes)
        return here

    def _bind_temporaries(self, e, frame, typ) -> str:
        if is_borrow_type(typ):
            self.error(ErrorCode.E231_VIEW_RETURNED,
                       "the result points into a value that has no name and ends here", e,
                       suggested_fix="bind the argument to a variable first: 'let value = ...'")
        self.now.swaps[e.node_id] = frame.swaps
        return self._record(e, self._block(e, frame.lets, e), typ)

    def _block(self, at, stmts, tail) -> IfExpr:
        test = self._new(at, Lit, value=True)
        self._store(test, "bool")
        return self._new(at, IfExpr, test=test, then_stmts=tuple(stmts), then_expr=tail, else_stmts=(), else_expr=None)

    # ---- sugar: calls the parser emits, and text operators ----
    def _check_sugar(self, e, scopes, expected):
        expected = element(expected, "Option", "Result") or expected
        if is_a(expected, "Array") and e.name != "__fmt":
            return self._check_fixed(e, expected, scopes)
        if e.name == "__fmt":
            return self._replace(e, self._text(e, e.args, scopes), scopes)
        elem = list_elem(expected) or self._list_element(e, scopes)
        if elem == "?":
            return self._store(e, "Vec[?]")
        name = f"__list{self._new(e, Var, name='').node_id}"
        here = self._new(e, Var, name=name)
        if e.name == "__repeat":
            if len(e.args) != 2:
                self.error(ErrorCode.E104_INVALID_SYNTAX, "a repeated list is written [value; count]", e)
            count, steps = (), [("resize", (e.args[1], e.args[0]))]
        else:
            count = (self._new(e, Lit, value=len(e.args), suffix="usize"),) if e.args else ()
            steps = [("push", (item,)) for item in e.args]
        new = self._empty(e, made("Vec", elem), *count)
        stmts = [self._new(e, LetStmt, name=name, mutable=True, type_ann=None, value=new)]
        for op, args in steps:
            call = self._new(args[0], MethodCall, obj=self._new(e, Var, name=name), name=op, args=args)
            stmts.append(self._new(args[0], ExprStmt, expr=call))
        return self._replace(e, self._block(e, stmts, here), scopes)

    @staticmethod
    def _kept_type(typ) -> str:
        """The type that can be stored: text becomes a String of its own."""
        parts = split_tuple_types(typ)
        return "(" + ", ".join(map(_AdaptMixin._kept_type, parts)) + ")" if parts else "String" if typ == "Str" else typ

    def _is_none(self, x, scopes) -> bool:
        return isinstance(x, Var) and x.name == "None" and scopes.lookup("None") is None

    def _list_element(self, e, scopes) -> str:
        items = e.args[:1] if e.name == "__repeat" else e.args
        types = [self._kept_type(self.check_expr(x, scopes)) if not self._is_none(x, scopes) else "?" for x in items]
        if not types:
            return "?"
        known = [t for x, t in zip(items, types) if t != "?" and not self._is_numeric_lit(x)] or [t for t in types if t != "?"] or types
        best = known[0]
        for t in known:
            best = t if widens(best, t) or best == "i64" and t == "f64" and all(map(self._is_numeric_lit, items)) else best
        return self._optional(best, e) if "?" in types and "?" not in best and not is_a(best, "Option") else best

    def _text(self, at, parts, scopes) -> IfExpr:
        """`{ var s = String::new(); s.push_str(part); ...; s }`"""
        name = f"__text{self._new(at, Var, name='').node_id}"
        make = self._new(at, Call, name="String::new", args=())
        stmts = [self._new(at, LetStmt, name=name, mutable=True, type_ann=None, value=make)]
        stmts += self._pushes(at, parts, lambda: self._new(at, Var, name=name), scopes)
        return self._block(at, stmts, self._new(at, Var, name=name))

    def _pushes(self, at, parts, place, scopes) -> list:
        """What adds these parts of a text to the end of the one at `place()`, without a text of their own for numbers."""
        stmts = []
        for part in parts:
            text = part if isinstance(part, Lit) and isinstance(part.value, str) else self._shown(part, scopes)
            if isinstance(text, Call) and text.name == "chr" and self._final(text) is not text:  # no text of its own for one character
                into = self._new(at, InOutArg, expr=place())
                stmts.append(self._new(part, ExprStmt, expr=self._std(part, "push_code", into, *self._again(text.args))))
                continue
            number = isinstance(text, Call) and text.name.startswith("str::from_")
            stmts.append(self._do(part, place(), f"__push_{text.name[-3:]}" if number else "push_str", *(self._again(text.args) if number else (text,))))
        return stmts

    def _shown(self, e, scopes):
        """`e` as text."""
        typ = self.check_expr(e, scopes)
        if typ in TEXT:
            return e
        if typ == "bool":
            def word(w):
                return self._new(e, Lit, value=w)
            return self._new(e, IfExpr, test=e, then_stmts=(), then_expr=word("true"),
                             else_stmts=(), else_expr=word("false"))
        if typ == "u8" and self._is_char(e, scopes):
            return self._char_text(e)
        if typ in NUM_TYPES and typ not in ("i128", "u128"):
            kind = typ if typ in ("f32", "f64") else "i64" if typ in SIGNED_INTS else "u64"
            return self._new(e, Call, name=f"str::from_{kind}", args=(e,))
        shown = self._shown_any(e, typ)
        if shown is not None:
            return shown
        self.error(ErrorCode.E204_TYPE_MISMATCH, f"a value of type {typ} cannot be put into text", e,
                   suggested_fix="use its fields or elements, one by one")

    def _check_text_sum(self, e, scopes):
        """`a + b + ...` when the first operand is text, else None."""
        parts = []
        first = e
        while isinstance(first, Binary) and first.op == "+":
            parts.append(first.right)
            first = first.left
        parts = [first, *reversed(parts)]
        if e.op != "+" or self._is_numeric_lit(first) or self.check_expr(first, scopes) not in TEXT:
            return None
        for part in parts[1:]:
            typ = self.check_expr(part, scopes)
            if typ not in TEXT and not (typ == "u8" and self._is_char(part, scopes)):
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"cannot add {typ} to a text", part,
                           suggested_fix=f"write {render(self._new(e, Call, name='__fmt', args=tuple(parts)))}")
        return self._replace(e, self._text(e, parts, scopes), scopes)

    def _check_text_comparison(self, e, lt, rt, scopes):
        """A comparison of two texts, else None."""
        if lt not in TEXT or rt not in TEXT:
            return None
        left, right, lets = e.left, e.right, []
        if lt == "String" and not is_place(left):
            if e.op in ("==", "!="):
                left, right = (right, left) if rt == "Str" or is_place(right) else (left, right)
            if left is e.left:
                name = f"__left{self._new(e, Var, name='').node_id}"
                lets = [self._new(e, LetStmt, name=name, mutable=False, type_ann=None, value=left)]
                left = self._new(e, Var, name=name)
        if e.op in ("==", "!="):
            new = self._new(e, MethodCall, obj=left, name="eq", args=(right,))
            new = new if e.op == "==" else self._new(e, Unary, op="not", operand=new)
        else:
            order = self._new(e, MethodCall, obj=left, name="cmp", args=(right,))
            new = self._new(e, Compare, op=e.op, left=order, right=self._new(e, Lit, value=0, suffix="i32"))
        return self._replace(e, self._block(e, lets, new) if lets else new, scopes)

    def _check_variant_test(self, e, typ, scopes):
        """`x == Enum::Variant` for a variant without payload."""
        if e.op not in ("==", "!=") or typ not in self.enums:
            return None
        for value, other in ((e.right, e.left), (e.left, e.right)):
            value = self._final(value)
            if isinstance(value, EnumInit) and not value.args:
                break
        else:
            self._fix = (typ, typ, "compare with a variant, such as 'x == Enum::Variant', or use 'match'")
            return None
        if self.owns(typ):
            self._fix = (typ, typ, "use 'match', or '.is_some()' and '.is_none()' for a value that may be missing")
            return None

        def arm(kind, variant, result):
            pattern = self._new(e, MatchPattern, enum_name=None, variant=variant, bindings=(), kind=kind)
            return self._new(e, MatchArm, pattern=pattern, body_kind="expr",
                             body=self._new(e, Lit, value=result))
        equal = e.op == "=="
        arms = (arm("enum", value.variant, equal), arm("wildcard", None, not equal))
        return self._replace(e, self._new(e, Match, scrutinee=other, arms=arms), scopes)

    def _with_expected_type(self, e, expected, scopes):
        """`None`, `Some(x)`, `Ok(x)`, `Err(x)` and `Vec::new()` take their full type from the context."""
        name = e.name if isinstance(e, (Var, Call)) else ""
        if name[:1].isupper() and name not in ("None", "Some", "Ok", "Err") and "::" not in name and "[" not in name \
                and scopes.lookup(name) is None and not self._is_function(name):
            owner = self._owner_of_variant(e, name, expected)
            if owner:
                return self._new(e, EnumInit, enum_name=owner, variant=name, args=()) if isinstance(e, Var) \
                    else replace(e, name=f"{owner}::{name}")
        if name in ("None", "Some", "Ok", "Err") and scopes.lookup(name) is None and not self._is_function(name):
            base = "Option" if name in ("None", "Some") else "Result"
            if not is_a(expected, base):
                if name == "Some" and isinstance(e, Call) and len(e.args) == 1:
                    held = self.check_expr(e.args[0], scopes)
                    held = "String" if held == "Str" else held
                    expected = self._optional(held, e)
                if expected not in self.enums or not is_a(expected, base):
                    example = "Option[i64]" if base == "Option" else "Result[i64, i32]"
                    self.error(ErrorCode.E204_TYPE_MISMATCH, f"the full type of '{name}' is not known here", e,
                               suggested_fix=f"give the variable a type, such as 'let x: {example} = ...'")
            if isinstance(e, Var):
                return self._new(e, EnumInit, enum_name=known(expected), variant=name, args=())
            return replace(e, name=f"{known(expected)}::{name}")
        if isinstance(e, Call) and name.endswith(("::new", "::with_capacity")) and expected:
            base, _, op = name.rpartition("::")
            if not expected.endswith("[?]") and is_a(expected, base) \
                    and base in ("Vec", "HashSet", "HashMap", "Mutex", "Channel"):
                return self._new(e, Call, name=f"{known(expected)}::{op}", args=e.args)
        return e

    def _owner_of_variant(self, e, name, expected) -> str | None:
        """The enum that a variant written without it belongs to: the one wanted here, or the only one that has it."""
        types = self.ns.types_by_module.get(self.current_module, {})
        templates = self.ns.unit_by_id[self.current_module].program.generics.declared
        if name in types or name in templates or (self.current_module, name) in self.ns.interfaces:
            return None
        if expected in self.enums and any(v == name for v, _payload in self.enums[expected]):
            return KNOWN + expected
        owners = [raw for raw, decl in (*((raw, t.node) for raw, t in types.items() if t.made is None), *templates.items())
                  if isinstance(decl, EnumDecl) and any(v.name == name for v in decl.variants)]
        if len(owners) > 1:
            self.error(ErrorCode.E205_UNDEFINED_NAME, f"'{name}' is a variant of {' and '.join(owners)}", e,
                       suggested_fix=f"write '{owners[0]}.{name}'")
        return owners[0] if owners else None

    def _is_function(self, name) -> bool:
        """Whether this file has a function of its own, or one of C, with that name."""
        return name in self.ns.functions_by_module.get(self.current_module, {}) or self.ns.c_function(self.current_module, name) is not None
