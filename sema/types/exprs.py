"""Expression and match type checking (Sema Pass 2c)."""
from __future__ import annotations
from core.layout import FLOAT_MAX, FLOAT_TYPES, INT_TYPES, NUM_TYPES, SIGNED_INTS, float_fits, round_float


from syntax import hints
from sema.names import library

from core.tree import (
    HOLE, AssignStmt, Binary, BlockExpr, BoolOp, Call, Cast, ClosureExpr, Compare, DeferStmt, EnumInit, ExprStmt, Field, FieldInit, IfExpr,
    Implies, InOutArg, Index, LetStmt, Lit, Match, MatchArm, MatchPattern, MethodCall, OldExpr, PatternBind, Quantifier, RangeExpr,
    StructLit, TupleIndex, TupleLit, Unary, Var, operands, render, replace,
)
from core.diagnostics import ErrorCode
from core.flow import always_leaves, is_catch_all
from sema.types.holes import check_hole
from sema.common import STATIC_BORROW, is_block_expr, is_borrow_type, BINARY_OPS, VarInfo, int_range, storage_origins
from sema.owners.places import paths_conflict
from sema.forms.adapt import UNKNOWN, common_type
from sema.forms.closures import CLOSURE
from sema.forms.rewrite import has_call, is_place
from sema.names.library import is_map
from sema.forms.methods import kind_of
from sema.names.namespace import ResolutionError
from core.templates import KNOWN, known
from core.types import (
    LIVE, args_of, is_a, is_fn_ptr_type, is_ptr, list_elem, made, own_elem, parse_fn_ptr_type, slice_elem, split_tuple_types, type_node, vec_elem,
)
from sema.names.instances import _NotYet
from syntax.patterns import PRESENT


WRAPPING = ("+%", "-%", "*%", "<<")
OPERATORS = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem"}  # methods that a struct may have
EMPTY = {f"{type_node(typ).head}::{op}": typ for typ in UNKNOWN for op in ("new", "with_capacity")}


def _only_written(e) -> bool:
    """Whether `e` is made of plain numbers alone, so that its use says which whole number it is."""
    if isinstance(e, IfExpr) and not e.unsafe and not e.then_stmts and not e.else_stmts and e.then_expr is not None and e.else_expr is not None:
        return _only_written(e.then_expr) and _only_written(e.else_expr)
    return isinstance(e, Lit) and not e.suffix or isinstance(e, (Unary, Binary)) and all(map(_only_written, operands(e)))


class _Meet(Exception):
    """Two branches give numbers of different types."""

    def __init__(self, wanted):
        self.type = wanted


class ExpressionsMixin:
    @staticmethod
    def _is_int_lit(node) -> bool:
        return isinstance(node, Lit) and isinstance(node.value, int) and not isinstance(node.value, bool)

    @staticmethod
    def _is_float_lit(node) -> bool:
        return isinstance(node, Lit) and isinstance(node.value, float)

    def _branch_borrow(self, tail, typ, scopes):
        rec = dict(self._borrow_record(tail), kind="if_slice", elem=slice_elem(typ))
        if slice_elem(typ) is not None:
            rec["readonly"] = not self._slice_expr_is_mutable(tail, scopes)
        return rec

    def _ends_here(self, tail, scopes) -> bool:
        """Does the view `tail` point into a variable of the innermost block?"""
        own = {v.decl_id for v in scopes.stack[-1].values()}
        return any(s[1] in own for s in storage_origins(self._borrow_record(tail).get("base_storage")))

    def _kept_if_it_ends(self, tail, t, scopes, in_old) -> str:
        """The type of `tail`, the value of a branch. What ends with the branch is given away, and a view of it leaves as a copy."""
        if not is_borrow_type(t) or not self._ends_here(tail, scopes):
            return t
        t = self._replace(tail, self._again(tail), scopes, in_old)
        if not is_borrow_type(t):
            return t
        own = "String" if t == "Str" else slice_elem(t) and made("Vec", slice_elem(t))
        return self._fit(tail, t, own, scopes, in_old) if own else t

    def _is_numeric_lit(self, node) -> bool:
        if self._is_int_lit(node) or self._is_float_lit(node):
            return True
        if isinstance(node, Unary) and node.op == "-":
            return self._is_int_lit(node.operand) or self._is_float_lit(node.operand)
        if isinstance(node, IfExpr) and not node.unsafe and not node.then_stmts and not node.else_stmts and node.then_expr is not None and node.else_expr is not None:
            return self._is_numeric_lit(node.then_expr) and self._is_numeric_lit(node.else_expr)
        return False

    def _store(self, e, typ: str) -> str:
        if is_a(typ, "Option", "Result"):
            self._ensure_type(typ, e)
        self._fits_in_place(typ, e)
        self.tf.expr_types[e.node_id] = typ
        return typ

    def _binary_result(self, op: str, lt: str, rt: str, node) -> str:
        raw = getattr(self.ns.type_symbols.get(lt), "raw", "Set" if is_a(lt, "HashSet") else None)
        meant = hints.OPERATORS.get((raw, op), (None, None))[lt != rt]
        meant = meant and f"write '{meant}'"
        if lt != rt:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"'{op}' takes two values of one type, got {lt} and {rt}", node, suggested_fix=meant)
        whole = op not in ("+", "-", "*", "/")
        if lt in (INT_TYPES if whole else NUM_TYPES):
            return lt
        self.error(ErrorCode.E206_BAD_OPERAND, f"'{op}' takes {'whole ' * whole}numbers, got {lt}", node, suggested_fix=meant)

    def _check_pair(self, left, right, scopes, allowed: set[str], in_old: bool, expected=None):
        exp = expected if expected in allowed else None
        l_lit = self._is_numeric_lit(left)
        r_lit = self._is_numeric_lit(right)
        if l_lit and not r_lit:
            rt = self.check_expr(right, scopes, expected=exp, in_old=in_old, operand=True)
            lt = self.check_expr(left, scopes, expected=rt if rt in allowed else None, in_old=in_old)
        elif r_lit and not l_lit:
            lt = self.check_expr(left, scopes, expected=exp, in_old=in_old, operand=True)
            rt = self.check_expr(right, scopes, expected=lt if lt in allowed else None, in_old=in_old, operand=True)
        else:
            lt = self.check_expr(left, scopes, expected=exp, in_old=in_old, operand=True)
            rt = self.check_expr(right, scopes, expected=lt if lt in allowed else None, in_old=in_old, operand=True)
        return lt, rt

    # ---- match ----
    def _match_result(self, arms, expected):
        """'void' if some arm falls through without a value; None while still unknown."""
        if all(a.body_kind == "expr" or always_leaves(a.body) for a in arms) \
                and any(a.body_kind == "expr" for a in arms):
            return expected if expected != "void" else None
        return "void"

    def _check_arm(self, arm, result_type, borrows, scopes, in_old):
        """Check one arm and return the match type known so far."""
        if arm.body_kind != "expr":
            self.check_block(arm.body, scopes, self.now.return_type)
            return result_type
        t = self.check_expr(arm.body, scopes, expected=result_type, in_old=in_old)
        t = self._kept_if_it_ends(arm.body, t, scopes, in_old)
        if result_type not in (None, t):
            self._meet(result_type, t)
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"this arm gives {t}, and an earlier one {result_type}", arm.body,
                       suggested_fix=f"write 'Ok(...)' around the whole value" if is_a(result_type, "Result") and not is_a(t, "Result")
                       else "every arm must produce the same type, or leave with return/break/continue")
        if is_borrow_type(t):
            borrows.append(self._branch_borrow(arm.body, t, scopes))
        return t

    def _check_scalar_match(self, e: Match, scr_t: str, scopes, expected=None, in_old=False) -> str:
        if not e.arms:
            self.error(ErrorCode.E226_CASE_MISSING,
                       f"this match has no arms", e,
                       suggested_fix="add '_ => ...' for all others")
        result_type = self._match_result(e.arms, expected)
        arms_info: list[dict] = []
        has_wildcard = False
        covered_bools: set[bool] = set()
        borrows: list[dict] = []
        for idx, arm in enumerate(e.arms):
            pat = arm.pattern
            pkind = getattr(pat, "kind", "enum")
            guard = getattr(pat, "guard", None)
            scopes.push()
            bind_id = None
            bname = None
            try:
                if pkind == "wildcard" or (pkind == "enum" and pat.variant is None):
                    pkind = "wildcard"
                    if guard is None:
                        has_wildcard = True
                elif pkind == "bind":
                    bname = pat.bind_name
                    bind_id = self._decl_id(pat, bname)
                    scopes.define(bname, VarInfo(bind_id, scr_t, mutable=False, is_param=False, mode="bind", name=bname))
                    self.tf.decl_types[bind_id] = scr_t
                    self.now.mutable[bind_id] = False
                    if guard is None:
                        has_wildcard = True
                elif pkind == "lit":
                    val = pat.lit_value
                    if scr_t == "u8" and isinstance(val, str) and len(val.encode()) == 1:
                        self.error(ErrorCode.E204_TYPE_MISMATCH, "one character of a text is a u8", pat,
                                   suggested_fix=f"write \"'{val}'\" with single quotes")
                    if scr_t == "bool":
                        if not isinstance(val, bool):
                            self.error(ErrorCode.E204_TYPE_MISMATCH, "a bool is true or false", pat)
                        if guard is None:
                            covered_bools.add(val)
                    else:
                        if isinstance(val, bool) or not isinstance(val, int):
                            self.error(ErrorCode.E204_TYPE_MISMATCH, f"{scr_t} is matched with whole numbers", pat)
                        lo, hi = int_range(scr_t)
                        if not (lo <= val <= hi):
                            self.error(ErrorCode.E103_INVALID_LITERAL, f"{val} does not fit in {scr_t}", pat)
                elif pkind == "range":
                    if scr_t == "bool":
                        self.error(ErrorCode.E204_TYPE_MISMATCH, "a bool has no range", pat)
                    lo, hi = int_range(scr_t)
                    rlo, rhi = pat.range_lo, pat.range_hi
                    if not (lo <= rlo <= hi and lo <= rhi <= hi) or rlo > rhi:
                        self.error(ErrorCode.E103_INVALID_LITERAL,
                                   f"no {scr_t} lies in {rlo}..={rhi}", pat)
                    if guard is None and rlo == lo and rhi == hi:
                        has_wildcard = True
                else:
                    self.error(ErrorCode.E204_TYPE_MISMATCH,
                               f"this pattern does not fit {scr_t}", pat,
                               suggested_fix="write a value, a range a..=b, 'x if ...' or '_'")
                if guard is not None:
                    gt = self.check_expr(guard, scopes, expected="bool", in_old=in_old)
                    if gt != "bool":
                        self.error(ErrorCode.E207_NON_BOOL_CONDITION, f"'if' behind a pattern needs a bool, got {gt}", guard)
                result_type = self._check_arm(arm, result_type, borrows, scopes, in_old)
                arms_info.append({
                    "arm_index": idx, "kind": pkind, "wildcard": pkind == "wildcard",
                    "lit_value": pat.lit_value, "range_lo": pat.range_lo, "range_hi": pat.range_hi,
                    "bind_id": bind_id, "bind_name": bname,
                })
            finally:
                scopes.pop()
        if scr_t == "bool" and not has_wildcard and covered_bools != {True, False}:
            missing = [str(b).lower() for b in (True, False) if b not in covered_bools]
            self.error(ErrorCode.E226_CASE_MISSING,
                       f"this match does not cover {', '.join(missing)}", e,
                       counterexample={"type": "bool", "missing": missing},
                       suggested_fix="cover both true and false or add '_ => ...'")
        if scr_t in INT_TYPES and not has_wildcard:
            self.error(ErrorCode.E226_CASE_MISSING,
                       f"this match does not cover every {scr_t}", e,
                       counterexample={"type": scr_t, "missing": ["_"]},
                       suggested_fix="add '_ => ...' for all others")
        self.tf.match_info[e.node_id] = {
            "mode": "scalar", "scrutinee_type": scr_t,
            "result_type": result_type or "void", "arms": arms_info,
        }
        if borrows:
            self._join_borrows(e, borrows, scopes)
        return self._store(e, result_type or "void")

    def _changing_match(self, e: Match, typ, scopes) -> Match:
        """`match mut place`: an arm takes the value out, names its parts, and puts them back when it ends."""
        place = e.scrutinee
        if not is_place(place) or has_call(place):
            self.error(ErrorCode.E202_NOT_A_PLACE, "'match mut' changes the parts of a variable", place,
                       suggested_fix="bind the value to a variable first: 'var value = ...'")
        root = self._place_root(place, scopes)
        if root is None or not self.now.mutable.get(root[0], False):
            self.error(ErrorCode.E213_READONLY_MUTATION, f"'{render(place)}' cannot be changed here", place,
                       suggested_fix=self._how_to_change(root[1] if root else render(place)))
        arms, lets = [], []
        place = self._fixed(place, lets, e.arms)
        for arm in e.arms:
            p = arm.pattern
            name = next((b.name for b in p.bindings if b.name != "_"), None)
            if clash := self._mentions(p.guard, place, scopes) or name and self._mentions(arm.body, place, scopes):
                self.error(ErrorCode.E201_ALIAS_VIOLATION, f"'{render(clash)}' cannot be used while " + (
                    f"'{name}' stands for a part of it" if name else "'match mut' looks at it"), clash,
                           suggested_fix=f"use '{name}', or read what you need before the match" if name else "read what you need before the match")
            if name is None:
                arms.append(arm)
                continue
            hidden = [self._hidden(b, "part") for b in p.bindings]
            own = [self._new(b, LetStmt, name=b.name if b.name != "_" else h + "_", mutable=True, type_ann=None, value=self._var(b, h))
                   for b, h in zip(p.bindings, hidden)]
            whole = self._new(arm, Call, name=f"{KNOWN}{typ}::{p.variant}", args=tuple(self._var(arm, s.name) for s in own))
            back = self._new(arm, DeferStmt, body=(self._new(arm, AssignStmt, target=self._again(place), value=whole),))
            kept, take = self._bind(arm, "taken", self._new(arm, Call, name="__take", args=(self._again(place),)))
            inner = self._new(arm, MatchPattern, enum_name=None, variant=p.variant, bindings=tuple(
                self._new(b, PatternBind, name=h) for b, h in zip(p.bindings, hidden)))
            rest = self._new(arm, MatchPattern, enum_name=None, variant=None, bindings=(), kind="wildcard")
            body = (self._block(arm, (*own, back), arm.body),) if arm.body_kind == "expr" else (*own, back, *arm.body)
            stop = self._new(arm, ExprStmt, expr=self._new(arm, Call, name="panic", args=(self._new(arm, Lit, value="match mut"),)))
            again = self._new(arm, Match, scrutinee=self._var(arm, kept), arms=(
                self._new(arm, MatchArm, pattern=inner, body_kind=arm.body_kind, body=body[0] if arm.body_kind == "expr" else body),
                self._new(arm, MatchArm, pattern=rest, body_kind="block", body=(stop,))))
            guard = p.guard
            seen = tuple(self._new(b, PatternBind, name="_") for b in p.bindings)
            if guard is not None:
                looks = {b.name: self._hidden(b, "look") for b in p.bindings if b.name != "_"}
                seen = tuple(self._new(b, PatternBind, name=looks.get(b.name, "_")) for b in p.bindings)
                guard = self._again(guard, {n: self._var(p, h) for n, h in looks.items()})
            pattern = self._new(p, MatchPattern, enum_name=p.enum_name, variant=p.variant, bindings=seen, guard=guard)
            arms.append(self._new(arm, MatchArm, pattern=pattern, body_kind=arm.body_kind, body=self._block(arm, (take,), again)
                                  if arm.body_kind == "expr" else (take, self._new(arm, ExprStmt, expr=again))))
        new = self._new(e, Match, scrutinee=place, arms=tuple(arms))
        return self._block(e, lets, new) if lets else new

    def _mentions(self, tree, place, scopes):
        """A use, in `tree`, of what overlaps `place`, by whatever name it is known here."""
        def lies(x):
            root = self._place_root(x, scopes)
            return self._looks_into(x, root[0]) if root else None
        its, found = lies(place), []

        def see(x):
            if found or not is_place(x):
                return bool(found)
            other = lies(x)
            if other and not set(storage_origins(its["base_storage"])).isdisjoint(storage_origins(other["base_storage"])) \
                    and paths_conflict(its["path"], other["path"]):
                found.append(x)
            return bool(found) or isinstance(x, Var) or not has_call(x)
        self._outer(tree, see, scopes)
        return found[0] if found else None

    def _check_match(self, e: Match, scopes, expected=None, in_old=False) -> str:
        if any(a.pattern.variant in (PRESENT, "None") or a.pattern.kind == "fail" for a in e.arms):
            asked = self._may_fail(e.scrutinee, scopes, expected)
            if asked is not None:
                return self._replace(e, replace(e, scrutinee=asked, node_id=self._new(e, Lit, value=0).node_id),
                                     scopes, in_old, expected)
        scr_t = self.check_expr(e.scrutinee, scopes, in_old=in_old)
        if scr_t == "Option[?]":
            self._not_known_yet(e, e.scrutinee, scr_t)
        if self._box_of(scr_t):
            return self._replace(e, replace(e, scrutinee=self._unboxed(e.scrutinee), node_id=self._new(e, Lit, value=0).node_id),
                                 scopes, in_old, expected)
        plain = self._plain_match(e, scr_t)
        if plain is not e:
            return self._replace(e, plain, scopes, in_old, expected)
        if e.inout and scr_t in self.enums:
            return self._replace(e, self._changing_match(e, scr_t, scopes), scopes, in_old, expected)
        if scr_t in INT_TYPES or scr_t == "bool":
            return self._check_scalar_match(e, scr_t, scopes, expected=expected, in_old=in_old)
        if scr_t in ("Str", "String"):
            return self._replace(e, self._text_match(e), scopes, in_old, expected)
        if scr_t not in self.enums:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"'match' does not work on {scr_t}", e.scrutinee,
                       suggested_fix="use if / else if" if scr_t in FLOAT_TYPES else "it works on an enum, a whole number, a bool and a text")
        variants = self.enums[scr_t]
        variant_map = {name: idx for idx, (name, _payload) in enumerate(variants)}
        if not e.arms:
            missing = [name for name, _ in variants]
            self.error(ErrorCode.E226_CASE_MISSING,
                       f"this match does not cover {', '.join(missing)}",
                       e, counterexample={"enum": scr_t, "missing": missing},
                       suggested_fix=("add an arm for each, or "
                                      "'_ => ...' for all others"))
        for arm in e.arms:
            if arm.pattern.kind in ("lit", "range", "bind"):
                self.error(ErrorCode.E204_TYPE_MISMATCH,
                           f"this is no variant of {scr_t}", arm.pattern,
                           suggested_fix="write the variants, or '_' for all others")
        has_wildcard = any(is_catch_all(arm.pattern) for arm in e.arms)
        borrows: list[dict] = []
        result_type = self._match_result(e.arms, expected)
        covered: set[str] = set()
        arms_info: list[dict] = []
        for idx, arm in enumerate(e.arms):
            pat = arm.pattern
            if (pat.variant is not None and pat.enum_name in ("Result", "Option")
                    and is_a(scr_t, pat.enum_name)):
                pat = replace(pat, enum_name=known(scr_t))
            bind_infos: list[tuple[int, str, str, int]] = []
            scopes.push()
            if pat.variant is None:
                info = {"arm_index": idx, "wildcard": True, "variant": None,
                        "variant_index": None, "bindings": []}
            else:
                try:
                    self.ns.resolve_pattern_enum(self.current_module, pat.enum_name, scr_t, pat)
                except ResolutionError as exc:
                    self._res_err(exc, pat)
                if pat.variant not in variant_map:
                    names = ", ".join(name for name, _ in variants)
                    self.error(ErrorCode.E206_BAD_OPERAND,
                               f"enum {scr_t} has no variant '{pat.variant}' (variants: {names})", pat,
                               suggested_fix=f"use one of: {names}")
                vi = variant_map[pat.variant]
                if pat.guard is None:
                    covered.add(pat.variant)
                payload = variants[vi][1]
                if len(pat.bindings) != len(payload):
                    self.error(ErrorCode.E206_BAD_OPERAND,
                               f"{scr_t}.{pat.variant} holds {len(payload)} value(s), "
                               f"got {len(pat.bindings)}", pat,
                               suggested_fix="give each a name, or write '_' for one that is not needed")
                slot = 0
                seen_b: set[str] = set()
                for bind, ptype in zip(pat.bindings, payload):
                    if bind.name != "_":
                        if bind.name in seen_b:
                            self.error(ErrorCode.E217_DUPLICATE_DEFINITION,
                                       f"two parts have the name '{bind.name}'", bind)
                        seen_b.add(bind.name)
                        scopes.define(bind.name, VarInfo(bind.node_id, ptype, mutable=False,
                                                         is_param=False, mode="bind", name=bind.name))
                        self.tf.decl_types[bind.node_id] = ptype
                        self.now.mutable[bind.node_id] = False
                        bind_infos.append((bind.node_id, bind.name, ptype, slot))
                    slot += self.flat_len(ptype)
                info = {"arm_index": idx, "wildcard": False, "variant": pat.variant,
                        "variant_index": vi, "bindings": bind_infos}
            try:
                if pat.guard is not None:
                    gt = self.check_expr(pat.guard, scopes, expected="bool", in_old=in_old)
                    if gt != "bool":
                        self.error(ErrorCode.E207_NON_BOOL_CONDITION,
                                   f"'if' behind a pattern needs a bool, got {gt}", pat.guard)
                result_type = self._check_arm(arm, result_type, borrows, scopes, in_old)
            finally:
                scopes.pop()
            arms_info.append(info)
        if not has_wildcard:
            missing = [name for name, _ in variants if name not in covered]
            if missing:
                self.error(ErrorCode.E226_CASE_MISSING,
                           f"this match does not cover {', '.join(missing)}",
                           e, counterexample={"enum": scr_t, "missing": missing},
                           suggested_fix=("add an arm for each, or "
                                          "'_ => ...' for all others"))
        self.tf.match_info[e.node_id] = {
            "enum": scr_t, "result_type": result_type or "void",
            "arms": arms_info, "has_wildcard": has_wildcard,
        }
        if borrows:
            self._join_borrows(e, borrows, scopes)
        return self._store(e, result_type or "void")

    # ---- expressions ----
    def _infer(self, e, scopes, expected, in_old) -> str:
        """The type of `e` as written; `expected` only guides literals and constructors."""
        if isinstance(e, Var) and e.name == "None" and expected and (is_ptr(expected) or is_fn_ptr_type(expected)):
            self.tf.builtin_calls[e.node_id] = {"kind": "constant", "value": 0}
            return self._store(e, expected)
        if isinstance(e, Call) and e.name == HOLE:
            return check_hole(self, e, scopes, expected)
        full = self._with_expected_type(e, expected, scopes)
        if full.node_id != e.node_id:
            return self._replace(e, full, scopes, in_old)
        e = full
        if isinstance(e, Call) and e.name in ("__fmt", "__list", "__repeat"):
            return self._check_sugar(e, scopes, expected)
        if isinstance(e, Call) and e.name == "__zero":  # of whatever is added to it
            return self._replace(e, self._number(e, 0), scopes, in_old, expected) if expected in NUM_TYPES else self._store(e, "?")
        if isinstance(e, Call) and e.name in EMPTY and len(e.args) == e.name.endswith("with_capacity"):
            unknown = EMPTY[e.name]
            if expected and "?" not in expected and is_a(expected, type_node(unknown).head):
                name = f"{known(expected)}::{e.name.partition('::')[2]}"
                return self._replace(e, self._new(e, Call, name=name, args=e.args), scopes, in_old)
            return self._store(e, unknown)
        if isinstance(e, Call):
            core = self._core_call(e, scopes, expected, in_old)
            if core is e:
                return self.tf.expr_types[e.node_id]
            if core is not None:
                return self._replace(e, core, scopes, in_old, expected)
        if isinstance(e, EnumInit) or (isinstance(e, Var) and scopes.lookup(e.name) is None):
            try:
                key = self.constants.built(self.current_module, e)
                if key is not None:
                    return self._replace(e, self._build(key, e), scopes, in_old, expected)
                const = self.constants.lookup(self.current_module, e)
            except ResolutionError as exc:
                self._res_err(exc, e)
            if const:
                t, value = const
                self.tf.builtin_calls[e.node_id] = {"kind": "constant", "value": value}
                if is_a(t, "Slice"):
                    self.tf.expr_alias[e.node_id] = dict(STATIC_BORROW, elem=args_of(t)[0])
                return self._store(e, t)
        if expected in self.enums and is_a(expected, "Result", "Option"):
            base = type_node(expected).head
            if isinstance(e,Call) and e.name.startswith(base+"::"):
                e=replace(e,name=known(expected)+"::"+e.name.split("::")[-1])
            elif isinstance(e,EnumInit) and e.enum_name==base:
                e=replace(e,enum_name=known(expected))
        check = CHECKS.get(type(e))
        if check is None:
            self.error(ErrorCode.E104_INVALID_SYNTAX, f"unsupported expression {type(e).__name__}", e)
        return check(self, e, scopes, expected, in_old)

    def _check_name(self, e, scopes, expected, in_old) -> str:
        if expected and is_fn_ptr_type(expected) and self._holds(e, scopes) == CLOSURE:
            closure = self._closure_of(e, scopes, len(parse_fn_ptr_type(expected)[0]))
            return self._replace(e, closure, scopes, in_old, expected)
        given = scopes.lookup(e.name) if self.now.contract == "ensure" and not in_old else None
        if given and given.is_param and not given.mode and self.owns(given.type):
            # The function may have given it away. It never changes it, so the name means what the caller gave.
            return self._replace(e, self._new(e, OldExpr, expr=e), scopes)
        return self._check_var(e, scopes, expected, in_old)

    def _check_inout_arg(self, e, scopes, expected, in_old) -> str:
        self.error(ErrorCode.E210_BAD_CALL, "'mut' stands only in front of an argument of a call", e)

    def _check_old(self, e, scopes, expected, in_old) -> str:
        if self.now.contract != "ensure" or in_old:
            self.error(ErrorCode.E214_OLD_OUTSIDE_ENSURE,
                       "old(...) stands only in 'ensure', and not inside another old(...)", e)
        t = self.check_expr(e.expr, scopes, expected=expected, in_old=True)
        return self._store(e, t)

    def _check_binary(self, e, scopes, expected, in_old) -> str:
        if e.op not in BINARY_OPS:
            self.error(ErrorCode.E206_BAD_OPERAND, f"unknown binary op '{e.op}'", e)
        allowed = NUM_TYPES if e.op in ("+", "-", "*", "/", "+%", "-%", "*%") else INT_TYPES
        if self._check_text_sum(e, scopes):
            return "String"
        left = self.check_expr(e.left, scopes) if e.op in OPERATORS and not self._is_numeric_lit(e.left) else None
        if left in self.structs and self._has_method(left, OPERATORS[e.op]):
            call = self._new(e, MethodCall, obj=e.left, name=OPERATORS[e.op], args=(e.right,))
            return self._replace(e, call, scopes, in_old)
        if e.op == "*" and isinstance(e.left, (Lit, Var, Call)) and self.check_expr(e.left, scopes) in ("Str", "String"):
            return self._replace(e, self._std(e, "text_repeat", e.left, e.right), scopes, in_old)
        if e.op == "+" and not self._is_numeric_lit(e.left):
            elem = vec_elem(self.check_expr(e.left, scopes) or "")
            if elem and elem != "?":
                return self._replace(e, self._std(e, "joined_lists", e.left, e.right), scopes, in_old)
        if e.op in WRAPPING and not all(map(_only_written, (e.left,) if e.op == "<<" else (e.left, e.right))):
            expected = None  # what falls off the top depends on the type of the operands, not on who uses the result
        lt, rt = self._check_pair(e.left, e.right, scopes, allowed, in_old, expected)
        lt, rt = self._unify(e.left, lt, e.right, rt, scopes)
        if e.op == "-" and lt == rt == "usize" and expected != "usize" and not in_old:
            lt = self._cast(e.left, "i64")  # a difference may be negative: v.len - 1 of an empty list
            rt = self._cast(e.right, "i64")
        typ = self._binary_result(e.op, lt, rt, e)
        return self._store(e, typ)

    def _check_bools(self, e, scopes, expected, in_old) -> str:
        if isinstance(e, Implies) and isinstance(e.left, Var) and scopes.lookup(e.left.name) is None:
            self.error(ErrorCode.E205_UNDEFINED_NAME, f"'{e.left.name}' is not defined", e,
                       suggested_fix=f"a function without a name is written '|{e.left.name}| {render(e.right)}'")
        lt = self.check_expr(e.left, scopes, expected="bool", in_old=in_old)
        rt = self.check_expr(e.right, scopes, expected="bool", in_old=in_old)
        if lt != "bool" or rt != "bool":
            self.error(ErrorCode.E207_NON_BOOL_CONDITION,
                       f"'{e.op if isinstance(e, BoolOp) else 'implies'}' takes two bools, got {lt} and {rt}", e)
        return self._store(e, "bool")

    def _check_if_value(self, e, scopes, expected, in_old) -> str:
        if e.unsafe:
            with self.in_unsafe():
                return self._check_if_expr(replace(e, unsafe=False), scopes, expected, in_old)
        return self._check_branches(self._check_if_expr, e, scopes, expected, in_old)

    def _check_block_expr(self, e, scopes, expected):
        outside, self.now.return_type = self.now.return_type, expected
        self.now.blocks += 1
        scopes.push()
        try:
            for stmt in e.statements:
                self.check_stmt(stmt, scopes, self.now.return_type)
            cur_r = self.now.return_type
            if e.tail is not None:
                t = self.check_expr(e.tail, scopes, expected=None if cur_r == "void" else cur_r)
                if cur_r is not None and t != cur_r:
                    self.error(ErrorCode.E211_RETURN_TYPE,
                               f"this block has to give {cur_r}, and this is {t}", e.tail)
                res_t = t = self._kept_if_it_ends(e.tail, t, scopes, False)
                looks_at = [self._borrow_record(self._final(e.tail))] if is_borrow_type(t) else []
            else:
                looks_at = []
                if cur_r is not None and cur_r != "void" and not always_leaves(e.statements):
                    self.error(ErrorCode.E211_RETURN_TYPE,
                               f"this block does not give {cur_r} on every path", e)
                res_t = cur_r if cur_r is not None else "void"
        finally:
            scopes.pop()
            self.now.blocks -= 1
            self.now.return_type = outside
        if looks_at:
            self._join_borrows(e, looks_at, scopes)
        return self._store(e, res_t)

    def _check_lit(self, e, expected):
        if isinstance(e.value, str):
            self.tf.builtin_calls[e.node_id] = {"kind":"lib_literal", "value":e.value}
            return self._store(e, "Str")
        if isinstance(e.value, bool):
            if expected not in (None, "bool"):
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"bool literal cannot be used as {expected}", e)
            return self._store(e, "bool")
        if isinstance(e.value, float):
            typ = e.suffix or ("f32" if expected == "f32" else "f64")
            if not float_fits(e.value, typ):
                self.error(ErrorCode.E103_INVALID_LITERAL, f"literal out of range for {typ}", e,
                           suggested_fix=f"the largest {typ} is {FLOAT_MAX.get(typ, FLOAT_MAX['f64'])}")
            return self._store(e, typ)
        if isinstance(e.value, int):
            if e.suffix:
                typ = e.suffix
            elif expected in FLOAT_TYPES:
                try:
                    value = round_float(e.value, expected)
                except (OverflowError, ValueError):
                    self.error(ErrorCode.E103_INVALID_LITERAL, f"literal out of range for {expected}", e)
                    return self._store(e, expected)
                if not float_fits(value, expected):
                    self.error(ErrorCode.E103_INVALID_LITERAL, f"literal out of range for {expected}", e)
                elif int(value) != e.value:
                    self.error(ErrorCode.E103_INVALID_LITERAL, f"{e.value} has no exact {expected} value", e)
                return self._record(e, self._new(e, Lit, value=value), expected)
            else:
                typ = expected if expected in INT_TYPES else "i64"
            lo, hi = int_range(typ)
            if e.node_id == self.now.negated_literal:
                hi = -lo  # -128_i8 is written as '-' applied to 128
            if not (lo <= e.value <= hi):
                self.error(ErrorCode.E103_INVALID_LITERAL, f"literal out of range for {typ}", e,
                           suggested_fix=f"{typ} goes from {lo} to {hi}" + (", and int is wider" if typ not in ("i64", "u64", "i128", "u128") else ""))
            return self._store(e, typ)
        self.error(ErrorCode.E103_INVALID_LITERAL, "unsupported literal", e)

    def _known_variable(self, name, scopes) -> str | None:
        near = hints.closest(name, {n for scope in scopes.stack for n in scope})
        own = scopes.lookup("self")
        if own and any(f == name for f, _t in self.structs.get(own.type, ())):
            return f"write 'self.{name}'"
        return hints.say(hints.NAMES, name) or hints.foreign_word(name) or near and f"did you mean '{near}'?"

    def _check_var(self, e, scopes, expected, in_old):
        info = scopes.lookup(e.name)
        if info is None:
            if expected is not None and is_fn_ptr_type(expected):
                try:
                    known_c = self.ns.c_function(self.current_module, e.name)
                    if known_c is not None:
                        c = self.externs[known_c.symbol or known_c.name]
                        if (c["param_types"], c["return_type"] or "void") == parse_fn_ptr_type(expected) and not any(c["param_modes"]):
                            self.tf.fn_ptr_calls[e.node_id] = {"kind": "c_ref", "symbol": known_c.symbol or known_c.name}
                            return self._store(e, expected)
                    fsym = self.ns.resolve_function(self.current_module, e.name)
                    entry = self.entries.get(fsym.canonical)
                    parsed = parse_fn_ptr_type(expected)
                    if entry is not None and parsed is not None:
                        exp_params, exp_ret = parsed
                        got_ret = entry["return_type"] if entry["return_type"] is not None else "void"
                        if tuple(entry["param_types"]) == exp_params and got_ret == exp_ret:
                            if any(map(self.owns, exp_params)) and e.name not in self._lifts.values():  # a call through a pointer gives every argument away
                                return self._pointer_to(e, expected, scopes)
                            self.tf.fn_ptr_calls[e.node_id] = {
                                "kind": "fn_ref", "canonical": fsym.canonical,
                                "params": exp_params, "ret": exp_ret,
                            }
                            return self._store(e, expected)
                except ResolutionError:
                    pass
            try:  # a function by its name
                entry = self.entries.get(self.ns.resolve_function(self.current_module, e.name).canonical)
            except ResolutionError:
                entry = None
            if entry is not None and expected is None and not any(p.mode == "inout" for p in entry["ast"].params):
                typ = f"fn({', '.join(entry['param_types'])}) -> {entry['return_type'] or 'void'}"
                return self._check_var(e, scopes, typ, in_old)
            try:
                symbol = self.ns.resolve_type_symbol(self.current_module, e.name, node=e).canonical
            except ResolutionError:
                symbol = None
            if [n for n, _ in self.structs.get(symbol, ())] == ["__empty"]:  # a struct without fields, by its name alone
                return self._replace(e, self._new(e, StructLit, name=e.name, fields=()), scopes, in_old)
            self.error(ErrorCode.E205_UNDEFINED_NAME, f"there is no '{e.name}' here", e,
                       suggested_fix=f"write '{e.name}(...)' to call it" if self._is_function(e.name) else self._known_variable(e.name, scopes))
        if in_old and not (info.is_param or info.mode == "bound"):
            self.error(ErrorCode.E214_OLD_OUTSIDE_ENSURE,
                       "old(...) reads what a parameter was before the call", e)
        self.tf.resolved[e.node_id] = info.decl_id
        return self._store(e, info.type)

    def _check_tuple_lit(self, e, scopes, expected, in_old):
        exp_elems = split_tuple_types(expected) if expected else None
        elem_types: list[str] = []
        for idx_it, item in enumerate(e.items):
            exp_i = exp_elems[idx_it] if (exp_elems and idx_it < len(exp_elems)) else None
            it_t = self.check_expr(item, scopes, expected=exp_i, in_old=in_old)
            if it_t == "void":
                self.error(ErrorCode.E204_TYPE_MISMATCH, "this part of the tuple is no value", item)
            elem_types.append(it_t)
        return self._store(e, made("tuple", *elem_types))

    def _check_tuple_index(self, e, scopes, in_old):
        obj_t = self.check_expr(e.obj, scopes, in_old=in_old)
        if part := self._of_named(e, obj_t, in_old):
            return self._replace(e, part, scopes, in_old)
        elems = split_tuple_types(obj_t)
        if elems is None:
            self.error(ErrorCode.E206_BAD_OPERAND,
                       f"'.{e.index}' is a part of a tuple, and this is {obj_t}", e)
        if not (0 <= e.index < len(elems)):
            self.error(ErrorCode.E206_BAD_OPERAND,
                       f"there is no '.{e.index}': {obj_t} has {len(elems)} parts, from '.0' on", e)
        return self._store(e, elems[e.index])

    def _check_closure_expr(self, e, scopes, expected):
        if expected is not None and is_fn_ptr_type(expected):
            return self._pointer_to(e, expected, scopes)
        self.error(ErrorCode.E231_VIEW_RETURNED,
                   "a closure can only be given to a function that calls it",
                   e, suggested_fix="write 'fn name(...) { ... }' for a function that is kept, or use the closure where it is needed")

    def _check_unary(self, e, scopes, expected, in_old):
        if e.op == "not":
            t = self.check_expr(e.operand, scopes, expected="bool", in_old=in_old)
            if t != "bool":
                self.error(ErrorCode.E207_NON_BOOL_CONDITION, f"'not' takes a bool, got {t}", e)
            return self._store(e, "bool")
        if e.op == "-":
            exp = expected if expected in (FLOAT_TYPES | SIGNED_INTS) else None
            if isinstance(e.operand, Lit):
                self.now.negated_literal = e.operand.node_id
            t = self.check_expr(e.operand, scopes, expected=exp, in_old=in_old)
            if t == "usize":  # as for a.len - b.len
                return self._replace(e, self._new(e, Unary, op="-", operand=self._new(e, Cast, expr=e.operand, type="i64")), scopes, in_old)
            if t not in (FLOAT_TYPES | SIGNED_INTS):
                self.error(ErrorCode.E206_BAD_OPERAND, f"'-' takes a number that can be negative, got {t}", e)
            return self._store(e, t)
        if e.op == "~":
            exp = expected if expected in INT_TYPES else None
            t = self.check_expr(e.operand, scopes, expected=exp, in_old=in_old)
            if t not in INT_TYPES:
                self.error(ErrorCode.E206_BAD_OPERAND, f"'~' takes a whole number, got {t}", e)
            return self._store(e, t)
        self.error(ErrorCode.E206_BAD_OPERAND, f"unknown unary op '{e.op}'", e)

    def _compared(self, left, right, scopes, in_old=False):
        """The types of two values that are compared; what is written as a literal takes the type of the other one."""
        def literal(x):
            return self._is_numeric_lit(x) or isinstance(x, TupleLit) or isinstance(x, Call) and x.name in ("__list", "__repeat") \
                or isinstance(x, Var) and x.name == "None"

        def wanted(typ):
            return typ if is_a(typ, "Array") else made("Vec", list_elem(typ)) if list_elem(typ) else typ if typ in NUM_TYPES or typ in self.enums or split_tuple_types(typ) else None
        if literal(left) and not literal(right):
            rt = self.check_expr(right, scopes, in_old=in_old)
            if rt == "Option[?]":
                return rt, rt
            return self.check_expr(left, scopes, expected=wanted(rt), in_old=in_old), rt
        lt = self.check_expr(left, scopes, in_old=in_old)
        if lt == "Option[?]":  # the caller waits for the line that says of what
            return lt, lt
        return lt, self.check_expr(right, scopes, expected=wanted(lt) if literal(right) or not list_elem(lt) else None, in_old=in_old, operand=True)

    def _check_compare(self, e, scopes, in_old):
        if e.op not in ("==", "!=", "<", "<=", ">", ">="):
            self.error(ErrorCode.E206_BAD_OPERAND, f"unknown comparison '{e.op}'", e)
        for pointer, other in (e.left, e.right), (e.right, e.left):
            if self._is_none(other, scopes) and not self._is_none(pointer, scopes) and is_ptr(self.check_expr(pointer, scopes, in_old=in_old)):
                test = self._new(e, MethodCall, obj=pointer, name="is_null", args=())
                return self._replace(e, test if e.op == "==" else self._new(e, Unary, op="not", operand=test), scopes, in_old)
        lt, rt = self._compared(e.left, e.right, scopes, in_old)
        if "Option[?]" in (lt, rt):
            self._not_known_yet(e, e.left if lt == "Option[?]" else e.right, "Option[?]")
        if {lt, rt} == {"u8", "Str"}:  # s[0] == "a"
            text = e.right if rt == "Str" else e.left
            if isinstance(text, Lit) and len(text.value.encode()) == 1:
                byte = self._new(e, Lit, value=ord(text.value), suffix="u8")
                pair = (e.left, byte) if text is e.right else (byte, e.right)
                return self._replace(e, self._new(e, Compare, op=e.op, left=pair[0], right=pair[1]), scopes, in_old)
        if {lt, rt} in ({"u8", "Str"}, {"u8", "String"}):
            byte = e.left if lt == "u8" else e.right
            if self._is_char(byte, scopes):
                pair = tuple(self._char_text(x) if x is byte else x for x in (e.left, e.right))
                return self._replace(e, self._new(e, Compare, op=e.op, left=pair[0], right=pair[1]), scopes, in_old)
        if self._check_text_comparison(e, lt, rt, scopes) or lt == rt and self._check_variant_test(e, lt, scopes):
            return "bool"
        if lt == "bool" and isinstance(e.left, Compare) and rt in NUM_TYPES:
            self._fix = (lt, rt, f"write '{render(e.left)} and {render(e.left.right)} {e.op} {render(e.right)}'")
        both = common_type(lt, rt) if split_tuple_types(lt) and (lt != rt or isinstance(e.left, TupleLit) or isinstance(e.right, TupleLit)) else None
        if both:  # variables of the one type that both have
            (left, first), (right, second) = (self._bind(e, side, x, typ=both) for side, x in (("left", e.left), ("right", e.right)))
            test = self._new(e, Compare, op=e.op, left=self._var(e, left), right=self._var(e, right))
            return self._replace(e, self._block(e, (first, second), test), scopes, in_old)
        same = self._equal(e, lt) if lt == rt or list_elem(lt) and list_elem(lt) == list_elem(rt) else None
        if same is not None:
            return self._replace(e, same, scopes, in_old)
        if lt == rt == "bool" and e.op not in ("==", "!="):  # false < true
            sides = {side: self._new(e, Cast, expr=getattr(e, side), type="i32") for side in ("left", "right")}
            return self._replace(e, self._new(e, Compare, op=e.op, **sides), scopes, in_old)
        lt, rt = self._unify(e.left, lt, e.right, rt, scopes, compare=True)
        if lt != rt:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"'{e.op}' compares two values of one type, got {lt} and {rt}", e)
        if lt not in NUM_TYPES and not (lt == "bool" and e.op in ("==", "!=")):
            self.error(ErrorCode.E206_BAD_OPERAND, f"'{e.op}' does not work on {lt}", e)
        return self._store(e, "bool")

    def _check_cast(self, e, scopes, in_old):
        target = self.validate_type(e.type, e)
        if target != e.type:  # `as int`, or `as T` in a template: whoever reads the tree later finds the type itself there
            return self._replace(e, self._new(e, Cast, expr=e.expr, type=target, checked=e.checked), scopes, in_old)
        if is_ptr(target):
            given = self.check_expr(e.expr, scopes, in_old=in_old)
            if not is_ptr(given):
                self.error(ErrorCode.E206_BAD_OPERAND, f"'as {target}' takes a pointer, got {given}", e)
            if target != "RawPtr":  # nobody knows whether such a value lies there
                self.require_unsafe(e)
            return self._store(e, target)
        if target not in NUM_TYPES:
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"'as' makes a number of another kind, not {target}", e)
        value = e.expr.operand if isinstance(e.expr, Unary) and e.expr.op == "-" else e.expr
        if isinstance(value, Lit) and type(value.value) is int and target in INT_TYPES:
            number = value.value if value is e.expr else -value.value
            low, high = int_range(target)
            if not low <= number <= high:
                self.error(ErrorCode.E103_INVALID_LITERAL, f"{number} does not fit in {target}, which goes from {low} to {high}", e)
        st = self.check_expr(e.expr, scopes, in_old=in_old)
        if st == "bool" and target in INT_TYPES:
            return self._replace(e, self._choose(e, e.expr, self._number(e, 1, target), self._number(e, 0, target)),
                                 scopes, in_old)
        if st not in NUM_TYPES:
            self.error(ErrorCode.E206_BAD_OPERAND, f"'as' takes a number, got {st}", e,
                       suggested_fix=f"write '{render(e.expr)}.to_{'int' if target in INT_TYPES else 'float'}()'" if st in ("Str", "String")
                       and target in ("i64", "f64") else None)
        return self._store(e, target)

    def _all_fields(self, e):
        """The literal with the fields it leaves to `..other` or to their defaults, or None."""
        given = {f.name for f in e.fields}
        try:
            generic = self._generic(e.name)
            symbol = None if generic else self.ns.resolve_type_symbol(self.current_module, e.name, node=e)
            decl = self.ns.unit_by_id[generic[0]].program.generics.signature(generic[1]).params if generic else getattr(symbol.node, "fields", ())
        except ResolutionError:
            return None
        fields = [f for f in e.fields if f.name != ".."]
        base = next((f.value for f in e.fields if f.name == ".."), None)
        lets = []
        if base is not None:
            base = self._named(base, lets, later=tuple(fields))
            fields += [self._new(e, FieldInit, name=f.name, value=self._new(e, MethodCall, name="clone", args=(), obj=self._new(
                e, Field, obj=self._again(base), name=f.name))) for f in decl if f.name not in given]
        else:
            types = {} if generic else dict(self.structs.get(symbol.canonical, ()))
            fields += [self._new(e, FieldInit, name=f.name, value=self._again(f.default) if generic else self._default(
                f.default, types.get(f.name), symbol.module_id, f"{symbol.raw}__{f.name}", e))
                       for f in decl if f.name not in given and f.default is not None]
        if len(fields) == len(e.fields) and base is None:
            return None
        made = self._new(e, StructLit, name=e.name, fields=tuple(fields))
        return self._block(e, lets, made) if lets else made

    def _variant_with_names(self, e, expected):
        """`OutOfStock { need: 3, have: 1 }` as the call of a variant with its parts in order, or None if this is a struct."""
        head, _, name = e.name.rpartition("::")
        owner = head if head and head.rpartition("::")[2][:1].isupper() else self._owner_of_variant(e, name, expected) if not head else None
        if owner is None:
            return None
        generic = self._generic(owner)
        decl = self.ns.unit_by_id[generic[0]].program.generics.declared[generic[1]] if generic else \
            self.ns.resolve_type_symbol(self.current_module, owner, node=e).node
        variant = next((v for v in getattr(decl, "variants", ()) if v.name == name), None)
        if variant is None:
            return None
        given = {f.name: f.value for f in e.fields}
        wrong = next((n for n in given if n not in variant.names), None)
        missing = [n for n in variant.names if n not in given]
        if wrong or missing or not variant.names:
            self.error(ErrorCode.E206_BAD_OPERAND, f"'{name}' has no part '{wrong}'" if wrong else f"'{name}' needs a value for {', '.join(missing)}"
                       if missing else f"the parts of '{name}' have no names", e,
                       suggested_fix=f"its parts are {', '.join(variant.names)}" if variant.names else f"write '{name}(...)'")
        lets, values = [], {}
        for i, fi in enumerate(e.fields):
            raw = fi.value
            if isinstance(raw, Lit) or isinstance(raw, Var):
                values[fi.name] = raw
                continue
            name_let, let = self._bind(raw, "arg", raw)
            lets.append(let)
            values[fi.name] = self._var(raw, name_let)
        call = self._new(e, Call, name=f"{owner}::{name}", args=tuple(values[n] for n in variant.names))
        return self._block(e, lets, call) if lets else call

    def _check_struct_lit(self, e, scopes, in_old, expected=None):
        whole = self._variant_with_names(e, expected) or self._all_fields(e)
        if whole is not None:
            return self._replace(e, whole, scopes, in_old, expected)
        try:
            generic = self._generic(e.name)
            if generic:  # Pair { a: 1, b: 2 }: the fields say which Pair
                values = {f.name: f.value for f in e.fields}
                fields = self.ns.unit_by_id[generic[0]].program.generics.signature(generic[1]).params
                if set(values) == {p.name for p in fields}:
                    like = self._new(e, Call, name=e.name, args=tuple(values[p.name] for p in fields))
                    try:
                        name = KNOWN + self._resolve_generic(like, generic, scopes, expected)
                    except _NotYet:  # `var s = Stack {}`: its first use says what it holds
                        return self._store(e, made(generic[1], *"?" * len(self.ns.unit_by_id[generic[0]].program.generics.params(generic[1]))))
                    return self._replace(e, self._new(e, StructLit, name=name, fields=e.fields), scopes, in_old)
                self._wrong_fields(e, [p.name for p in fields])
            tsym = self.ns.resolve_type_symbol(self.current_module, e.name, node=e)
        except ResolutionError as exc:
            self._res_err(exc, e)
        self._not_opaque(tsym.canonical, e)
        if tsym.kind != "struct":
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"'{e.name}' is an enum, not a struct", e)
        canonical = tsym.canonical
        fmap = dict(self.structs[canonical])
        self._wrong_fields(e, list(fmap))
        for fi in e.fields:
            if isinstance(fi.value, ClosureExpr) and (self._captured(fi.value, scopes) or not is_fn_ptr_type(fmap[fi.name])):
                self.error(ErrorCode.E230_VIEW_KEPT,
                           f"the field '{fi.name}' cannot keep a function that uses variables around it", fi.value,
                           suggested_fix="give it what it needs as arguments")
            t = self.check_expr(fi.value, scopes, expected=fmap[fi.name], in_old=in_old)
            if t != fmap[fi.name]:
                self.error(ErrorCode.E204_TYPE_MISMATCH,
                           f"'{fi.name}' is {fmap[fi.name]}, and this is {t}", fi.value)
        return self._store(e, canonical)

    def _wrong_fields(self, e, names):
        """Says so when a struct gets a field that it does not have, gets one twice, or misses one."""
        seen = set()
        for fi in e.fields:
            if fi.name not in names:
                self.error(ErrorCode.E206_BAD_OPERAND, f"struct {e.name.removeprefix(KNOWN)} has no field '{fi.name}'", fi)
            if fi.name in seen:
                self.error(ErrorCode.E206_BAD_OPERAND, f"'{fi.name}' is given twice", fi)
            seen.add(fi.name)
        missing = [name for name in names if name not in seen]
        if missing:
            self.error(ErrorCode.E204_TYPE_MISMATCH,
                       f"{e.name} needs a value for {', '.join(missing)}", e,
                       suggested_fix=f"add '{missing[0]}: ...', or give the field a default in the struct: '{missing[0]}: T = ...'")

    def _check_enum_init(self, e, scopes, in_old):
        try:
            tsym, idx = self.ns.resolve_enum_init(
                self.current_module, e.enum_name, e.variant, e)
        except ResolutionError as exc:
            self._res_err(exc, e)
        canonical = tsym.canonical
        payload = self.enums[canonical][idx][1]
        if len(e.args) != len(payload):
            self.error(ErrorCode.E210_BAD_CALL,
                       f"{e.enum_name}.{e.variant} holds {len(payload)} value(s), "
                       f"got {len(e.args)}", e)
        for arg, ptype in zip(e.args, payload):
            if isinstance(arg, InOutArg):
                self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong here: the variant keeps the value itself", arg)
            t = self.check_expr(arg, scopes, expected=ptype, in_old=in_old)
            if t != ptype:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the variant holds {ptype}, and this is {t}", arg)
        self.tf.enum_inits[e.node_id] = {
            "enum": canonical, "variant": e.variant,
            "variant_index": idx, "payload": payload,
        }
        return self._store(e, canonical)

    def _check_branches(self, rule, e, scopes, expected, in_old):
        """Branches that give numbers of different types are checked again with a type that holds both."""
        tried, wanted = [], expected
        while wanted not in tried:
            tried.append(wanted)
            try:
                return rule(e, scopes, wanted, in_old)
            except _Meet as found:
                wanted = None if found.type in tried else found.type
        self.error(ErrorCode.E204_TYPE_MISMATCH, "the branches give values of types that do not fit each other", e,
                   suggested_fix="convert them to one type, such as 'x as int'")

    @staticmethod
    def _meet(a, b):
        """Stop here if one type holds the values of both branches."""
        both = common_type(a, b)
        if both or a in NUM_TYPES and b in NUM_TYPES:
            raise _Meet(both)

    def _check_if_expr(self, e, scopes, expected, in_old):
        tt = self.check_expr(e.test, scopes, expected="bool", in_old=in_old)
        if tt != "bool":
            self.error(ErrorCode.E207_NON_BOOL_CONDITION,
                       f"'if' needs a bool, got {tt}", e.test, suggested_fix=hints.condition(tt, kind_of(tt), render(e.test)))
        borrows = []
        # A view of a variable of the block itself would outlive it: the block gives the value away.
        res_t = None if expected and is_borrow_type(expected) and is_block_expr(e) else expected
        typed = False
        for name, stmts, tail in (("then", e.then_stmts, e.then_expr), ("else", e.else_stmts, e.else_expr)):
            if is_block_expr(e) and name == "else":
                break
            scopes.push()
            try:
                for st_n in stmts:
                    self.check_stmt(st_n, scopes, self.now.return_type)
                if tail is None:
                    if not always_leaves(stmts):
                        self.error(ErrorCode.E204_TYPE_MISMATCH,
                                   f"the '{name}' branch of this 'if' gives no value", e,
                                   suggested_fix="end it with a value")
                    continue
                t = self.check_expr(tail, scopes, expected=res_t, in_old=in_old)
                t = self._kept_if_it_ends(tail, t, scopes, in_old)
                if t == "void" and not is_block_expr(e):
                    self.error(ErrorCode.E204_TYPE_MISMATCH,
                               "a branch of this 'if' gives no value", tail)
                if typed and t != res_t:
                    self._meet(res_t, t)
                    self.error(ErrorCode.E204_TYPE_MISMATCH,
                               f"one branch of this 'if' gives {res_t}, the other {t}", e,
                               suggested_fix=f"let both give {res_t}")
                res_t, typed = t, True
                if is_borrow_type(t):
                    borrows.append(self._branch_borrow(tail, t, scopes))
            finally:
                scopes.pop()
        if not typed:
            self.error(ErrorCode.E204_TYPE_MISMATCH, "this 'if' never gives a value", e)
        if borrows:
            self._join_borrows(e, borrows, scopes)
        return self._store(e, res_t)

    def _check_field(self, e, scopes, in_old):
        obj_t = self.check_expr(e.obj, scopes, in_old=in_old)
        if part := self._of_named(e, obj_t, in_old):
            return self._replace(e, part, scopes, in_old)
        if self._box_of(obj_t) and e.name != "__held":
            return self._replace(e, self._new(e, Field, obj=self._unboxed(e.obj), name=e.name), scopes, in_old)
        if e.name == "len" and obj_t in UNKNOWN and obj_t != "Vec[?]":
            self._not_known_yet(e, e.obj, obj_t)
        own = obj_t in self.structs  # a field of this name goes before the built-in one
        if e.name == "byte_len" and obj_t in ("Str", "String"):
            self.tf.builtin_calls[e.node_id] = {"kind": "lib_len", "receiver": obj_t}
            return self._store(e, "usize")
        if e.name=="len" and (obj_t in ("Str","String") or library.is_map(obj_t) or is_a(obj_t, "HashSet")):
            self.tf.builtin_calls[e.node_id]={"kind":"lib_len","receiver":obj_t}
            return self._store(e,"usize")
        if e.name == "cap" and vec_elem(obj_t) is not None:
            return self._store(e, "usize")
        if e.name == "len" and not own:
            if list_elem(obj_t) is not None:
                return self._store(e, "usize")
            self.error(ErrorCode.E206_BAD_OPERAND,
                       f"field '.len' is not available on {obj_t}", e,
                       suggested_fix="texts, lists, maps and sets have '.len'")
        if obj_t in self.structs:
            for fname, ftype in self.structs[obj_t]:
                if fname == e.name:
                    return self._store(e, ftype)
            names = ", ".join(fn for fn, _ in self.structs[obj_t] if fn != LIVE)
            self.error(ErrorCode.E206_BAD_OPERAND,
                       f"struct {obj_t} has no field '.{e.name}' (fields: {names})", e,
                       suggested_fix=(near := hints.closest(e.name, names.split(", "))) and f"did you mean '.{near}'?" or f"use one of: {names}")
        self.error(ErrorCode.E206_BAD_OPERAND, f"{obj_t} has no field '{e.name}'", e, suggested_fix=hints.method(kind_of(obj_t), e.name))

    def _all_behind(self, pointer) -> Call:
        self.require_unsafe(pointer)
        return self._new(pointer, Call, name="ffi::cptr_to_slice", args=(pointer, self._new(pointer, Lit, value=2 ** 60)))

    def _check_index(self, e, scopes, in_old):
        obj_t = self.check_expr(e.obj, scopes, in_old=in_old)
        if part := self._of_named(e, obj_t, in_old):
            return self._replace(e, part, scopes, in_old)
        if self._box_of(obj_t):
            return self._replace(e, self._new(e, Index, obj=self._unboxed(e.obj), index=e.index), scopes, in_old)
        if self._counts_back(e.index) and has_call(e.obj) and not in_old:  # the length is asked too, but nothing is called twice
            lets = []
            whole = self._named(e.obj, lets, later=(e.index,))
            return self._replace(e, self._after(e, tuple(lets), self._new(e, Index, obj=whole, index=e.index)), scopes, in_old)
        if obj_t in ("Str", "String"):
            text = e.obj if is_place(e.obj) or obj_t == "Str" else None
            end = self._from_end(e.obj, e.index)
            if end is not e.index:
                return self._replace(e, self._new(e, Index, obj=e.obj, index=end), scopes, in_old)
            if text is not None:
                view = self._new(e, MethodCall, obj=text, name="as_bytes", args=())
                return self._replace(e, self._new(e, Index, obj=view, index=e.index), scopes, in_old)
        if is_ptr(obj_t):  # C does not say how many values lie there, so only what stands in front of them is refused
            return self._replace(e, self._new(e, Index, obj=self._all_behind(e.obj), index=e.index), scopes, in_old)
        if "?" in obj_t:
            self._on_unknown(self._new(e, MethodCall, obj=e.obj, name="get", args=()), obj_t, scopes)
        if is_map(obj_t):
            key, value = args_of(obj_t)
            paired = self._pair_key(obj_t)
            if paired:
                key = "String"
                if self.check_expr(e.index, scopes, expected=paired) == paired:
                    packed = self._new(e, Index, obj=e.obj, index=self._packed(e.index, paired))
                    return self._replace(e, packed, scopes, in_old)
            wanted = "Str" if key == "String" else key
            if key == "String" and self.check_expr(e.index, scopes) == "String" and not is_place(self._final(e.index)):
                name, let = self._bind(e, "key", e.index)
                return self._replace(e, self._after(e, let, self._new(e, Index, obj=e.obj, index=self._var(e, name))), scopes, in_old)
            if self.check_expr(e.index, scopes, expected=wanted, in_old=in_old) != wanted:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the keys of this map are {key}, not "
                           f"{self.tf.expr_types[e.index.node_id]}", e.index)
            return self._store(e, value)
        elem = list_elem(obj_t)
        if elem is None:
            self.error(ErrorCode.E209_INDEX_NON_SLICE,
                       f"'[...]' does not work on {obj_t}", e,
                       suggested_fix=f"write '{render(e.obj)}.as_bytes()[{render(e.index)}]' for one byte of text"
                       if obj_t in ("Str", "String") else "it works on a list, a map and a column: items.price[i]")
        end = self._from_end(e.obj, e.index)
        idx_t = self._check_index_value(e.index, scopes, in_old) if end is e.index else \
            self._replace(e.index, end, scopes, in_old, "usize")
        if idx_t != "usize":
            self.error(ErrorCode.E208_INDEX_NOT_USIZE, f"a position is a whole number, got {idx_t}", e.index,
                       suggested_fix=f"write '{render(e.index)} as usize'" if idx_t in FLOAT_TYPES else None)
        self._check_known_index(e, obj_t)
        if not in_old:
            self._mark_index_proof(e, scopes)
        return self._store(e, elem)

    def _check_quantifier(self, e, scopes, in_old):
        if not self.now.contract:
            self.error(ErrorCode.E215_IMPURE_CONTRACT, "'forall' and 'exists' stand only in contracts", e)
        if isinstance(e.iterable, RangeExpr):
            elem_t = self.check_range(e.iterable, scopes)
        else:
            it_t = self.check_expr(e.iterable, scopes, in_old=in_old)
            if own_elem(it_t):
                it_t = self.check_expr(e.iterable, scopes, expected=made("Slice", own_elem(it_t)), in_old=in_old)
            elem_t = slice_elem(it_t)
            if elem_t is None:
                self.error(ErrorCode.E206_BAD_OPERAND, "this goes over a range or a list", e.iterable)
        scopes.push()
        scopes.define(e.var, VarInfo(e.node_id, elem_t, mutable=False, is_param=False,
                                     mode="bound", name=e.var))
        try:
            body_t = self.check_expr(e.body, scopes, expected="bool", in_old=in_old)
        finally:
            scopes.pop()
        if body_t != "bool":
            self.error(ErrorCode.E207_NON_BOOL_CONDITION, f"'{e.kind}' needs a bool behind ':', got {body_t}", e.body)
        self.tf.decl_types[e.node_id] = elem_t
        self.tf.loop_var_types[e.node_id] = elem_t
        return self._store(e, "bool")


# How the type of each kind of expression is found.
CHECKS = {
    Lit: lambda self, e, scopes, expected, in_old: self._check_lit(e, expected),
    Var: ExpressionsMixin._check_name,
    TupleLit: lambda self, e, scopes, expected, in_old: self._check_tuple_lit(e, scopes, expected, in_old),
    TupleIndex: lambda self, e, scopes, expected, in_old: self._check_tuple_index(e, scopes, in_old),
    ClosureExpr: lambda self, e, scopes, expected, in_old: self._check_closure_expr(e, scopes, expected),
    InOutArg: ExpressionsMixin._check_inout_arg,
    OldExpr: ExpressionsMixin._check_old,
    Unary: lambda self, e, scopes, expected, in_old: self._check_unary(e, scopes, expected, in_old),
    Binary: ExpressionsMixin._check_binary,
    Compare: lambda self, e, scopes, expected, in_old: self._check_compare(e, scopes, in_old),
    BoolOp: ExpressionsMixin._check_bools,
    Implies: ExpressionsMixin._check_bools,
    Cast: lambda self, e, scopes, expected, in_old: self._check_cast(e, scopes, in_old),
    StructLit: lambda self, e, scopes, expected, in_old: self._check_struct_lit(e, scopes, in_old, expected),
    EnumInit: lambda self, e, scopes, expected, in_old: self._check_enum_init(e, scopes, in_old),
    IfExpr: ExpressionsMixin._check_if_value,
    Match: lambda self, e, scopes, expected, in_old: self._check_branches(self._check_match, e, scopes, expected, in_old),
    BlockExpr: lambda self, e, scopes, expected, in_old: self._check_block_expr(e, scopes, expected),
    Field: lambda self, e, scopes, expected, in_old: self._check_field(e, scopes, in_old),
    MethodCall: lambda self, e, scopes, expected, in_old: self._check_method_call(e, scopes, in_old, expected),
    Index: lambda self, e, scopes, expected, in_old: self._check_index(e, scopes, in_old),
    Call: lambda self, e, scopes, expected, in_old: self._check_call(e, scopes, expected),
    Quantifier: lambda self, e, scopes, expected, in_old: self._check_quantifier(e, scopes, in_old),
    RangeExpr: lambda self, e, scopes, expected, in_old: self._replace(e, self._numbers_of(e, scopes, expected), scopes, in_old),
}
