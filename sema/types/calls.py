"""Call, method, container, and exclusivity checking (Sema Pass 2d)."""
from __future__ import annotations

from core.layout import FLOAT_TYPES, NUM_TYPES, PRIMITIVES
from contextlib import contextmanager


from syntax import hints
from sema.names import library
from typing import Any

from core.tree import RangeExpr, TupleIndex
from core.tree import Binary, Call, Cast, Field, Index, InOutArg, Lit, MethodCall, Var, render
from core.diagnostics import ErrorCode
from syntax.display import readable
from core.types import args_of, is_a, is_fn_ptr_type, is_ptr, list_elem, made, own_elem, parse_fn_ptr_type, slice_elem, type_node, vec_elem
from sema.common import is_borrow_type, ARENA_TYPE, NUMBER_METHODS, _Abort
from sema.owners.places import field_path, owner, paths_conflict
from sema.forms.adapt import UNKNOWN
from sema.names.namespace import ResolutionError
from sema.forms.functions import FILES
from sema.forms.methods import kind_of
from sema.forms.closures import CLOSURE
from sema.forms.rewrite import is_place

GIVEN_AN_ITEM = ("push", "push_front", "insert", "contains", "index_of", "count", "fill", "resize", "extend", "extend_from_slice")  # it, or some, stand last


class _CallsMixin:
    unsafe_depth = 0

    @contextmanager
    def in_unsafe(self):
        self.unsafe_depth += 1
        try:
            yield
        finally:
            self.unsafe_depth -= 1

    def require_unsafe(self, e):
        if not self.unsafe_depth:
            self.error(ErrorCode.E222_UNSAFE_REQUIRED, "what happens with a raw pointer stands inside 'unsafe { ... }'", e)

    def _how_to_change(self, name: str) -> str:
        if self.now.contract and name in ("result", *(p.name for p in self.current_fn.params)):
            return "a contract only looks at values and changes none"
        if name == "self":
            return "write 'mut self' in the method's parameters"
        param = next((p for p in self.current_fn.params if p.name == name), None)
        if param is None:
            return f"declare it with 'var {name} = ...'"
        own = f"{name}.clone()" if self.owns(param.type) else name
        typ = param.type
        return f"write 'mut {name}: {typ}' to change the caller's value, or 'var copy = {own}' for your own"

    def _places_conflict(self, a, x, b, y):
        if not self._alias_conflict(a, b):
            return False
        def path(d, e):
            return self.tf.alias_info.get(d, {}).get("path", ()) + field_path(e)
        return paths_conflict(path(a, x), path(b, y))

    def _check_args_against(self, fn_name: str, args, param_types, param_modes,
                            scopes, inout_root_prefix=None, read_roots=(), to_c=False):
        inout_roots: list[tuple[int, Any, str]] = []
        readonly_roots: list[tuple[int, Any, str]] = list(read_roots)
        if inout_root_prefix is not None:
            inout_roots.append(inout_root_prefix)
        if len(args) != len(param_types):
            self.error(ErrorCode.E210_BAD_CALL,
                       f"{fn_name} expects {len(param_types)} argument{'s' * (len(param_types) != 1)}, got {len(args)}", args[0] if args else None,
                       suggested_fix=self._how_to_call(fn_name))
        for ptype, pmode, arg in zip(param_types, param_modes, args):
            if to_c and is_ptr(ptype):
                self._pointer_for_c(arg, ptype, scopes)
            elif pmode == "inout":
                if not isinstance(arg, InOutArg):
                    rendered = render(arg)
                    self.error(ErrorCode.E225_MUT_MISSING,
                               f"this parameter is changed, and the call has to say so",
                               arg,
                               suggested_fix=f"write 'mut {rendered}' at the call site")
                inner = arg.expr
                t = self.check_expr(inner, scopes, expected=ptype, exact=True)
                if own_elem(t) and slice_elem(ptype) == own_elem(t):
                    t = self._replace(inner, self._new(inner, MethodCall, obj=inner, name="as_mut_slice", args=()),
                                      scopes)
                self.tf.expr_types[arg.node_id] = t
                if t != ptype:
                    self.error(ErrorCode.E204_TYPE_MISMATCH,
                               f"this parameter takes {ptype}, got {t}", inner)
                root = self._place_root(inner, scopes)
                if root is None:
                    self.error(ErrorCode.E202_NOT_A_PLACE,
                               "this parameter is changed, and this is no variable", inner,
                               suggested_fix="give a 'var', one of its fields or one of its elements")
                root_decl, root_name = root
                if not self.now.mutable.get(root_decl, False):
                    self.error(ErrorCode.E203_IMMUTABLE_PLACE,
                               f"'{root_name}' would be changed, and it cannot be changed here", inner,
                               suggested_fix=self._how_to_change(root_name))
                for other_decl, _n, other_name in inout_roots:
                    if self._places_conflict(other_decl, _n, root_decl, inner):
                        self.error(ErrorCode.E201_ALIAS_VIOLATION,
                                   f"'{root_name}' is given twice here, and it is changed", inner,
                                   counterexample={"left": other_name, "right": root_name},
                                   suggested_fix=("pass disjoint slices (e.g. the two halves from "
                                                  "'split_at') or clone/use a temporary value"))
                inout_roots.append((root_decl, inner, root_name))
            else:
                if isinstance(arg, InOutArg):
                    self.error(ErrorCode.E210_BAD_CALL,
                               "this parameter is not changed: leave out 'mut'", arg)
                t = self.check_expr(arg, scopes, expected=ptype)
                if t != ptype:
                    self.error(ErrorCode.E204_TYPE_MISMATCH,
                               f"this parameter takes {ptype}, got {t}", arg,
                               suggested_fix=self._conversion(arg, t, ptype) or self._how_to_call(fn_name))
                if not pmode and self.owns(ptype):
                    self._name_owner(arg, ptype, scopes)
                # A copied value is computed before the call; only a view or a move can alias.
                for rdecl, rname in self._roots_in_expr(arg, scopes) if is_borrow_type(ptype) or self.owns(ptype) else ():
                    readonly_roots.append((rdecl, arg, rname))
        for rdecl, rnode, rname in readonly_roots:
            conflict = False
            for d, place, _ in inout_roots:
                if self._places_conflict(d, place, rdecl, rnode):
                    conflict = True
                    break
            if conflict:
                self.error(ErrorCode.E201_ALIAS_VIOLATION,
                           f"'{rname}' is read and changed in one call", rnode,
                           suggested_fix="copy the read-only value into a temporary before the call")
        return inout_roots

    def _mutable_receiver_prefix(self, e: MethodCall, scopes, what: str):
        root = self._place_root(e.obj, scopes)
        if root is None:
            self.error(ErrorCode.E202_NOT_A_PLACE,
                       f"{what} changes what it is called on, and this is no variable", e.obj,
                       suggested_fix="call it on a 'var' or a 'mut' parameter")
        root_decl, root_name = root
        if not self.now.mutable.get(root_decl, False):
            self.error(ErrorCode.E203_IMMUTABLE_PLACE,
                       f"{what} changes '{root_name}', which cannot be changed here", e.obj,
                       suggested_fix=self._how_to_change(root_name))
        return (root_decl, e.obj, root_name)

    def _check_slice_like_method(self, e: MethodCall, elem: str, scopes) -> str:
        for a in e.args:
            self._check_usize_arg(a, scopes, "the end of a part", position=True)
        base = self._base_slice_info(e.obj, scopes)
        if base is None:
            self.error(ErrorCode.E206_BAD_OPERAND,
                       f"only a list has parts '[a..b]'", e.obj, suggested_fix="give the list a name first: 'let items = ...'")
        self.tf.builtin_calls[e.node_id] = {"kind": "slice_view", "elem": elem}
        alias = self._make_slice_alias(base, e.args[0], e.args[1], e, elem)
        self.tf.expr_alias[e.node_id] = alias
        return self._store(e, made("Slice", elem))

    def _check_vec_method(self, e: MethodCall, elem: str, scopes) -> str:
        name = e.name
        if name in ("truncate", "__try_pop", "sort", "swap_remove"):
            self._mutable_receiver_prefix(e, scopes, name)
            if len(e.args) != int(name in ("truncate", "swap_remove")):
                self.error(ErrorCode.E210_BAD_CALL, f"invalid arguments for {name}", e)
            if e.args:
                self._check_usize_arg(e.args[0], scopes, name, position=name == "swap_remove")
            if name == "sort" and elem not in PRIMITIVES:
                self.error(ErrorCode.E216_UNSUPPORTED_TYPE, "these elements have no order of their own", e)
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_" + name.lstrip("_"), "elem": elem}
            result = {"__try_pop": made("Option", elem), "swap_remove": elem}.get(name, "void")
            return self._store(e, result)
        if name in ("as_slice", "as_mut_slice"):
            if e.args or e.receiver_inout:
                self.error(ErrorCode.E210_BAD_CALL, f"invalid use of .{name}()", e)
            if name == "as_mut_slice":
                self._mutable_receiver_prefix(e, scopes, "Vec.as_mut_slice()")
            self.tf.builtin_calls[e.node_id] = {"kind": "slice_view", "full": True, "elem": elem}
            base = self._base_slice_info(e.obj, scopes)
            if not base:
                self.error(ErrorCode.E202_NOT_A_PLACE, "give this value a name first: 'let items = ...'", e)
            self.tf.expr_alias[e.node_id] = {
                "kind": "slice_view", "base_decl": base["decl"], "base_storage": base["storage"], "path": base.get("path", ()),
                "elem": elem, "readonly": name == "as_slice", "deep": base.get("deep", False),
            }
            return self._store(e, made("Slice", elem))
        if name == "__slice":
            return self._check_slice_like_method(e, elem, scopes)
        if name in ("capacity", "clone"):
            if e.receiver_inout:
                self.error(ErrorCode.E210_BAD_CALL,
                           f".{name}() only reads the receiver; drop 'mut'", e,
                           suggested_fix=f"write '{render(e.obj)}.{name}()'")
            if e.args:
                self.error(ErrorCode.E210_BAD_CALL, f".{name}() takes no arguments", e)
            if name == "clone":
                self.tf.builtin_calls[e.node_id] = {"kind": "vec_clone", "elem": elem}
                return self._store(e, made("Vec", elem))
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_capacity", "elem": elem}
            return self._store(e, "usize")
        if name not in ("push", "pop", "clear", "reserve", "resize", "swap", "reverse", "extend_from_slice"):
            self._no_method(e, made("Vec", elem))
        prefix = self._mutable_receiver_prefix(e, scopes, f".{name}()")
        recv_decl, _recv_node, recv_name = prefix
        if name == "resize":
            if len(e.args) != 2:
                self.error(ErrorCode.E210_BAD_CALL, "resize() takes the new length and the value that fills it", e)
            self._check_usize_arg(e.args[0], scopes, "new_len")
            vt = self.check_expr(e.args[1], scopes, expected=elem)
            if vt != elem:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the list holds {elem}, and this is {vt}", e.args[1])
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_resize", "elem": elem}
            return self._store(e, "void")
        if name == "swap":
            if len(e.args) != 2:
                self.error(ErrorCode.E210_BAD_CALL, "swap() takes two positions", e)
            self._check_usize_arg(e.args[0], scopes, "swap index i", position=True)
            self._check_usize_arg(e.args[1], scopes, "swap index j", position=True)
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_swap", "elem": elem}
            return self._store(e, "void")
        if name == "reverse":
            if e.args:
                self.error(ErrorCode.E210_BAD_CALL, "list.reverse() takes no arguments", e)
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_reverse", "elem": elem}
            return self._store(e, "void")
        if name == "extend_from_slice":
            if len(e.args) != 1:
                self.error(ErrorCode.E210_BAD_CALL, "extend_from_slice() takes one list", e)
            st = self.check_expr(e.args[0], scopes, expected=made("Slice", elem))
            if st != made("Slice", elem):
                self.error(ErrorCode.E204_TYPE_MISMATCH,
                           f"the list holds {elem}, and this is {st}", e.args[0])
            for rdecl, rname in self._roots_in_expr(e.args[0], scopes):
                if self._places_conflict(recv_decl, e.obj, rdecl, e.args[0]):
                    self.error(ErrorCode.E201_ALIAS_VIOLATION,
                               f"list.extend_from_slice cannot read from aliased '{rname}' while mutating '{recv_name}'",
                               e.args[0])
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_extend_from_slice", "elem": elem}
            return self._store(e, "void")
        if name == "reserve":
            if len(e.args) != 1:
                self.error(ErrorCode.E210_BAD_CALL, "reserve() takes one number: how many elements will come", e)
            self._check_usize_arg(e.args[0], scopes, "minimum capacity")
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_reserve", "elem": elem}
            return self._store(e, "void")
        if name == "push":
            if len(e.args) != 1:
                self.error(ErrorCode.E210_BAD_CALL, "push() takes one value", e,
                           suggested_fix="write 'items.push(value)'")
            arg = e.args[0]
            if isinstance(arg, InOutArg):
                self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong here: push() takes the value itself", arg)
            t = self.check_expr(arg, scopes, expected=elem)
            if t != elem:
                self.error(ErrorCode.E204_TYPE_MISMATCH,
                           f"the list holds {elem}, and this is {t}", arg,
                           suggested_fix=self._conversion(arg, t, elem) or f"push a value of type {elem}")
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_push", "elem": elem}
            return self._store(e, "void")
        if name == "pop":
            if e.args:
                self.error(ErrorCode.E210_BAD_CALL, "list.pop() takes no arguments", e)
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_pop", "elem": elem}
            return self._store(e, elem)
        if e.args:
            self.error(ErrorCode.E210_BAD_CALL, "list.clear() takes no arguments", e)
        self.tf.builtin_calls[e.node_id] = {"kind": "vec_clear", "elem": elem}
        return self._store(e, "void")

    def _check_arena_method(self, e: MethodCall, scopes) -> str:
        name = e.name
        if name == "mark":
            if e.receiver_inout:
                self.error(ErrorCode.E210_BAD_CALL, "Arena.mark() only reads the bump offset; drop 'mut'", e,
                           suggested_fix=f"write '{render(e.obj)}.mark()'")
            if e.args:
                self.error(ErrorCode.E210_BAD_CALL, "Arena.mark() takes no arguments", e)
            self.tf.builtin_calls[e.node_id] = {"kind": "arena_mark"}
            return self._store(e, "usize")
        if name in ("capacity", "used"):
            if e.receiver_inout:
                self.error(ErrorCode.E210_BAD_CALL, f"Arena.{name}() only reads state; drop 'mut'", e)
            if e.args:
                self.error(ErrorCode.E210_BAD_CALL, f"Arena.{name}() takes no arguments", e)
            self.tf.builtin_calls[e.node_id] = {"kind": "arena_" + name}
            return self._store(e, "usize")
        if name not in ("rewind", "reset", "alloc"):
            self.error(ErrorCode.E206_BAD_OPERAND,
                       f"unknown Arena method '.{name}()' (available: mark, rewind, reset, alloc[T], used, capacity)", e,
                       suggested_fix="use arena.mark()/arena.rewind(mark)/arena.alloc[T](count)")
        prefix = self._mutable_receiver_prefix(e, scopes, f"Arena.{name}()")
        recv_decl, _recv_node, _recv_name = prefix
        if name == "rewind":
            if len(e.args) != 1:
                self.error(ErrorCode.E210_BAD_CALL, "Arena.rewind(mark) takes 1 argument", e)
            if isinstance(e.args[0], InOutArg):
                self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong in front of a mark", e.args[0])
            self._check_usize_arg(e.args[0], scopes, "Arena.rewind mark")
            self.tf.builtin_calls[e.node_id] = {"kind": "arena_rewind"}
            return self._store(e, "void")
        if name == "reset":
            if e.args:
                self.error(ErrorCode.E210_BAD_CALL, "Arena.reset() takes no arguments", e)
            self.tf.builtin_calls[e.node_id] = {"kind": "arena_reset"}
            return self._store(e, "void")
        # alloc[T](count)
        if e.type_arg is None:
            self.error(ErrorCode.E210_BAD_CALL, "Arena.alloc[T](count) requires an element type", e,
                       suggested_fix="write arena.alloc[i32](count) or arena.alloc[f64](count)")
        elem = self.validate_type(e.type_arg, e)
        if not (elem in PRIMITIVES or elem in self.structs):
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE,
                       f"Arena.alloc element type must be a primitive or flat struct, got '{elem}'", e,
                       suggested_fix="allocate arena.alloc[i32](n), arena.alloc[f64](n) or a flat struct")
        if self.owns(elem):
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE,
                       f"an Arena never drops its elements, so it cannot hold owning type '{elem}'", e,
                       suggested_fix=f"store the values in a Vec[{elem}]")
        if len(e.args) != 1:
            self.error(ErrorCode.E210_BAD_CALL, "Arena.alloc[T](count) takes 1 argument", e)
        if isinstance(e.args[0], InOutArg):
            self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong in front of a number", e.args[0])
        self._check_usize_arg(e.args[0], scopes, "Arena.alloc count")
        self.tf.builtin_calls[e.node_id] = {"kind": "arena_alloc", "elem": elem}
        self.tf.expr_alias[e.node_id] = {
            "kind": "slice_view", "base_decl": recv_decl,
            # The bump offset only moves forward, so two allocation sites never overlap.
            # rewind/reset invalidate every live view of the arena.
            "base_storage": ("arena", recv_decl, e.node_id), "elem": elem,
            "lo": {"kind": "expr", "text": "arena_alloc_lo"},
            "hi": {"kind": "expr", "text": "arena_alloc_hi"},
        }
        return self._store(e, made("Slice", elem))

    def _has_method(self, obj_t, name):
        try:
            self.ns.resolve_method(self.current_module, obj_t, name)
            return True
        except ResolutionError:
            return False

    def _may_fail(self, e, scopes, want=None):
        """`v.pop()`, `fs.read_file(path)` and, for a value of type `want`, `json.read(text)` for code that asks whether it worked:
        an Option, a Result. Others get the value, or stop."""
        if isinstance(e, Call) and e.name == "json::read" and not self._is_function(e.name) and want:
            return self._json_of(e, want)
        if isinstance(e, MethodCall) and e.name == "pop" and not e.args and vec_elem(self.check_expr(e.obj, scopes) or ""):
            return self._new(e, MethodCall, obj=e.obj, name="__try_pop", args=())
        return self._of_file(e) if isinstance(e, Call) and e.name in FILES and e.args else None

    def _no_method(self, e, typ):
        if e.name == "split_at":
            self.error(ErrorCode.E210_BAD_CALL, "split_at() stands in front of the list, and gives two parts that both need a name", e,
                       suggested_fix=f"write 'let (left, right) = split_at(mut {render(e.obj)}, {', '.join(map(render, e.args)) or 'mid'})'")
        if e.name == "__or":  # `a ?? b`
            self.error(ErrorCode.E206_BAD_OPERAND, f"'??' says what to take if there is nothing, and here is always a value of type {readable(typ)}", e,
                       suggested_fix="leave out '??' and what stands behind it")
        own = self.ns.methods_by_type.get(typ, ())
        near = hints.closest(e.name, own)
        fix = f"did you mean '.{near}()'?" if near else f"its functions are: {', '.join(own)}" if own else hints.method(kind_of(typ), e.name)
        self.error(ErrorCode.E206_BAD_OPERAND, f"{typ} has no function '{e.name}'", e,
                   suggested_fix=fix or typ in self.structs and f"write 'fn {e.name}(...) {{ ... }}' inside 'struct {typ} {{ ... }}'" or None)

    def _know_generic(self, e, owner, scopes):
        """`s.push("a")` says that `s`, made by `Stack::new()`, is a Stack[String]."""
        where = self._generic(owner)
        if where is None:  # a map whose values are not known yet
            return
        generics = self.ns.unit_by_id[where[0]].program.generics
        fn, params, found = generics.method(owner, e.name), generics.params(owner), {}
        for p, a in zip([p for p in fn.params if p.name != "self"] if fn else (), e.args):
            self._match_type(type_node(p.type), self.check_expr(a, scopes), found, params, a)
        if set(params) <= set(found):
            self._learn(e.obj, self._instance(where[0], owner, [found[p] for p in params], e))

    def _on_unknown(self, e, typ, scopes):
        """The answer of a container that is still empty. What is put into it later settles its type,
        and the function is then checked again; if nothing is, that is an error of its own."""
        given = [self.check_expr(a, scopes) for a in e.args]
        if typ == "HashMap[?,?]" and e.name == "insert" and len(given) == 1:
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"'{render(e.obj)}' is a map: it takes a key and a value", e,
                       suggested_fix=f"write 'var {render(e.obj)}: Set[{self._kept_type(given[0])}] = {{}}' for a set")
        answer = {"contains": "bool", "is_empty": "bool", "remove": "bool", "clear": "void", "insert": "void"}.get(e.name)
        if answer is None or typ == "Option[?]":
            self._not_known_yet(e, e.obj, typ)
        return self._store(e, answer)

    def _not_known_yet(self, e, value, typ):
        """`e` needs to know what `value` holds; a later line may say it: see check_block."""
        self.error(ErrorCode.E204_TYPE_MISMATCH, f"what '{render(value)}' holds is not known here", e,
                   suggested_fix=f"give it a type where it is declared, such as 'let x: {typ.replace('?', 'i64')} = ...'"
                   if typ.endswith("?]") and typ not in UNKNOWN else "give it a type where it is declared, such as " + (
                       "'var v: [int] = []'" if is_a(typ, "Vec") else "'var m: Map[str, int] = {}'"))

    def _default_tells(self, e, scopes):
        """In `m.get(k) ?? 0` the key and the default say what a new map holds."""
        get = e.obj
        if e.name == "__or" and isinstance(get, MethodCall) and get.name == "get" \
                and len(get.args) == 1 and self.check_expr(get.obj, scopes) == "HashMap[?,?]":
            self._know_map(get.obj, (get.args[0], e.args[0]), scopes)

    def _how_to_call(self, name) -> str | None:
        """The parameters of a function, for a call that does not fit them."""
        try:
            fn = self.entries[self.ns.resolve_function(self.current_module, name).canonical]["ast"]
        except (ResolutionError, KeyError):
            return None
        return f"the function is {name}(" + ", ".join(
            f"{p.mode + ' ' if p.mode == 'inout' else ''}{p.name}: {p.type}" for p in fn.params if not p.name.startswith("__")) + ")"

    def _stands_there(self, place) -> bool:
        """`m[k]` for the key k at which a loop over the items of m stands: that key is there."""
        table = self.now.walks.get(self.tf.resolved.get(place.index.node_id))
        return table is not None and render(table) == render(place.obj)

    def _start_entry(self, place, typ):
        """`m[k] += x` and `m[k].push(x)`: a key that is not there yet starts from 0, "" or []."""
        if isinstance(place, Index) and library.is_map(self._final_type(place.obj)) \
                and (typ in NUM_TYPES or typ == "String" or vec_elem(typ)) \
                and not self._stands_there(place):
            self.tf.builtin_calls[place.node_id] = {"kind": "map_slot"}

    def _know_map(self, table, items, scopes):
        """A new map or set holds what is first put into it."""
        kinds = [self._list_element(self._new(a, Call, name="__list", args=(a,)), scopes) for a in items]
        if any("?" in k for k in kinds):  # m[k] = []: a later line says what the list holds
            return
        if not self.ns.is_key(kinds[0]):
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"{kinds[0]} cannot be the key of a map or a set", items[0], suggested_fix=self.ns.key_hint(kinds[0]))
        self._learn(table, made("HashSet", *kinds) if len(kinds) == 1 else made("HashMap", *kinds))

    def _check_method_call(self, e: MethodCall, scopes, in_old=False, expected=None) -> str:
        if loop := self._pipeline(e, scopes):
            return self._replace(e, loop, scopes, in_old)
        if e.name == "push" and len(e.args) == 1 and isinstance(e.obj, Index) \
                and self.check_expr(e.obj.obj, scopes) == "HashMap[?,?]":
            self._know_map(e.obj.obj, (e.obj.index, self._new(e, Call, name="__list", args=e.args)), scopes)
        if isinstance(e.obj, RangeExpr):
            if loop := self._range_loop(e, scopes):
                return self._replace(e, loop, scopes, in_old)
            return self._replace(e, self._new(e, MethodCall, obj=self._numbers_of(e.obj, scopes), name=e.name, args=e.args), scopes, in_old)
        self._default_tells(e, scopes)
        if e.name in ("__or", "is_some", "is_none", "is_ok", "is_err", "map_err", "ok", "and_then"):
            if expected is None and e.name == "__or" and isinstance(e.obj, Call) and e.obj.name == "json::read":
                expected = self._kept_type(self.check_expr(e.args[0], scopes))
            asked = self._may_fail(e.obj, scopes, expected if e.name == "__or" else None)
            if asked is not None:
                return self._replace(e, self._new(e, MethodCall, obj=asked, name=e.name, args=e.args), scopes, in_old)
        obj_t = self.check_expr(e.obj, scopes, in_old=in_old)
        if inside := self._inside(e):
            return self._replace(e, inside, scopes, in_old)
        if e.name == "__call" or is_fn_ptr_type(dict(self.structs.get(obj_t, ())).get(e.name, "")) and not self._has_method(obj_t, e.name):
            held = e.obj if e.name == "__call" else self._new(e, Field, obj=e.obj, name=e.name)
            name, let = self._bind(e, "function", held)
            return self._replace(e, self._block(e, (let,), self._new(e, Call, name=name, args=e.args)), scopes, in_old)
        if e.name in ("push", "push_str", "push_byte", "push_front", "extend", "extend_from_slice"):
            self._start_entry(e.obj, obj_t)
        if obj_t == "HashSet[?]" and e.name in ("contains", "remove") and len(e.args) == 1:
            self._know_map(e.obj, e.args, scopes)
        if obj_t in ("HashMap[?,?]", "HashSet[?]") and e.name == "insert" and len(e.args) == len(args_of(obj_t)):
            self._know_map(e.obj, e.args, scopes)
        if obj_t == "Vec[?]" and e.args and e.name in GIVEN_AN_ITEM:
            item = self.check_expr(e.args[-1], scopes)
            elem = self._kept_type(list_elem(item) or "?" if e.name[:6] == "extend" else item)
            if "?" not in elem:
                self._learn(e.obj, made("Vec", elem))
        paired = self._pair_key(obj_t)
        if paired and e.name in ("keys", "to_vec") and not e.args:
            return self._replace(e, self._tuple_keys(e, paired), scopes, in_old)
        if paired and e.args and self.check_expr(e.args[0], scopes, expected=paired) == paired:
            return self._replace(e, self._new(e, MethodCall, obj=e.obj, name=e.name, args=(self._packed(e.args[0], paired), *e.args[1:])),
                                 scopes, in_old)
        if obj_t.endswith("?]") and obj_t not in UNKNOWN and obj_t != "Option[?]":
            self._know_generic(e, type_node(obj_t).head, scopes)
        if "?" in obj_t:
            return self._on_unknown(e, obj_t, scopes)
        inner = self._box_of(obj_t)
        if inner and not (e.name == "clone" and not e.args):
            return self._replace(e, self._new(e, MethodCall, obj=self._unboxed(e.obj), name=e.name, args=e.args), scopes, in_old)
        if e.name == "cmp" and len(e.args) == 1 and not self._has_method(obj_t, "cmp"):
            order = self._std(e, "order", e.obj, *e.args) if obj_t in PRIMITIVES else self._compared_by(e, obj_t, "cmp", e.obj, *e.args)
            if order is not None:
                return self._replace(e, order, scopes, in_old)
        meant = self._library_method(e, obj_t, scopes)
        if meant is not None:
            return self._replace(e, meant, scopes, in_old)
        if e.name in ("clone", "resize", "extend_from_slice", "first", "last") and not self.can_clone(obj_t) and not self._has_method(obj_t, e.name):
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{e.name}' copies, and {readable(list_elem(obj_t) or obj_t)} cannot be copied", e,
                       suggested_fix="use it where it stands, or move it")
        if e.name == "clone" and self.owns(obj_t) and obj_t != "String" and not e.args and not self._has_method(obj_t, "clone"):
            self.tf.builtin_calls[e.node_id] = {"kind": "deep_clone"}
            return self._store(e, obj_t)
        if e.name == "clone" and not e.args and not self.owns(obj_t) and not self._has_method(obj_t, "clone"):
            copied = self._new(e, Call, name="String::from_str", args=(e.obj,)) if obj_t == "Str" else e.obj
            return self._replace(e, copied, scopes, in_old)
        if (obj_t == "String" or library.is_map(obj_t) or is_a(obj_t, "HashSet")) \
                and not is_place(self._final(e.obj)):
            return self._replace(e, self._of_named(e, obj_t), scopes, in_old)
        if is_a(obj_t, "Array"):
            return self._on_fixed(e, obj_t, scopes, in_old)
        special = library.check(self,e,scopes,obj_t)
        if special is not None:
            return special
        if obj_t in self.structs or self._has_method(obj_t, e.name):
            try:
                sym = self.ns.resolve_method(self.current_module, obj_t, e.name)
            except ResolutionError as exc:
                self._res_err(exc, e)
            entry = self.entries[sym.canonical]
            mode = entry["self_mode"]
            owned = not mode and self.owns(obj_t)
            if owned and not is_place(e.obj):
                return self._on_named_receiver(e, scopes, in_old)
            args = self._arranged(e.args, entry["ast"].params[1:], e, entry)
            if args is not e.args:
                ordered = self._ordered_call(e, args, receiver=e.obj, receiver_place=mode == "inout",
                                             expected=entry["param_types"][1:])
                if ordered is not None:
                    lets, new_args, new_obj = ordered
                    call = self._new(e, MethodCall, obj=new_obj, name=e.name, args=new_args,
                                     receiver_inout=e.receiver_inout, type_arg=e.type_arg)
                    if lets:
                        return self._replace(e, self._block(e, lets, call), scopes, in_old)
                    return self._replace(e, call, scopes, in_old)
                return self._replace(e, self._new(e, MethodCall, obj=e.obj, name=e.name, args=args,
                                                  receiver_inout=e.receiver_inout), scopes, in_old)
            lifted = self._lifted(entry, args, 1, scopes, e)
            if lifted is not None:
                return self._replace(e, self._new(e, MethodCall, obj=e.obj, name=lifted[0], args=lifted[1],
                                                  receiver_inout=e.receiver_inout), scopes, in_old)
            inout_prefix = None
            if mode == "inout":
                if not isinstance(e.obj, (Var, Index, Field, TupleIndex)):
                    self.error(ErrorCode.E202_NOT_A_PLACE,
                               f"'{e.name}' changes what it is called on, and this is not a variable", e.obj,
                               suggested_fix="call it on a 'var', one of its fields or one of its elements")
                root = self._place_root(e.obj, scopes)
                if root is None:
                    self.error(ErrorCode.E202_NOT_A_PLACE,
                               f"'{e.name}' changes what it is called on, and this is no variable", e.obj)
                root_decl, root_name = root
                if not self.now.mutable.get(root_decl, False):
                    self.error(ErrorCode.E203_IMMUTABLE_PLACE,
                               f"'{e.name}' changes '{root_name}', which cannot be changed here",
                               e.obj,
                               suggested_fix=self._how_to_change(root_name))
                inout_prefix = (root_decl, e.obj, root_name)
            else:
                if e.receiver_inout:
                    self.error(ErrorCode.E210_BAD_CALL,
                               f"'{e.name}' does not change what it is called on", e,
                               suggested_fix=f"declare it as 'mut fn {e.name}(...)' or drop 'mut'")
            self._check_args_against(sym.canonical, e.args, entry["param_types"][1:],
                                     entry["param_modes"][1:], scopes,
                                     inout_root_prefix=inout_prefix,
                                     read_roots=[(d, e.obj, n) for d, n in self._roots_in_expr(e.obj, scopes)]
                                     if owned else ())
            self.tf.method_calls[e.node_id] = {
                "callee": sym.canonical, "self_mode": mode, "receiver_type": obj_t,
            }
            ret = entry["return_type"] if entry["return_type"] is not None else "void"
            return self._store(e, ret)
        ve = vec_elem(obj_t)
        if ve is not None:
            return self._check_vec_method(e, ve, scopes)
        sl = slice_elem(obj_t)
        if sl is not None:
            if e.name == "__slice":
                return self._check_slice_like_method(e, sl, scopes)
            if e.name in ("first", "last"):
                if e.args or e.receiver_inout:
                    self.error(ErrorCode.E210_BAD_CALL, f".{e.name}() takes no arguments", e)
                opt_t = made("Option", sl)
                self.tf.builtin_calls[e.node_id] = {"kind": "slice_" + e.name, "elem": sl, "opt_type": opt_t}
                return self._store(e, opt_t)
            if e.name in ("fill", "copy_from_slice") and self.owns(sl):
                self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f".{e.name}() copies elements, and these own memory", e)
            if e.name in ("swap", "fill", "copy_from_slice"):
                self._mutable_receiver_prefix(e, scopes, f"Slice.{e.name}()")
                if e.name == "swap":
                    if len(e.args) != 2:
                        self.error(ErrorCode.E210_BAD_CALL, "swap() takes two positions", e)
                    self._check_usize_arg(e.args[0], scopes, "swap index i", position=True)
                    self._check_usize_arg(e.args[1], scopes, "swap index j", position=True)
                elif e.name == "fill":
                    if len(e.args) != 1:
                        self.error(ErrorCode.E210_BAD_CALL, "fill() takes one value", e)
                    vt = self.check_expr(e.args[0], scopes, expected=sl)
                    if vt != sl:
                        self.error(ErrorCode.E204_TYPE_MISMATCH, f"the list holds {sl}, and this is {vt}", e.args[0])
                else:
                    if len(e.args) != 1:
                        self.error(ErrorCode.E210_BAD_CALL, "copy_from_slice() takes one list", e)
                    st = self.check_expr(e.args[0], scopes, expected=made("Slice", sl))
                    if st != made("Slice", sl):
                        self.error(ErrorCode.E204_TYPE_MISMATCH,
                                   f"the list holds {sl}, and this is {st}", e.args[0])
                self.tf.builtin_calls[e.node_id] = {"kind": "slice_" + e.name, "elem": sl}
                return self._store(e, "void")
            self._no_method(e, obj_t)
        if obj_t == ARENA_TYPE:
            return self._check_arena_method(e, scopes)
        obj_t = self._final_type(e.obj)  # a written number took the type of the one it is compared with
        which, count, returned = NUMBER_METHODS.get(e.name, (None, 0, None))
        if which is None or obj_t not in NUM_TYPES or which == "int" and obj_t in FLOAT_TYPES:
            self._no_method(e, obj_t)
        if len(e.args) != count:
            self.error(ErrorCode.E210_BAD_CALL, f".{e.name}() takes {'another number' if count else 'nothing between its parentheses'}", e,
                       suggested_fix=f"write '{render(e.obj)}.{e.name}({'other' * count})'")
        for arg in e.args:
            t = self.check_expr(arg, scopes, expected=obj_t)
            if t != obj_t:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f".{e.name}() needs another {obj_t}, got {t}", arg)
        return self._store(e, returned or obj_t)

    def _check_call(self, e: Call, scopes, expected=None) -> str:
        name = e.name
        special = library.check(self,e,scopes)
        if special is not None:
            return special
        if name == "split_at" and not self._is_function(name):
            self.error(ErrorCode.E210_BAD_CALL,
                       "split_at() gives two parts, and both need a name", e,
                       suggested_fix="write 'let (left, right) = split_at(mut value, mid)'")
        written, _, method = name.rpartition("::")
        if is_a(written, "Vec"):
            targ = args_of(self.validate_type(written, e))[0]
            if method not in ("new", "with_capacity"):
                self.error(ErrorCode.E210_BAD_CALL,
                           f"Vec[{targ}] has no constructor '{method}' "
                           f"(available: new, with_capacity)", e,
                           suggested_fix=f"write '[]' for an empty list, or 'Vec[{targ}].with_capacity(n)'")
            if method == "new":
                if e.args:
                    self.error(ErrorCode.E210_BAD_CALL, f"Vec[{targ}].new() takes no arguments", e)
            else:
                if len(e.args) != 1:
                    self.error(ErrorCode.E210_BAD_CALL,
                               f"Vec[{targ}].with_capacity(n) takes one number", e)
                if isinstance(e.args[0], InOutArg):
                    self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong in front of a number", e.args[0])
                self._check_usize_arg(e.args[0], scopes, "capacity")
            self.tf.builtin_calls[e.node_id] = {"kind": "vec_new", "elem": targ, "has_capacity": method == "with_capacity"}
            return self._store(e, made("Vec", targ))
        if name in ("Arena::new", "Arena::with_capacity"):
            method = name.split("::", 1)[1]
            if method == "new":
                if e.args:
                    self.error(ErrorCode.E210_BAD_CALL, "Arena.new() takes no arguments", e)
            else:
                if len(e.args) != 1:
                    self.error(ErrorCode.E210_BAD_CALL, "Arena.with_capacity(bytes) takes one number", e)
                if isinstance(e.args[0], InOutArg):
                    self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong in front of a number", e.args[0])
                self._check_usize_arg(e.args[0], scopes, "Arena capacity")
            self.tf.builtin_calls[e.node_id] = {
                "kind": "arena_new", "has_capacity": method == "with_capacity",
            }
            return self._store(e, ARENA_TYPE)
        info = scopes.lookup(e.name)
        if info is not None and info.type == CLOSURE:
            return self._call_closure(e, self._closure_of(self._new(e, Var, name=e.name), scopes, len(e.args)),
                                      scopes, expected)
        if e.name == "old":
            self.error(ErrorCode.E214_OLD_OUTSIDE_ENSURE,
                       "old(...) stands only in 'ensure'", e)
        # Indirect call through a C-ABI function pointer variable/parameter: cb(a, b)
        cb_info = scopes.lookup(e.name)
        if cb_info is not None and is_fn_ptr_type(cb_info.type):
            parsed = parse_fn_ptr_type(cb_info.type)
            ptypes, ret = parsed
            self._check_args_against(e.name, e.args, ptypes, ("",) * len(ptypes), scopes)
            self.tf.fn_ptr_calls[e.node_id] = {
                "kind": "indirect", "decl": cb_info.decl_id,
                "params": ptypes, "ret": ret,
            }
            return self._store(e, ret)
        # Extern "C" function call
        try:
            of_c = self.ns.c_function(self.current_module, e.name)
        except ResolutionError as exc:
            self._res_err(exc, e)
        if of_c is not None:
            symbol = of_c.symbol or of_c.name
            ex = self.externs[symbol]
            if of_c.variadic or any(any(p in t for p in ("RawPtr", "CPtr[", "CMutPtr[")) for t in (*ex["param_types"], ex["return_type"] or "")):
                self.require_unsafe(e)
            count = len(ex["param_types"])
            self._check_args_against(e.name, e.args[:count] if of_c.variadic else e.args, ex["param_types"], ex["param_modes"], scopes, to_c=True)
            for arg in e.args[count:]:
                self._one_more(arg, scopes)
            self.tf.extern_calls[e.node_id] = symbol
            ret = ex["return_type"] if ex["return_type"] is not None else "void"
            return self._store(e, ret)
        try:
            generic = self._generic(e.name)
            if generic and ("::" in generic[1] or not self.ns._names_type(generic[0], generic[1])):
                variant = generic[1].partition("::")[2]
                found = self._resolve_generic(e, generic, scopes, expected)
                resolved = ("enum", found, variant) if variant else ("function", found)
            else:
                resolved = self.ns.resolve_call(self.current_module, e.name, e)
        except ResolutionError as exc:
            self._res_err(exc, e)
        if resolved[0] == "enum":
            _, canonical, variant = resolved
            tsym = self.ns.type_symbols[canonical]
            idx = next(i for i, v in enumerate(tsym.node.variants) if v.name == variant)
            payload = self.enums[canonical][idx][1]
            if len(e.args) != len(payload):
                self.error(ErrorCode.E210_BAD_CALL,
                           f"{e.name} holds {len(payload)} value(s), got {len(e.args)}", e)
            for arg, ptype in zip(e.args, payload):
                if isinstance(arg, InOutArg):
                    self.error(ErrorCode.E210_BAD_CALL, "'mut' does not belong here: the variant keeps the value itself", arg)
                t = self.check_expr(arg, scopes, expected=ptype)
                if t != ptype:
                    self.error(ErrorCode.E204_TYPE_MISMATCH, f"the variant holds {ptype}, and this is {t}", arg)
            self.tf.enum_inits[e.node_id] = {
                "enum": canonical, "variant": variant,
                "variant_index": idx, "payload": payload,
            }
            return self._store(e, canonical)
        canonical = resolved[1]
        entry = self.entries.get(canonical)
        if entry is None:
            self.error(ErrorCode.E210_BAD_CALL, f"unknown function '{e.name}'", e)
        if "refused" in entry:
            self.diagnostics += entry["refused"]
            raise _Abort
        args = self._arranged(e.args, entry["ast"].params, e, entry)
        if args is not e.args:
            name = f"{self.ns.tag(entry['module_id'])}::{entry['ast'].name}" if generic and "::" not in e.name else e.name
            ordered = self._ordered_call(e, args, expected=entry["param_types"])
            if ordered is not None:
                lets, new_args, _receiver = ordered
                call = self._new(e, Call, name=name, args=new_args)
                if lets:
                    return self._replace(e, self._block(e, lets, call), scopes, expected=expected)
                return self._replace(e, call, scopes, expected=expected)
            return self._replace(e, self._new(e, Call, name=name, args=args), scopes, expected=expected)
        lifted = self._lifted(entry, args, 0, scopes, e)
        if lifted is not None:
            name = f"{self.ns.tag(entry['module_id'])}::{lifted[0]}"
            return self._replace(e, self._new(e, Call, name=name, args=lifted[1]), scopes, expected=expected)
        self._check_args_against(e.name, e.args, entry["param_types"],
                                 entry["param_modes"], scopes)
        self.tf.call_targets[e.node_id] = canonical
        ret = entry["return_type"] if entry["return_type"] is not None else "void"
        return self._store(e, ret)

    def _pointer_for_c(self, arg, want, scopes):
        """C looks at a text or a list through a pointer to its first item, and writes to a variable through a pointer to it."""
        def rather(name, *args, obj=None):
            new = self._new(arg, MethodCall, obj=obj, name=name, args=()) if obj is not None else self._new(arg, Call, name=name, args=args)
            return self._replace(arg, new, scopes)
        elem = args_of(want)[0] if want != "RawPtr" else None
        given = arg

        def take_its_numbers(e, t):
            """Numbers whose type nobody has said are of the kind that C wants."""
            if elem in NUM_TYPES and elem != (list_elem(t) or t):
                self._learn(e, made("Vec", elem) if list_elem(t) else elem)
        if isinstance(arg, InOutArg):
            t = self.check_expr(arg.expr, scopes)
            take_its_numbers(arg.expr, t)
            t = rather("as_mut_ptr", obj=arg.expr) if list_elem(t) else rather("ffi::addr_of_mut", arg)
        else:
            items = elem and isinstance(arg, Call) and arg.name in ("__list", "__repeat")
            t = self.check_expr(arg, scopes, expected=made("Vec", elem) if items else want)
            if t in ("Str", "String") and want in ("CPtr[u8]", "CPtr[i8]"):
                t = rather("ffi::text", arg)
            elif t != want and list_elem(t) and not is_a(want, "CMutPtr"):
                take_its_numbers(arg, t)
                kept = None if is_place(self._final(arg)) or not own_elem(t) else self._name_temporary(arg, t, scopes)
                if kept is None:
                    t = rather("as_ptr", obj=arg)
                else:
                    given = self.now.frames[-1].swaps[arg.node_id] = self._new(arg, MethodCall, obj=kept, name="as_ptr", args=())
                    t = self.check_expr(given, scopes)
            elif want == made("CPtr", t):
                t = rather("ffi::addr_of", arg)
        if t != want and is_ptr(t) and (want == "RawPtr" or t != "RawPtr" and (is_a(want, "CPtr") or is_a(t, "CMutPtr")) and (
                args_of(t) == args_of(want) or {*args_of(t), *args_of(want)} <= {"u8", "i8"})):
            t = self._cast(given, want)
        if t != want:
            fix = f"write 'mut {render(arg)}': C may write to it" if is_a(want, "CMutPtr") and not is_ptr(t) and is_place(arg) else None
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"this parameter takes {want}, got {t}", arg, suggested_fix=fix)

    def _one_more(self, arg, scopes):
        """An argument in the place of '...': C widens small numbers there."""
        t = "RawPtr" if isinstance(arg, InOutArg) else self.check_expr(arg, scopes, expected="RawPtr" if render(arg) == "None" else None)
        if isinstance(arg, InOutArg) or t in ("Str", "String"):
            self._pointer_for_c(arg, "CPtr[u8]" if t != "RawPtr" else t, scopes)
        elif t in ("f32", "bool", "i8", "u8", "i16", "u16"):
            self._replace(arg, self._new(arg, Cast, expr=arg, type="f64" if t == "f32" else "i32"), scopes)
        elif not (is_ptr(t) or is_fn_ptr_type(t) or t in PRIMITIVES and self._ffi_type(t)):
            self.error(ErrorCode.E204_TYPE_MISMATCH, f"C takes numbers, texts and pointers in the place of '...', not {t}", arg)

    # ---- places / roots ----
    def _in_constant(self, e) -> bool:
        return self.tf.builtin_calls.get(owner(e).node_id, {}).get("kind") == "constant"

    def _place_root(self, e, scopes):
        first = owner(e, lambda call: call.name == "as_mut_slice"
                      and self.tf.builtin_calls.get(call.node_id, {}).get("full")) if not isinstance(e, InOutArg) else e
        info = scopes.lookup(first.name) if isinstance(first, Var) else None
        return (info.decl_id, info.name) if info is not None else None

    def _roots_in_expr(self, e, scopes) -> set[tuple[int, str]]:
        """The variables that `e` looks at."""
        out = set()

        def see(node):
            root = self._place_root(node, scopes) if isinstance(node, (Var, Index, Field, TupleIndex)) else None
            if root is not None:
                out.add(root)
        self._outer(e, see, scopes)
        return out

    def _proven_index_var(self, expr):
        """Return the base Var if `expr` (usize) is guaranteed <= Var (e.g. i, i >> k, i / k, i & m)."""
        cur = expr
        while True:
            if isinstance(cur, Var):
                return cur
            if isinstance(cur, Binary) and cur.op in (">>", "&", "/"):
                if cur.op == "/":
                    if not (isinstance(cur.right, Lit) and isinstance(cur.right.value, int)
                            and not isinstance(cur.right.value, bool) and cur.right.value >= 1):
                        return None
                cur = cur.left
                continue
            return None

    def _mark_index_proof(self, idx_node: Index, scopes):
        if not self.now.loop_facts:
            return
        base, index = idx_node.obj, idx_node.index
        ivar = self._proven_index_var(index)
        if ivar is None:
            return
        iinfo = scopes.lookup(ivar.name)
        if iinfo is None:
            return
        base_key = None
        if isinstance(base, Var):
            binfo = scopes.lookup(base.name)
            if binfo is None:
                return
            if list_elem(binfo.type) is not None:
                base_key = binfo.decl_id
        if base_key is None:
            return
        for fact in self.now.loop_facts:
            vdecl, sdecl = fact
            if iinfo.decl_id != vdecl:
                continue
            if base_key == sdecl or self._same_length(base_key, sdecl):
                self.tf.bounds_proven.add(idx_node.node_id)
                self.tf.bounds_evidence[idx_node.node_id] = {
                    "rule": "loop_range_bounds",
                    "rule_version": 1,
                    "loop_var": ivar.name,
                    "loop_range": "0..<len",
                    "index_expr": render(index),
                    "index_relation": "direct" if isinstance(index, Var) else "derived_upper_bound",
                    "sequence": base.name,
                    "length_relation": "same_sequence" if base_key == sdecl else "equal_length_chain",
                }
                return

    def _same_length(self, a: int, b: int) -> bool:
        """Transitive reachability over `equal_lengths` (so a.len == b.len and b.len == c.len proves a.len == c.len)."""
        seen, todo = {a}, [a]
        while todo:
            cur = todo.pop()
            for x, y in self.now.equal_lengths:
                nxt = y if x == cur else x if y == cur else None
                if nxt == b:
                    return True
                if nxt is not None and nxt not in seen:
                    seen.add(nxt)
                    todo.append(nxt)
        return False
