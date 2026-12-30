"""Building core Kaelo in place of a short form: new nodes, hidden variables, small blocks."""
from __future__ import annotations


from core.tree import Call, ExprStmt, Field, ForStmt, IfExpr, IfStmt, Index, LetStmt, Lit, MethodCall, Node, TupleIndex, Var, operands, replace, walk
from core.templates import KNOWN, known
from core.types import is_a
from sema.common import is_borrow_type
from sema.owners.places import is_place

TEXT = ("Str", "String")


def has_call(e) -> bool:
    return isinstance(e, (Call, MethodCall)) or any(has_call(x) for x in operands(e))


def names_in(e) -> set[str]:
    return {x.name for x in walk(e) if isinstance(x, Var)}


class _RewriteMixin:
    def _again(self, tree, names=None):
        """A copy of `tree` that is checked on its own; `names` maps variables to what replaces them."""
        if isinstance(tree, tuple):
            return tuple(self._again(x, names) for x in tree)
        if not isinstance(tree, Node):
            return tree
        if names and isinstance(tree, Var) and tree.name in names:
            return self._again(names[tree.name])
        values = {k: self._again(v, names) for k, v in tree.__dict__.items() if k != "span" and k != "node_id"}
        if names and isinstance(tree, Call) and isinstance(names.get(tree.name), Var):
            values["name"] = names[tree.name].name
        return self._new(tree, type(tree), **values)

    def _var(self, at, name):
        return self._new(at, Var, name=name)

    def _empty(self, at, typ, *room):
        """A new list, map or set of the canonical type `typ`."""
        return self._new(at, Call, name=f"{known(typ)}::{'with_capacity' if room else 'new'}", args=room)

    def _hidden(self, at, kind) -> str:
        return f"__{kind}{self._var(at, '').node_id}"

    def _bind(self, at, kind, value, mutable=False, typ=None):
        """(name, let statement)"""
        name = self._hidden(at, kind)
        return name, self._new(at, LetStmt, name=name, mutable=mutable, type_ann=typ and KNOWN + typ, value=value)

    def _changed_by(self, later, e) -> bool:
        """Whether `later`, which runs before `e` is read once more, may change what `e` reads."""
        changed = set().union(*map(self._changes, later))
        return bool(changed) and (not names_in(e).isdisjoint(changed) or any(isinstance(x, Index) for x in walk(e)))  # an item may have two names

    def _read_late(self, e, later) -> bool:
        """What stands further left is read first. If `later` gets a variable in front of the whole and changes what `e` reads, `e`
        needs one too. Only a copy can have one: for a value that owns something, the ownership check refuses the change (`_out_of_turn`)."""
        typ = self.tf.expr_types.get(e.node_id, "")
        return bool(later) and not self.owns(typ) and not is_borrow_type(typ) and self._changed_by(later, e)

    def _named(self, e, lets, typ=None, later=()):
        """`e` if it can be read twice; otherwise a new variable for it, declared in `lets`. `later` gets one after it."""
        if not self._read_late(e, later) and (is_place(e) or isinstance(e, Lit)) and not (isinstance(e, Var) and e.name == "None"):
            e = self._fixed(e, lets, later)
            if not has_call(e):
                return e
        name, let = self._bind(e, "value", e, typ=typ)
        lets.append(let)
        return self._var(e, name)

    def _fixed(self, place, lets, later):
        """`place`, to be used more than once: an index that calls something, or that `later` changes, is computed once, in front of
        the whole. `later` is everything that runs before the last use."""
        if not isinstance(place, (Field, TupleIndex, Index)):
            return place
        obj = self._fixed(place.obj, lets, later)
        if isinstance(place, Index) and (has_call(place.index) or self._changed_by(later, place.index)):
            name, let = self._bind(place, "at", self._new(place, MethodCall, obj=place.index, name="clone", args=()))
            lets.append(let)
            return self._new(place, Index, obj=obj, index=self._var(place, name))
        return place if obj is place.obj else replace(place, obj=obj, node_id=self._var(place, "").node_id)

    # A part of a value that has no name yet: `make().list[2]`, `m[f"{x}"].part`. The value, or the key, gets a
    # name in a block around the part. Whatever is done with that part goes into the block as well (`_inside`),
    # so the outermost expression has one block, nothing is computed twice and no whole value is copied.
    def _after(self, e, let, place):
        """`e` as { let; place }."""
        block = self._block(e, let if isinstance(let, tuple) else (let,), place)
        if is_place(place):
            self.now.places[block.node_id] = block
        return block

    def _inside(self, e):
        """`e`, a part of `e.obj` or a call of its method, within the block that names what `e.obj` is; None if it has a name."""
        block = self.now.places.get(self._final(e.obj).node_id)
        if block is None:
            return None
        return self._after(e, block.then_stmts, replace(e, obj=block.then_expr, node_id=self._new(e, Lit, value=0).node_id))

    def _of_named(self, e, typ, in_old=False):
        """The same as `_inside`, where `e.obj` is a value of type `typ` made on the spot: it gets a name and is freed after `e`."""
        inside = self._inside(e)
        if inside is None and (self.owns(typ) or is_a(typ, "Array")) and not is_place(self._final(e.obj)) and not in_old:
            name, let = self._bind(e, "owner", e.obj)
            inside = self._after(e, let, replace(e, obj=self._var(e, name), node_id=self._new(e, Lit, value=0).node_id))
        return inside

    def _number(self, at, value, suffix=None):
        return self._new(at, Lit, value=value, suffix=suffix)

    def _choose(self, at, test, yes, no):
        return self._new(at, IfExpr, test=test, then_stmts=(), then_expr=yes, else_stmts=(), else_expr=no)

    def _when(self, at, test, *stmts):
        return self._new(at, IfStmt, test=test, then_body=stmts, else_body=None)

    def _scope(self, at, stmts):
        return self._when(at, self._new(at, Lit, value=True), *stmts)

    def _do(self, at, obj, method, *args):
        return self._new(at, ExprStmt, expr=self._new(at, MethodCall, obj=obj, name=method, args=args))

    def _std(self, at, name, *args):
        return self._new(at, Call, name=f"$std::{name}", args=args)

    def _loop_over(self, at, var, iterable, *body):
        return self._new(at, ForStmt, var=var, mutable=False, iterable=iterable, body=body)

    def _become(self, stmt, new, scopes, return_type):
        """Statement `stmt` is checked, and compiled, as `new`."""
        self.now.rewrites[stmt.node_id] = [new]
        self.check_stmt(new, scopes, return_type)
