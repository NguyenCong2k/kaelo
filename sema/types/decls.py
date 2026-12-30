"""Type, struct, enum, signature, and function orchestration (Sema Pass 2a)."""
from __future__ import annotations
from core.layout import PRIMITIVES, flat_slot_len, in_memory, type_size_align
from syntax.display import readable, signature


from syntax import hints
from sema.names import library
from typing import Any

from core.tree import Call, EnumDecl, Function, NamedArg, Program, StructDecl, Var, render, walk, replace
from core.diagnostics import Diagnostic, ErrorCode
from syntax.types import shown
from core.flow import always_leaves
from sema.common import (
    ALLOWED_ATTRIBUTES, can_clone, ALLOWED_STRUCT_ATTRIBUTES, ARENA_TYPE, Checking, TypedFunction, TypedProgram,
    VarInfo, _Abort, _Scopes, is_borrow_type,
)
from sema.forms.adapt import FIRST_NODE_ID
from core.templates import KNOWN, fill
from core.types import (
    LIVE, args_of, is_a, is_fn_ptr_type, is_owned_type, is_ptr, is_shared, items_of, list_elem, made, parse_fn_ptr_type, slice_elem, split_tuple_types,
    type_node, vec_elem,
)
from sema.forms.params import READ, ReadParams
from sema.forms.receivers import Receivers
from sema.facts.effects import calls, check_uses
from sema.types.contracts import check_contract_clauses
from sema.facts.analysis import float_compares
from sema.names.namespace import ORDERED, Namespace, ResolutionError


RESERVED_TYPES = PRIMITIVES | {"range", "Arena", "Vec", "Slice", "Array"}
MAX_IN_PLACE = 64 * 1024  # bytes of a value that holds lists of fixed length: it lies on the stack
ELSEWHERE = "use '[T]' without a length for a long list: its items lie elsewhere"


class _DeclsMixin:
    def __init__(self, program: Program, namespace: Namespace,
                 extra_attributes: set[str] | None = None, memory=None):
        self.program = program
        self.memory = memory  # sema.memory.Memory, or None
        self.ns = namespace
        self.extra_attributes = set(extra_attributes) if extra_attributes else set()
        self.diagnostics: list[Diagnostic] = []
        self.structs: dict[str, tuple[tuple[str, str], ...]] = {}
        self.enums: dict[str, tuple[tuple[str, tuple[str, ...]], ...]] = {}
        self.struct_meta: dict[str, dict] = {}
        self.enum_meta: dict[str, dict] = {}
        self.struct_ast: dict[str, StructDecl] = {}
        self.enum_ast: dict[str, EnumDecl] = {}
        self.entries: dict[str, dict] = {}
        self.entry_order: list[str] = []
        self.read_params = ReadParams()
        self._lifts: dict[tuple, tuple] = {}  # see _lifted
        self._json_made: set[tuple] = set()  # (type, "read", "write" or "whole") made so far
        self._derivations: set[tuple] = set()  # (type, "show" or "equal") written so far
        self.externs: dict[str, dict] = {}
        self.current_module = "<root>"
        self._next_node = FIRST_NODE_ID
        self._new_ids: dict[tuple, int] = {}
        self._new_count: dict[int, int] = {}
        self._functions_known = False  # until then, what types bring along waits in _late
        self.unsettled: list[str] = []  # structs and enums that are new, or hold a type that is not declared yet
        self.settled: set[str] = set()  # types about which everything is known
        self.owning_structs: set[str] = set()
        self.ends: dict[str, str] = {}  # a struct with a `drop` -> that function
        self._fitting: set[str] = set()  # types that are not too large
        self._late: list = []
        self._fix = None  # (type, type, what to write) for the mismatch about to be reported

    # ---- diagnostics ----
    def error(self, code: str, message: str, node=None, span=None,
              clause: str | None = None, counterexample: Any = None,
              suggested_fix: str | None = None):
        message = readable(self.ns.as_written(message))
        if suggested_fix is None and self._fix and all(t in message for t in map(readable, self._fix[:2])):
            suggested_fix = self._fix[2]
        sp = span if span is not None else (node.span if node is not None else None)
        nid = node.node_id if node is not None else None
        self.diagnostics.append(Diagnostic(
            code, message, span=sp, node_id=nid, clause=clause,
            counterexample=counterexample, suggested_fix=suggested_fix))
        raise _Abort()

    def _res_err(self, exc: ResolutionError, node):
        self.error(exc.code, exc.message, node, counterexample=exc.counterexample,
                   suggested_fix=self._familiar(node) or exc.suggested_fix)

    def _familiar(self, node) -> str | None:
        """A fix for a name that is misspelled or comes from another language."""
        if isinstance(node, Call):
            name = node.name.rpartition("::")[2]
            known = self.ns.functions_by_module.get(self.current_module, ())
            near = hints.closest(name, known) if name not in known else None
            struct = self.ns.types_by_module.get(self.current_module, {}).get(name)
            if struct is not None and struct.kind == "struct":
                fields = [f.name for f in struct.node.fields if f.name != LIVE]
                named = zip(fields, [render(a.expr if isinstance(a, NamedArg) else a) for a in node.args] + ["..."] * len(fields))
                return f"write '{name} {{ {', '.join(f'{n}: {v}' for n, v in named)} }}'"
            return hints.say(hints.FUNCTIONS, node.name) or near and f"did you mean '{near}'?"
        return None

    def _diag_append(self, code, message, node=None, counterexample=None, suggested_fix=None):
        self.diagnostics.append(Diagnostic(
            code, message, span=node.span if node is not None else None,
            node_id=node.node_id if node is not None else None,
            counterexample=counterexample, suggested_fix=suggested_fix))

    # ---- declaration collection ----
    def _decl_id(self, node, name: str) -> int:
        """The id of a variable that has no node of its own; the same each time `node` is checked."""
        return self._made_id(node.node_id, name)

    def _struct_fields_allowed(self, t: str) -> bool:
        if is_a(t, "Array"):
            return self._struct_fields_allowed(args_of(t)[0])
        return (is_ptr(t) or is_fn_ptr_type(t) or t in PRIMITIVES or t in self.ns.type_symbols or t in ("String", "Rng") or is_shared(t) or is_a(t, "HashSet")
                or is_a(t, "Vec") or library.is_map(t) or split_tuple_types(t) is not None)

    def owns(self, t):
        return is_owned_type(t, self.owning_structs)

    def can_clone(self, t):
        return can_clone(t, self.structs, self.enums)

    def _collect_types(self, units) -> bool:
        # structs across all modules first
        for unit in units:
            mod = unit.unit_id
            prefix = self.ns.prefixes[mod]
            seen_raw: set[str] = set()
            for sd in unit.program.structs:
                canonical = prefix + sd.name
                if sd.name in RESERVED_TYPES:
                    self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                                      f"invalid struct name '{sd.name}'", sd)
                    continue
                if sd.name in seen_raw or canonical in self.structs or canonical in self.enums:
                    self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                                      f"duplicate type '{sd.name}' in module '{self.ns.module_label(mod)}'", sd)
                    continue
                seen_raw.add(sd.name)
                fields = []
                ok = True
                seen_fields: set[str] = set()
                sattrs = getattr(sd, "attributes", ()) or ()
                seen_sattrs: set[str] = set()
                for attr in sattrs:
                    if attr.name not in ALLOWED_STRUCT_ATTRIBUTES:
                        self._diag_append(ErrorCode.E220_BAD_ATTRIBUTE,
                                          f"unknown struct attribute '@{attr.name}'", attr,
                                          suggested_fix="only '@repr_c' is supported on struct declarations")
                        ok = False
                    if attr.name in seen_sattrs:
                        self._diag_append(ErrorCode.E220_BAD_ATTRIBUTE,
                                          f"duplicate struct attribute '@{attr.name}'", attr)
                        ok = False
                    seen_sattrs.add(attr.name)
                if not ok:
                    continue
                for f in sd.fields:
                    if f.name in seen_fields:
                        self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                                          f"duplicate field '{f.name}'", f)
                        ok = False
                        break
                    seen_fields.add(f.name)
                    try:
                        ftype = self.ns.resolve_type(mod, f.type, f)
                    except ResolutionError as exc:
                        self._diag_append(exc.code, exc.message, f,
                                          counterexample=exc.counterexample,
                                          suggested_fix=exc.suggested_fix)
                        ok = False
                        break
                    if not self._struct_fields_allowed(ftype):
                        self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE,
                                          f"struct field '{f.name}' has unsupported type '{ftype}' "
                                          f"(flat primitive field required; owned values stay in locals/params)", f,
                                          suggested_fix="use a primitive field or keep list/Arena as a local/parameter")
                        ok = False
                        break
                    fields.append((f.name, ftype))
                if ok:
                    self.structs[canonical] = tuple(fields) or (("__hidden", "u8"),)
                    self.unsettled.append(canonical)
                    self.struct_ast[canonical] = sd
                    self.struct_meta[canonical] = {
                        "is_pub": bool(sd.is_pub),
                        "repr_c": any(a.name == "repr_c" for a in sattrs),
                        "opaque": not sd.fields,  # from a C header that does not say what is in it
                        "module_id": mod, "raw_name": sd.name, "canonical": canonical,
                        "prefix": prefix, "node": sd,
                    }
        # enums across all modules
        for unit in units:
            mod = unit.unit_id
            prefix = self.ns.prefixes[mod]
            seen_raw = set()
            for ed in unit.program.enums:
                is_std_enum = is_a(ed.name, "Result", "Option")
                canonical = self.ns.types_by_module[mod][ed.name].canonical
                if is_std_enum and canonical in self.enums:
                    seen_raw.add(ed.name)
                    continue
                if ed.name in RESERVED_TYPES:
                    self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                                      f"invalid enum name '{ed.name}'", ed)
                    continue
                if ed.name in seen_raw or canonical in self.enums or canonical in self.structs:
                    self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                                      f"duplicate type '{ed.name}' in module '{self.ns.module_label(mod)}'", ed)
                    continue
                seen_raw.add(ed.name)
                variants = []
                ok = True
                seen_v: set[str] = set()
                for v in ed.variants:
                    if v.name in seen_v:
                        self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                                          f"duplicate variant '{v.name}'", v)
                        ok = False
                        break
                    seen_v.add(v.name)
                    payload = []
                    for ptype_raw in v.payload:
                        try:
                            ptype = self.ns.resolve_type(mod, ptype_raw, v)
                        except ResolutionError as exc:
                            self._diag_append(exc.code, exc.message, v,
                                              counterexample=exc.counterexample,
                                              suggested_fix=exc.suggested_fix)
                            ok = False
                            break
                        if self._struct_fields_allowed(ptype):
                            payload.append(ptype)
                        else:
                            self._diag_append(
                                ErrorCode.E216_UNSUPPORTED_TYPE,
                                f"enum variant payload '{v.name}' must be primitive or flat struct, got '{ptype}'",
                                v)
                            ok = False
                            break
                    if not ok:
                        break
                    variants.append((v.name, tuple(payload)))
                if ok and not variants and canonical not in self.ns.interface_of:
                    self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE,
                                      f"enum '{ed.name}' has no variants", ed)
                    ok = False
                if ok:
                    self.enums[canonical] = tuple(variants)
                    self.unsettled.append(canonical)
                    self.enum_ast[canonical] = ed
                    self.enum_meta[canonical] = {
                        "is_pub": bool(ed.is_pub), "module_id": mod,
                        "raw_name": ed.name, "canonical": canonical,
                        "prefix": prefix, "node": ed,
                    }
        active, done = set(), {}  # a type that was looked at now -> does it hold one that is not declared yet?

        def visit(t):
            """Whether `t` owns memory. False if that is not certain yet, because of a type inside that comes later."""
            if t in active:
                raise ValueError(t)
            if t in self.settled or t in done:
                return t not in done
            active.add(t)
            certain = True
            if t in self.structs:
                children = [ft for _, ft in self.structs[t]]
            elif t in self.enums:
                children = [ft for _, ps in self.enums[t] for ft in ps]
            else:
                children = args_of(t) if t.startswith("(") else args_of(t)[:1] if is_a(t, "Array") else ()
                certain = t not in self.ns.type_symbols
            for ft in children:
                certain = visit(ft) and certain
            ending = self.ns.methods_by_type.get(t, {}).get("drop")
            if ending:
                self.ends[t] = ending.canonical
            if ending or any(self.owns(ft) for ft in children):
                self.owning_structs.add(t)
            active.remove(t)
            if certain:
                self.settled.add(t)
            else:
                done[t] = True
            return certain

        names, self.unsettled = self.unsettled, []
        for name in names:
            try:
                visit(name)
            except ValueError:
                self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE, f"a {name} would hold another {name}, and so on without end",
                                  self.struct_ast.get(name) or self.enum_ast[name],
                                  suggested_fix=f"'{shown(name)}?' or '[{shown(name)}]' keeps the others elsewhere")
                break
            if too_large := self._too_large(name):
                self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE, too_large, self.struct_ast.get(name) or self.enum_ast[name],
                                  suggested_fix=ELSEWHERE)
            if self.struct_meta.get(name, {}).get("repr_c") and (
                    self.owns(name) or any(items_of(t) in ("i128", "u128") for _, t in self.structs[name])):
                self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE, f"invalid @repr_c layout {name}",
                                  self.struct_ast[name])
            if name not in self.settled:
                self.unsettled.append(name)
            for variant, payload in self.enums.get(name, ()):
                if variant not in ("Some", "Ok", "Err"):  # Option and Result hold anything
                    self.read_params.owned_parts.setdefault(variant, set()).update(i for i, t in enumerate(payload) if self.owns(t))
        return not self.diagnostics

    def _check_promises(self, units):
        """`struct Drink: Priced` has every function of Priced, the way that Priced writes it."""
        for unit in units:
            for d in (*unit.program.structs, *unit.program.enums):
                own = self.ns.types_by_module[unit.unit_id][d.name].canonical
                for name in d.interfaces:
                    module, raw = self.ns.interface(unit.unit_id, name)
                    face = self.ns.interfaces.get((module, raw))
                    if face is None:
                        if raw not in ORDERED:
                            self._diag_append(ErrorCode.E205_UNDEFINED_NAME, f"there is no interface '{name.replace('::', '.')}'", d,
                                              suggested_fix=f"write 'interface {raw} {{ ... }}', or import the file that does")
                        continue
                    if module != unit.unit_id and not face.is_pub:
                        self._diag_append(ErrorCode.E228_PRIVATE, f"interface '{raw}' is private to its file", d,
                                          suggested_fix=f"write 'pub interface {raw}' there")
                        continue
                    for m in face.methods:
                        self._check_promise(m, own, module, d, raw)

    def _check_promise(self, m, own, module, node, face):
        def meant(text):
            return self.ns.resolve_type(module, fill(text, {"Self": KNOWN + own}), node) if text else None
        entry = self.entries.get(f"{own}__{m.name}")
        try:
            wanted = [meant(p.type) for p in m.params[1:]], [p.mode for p in m.params], meant(m.return_type)
        except ResolutionError as exc:
            self._diag_append(exc.code, exc.message, m, suggested_fix=exc.suggested_fix)
            return
        has = entry and (list(entry["param_types"][1:]), [p.mode for p in entry["ast"].params][:len(m.params)], entry["return_type"])
        if has == wanted:
            return
        shape = ("mut " if m.params[0].mode else "") + f"fn {m.name}({', '.join(f'{p.name}: {shown(p.type)}' for p in m.params[1:])})" + (
            f" -> {shown(m.return_type)}" if m.return_type else "")
        name = self.ns.parts(own)[0]
        self._diag_append(ErrorCode.E233_INTERFACE_NOT_MET,
                          f"'{name}' promises {face}, but its '{m.name}' differs" if has else f"'{name}' promises {face}, but has no '{m.name}'",
                          entry["ast"] if has else node, suggested_fix=f"write '{shape} {{ ... }}' in '{name}'")

    def _add_entry(self, canonical: str, ast: Function, mod: str, is_method: bool = False,
                   receiver_type: str | None = None, self_mode: str | None = None):
        if canonical in self.entries:
            self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION,
                              f"duplicate function/method canonical name '{canonical}'", ast)
            return
        entry = {
            "canonical": canonical, "ast": ast, "module_id": mod,
            "is_pub": bool(ast.is_pub), "is_method": is_method,
            "receiver_type": receiver_type, "self_mode": self_mode,
        }
        self.entries[canonical] = entry
        self.entry_order.append(canonical)

    def _collect_functions(self, units):
        for unit in units:
            mod = unit.unit_id
            prefix = self.ns.prefixes[mod]
            for fn in unit.program.functions:
                self._add_entry(prefix + fn.name, fn, mod)
            for impl in getattr(unit.program, "impls", ()):
                try:
                    tsym = self.ns.resolve_impl_target(mod, impl.target, impl)
                except ResolutionError:
                    continue  # already reported by Namespace pass
                if tsym.module_id != mod:
                    continue
                for m in impl.methods:
                    self_mode = m.params[0].mode if m.params else None
                    self._add_entry(tsym.canonical + "__" + m.name, m, mod,
                                    is_method=True, receiver_type=tsym.canonical,
                                    self_mode=self_mode)

    def _called(self, module, name):
        """The function or the template that a call in this module means, or None: one of the library."""
        try:
            return self.ns.resolve_function(module, name).canonical
        except ResolutionError:
            pass
        try:
            found = self.ns.template(module, name)
        except ResolutionError:  # it is private there
            return None
        return self._template_key(*found) if found else None

    @staticmethod
    def _template_key(module, name):
        return f"{module}::{name}[]"  # no function has such a name

    def _templates(self):
        """What `_read_key` gives, for every function with type parameters. An instance is made when a call needs it, often after the
        function that calls it was looked at: until then the template says what it keeps, which is the same for all types."""
        for unit in self.ns.units:
            made = unit.program.generics
            for name, decl in made.declared.items():
                if isinstance(decl, Function):
                    yield decl, ("function", self._template_key(unit.unit_id, name)), Receivers(self.ns, unit.unit_id, decl, None)
            for name, impl in made.methods.items():
                for fn in impl.methods:
                    yield fn, ("method", ((unit.unit_id, name), fn.name)), Receivers(self.ns, unit.unit_id, fn, name)

    def _read_key(self, entry):
        """(function, kind and name by which calls find it, what is known of its variables). The instances of a type count as one."""
        fn, key = entry["ast"], ("function", entry["canonical"])
        if entry["is_method"]:
            symbol = self.ns.type_symbols[entry["receiver_type"]]
            key = "method", ((symbol.module_id, symbol.made[0] if symbol.made else symbol.raw), fn.name)
        return fn, key, self._receivers(entry)

    def _receivers(self, entry) -> Receivers:
        if "receivers" not in entry:
            own = entry["receiver_type"]
            entry["receivers"] = Receivers(self.ns, entry["module_id"], entry["ast"], own and KNOWN + own)
        return entry["receivers"]

    def _parameter_mode(self, entry, i: int, param, typ: str) -> str:
        reads = param.mode == "" and self.owns(typ) and self.read_params.is_read(self._read_key(entry), i)
        return READ if reads else param.mode

    def _resolve_signatures(self, names, templates=()) -> bool:
        """Types and modes of the parameters of these functions."""
        self.read_params.add([*templates, *(self._read_key(self.entries[n]) for n in names)], self._called)
        for canonical in names:
            entry = self.entries[canonical]
            fn = entry["ast"]
            mod = entry["module_id"]
            param_types = []
            param_modes = []
            ok = True
            for p in fn.params:
                if p.type == "__SELF__":
                    pt = entry["receiver_type"]
                else:
                    try:
                        pt = self.ns.resolve_type(mod, p.type, p)
                    except ResolutionError as exc:
                        self._diag_append(exc.code, exc.message, p,
                                          counterexample=exc.counterexample,
                                          suggested_fix=exc.suggested_fix)
                        ok = False
                        break
                if p.mode not in ("", "inout"):
                    self._diag_append(ErrorCode.E104_INVALID_SYNTAX,
                                      f"unknown parameter mode '{p.mode}'", p)
                    ok = False
                    break
                param_types.append(pt)
                param_modes.append(self._parameter_mode(entry, len(param_modes), p, pt))
            if not ok:
                continue
            ret_t = None
            if fn.return_type is not None:
                try:
                    ret_t = self.ns.resolve_type(mod, fn.return_type, fn)
                except ResolutionError as exc:
                    self._diag_append(exc.code, exc.message, fn,
                                      counterexample=exc.counterexample,
                                      suggested_fix=exc.suggested_fix)
                    continue
            if ret_t is not None and is_borrow_type(ret_t):
                item = slice_elem(ret_t)
                self._diag_append(ErrorCode.E231_VIEW_RETURNED,
                                  f"'{fn.name}' cannot return the view {ret_t}: what it looks at may end first", fn,
                                  counterexample={"function": canonical, "return_type": ret_t},
                                  suggested_fix=f"write '-> [{item}]' and return a copy: 'v.to_vec()'" if item else
                                  "return a copy: 'x.clone()'")
                continue
            if any(a.name == "export_c" for a in fn.attributes):
                wrong = next((t for t in (*param_types, ret_t) if t is not None and not self._ffi_type(t)), None)
                if wrong:
                    part = slice_elem(wrong) or wrong
                    self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE, f"C cannot take or give a {wrong}, as '{fn.name}' does", fn,
                                      suggested_fix=f"write '@repr_c' before 'struct {self.struct_meta[part]['raw_name']}'"
                                      if part in self.structs and not self.owns(part) and not self.struct_meta[part]["repr_c"] else
                                      f"write 'Slice[{vec_elem(wrong)}]': the caller keeps the list" if vec_elem(wrong) and wrong in param_types else
                                      "C knows numbers, bool, 'Slice[T]', a '@repr_c' struct, which may hold a '[T; 16]', pointers and functions")
                    continue
            entry["param_types"] = tuple(param_types)
            entry["param_modes"] = tuple(param_modes)
            if entry["is_method"] and param_modes:
                entry["self_mode"] = param_modes[0]
            entry["return_type"] = ret_t
        return not self.diagnostics

    def _collect_externs(self) -> bool:
        for unit in self.ns.units:
            mod = unit.unit_id
            for ex in getattr(unit.program, "externs", ()):
                ptypes, pmodes = [], []
                ok = True
                for p in ex.params:
                    try:
                        pt = self.ns.resolve_type(mod, p.type, p)
                    except ResolutionError as exc:
                        self._diag_append(exc.code, exc.message, p,
                                          counterexample=exc.counterexample,
                                          suggested_fix=exc.suggested_fix)
                        ok = False
                        break
                    ptypes.append(pt)
                    pmodes.append(p.mode)
                if not ok:
                    continue
                ret_t = None
                if ex.return_type is not None:
                    try:
                        ret_t = self.ns.resolve_type(mod, ex.return_type, ex)
                    except ResolutionError as exc:
                        self._diag_append(exc.code, exc.message, ex)
                        continue
                for t in ptypes + ([ret_t] if ret_t else []):
                    if not self._ffi_type(t):
                        self._diag_append(ErrorCode.E216_UNSUPPORTED_TYPE,
                                          f"unsupported extern C type '{t}'", ex)
                        ok = False
                if not ok:
                    continue
                says = {"ast": ex, "param_types": tuple(ptypes), "param_modes": tuple(pmodes), "return_type": ret_t,
                        "variadic": ex.variadic, "through": ex.through}
                known = self.externs.setdefault(ex.symbol or ex.name, says)
                if any(known[k] != says[k] for k in says if k not in ("ast", "through")):
                    self._diag_append(ErrorCode.E217_DUPLICATE_DEFINITION, f"the C function '{ex.name}' is declared in two ways", ex,
                                      suggested_fix=f"write it as in {known['ast'].span.file}, line {known['ast'].span.line}")
        return not self.diagnostics

    def _is_opaque(self, t) -> bool:
        return self.struct_meta.get(t, {}).get("opaque", False)

    def _not_opaque(self, t, node):
        if self._is_opaque(t):
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"only C knows what is in a '{shown(t)}', so there are no values of it here", node,
                       suggested_fix=f"hold a pointer to it: 'CMutPtr[{shown(t)}]'")

    def _ptr_element(self, t):
        """Whether C and Kaelo agree on what lies behind a CPtr[t]."""
        return self.struct_meta[t]["repr_c"] if t in self.structs else (t in PRIMITIVES or is_ptr(t) or is_fn_ptr_type(t)) and self._ffi_type(t)

    def _ffi_type(self, t):
        if is_ptr(t):
            return t == "RawPtr" or self._ptr_element(args_of(t)[0])
        if t in PRIMITIVES:
            return t not in ("i128", "u128")
        if t in self.structs:
            return self.struct_meta[t]["repr_c"] and not self._is_opaque(t) and all(
                self._ffi_type(ft) and not slice_elem(ft) for ft in (items_of(ft) for _, ft in self.structs[t]))
        if slice_elem(t):
            return self._ffi_type(slice_elem(t)) and not slice_elem(slice_elem(t))
        sig = parse_fn_ptr_type(t)  # C passes a struct in another way than Kaelo, and nothing stands between them here
        return bool(sig and all(self._ffi_type(pt) and pt not in self.structs for pt in sig[0])
                    and (sig[1] == "void" or self._ffi_type(sig[1]) and sig[1] not in self.structs))

    # ---- orchestrator ----
    def check(self) -> tuple[TypedProgram | None, list[Diagnostic]]:
        try:
            if not self._collect_types(self.ns.units):
                return None, self.diagnostics
            self._take_fresh()
        except _Abort:
            return None, self.diagnostics
        try:
            self.constants = self.ns.constants
            self.constants.check()
        except ResolutionError as exc:
            self._diag_append(exc.code, exc.message, exc.at)
            return None, self.diagnostics
        self._collect_functions((*self.ns.units, *self._late))
        if self.diagnostics:
            return None, self.diagnostics
        self._functions_known = True
        if self.diagnostics or not self._resolve_signatures(list(self.entry_order), self._templates()) or not self._collect_externs():
            return None, self.diagnostics
        try:
            self._take_fresh()
        except _Abort:
            return None, self.diagnostics
        self._check_promises(self.ns.units)
        if self.diagnostics:
            return None, self.diagnostics
        typed: dict[str, TypedFunction] = {}
        order: list[str] = []
        todo = [name for name in self.entry_order if not self.entries[name].get("lazy")]
        if self.memory:
            self.memory.look(self)
        for canonical in todo:
            entry = self.entries[canonical]
            if self.memory:
                entry["before"] = self.memory.before(canonical)
            try:
                tf = self._check_with_inference(entry)
            except _Abort:
                continue
            typed[canonical] = tf
            order.append(canonical)
            for name in (*calls(tf), *self.ends.values()):
                if self.entries[name].pop("lazy", False):  # an instance that is really used
                    todo.append(name)
        checked = TypedProgram(
            self.program, typed, dict(self.structs), dict(self.enums),
            function_order=tuple(order), struct_meta=dict(self.struct_meta),
            enum_meta=dict(self.enum_meta), namespace=self.ns,
            externs=dict(self.externs), owning_structs=self.owning_structs, ends=self.ends)
        self.diagnostics += check_uses(checked)
        return (None, self.diagnostics) if self.diagnostics else (checked, [])

    # ---- types ----
    def validate_type(self, typ: str, node) -> str:
        try:
            resolved = self.ns.resolve_type(self.current_module, typ, node)
            self._take_fresh()
            self._ensure_type(resolved, node)
        except ResolutionError as exc:
            self._res_err(exc, node)
        return self._usable_type(resolved, node)

    def _usable_type(self, resolved: str, node) -> str:
        """The canonical type `resolved`, if values of it can exist."""
        self._not_opaque(resolved, node)
        self._fits_in_place(resolved, node)
        if list_elem(resolved) == "void":
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"{resolved} would hold values that do not exist", node)
        if (is_a(resolved, "Mutex", "Channel", "Vec", "Array", "HashSet", "HashMap", "Option", "Result")):
            if is_borrow_type(resolved):
                self.error(ErrorCode.E230_VIEW_KEPT,
                           f"'{resolved}' cannot store borrowed data", node,
                           suggested_fix="store the text or the list itself")
        if (is_ptr(resolved) or resolved in PRIMITIVES or resolved in self.structs or resolved in self.enums
                  or resolved in (ARENA_TYPE, "String", "Str", "Rng") or is_shared(resolved) or is_a(resolved, "HashSet")
                  or library.is_map(resolved)):
            return resolved
        tup = split_tuple_types(resolved)
        if tup is not None:
            checked = [self._usable_type(et, node) for et in tup]
            return made("tuple", *checked)
        if is_fn_ptr_type(resolved):
            parsed = parse_fn_ptr_type(resolved)
            if parsed is not None:
                ptypes, ret = parsed
                cparams = [self._usable_type(pt, node) for pt in ptypes]
                if ret == "void":
                    return f"fn({', '.join(cparams)})"
                cret = self._usable_type(ret, node)
                return f"fn({', '.join(cparams)}) -> {cret}"
        elem = slice_elem(resolved)
        if elem is not None:
            if elem in PRIMITIVES or elem in self.structs:
                return resolved
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE,
                       f"a list cannot hold '{elem}'", node)
        ve = list_elem(resolved)
        if ve is not None:
            if is_a(resolved, "Array"):
                self._usable_type(ve, node)
            if self._struct_fields_allowed(ve):
                return resolved
            self.error(ErrorCode.E216_UNSUPPORTED_TYPE,
                       f"a list cannot hold '{ve}'", node)
        self.error(ErrorCode.E216_UNSUPPORTED_TYPE, f"type '{resolved}' is not supported", node)

    def _fits_in_place(self, typ, node):
        """Of the type of every value, whether it is written or not."""
        if typ not in self._fitting:
            if too_large := self._too_large(typ):
                self.error(ErrorCode.E216_UNSUPPORTED_TYPE, too_large, node, suggested_fix=ELSEWHERE)
            self._fitting.add(typ)

    def _too_large(self, typ) -> str | None:
        if in_memory(typ, self.structs, self.enums):
            size = type_size_align(typ, self.structs, self.enums)[0]
            if size > MAX_IN_PLACE:
                return f"a {typ} takes {size} bytes, and a value that lies in place may take {MAX_IN_PLACE}"
        return None

    def flat_len(self, typ: str) -> int:
        return flat_slot_len(typ, self.structs, self.enums)

    def param_type(self, p) -> str:
        return self.tf.param_types.get(p.node_id, p.type)

    # ---- attributes ----
    def check_attributes(self, fn: Function):
        allowed = ALLOWED_ATTRIBUTES | self.extra_attributes
        seen_attrs = set()
        for attr in fn.attributes:
            if attr.name not in allowed:
                self.error(ErrorCode.E220_BAD_ATTRIBUTE, f"unknown attribute '@{attr.name}'", attr)
            if attr.name in seen_attrs:
                self.error(ErrorCode.E220_BAD_ATTRIBUTE, f"duplicate attribute '@{attr.name}'", attr)
            seen_attrs.add(attr.name)
            keys = [k for k, _ in attr.args]
            if len(keys) != len(set(keys)):
                self.error(ErrorCode.E220_BAD_ATTRIBUTE, f"duplicate attribute key in '@{attr.name}'", attr)
            if attr.name == "export_c" and attr.args:
                self.error(ErrorCode.E220_BAD_ATTRIBUTE, "'@export_c' takes no arguments", attr)
            if attr.name == "test":
                self._check_test_attribute(fn, attr)

    def _check_test_attribute(self, fn: Function, attr):
        given = dict(attr.args)
        if fn.return_type is not None:
            self.error(ErrorCode.E211_RETURN_TYPE, f"the test '{fn.name}' returns something", fn, suggested_fix="remove '-> ...'; use assert_eq(...)")
        if len(given) > 1 or given and next(iter(given)) not in ("stops", "fuzz"):
            self.error(ErrorCode.E220_BAD_ATTRIBUTE, "a test is one of: @test, @test(stops = \"part of the message\"), @test(fuzz = 100)", attr)
        elif "stops" in given:
            if not isinstance(given["stops"], str):
                self.error(ErrorCode.E220_BAD_ATTRIBUTE, "'stops' is a part of the message the program ends with", attr,
                           suggested_fix='write @test(stops = "out of bounds"), or "" for any message')
            if fn.params:
                self.error(ErrorCode.E210_BAD_CALL, f"the test '{fn.name}' has to stop, so it takes no arguments", fn)
        elif "fuzz" in given:
            if type(given["fuzz"]) is not int or given["fuzz"] < 1:
                self.error(ErrorCode.E220_BAD_ATTRIBUTE, "'fuzz' is how often the test runs, 1 or more", attr, suggested_fix="write @test(fuzz = 100)")
            if [(p.mode, p.type) for p in fn.params] != [("inout", "Rng")]:
                self.error(ErrorCode.E204_TYPE_MISMATCH, f"the test '{fn.name}' runs with random values and takes 'mut rng: Rng'",
                           fn, suggested_fix=f"write 'fn {fn.name}(mut rng: Rng)'")

    # ---- function checking ----
    def _never_known(self, kind, span):
        self.error(ErrorCode.E204_TYPE_MISMATCH, f"what this {kind} holds is never known", span=span,
                   suggested_fix="give it a type, such as " + {
                       "list": "'var v: [int] = []'", "set": "'var s: Set[int] = {}'",
                       "map": "'var m: Map[str, int] = {}'"}.get(kind, "'let x: ([int], str) = ...'" if kind == "value" else f"'let x: {kind}[int] = ...'"))

    def check_function(self, entry: dict) -> TypedFunction:
        fn, before = entry["ast"], entry.get("before")
        if before:  # it is as it was when it had no mistake: only what others see of it is looked at
            fn = replace(fn, body=())
        canonical = entry["canonical"]
        module_id = entry["module_id"]
        self.current_module = module_id
        self.current_fn = fn
        is_method = entry["is_method"]
        self.check_attributes(fn)

        # normalize Param types to canonical (including __SELF__) for TypedIR/codegen/interp
        new_params = []
        for p, pt, mode in zip(fn.params, entry["param_types"], entry["param_modes"]):
            new_params.append(replace(p, type=pt, mode=mode))
        norm_fn = replace(fn, params=tuple(new_params),
                                      return_type=entry["return_type"])
        fn = norm_fn
        entry["ast_norm"] = norm_fn
        if canonical == "main":
            if fn.return_type not in (None, "i32", "i64"):
                self.error(ErrorCode.E211_RETURN_TYPE,
                           f"'main' must return i32, i64 or nothing, got {fn.return_type}", fn)
            if fn.params:
                self.error(ErrorCode.E210_BAD_CALL, "'main' takes no parameters", fn.params[0],
                           suggested_fix="read what the user wrote behind the program with 'env.args()'")

        scopes = _Scopes()
        tf = self.tf = TypedFunction(ast=fn, canonical_name=canonical, module_id=module_id, is_pub=bool(fn.is_pub), is_method=is_method, before=before)
        self.now = Checking(self_type=entry.get("receiver_type"))
        self._fix = None

        seen_params: set[str] = set()
        for p, pt in zip(fn.params, entry["param_types"]):
            if p.name in seen_params:
                self.error(ErrorCode.E217_DUPLICATE_DEFINITION, f"two parameters have the name '{p.name}'", p)
            seen_params.add(p.name)
            info = VarInfo(p.node_id, pt, mutable=(p.mode == "inout"), is_param=True,
                           mode=p.mode, name=p.name)
            tf.param_types[p.node_id] = tf.decl_types[p.node_id] = pt
            self.now.mutable[p.node_id] = info.mutable
            scopes.define(p.name, info)

        if fn.ensures and "result" in seen_params:
            self.error(ErrorCode.E217_DUPLICATE_DEFINITION, "in 'ensure', 'result' is what the function gives, and here it is a parameter too", fn,
                       suggested_fix="give the parameter another name")

        ens_scopes = _Scopes()
        for p in fn.params:
            ens_scopes.define(p.name, VarInfo(p.node_id, p.type, mutable=(p.mode == "inout"),
                                              is_param=True, mode=p.mode, name=p.name))
        if fn.return_type is not None:
            tf.result_decl_id = self._decl_id(fn, "result")
            tf.decl_types[tf.result_decl_id] = fn.return_type
            self.now.mutable[tf.result_decl_id] = False
            ens_scopes.define("result", VarInfo(tf.result_decl_id, fn.return_type, mutable=False,
                                                      is_param=False, mode="result", name="result"))
        tf.finite_slice_params = check_contract_clauses(self, fn, scopes, ens_scopes)

        body_scopes, (constants, body) = _Scopes(), self._with_constants(fn)
        for let in constants:
            self.check_stmt(let, body_scopes, None)
        body_scopes.push()
        for p in fn.params:
            body_scopes.define(p.name, VarInfo(p.node_id, p.type, mutable=(p.mode == "inout"),
                                               is_param=True, mode=p.mode, name=p.name))
        self.now.return_type = fn.return_type
        self.check_block(body, body_scopes, return_type=fn.return_type)
        if self.now.unsure is not None:
            raise _Abort()
        for decl, var in self.now.open.items():
            if "?" in tf.decl_types[decl]:
                self._never_known(var.kind if var.kind != "generic" else {"tuple": "value"}.get(head := type_node(tf.decl_types[decl]).head, head), var.let.span)
        written, fn = fn, self._rewritten(replace(fn, body=(*constants, *body)))
        unknown = {n: t for n, t in tf.expr_types.items() if "?" in t}
        for node in walk(fn) if unknown else ():
            if node.node_id in unknown and not isinstance(node, Var):
                self._never_known({"Vec": "list", "HashMap": "map", "HashSet": "set"}.get(type_node(unknown[node.node_id]).head, "value"), node.span)
        for made_anew in unknown:  # what stands in the function now has a full type; these were looked at before it was known
            del tf.expr_types[made_anew]
        if fn.return_type is not None and not before and not always_leaves(fn.body):
            self.error(ErrorCode.E212_MISSING_RETURN,
                       f"function '{fn.name}' may end without returning a value", fn,
                       suggested_fix="end every path with 'return value'")

        tf.finite_compare_nodes, tf.nsz_compare_nodes = float_compares(self, fn, tf)
        tf.ast, tf.signature_text = fn, signature(fn, types=tf.param_types)
        tf.requires, tf.ensures = (tuple(render(c) for c in clauses) for clauses in (written.requires, written.ensures))
        return tf
