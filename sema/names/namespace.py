"""What the names of a program stand for: modules, types, functions, methods.

`resolve_type` is the one way from a type as it is written to its canonical name. A type that does not
exist yet (`Stack[i64]`, `Option[Order]`, an interface as the type of a value) is declared when it is asked for.
"""
from __future__ import annotations

import re
from core.layout import PRIMITIVES
from dataclasses import dataclass
from functools import cached_property
from typing import Any

from core.tree import EnumDecl, EnumVariant, ExternFuncDecl, Function, Program, StructDecl, replace
from syntax.old_words import TYPES as OLD_TYPES
from core.diagnostics import Diagnostic, ErrorCode
from syntax.modules import ModuleUnit
from sema.names.interfaces import value_of_interface
from core.templates import KNOWN, module_tag
from core.types import ARITY, args_of, is_a, made, parse_fn_ptr_type, split_tuple_types, symbol, type_node
from sema.names.library import KEYS, is_pair_key
from sema.names.prelude import UNIT, prelude_unit

_MADE = re.compile(r"\w+__\w+")
BOX = "__Box"  # what holds a value of a type that contains itself
STD_TYPES = {BOX, "MinHeap", "MaxHeap", "Json", "Date", "DateTime"}  # these stand in std/, and every file knows them
BUILT_IN = PRIMITIVES | {"RawPtr", "Arena", "String", "Str", "Rng", "AtomicI64", "AtomicBool", "void"}
KEY_HINT = "use a whole number, a bool, a text, a tuple of them, or an enum whose variants hold nothing"
ORDERED = ("Ord", "Eq", "Hash")  # interfaces that numbers and texts have by themselves
MAX_INSTANCES = 2048


class ResolutionError(Exception):
    def __init__(self, code: str, message: str, suggested_fix: str | None = None,
                 counterexample: Any = None, at=None):
        super().__init__(message)
        self.code = code
        self.message = message
        self.suggested_fix = suggested_fix
        self.counterexample = counterexample
        self.at = at  # the place in the program, where the one who asked does not know it


@dataclass
class TypeSymbol:
    canonical: str
    raw: str
    module_id: str
    prefix: str
    is_pub: bool
    kind: str            # "struct" | "enum"
    node: Any
    made: tuple | None = None  # (template, type arguments) of an instance


@dataclass
class FunctionSymbol:
    canonical: str
    raw: str
    module_id: str
    prefix: str
    is_pub: bool
    node: Function


@dataclass
class MethodSymbol:
    canonical: str
    raw: str
    owner_type: str
    module_id: str
    is_pub: bool
    node: Function
    self_mode: str


def _sanitize(name: str) -> str:
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    if not s or s[0].isdigit():
        s = "m_" + s
    return s


class MoreValues(Exception):
    """An instance of a template became the value of an interface. All of them have to be known from the start, so the
    program is checked again with this one."""


class Namespace:
    def __init__(self, program, more=()):
        self.program = program
        self.more = more  # (interface, instance, every instance that was made before it)
        self.steps: list[tuple] = []
        self.interface_of: dict[str, tuple] = {}  # the type of its values -> the interface
        self.diagnostics: list[Diagnostic] = []
        if getattr(program, "modules", ()):
            self.units = list(program.modules)
        else:
            synth = ModuleUnit(unit_id="<root>", module_name=program.module,
                               path="<input>", stem="<input>", is_root=True,
                               imports=(), program=program)
            self.units = [synth]
        self.units.append(prelude_unit())
        self.unit_by_id = {u.unit_id: u for u in self.units}
        self.root_unit = next((u for u in self.units if u.is_root), self.units[-1])
        self.prefixes: dict[str, str] = {}
        used_prefixes: set[str] = set()
        for u in self.units:
            if u.is_root:
                self.prefixes[u.unit_id] = ""
                continue
            base = _sanitize(u.module_name if u.module_name else u.stem)
            cand = base + "__"
            n = 1
            while cand in used_prefixes:
                n += 1
                cand = f"{base}_{n}__"
            used_prefixes.add(cand)
            self.prefixes[u.unit_id] = cand
        self._prefix = re.compile(rf"\b({'|'.join(re.escape(p[:-2]) for p in used_prefixes) or '$^'})__(?=[A-Za-z])")
        self.imports_by_unit: dict[str, dict[str, str]] = {}
        self.types_by_module: dict[str, dict[str, TypeSymbol]] = {u.unit_id: {} for u in self.units}
        self.functions_by_module: dict[str, dict[str, FunctionSymbol]] = {u.unit_id: {} for u in self.units}
        self.c_functions = {u.unit_id: {ex.name: ex for ex in u.program.externs} for u in self.units}
        self.aliases = {(u.unit_id, name): typ for u in self.units for name, typ in u.program.aliases}
        self.type_symbols: dict[str, TypeSymbol] = {}
        self.function_symbols: dict[str, FunctionSymbol] = {}
        self.methods_by_type: dict[str, dict[str, MethodSymbol]] = {}
        self.method_symbols: dict[str, MethodSymbol] = {}
        self.interfaces = {(u.unit_id, i.name): i for u in self.units for i in u.program.interfaces}
        self.fresh: list[ModuleUnit] = []  # what was declared here and the checker has not seen yet
        self._made = 0
        self._made_as: dict[str, str] = {}  # what was made from a template -> how a program writes it
        self._build_imports()
        self._box_what_contains_itself()
        self.add(self.units)

    @cached_property
    def constants(self):
        from sema.names.constants import Constants
        return Constants(self)

    def add(self, units):
        """Declare what these modules, or later parts of modules, contain."""
        self._collect_types(units)
        self._collect_functions(units)
        self._collect_impls(units)

    def as_written(self, message: str) -> str:
        """The message with `lib.T` for the type that is `lib__T` in the whole program; what every file knows is only `T`."""
        library = self.prefixes[UNIT][:-2]
        message = message.replace(f"{self.prefixes['$std']}{BOX}__", "")  # nobody wrote the box around a value
        message = _MADE.sub(lambda m: self._made_as.get(m[0], m[0]), message)
        return self._prefix.sub(lambda m: "" if m[1] == library else m[1] + ".", message)

    def tag(self, unit_id: str) -> str:
        return module_tag(next(i for i, u in enumerate(self.units) if u.unit_id == unit_id))

    def module_of(self, current_module: str, alias: str) -> str | None:
        if not alias:
            return current_module
        if alias == "$std":
            return "$std"
        if alias.startswith("$u"):
            return self.units[int(alias[2:])].unit_id
        return self.imports_by_unit.get(current_module, {}).get(alias)

    def _err(self, exc: ResolutionError, node):
        self.diagnostics.append(Diagnostic(
            exc.code, exc.message, span=node.span if node is not None else None,
            node_id=node.node_id if node is not None else None,
            counterexample=exc.counterexample, suggested_fix=exc.suggested_fix))

    def _build_imports(self):
        for u in self.units:
            imap: dict[str, str] = {}
            for b in u.imports:
                imap[b.alias] = b.target_id
            self.imports_by_unit[u.unit_id] = imap

    def _collect_types(self, units):
        for u in units:
            prefix = self.prefixes[u.unit_id]
            for kind, decls in (("struct", u.program.structs), ("enum", u.program.enums)):
                for d in decls:
                    std = is_a(d.name, "Option", "Result")
                    sym = TypeSymbol(d.name if std else prefix + d.name, d.name, u.unit_id, "" if std else prefix, bool(d.is_pub) or std,
                                     kind, d)
                    self.types_by_module[u.unit_id].setdefault(d.name, sym)
                    self.type_symbols.setdefault(sym.canonical, sym)

    def _collect_functions(self, units):
        for u in units:
            prefix = self.prefixes[u.unit_id]
            for fn in u.program.functions:
                canonical = prefix + fn.name
                sym = FunctionSymbol(canonical, fn.name, u.unit_id, prefix,
                                     bool(getattr(fn, "is_pub", False)), fn)
                self.functions_by_module[u.unit_id].setdefault(fn.name, sym)
                self.function_symbols.setdefault(canonical, sym)

    def _collect_impls(self, units):
        for u in units:
            for impl in getattr(u.program, "impls", ()):
                try:
                    tsym = self.resolve_type_symbol(u.unit_id, impl.target, allow_private=True)
                except ResolutionError as exc:
                    self._err(exc, impl)
                    continue
                if tsym.module_id != u.unit_id:
                    self.diagnostics.append(Diagnostic(
                        ErrorCode.E228_PRIVATE,
                        f"the functions of '{impl.target}' belong into its own file",
                        span=impl.span, node_id=impl.node_id,
                        suggested_fix=f"move them into 'struct {tsym.raw} {{ ... }}'"))
                    continue
                methods = self.methods_by_type.setdefault(tsym.canonical, {})
                for m in impl.methods:
                    if not m.params or m.params[0].name != "self":
                        self.diagnostics.append(Diagnostic(
                            ErrorCode.E210_BAD_CALL,
                            f"method '{m.name}' must have 'self' or 'mut self' as first parameter",
                            span=m.span, node_id=m.node_id,
                            suggested_fix="declare the first parameter as 'self' or 'mut self'"))
                        continue
                    if m.name in methods:
                        self.diagnostics.append(Diagnostic(
                            ErrorCode.E217_DUPLICATE_DEFINITION,
                            f"duplicate method '{m.name}' on type '{tsym.raw}'",
                            span=m.span, node_id=m.node_id,
                            suggested_fix="remove or rename one of the methods"))
                        continue
                    self_mode = m.params[0].mode
                    canonical = f"{tsym.canonical}__{m.name}"
                    sym = MethodSymbol(canonical, m.name, tsym.canonical, u.unit_id,
                                       bool(getattr(m, "is_pub", False)), m, self_mode)
                    methods[m.name] = sym
                    self.method_symbols[canonical] = sym
                    if canonical in self.function_symbols:
                        self.diagnostics.append(Diagnostic(
                            ErrorCode.E217_DUPLICATE_DEFINITION,
                            f"method '{m.name}' canonical name '{canonical}' conflicts with a function",
                            span=m.span, node_id=m.node_id,
                            suggested_fix="rename the function or method"))

    def module_label(self, unit_id: str) -> str:
        u = self.unit_by_id.get(unit_id)
        if u is None:
            return unit_id
        return u.module_name or u.stem

    def module_file(self, unit_id: str) -> str:
        u = self.unit_by_id.get(unit_id)
        return u.path if u else "<unknown>"

    def _names_type(self, module: str, name: str) -> bool:
        generics = self.unit_by_id[module].program.generics
        return name in self.types_by_module[module] or bool(generics) and name in generics.declared and not isinstance(generics.declared[name], Function)

    def is_plain_struct(self, module: str, name: str) -> bool:
        """`name` is written there for a struct without type parameters."""
        if name.startswith(KNOWN):
            symbol = self.type_symbols.get(name.removeprefix(KNOWN))
        else:
            alias, _, raw = name.rpartition("::")
            symbol = self.types_by_module.get(self.module_of(module, alias), {}).get(raw)
        return symbol is not None and symbol.kind == "struct"

    def _import_target(self, current_module: str, alias: str) -> str:
        target = self.module_of(current_module, alias)
        if target is None:
            if alias in STD_TYPES or self._names_type(current_module, alias):
                raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME, f"'{alias}' is a type, and a type has no functions of its own",
                                      suggested_fix=f"write '{alias} {{ ... }}' to make one; " + (
                                          "today is 'clock.today()', and this moment 'clock.date_time()'" if alias in ("Date", "DateTime") else "other functions stand outside of it"))
            raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME, f"there is no type or module '{alias}' here",
                                  suggested_fix=f"write 'import \"{alias}.klo\"' at the top of the file")
        return target

    def resolve_type_symbol(self, current_module: str, typ: str, allow_private: bool = False,
                            node=None) -> TypeSymbol:
        if typ.startswith(KNOWN) or "[" in typ:
            typ = self.resolve_type(current_module, typ, node)
            if typ not in self.type_symbols:
                raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{typ}' is not a struct or an enum")
            return self.type_symbols[typ]
        alias, _, raw = typ.rpartition("::")
        if raw in BUILT_IN:
            raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{typ}' is a built-in type, not a struct or an enum")
        target = self._import_target(current_module, alias)
        if (target, raw) in self.aliases:
            return self.resolve_type_symbol(target, KNOWN + self.resolve_type(target, self.aliases[target, raw]))
        sym = self.types_by_module[target].get(raw)
        if sym is None and (target, raw) in self.interfaces:
            sym = self._value_of_interface(target, raw)
        if sym is None and (target == "$std" == current_module or not alias and raw in STD_TYPES) or raw == BOX:
            sym = self.types_by_module[UNIT].get(raw) or self._struct_of_library(raw)
        if sym is None:
            fix = f"write '{OLD_TYPES[raw]}'" if raw in OLD_TYPES else f"declare 'struct {raw} {{ ... }}', or import the file that does"
            raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME, f"there is no type '{typ}' here", suggested_fix=fix)
        if not sym.is_pub and not allow_private and alias and alias[0] != "$":
            raise ResolutionError(
                ErrorCode.E228_PRIVATE, f"type '{raw}' is private to module '{self.module_label(target)}'",
                suggested_fix=f"write 'pub {sym.kind} {raw}' in {self.module_file(target)}")
        return sym

    def _struct_of_library(self, name) -> TypeSymbol | None:
        """Date and the like, which are there once a program names them."""
        found = self.unit_by_id[UNIT].program.generics.declared.get(name)
        return self.type_symbols[self.instance(UNIT, name, [])] if isinstance(found, StructDecl) and not found.type_params else None

    def resolve_type(self, current_module: str, typ: str, node=None) -> str:
        """The canonical name of a type that module `current_module` writes as `typ`."""
        if typ.startswith(KNOWN):
            return typ.removeprefix(KNOWN)
        if typ in BUILT_IN:
            return typ
        if typ.startswith("fn("):
            params, ret = parse_fn_ptr_type(typ)
            takes = f"fn({', '.join(self.resolve_type(current_module, p, node) for p in params)})"
            return takes if ret == "void" else f"{takes} -> {self.resolve_type(current_module, ret, node)}"
        try:
            shape = type_node(typ)
        except ValueError:
            shape = None
        if shape is None or shape.args and len(shape.args) != ARITY.get(shape.head, len(shape.args)):
            raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{typ}' has the wrong number of types in its brackets")
        if not shape.args:
            template = self.template(current_module, typ)
            count = len(self.unit_by_id[template[0]].program.generics.params(template[1])) if template else 0
            if count:
                raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{typ}' needs {count} type{'s' * (count > 1)} in brackets",
                                      suggested_fix=f"write '{typ}[{', '.join(['int'] * count)}]' with the types you want")
            alias, _, raw = typ.rpartition("::")
            second = self.module_of(current_module, alias), raw
            if second in self.aliases:
                return self.resolve_type(second[0], self.aliases[second])
            return self.resolve_type_symbol(current_module, typ, node=node).canonical
        if shape.head == "Array":
            elem, length = map(str, shape.args)
            return made("Array", self.resolve_type(current_module, elem, node), self.constants.length(current_module, length))
        args = [self.resolve_type(current_module, str(a), node) for a in shape.args]
        if shape.head == "tuple":
            return made("tuple", *args)
        if shape.head == "Option" and self.contains_itself(args[0]):
            args = [self.instance("$std", BOX, args)]
        if shape.head in ("Option", "Result"):
            return self.std_enum(shape.head, args)
        if shape.head in ("HashMap", "HashSet") and not self.is_key(args[0]):
            raise ResolutionError(ErrorCode.E233_INTERFACE_NOT_MET, f"{args[0]} cannot be the key of a {'map' if shape.head == 'HashMap' else 'set'}",
                                  suggested_fix=self.key_hint(args[0]))
        if shape.head in ARITY:
            return made(shape.head, *args)
        template = self.template(current_module, shape.head)
        if template is None:
            self.resolve_type_symbol(current_module, shape.head, node=node)
            raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{shape.head}' takes no types in brackets")
        return self.instance(*template, args)

    def c_function(self, current_module: str, name: str) -> ExternFuncDecl | None:
        """The function of C that `name` means here."""
        alias, _, raw = name.rpartition("::")
        unit = self.unit_by_id.get(self.module_of(current_module, alias))
        found = self.c_functions[unit.unit_id].get(raw) if unit else None
        if found and alias and unit.path.endswith(".klo"):
            raise ResolutionError(ErrorCode.E228_PRIVATE, f"the C function '{raw}' is declared for '{unit.stem}.klo' alone",
                                  suggested_fix="import the C header here too, or write a function around it there")
        return found

    # ---- types that are declared when they are needed ----
    def is_key(self, typ: str) -> bool:
        """Whether a map or a set can find something by a value of this type."""
        symbol = self.type_symbols.get(typ)
        return typ in KEYS or is_pair_key(typ) or symbol is not None and symbol.kind == "enum" and not any(v.payload for v in symbol.node.variants)

    def key_hint(self, typ: str) -> str:
        symbol = self.type_symbols.get(typ)
        return "find it by its text: 'x.text()'" if symbol is not None and symbol.module_id == UNIT and symbol.kind == "struct" else KEY_HINT

    def template(self, current_module: str, name: str) -> tuple[str, str] | None:
        """(module, name) of the declaration with type parameters that `name` means here."""
        alias, _, raw = name.rpartition("::")
        unit = self.unit_by_id.get(self.module_of(current_module, alias))
        if raw in STD_TYPES and not alias and not self._names_type(current_module, raw):
            unit = self.unit_by_id["$std"]
        if unit is None or raw not in unit.program.generics.declared:
            return None
        if alias and alias[0] != "$" and not unit.program.generics.declared[raw].is_pub:
            raise ResolutionError(ErrorCode.E228_PRIVATE, f"'{raw}' is private to module '{self.module_label(unit.unit_id)}'",
                                  suggested_fix=f"write 'pub' before it in {self.module_file(unit.unit_id)}")
        return unit.unit_id, raw

    def instance(self, unit_id: str, name: str, args: list[str]) -> str:
        """The canonical name of a template with these type arguments (canonical names)."""
        templates = self.unit_by_id[unit_id].program.generics
        params = templates.params(name)
        unique = "__".join((name, *map(symbol, args)))
        canonical = self.prefixes[unit_id] + unique
        if canonical in self.type_symbols or canonical in self.function_symbols:
            return canonical
        if len(params) != len(args):
            raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{name}' needs {len(params)} types in brackets, got {len(args)}")
        for bounds, arg in zip(params.values(), args):
            for bound in bounds:
                self.require(arg, unit_id, bound)
        if args:
            self._made_as[unique] = f"{name}[{', '.join(_MADE.sub(lambda m: self._made_as.get(m[0], m[0]), a) for a in args)}]"
            self._made_as[canonical] = self.prefixes[unit_id] + self._made_as[unique]
        self._made += 1
        if self._made > MAX_INSTANCES or any(len(a) > 8192 for a in args):
            raise ResolutionError(ErrorCode.E233_INTERFACE_NOT_MET, f"'{name}' needs endlessly many types",
                                  suggested_fix="a template must not use itself with a larger type")
        self.steps.append((unit_id, name, args))
        self.declare(unit_id, templates.instance(name, unique, args))
        if canonical in self.type_symbols:
            self.type_symbols[canonical].made = name, tuple(args)
        return canonical

    def declare(self, unit_id: str, parts: dict[str, tuple]):
        """More declarations of a module."""
        unit = self.unit_by_id[unit_id]
        program = Program(span=unit.program.span, node_id=0, module=None, **{"functions": (), **parts})
        part = replace(unit, program=program, imports=())
        self.fresh.append(part)
        self.add([part])

    def std_enum(self, head: str, args: list[str]) -> str:
        canonical = made(head, *args)
        if canonical not in self.type_symbols:
            at = self.unit_by_id["$std"].program
            shape = (("Some", args), ("None", ())) if head == "Option" else (("Ok", args[:1]), ("Err", args[1:]))
            variants = tuple(EnumVariant(span=at.span, node_id=0, name=n, payload=tuple(KNOWN + a for a in payload)) for n, payload in shape)
            self.declare("$std", {"enums": (EnumDecl(span=at.span, node_id=0, name=canonical, variants=variants, is_pub=True),)})
        return canonical

    def _value_of_interface(self, unit_id: str, name: str) -> TypeSymbol:
        face = self.interfaces[unit_id, name]
        users = [(d.name, self.prefixes[u.unit_id] + d.name) for u in self.units for d in (*u.program.structs, *u.program.enums)
                 if (unit_id, name) in (self.interface(u.unit_id, i) for i in d.interfaces)]
        for face_of, typ, steps in self.more:
            if face_of == (unit_id, name):
                for step in steps:
                    self.instance(*step)
                users.append((self.type_symbols[typ].raw, typ))
        if not users and not any((unit_id, name) in (self.interface(u.unit_id, i) for i in getattr(d, "interfaces", ()))
                                 for u in self.units for d in u.program.generics.declared.values()):
            raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME, f"no type implements '{name}', so it has no values",
                                  suggested_fix=f"write 'struct Name: {name} {{ ... }}'")
        whole = next((m for m in face.methods if any("Self" in re.findall(r"\w+", p.type) for p in m.params[1:])), None)
        if whole:
            raise ResolutionError(ErrorCode.E216_UNSUPPORTED_TYPE, f"'{name}' cannot be the type of a value: '{whole.name}' takes another Self",
                                  suggested_fix=f"write a function with '[T: {name}]' instead")
        self.declare(unit_id, value_of_interface(face, users))
        made = self.types_by_module[unit_id][name]
        self.interface_of[made.canonical] = unit_id, name
        return made

    def needs_value(self, typ: str, want: str):
        """`typ` is wanted as a value of the interface `want`: an instance that implements it becomes one."""
        face, symbol = self.interface_of.get(want), self.type_symbols.get(typ)
        if face and symbol and symbol.made and face in (self.interface(symbol.module_id, i) for i in symbol.node.interfaces):
            raise MoreValues(face, typ, tuple(self.steps))

    def interface(self, current_module: str, name: str) -> tuple:
        alias, _, raw = name.rpartition("::")
        return self.module_of(current_module, alias), raw

    def require(self, typ: str, current_module: str, bound: str):
        """An error unless `typ` implements the interface that `current_module` calls `bound`."""
        wanted = self.interface(current_module, bound)
        if bound in ORDERED and wanted not in self.interfaces:
            if bound == "Hash":
                if self.is_key(typ):
                    return
                raise ResolutionError(ErrorCode.E233_INTERFACE_NOT_MET, f"nothing can be found by a {typ}", suggested_fix=self.key_hint(typ))
            if typ in PRIMITIVES | {"String"}:
                return
            if parts := split_tuple_types(typ):
                for part in parts:
                    self.require(part, current_module, bound)
                return
            wanted = None
        symbol = self.type_symbols.get(typ)
        if symbol is not None and any(i == bound if wanted is None else self.interface(symbol.module_id, i) == wanted
                                      for i in symbol.node.interfaces):
            return
        name = symbol.raw if symbol else typ
        raise ResolutionError(ErrorCode.E233_INTERFACE_NOT_MET, f"{typ} does not implement {bound}",
                              suggested_fix=f"write 'struct {name}: {bound} {{ ... }}' and its functions" if symbol else None)

    def parts(self, typ: str) -> tuple[str, tuple]:
        """A canonical type as its head and its type arguments (canonical names)."""
        declared = self.type_symbols.get(typ) if "[" not in typ else None
        return (declared.made or (declared.raw, ())) if declared else (type_node(typ).head, args_of(typ))

    # ---- types that contain themselves ----
    def contains_itself(self, typ: str) -> bool:
        """Whether an Option inside the canonical type `typ` may hold another `typ`."""
        symbol = self.type_symbols.get(typ)
        return symbol is not None and (symbol.module_id, symbol.made[0] if symbol.made else symbol.raw) in self.boxed

    def _key(self, current_module, name):
        alias, _, raw = name.rpartition("::")
        return self.module_of(current_module, alias), raw

    def _box_what_contains_itself(self):
        """`next: Node?` keeps the next node elsewhere: such an Option holds a Box. So does a part of an enum."""
        inside = {}  # type -> [(a part of it, is it optional)]

        def look(module, shape, optional, out):
            if shape.head in ("Option", "tuple", "Array"):
                for a in shape.args[:1] if shape.head == "Array" else shape.args:
                    look(module, a, shape.head == "Option", out)
            elif shape.head not in ARITY and not shape.head.startswith("fn("):
                out.append((self._key(module, shape.head), optional))
        for u in self.units:
            for d in (*u.program.structs, *u.program.enums, *u.program.generics.declared.values()):
                if isinstance(d, Function):
                    continue
                out = inside.setdefault((u.unit_id, d.name), [])
                for text in [p for v in d.variants for p in v.payload] if isinstance(d, EnumDecl) else [f.type for f in d.fields]:
                    look(u.unit_id, type_node(text), False, out)
                for i in d.interfaces:
                    inside.setdefault(self.interface(u.unit_id, i), []).append(((u.unit_id, d.name), False))

        def reaches(a, b, seen=frozenset()):
            return a == b or a not in seen and any(reaches(x, b, seen | {a}) for x, _ in inside.get(a, ()))
        self.boxed = {part for owner, parts in inside.items() for part, optional in parts if optional and reaches(part, owner)}

        def boxed_parts(module, d):
            own = module, d.name
            return replace(d, variants=tuple(replace(v, payload=tuple(
                f"{BOX}[{p}]" if (key := self._key(module, type_node(p).head)) in inside and reaches(key, own) else p for p in v.payload))
                for v in d.variants))
        for n, u in enumerate(self.units):
            templates = u.program.generics
            templates.declared.update((k, boxed_parts(u.unit_id, d)) for k, d in templates.declared.items() if isinstance(d, EnumDecl))
            if u.program.enums:
                self.units[n] = replace(u, program=replace(
                    u.program, enums=tuple(boxed_parts(u.unit_id, d) for d in u.program.enums)))
        self.unit_by_id = {u.unit_id: u for u in self.units}

    def _resolve_imported_function(self, current_module: str, alias: str, raw: str) -> FunctionSymbol:
        target = self._import_target(current_module, alias)
        sym = self.functions_by_module[target].get(raw)
        if sym is None:
            if raw in self.types_by_module[target]:
                raise ResolutionError(
                    ErrorCode.E210_BAD_CALL,
                    f"'{alias}::{raw}' is a type, not a function",
                    suggested_fix=f"use '{alias}::{raw}' in a type position or a struct literal")
            raise ResolutionError(
                ErrorCode.E205_UNDEFINED_NAME,
                f"module alias '{alias}' has no function '{raw}'",
                suggested_fix=f"check the pub functions exported by '{self.module_label(target)}'")
        if not sym.is_pub and alias[0] != "$":
            raise ResolutionError(
                ErrorCode.E228_PRIVATE,
                f"function '{alias}::{raw}' is private to module '{self.module_label(target)}'",
                suggested_fix=(f"add 'pub' before 'fn {raw}' in {self.module_file(target)}, "
                               f"or call it only from inside that module"))
        return sym

    def resolve_function(self, current_module: str, name: str) -> FunctionSymbol:
        if "::" in name:
            parts = name.split("::")
            if len(parts) != 2:
                raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME,
                                      f"invalid qualified function name '{name}'")
            return self._resolve_imported_function(current_module, parts[0], parts[1])
        sym = self.functions_by_module.get(current_module, {}).get(name)
        if sym is None and self._names_type(current_module, name):
            raise ResolutionError(ErrorCode.E205_UNDEFINED_NAME, f"'{name}' is a type, not a function",
                                  suggested_fix=f"write '{name} {{ field: value }}' for a struct, '{name}.Case(...)' for an enum")
        if sym is None:
            raise ResolutionError(
                ErrorCode.E205_UNDEFINED_NAME,
                f"undefined function '{name}'",
                suggested_fix=f"write 'fn {name}(...)', or call it as 'file.{name}(...)' if an imported file has it")
        return sym

    def _variant_index(self, tsym: TypeSymbol, variant: str) -> int:
        for idx, v in enumerate(tsym.node.variants):
            if v.name == variant:
                return idx
        names = ", ".join(v.name for v in tsym.node.variants)
        raise ResolutionError(
            ErrorCode.E206_BAD_OPERAND,
            f"enum {tsym.raw} has no variant '{variant}' (variants: {names})",
            suggested_fix=f"use one of: {names}")

    def resolve_enum_init(self, current_module: str, enum_name: str, variant: str, node=None):
        tsym = self.resolve_type_symbol(current_module, enum_name, node=node)
        if tsym.kind != "enum":
            raise ResolutionError(
                ErrorCode.E204_TYPE_MISMATCH,
                f"'{enum_name}' is a struct, not an enum",
                suggested_fix=f"construct a struct with '{enum_name} {{ field: value }}' or call a function")
        idx = self._variant_index(tsym, variant)
        return tsym, idx

    def resolve_pattern_enum(self, current_module: str, enum_name: str | None,
                             expected: str, node=None) -> str:
        if enum_name is None:
            return expected
        sym = self.resolve_type_symbol(current_module, enum_name, node=node)
        if sym.canonical != expected:
            raise ResolutionError(
                ErrorCode.E204_TYPE_MISMATCH,
                f"pattern enum '{enum_name}' does not match scrutinee enum '{expected}'",
                suggested_fix="use patterns of the scrutinee enum type")
        return sym.canonical

    def resolve_call(self, current_module: str, name: str, node=None):
        """What `name(...)` calls: ('function', canonical), or ('enum', canonical, variant) for `Type.Variant(...)`."""
        head, _, last = name.rpartition("::")
        if not (head and last[:1].isupper()):
            return "function", self.resolve_function(current_module, name).canonical
        tsym = self.resolve_type_symbol(current_module, head, node=node)
        if tsym.kind != "enum":
            raise ResolutionError(ErrorCode.E210_BAD_CALL, f"'{head}' is a struct and has no variant '{last}'",
                                  suggested_fix=f"write '{head} {{ field: value }}'")
        self._variant_index(tsym, last)
        return "enum", tsym.canonical, last

    def resolve_method(self, current_module: str, type_canonical: str, method: str) -> MethodSymbol:
        methods = self.methods_by_type.get(type_canonical, {})
        sym = methods.get(method)
        if sym is not None and method == "drop":
            raise ResolutionError(ErrorCode.E210_BAD_CALL, "'drop' runs by itself, once, when the value ends",
                                  suggested_fix="for an earlier end, put the variable and what uses it into a block of its own: '{ ... }'")
        if sym is None:
            tname = self.type_symbols.get(type_canonical).raw if type_canonical in self.type_symbols else type_canonical
            raise ResolutionError(
                ErrorCode.E205_UNDEFINED_NAME,
                f"type '{tname}' has no method '{method}'" + (f" (it has: {', '.join(methods)})" if methods else ""),
                suggested_fix=f"write 'fn {method}(...)' inside '{tname}'")
        if sym.module_id != current_module and not sym.is_pub:
            raise ResolutionError(
                ErrorCode.E228_PRIVATE,
                f"method '{method}' on type '{type_canonical}' is private to module '{self.module_label(sym.module_id)}'",
                suggested_fix=(f"add 'pub' before 'fn {method}' in {self.module_file(sym.module_id)}, "
                               f"or expose a pub wrapper function"))
        return sym

    def resolve_impl_target(self, current_module: str, target: str, node=None) -> TypeSymbol:
        return self.resolve_type_symbol(current_module, target, allow_private=True, node=node)

