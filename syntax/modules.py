"""A file and all that it imports, each read once. Later passes know from its ModuleUnit where a declaration belongs."""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path

from core.tree import ImportDecl, Program, replace
from core.diagnostics import Diagnostic, ErrorCode, ParseError, Span
from core.kept import digest
from core.templates import module_tag
from .c_header import Declarations, Header, HeaderError
from .kept_tree import tree


@dataclass(frozen=True)
class ImportBinding:
    alias: str
    path: str
    target_path: str
    target_id: str
    node: ImportDecl


@dataclass(frozen=True)
class ModuleUnit:
    unit_id: str
    module_name: str | None
    path: str
    stem: str
    is_root: bool
    imports: tuple
    program: Program
    text: str = ""  # what the program was read from, if it is Kaelo; the place of every node is one in this text


SMALL = 2000  # characters: such a file is read as fast as its tree
instead: dict[Path, str] = {}  # texts that a command tries out: they count, not what the file holds


def read_source(path: Path) -> str:
    def failed(message, line=1, fix=None):
        return ParseError(Diagnostic(ErrorCode.E104_INVALID_SYNTAX, message, span=Span(str(path), line, 1, 0), suggested_fix=fix))
    try:
        full = path.resolve()
        text = instead[full] if full in instead else path.read_text(encoding="utf-8")
        return text.removeprefix("\ufeff")
    except UnicodeDecodeError as exc:
        raise failed(f"source file is not valid UTF-8 (byte {exc.start})", exc.object.count(b"\n", 0, exc.start) + 1, "save the file as UTF-8")
    except OSError as exc:
        raise failed(f"cannot read file '{path}': {exc}")


def _tree(source: str, file: str) -> Program:
    def parse():
        from syntax.parser import parse_source
        return parse_source(source, file)
    return tree(f"file_{digest(file).hex()}.tree", source, parse) if len(source) > SMALL else parse()


def load_program(path: str | Path, target: str | None = None, folders=()) -> Program:
    """`folders` are searched for C headers, which mean what they mean for `target`: a `long` is not the same everywhere."""
    units: dict[Path, ModuleUnit] = {}  # in the order in which they are complete: imports before their users
    ids: set[str] = set()
    open_: list[Path] = []
    headers: dict[Path, tuple[Header, str, dict]] = {}  # file -> what is in it, its unit, the names that the program uses

    def new_id(stem):
        unit_id, n = stem, 1
        while unit_id in ids:
            n += 1
            unit_id = f"{stem}_{n}"
        ids.add(unit_id)
        return unit_id

    def visit(file: Path, is_root: bool) -> ModuleUnit:
        if file in units:
            return units[file]
        text = read_source(file)
        program = _tree(text, str(file))
        unit_id = new_id(file.stem)
        open_.append(file)
        bindings, aliases = [], set()
        for imp in program.imports:
            def failed(message, code=ErrorCode.E104_INVALID_SYNTAX, **more):
                return ParseError(Diagnostic(code, message, span=imp.span, node_id=imp.node_id, **more))
            target_file = (file.parent / imp.path).resolve()
            if imp.alias in aliases:
                raise failed(f"two imports are called '{imp.alias}'", ErrorCode.E217_DUPLICATE_DEFINITION,
                             suggested_fix=f"write 'import \"{imp.path}\" as other_name'")
            aliases.add(imp.alias)
            if imp.path.endswith(".h"):
                try:
                    found = Header(imp.path, file.parent, folders, target)
                except HeaderError as why:
                    raise failed(str(why), suggested_fix=why.fix) from None
                if found.file not in headers:
                    headers[found.file] = found, new_id(imp.alias), {}
                _, target_id, names = headers[found.file]
                for name, span in imp.names:
                    names.setdefault(name, span)
                target_file = found.file
            elif target_file in open_:
                chain = [str(p) for p in (*open_[open_.index(target_file):], target_file)]
                raise failed("circular import: " + " -> ".join(chain), ErrorCode.E227_CIRCULAR_IMPORT, counterexample={"chain": chain})
            elif not target_file.exists():
                raise failed(f"cannot import '{imp.path}': there is no file {target_file}")
            else:
                target_id = visit(target_file, False).unit_id
            bindings.append(ImportBinding(alias=imp.alias, path=imp.path, target_path=str(target_file), target_id=target_id, node=imp))
        open_.pop()
        units[file] = ModuleUnit(unit_id=unit_id, module_name=None, path=str(file), stem=file.stem, is_root=is_root,
                                 imports=tuple(bindings), program=program, text=text)
        return units[file]

    root = visit(Path(path).resolve(), True)
    modules = (*units.values(), *_of_c(headers, len(units)))
    whole = {kind: tuple(d for u in modules for d in getattr(u.program, kind))
             for kind in ("functions", "structs", "enums", "impls", "externs")}
    return replace(root.program, modules=modules, **whole)


def _of_c(headers, before: int) -> list[ModuleUnit]:
    """A unit for each header. Two headers that include a third one share its types: the first unit declares them, the others name them."""
    made, first = [], {}
    for file, (header, unit_id, names) in headers.items():
        found = Declarations(header, names)
        for name, why in found.missing.items():
            raise ParseError(Diagnostic(ErrorCode.E205_UNDEFINED_NAME, f"'{name}' of '{header.written}' cannot be used: {why}", span=names[name]))
        own, aliases = [], list(found.program.aliases)
        for s in found.program.structs:
            same = s.name, found.shape(s.name)
            if same in first:
                aliases.append((s.name, f"{first[same]}::{s.name}"))
            else:
                first[same] = module_tag(before + len(made))
                own.append(s)
        made.append(ModuleUnit(unit_id=unit_id, module_name=None, path=str(file), stem=file.stem, is_root=False, imports=(),
                               program=replace(found.program, structs=tuple(own), aliases=tuple(aliases))))
    return made
