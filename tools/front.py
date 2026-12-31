"""From a file or a project to a checked program: what every command starts with."""
from __future__ import annotations

from pathlib import Path

from core.diagnostics import ErrorCode, ParseError
from extensions.registry import ExtensionContext, build_default_registry
from sema import check_program
from syntax import display
from syntax.display import plain_name
from syntax.modules import load_program
from tools.project import find_project_toml, load_project_config
from tools.report import Refused, refuse

MANIFEST = "kaelo.toml"


class Front:
    """The project around a file and its extensions."""
    def __init__(self, path: str | None, project: str | None = None, include_dirs=()):
        here = Path(path) if path else Path.cwd()
        found = Path(project) if project else here / MANIFEST if here.is_dir() and (here / MANIFEST).is_file() else \
            here if here.name == MANIFEST else find_project_toml(here.parent if path else here) if here.is_file() or not path else None
        self.project, wrong = load_project_config(found) if found else (None, [])
        if wrong:
            raise Refused(wrong)
        self.include_dirs = (*include_dirs, *(self.project.include_dirs if self.project else ()))  # where C headers are
        self.registry = build_default_registry()
        known = [e.name for e in self.registry.list_extensions()]
        for name in self.project.extensions if self.project else ():
            if name not in known:
                refuse(f"{self.project.toml_path}: there is no extension '{name}'", f"there are {', '.join(known)}, and a project cannot bring one of its own")
        self.is_project = self.project is not None and (not path or here.is_dir() or here.name == MANIFEST)
        self.path = str(self.project.entry_path()) if self.is_project else path

    def read(self, path=None, mode="check", enable=(), disable=(), target=None, remember=False, **options) -> "Checked":
        """`remember`: functions that had no mistake the last time and did not change come without their bodies (sema/facts/memory.py)."""
        if not (path or self.path):
            refuse(f"which file? There is no {MANIFEST} in this folder", "name a .klo file, or write a kaelo.toml")
        return Checked(self, path or self.path, mode, enable, disable, target, options, remember)


class Checked:
    """A program that has passed every check, and the extensions that have a say in what becomes of it."""
    def __init__(self, front: Front, path, mode, enable, disable, target, options, remember):
        registry = front.registry
        self.front, self.path, self.typed = front, str(path), None
        try:
            program = load_program(path, target, front.include_dirs)
        except ParseError as wrong:
            raise Refused(wrong.diagnostic) from None
        self.stop_for(registry.validate_attributes(program))
        self.active = registry.active_extensions(mode, front.project, enable, disable)
        self.context = ExtensionContext(mode, dict(front.project.extensions) if front.project else {}, front.project, options)
        self.program = self.stage("on_ast", program)
        self.memory = None
        if remember and not (front.project and front.project.extensions):
            from sema.facts.memory import Memory
            self.memory = Memory(path, (mode, target, front.include_dirs, [e.name for e in self.active]), followed={a for e in self.active if e.on_sema for a in e.attributes})
        typed, wrong = check_program(self.program, extra_attributes=registry.known_attributes(), memory=self.memory, attribute_flags=registry.attribute_flags())
        if self.memory and typed and self.memory.lacks(typed):
            typed, wrong = check_program(self.program, extra_attributes=registry.known_attributes(), attribute_flags=registry.attribute_flags())
            self.memory.lacks(typed)
        self.stop_for(wrong)
        self.context.metadata["typed"] = self.typed = typed
        self.typed = self.stage("on_sema", typed)

    def stop_for(self, wrong):
        if wrong:
            raise Refused([display.in_words(d, self.typed.namespace.as_written) for d in wrong] if self.typed else wrong)

    def stage(self, name, value):
        value, wrong = self.front.registry.run_stage(name, value, self.context, self.active)
        self.stop_for(wrong)
        return value

    def own_functions(self) -> list[tuple]:
        """(name, function) of what the program itself declares; not the library and not what an import brings."""
        typed = self.typed
        root = typed.namespace.root_unit.unit_id
        return [(n, typed.functions[n]) for n in typed.function_order or typed.functions
                if typed.functions[n].module_id == root and not typed.functions[n].ast.name.startswith("__")]

    def function_named(self, name) -> str:
        """The own function that somebody means by `total` or `Stack.push`."""
        own = self.own_functions()
        found = [n for n, _ in own if name == plain_name(n)] or [n for n, tf in own if name == tf.ast.name]
        if len(found) != 1:
            refuse(f"'{name}' may be {' or '.join(map(plain_name, found))}" if found else f"there is no function '{name}'", code=ErrorCode.E210_BAD_CALL)
        return found[0]
