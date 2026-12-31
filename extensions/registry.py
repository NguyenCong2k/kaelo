"""Extensions: what gives a meaning to attributes such as @test and @gpu."""
from __future__ import annotations

from dataclasses import dataclass, field
from importlib import import_module
from pathlib import Path
from typing import Any, Callable

from core.diagnostics import Diagnostic, ErrorCode

CORE_FUNC_ATTRS = frozenset({"export_c"})
CORE_STRUCT_ATTRS = frozenset({"repr_c"})
HERE = Path(__file__).resolve().parent


@dataclass
class ExtensionContext:
    mode: str                                       # "debug" | "release" | "test" | "check"
    config: dict[str, dict[str, Any]] = field(default_factory=dict)
    project: Any = None
    cli_args: dict[str, Any] = field(default_factory=dict)
    diagnostics: list[Diagnostic] = field(default_factory=list)
    metadata: dict[str, Any] = field(default_factory=dict)
    hook_trace: list[dict[str, Any]] = field(default_factory=list)

    def ext_config(self, name: str) -> dict[str, Any]:
        return dict(self.config.get(name, {}))


@dataclass
class KaeloExtension:
    name: str
    attributes: tuple[str, ...] = ()
    priority: int = 100
    default_modes: tuple[str, ...] = ()
    on_ast: Callable[[Any, ExtensionContext], Any] | None = None
    on_sema: Callable[[Any, ExtensionContext], Any] | None = None
    on_ir: Callable[[str, ExtensionContext], Any] | None = None
    add_build_args: Callable[[Any], None] | None = None
    cert_options: tuple[str, ...] = ()
    prepare_build: Callable[[Any, str, Any], dict[str, Any] | None] | None = None
    report_build: Callable[[ExtensionContext, dict[str, Any]], list[str]] | None = None
    cert_how: Callable[[Any, ExtensionContext, dict[str, Any]], dict[str, Any]] | None = None
    attribute_flags: dict[str, tuple[str, ...]] = field(default_factory=dict)  # attr name -> semantic flags carried by TypedFunction
    validate_attribute: Callable[[Any, Any], list[Diagnostic]] | None = None  # (function/method, attribute) -> diagnostics


class ExtensionRegistry:
    """The extensions there are, always in the same order."""

    def __init__(self):
        self._extensions: dict[str, KaeloExtension] = {}

    def register(self, ext: KaeloExtension) -> None:
        if not isinstance(ext, KaeloExtension) or not ext.name:
            raise ValueError("extension must be a KaeloExtension with a non-empty name")
        self._extensions[ext.name] = ext

    def list_extensions(self) -> list[KaeloExtension]:
        return sorted(self._extensions.values(), key=lambda e: (e.priority, e.name))

    def load_builtins(self) -> None:
        """Each folder beside this file that has a plugin.py. A project brings none of its own: it would be a program that runs when
        somebody only looks at the project."""
        for plugin in sorted(HERE.glob("*/plugin.py")):
            self.register(import_module(f"extensions.{plugin.parent.name}.plugin").EXTENSION)

    def known_attributes(self) -> set[str]:
        attrs = set(CORE_FUNC_ATTRS)
        for ext in self._extensions.values():
            attrs.update(ext.attributes)
        return attrs

    def attribute_flags(self) -> dict[str, frozenset[str]]:
        """Semantic flags that each extension attaches to its own attributes; sema carries them without knowing names."""
        out: dict[str, set[str]] = {}
        for ext in self._extensions.values():
            for name, flags in ext.attribute_flags.items():
                out.setdefault(name, set()).update(flags)
        return {name: frozenset(flags) for name, flags in out.items()}

    def add_build_args(self, parser) -> None:
        """Let each installed extension declare its own `kaelo build` options."""
        for ext in self.list_extensions():
            if ext.add_build_args is not None:
                ext.add_build_args(parser)

    def cert_options(self) -> tuple[str, ...]:
        """Option names from installed extensions that decide what a build produces."""
        seen: dict[str, None] = {}
        for ext in self.list_extensions():
            for name in ext.cert_options:
                seen[name] = None
        return tuple(seen)

    def prepare_build(self, ns, profile: str, project) -> tuple[list[str], list[str], dict[str, Any]]:
        """Collect enable/disable overrides and normalized CLI options from extensions before `front.read`."""
        enable: list[str] = []
        disable: list[str] = []
        options: dict[str, Any] = {}
        for ext in self.list_extensions():
            if ext.prepare_build is None:
                continue
            out = ext.prepare_build(ns, profile, project)
            if not out:
                continue
            enable.extend(out.get("enable", ()))
            disable.extend(out.get("disable", ()))
            options.update(out.get("options", {}))
        return enable, disable, options

    def report_build(self, ctx: ExtensionContext, made: dict[str, Any], extensions: list[KaeloExtension]) -> list[str]:
        lines: list[str] = []
        for ext in sorted(extensions, key=lambda e: (e.priority, e.name)):
            if ext.report_build is not None:
                lines.extend(ext.report_build(ctx, made) or ())
        return lines

    def cert_how(self, ns, ctx: ExtensionContext, made: dict[str, Any], extensions: list[KaeloExtension]) -> dict[str, Any]:
        extra: dict[str, Any] = {}
        for ext in sorted(extensions, key=lambda e: (e.priority, e.name)):
            if ext.cert_how is not None:
                extra.update(ext.cert_how(ns, ctx, made) or {})
        return extra

    def active_extensions(
        self,
        mode: str,
        project_cfg=None,
        enable_exts: tuple[str, ...] | list[str] = (),
        disable_exts: tuple[str, ...] | list[str] = (),
    ) -> list[KaeloExtension]:
        en = set(enable_exts or ())
        dis = set(disable_exts or ())
        proj_exts = getattr(project_cfg, "extensions", {}) if project_cfg is not None else {}
        selected: list[KaeloExtension] = []
        for ext in self.list_extensions():
            if ext.name in dis:
                continue
            if ext.name in en:
                selected.append(ext)
                continue
            if ext.name in proj_exts:
                ecfg = proj_exts[ext.name]
                if not ecfg.get("enabled", True):
                    continue
                on_modes = ecfg.get("on")
                if on_modes is not None:
                    if mode in on_modes:
                        selected.append(ext)
                elif not ext.default_modes or mode in ext.default_modes:
                    selected.append(ext)
                continue
            if mode in ext.default_modes:
                selected.append(ext)
        return sorted(selected, key=lambda e: (e.priority, e.name))

    def validate_semantics(self, program) -> list[Diagnostic]:
        """Call each owning extension's attribute validator without deciding whether a name is known (sema may do that)."""
        diags: list[Diagnostic] = []
        units = list(getattr(program, "modules", ()) or ())
        progs = [u.program for u in units] if units else [program]
        for pr in progs:
            for fn in getattr(pr, "functions", ()):
                for attr in getattr(fn, "attributes", ()):
                    for ext in self.list_extensions():
                        if ext.validate_attribute is not None and attr.name in ext.attributes:
                            diags.extend(ext.validate_attribute(fn, attr) or ())
                            break
            for imp in getattr(pr, "impls", ()):
                for method in getattr(imp, "methods", ()):
                    for attr in getattr(method, "attributes", ()):
                        for ext in self.list_extensions():
                            if ext.validate_attribute is not None and attr.name in ext.attributes:
                                diags.extend(ext.validate_attribute(method, attr) or ())
                                break
        return diags

    def validate_attributes(self, program) -> list[Diagnostic]:
        """Guardrail #1: reject any unknown/unregistered @ attribute with E105_UNKNOWN_ATTRIBUTE, then run semantic validators."""
        allowed_fn = self.known_attributes()
        allowed_st = set(CORE_STRUCT_ATTRS) | allowed_fn
        diags: list[Diagnostic] = []

        def _check_attr(attr, allowed: set[str], target_kind: str):
            if attr.name in allowed:
                return
            from difflib import get_close_matches
            close = get_close_matches(attr.name, sorted(allowed), n=1, cutoff=0.6)
            fix = (f"did you mean '@{close[0]}'?" if close
                   else f"there are: {', '.join('@' + a for a in sorted(allowed))}")
            diags.append(Diagnostic(
                ErrorCode.E105_UNKNOWN_ATTRIBUTE,
                f"unknown {target_kind} attribute '@{attr.name}'",
                span=getattr(attr, "span", None),
                node_id=getattr(attr, "node_id", None),
                suggested_fix=fix,
            ))

        units = list(getattr(program, "modules", ()) or ())
        progs = [u.program for u in units] if units else [program]
        for pr in progs:
            for fn in getattr(pr, "functions", ()):
                for a in getattr(fn, "attributes", ()):
                    _check_attr(a, allowed_fn, "function")
            for imp in getattr(pr, "impls", ()):
                for m in getattr(imp, "methods", ()):
                    for a in getattr(m, "attributes", ()):
                        _check_attr(a, allowed_fn, "method")
            for st in getattr(pr, "structs", ()):
                for a in getattr(st, "attributes", ()):
                    _check_attr(a, allowed_st, "struct")
        return diags if diags else self.validate_semantics(program)

    def run_stage(
        self,
        stage: str,
        target: Any,
        ctx: ExtensionContext,
        extensions: list[KaeloExtension],
    ) -> tuple[Any, list[Diagnostic]]:
        """Guardrail #2: execute hooks strictly in deterministic (priority, name) order."""
        ordered = sorted(extensions, key=lambda e: (e.priority, e.name))
        cur = target
        for ext in ordered:
            hook = getattr(ext, stage, None)
            if hook is None:
                continue
            ctx.hook_trace.append({"stage": stage, "priority": ext.priority, "name": ext.name})
            try:
                res = hook(cur, ctx)
            except Exception as exc:
                ctx.diagnostics.append(Diagnostic(
                    ErrorCode.E402_CODEGEN_ERROR,
                    f"extension '{ext.name}' failed in {stage}: {type(exc).__name__}: {exc}",
                ))
                return None, list(ctx.diagnostics)
            if ctx.diagnostics:
                return None, list(ctx.diagnostics)
            if res is not None:
                cur = res
        return cur, []


def build_default_registry() -> ExtensionRegistry:
    registry = ExtensionRegistry()
    registry.load_builtins()
    return registry
