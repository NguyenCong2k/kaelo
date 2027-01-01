"""Reads kaelo.toml."""
from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from core.diagnostics import Diagnostic, ErrorCode, Span


@dataclass
class ProjectConfig:
    toml_path: Path
    root_dir: Path
    name: str
    entry: str
    emit: str = "dll"
    src_dir: str = "src"
    tests_dir: str = "tests"
    bindgen_targets: tuple[str, ...] = ()
    bindgen_out_dir: str = "generated"
    build_cpu: str = "avx2"
    build_out_dir: str = "build"
    test_before_release: bool = False
    heap_stats: bool | None = None  # None: not in a released program
    include_dirs: tuple[str, ...] = ()
    search_dirs: tuple[str, ...] = ()
    libs: tuple[str, ...] = ()
    files: tuple[str, ...] = ()
    extensions: dict[str, dict[str, Any]] = field(default_factory=dict)

    def entry_path(self) -> Path:
        return self.root_dir / self.entry

    def src_path(self) -> Path:
        return self.root_dir / self.src_dir

    def tests_path(self) -> Path:
        return self.root_dir / self.tests_dir

    def default_output_path(self, profile: str = "debug", target: str = "win64") -> Path:
        ext_map = {
            "dll": ".dylib" if target == "macos-arm64" else (".so" if target.startswith("linux") else ".dll"),
            "so": ".so",
            "exe": "" if target != "win64" else ".exe",
            "obj": ".o" if target != "win64" else ".obj",
            "ll": ".ll",
        }
        suffix = ext_map.get(self.emit, ".dll")
        sub = "release" if profile == "release" else "debug"
        return self.root_dir / self.build_out_dir / sub / f"{self.name}{suffix}"

    def bindgen_output_base(self) -> Path:
        return self.root_dir / self.bindgen_out_dir / self.name


def find_project_toml(start: Path | str | None = None) -> Path | None:
    p = Path(start).resolve() if start is not None else Path.cwd().resolve()
    if p.is_file():
        if p.name == "kaelo.toml":
            return p
        p = p.parent
    cur = p
    for _ in range(8):
        cand = cur / "kaelo.toml"
        if cand.is_file():
            return cand
        if cur.parent == cur:
            break
        cur = cur.parent
    return None


def _cfg_err(path: Path, msg: str, fix: str | None = None) -> Diagnostic:
    return Diagnostic(
        ErrorCode.E104_INVALID_SYNTAX,
        f"kaelo.toml: {msg}",
        span=Span(str(path), 1, 1, 1),
        suggested_fix=fix,
    )


def load_project_config(path: Path | str) -> tuple[ProjectConfig | None, list[Diagnostic]]:
    p = Path(path).resolve()
    if p.is_dir():
        p = p / "kaelo.toml"
    if not p.is_file():
        return None, [_cfg_err(p, f"manifest not found: {p}", "create a kaelo.toml in the project root")]
    import tomllib
    try:
        raw_bytes = p.read_bytes()
        data = tomllib.loads(raw_bytes.decode("utf-8-sig"))  # Notepad puts a BOM in front sometimes
    except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        return None, [_cfg_err(p, f"invalid TOML syntax: {exc}", "fix TOML syntax in kaelo.toml")]

    diags: list[Diagnostic] = []

    def inside(what, folder):
        """A project that somebody else wrote puts nothing outside of its own folder."""
        if not (p.parent / folder).resolve().is_relative_to(p.parent):
            diags.append(_cfg_err(p, f"{what} is outside of the project: '{folder}'", "name a folder of the project; 'kaelo build -o' puts a file anywhere"))
    proj = data.get("project")
    if not isinstance(proj, dict):
        return None, [_cfg_err(p, "missing [project] table", "add [project] with name and entry")]

    name = proj.get("name")
    entry = proj.get("entry")
    if not isinstance(name, str) or not name.strip():
        diags.append(_cfg_err(p, "[project].name must be a non-empty string", 'set name = "my_engine"'))
    elif re.search(r'[\\/:*?"<>|]', name) or name.strip(". ") != name:
        diags.append(_cfg_err(p, f"[project].name becomes the name of a file, and {name!r} cannot be one", 'write a name such as "my_engine"'))
    if not isinstance(entry, str) or not entry.strip():
        diags.append(_cfg_err(p, "[project].entry must be a non-empty string", 'set entry = "src/engine.klo"'))

    emit = proj.get("emit", "dll")
    if emit not in ("dll", "exe", "so", "obj", "ll"):
        diags.append(_cfg_err(p, f"[project].emit must be one of dll/exe/so/obj/ll, got {emit!r}"))

    src_dir = proj.get("src_dir", "src")
    tests_dir = proj.get("tests_dir", "tests")
    if not isinstance(src_dir, str) or not isinstance(tests_dir, str):
        diags.append(_cfg_err(p, "[project].src_dir and tests_dir must be strings"))
    for what, folder in (("[project].entry", entry), ("[project].src_dir", src_dir), ("[project].tests_dir", tests_dir)):
        if isinstance(folder, str) and folder.strip():
            inside(what, folder)

    bg = data.get("bindgen", {})
    if not isinstance(bg, dict):
        diags.append(_cfg_err(p, "[bindgen] must be a table"))
        bg = {}
    bg_targets = bg.get("targets", [])
    if not isinstance(bg_targets, list) or any(t not in ("cs", "py") for t in bg_targets):
        diags.append(_cfg_err(p, "[bindgen].targets must be a list of 'cs' and/or 'py'"))
        bg_targets = []
    bg_out = bg.get("out_dir", "generated")
    if not isinstance(bg_out, str):
        diags.append(_cfg_err(p, "[bindgen].out_dir must be a string"))
        bg_out = "generated"
    inside("[bindgen].out_dir", bg_out)

    bld = data.get("build", {})
    if not isinstance(bld, dict):
        diags.append(_cfg_err(p, "[build] must be a table"))
        bld = {}
    cpu = bld.get("cpu", "avx2")
    if cpu not in ("avx2", "neon", "generic"):
        diags.append(_cfg_err(p, f"[build].cpu must be 'avx2', 'neon', or 'generic', got {cpu!r}"))
    test_before_release = bld.get("test_before_release", False)
    if not isinstance(test_before_release, bool):
        diags.append(_cfg_err(p, "[build].test_before_release must be a boolean"))
    heap_stats = bld.get("heap_stats")
    if heap_stats is not None and not isinstance(heap_stats, bool):
        diags.append(_cfg_err(p, "[build].heap_stats must be a boolean"))
        heap_stats = True
    build_out_dir = bld.get("out_dir", "build")
    if not isinstance(build_out_dir, str):
        diags.append(_cfg_err(p, "[build].out_dir must be a string"))
        build_out_dir = "build"
    inside("[build].out_dir", build_out_dir)

    exts_raw = data.get("extensions", {})
    if not isinstance(exts_raw, dict):
        diags.append(_cfg_err(p, "[extensions] must be a table"))
        exts_raw = {}
    exts: dict[str, dict[str, Any]] = {}
    for ename, ecfg in exts_raw.items():
        if not isinstance(ecfg, dict):
            diags.append(_cfg_err(p, f"[extensions.{ename}] must be a table"))
            continue
        if "enabled" in ecfg and not isinstance(ecfg["enabled"], bool):
            diags.append(_cfg_err(p, f"[extensions.{ename}].enabled must be a boolean"))
            continue
        if "on" in ecfg and (not isinstance(ecfg["on"], list) or not all(isinstance(x, str) for x in ecfg["on"])):
            diags.append(_cfg_err(p, f"[extensions.{ename}].on must be a list of mode strings"))
            continue
        if "path" in ecfg:
            diags.append(_cfg_err(p, f"[extensions.{ename}].path: a project cannot bring an extension of its own", "leave it out: only built-in extensions are allowed"))
            continue
        exts[ename] = dict(ecfg)

    if diags:
        return None, diags

    link = data.get("link", data.get("ffi", {}))
    if not isinstance(link, dict):
        return None, [_cfg_err(p, "[link] must be a table")]
    for key in ("include_dirs", "search_dirs", "libs", "files"):
        values = link.get(key, [])
        if not isinstance(values, list) or not all(isinstance(v, str) and v.strip() for v in values):
            return None, [_cfg_err(p, f"[link].{key} must be an array of nonempty strings")]
    for key in ("include_dirs", "search_dirs", "files"):
        for folder in link.get(key, ()):
            inside(f"[link].{key}", folder)
    if diags:
        return None, diags
    return ProjectConfig(
        search_dirs=tuple(str((p.parent / v).resolve()) for v in link.get("search_dirs", ())),
        include_dirs=tuple(str((p.parent / v).resolve()) for v in link.get("include_dirs", ())),
        libs=tuple(link.get("libs", ())),
        files=tuple(str((p.parent / v).resolve()) for v in link.get("files", ())),
        toml_path=p,
        root_dir=p.parent,
        name=name.strip(),
        entry=entry.strip(),
        emit=emit,
        src_dir=src_dir,
        tests_dir=tests_dir,
        bindgen_targets=tuple(bg_targets),
        bindgen_out_dir=bg_out,
        build_cpu=cpu,
        build_out_dir=build_out_dir,
        test_before_release=test_before_release,
        heap_stats=heap_stats,
        extensions=exts,
    ), []


def link_args(cfg, target, dirs=(), libs=(), files=()):
    dirs = [*getattr(cfg, "search_dirs", ()), *dirs]
    out = [*files, *("-L" + d for d in dirs)]
    for lib in (*getattr(cfg, "libs", ()), *libs):
        local = next((Path(d) / (lib + ".lib") for d in dirs if (Path(d) / (lib + ".lib")).is_file()), None)
        out.append(str(local.resolve()) if target == "win64" and local else "-l" + lib)
    return out


def child_env(cfg, dirs=()):
    import os
    import sys
    env = os.environ.copy()
    key = "PATH" if os.name == "nt" else ("DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH")
    paths = [*getattr(cfg, "search_dirs", ()), *dirs]
    if paths:
        env[key] = os.pathsep.join([*(str(Path(d).resolve()) for d in paths), env.get(key, "")])
    return env
