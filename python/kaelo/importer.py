"""After `import kaelo.importer`, `import fast_blur` finds fast_blur.klo and offers its `@export_c` functions.

The first import builds a library, and so does the next one after a source has changed; every other one only loads it. A .klo file is built
only if it belongs to this project: it lies in the current folder or in that of the program that runs, or in the folder around them
that has a kaelo.toml. What is built lies there too, in `.kaelo-cache`: whoever can write to it can write to the program itself."""
from hashlib import sha256
from importlib.abc import Loader, MetaPathFinder
from importlib.util import spec_from_file_location
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

from . import COMPILER

DAY = 24 * 60 * 60


def projects() -> list[Path]:
    """The folders whose .klo files are ours to build."""
    program = getattr(sys.modules.get("__main__"), "__file__", None)
    found = []
    for start in (Path.cwd(), *[Path(program).parent] * bool(program)):
        start = start.resolve()
        found.append(next((d for d in (start, *start.parents) if (d / "kaelo.toml").is_file()), start))
    return found


def compiler_now() -> str:
    """Another compiler makes another library."""
    files = [(e.path, e.stat().st_mtime_ns, e.stat().st_size) for part in ("codegen", "core", "extensions", "mir", "runtime", "sema", "std", "syntax", "tools")
             for at, _, _ in os.walk(COMPILER / part) for e in os.scandir(at) if e.name.endswith((".py", ".c", ".cpp", ".klo"))]
    return sha256(repr((sys.version_info[:2], sorted(files))).encode()).hexdigest()


def hash_of(file: Path) -> str | None:
    try:
        return sha256(file.read_bytes()).hexdigest()
    except OSError:
        return None


def built(source: Path, project: Path) -> Path:
    """The Python file that calls the library made from `source`."""
    cache = project / ".kaelo-cache"
    here = cache / "import" / f"{source.stem}-{sha256(source.relative_to(project).as_posix().encode()).hexdigest()[:12]}"
    note, compiler = here / "made.json", compiler_now()
    try:
        made = json.loads(note.read_text(encoding="utf-8"))
        if made["compiler"] == compiler and all(hash_of(project / file) == was for file, was in made["sources"].items()) and (here / made["file"]).is_file():
            return here / made["file"]
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        pass  # not built yet
    # A library that some program uses cannot be written over, so each one has a folder of its own.
    started = time.time_ns()
    new = here / f"{started:x}-{os.getpid()}"
    new.mkdir(parents=True)
    if not (cache / ".gitignore").exists():
        (cache / ".gitignore").write_text("*\n", encoding="utf-8")
    ext = {"win32": ".dll", "darwin": ".dylib"}.get(sys.platform, ".so")
    command = [sys.executable, "-B", str(COMPILER / "kaelo.py"), "build", str(source), "-o", str(new / f"{source.stem}{ext}"), "--bindgen=py", "--no-heap-stats"]
    done = subprocess.run([*command, "--json"], capture_output=True, text=True, encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL)
    if done.returncode:
        shutil.rmtree(new, ignore_errors=True)
        why = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace", stdin=subprocess.DEVNULL)  # in words
        shutil.rmtree(new, ignore_errors=True)
        raise ImportError(f"{source.name} cannot be built\n{(why.stdout + why.stderr).strip() or done.stderr.strip()}", name=source.stem, path=str(source))
    answer = json.loads(done.stdout)
    file = Path(answer["bindgen"]["files"]["py"])
    sources = [Path(f) for f in answer["sources"]]
    if all(f.stat().st_mtime_ns < started for f in sources):  # else somebody wrote to it meanwhile: the next import builds it again
        part = here / f"{new.name}.json"
        part.write_text(json.dumps({"compiler": compiler, "file": file.relative_to(here).as_posix(),
                                    "sources": {f.relative_to(project).as_posix() if f.is_relative_to(project) else str(f): hash_of(f) for f in sources}}), encoding="utf-8")
        try:
            os.replace(part, note)
        except OSError:  # another program reads it right now
            part.unlink(missing_ok=True)
    for old in here.iterdir():
        if old.is_dir() and old != new and time.time() - old.stat().st_mtime > DAY:
            shutil.rmtree(old, ignore_errors=True)  # what is in use stays
    return file


class KaeloLoader(Loader):
    def __init__(self, source: Path, project: Path):
        self.source, self.project = source, project

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        file = built(self.source, self.project)
        module.__file__ = str(file)  # the library lies next to it
        exec(compile(file.read_bytes(), str(file), "exec"), module.__dict__)
        module.__file__ = str(self.source)


class KaeloFinder(MetaPathFinder):
    def find_spec(self, name, path=None, target=None):
        for folder in sys.path if path is None else path:
            source = Path(folder or ".") / f"{name.rpartition('.')[2]}.klo"
            if not source.is_file() or (source := source.resolve()).stem != name.rpartition(".")[2]:
                continue
            ours = projects()
            for project in ours:
                if source.is_relative_to(project):
                    return spec_from_file_location(name, source, loader=KaeloLoader(source, project))
            raise ImportError(f"'{source}' does not belong to this project, so it is not built: that is only done for files in {' or '.join(map(repr, dict.fromkeys(map(str, ours))))}",
                              name=name, path=str(source))
        return None


if not any(isinstance(f, KaeloFinder) for f in sys.meta_path):
    sys.meta_path.append(KaeloFinder())  # last: a Python module of the same name comes first
