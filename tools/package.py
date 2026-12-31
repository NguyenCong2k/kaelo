"""What `pip install .` calls to pack Kaelo (PEP 517 and 660). It needs nothing but Python, so nothing is downloaded to install it.

In the package, `kaelo/` is what a Python program imports, and `kaelo/compiler/` is the compiler as it lies here."""
from base64 import urlsafe_b64encode
from hashlib import sha256
import io
from pathlib import Path
import tarfile
import tomllib
import zipfile

ROOT = Path(__file__).resolve().parents[1]
COMPILER = "core", "syntax", "sema", "mir", "interp", "codegen", "runtime", "std", "extensions", "tools", "docs"
KINDS = {".py", ".klo", ".c", ".cpp", ".md"}


def about() -> dict:
    return tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["project"]


def files(*folders) -> list[Path]:
    return sorted(f for folder in folders for f in (ROOT / folder).rglob("*") if f.suffix in KINDS and "__pycache__" not in f.parts)


def metadata() -> str:
    a = about()
    lic = a.get("license", {}).get("text")
    lic_line = f"License: {lic}\n" if lic else ""
    return (f"Metadata-Version: 2.1\nName: {a['name']}\nVersion: {a['version']}\nSummary: {a['description']}\n{lic_line}Requires-Python: {a['requires-python']}\n"
            f"Description-Content-Type: text/markdown\n\n{(ROOT / a['readme']).read_text(encoding='utf-8')}")


def wheel(folder, inside: dict[str, bytes]) -> str:
    a = about()
    info = f"{a['name']}-{a['version']}.dist-info"
    lic_file = ROOT / "LICENSE"
    if lic_file.is_file():
        inside[f"{info}/LICENSE"] = lic_file.read_bytes()
    inside |= {f"{info}/METADATA": metadata().encode(), f"{info}/WHEEL": b"Wheel-Version: 1.0\nGenerator: kaelo\nRoot-Is-Purelib: true\nTag: py3-none-any\n",
               f"{info}/entry_points.txt": ("[console_scripts]\n" + "".join(f"{k} = {v}\n" for k, v in a["scripts"].items())).encode()}
    record = "".join(f"{name},sha256={urlsafe_b64encode(sha256(data).digest()).rstrip(b'=').decode()},{len(data)}\n" for name, data in inside.items())
    inside[f"{info}/RECORD"] = f"{record}{info}/RECORD,,\n".encode()
    name = f"{a['name']}-{a['version']}-py3-none-any.whl"
    with zipfile.ZipFile(Path(folder) / name, "w", zipfile.ZIP_DEFLATED) as out:
        for path, data in inside.items():
            out.writestr(zipfile.ZipInfo(path, (2020, 1, 1, 0, 0, 0)), data, zipfile.ZIP_DEFLATED)  # no time of day: the same source, the same file
    return name


def build_wheel(wheel_directory, config_settings=None, metadata_directory=None) -> str:
    python = {f.relative_to(ROOT / "python").as_posix(): f.read_bytes() for f in files("python")}
    compiler = {f"kaelo/compiler/{f.relative_to(ROOT).as_posix()}": f.read_bytes() for f in (ROOT / "kaelo.py", *files(*COMPILER))}
    return wheel(wheel_directory, python | compiler)


def build_editable(wheel_directory, config_settings=None, metadata_directory=None) -> str:
    """`pip install -e .`: whoever changes the compiler uses it as it lies here."""
    return wheel(wheel_directory, {"kaelo.pth": f"{ROOT / 'python'}\n".encode()})


def build_sdist(sdist_directory, config_settings=None) -> str:
    a = about()
    top = f"{a['name']}-{a['version']}"
    with tarfile.open(Path(sdist_directory) / f"{top}.tar.gz", "w:gz") as out:
        for f in (ROOT / "pyproject.toml", ROOT / a["readme"], *([ROOT / "LICENSE"] if (ROOT / "LICENSE").is_file() else ()), ROOT / "kaelo.py", *files("python", *COMPILER)):
            out.add(f, f"{top}/{f.relative_to(ROOT).as_posix()}")
        note, data = tarfile.TarInfo(f"{top}/PKG-INFO"), metadata().encode()
        note.size = len(data)
        out.addfile(note, io.BytesIO(data))
    return f"{top}.tar.gz"
