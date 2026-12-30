"""Kaelo for Python. `import kaelo.importer`, and then `import fast_blur` finds fast_blur.klo."""


class KaeloError(RuntimeError):
    """The Kaelo function stopped itself: its words say why and where. What it was changing may be half done."""


def _compiler():
    from pathlib import Path
    here = Path(__file__).resolve().parent
    return here / "compiler" if (here / "compiler").is_dir() else here.parents[1]  # installed, or among the sources


COMPILER = _compiler()
