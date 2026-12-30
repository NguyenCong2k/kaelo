"""The command `kaelo`, and `python -m kaelo`."""
import runpy
import sys

from . import COMPILER


def main():
    sys.path.insert(0, str(COMPILER))
    runpy.run_path(str(COMPILER / "kaelo.py"), run_name="__main__")


if __name__ == "__main__":
    main()
