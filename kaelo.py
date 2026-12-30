#!/usr/bin/env python3
"""python -B kaelo.py run|build|test|check|outline file.klo"""
import gc
import sys

from core import start

if __name__ == "__main__":
    gc.set_threshold(100_000)  # nearly everything that a compiler makes lives until it ends
    modules = start.modules()
    from tools.cli import main
    try:
        sys.exit(main())
    finally:
        modules.keep()
        start.sweep(modules.folder)
