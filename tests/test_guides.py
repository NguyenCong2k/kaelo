"""Every piece of Kaelo in the guides is checked, and what stands below it is what `kaelo check` says; one with a `main` prints what stands below it, and leaves no memory behind."""
from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from cases import kaelo

DOCS = Path(__file__).resolve().parents[1] / "docs"
BLOCK = re.compile(r"(?ms)^```kaelo ?([\w.]*)\n(.*?)^```\n(?:```text\n(.*?)^```$)?")
PYTHON = re.compile(r"(?ms)^```python\n(.*?)^```\n```text\n(.*?)^```$")


class Guides(unittest.TestCase):
    def follow(self, name: str, least=5):
        text = (DOCS / name).read_text(encoding="utf-8")
        found = 0
        with tempfile.TemporaryDirectory(ignore_cleanup_errors=True) as tmp:
            for m in BLOCK.finditer(text):
                found += 1
                file = Path(tmp) / (m[1] or "a.klo")
                file.write_text(m[2], encoding="utf-8", newline="\n")
                with self.subTest(f"{name}:{text[:m.start()].count(chr(10)) + 1}"):
                    if "fn main()" not in m[2]:
                        done = kaelo("check", file, cwd=tmp)
                        self.assertEqual(done.returncode, int(bool(m[3])), done.stdout + done.stderr)
                        if m[3]:
                            self.assertEqual(done.stdout.replace(str(file.parent) + "\\", "").replace(file.parent.as_posix() + "/", ""), m[3])
                        continue
                    for how in ([], ["--interp"]):
                        done = kaelo("run", file, *how, cwd=tmp)
                        self.assertEqual((done.stdout, done.stderr, done.returncode), (m[3] or "", "", 0), how)
            for m in PYTHON.finditer(text):  # it imports a file that stands above it
                (Path(tmp) / "use.py").write_text(m[1], encoding="utf-8")
                done = subprocess.run([sys.executable, "-B", "use.py"], cwd=tmp, env={**os.environ, "PYTHONPATH": str(DOCS.parent / "python")}, capture_output=True, text=True, timeout=100)
                self.assertEqual((done.stdout, done.stderr), (m[2], ""))
        self.assertGreaterEqual(found, least)

    def test_guide(self):
        self.follow("GUIDE.md")

    def test_readme(self):
        self.follow("../README.md", 1)

    def test_links(self):
        """Every link to a file or to a heading leads somewhere."""
        for page in (*DOCS.glob("*.md"), *DOCS.parent.glob("*.md")):
            for to, _, part in (x.partition("#") for x in re.findall(r"\]\(([^)\s]+)\)", re.sub(r"(?ms)^```.*?^```|`[^`\n]+`", "", page.read_text(encoding="utf-8"))) if "://" not in x):
                there = page.parent / to if to else page
                self.assertTrue(there.exists(), f"{page.name}: {to}")
                if part:
                    heads = re.findall(r"(?m)^#+ (.+)$", there.read_text(encoding="utf-8"))
                    self.assertIn(part, [re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in heads], page.name)

    def test_everything_at_once(self):
        native, interpreted = (kaelo("run", DOCS / "SYNTAX.klo", *how) for how in ([], ["--interp"]))
        self.assertEqual((native.returncode, native.stderr), (0, ""))
        self.assertEqual(native.stdout, interpreted.stdout)

    def test_advanced(self):
        self.follow("ADVANCED.md")


if __name__ == "__main__":
    sys.exit(unittest.main())
