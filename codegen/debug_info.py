"""What a debugger needs: PDB on Windows, DWARF elsewhere."""
from __future__ import annotations

import os
from pathlib import Path


def _esc(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


class DebugInfoBuilder:
    """Emits valid LLVM IR debug metadata (!DICompileUnit, !DIFile, !DISubprogram, !DILocation)."""

    def __init__(self, root_file: str, target: str = "win64"):
        self.target = target
        self._next_id = 0
        self._nodes: list[tuple[int, str]] = []
        self._files: dict[str, int] = {}
        self._locs: dict[tuple[int, int, int], int] = {}

        # Reserve !0 for DICompileUnit and !1 for root DIFile
        self.cu_id = self._alloc_id()
        root_p = Path(root_file).resolve() if root_file and root_file not in ("<input>", "<string>") else Path("input.klo")
        self.root_file_id = self.get_file(str(root_p))
        self.subroutine_ty_id = self._add_node("!DISubroutineType(types: !{})")
        # Empty tuple for subroutine types needs an actual metadata node
        empty_id = self._add_node("!{null}")
        self._nodes[-2] = (self.subroutine_ty_id, f"!DISubroutineType(types: !{empty_id})")

        # Populate !0 DICompileUnit
        cu_txt = (
            f'distinct !DICompileUnit(language: DW_LANG_C99, file: !{self.root_file_id}, '
            f'producer: "kaelo", isOptimized: false, runtimeVersion: 0, '
            f'emissionKind: FullDebug, splitDebugInlining: false)'
        )
        self._nodes.insert(0, (self.cu_id, cu_txt))

    def _alloc_id(self) -> int:
        i = self._next_id
        self._next_id += 1
        return i

    def _add_node(self, body: str) -> int:
        i = self._alloc_id()
        self._nodes.append((i, body))
        return i

    def get_file(self, filepath: str | None) -> int:
        key = filepath or "input.klo"
        if key in self._files:
            return self._files[key]
        p = Path(key)
        fname = p.name or "input.klo"
        dname = str(p.parent) if str(p.parent) not in ("", ".") else os.getcwd()
        fid = self._add_node(f'!DIFile(filename: "{_esc(fname)}", directory: "{_esc(dname)}")')
        self._files[key] = fid
        return fid

    def add_subprogram(self, name: str, linkage_name: str, filepath: str | None, line: int) -> int:
        fid = self.get_file(filepath)
        ln = max(1, int(line or 1))
        body = (
            f'distinct !DISubprogram(name: "{_esc(name)}", linkageName: "{_esc(linkage_name)}", '
            f'scope: !{fid}, file: !{fid}, line: {ln}, type: !{self.subroutine_ty_id}, '
            f'scopeLine: {ln}, spFlags: DISPFlagDefinition, unit: !{self.cu_id})'
        )
        return self._add_node(body)

    def location(self, sp_id: int, span) -> int:
        line = max(1, int(getattr(span, "line", 1) or 1)) if span is not None else 1
        col = max(1, int(getattr(span, "col", 1) or 1)) if span is not None else 1
        key = (sp_id, line, col)
        if key in self._locs:
            return self._locs[key]
        lid = self._add_node(f"!DILocation(line: {line}, column: {col}, scope: !{sp_id})")
        self._locs[key] = lid
        return lid

    def render_footer(self) -> list[str]:
        flag_ids: list[int] = []
        if self.target == "win64":
            flag_ids.append(self._add_node('!{i32 2, !"CodeView", i32 1}'))
            flag_ids.append(self._add_node('!{i32 2, !"Debug Info Version", i32 3}'))
        else:
            flag_ids.append(self._add_node('!{i32 7, !"Dwarf Version", i32 4}'))
            flag_ids.append(self._add_node('!{i32 2, !"Debug Info Version", i32 3}'))
        lines = [
            "",
            f"!llvm.dbg.cu = !{{!{self.cu_id}}}",
            f"!llvm.module.flags = !{{{', '.join(f'!{i}' for i in flag_ids)}}}",
        ]
        for nid, body in sorted(self._nodes, key=lambda x: x[0]):
            lines.append(f"!{nid} = {body}")
        return lines
