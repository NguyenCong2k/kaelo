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
        self._scope_file: dict[int, int] = {}
        self._types: dict[tuple[str, int, int], int] = {}
        self._expr_id: int | None = None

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
        sid = self._add_node(body)
        self._scope_file[sid] = fid
        return sid

    def add_lexical_block(self, parent_id: int, line: int, column: int = 1) -> int:
        """A lexical block scope under a subprogram/block (function body scope)."""
        fid = self._scope_file.get(parent_id, self.root_file_id)
        ln, col = max(1, int(line or 1)), max(1, int(column or 1))
        nid = self._add_node(
            f"distinct !DILexicalBlock(scope: !{parent_id}, file: !{fid}, line: {ln}, column: {col})")
        self._scope_file[nid] = fid
        return nid

    def add_basic_type(self, name: str, bits: int, encoding: int) -> int:
        """DIBasicType node: encoding 2=boolean, 4=float, 5=signed, 7=unsigned."""
        key = (name, max(1, int(bits)), int(encoding))
        if key not in self._types:
            self._types[key] = self._add_node(
                f'!DIBasicType(name: "{_esc(name)}", size: {key[1]}, encoding: {key[2]})')
        return self._types[key]

    def _add_composite(self, tag: str, name: str, size_bits: int, align_bits: int,
                       members: list[tuple[str, int, int]]) -> int:
        cid = self._alloc_id()
        self._nodes.append((cid, ""))
        member_ids = []
        for field_name, type_id, offset_bits in members:
            mid = self._add_node(
                f'distinct !DIDerivedType(tag: DW_TAG_member, name: "{_esc(field_name)}", '
                f'scope: !{cid}, file: !{self.root_file_id}, line: 1, baseType: !{type_id}, '
                f'size: 0, align: 8, offset: {int(offset_bits)})')
            member_ids.append(mid)
        elements = ""
        if member_ids:
            eid = self._add_node("!{" + ", ".join(f"!{i}" for i in member_ids) + "}")
            elements = f", elements: !{eid}"
        body = (f'distinct !DICompositeType(tag: {tag}, name: "{_esc(name)}", '
                f'scope: !{self.root_file_id}, file: !{self.root_file_id}, line: 1, '
                f'size: {max(1, int(size_bits))}, align: {max(1, int(align_bits))}{elements})')
        self._nodes = [(nid, body if nid == cid else txt) for nid, txt in self._nodes]
        return cid

    def add_struct_type(self, name: str, size_bits: int, align_bits: int,
                        members: list[tuple[str, int, int]]) -> int:
        """DICompositeType structure with member names/types/offsets (bits)."""
        return self._add_composite("DW_TAG_structure_type", name, size_bits, align_bits, members)

    def add_union_type(self, name: str, size_bits: int, align_bits: int,
                       members: list[tuple[str, int, int]]) -> int:
        """DICompositeType union with member names/types/offsets (bits)."""
        return self._add_composite("DW_TAG_union_type", name, size_bits, align_bits, members)

    def add_array_type(self, name: str, element_type: int, size_bits: int,
                       align_bits: int, count: int) -> int:
        """DICompositeType DW_TAG_array_type with a DISubrange count."""
        sub = self._add_node(f"!DISubrange(count: {int(count)})")
        elems = self._add_node(f"!{{!{sub}}}")
        body = (f'distinct !DICompositeType(tag: DW_TAG_array_type, name: "{_esc(name)}", '
                f'scope: !{self.root_file_id}, file: !{self.root_file_id}, line: 1, '
                f'size: {max(1, int(size_bits))}, align: {max(1, int(align_bits))}, '
                f'baseType: !{element_type}, elements: !{elems})')
        return self._add_node(body)

    def add_pointer_type(self, name: str = "ptr") -> int:
        key = (name, 64, 7)
        if key not in self._types:
            self._types[key] = self._add_node(
                f'distinct !DIDerivedType(tag: DW_TAG_pointer_type, name: "{_esc(name)}", '
                f'baseType: null, size: 64, align: 64)')
        return self._types[key]

    def add_variable(self, scope_id: int, name: str, line: int, type_id: int,
                     *, arg: int | None = None) -> int:
        fid = self._scope_file.get(scope_id, self.root_file_id)
        ln = max(1, int(line or 1))
        arg_field = f", arg: {int(arg)}" if arg is not None else ""
        return self._add_node(
            f'!DILocalVariable(name: "{_esc(name)}"{arg_field}, scope: !{scope_id}, '
            f'file: !{fid}, line: {ln}, type: !{type_id})')

    def declare_line(self, ptr_name: str, var_id: int) -> str:
        if self._expr_id is None:
            self._expr_id = self._add_node("!DIExpression()")
        return (f"call void @llvm.dbg.declare(metadata ptr {ptr_name}, "
                f"metadata !{var_id}, metadata !{self._expr_id})")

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
