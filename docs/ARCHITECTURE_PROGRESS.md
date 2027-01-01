# Tiến độ kiến trúc Kaelo theo RFC 43781a2

Tài liệu nền: [`Kaelo-Architecture-RFC-43781a2.md`](Kaelo-Architecture-RFC-43781a2.md), `ARCHITECTURE.md`.
Thời điểm bắt đầu: HEAD `43781a2`. Ghi chú: trong repo không có `AGENTS.md` (đã kiểm tra `git ls-files` và tìm đệ quy); `ARCHITECTURE.md` đã được đọc và dùng làm ràng buộc nền.

## Nguyên tắc thực hiện

- Một quy tắc ngữ nghĩa chỉ có một định nghĩa vận hành; các lớp khác đọc lại cùng dữ liệu đó.
- Không nới verifier/contract để qua test; `MirUnsupported` phải rõ ràng thay vì xấp xỉ âm thầm.
- Giữ oracle toán học độc lập của prover (`tools/floats.py`, `tools/linear.py`, `tools/proof/`).
- Giữ parity AST interpreter ↔ MIR interpreter ↔ native debug/release.
- Mỗi giai đoạn có test/kiểm chứng và commit riêng.

## Giai đoạn 1 — Thống nhất nơi định nghĩa luật

Trạng thái: **đã hoàn tất và nghiệm thu cục bộ**.

### Quyết định kỹ thuật

- **f32 rounding**: `core/layout.py::round_float(value, "f32")` là định nghĩa vận hành duy nhất cho làm tròn một bước (kể cả số nguyên lớn). `interp/library.py::_r32`, `mir/scalars.py::to_f32`, định dạng số `mir/builtins.py::_shortest` và hằng số LLVM `codegen/base.py::float_literal` đều gọi hàm này. Oracle phân số/IEEE trong `tools/floats.py` và `tools/proof/` được giữ độc lập có chủ ý để kiểm chứng chéo.
- **Quyền sở hữu toán hạng**: `core/ops.py::OpSpec.mir_roles` khai báo vai trò toán hạng cho nhóm thao tác tiêu thụ (`vec_push`, `vec_resize`, `array_of`, `array_fill`, `lib_insert`, `lib_set_insert`, `lib_box`, `lib_mutex_new`). `MIR_INTERNAL_OPS` khai báo riêng 9 thao tác nội bộ của MIR (`__len`, `__getitem`, `__setitem`, `__iter_item`, `__clone`, `__const_seq`, `__box_share`, `mutex_get`, `mutex_set`), cùng hợp đồng `OpSpec`.
- **Một nguồn cho metadata `moved`**: `mir_required_moved(kind, arg_owned)` suy ra tập chỉ số bắt buộc từ `mir_roles` + kiểu owned; lowering dùng `mir_move_operands`/`mir_required_moved` thay vì bảng hardcode; verifier đối chiếu `set(instr.moved)` với tập bắt buộc, báo thiếu/thừa. Không áp luật máy móc "mọi vector đều move": chỉ toán hạng có kiểu owned tại vị trí `move` mới bắt buộc.
- **Box dùng chung của closure**: tách thành thao tác nội bộ `__box_share` (vai trò `share`, không tiêu thụ quyền sở hữu). Biến owned mượn được (borrowed/inout) khi bị closure bắt giữ dùng hộp dùng chung thay vì giả `vec_push`; closure tiêu thụ biến owned thật vẫn dùng `vec_push` + `moved`.
- **Verifier `Alias`**: `Alias` chỉ được ghi vào local không owned vì nguồn vẫn giữ quyền sở hữu; đích owned bị từ chối.
- **Kiểm tra chữ ký**: `mir/builtins.py::validate_builtin` giữ các quy tắc kiểu phức tạp; metadata ownership không nhân bản ở đó.

### Tệp thay đổi chính

- `core/ops.py` — `mir_roles`, `MIR_INTERNAL_OPS`, `mir_spec`, `mir_move_operands`, `mir_required_moved`.
- `mir/lower.py` — `_builtin_moved`/`_required_moved` đọc spec; `__box_share` cho closure bắt giữ biến owned mượn.
- `mir/builtins.py`, `mir/interpret.py` — thêm `__box_share` vào `SUPPORTED_KINDS`, thực thi và `validate_builtin`; bỏ bản sao `r32` trong định dạng số.
- `mir/verify.py` — bắt buộc `moved` đúng theo spec; từ chối `Alias` có đích owned.
- `core/layout.py`, `interp/library.py`, `mir/scalars.py`, `codegen/base.py` — một hàm làm tròn f32.
- `tests/test_mir.py`, `tests/test_architecture.py`, `tests/test_mir_parity.py` — hồi quy và parity.

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_mir tests.test_architecture` → `Ran 33 tests ... OK`.
- `python -B -m unittest tests.test_mir_parity.MirParity.test_three_way_conformance_table` → `Ran 1 test in 24.269s ... OK` (gồm ca closure bắt giữ `mut v: [int]` dùng `__box_share`).
- Test hồi quy mới:
  - `test_verifier_builtin_and_function_pointer_matrix`: bản MIR thiếu `moved` ở `vec_push`, `array_of`, `lib_insert` bị từ chối; `__box_share` mang `moved` bị từ chối; `Alias` đích owned bị từ chối.
  - `test_lowered_mir_ownership_tampering_is_rejected`: hạ MIR từ mã nguồn hợp lệ (`t0` trong RFC), sửa `vec_push.moved` thành `()` → `MirVerifyError`; đánh dấu đích `Alias` của receiver là owned → `MirVerifyError`.
  - `vec_push` với phần tử không owned (`Vec[i64]` chứa `i64`) vẫn hợp lệ với `moved=()`.
  - `closure_borrowed_capture`: lowering sinh `__box_share`, verifier chấp nhận, AST và MIR cùng giá trị.

### Ghi nhận giới hạn

- `validate_builtin` vẫn chứa các nhánh quy tắc kiểu riêng cho từng thao tác; nhóm ownership đã dùng metadata chung, nhưng chưa chuyển toàn bộ 87 thao tác sang bảng mô tả kiểu. Đây là nợ kỹ thuật có ý thức, không ảnh hưởng tiêu chí nghiệm thu Giai đoạn 1.
- Prover/codegen production vẫn đọc typed AST; MIR là đường song song đã kiểm chứng.

## Giai đoạn 2 — Hợp nhất cách xác định vị trí

Trạng thái: **đã hoàn tất và nghiệm thu cục bộ**.

### Quyết định kỹ thuật

- `mir/lower.py::_place(target, node)` là đường duy nhất tách biểu thức vị trí thành `(root local, steps)` với bốn dạng `Var` / `Field` / `TupleIndex` / `Index` (kể cả bước hộp `index` của closure và bước `slot` của map).
- `_read_steps` (đọc giá trị), `_lower_alias` (tạo alias không copy), `_update_steps`/`_write_steps` (ghi trả và drop lá cũ) đều tiêu thụ cùng `(root, steps)`; khác biệt read/alias/write nằm ở emitter cuối, không lặp lại cách đi qua vị trí.
- `_lower_alias` trước khi hạ chỉ số dùng `_alias_place_type` kiểm tra tĩnh xem biểu thức có đường lưu trữ hay không. Nếu không (ví dụ `f().field`, `.len` tính toán, hằng, con trỏ hàm), nó quay sang `lower_expr` mà chưa phát lệnh nào, nên chỉ số có hiệu ứng không bị tính hai lần. Với vị trí hợp lệ, chỉ số được hạ đúng một lần trong `_place`.
- Quy tắc copy/giá trị giữ nguyên: `Alias` chỉ chia sẻ vùng lưu trữ, local đích không owned; `Copy` vẫn dùng cho giá trị không owned / bản sao sâu theo logic cũ; `_write_steps` vẫn drop lá cũ trước khi gán lá mới và giữ nguyên thứ tự copy của struct/tuple.

### Tệp thay đổi chính

- `mir/lower.py` — `_alias_place_type`, `_lower_alias` dùng chung `_place`; `_required_moved` từ Giai đoạn 1.
- `tests/test_mir.py` — `nested_alias_test` (alias lồng qua struct → struct → mảng → slice), `side_effect_index` (chỉ số có hiệu ứng cho cả ghi và phương thức), `stage2_call_old_place` (`old(v[i])` qua tham số inout với chỉ số có hiệu ứng), `deep_place_old_bad`/`deep_place_new_bad` (thứ tự drop lá cũ/mới qua trường lồng nhau).

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_mir tests.test_architecture` → `Ran 33 tests ... OK`.
- `python -B -m unittest tests.test_mir_parity.MirParity.test_three_way_conformance_table` → `Ran 1 test in 25.200s ... OK` (parity ba chiều AST/MIR/native debug+release).

## Giai đoạn 3 — Ghi và so sánh quyết định kiểm tra

Trạng thái: **chưa bắt đầu**.

## Giai đoạn 4 — Thí điểm MIR → LLVM

Trạng thái: **chưa bắt đầu**.

## Giai đoạn 5 — Xóa trùng lặp đã kiểm chứng

Trạng thái: **chưa bắt đầu**.
