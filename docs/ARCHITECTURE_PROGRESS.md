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

Trạng thái: **đã hoàn tất và nghiệm thu cục bộ**.

### Quyết định kỹ thuật

- **Ba câu hỏi tách biệt**: (1) chương trình yêu cầu gì — định danh ổn định theo hàm + slot cấu trúc AST + hash văn bản (require) hoặc slot + hash biểu thức (bounds); (2) vì sao tin được — `TypedFunction.bounds_evidence` ghi luật `loop_range_bounds`, biến vòng lặp, biểu thức chỉ số, chuỗi và quan hệ độ dài; (3) bản build làm gì — `DecisionLog` ghi tại đúng chỗ phát sinh mã (`_emit_requires`/`lower_index_ptr`), không chạy lại prover để đoán.
- **Nguồn lý do require**: `tools/compile.py::plan_contracts` ghi `ContractPlan.require_reasons` (lý do + bằng chứng số lời gọi đã chứng minh/chưa chứng minh) từ dữ liệu prover đã tính. Debug giữ do cấu hình (`debug_profile`); release mặc định bỏ do cấu hình (`release_profile_default`); `--keep-contracts` phân biệt `proven_at_all_callers`, `unproven_call_site`, `address_taken_indirect_call`, `entry_point_main`, `library_export_public`, `export_c_entry`, `fast_mode_no_proofs`; `--unchecked-entry` là `unchecked_entry_config`.
- **Nguồn lý do bounds**: `debug_profile` (giữ dù có bằng chứng), `sema_bounds_proven` (bỏ vì chứng minh sema), `loop_hoist_precheck`/`cleared_by_loop_analysis` (bỏ trên nhánh nhanh), `kept_unproven`/`kept_loop_fallback` (giữ). Khi cùng một điểm vừa bị bỏ trên nhánh nhanh vừa được giữ ở nhánh chậm, `DecisionLog` gộp thành `conditional_fast_path` / `hoisted_with_fallback`, không tuyên bố đã bỏ hẳn. Trường hợp không thống nhất được ghi `mixed`/`kept_mixed`, không nâng thành đã chứng minh.
- **MIR giữ liên kết bằng chứng**: `MirFunction.check_evidence` là bảng riêng theo hàm (`node_id Index -> facts`); `__getitem`/`__setitem` chỉ mang metadata `check_site` (không chép AST). Verifier kiểm tra bảng và liên kết `check_site`; `bounds_evidence` bị xóa cùng lúc với `bounds_proven` khi `_check_positions` phát hiện thay đổi độ dài.
- **So sánh**: `core/decisions.py::compare_reports` phân loại `proof_lost`, `proof_lost_on_fast_path`, `proof_gained`, `disabled_by_configuration`, `enabled_by_configuration`, `proof_source_changed`, `configuration_changed`, `reason_changed`, `decision_changed`; định danh không khớp nằm riêng ở `unmatched_before`/`unmatched_after` (không đoán là mất/được chứng minh). `kaelo decisions A.json B.json [--json]` so sánh hai báo cáo build/`.cert.json`.
- **Lưu trong build**: `made["check_decisions"]` (`kaelo build --json`), `.cert.json` có `check_decisions` và `kaelo cert` đối chiếu khi tái lập; `tools/obligations.py::clause_slots` dùng chung `core/decisions.py::structural_slots` (một định nghĩa slot).

### Tệp thay đổi chính

- `core/decisions.py`, `core/config.py`, `core/codegen_result.py`, `sema/common.py`, `sema/types/calls.py`, `sema/owners/ownership.py`.
- `codegen/base.py`, `codegen/expressions.py`, `codegen/module.py`, `mir/ir.py`, `mir/lower.py`, `mir/verify.py`.
- `tools/compile.py`, `tools/cert_note.py`, `tools/cert.py`, `tools/decisions.py`, `tools/cli.py`, `tools/obligations.py`.
- `tests/test_decisions.py`, `tests/local.py`, `ARCHITECTURE.md`.

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_decisions` → `Ran 7 tests ... OK`:
  - `positive` version A/B/C: debug `kept/debug_profile`; release `removed/release_profile_default`; `--keep-contracts` A `removed/proven_at_all_callers` (1 proven call), B `kept/unproven_call_site` (1 unproven call), C `kept/address_taken_indirect_call`; so sánh A→B và A→C đều `proof_lost`; debug→release là `disabled_by_configuration` (không bị nhầm với mất chứng minh).
  - Bounds: `for i in 0..v.len { v[i] }` release `removed/sema_bounds_proven` với bằng chứng `loop_range_bounds`; debug `kept/debug_profile` vẫn giữ bằng chứng sema; `v[i]` với `i` tham số `kept/kept_unproven`; thêm `v.push` trong vòng lặp làm `bounds_proven`/`bounds_evidence` rỗng, MIR `check_evidence` ghi `unproven`, so sánh báo `proof_lost`; vòng lặp `0..n` cho `conditional_fast_path` (`loop_hoist_precheck` + `kept_unproven`) và IR vẫn chứa `icmp ult i64` thực.
  - MIR verifier từ chối `check_site` không có evidence, chấp nhận khi evidence hợp lệ.
  - CLI `kaelo build --json` + `kaelo decisions` + `.cert.json`/`kaelo cert` hoạt động; định danh đổi tên thành `unmatched_before/after`.
- `python -B -m unittest tests.test_architecture tests.test_obligations tests.test_mir tests.test_tools.Notes` → `Ran 49 tests ... OK`.
- Chính sách release hiện hành của codegen không đổi: chỉ bổ sung ghi nhận quyết định tại chỗ phát sinh; các test cũ về `keep_contracts`, `unproven_calls`, cert vẫn qua.

### Ghi nhận giới hạn

- Báo cáo giải thích quyết định ở cấp Kaelo và IR sinh trước tối ưu; không tuyên bố tương đương mã máy hay rằng LLVM không tối ưu thêm.
- Chưa đối chiếu tự động từng bản sửa với bộ kiểm tra độc lập cho từng phép tối ưu; mới có bộ kiểm tra độc lập cho chứng minh bounds đơn giản qua `bounds_evidence`/test.
- Các guard bounds của builtin (`slice_view`, `vec.swap`, ...) chưa vào báo cáo quyết định (thí điểm chỉ `Index` bounds và require); ghi nhận là nợ kỹ thuật.

## Giai đoạn 4 — Thí điểm MIR → LLVM

Trạng thái: **chưa bắt đầu**.

## Giai đoạn 5 — Xóa trùng lặp đã kiểm chứng

Trạng thái: **chưa bắt đầu**.
