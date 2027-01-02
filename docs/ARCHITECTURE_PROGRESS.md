# Tiến độ kiến trúc Kaelo theo RFC 43781a2

Tài liệu nền: [`Kaelo-Architecture-RFC-43781a2.md`](Kaelo-Architecture-RFC-43781a2.md), `ARCHITECTURE.md`.
RFC nối tiếp giai đoạn 6–11: [`Kaelo-Architecture-RFC-Phase6-11.md`](Kaelo-Architecture-RFC-Phase6-11.md).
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

Trạng thái: **đã hoàn tất và nghiệm thu cục bộ** (giai đoạn 5 đã đặt mặc định và gỡ công tắc thí điểm; xem mục 5).

### Quyết định kỹ thuật

- **Nhóm thí điểm**: hàm top-level thuần, không attribute/contract, kiểu tham số/trả về là số nguyên ≤64 bit hoặc `bool` (tham số `bool`/số nguyên thường, không inout scalar) hoặc `Slice[T]` với `T` số nguyên ≤64 bit (tham số đọc hoặc `mut` slice), không gọi hàm/phương thức/struct/parallel/GPU. MIR của hàm chỉ gồm `Const/Copy/Alias`, số học/so sánh/cast tường minh (unchecked), `lib_len`, `__getitem`/`__setitem` trên slice, `Jump/Branch/Return/Unreachable`. Mọi thứ khác quay lại AST codegen và lý do được ghi trong `CodegenResult.pilot` / `made["mir_pilot"]`.
- **Emitter mới `codegen/mir_pilot.py`**: dịch trực tiếp MIR đã verify sang LLVM theo từng hàm, dùng alloca cho local (không cần SSA rewrite), giữ nguyên ABI ký hiệu/tham số với AST codegen (`@kaelo_<name>`, `ptr readonly nocapture`/`ptr noalias` cho slice, `c_ext` cho số hẹp), nên hàm AST (`main`) gọi hàm pilot bình thường. Số học checked dùng `@llvm.{s,u}{add,sub,mul}.with.overflow`; chia/lấy dư/chuyển bit kiểm tra giống AST; tràn/div0/shift/out-of-bounds gọi `@stop_at` với cùng lý do và vị trí AST khi `debug_traps` bật, nếu không dùng `llvm.trap`. Cast chỉ nhận cast tường minh unchecked; checked cast/thêm fallback AST.
- **Quyết định bounds**: pilot ghi vào cùng `DecisionLog`. Release bỏ kiểm tra khi `check_evidence` của `__getitem`/`__setitem` có `status=proven_sema` (lý do `sema_bounds_proven`), debug luôn giữ (`debug_profile`), còn lại giữ (`kept_unproven`). Không dùng `clear.py` để hoãn/hoist trong pilot; test ghi nhận pilot giữ kiểm tra thật cho chỉ số chưa chứng minh.
- **Kiến trúc**: `test_architecture.py::MAY_USE` cho phép `codegen` dùng `mir`; `mir/__init__.py` chuyển sang nạp lười (`__getattr__`), nên `import mir.ir` không kéo `mir.lower/interpret/builtins/collections/verify/aggregates`; thêm test subprocess xác nhận điều này và test `check` không nạp `mir`. `codegen/mir_pilot.py` chỉ nạp `mir.ir`/`mir.lower` khi thử một hàm.
- **Đo hiệu năng thô** (một lần, cùng máy Windows x86-64, cùng đầu vào, vòng lặp 4096 phần tử × 2000 lần, clang release): build AST 1.238s, pilot 1.241s; chạy AST 0.193s, pilot 0.163s. Chỉ là một quan sát, chưa đủ kết luận hiệu năng tổng quát.

### Tệp thay đổi chính

- `codegen/mir_pilot.py` (mới), `codegen/module.py`, `core/config.py` (`mir_pilot`), `core/codegen_result.py` (`pilot`), `tools/compile.py`, `tools/build.py`, `tools/cli.py` (`--mir-pilot`).
- `mir/__init__.py` (nạp lười), `mir/ir.py` (`site` cho Binary/Unary/Cast để giữ vị trí dừng), `mir/lower.py` (truyền `site`).
- `tests/test_architecture.py` (MAY_USE + `mir.ir` nhẹ + check không nạp mir), `tests/test_mir_pilot.py`, `tests/local.py`, `ARCHITECTURE.md`.

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_mir_pilot tests.test_architecture` → toàn bộ qua (test_mir_pilot: `Ran 5 tests in 40.543s ... OK`; sau khi thêm trường hợp kiểm tra kiến trúc, `test_architecture` + `test_decisions` + `test_mir` cùng chạy `Ran 41 tests ... OK`).
- `tests/test_mir_pilot.py` kiểm:
  - hàm đủ điều kiện vào `"mir"`; contract/Vec/call/method/array/parallel có lý do fallback rõ; khi tắt cờ mọi hàm `"pilot disabled"`.
  - chương trình native gồm số học i32/u8/u64/i64, gói tràn, bit, so sánh/bool, if, while/for, break/continue, vòng lặp slice đọc/ghi, ghi qua `mut Slice` — giá trị, stdout, stderr, exit code khớp AST ở cả debug và release.
  - 6 ca dừng (bounds, bounds trong vòng, chia 0, tràn, shift, tràn trong vòng) có thông báo/loại lỗi/vị trí dừng khớp AST ở cả debug và release.
  - báo cáo `check_decisions` của pilot khớp AST cho `read_at`/`sum_slice`; kiểm tra bounds được bỏ thật trong IR release khi sema chứng minh và vẫn có `icmp uge i64` ở debug/không chứng minh.
  - `build --json` có `mir_pilot`; IR có dấu `; function ... (MIR pilot)`.
- Quét bảng parity 454 hàm (`make_table` trong `tests/test_mir_parity.py`) với `--mir-pilot`: 330 hàm đi MIR pilot, 124 fallback (lý do nhiều nhất: `Call` 38, method/generic 27, `StructLit` 14, attributes/contracts 5, `Implies` 4, tham số `f64` 4, `Match` 4, checked cast 3, method call 3, tuple 3, tham số `Vec` 3...). 318/318 dòng kết quả thành công khớp AST; 95/95 ca trap dừng đúng (mã khác 0).
- Regression: test_mir, test_decisions, test_architecture, obligations, Notes đều qua; khi cờ tắt IR/codegen cũ không đổi.

### Ghi nhận giới hạn / trường hợp quay lại AST

- Fallback AST: hàm có contract/attribute (`@export_c`, `@gpu`, `@test`...), phương thức/generic, tham số/trả về `Vec`/struct/enum/tuple/float, gọi hàm/phương thức/closure, `Match`, `Implies`, tuple/struct literal, fixed array, checked cast, parallel/GPU, library functions. Chưa hỗ trợ `parallel` hay `@gpu` vì MIR mô phỏng tuần tự; chưa hỗ trợ gọi hàm giữa các hàm pilot (mọi call quay lại AST cho hàm gọi).
- Hàm pilot chưa phát debug metadata `!dbg` (chạy đúng giá trị/trap nhưng debugger không step từng dòng trong hàm pilot); ghi nhận để làm sau.
- Emitter dùng alloca + load/store nên chưa tận dụng tối ưu SSA/clear-loop của AST; LLVM tối ưu phần lớn trong release; đo hiệu năng chỉ là quan sát ban đầu.

## Giai đoạn 5 — Xóa trùng lặp đã kiểm chứng

Trạng thái: **đã hoàn tất trong phạm vi nhóm hàm thí điểm; phần dùng chung cho fallback được giữ có lý do**.

### Quyết định kỹ thuật

- **Đặt MIR→LLVM làm mặc định cho nhóm đủ điều kiện**: `BuildConfig.mir_pilot` mặc định `True`; `compile_program` mặc định `True`. CLI không còn `--mir-pilot`; `tools/build.py` không truyền cờ thí điểm. Hàm đủ điều kiện luôn đi MIR→LLVM trong production; không còn công tắc production chọn AST cho nhóm này.
- **Gỡ đường dự phòng nửa chừng**: sau khi `_mir_gate` chấp nhận hàm, emitter phải phát xong toàn bộ; đã bỏ `DecisionLog.checkpoint/restore` và rollback literal trong `try_emit` (trước đây để phòng emitter lỗi giữa chừng rồi quay lại AST). Nếu gate bỏ sót, đó là lỗi lập trình lộ ra thay vì âm thầm phát nửa MIR nửa AST.
- **Vẫn giữ AST codegen có lý do**: các trường hợp ngoài phạm vi vẫn cần fallback (`Call`, phương thức/generic, struct/enum/tuple, `Vec`, contract/attribute kể cả `@gpu`, parallel, checked cast, fixed array, library, ...). Vì vậy không thể xóa các hàm dùng chung trong `codegen/expressions.py`, `statements.py`, `clear.py` mà không phá fallback; những hàm này không phải bản sao riêng của nhóm pilot. Đã gỡ công tắc và xóa callback/checkpoint chỉ tồn tại cho thí điểm.
- **Giữ oracle độc lập**: `mir_pilot=False` chỉ còn là tham số nội bộ cho test (không có trên CLI) để dựng bản AST codegen đối chiếu; AST interpreter vẫn là oracle độc lập và phục vụ `run`/`trace`/`autotest` (không gỡ). `tests/test_mir_pilot.py` dùng cả hai oracle qua API và kiểm chứng native debug/release.

### Tệp thay đổi chính

- `core/config.py` (mặc định `True`), `tools/compile.py` (mặc định `True`), `tools/build.py` (bỏ truyền cờ), `tools/cli.py` (bỏ `--mir-pilot`), `codegen/mir_pilot.py` (bỏ checkpoint/fallback nửa chừng), `core/decisions.py` (bỏ checkpoint/restore không còn dùng).
- `tests/test_mir_pilot.py` (build mặc định qua CLI; AST oracle qua API `mir_pilot=False`; kiểm CLI từ chối `--mir-pilot`), `tests/local.py`, `ARCHITECTURE.md`.

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_mir_pilot` → `Ran 5 tests in 23.049s ... OK` (sau khi đặt mặc định; CLI build không cờ cho `mir_pilot["sum_slice"]=="mir"` và từ chối `--mir-pilot`).
- `python -B -m unittest tests.test_mir_parity.MirParity.test_three_way_conformance_table tests.test_same_everywhere` → `Ran 2 tests in 151.645s ... OK` với MIR pilot mặc định.
- `python -B -m unittest tests.test_tools.Compiler tests.test_guides tests.test_decisions tests.test_architecture tests.test_obligations` → `Ran 46 tests in 262.660s ... OK`.
- `python -B -m unittest tests.test_order tests.test_memory tests.test_broken_text` → `Ran 21 tests in 281.626s ... OK`.
- `python -B -m unittest tests.test_mir tests.test_architecture tests.test_decisions tests.test_obligations` → `Ran 50 tests in 37.055s ... OK`.
- `python -B -m unittest tests.test_tools.Notes tests.test_tools.Tests` → `Ran 12 tests in 87.052s ... OK`.
- `python -B tests/run_tests.py -k mir -j 2` → `32 cases in 32 jobs, 0 jobs failed, 80s` (gồm test_mir_pilot 23s, test_mir_parity 26s).
- Đo lại mặc định (không cờ) trên cùng benchmark: build 1.302s, chạy 0.178s (AST oracle trước đó 1.238s / 0.193s); kết quả 8192000 khớp.
- Full gate `python -B tests/run_tests.py -j 4` → `1498 cases in 423 jobs, 0 jobs failed, 744s` (cases, samples, programs và toàn bộ unittest, gồm MIR pilot mặc định, parity, tools, GPU/OpenCL có trên máy).

### Ghi nhận giới hạn / chưa xóa được

- Không xóa AST codegen dùng chung vì fallback ngoài phạm vi vẫn cần; chỉ xóa đường production song song cho nhóm hàm đủ điều kiện (công tắc thí điểm + fallback nửa chừng).
- Vẫn còn nợ kỹ thuật: validate_builtin chưa chuyển toàn bộ sang spec kiểu; pilot chưa hỗ trợ debug `!dbg`, gọi hàm trong nhóm pilot, fixed array/struct/vec/float; báo cáo quyết định bounds mới phủ `Index`.

## Kiểm chứng tổng hợp và ánh xạ tiêu chí RFC

- Giai đoạn 1: một định nghĩa f32 (`core/layout.py::round_float`) cho core/interp/MIR/codegen constant; một khai báo vai trò ownership (`OpSpec.mir_roles` + `MIR_INTERNAL_OPS`); verifier bắt thiếu/thừa `moved`, `Alias` đích owned; `__box_share` tách hộp dùng chung; closure hợp lệ qua; test + commit `c2cf5e8`.
- Giai đoạn 2: `_place` dùng chung cho `Var/Field/TupleIndex/Index`, `_read_steps`/`_lower_alias`/`_update_steps` cùng đường; precheck `_alias_place_type` tránh tính chỉ số hai lần; test old, chỉ số hiệu ứng, alias lồng, thứ tự drop; commit `fffb32b`.
- Giai đoạn 3: `core/decisions.py`, `DecisionLog`, `compare_reports`, reason/evidence trong `ContractPlan`, `bounds_evidence`, MIR `check_evidence`+`check_site`, `.cert.json`/CLI `decisions`; test phân biệt mất chứng minh với tắt do cấu hình và ghi unmatched; commit `9a2e19f`.
- Giai đoạn 4: `codegen/mir_pilot.py`, cho phép codegen đọc MIR trong kiến trúc, `mir/__init__.py` nạp lười, test native debug/release giá trị/ký ức/lỗi/vị trí dừng, báo cáo fallback; commit `df2028f`.
- Giai đoạn 5: MIR→LLVM mặc định cho nhóm đủ điều kiện, gỡ CLI opt-in và fallback nửa chừng, giữ AST fallback/oracle/AST interpreter; commit Stage 5 trên `main`.
- Giới hạn nêu trung thực: báo cáo quyết định ở cấp Kaelo/IR trước tối ưu, không chứng minh tương đương mã máy; pilot chưa phủ parallel/GPU/contract/struct/vec/call; `validate_builtin` còn nhánh kiểu riêng; chưa xóa AST codegen dùng chung vì fallback còn cần.

## Sửa hai lỗi kiểm toán sau `6075f40`

### P1 — Bằng chứng MIR phải được kiểm chứng độc lập

- Thêm `mir/bounds_proof.py`: kiểm tra cấu trúc chứng chỉ (`loop_range_bounds` v1, đúng bộ trường, không chấp nhận cờ `proven_sema` trần) và **tự suy lại** chứng minh từ CFG MIR: bộ đếm vòng khởi tạo 0, chỉ tăng +1 ngoài thân, nhánh `<` thống trị thân với cận phải là `lib_len` của chuỗi ổn định (hoặc chuỗi có độ dài bằng nhau qua nhánh `==` thống trị với hai chuỗi ổn định), chỉ số là bộ đếm/copy hoặc `>>`/`&`/`/k` trên bộ đếm, không có lệnh đổi độ dài/gọi hàm trên Vec. Sửa lỗi thứ tự dominator (`dominates` dùng `dom[inner]`).
- `mir/verify.py::verify_function` gọi `validate_evidence` sau khi kiểm tra instruction: chứng cứ thiếu trường, sai phiên bản, sai rule hoặc không được CFG chứng minh đều bị từ chối (`MirVerifyError`).
- `mir/lower.py` gọi `filter_proven_evidence`: bằng chứng sema không tự chứng minh được trong MIR bị hạ xuống `unproven` (`sema_proof_not_certified_in_mir`) thay vì làm hỏng chương trình hợp lệ; các dạng vòng chuẩn (`Vec`, `Slice`, `Array`, `mut Slice`, `a.len == b.len`, `i>>1`, `i/2`) đều được checker chứng minh và giữ `proven_sema`.
- `codegen/mir_pilot.py::_bounds` không còn tin `facts["status"]`: chỉ bỏ kiểm tra khi `certified_site` độc lập trả true; nếu không thì giữ kiểm tra (`kept_unproven`). Kể cả khi bằng chứng bị sửa sau khi verify, pilot vẫn không bỏ check.
- Test mới trong `tests/test_decisions.py`: sửa `read` thành `proven_sema` trần hoặc chép đủ 9 trường chứng chỉ giả / sai `rule_version` đều bị verifier từ chối; chứng chỉ thật của vòng lặp bị từ chối nếu đổi phép so sánh trong CFG hoặc chép sang hàm `read`; `filter_proven_evidence` hạ cấp đúng; `_MirPilot._bounds` giữ kiểm tra với bằng chứng giả.

### P1 — Phân biệt mất chứng minh với đổi cấu hình

- `core/decisions.py` bổ sung `_proof_state(entry)` (`proven` / `unproven` / `not_evaluated`) tách khỏi `outcome` (kept/removed) và đưa vào `before/after.proof` của báo cáo so sánh.
- `compare_reports` phân loại lại:
  - cùng bằng chứng `proven` nhưng đổi chính sách debug/release/`--keep-contracts` → `configuration_changed` (không còn `proof_lost`/`proof_gained`);
  - một bên debug không đánh giá proof caller (`not_evaluated`), bên kia release đánh giá (`proven`) → `configuration_changed`;
  - nguồn đổi làm mất proof (`proven → unproven`) như thêm lời gọi chưa chứng minh hoặc thêm `v.push` → vẫn `proof_lost`; thêm tham chiếu hàm (`address_taken_indirect_call`) cũng `proof_lost`;
  - debug → release mặc định vẫn `disabled_by_configuration`; release mặc định → debug là `enabled_by_configuration`.
- Cập nhật test `tests/test_decisions.py`: Release→Debug và Debug→Release của vòng lặp đều `configuration_changed`, `proof` hai bên `proven`; debug↔`--keep-contracts` cũng `configuration_changed`; các ca mất proof thật vẫn `proof_lost`.

### Kiểm chứng sau sửa

- `python -B -m unittest tests.test_decisions` → `Ran 8 tests in 10.509s ... OK`.
- `python -B -m unittest tests.test_mir_pilot tests.test_decisions tests.test_architecture` → `Ran 28 tests in 45.750s ... OK`.
- `python -B -m unittest tests.test_mir tests.test_architecture tests.test_obligations` → `Ran 43 tests in 27.663s ... OK` (kiểm tra checker không từ chối chương trình MIR hợp lệ).
- `python -B -m unittest tests.test_mir_parity` → `Ran 3 tests in 25.073s ... OK`.
- `python -B tests/run_tests.py -k mir -j 2` → `32 cases in 32 jobs, 0 jobs failed, 81s`.

## Bổ sung kiểm toán sau `a293077`: báo cáo và dùng chung phân tích CFG

### 1. Debug → Debug mất chứng minh không còn bị báo `unchanged`

- `core/decisions.py::compare_reports` tính `_proof_state` và `_proof_signature` (gồm proof state, `sema_proof`, `mir_certificate`, facts `sema_*`) **trước khi** kết luận không thay đổi; chỉ tính `unchanged` khi cả quyết định `(outcome, reason)` lẫn chữ ký bằng chứng giữ nguyên.
- Ví dụ `for i in 0..v.len` → `for i in 0..n` ở cả hai bản Debug: hai bản đều `kept/debug_profile`, nhưng báo cáo trước `sema_proof=proven, mir_certificate=certified, proof=proven` và sau `unproven, not_certified, unproven`; kết quả so sánh là `1 changed`, `proof_lost`, `unchanged=0` (không còn bỏ sót).

### 2. Tách sema proof / MIR certificate / quyết định sinh mã

- Mỗi mục trong `check_decisions` có ba trường riêng: `sema_proof`, `mir_certificate`, `proof` (hiệu lực thực tế), bên cạnh `outcome`/`reason` của codegen.
- Với `a.len == b.len` và `b.len == c.len`: sema ghi `sema_proof=proven`, MIR checker không chứng nhận được chuỗi bắc cầu nên `filter_proven_evidence` hạ xuống unproven; pilot giữ kiểm tra runtime và báo `mir_certificate=not_certified`, `proof=sema_only`, `outcome=kept`, `reason=kept_unproven` (debug: `kept/debug_profile`); IR release thực sự có `icmp uge i64` giữ kiểm tra. Không còn báo `proven` cho trường hợp này.
- AST codegen dự phòng báo `mir_certificate=not_applicable` (MIR certificate không tham gia đường AST); test `test_pilot_decision_report_matches_ast_for_covered_checks` chỉ so các trường quyết định/sema/proof trùng nhau, còn chứng nhận MIR phải khác nhau (`not_applicable` so với `certified`/`not_certified`).
- So sánh có thêm phân loại `mir_certification_lost`, `mir_certification_gained`, `sema_proof_gained_not_certified`; đổi debug↔release vẫn `configuration_changed`; mất proof thật vẫn `proof_lost`.

### 3. Dùng chung phân tích CFG và đo chi phí

- `mir/bounds_proof.py` tách `_Analysis` (locals/defs/reachable/dominators/preds, cache origin/const/closure/length locals) khỏi `_Proof`; cache LRU theo khóa `(id(locals), id(blocks), entry, params)` giữ tham chiếu mạnh để không tái dùng id, nên thay đổi CFG tạo phân tích mới còn đổi metadata bằng chứng (cùng blocks/locals) dùng lại phân tích cũ.
- Cache kết quả chứng nhận theo `(site, facts)`; `filter_proven_evidence`, `validate_evidence` và pilot `certified_site` dùng chung cache này. Test `test_cfg_analysis_and_certificates_are_shared_for_unchanged_mir`: hàm có bằng chứng trải qua lowering → verifier → gọi `certified_site` lặp lại → `validate_evidence` lại → `verify_program` chỉ tạo đúng **1** phân tích; đổi metadata bằng chứng không tạo thêm; đổi CFG tạo phân tích mới.
- Đo trên hàm 12 điểm kiểm tra (`v[i]` lặp 12 lần trong vòng lặp): một lần dựng phân tích cho cả 12 site; `validate_evidence(12 site)` lạnh 0.916 ms/lần, ấm 0.105 ms/lần (~8.7×); `certified_site` ổn định ~0.008 ms/lần khi ấm (một lần đo trên máy hiện tại, chỉ để so sánh tương đối).
- Kiểm chứng sau sửa:
  - `python -B -m unittest tests.test_decisions tests.test_mir_pilot` → `Ran 16 tests in 32.554s ... OK` (gồm test mới cho Debug→Debug mất proof, tách sema/MIR/decision, cache analysis).
  - `python -B -m unittest tests.test_decisions tests.test_architecture tests.test_obligations` → `Ran 35 tests in 33.705s ... OK`.
  - `python -B tests/run_tests.py -k mir -j 2` → `34 cases in 34 jobs, 0 jobs failed, 82s` (gồm test_mir, test_mir_parity, test_mir_pilot).

## Giai đoạn 6 — Hoàn thiện bằng chứng và báo cáo quyết định

Trạng thái: **đã hoàn tất và nghiệm thu cục bộ** (bao gồm hai phát hiện kiểm toán tại `3819840`).

### Quyết định kỹ thuật

- **Hợp đồng bằng chứng chung**: thêm `core/evidence.py` (`Evidence`, `RULE_VERSIONS`, `span`, `assumptions_from_facts`) làm dạng chuẩn cho bằng chứng/quyết định; `mir/bounds_proof.py` có registry `CERTIFICATE_RULES` theo rule + version (`loop_range_bounds` v1, `const_arith_safe` v1, `fnref_nonnull` v1, `const_slice_guard` v1), kiểm shape của từng rule và dispatch checker độc lập theo `(rule, rule_version)`; rule/version lạ bị từ chối.
- **Trường báo cáo tách biệt**: mỗi record trong `check_decisions` có `rule`, `rule_version`, `assumptions`, `dependencies`, `source_span` (`function`/`line`/`text`), `scope` (`function`/`loop`/`branch`), bên cạnh `sema_proof` / `mir_certificate` / `proof` / `outcome`; `obligation_id` ổn định gồm slot cấu trúc + hash văn bản + version (`|v1`); `_summary` của so sánh cũng mang các trường này.
- **Sửa kiểm toán 1 — chuyển backend MIR ↔ AST fallback**: `compare_reports` tách 3 trục `backend` / `evidence` / `policy` (trường `causes`), thêm phân loại `backend_changed`. Khi một bên có `mir_certificate=not_applicable` (AST fallback) thì không bao giờ báo `mir_certification_lost`/`gained`; chỉ báo các phân loại đó khi cả hai bên đều chạy MIR. Đổi backend kèm đổi policy là `configuration_changed` (không phải mất chứng chỉ MIR); đổi bằng chứng sema thật vẫn là `proof_lost`/`proof_gained`/`proof_source_changed`.
- **Sửa kiểm toán 2 — `validate_evidence` không dựng CFG vô điều kiện**: bỏ `_analysis_for(fn)` khỏi đầu `validate_evidence`; CFG analysis chỉ được dựng trong `_proof_problem` khi gặp certificate `proven_sema`. Cache phân tích dùng chung theo khóa `(id(locals), id(blocks), entry, params)`; test xác nhận không dựng analysis cho evidence rỗng/unproven, dùng lại cache cho cùng shape, tạo analysis mới và từ chối khi CFG đổi (kể cả alias ghi hai lần).
- **Kiểm chứng tiêu cực**: rule lạ, version tương lai/bool, thiếu `loop_var`, sửa CFG (đổi `<` thành `==`), chép chứng chỉ sang site khác, thêm `v.push` đổi độ dài, alias local ghi hai lần — tất cả bị verifier từ chối hoặc bị `filter_proven_evidence` hạ xuống `unproven` và giữ kiểm tra runtime.

### Tập thay đổi chính

- `core/evidence.py` (mới), `core/decisions.py`, `mir/bounds_proof.py`, `tests/test_decisions.py`, `bench/phase6_evidence_bench.py` (mới), `ARCHITECTURE.md`, `docs/ARCHITECTURE_PROGRESS.md`.

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_decisions` → `Ran 14 tests ... OK` (gồm backend switch AST↔MIR, chỉ báo certified loss/gain khi cả hai bên MIR, validate_evidence lazy CFG, trường/rule registry, negative alias/version/rule/CFG tests).
- `python -B -m unittest tests.test_mir tests.test_decisions tests.test_mir_pilot tests.test_architecture tests.test_obligations` → `Ran 62 tests in 58.114s ... OK`.
- Benchmark `python -B bench/phase6_evidence_bench.py`:
  - không có evidence: `validate_evidence({})` 0.0005 ms, unproven 0.0014 ms, `verify_program` dựng **0** analysis (đường cũ ép dựng analysis 0.0134 ms, nhanh hơn khoảng 10 lần vì không còn CFG work);
  - có evidence (12 site trong 1 vòng lặp): cold `validate_evidence` 1.1182 ms dựng đúng **1** analysis; warm 0.0892 ms; `certified_site` 12 site 0.1104 ms (dùng chung cache).

### Bổ sung hoàn thiện Giai đoạn 6 — overflow / shift / div / null / slice guard

- `core/evidence.py`: thêm `EVIDENCE_KINDS` (`require`, `ensure`, `bounds`, `overflow`, `shift`, `div`, `null_guard`, `slice_guard`) và `EVIDENCE_RULE_KINDS` ánh xạ rule -> loại; `Evidence` là cấu trúc chuẩn dùng chung cho mọi loại.
- `mir/bounds_proof.py`: registry mở rộng thành 4 rule versioned v1:
  - `loop_range_bounds` (bounds, checker CFG cũ);
  - `const_arith_safe` (overflow/div/shift): checker độc lập tìm đúng instruction `Binary`/`Unary` tại `site`, tự phân giải toán hạng hằng từ CFG (`Const`/`Copy`/`Alias`), kiểm `+ - *` không tràn theo `int_range`, `/ %` chia khác 0 và không `min / -1`, `<< >>` lượng dịch trong `[0, bits)`, `-` đơn không tràn;
  - `fnref_nonnull` (null guard): kiểm `Invoke` tại `site` có local hàm truy về đúng một `FnRef` (không null) với `callee` khớp;
  - `const_slice_guard` (slice guard): kiểm `__getitem`/`__setitem` tại `check_site`, truy receiver về `__const_seq`/`array_of` có độ dài hằng và index hằng trong `[0, length)`.
- **Producer thống nhất**: `static_guard_evidence(fn)` đề xuất chứng chỉ từ CFG MIR; `mir/lower.py` gộp vào `check_evidence` (chỉ nâng cấp entry `unproven` bằng `const_slice_guard`, không ghi đè chứng chỉ khác), sau đó `filter_proven_evidence`/`verify_program` kiểm chứng lại độc lập. `Invoke` có `site` để gắn chứng chỉ null guard; `Binary`/`Unary` đã có `site`.
- **Kiểm chứng tiêu cực** (`test_versioned_rules_for_arith_null_and_slice_guards`): sửa `guard`/`op`/`typ`/`rule_version`/`index`/`length`/`callee` đều bị từ chối; sửa CFG (đổi literal `20 -> 40` làm tràn `i8`, đổi index `0 -> 5`, đổi `FnRef` callee) làm `certified_site` trả False và `verify_program` ném `MirVerifyError`.
- **Bằng chứng tổng hợp**: `tests.test_decisions tests.test_mir tests.test_mir_pilot tests.test_architecture tests.test_obligations` → `Ran 67 tests in 74.999s ... OK`; benchmark evidence giữ nguyên (không evidence: 0 analysis build; 12 site: 1 build cold, warm 0.1133 ms).

### Ghi nhận giới hạn còn lại

- Producer `static_guard_evidence` mới phủ hằng số/array literal/index hằng/FnRef đơn; phiên bản chứng chỉ cho `Vec` literal sau `vec_push` hoặc guard null của Option/box chưa có rule riêng (vẫn giữ kiểm tra runtime, không bỏ check).
- `assumptions` hiện là các fact của chứng chỉ (ví dụ `sema_loop_range=0..<len`); với require là các `plan_*` fact khi có.

## Giai đoạn 7 — Contract, prover và phân tích dùng MIR

Trạng thái: **hoàn tất phần nền tảng (lowering hợp đồng dùng chung + obligation_id + facts)**; prover vẫn đọc biểu thức hợp đồng cấp nguồn cho giải thích, MIR facts dùng cho báo cáo/verifier, ghi rõ giới hạn.

### Quyết định kỹ thuật

- **Hợp đồng trên MIR**: `mir/lower.py` đã hạ `require`/`ensure`/`old()`/quantifier thành CFG + `Trap`/`TrapText` + snapshot sâu; bổ sung `contract_policy` (map function -> chỉ số `requires`/`ensures` được phát) để codegen dùng cùng lowering với chính sách `ContractPlan` thay vì tự dựng lại. Mỗi `Trap` hợp đồng mang `site` (AST node) và `obligation_id` ổn định (`require_id`/`ensure_id`, gồm structural slot + hash văn bản + version `|v1`).
- **MIR → LLVM dùng cùng lowering cho contracts**: `codegen/mir_pilot.py` bỏ chặn "attributes or contracts"; `_precheck` chỉ còn chặn attributes; `_mir_gate` cho phép terminator `Trap`; `try_emit` truyền `contract_policy` tính từ `ContractPlan.checked_requires(...)` và `ContractPlan.kept` (debug giữ tất cả; release theo plan). Pilot ghi decisions `require`/`ensure` qua `_note_require_decisions`/`_note_ensure_decisions`; thông báo dựng hợp đồng (`'require …' does not hold in 'fn'`) đồng nhất giữa AST codegen, MIR interpreter và MIR pilot.
- **Quyết định ensure**: `DecisionLog` thêm kind `ensure` (`ENSURE_REASONS`, `ensure_id`, `rule=ensure_plan`, `rule_version=1`, `scope=function`); debug là `kept/debug_profile`; release mặc định là `removed/release_profile_default`; `--keep-contracts` giữ `kept/kept_ensure` cho điều kiện chưa chứng minh.
- **MIR facts**: `mir/facts.py` cung cấp `ContractObligation`, `contract_obligations(fn)`, `function_facts(fn)` (obligations + evidence counts + call edges + type counts) bất biến, dùng cho báo cáo/kiểm tra chéo thay vì đọc lại AST.
- **Một nguồn luật**: `core/ops.py::OpSpec` thêm `rule_version` + `rule_id` (`builtin:<kind>@vN`); `bounds_proof.py` registry rule versioned từ giai đoạn 6.

### Tập thay đổi chính

- `mir/ir.py` (`Trap.site`, `Trap.obligation_id`), `mir/lower.py` (`contract_policy`, obligation ids), `mir/facts.py` (mới), `codegen/mir_pilot.py` (contracts qua MIR lowering, Trap terminator, contract policy), `codegen/base.py` (ensure decisions + message thống nhất), `core/decisions.py` (`ensure_id`, `ENSURE_REASONS`), `core/evidence.py`, `core/ops.py`, `tests/test_mir_pilot.py`, `tests/test_decisions.py`, `ARCHITECTURE.md`.

### Bằng chứng kiểm chứng

- `python -B -m unittest tests.test_architecture tests.test_mir tests.test_decisions tests.test_mir_pilot` → `Ran 55 tests in 61.412s ... OK`.
- Test mới `test_pilot_contracts_require_ensure_old_match_ast`: hàm có `require`, `ensure result == old(n)+1` đi MIR pilot; native debug/release AST vs pilot khớp returncode/stdout/stderr cho ca đúng, `require` sai và `ensure` sai; debug in đúng thông báo `'require …' does not hold in 'inc'`; IR pilot chứa phép so sánh `icmp sge/eq`; release mặc định bỏ require theo policy giống AST.
- Test `test_mir_facts_match_contract_obligation_ids_and_ensure_decisions`: obligation_id của `Trap` MIR khớp `check_decisions` của cả require/ensure ở 4 tổ hợp debug/release × pilot/AST; ensure debug `kept/debug_profile`, release `removed/release_profile_default`.

### Ghi nhận giới hạn

- Prover production vẫn sinh điều kiện từ AST (cần biểu thức nguồn cho giải thích/editor); MIR facts cung cấp obligation/evidence/call edges cho verifier/báo cáo, chưa thay thế toàn bộ đầu vào prover.
- Contracts có snapshot sâu kiểu `Vec`/struct trong `ensure` vẫn chưa đi pilot (gặp `__clone` nên fallback AST có lý do).

## Giai đoạn 8 — Mở rộng MIR → LLVM

Trạng thái: **mở rộng nhóm (1) gọi nội bộ đơn giản và nhóm (5) contract trapping/ensure**; các nhóm composite/Vec/method/closure vẫn fallback AST có lý do.

### Quyết định kỹ thuật

- **Nhóm (5) contracts**: `codegen/mir_pilot.py` chấp nhận `require`/`ensure`/`old()` (scalar) qua cổng MIR lowering (`contract_policy`); phát `Trap` thành `stop_at` (debug) / `llvm.trap` (release), giữ nguyên thông báo và vị trí dừng như AST codegen; ghi decision `require`/`ensure`. Snapshot sâu kiểu `Vec`/struct trong `ensure` gặp `__clone` nên fallback `mir unsupported: builtin __clone` (có lý do).
- **Nhóm (1) gọi nội bộ đơn giản**: `_precheck` cho phép node `Call`; `_mir_gate` nhận thêm `typed`, chỉ nhận `Call` không có inout, tham số/trả về scalar, callee tồn tại trong `typed.functions`, không phải library/attribute/main; emitter phát `call` cùng ABI `@kaelo_<name>`, giữ `c_ext` cho số hẹp. Hàm có inout (hoặc callee có inout) fallback rõ ràng (`source node InOutArg outside pilot` / `callee has inout parameters` / `call with inout arguments`).
- **Gate toàn phần**: mọi loại ngoài phạm vi vẫn ghi lý do vào `pilot`; không có fallback nửa chừng sau khi nhận hàm.
- **Kiểm chứng**: `test_pilot_internal_scalar_calls_match_ast` (native debug/release AST vs pilot: `calc(5) == 14`, ABI kết quả/exit code khớp; ca inout fallback); `test_pilot_routes...` cập nhật `with_contract`/`calls` đi `mir`; toàn bộ `tests.test_mir_pilot` 9 test OK (nằm trong 66 test nhóm dưới).

### Ghi nhận giới hạn

- Các nhóm (2) struct/enum/tuple, (3) Vec/slice method/fixed array, (4) method/closure/function pointer, (6) parallel/GPU vẫn fallback AST (đúng thứ tự RFC; chưa mở rộng trong đợt này). Không xóa AST codegen khi còn fallback.

## Giai đoạn 9 — Debug metadata, diagnostics, source mapping

Trạng thái: **đã có `!dbg` tối thiểu cho hàm MIR pilot và vị trí dừng hợp đồng**.

### Quyết định kỹ thuật

- `codegen/mir_pilot.py`: khi `debug_info` tồn tại, tạo `DISubprogram` cho hàm pilot (`!dbg !N` trên header), gắn `DILocation` cho từng instruction/branch/call theo `node.site` (Binary/Unary/Cast/Compare `site`, `check_site` của Builtin, `Trap.site` của contract) và fallback về span hàm; thông báo/dừng của contract dùng đúng message `'require …' does not hold in 'fn'` và node clause như AST.
- Diagnostics/report: decision record có `rule`, `rule_version`, `assumptions`, `dependencies`, `source_span` (`function`/`line`/`text`), `scope`; `ensure`/`require`/bounds đều ghi cùng cấu trúc; `kaelo decisions` giữ phân biệt backend/evidence/policy.
- **Kiểm chứng**: `test_pilot_debug_metadata_and_contract_source_locations`: IR pilot debug có `!dbg !`, `!DISubprogram`, `!DILocation` (line 1 của clause), `!llvm.dbg.cu`; các test build native debug (`test_pilot_contracts_require_ensure_old_match_ast`, trap matrix) biên dịch/chạy với `!dbg` và khớp AST.

### Ghi nhận giới hạn

- `!dbg` pilot mới ở mức line/column theo instruction/site, chưa có lexical scope/biến đầy đủ; bước step từng dòng phụ thuộc clang/LLVM tối ưu, chưa có test debugger tự động (chỉ test metadata IR + thông báo dừng/vị trí).

## Giai đoạn 10 — Xóa codegen AST trùng lặp đã được MIR thay thế

Trạng thái: **giữ AST codegen dùng chung có lý do; chưa xóa nhánh nào**.

- MIR pilot đã phủ thêm contracts và gọi nội bộ scalar, nhưng fallback vẫn còn AST cho struct/enum/tuple, Vec/slice methods, fixed array, method/closure/function pointer, parallel/GPU, library. Vì vậy các hàm dùng chung trong `codegen/base.py`, `expressions.py`, `statements.py`, `clear.py` không phải bản sao chép cho nhóm pilot; xóa sẽ phá fallback.
- Đã gỡ trùng lặp quyết định/thực thi trong phạm vi pilot: contract lowering dùng chung `mir/lower.py` (không còn codegen tự dựng lại require/ensure/old cho pilot), `Trap` mang obligation_id thay vì tự sinh lại bằng; các trường hợp ngoài phạm vi ghi `mir_pilot` reason.
- Theo dõi fallback qua `made["mir_pilot"]` (test `test_pilot_routes...` kiểm từng nhóm lý do: attribute, Vec parameter, field access, array, method/generic, parallel...). Chưa có nhóm nào đủ điều kiện (a)–(d) để xóa nhánh AST tương ứng.

## Giai đoạn 11 — Tối ưu thời gian biên dịch, bộ nhớ và hiệu năng thực thi

- **Tối ưu có bằng chứng (từ kiểm toán 3819840)**: `validate_evidence` chỉ dựng CFG analysis khi có certificate `proven_sema`; cache dùng chung theo shape MIR; benchmark `bench/phase6_evidence_bench.py`:
  - không evidence: `validate_evidence({})` 0.0005 ms, unproven 0.0014 ms, `verify_program` 0 analysis build (đường cũ ép analysis 0.0134 ms);
  - có evidence (12 site): cold 1.1182 ms → 1 analysis build, warm 0.0892 ms, `certified_site` 12 site 0.1104 ms.
- **Giảm việc lặp lại**: contract policy được truyền vào `lower_program` để pilot không hạ các clause đã bị policy loại; `mir/facts.py` cung cấp view bất biến (obligations/evidence/calls) thay vì quét lại AST; `bounds_proof` cache per-site certificate và shared analysis.
- **Đo hiện tại**: `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations` → `Ran 66 tests in 74.619s ... OK`; fuzz/oracle toán học prover giữ nguyên (`tests.test_prover_math`, `test_prove` không đổi nguồn prover).
- **Ghi nhận giới hạn**: chưa có benchmark bộ nhớ RSS/compile-time đầy đủ trên nhiều máy; các tối ưu mới dựa trên đo đơn máy, không tuyên bố tương đương mọi máy; mọi quyết định bỏ check vẫn dựa trên bằng chứng đã xác minh (`certified_site`/`proof`), không đánh đổi tính đúng đắn.

## Cập nhật tiếp Giai đoạn 8–11

- **GĐ8 nhóm (4) function pointer**: `codegen/mir_pilot.py` hỗ trợ local/parameter kiểu `fn(...)`, `FnRef` (nạp địa chỉ `@kaelo_<callee>`), `Invoke` (null guard `icmp eq ptr fp, null` với cùng thông báo/vị trí như AST, gọi gián tiếp cùng ABI `c_ext`). Closure không escape được sema nội tuyến (ví dụ `|y| y + x`) cũng đi pilot. Test `test_pilot_function_pointer_calls_match_ast`: native debug/release AST↔pilot khớp (`apply(9) + call_with(4, twice) == 12`), IR có null guard, `half/twice/apply/call_with` đều `"mir"`; closure capture boxed/Vec/struct vẫn fallback `parameter ... / owned local ...`.
- **Còn fallback GĐ8**: struct/enum/tuple, Vec/slice method, fixed array, closure có capture boxed, method, parallel/GPU (ghi lý do trong `pilot`).
- **GĐ9**: `Invoke.site` được gắn để `!dbg` của lời gọi gián tiếp trỏ đúng node Call; debug metadata pilot vẫn giữ line/column cho contract Trap và bounds guard.
- **GĐ10**: chưa xóa AST codegen (fallback vẫn cần cho các nhóm trên); các nhánh contract/function pointer đã dùng chung MIR lowering + `invoke` emitter thay cho đường riêng.
- **GĐ11 benchmark đầy đủ hơn** (`bench/phase11_bench.py`, một nguồn 8 hàm: contract, loop/slice, gọi nội bộ, function pointer, Vec fallback):
  - check (parse+sema): **229.57 ms**, peak traced **5.46 MB**;
  - sinh IR Python: pilot **148.51 ms / 0.16 MB** (6 hàm `mir`, 2 fallback: `takes_vec: parameter v type Vec[i64]`, `main: entry point`), AST **118.86 ms / 0.12 MB**; cache: pilot 4 analysis builds, 4 certificate entries; AST 0 analysis builds;
  - native compile (clang): debug pilot 688.87 ms vs AST 591.85 ms; release pilot 467.67 ms vs AST 474.98 ms; chạy exe (median 5 lần) khoảng 16–17 ms cả hai; kết quả native khớp `28` (exit code).
  - Nhận xét trung thực: pilot tốn thêm khoảng 30 ms Python/codegen trên file nhỏ do sinh MIR + verify + static evidence; lợi ích hiện tại là một nguồn ngữ nghĩa/chứng chỉ, chưa phải tốc độ compile nhanh hơn; các số là đo đơn máy.

## Cập nhật tiếp Giai đoạn 8 — nhóm (2) composite và (3) fixed array

- **Struct/tuple** trong `codegen/mir_pilot.py`: `_is_data` cho phép struct/tuple không owned, không in-memory (không chứa fixed array trực tiếp; struct chứa array đi theo đường by-address), chặn boxed struct (`__held`) và enum optional box; `MakeStruct`/`GetField`/`MakeTuple`/`GetTuple` phát `insertvalue`/`extractvalue` (hoặc GEP field cho giá trị in-memory), giữ nguyên layout `%struct.X`/tuple `{...}` và ABI truyền/trả theo giá trị như AST. Struct lồng nhau, gán field (MIR rebuild bằng `GetField`+`MakeStruct`), tuple destructuring (`TupleLetStmt`), tuple index đều qua pilot.
- **Fixed array**: MIR coi array là value type (`array_of`, `__getitem`, `__setitem` trả array mới), AST ABI truyền/trả by-address (`ptr` param, `sret` first ptr + `void` return). Pilot làm theo đúng ABI này: local in-memory là alloca của `[N x T]`, `Array` param copy vào alloca, return `memcpy` vào `%result`, call in-memory truyền `ptr` tới alloca đích/nguồn; `array_of` ghi từng phần tử bằng GEP, `__getitem`/`__setitem` dùng GEP + bounds guard/decision như slice, `lib_len` trả hằng `N`; struct/tuple chứa array dùng cùng đường in-memory (field GEP + memcpy/`_store_at`/`_receive_ptr`).
- **Enum** không owned/không pointer/không in-memory: `MakeEnum` ghi tag `i32` + payload vào slot phẳng `{i32, i64...}` đúng offset `flat_slot_len` như AST; `EnumTest` so tag; `GetVariantField` GEP đúng slot rồi nạp theo kiểu field; enum payload scalar/struct/tuple/slice/struct lồng đều khớp AST (đã thử `E { A, B(int, int), C }` và `F { N, P(P, int) }`). Match trên enum đi qua pilot (`EnumInit`, `Match`/pattern được phép trong precheck).
- **Phương thức (method) và generic monomorphized**: `_precheck` cho phép `tf.is_method` (canonical `P__sum`) và function canonical đã monomorphize (`id__i64`, `BoxT__i64__get`); `MethodCall`/`InOutArg` được phép ở precheck; MIR hạ lời gọi method thành `Call` tới canonical kèm `self` và pilot phát đúng symbol `@kaelo_<canonical>`. Đã kiểm chứng method trên struct lồng, method trả struct/scalar, generic free function và generic method instantiated.
- **Slice view**: thêm builtin `slice_view` (chỉ dạng `full`, ví dụ `a.as_slice()` / `a.as_mut_slice()` trên fixed array hoặc slice): kết quả là cặp `(ptr, len)` như ABI slice; với array lấy địa chỉ phần tử 0 + hằng `N`, với slice sao chép cặp. `Call` trong pilot chấp nhận tham số slice (`ptr, i64`) và phát đúng ABI với `_is_slice` callee/arg; `inout` slice call (writeback cả cặp) vẫn fallback `call with inout arguments` có lý do.
- **Kiểm chứng**: test mới `test_pilot_composites_struct_tuple_array_enum_match_ast` phủ struct lồng, tuple, array sửa phần tử/đọc động, array trả về/truyền vào hàm, struct chứa array, enum + match, enum truyền/trả; IR có `insertvalue`/`extractvalue`, `llvm.memcpy`, GEP array, tag enum; test `test_pilot_methods_generics_and_slice_views_match_ast` phủ method/generic/slice view và fallback inout slice; native debug/release AST↔pilot khớp returncode/stdout/stderr. `tests.test_mir_pilot` 11 test OK; nhóm `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations` → **70 tests OK (84.414s)**.
- **Fallback còn lại có lý do**: `Vec` owned/text/boxed struct/optional box/in-memory enum; slice method khác/`slice_first`/`slice_last`; bounded `slice_view`; closure có capture; parallel/GPU; inout scalar/struct call; các builtin ngoài danh sách pilot.
- **Vòng lặp for-each và `slice.first/last`**: thêm builtin `__iter_item` cho Slice/fixed Array (GEP phần tử theo chỉ số vòng lặp, không phát thêm bounds guard vì vòng lặp đã giới hạn bởi `lib_len`), và `slice_first`/`slice_last` trả `Option[T]` dựng trực tiếp trong alloca đích (nhánh rỗng ghi tag `None`, nhánh khác ghi tag `Some` + payload GEP vào slot 1 đúng layout enum); dùng cho cả `Slice[T]` và fixed `Array` miễn phần tử là integer. Test `test_pilot_iteration_and_slice_first_last_match_ast`: native debug/release AST↔pilot khớp; `tests.test_mir_pilot` 12 test OK.

### Sửa ngữ nghĩa alias bộ nhớ của pilot + benchmark Giai đoạn 11 mở rộng

- **Alias giá trị in-memory (array/struct/tuple chứa array)**: phát hiện qua `tests.test_mir_parity::s5_slice_field` (`h.arr.as_mut_slice(); s[0] = x; h.arr[0]`): bản đầu pilot copy field array vào local tạm nên ghi qua slice view không tới field gốc (native debug in `3` thay vì `9`). Đã sửa bằng storage gián tiếp cho local in-memory: mỗi local in-memory có `alloca ptr` trỏ tới `alloca dữ liệu` (khởi tạo entry), `addr(lid)` là địa chỉ storage thật; `Alias` trên kiểu in-memory bind lại con trỏ tới storage nguồn (chia sẻ như interpreter), `Copy` vẫn `memcpy` (giữ ngữ nghĩa value-copy: `let b = a` rồi sửa `a` không đổi `b`); `GetField`/`GetTuple` trên struct/tuple in-memory trả alias địa chỉ field cho kiểu in-memory (field array), còn lấy giá trị thường vẫn copy. Native debug/release giờ khớp AST cho `fld/loc/cp` (`1023`), `s5_slice_field = 9`, toàn bộ bảng parity 318 ca OK.
- **Test hồi quy**: `test_pilot_memory_aliases_and_copy_semantics_match_ast` (alias field, alias local, copy semantics; IR có `maddr`); `tests.test_mir_pilot` 12 test OK.
- **Kiểm chứng tổng**: `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations tests.test_mir_parity tests.test_prover_math` → **Ran 78 tests in 154.856s ... OK**.
- **Benchmark Giai đoạn 11 cập nhật** (`bench/phase11_bench.py`, 12 hàm gồm contract, loop/slice, method struct, enum+match, fixed array+for-each+`last()`, function pointer, Vec fallback; chạy lại sau sửa alias):
  - check (parse+sema): **304.23 ms**, peak traced **5.49 MB**;
  - sinh IR Python: pilot **408.79 ms / 0.21 MB**, `ir_chars=36071`, **10 hàm `mir`**, 2 fallback (`takes_vec: parameter v type Vec[i64]`, `main: entry point`), analysis_builds 4, 4 certificate entries; AST **312.6 ms / 0.16 MB**, `ir_chars=30740`, 0 analysis build;
  - native clang: debug pilot **752.48 ms** vs AST 646.79 ms; release pilot **517.24 ms** vs AST 515.57 ms; chạy exe median 5 lần: debug 16.76 vs 16.94 ms, release 15.05 vs 16.15 ms; kết quả native cả bốn lượt khớp exit code `74` (cùng một kết quả chương trình).
  - Nhận xét trung thực: pilot vẫn tốn thêm thời gian sinh IR Python (do thêm MIR lowering/verify/static evidence) và không nhanh hơn AST khi biên dịch trên chương trình nhỏ; lợi ích là một nguồn ngữ nghĩa/chứng chỉ và phủ MIR rộng hơn (10/12 hàm so với trước 6/8). Đây là số đo một máy, một lần chạy, không suy rộng.

### Mở rộng nhóm (1)/(4): tham số `inout` non-slice và method `mut`

- **Hợp nhất ABI**: `codegen/mir_pilot.py` hỗ trợ tham số `inout` cho scalar, struct/tuple theo giá trị và fixed array/struct chứa array (in-memory):
  - Cả hai phía dùng cùng ABI với AST codegen: `ptr noalias %arg_<pid>` cho non-slice; slice `inout` vẫn giữ cặp `(ptr, i64)` như cũ.
  - Callee copy-in từ con trỏ vào local (non-memory), hoặc bind thẳng storage in-memory vào con trỏ caller (array/struct chứa array); `Return` ghi ngược (`inout_writebacks`) mọi tham số `inout` non-memory trước khi trở về; `Trap` không ghi ngược (khớp nghĩa dừng chương trình).
  - Tại call site, MIR `Call.inout` ánh xạ `(param_index, caller_local)`; pilot truyền địa chỉ của `caller_local` (không phải local tạm của argument) nên method `mut fn` như `p.bump(2)` (MIR tạo bản copy tạm cho `self`) ghi đúng vào `p`. Gate kiểm tra kiểu, mode và tính nhất quán của từng cặp `inout`; **slice `inout` call** (cần writeback cả cặp ptr/len) vẫn fallback rõ ràng `call with inout slice arguments`.
- **Kiểm chứng**: test mới `test_pilot_inout_scalar_struct_array_method_match_ast` phủ `fn bump(mut y: int)`, `fn bump_p(mut p: P)`, method `mut fn bump`, `fn put(mut a: [int; 3])`; IR có `ptr noalias %arg_`; native debug/release AST↔pilot khớp (`9331`); `test_pilot_internal_scalar_calls_match_ast` cập nhật ca `bump(mut a)` đi MIR và ca slice inout vẫn fallback. `tests.test_mir_pilot` 13 test OK; nhóm `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations tests.test_mir_parity tests.test_prover_math` → **Ran 79 tests in 160.410s ... OK** (chạy bằng Python 3.13, ghi log bằng `*>`).
- **Giới hạn còn lại**: `inout` slice call (writeback cặp), `inout` function pointer, Vec/closure capture/parallel vẫn fallback AST có lý do.

### Mở rộng nhóm (3): `slice.fill`, `slice.swap`, `slice.copy_from_slice`

- **Pilot**: `codegen/mir_pilot.py` phát các builtin số lượng lớn trên `Slice[int]`:
  - `slice_fill`: vòng lặp LLVM dùng scratch alloca `%mloop` và nhãn riêng, ghi giá trị vào từng phần tử;
  - `slice_swap`: kiểm `i < len && j < len` bằng bounds guard (`index out of bounds`, vị trí node method nhờ meta `site`), đổi hai phần tử qua thanh ghi tạm;
  - `slice_copy_from_slice`: kiểm hai độ dài bằng nhau (`slice bounds mismatch`, cùng vị trí AST), rồi `llvm.memmove`.
- **MIR lowering**: `_lower_method_call` truyền `meta_extra={"site": e.node_id}` cho ba method này để trap/debug location trong pilot khớp AST; `_emit_function` nhận `meta["site"]` như `site` của instruction.
- **Kiểm chứng**: test mới `test_pilot_slice_bulk_methods_match_ast` (fill/swap/copy_from_slice + trap out-of-range debug/release AST↔pilot khớp returncode/stdout/stderr, IR có `llvm.memmove`/`%mloop`); nhóm `tests.test_mir_pilot tests.test_mir_parity tests.test_architecture` → **Ran 33 tests in 112.931s ... OK**. `tests.test_mir_pilot` 14 test OK.
- **Giới hạn còn lại**: slice method khác (`sort`, `split_at`, `copy_from_slice` từ slice có độ dài khác vẫn trap đúng), bounded `slice_view`, Vec/closure capture/parallel giữ fallback AST.

## Giai đoạn 7 — Prover đọc MIR facts lần đầu (hợp nhất obligation_id cho `ensure`)

- **Prover dùng MIR facts**: `tools/proof/contracts.py::Prover.mir_contract_facts(name)` hạ MIR (lazy, cache theo tên, chỉ cho hàm có contract, bỏ qua khi `MirUnsupported`) và lấy `mir.facts.function_facts`; `Prover._identified` với promise `ensure` lấy `obligation_id` từ obligation MIR khớp đúng site clause (`mir.facts.obligation_ids_by_site`), fallback `tools.obligations.identity` khi MIR không hạ được. Đây là lần đầu prover production thực sự tiêu thụ dữ liệu `mir/facts.py`.
- **Hợp nhất định danh `ensure`**: `core.decisions.ensure_id(function, occurrence, text)` đổi sang dạng `fn|ensure|<occurrence cùng text>|<hash>|v1` (bỏ index tuyệt đối và slot để prepend một ensure khác không làm mất định danh proof cũ); `mir/lower.py`, `codegen/base.py::_note_ensure_decisions` và `tools/obligations.py::identity` đều dùng cùng hàm/định dạng. `obligation_ids_by_index` thay bằng `obligation_ids_by_site`. Test `test_mir_facts_match_contract_obligation_ids_and_ensure_decisions` kiểm `Prover(typed).mir_contract_facts("inc") == function_facts(fn)` và promise `ensure` của prover có đúng `obligation_id` của MIR Trap/DecisionLog.
- **Kiến trúc**: `tests/test_architecture.py` mở `MAY_USE["tools"]` cho phép `mir` (import lazy trong prover, không đưa MIR lowering vào đường `kaelo check` top-level; test `checking_needs_neither_interpreter_nor_llvm` vẫn xanh).
- **Bằng chứng**: `tests.test_decisions tests.test_obligations tests.test_architecture` → **Ran 40 tests in 39.214s ... OK**; `tests.test_prove tests.test_mir_pilot` → **Ran 47 tests in 121.100s ... OK** (gồm `test_strict_prepending_ensure_does_not_change_old_ensure_identity`).
- **Giới hạn còn lại**: prover vẫn phân tích biểu thức/vòng lặp/số học từ AST (MIR mới cung cấp obligation facts/ensure ids); call obligations giữ định danh riêng chưa gộp vào `require_id` của MIR; `ContractPlan` vẫn chưa có đầy đủ trạng thái `hoisted`/`disabled_by_configuration` cho từng obligation.

### Mở rộng nhóm (3): bounded `slice_view` (`a[lo..hi]`, cắt slice)

- **Pilot**: `codegen/mir_pilot.py` chấp nhận `slice_view` có biên trên `Array`/`Slice`: chuyển `lo`,`hi` về `i64`, kiểm `lo <= hi && hi <= len` (guard `slice bounds out of range`, cùng message/vị trí AST nhờ `meta["site"]`), rồi `getelementptr` tại `lo`, độ dài `hi - lo`; hỗ trợ cả view từ fixed array và từ slice khác.
- **MIR lowering**: `meta_extra={"site": e.node_id}` mở rộng cho method `slice_view` (giữ cho `slice_fill`/`slice_swap`/`slice_copy_from_slice`).
- **Kiểm chứng**: test mới `test_pilot_bounded_slice_views_match_ast`: view `[1..4]` từ fixed array, cắt tiếp `s[1..3]`, view từ `as_mut_slice`, native debug/release AST↔pilot khớp (`352`); trap `a[1..9]` khớp cả message + dòng/cột (`case.klo:2:11`). `tests.test_mir_pilot tests.test_mir_parity tests.test_architecture` → **Ran 34 tests in 107.265s ... OK**; `tests.test_mir_pilot` 15 test OK.
- **Giới hạn còn lại**: split_at đã dùng slice_view bounded thành công; Vec/closure capture/parallel vẫn fallback AST.

## Giai đoạn 7 — call obligation dùng MIR call facts + `ContractPlan` theo từng obligation

- **Call obligation hợp nhất `require_id`**: `mir/ir.py::Call` có `site` (node Call/MethodCall nguồn), `mir/lower.py` gắn `e.node_id`; `mir/facts.py::MirFacts` thêm `call_sites` (`(callee, site)`) và `call_sites_by_site`; `tools/obligations.py::identity` với `kind="calls"` ghép `obligation_id` dạng `caller|call|callee|clause|hash|slot|<callee require_id có version>`, trong đó `callee require_id` lấy từ `require_id(...)` (hoặc từ MIR facts của callee khi Prover có sẵn). `Prover.mir_call_matches(name, site)` đọc `MirFacts.call_sites` và cache kết quả đối chiếu callee/site; `_identified` gọi nó cho từng call promise và dùng MIR obligation id của callee require khi hạ MIR thành công.
- **`ContractPlan` theo từng obligation**: thêm `ContractPlan.ensure_reasons` + `ensure_decision(tf, index)`; `tools/compile.py::plan_contracts` ghi cho MỌI ensure clause một entry `(index, reason, evidence)` với evidence `proven`, `fast`, `keep_ensure`, `profile`, `keep_contracts`; reason phản ánh trạng thái: `debug_profile`/`kept_ensure` (hoạt động), `proven_at_all_callers` (loại do đã chứng minh), `release_profile_default` (disabled_by_configuration ở compare_reports). `codegen/base.py::_note_ensure_decisions` lấy reason/evidence từ plan và ghi `plan_*` vào DecisionLog (report ensure có `plan_proven`, `plan_profile`, ...).
- **Kiểm chứng**: `test_mir_facts_match_contract_obligation_ids_and_ensure_decisions` kiểm `Prover.mir_contract_facts("main").call_sites` khớp call promise, `mir_call_matches(...) is True`, `callee require_id` nằm trong call `obligation_id`; kiểm `plan.ensure_decision(...)` trả `proven_at_all_callers` + `proven=True` và report ensure có `plan_proven`. `tests.test_decisions tests.test_obligations tests.test_architecture tests.test_mir` → **Ran 59 tests in 38.519s ... OK**; `tests.test_prove tests.test_mir_pilot tests.test_mir_parity` → **Ran 51 tests in 134.644s ... OK**.
- **Giới hạn còn lại**: analysis điều kiện/vòng lặp/số học của prover vẫn dựa trên AST; `hoisted`/`conditional_fast_path` cho contract chưa có (bounds loop precheck đã có); một số call trong MIR là builtin/inlined nên chỉ call promise trực tiếp người dùng mới có MIR `Call.site`.

### Mở rộng nhóm (1)/(3): `inout` slice call trong pilot

- **Cơ sở an toàn**: sema cấm gán lại biến/ tham số slice view (`'v' only looks at a value, so it cannot be set to look at another`), nên cặp `(ptr, len)` của tham số `mut v: Slice[T]` không đổi; writeback cặp của MIR `Call.inout` là đồng nhất. Pilot truyền cặp `ptr, i64` như ABI AST (callee nhận `ptr noalias` + `i64 len`), mutation phần tử qua `ptr` thấy ngay ở caller.
- **Gate + emission**: `_mir_gate` chấp nhận `inout` entry cho tham số slice (vẫn kiểm `callee_modes == inout`, kiểu caller khớp, mọi tham số `inout` đều có entry); `_emit_function` đã phát đúng chữ ký `ptr noalias %arg_pid_ptr, i64 %arg_pid_len`; `_emit_instr` MCall phát `ptr, i64` cho slice args.
- **Kiểm chứng**: cập nhật `test_pilot_methods_generics_and_slice_views_match_ast`, `test_pilot_inout_scalar_struct_array_method_match_ast`, `test_pilot_internal_scalar_calls_match_ast`: `fill(mut v, n)` giờ `fill` và `h` đều `"mir"`; thêm so sánh native debug/release AST↔pilot cho `h(5)` (kết quả `5555`). `tests.test_mir_pilot tests.test_mir_parity tests.test_architecture` → **Ran 34 tests in 108.172s ... OK**.
- **Giới hạn còn lại**: Vec/closure capture/parallel vẫn fallback AST; `sort`/`sort_by` builtin trên slice chưa vào pilot.

### Mở rộng nhóm (3): `Array.sort()` qua `vec_sort` trong pilot

- **Pilot**: `codegen/mir_pilot.py` hỗ trợ Builtin `vec_sort` cho fixed array integer (kể cả field struct in-memory): gate kiểm `Array[T; N]` in-memory, `N > 0`, `T` integer; emitter phát `call void @sort_numbers(ptr <địa chỉ array>, i64 N, i32 kind)` đúng bảng kind của AST (`i` signed=0, unsigned/khác=1, `f`=2, +8 nếu 32-bit). Dùng chung runtime `sort_numbers` với AST nên thứ tự/kết quả khớp; không cần nhánh AST riêng.
- **Kiểm chứng**: test mới `test_pilot_array_sort_matches_ast`: sort fixed array `[9, x, 2, 5]` và sort field array của struct `H.arr`; IR có `@sort_numbers`; native debug/release AST↔pilot khớp (`24590123`). `tests.test_mir_pilot tests.test_mir_parity tests.test_architecture` → **Ran 35 tests in 112.443s ... OK**; `tests.test_mir_pilot` 16 test OK.
- **Giới hạn còn lại**: `sort_by`/closure comparator, Vec, closure capture, parallel/GPU vẫn fallback AST.

### Giai đoạn 9 — lexical scope, biến debug và `llvm.dbg.declare` cho pilot

- **`codegen/debug_info.py`**: thêm `add_lexical_block(parent, line, column)` (scope `distinct !DILexicalBlock`), `add_basic_type(name, bits, encoding)` (`DIBasicType`: boolean=2, signed=5, unsigned=7), `add_variable(scope, name, line, type, arg=...)` (`DILocalVariable`, có `arg: 1` cho tham số), `declare_line(ptr, var)` (`call void @llvm.dbg.declare(metadata ptr ..., metadata !var, metadata !DIExpression())`). `add_subprogram` lưu file của scope để block/biến kế thừa đúng `file`.
- **`codegen/mir_pilot.py`**: mỗi hàm pilot có `dbg_scope` lexical block dưới `DISubprogram`; mọi `DILocation` trỏ scope lexical block thay vì trực tiếp subprogram; `_debug_local_declarations` phát `DILocalVariable` + `dbg.declare` cho tham số (`arg: 1`) và biến `let` có tên (bỏ qua tên nội bộ bắt đầu `_`, bỏ slice vì cặp ptr/len không nằm liền nhau, bỏ param in-memory inout bind trực tiếp); kiểu cơ bản ghi đúng bit/encoding, kiểu composite tạm mô tả `DIBasicType` theo kích thước byte thực.
- **`codegen/module.py`**: khai báo intrinsic `@llvm.dbg.declare(metadata, metadata, metadata)`.
- **Kiểm chứng**: `test_pilot_debug_metadata_and_contract_source_locations` kiểm IR có `distinct !DILexicalBlock`, `DILocation` scope là block đó, `DILocalVariable(name: "n", arg: 1` + biến `p/a/m`, `@llvm.dbg.declare` ≥ 4 lần; build native debug cho chương trình có struct/array/local so sánh AST↔pilot khớp. `tests.test_mir_pilot tests.test_architecture` → **Ran 32 tests in 88.188s ... OK**.
- **Giới hạn còn lại**: chưa có DIType composite đầy đủ (struct/array/enum là `DIBasicType` kích thước), chưa có lexical block theo từng vòng lặp/nhánh, biến slice không có `dbg.declare`; chưa có test debugger step tự động (mới kiểm metadata IR + native build/run khớp).

### Giai đoạn 9 — DIType composite cho struct/tuple/enum/fixed array/slice/pointer

- **`codegen/debug_info.py`**: thêm `add_struct_type(name, size_bits, align_bits, members)` (`DICompositeType` structure + `DIDerivedType` member có offset bit), `add_array_type` (`DICompositeType` array + `DISubrange`, phần tử `elements` tham chiếu node tuple hợp lệ), `add_pointer_type` (`DIDerivedType` pointer, `baseType: null`), giữ cache node kiểu cơ bản.
- **`codegen/mir_pilot.py`**: `_debug_type(p, typ)` dựng DIType theo layout Kaelo: integer/bool -> `DIBasicType` đúng bit/encoding; `Slice[T]` -> struct `{ptr, len}`; struct -> composite có member tên/offset theo align; tuple -> struct member `0..n`; fixed array -> `DW_TAG_array_type` + `DISubrange(count)`; enum -> struct `tag: i32, slot0..slotN: i64`; pointer/fn ptr -> pointer type; có cache theo type trong từng hàm; biến debug của `p/a/t/e/m` dùng type composite tương ứng.
- **Kiểm chứng**: mở rộng `test_pilot_debug_metadata_and_contract_source_locations` với struct `P`, enum `E`, array `[int; 2]`, tuple `(int, int)`, kiểm `!DICompositeType(tag: DW_TAG_structure_type`, `DW_TAG_array_type`, member `"x"`, member `"0"`, enum `"E"`, `!DISubrange(count: 2)`, `DILocalVariable` cho `t`/`e`; build native debug AST↔pilot khớp. `tests.test_mir_pilot tests.test_architecture` → **Ran 32 tests in 90.909s ... OK**.
- **Giới hạn còn lại**: chưa có lexical block theo từng vòng lặp/nhánh; biến slice không có `dbg.declare` (cặp ptr/len hai alloca); enum payload type chi tiết chưa mô tả từng variant; chưa có test debugger step tự động.

## Giai đoạn 11 — tối ưu sinh IR pilot: dùng chung lowerer + verify tăng dần

- **Thay đổi**: thêm `mir/lower.py::LoweringSession` giữ một `_Lowerer` cho cả lượt `codegen.generate` (cache `pilot_cache` trong `codegen/module.py`, truyền vào `codegen/mir_pilot.py::try_emit`). Mỗi hàm MIR mới được `verify_function` đúng một lần (thay vì `lower_program` tạo lại lowerer + verify toàn bộ chương trình cho từng hàm pilot); nếu policy contract của một hàm đã hạ trước đó khác policy hiện tại (ví dụ callee hạ mặc định rồi trở thành target có policy riêng), session tính effective clauses, loại hàm cũ và hạ lại đúng policy; khi hạ lỗi `MirUnsupported`/verify lỗi, các hàm mới thêm bị gỡ khỏi session để fallback AST không để lại trạng thái dở. `_Lowerer.__init__` giữ đúng dict `contract_policy` được truyền (không tạo dict mới khi rỗng).
- **Benchmark trước-sau (`bench/phase11_bench.py`, 12 hàm, 10 hàm MIR, cùng máy/cờ)**:
  - **Trước** (HEAD `eca7ca7`): pilot IR `433.55 ms`, peak `0.21 MB`, `ir_chars=36442`, `analysis_builds=4`, cache stats `functions=3/certificates=3/builds=14` (sau warm); AST `346.29 ms`, peak `0.16 MB`.
  - **Sau**: pilot IR `386.95 ms` (**-46.6 ms, -10.7%**), peak `0.23 MB`, `ir_chars=36442` (IR đầu ra không đổi), `analysis_builds=3`, cache stats `functions=3/certificates=3/builds=12`; AST `333.11 ms`, peak `0.16 MB` (biến động nền). Kết quả native cả bốn cấu hình giữ khớp (`74`).
  - **Trung thực**: pilot vẫn sinh IR Python chậm hơn AST (~16%) trên chương trình nhỏ dù đã giảm ~10.7% phần pilot; chưa có thêm tối ưu emitter (IR talkative) hay phân tích sâu hơn.
- **Kiểm chứng**: `tests.test_mir_pilot tests.test_mir_parity tests.test_decisions tests.test_architecture` → **Ran 51 tests in 125.509s ... OK**.

### Giai đoạn 9 — lexical scope theo nhánh/vòng lặp, site cho `Return` và test bước debugger

- **`mir/ir.py` + `mir/lower.py`**: `Return` có trường `site` tùy chọn (node id của `ReturnStmt`, kể cả `ReturnStmt` tổng hợp cho biểu thức cuối hàm, và nhánh thất bại của `?`); terminator `Return` vì vậy có `!DILocation` theo đúng dòng trả về thay vì dòng của phép tính cuối.
- **`codegen/mir_pilot.py::_build_debug_scopes`**: duyệt AST và tạo `DILexicalBlock` lồng nhau cho thân `if`/`else`, thân vòng lặp `while`/`for`, `match` arm, nhánh `IfExpr`, `BlockExpr`, closure; gắn mỗi node AST với scope trong cùng và biến `DILocalVariable` theo scope khai báo (tham số và `total` ở thân hàm; `a` trong nhánh `if`; `b` trong `else`; `i` trong thân vòng lặp). `DILocation` của từng instruction/terminator dùng scope của node gần nhất thay vì luôn dùng block thân hàm. `DIType` composite và `@llvm.dbg.declare` giữ nguyên.
- **Biến slice có debug metadata**: `codegen/mir_pilot.py` lưu mỗi local slice trong một alloca `{ ptr, i64 }` thay cho hai alloca `ptr`/`len` rời; `_slice_of`/`_store_slice` đọc/ghi cặp qua `extractvalue`/`insertvalue`, tham số slice copy vào cùng slot. Nhờ vậy `_debug_local_declarations` không bỏ qua slice nữa: tham số/local slice có `DILocalVariable` với `DIType` `Slice[T]` (`{ptr, len}`) và `@llvm.dbg.declare`; kiểm tra tay bằng `lldb --batch` in được `(Slice[i64]) v = (ptr = ..., len = 3)`.
- **Kiểm chứng**: test mới `test_pilot_nested_debug_scopes_return_site_and_debugger_steps` kiểm cây `DILexicalBlock` (root dưới `DISubprogram`, ít nhất 3 block con), scope của `n/total/a/i`, location của `ret` cuối hàm trỏ dòng trả về, `DILocalVariable` + composite type + `dbg.declare` cho tham số/local slice, và chạy `lldb --batch` trên bản build debug pilot: dừng ở dòng 2, `thread step-over` lần lượt tới dòng 3 và 4, `frame variable` cho `n = 3`, `a = 4`, `b = 8`. `tests.test_mir_pilot` → **Ran 19 tests in 83.435s ... OK**; `tests.test_mir tests.test_decisions tests.test_architecture` → **Ran 50 tests in 27.751s ... OK**; `tests.test_mir_parity` → **Ran 3 tests in 25.860s ... OK**.
- **Giới hạn còn lại**: enum payload vẫn mô tả bằng slot `i64` chung; các câu lệnh chỉ phát `Copy`/`Move` (ví dụ phép gán không có instruction site riêng) dùng location của node gần nhất nên debugger có thể nhảy qua dòng đó; test bước debugger phủ hàm tuyến tính, còn scope lồng được kiểm qua metadata IR. Test tự bỏ qua nếu máy không có `lldb`.

### Giai đoạn 8 — tham số `Vec[T]` chỉ đọc đi qua MIR pilot

- **Phạm vi**: `codegen/mir_pilot.py::_is_vec` nhận `Vec[T]` với `T` là số/bool, nhưng chỉ cho tham số chế độ chỉ đọc (`mode` rỗng hoặc `read`) và local không `owned`. Tham số truyền theo đúng ABI AST dạng `%vec.<elem>` (struct `{ptr, len, cap}`) và nằm trong alloca giá trị; `Alias`/`Copy` sao chép struct đó. Các builtin `lib_len`, `__getitem`, `__iter_item`, `slice_view` (đầy đủ hoặc có biên), `slice_first`/`slice_last` nhận receiver `Vec` (lấy `ptr`/`len` qua `extractvalue`); `DIType` của `Vec` là struct `{ptr, len, cap}` để debug metadata có biến Vec.
- **Vẫn fallback có lý do**: `mut v: [int]` (mode `inout`), literal/return/local `Vec` sở hữu (`owned local ...`/`return type Vec[...]`), `__setitem` trên Vec, `vec_push`/`vec_resize`/`clone`/`drop` và method gọi vào stdlib chưa hỗ trợ; không thay đổi semantics sở hữu hay ABI. Vòng lặp mà clear plan của AST sẽ hoist kiểm tra chỉ số (`plan.tried` có kind `index`, ví dụ `for i in 0..n { v[i] }` với `n` là tham số) cũng fallback AST với lý do `loop bounds hoist plan outside pilot`, để giữ nguyên kế hoạch kiểm tra `conditional_fast_path`/`hoisted_with_fallback` thay vì âm thầm bỏ mất tối ưu; test route và `test_bounds_fast_path_is_conditional_not_claimed_proven` kiểm cả hai phía.
- **Kiểm chứng**: test mới `test_pilot_readonly_vec_params_match_ast` phủ `v_len`/`v_index`/`v_sum` (for-each)/`v_view` (`v[1..len-1]`, `first`/`last`)/`v_first`/`v_caller`: cả 6 hàm `"mir"`, IR có `%vec.i64 %arg_0` và `extractvalue %vec.i64`, debug có `DILocalVariable` + `DICompositeType` cho `Vec[i64]`; native debug/release AST↔pilot khớp `23 10 4` (returncode/stdout/stderr). `tests.test_mir_pilot` → **Ran 20 tests in 87.400s ... OK**; `tests.test_mir_parity` → **Ran 3 tests in 25.449s ... OK**. Test route cũ cập nhật `takes_vec` đi MIR và thêm `mut_vec` fallback `parameter v mode 'inout'`; `make_vec` fallback `return type Vec[i64]`. `tests.test_decisions` → **Ran 16 tests in 11.374s ... OK** sau khi thêm fallback cho clear-plan hoist.

### Giai đoạn 11 — đo lại sau các mở rộng Giai đoạn 8–9

- Chạy lại `python -B bench/phase11_bench.py` trên cùng máy/cờ sau khi thêm Vec chỉ đọc, nested scope/slice debug và lưu slice một struct:
  - check (parse+sema): **298.13 ms**, peak traced **5.49 MB**;
  - sinh IR Python: pilot **416.04 ms / 0.23 MB**, `ir_chars=37379`, **11 hàm `mir`**, 1 fallback (`main: entry point or synthetic function`), `analysis_builds=3`, cache `functions=3/certificates=3/builds=12`; AST **342.04 ms / 0.16 MB**, `ir_chars=30801`, 0 analysis build;
  - native clang: debug pilot **706.14 ms** vs AST 612.85 ms; release pilot **489.03 ms** vs AST 485.33 ms; chạy exe median 5 lần: debug 15.15 vs 16.88 ms, release 14.74 vs 15.79 ms; kết quả native cả bốn lượt khớp `[74, "", ""]`.
- **Trung thực**: pilot vẫn chậm hơn AST khoảng 74 ms Python (~21.6%) trên chương trình nhỏ dù đã phủ 11/12 hàm (chỉ `main` còn fallback có lý do); phần lớn chênh lệch đến từ lowering + verify + emitter chứ không phải thời gian chạy native. Số là đo một lần trên một máy; chưa có RSS đa máy hay benchmark compile-time diện rộng.

### Xác nhận full gate sau Giai đoạn 9

- `python -B tests/run_tests.py -j 4` (Python 3.13, Clang/LLD 23.1.7, GPU Intel Arc qua OpenCL): **1531 cases in 456 jobs, 0 jobs failed, 691s**.

### Cập nhật Giai đoạn 10 — kiểm toán fallback thực tế, lý do rõ cho parallel, xóa helper chết

- **Kiểm toán tái lập được**: thêm `bench/pilot_audit.py` (chạy `python -B bench/pilot_audit.py [FILE ...]`, mặc định quét `tests/samples/*.klo` + `tests/programs/*.klo`). Kết quả hiện tại: **98 file, 0 lỗi, 1326 hàm, 55 hàm `mir` (4.15%), 1271 fallback**.
  - Nhóm thư viện (`of_library`): 676 hàm, **0 MIR** (612 `generic function`, 36 `entry point or synthetic function`, 28 `library function`).
  - Nhóm người dùng: 650 hàm, **55 MIR (8.46%)**, 595 fallback. Lý do hàng đầu: `entry point or synthetic function` 85; owned local `Vec[i64]`/khác 118 (gồm `owned local _builtin (Vec[i64])` 42, `_string (String)` 9, `_clone`, `_enum`, ...); `checked cast outside pilot` 39; `local _lit type Str/f64` 39; `return type String` 27; `return type f64` 16; `source node ClosureExpr outside pilot` 11; `attributes` 11; `return type Result[...]` 18; `parameter ... type Str/File/struct`; `parallel code outside pilot` 1; `source node DeferStmt outside pilot` 5.
- **Bốn điều kiện RFC (a)–(d)**: không nhóm hàm nào đạt cả bốn. (a) nhóm tương ứng luôn đi MIR: không có nhóm nào ngoài phạm vi pilot hiện luôn đi MIR; (b) không còn ca fallback trong phạm vi: còn nguyên các ca Vec sở hữu/mut/push/drop/clone, sort_by/closure capture, parallel/GPU, attributes/library, `main`, clear-plan loop hoist, checked cast, text/float/File; (c) test native + verifier + oracle đã bao phủ nhóm pilot, nhưng (d) đường AST vẫn được test/oracle cần và bắt buộc cho hàm fallback (mỗi hàm fallback có thể chứa bất kỳ cấu trúc nào, nên mọi nhánh `expressions.py`/`statements.py`/`clear.py`/`tops.py`/`containers.py`/`builtins.py`/`library.py`/`c_abi.py`/`card.py`/`opencl.py` vẫn tới được). Vì vậy **không xóa nhánh codegen AST nào**; giữ nguyên AST interpreter cho `run`/`trace`/`autotest`/oracle và `mir_pilot=False` cho oracle AST native trong test.
- **Thay đổi thật trong đợt này**:
  - `codegen/mir_pilot.py::_precheck`: quét riêng node `ParallelForStmt`/`ParallelScopeStmt` trước vòng kiểm tra node chung để báo lý do rõ `parallel code outside pilot` (trước đây sema mở rộng `parallel for` thành AST tuần tự nên lý do bị che bởi `checked cast outside pilot`).
  - Xóa 6 định nghĩa chết đã xác nhận không còn tham chiếu nào trong repo: `mir/builtins.py::_key_normal`, `mir/collections.py::text_bytes`, `mir/collections.py::make_slice`, `core/evidence.py::PROOF_STATES`, `core/evidence.py::CERTIFICATE_STATES`, `core/evidence.py::SCOPES`. Quét AST toàn repo xác nhận không còn hàm codegen nào không được tham chiếu ngoài các `do_*` của `codegen/opencl.py` (dispatch động `getattr(self, "do_" + op)`).
  - Cập nhật `ARCHITECTURE.md` mô tả đúng phạm vi MIR pilot và lý do AST codegen còn phải giữ.
- **Test hồi quy**: `tests/test_mir_pilot.py::test_pilot_fallback_groups_report_explicit_reasons` phủ từng nhóm fallback đã tài liệu (main, Vec owned/mut/push/clone, sort_by/closure capture, parallel, GPU attributes, library call + generic monomorphization, checked cast, clear-plan loop hoist) và xác nhận hàm thường vẫn `"mir"`.
- **Kiểm chứng**: `PYTHONPATH=... python -B -m unittest tests.test_mir_pilot tests.test_decisions tests.test_architecture tests.test_obligations tests.test_mir` → **Ran 80 tests in 64.111s ... OK**; `python -B bench/pilot_audit.py` → 98 file, 0 lỗi, 55/1326 MIR (4.15%), không lỗi generate.
- **Giới hạn trung thực**: audit hiện chạy trên corpus test của repo (98 file), không phải mọi chương trình Kaelo; con số 4.15% phản ánh nhiều hàm thư viện generic được instantiate trong corpus. Không có nhánh AST nào bị xóa vì điều kiện RFC chưa đạt; phần đã xóa chỉ là helper chết không liên quan pilot.

### Giai đoạn 11 — nâng cấp benchmark (median, RSS, cache hit, corpus) và số baseline

- **`bench/phase11_bench.py`**:
  - `--repeats N` (mặc định 5): check chạy 1 lần cold có tracemalloc để lấy peak MB, rồi median các lần ấm không traced; sinh IR pilot/AST clear analysis cache từng lần, lấy median + min, và 1 lần traced riêng cho `peak_events_mb` để tracemalloc không làm lệch thời gian; native debug/release × pilot/AST vẫn đo front + `compile_program` + median 5 lần chạy exe.
  - `--corpus [--corpus-repeats N]`: đo `Front.read` + `generate` trên 98 file `tests/samples/*.klo` + `tests/programs/*.klo` cho cả pilot và AST (IR chars, số hàm, MIR/fallback, tỷ lệ, analysis builds/hits, top fallback reasons).
  - `process_peak_rss_mb`: RSS đỉnh của tiến trình (psapi trên Windows, `getrusage` nơi khác).
  - `mir/bounds_proof.py::analysis_cache_info()` thêm `analysis_hits` và `certificate_hits` (đếm khi `_analysis_for` trúng cache và khi `_proof_problem` trúng `_certified`); `test_cfg_analysis_and_certificates_are_shared_for_unchanged_mir` kiểm hits tăng khi tái dùng analysis/certificate và builds không đổi.
- **Baseline trên `629cc9a` (trước tối ưu clear-plan; một lần chạy, Python 3.13, Clang/LLD 23.1.7, win64)**:
  - micro `--repeats 5`: check ấm **8.17 ms** (cold 122.68 ms, peak traced **5.49 MB**); sinh IR pilot median **8.46 ms** (min 7.56; traced 166.14 ms, peak events **0.24 MB**, 37379 IR chars, 11 MIR / 1 fallback `main: entry point or synthetic function`, `analysis_builds=3`, `analysis_hits=4`, `certificate_hits=4`, `decision_checks=4`); AST median **7.54 ms** (min 6.32; traced 85.40 ms, **0.14 MB**, 30801 chars); native compile debug pilot 323.66 ms vs AST 269.37 ms, release pilot 235.77 ms vs AST 233.64 ms; chạy exe median debug 9.34 vs 9.48 ms, release 9.84 vs 7.74 ms; kết quả cả bốn lượt `[74, "", ""]`; `process_peak_rss_mb` **52.30 MB**.
  - corpus (`--corpus`): 98/98 file, front 3163.54 ms; pilot sinh IR **1695.40 ms** (1326 hàm, **55 MIR / 1271 fallback = 4.15%**, 10501108 chars, `analysis_builds=27`, `analysis_hits=92`, `certificate_hits=56`); AST **1369.60 ms** (10432652 chars); peak RSS **92.98 MB**.
  - **Lưu ý trung thực về nhiễu**: cùng mã và lệnh, các lần chạy khác nhau trên máy này dao động mạnh (một lần chạy lại `--corpus --corpus-repeats 3` cho micro pilot 15.24 / AST 13.53 ms và corpus pilot 3648.95 / AST 3129.0 ms). Vì vậy before/after tối ưu dùng A/B xen kẽ trong cùng tiến trình; số baseline chỉ để tham chiếu, không so tuyệt đối giữa các lần chạy khác nhau.

### Giai đoạn 11 — tối ưu 1: bỏ gọi `clear.plan` cho vòng không có `Index` chưa chứng minh

- **Vấn đề đo được**: profile `codegen/mir_pilot.py::_precheck` cho thấy mọi `ForStmt`/`WhileStmt` đều gọi `codegen/clear.py::plan` chỉ để xem có fallback `loop bounds hoist plan outside pilot`; trên nguồn bench, `clear.Look._measured` chiếm ~1/3 thời gian sinh IR pilot trong profile.
- **Thay đổi**: thêm `_loop_may_hoist_index(tf, loop)` — True khi body (và `test` của `while`, `iterable` của `for`) chứa `Index` có `node_id` không nằm trong `tf.bounds_proven`, đúng điều kiện duy nhất `clear.Look.index` mới thêm `("index", …)` vào `plan.tried`. `_precheck` chỉ gọi `clear.plan` khi điều kiện này đúng; ngược lại vòng không thể sinh `"index"` trong tried nên bỏ qua plan. Không đổi quyết định/fallback hay verifier/evidence.
- **Kiểm chứng tương đương**: quét 98 file corpus (733 vòng × 2 chế độ `checked` = 1466 ca): 412 ca predicate True (giữ gọi plan), 1054 ca False; gọi `clear.plan` trên toàn bộ 1054 ca False → **0 ca** có `index` trong `plan.tried` (không bỏ sót fallback nào).
- **A/B cùng tiến trình** (xen kẽ predicate cũ luôn-True ↔ predicate mới, nguồn bench 12 hàm):
  - micro pilot IR median **9.80 ms → 5.50 ms** (6 lần mỗi bên; old `[11.28, 10.19, 7.83, 9.40, 7.91, 11.85]`, new `[5.59, 5.03, 7.38, 5.40, 5.19, 5.76]`); AST tham chiếu 7.36 ms — pilot nhanh hơn AST trên nguồn nhỏ sau tối ưu.
  - corpus pilot pass (98 file, 1326 hàm): total **~3902 ms → ~3729 ms** (old `[3930.9, 3873.4]`, new `[3654.7, 3802.6]`, 2 cặp xen kẽ) ~**4.4%**; phần lớn thời gian corpus là AST fallback + ghép chuỗi IR lớn nên hiệu quả nhỏ hơn micro.
- **Test hồi quy**: `test_pilot_clear_plan_runs_only_for_unproven_index_loops` (spy `codegen.clear.plan`: `proven`/`foreach`/`plain_loop` đi MIR và không gọi plan; `hoisted`/`while_index` vẫn fallback đúng lý do `loop bounds hoist plan outside pilot`, plan chỉ được gọi cho hai hàm này).
- **Kiểm chứng**: `tests.test_mir_pilot tests.test_decisions` → **Ran 38 tests in 69.243s ... OK**; `tests.test_mir_pilot.MirPilot.test_pilot_clear_plan_runs_only_for_unproven_index_loops` cùng các test fallback/routes liên quan qua.

### Giai đoạn 11 — tối ưu 2: `parallel_info` O(1), bỏ slot map khi không có require, hoãn verify sau gate

- **Vấn đề đo được** (profile pilot-mode trên corpus, cProfile 5.03s):
  - `_precheck` walk toàn bộ AST lần hai chỉ để tìm `ParallelForStmt`/`ParallelScopeStmt`; sema đã ghi `tf.parallel_info` cho mọi node parallel (kiểm 15/15 hàm parallel trong corpus; `sema/types/parallel.py` đặt ở `_check_parallel_for`/`_check_parallel_scope`).
  - `_note_require_decisions` gọi `_decision_slot_map()` (`structural_slots` duyệt AST) cho mọi hàm kể cả không có `require` (`structural_slots` ~0.23s trong profile 5.03s).
  - `try_emit` gọi `session.lower` (lower + verify) trước rồi mới `_mir_gate`: 217 hàm qua `_precheck` nhưng chỉ 55 hàm được nhận; 161 hàm bị gate từ chối sau khi đã lower + verify (`verify_function` 423 lần / ~0.394s profile).
- **Thay đổi**:
  - `codegen/mir_pilot.py::_precheck`: `if tf.parallel_info: return "parallel code outside pilot"` thay walk parallel (vẫn giữ thứ tự ưu tiên cũ: generic/main/attributes/library/tham số/return rồi mới tới parallel; bỏ import `ParallelForStmt`/`ParallelScopeStmt`).
  - `codegen/base.py::_note_require_decisions`: return ngay khi `not self.fn.requires` (vòng `zip` rỗng nên không đổi record nào; `_note_ensure_decisions` vốn đã có early return).
  - `mir/lower.py::LoweringSession`: thêm `lower_unverified`, `verify_pending`, `discard_pending`; `lower()` giữ hành vi cũ = `lower_unverified` + `verify_pending`. `codegen/mir_pilot.py::try_emit` dùng `lower_unverified` → `_mir_gate` → nếu gate từ chối (hoặc lỗi) thì `discard_pending()` gỡ các hàm chưa verify khỏi session; nếu gate nhận mới `verify_pending()` trước khi phát IR. Hàm được nhận vẫn được verifier kiểm đầy đủ trước khi phát; không nới verifier/evidence.
  - Test mới `test_lowering_session_defers_and_discards_rejected_functions` (lower `bad` chưa verified → discard gỡ khỏi session → `lower("ok")` verify và dùng lại cache).
- **A/B cùng máy, 3 cặp tiến trình cũ/mới xen kẽ** (worktree `9c7aaac` ↔ working tree, cùng script bench micro + corpus):
  - corpus pilot (98 file, 1326 hàm): median **1678.52 → 1492.69 ms** (~**-11.1%**; old `[1764.83, 1678.52, 1651.16]`, new `[1492.69, 1498.80, 1487.57]`).
  - corpus AST: median **1376.13 → 1336.94 ms** (~**-2.9%**; old `[1368.45, 1376.13, 1391.07]`, new `[1336.94, 1354.10, 1335.61]`) nhờ bỏ slot map require.
  - micro pilot: median **5.12 → 5.13 ms** (không đổi trong nhiễu; old `[5.12, 5.02, 5.18]`, new `[4.88, 5.13, 5.13]`) — lợi ích nằm ở chi phí per-function corpus/fallback.
  - Pilot/AST trên corpus còn ~**1.116×** (từ ~1.22–1.24× ở các số trước); micro pilot ~5.1 ms so AST ~7.0 ms.
- **Kiểm chứng**: `tests.test_mir_pilot tests.test_mir tests.test_mir_parity tests.test_decisions tests.test_obligations tests.test_architecture` → **Ran 85 tests in 71.834s ... OK**.

### Giai đoạn 9 (bổ sung) — `site` cho `Copy`/`Move` để debugger dừng đúng dòng gán

- `mir/ir.py`: `Copy` và `Move` có thêm trường tuỳ chọn `site: int | None = None` (node AST nguồn); mặc định `None` nên MIR dựng tay trong test/verifier không đổi.
- `mir/lower.py`: `_Builder` theo dõi `self.site`; `_lower_stmt` bọc thân câu lệnh để đặt `self.site = s.node_id` (khôi phục trong `finally`), `_emit` tự gắn `site` cho mọi `Copy`/`Move` phát ra trong câu lệnh nếu chưa có. Nhờ vậy mọi đường gán (`let`, gán biến/field/index, `+=`, vòng lặp, trả về, tuple let...) có site đúng dòng câu lệnh mà không phải sửa từng điểm phát.
- `codegen/mir_pilot.py`: không cần sửa — `_emit_function` vốn đọc `instr.site` cho mọi instruction và đặt `_cur_node`, nên `DILocation` của store/copy theo dòng gán.
- **Kiểm chứng**: test mới `test_pilot_debug_copy_move_sites_follow_assignment_lines`: hàm `assign(a, b) { var x = a; x = b; x = x + 1; x }` (debug pilot) có MIR `Copy` site phủ dòng 2,3,4,5; IR debug có store `!DILocation` ở cả dòng 2,3,4,5; `Move` của `let v = [n, 2]` có site; build debug pilot và `lldb --batch` break dòng 2 rồi 3 lần `thread step-over` dừng lần lượt dòng 2→3→4→5 (test tự skip nếu máy không có lldb).
- **Kiểm chứng nhóm**: `tests.test_mir_pilot tests.test_mir tests.test_mir_parity tests.test_decisions tests.test_obligations tests.test_architecture` → **Ran 86 tests in 73.865s ... OK** (gồm cả lldb step mới).

### Giai đoạn 11 — số đo cuối sau tối ưu 1–2 và Copy/Move site

- **`python -B bench/phase11_bench.py --repeats 7 --corpus --corpus-repeats 2`** (Python 3.13, Clang/LLD 23.1.7, win64):
  - check ấm median **7.87 ms** (cold 90.61 ms, peak traced **5.49 MB**);
  - sinh IR pilot median **4.92 ms** (min 4.81; peak events **0.22 MB**, 37379 chars, 11 MIR / 1 fallback `main`, builds 3, analysis_hits 4, certificate_hits 4, decision_checks 4); AST median **6.60 ms** (min 6.23; 0.15 MB, 30801 chars) — pilot nhanh hơn AST ~25% trên nguồn micro;
  - native compile debug pilot 339.69 ms vs AST 263.51 ms, release pilot 238.36 ms vs AST 235.56 ms; chạy exe median debug 8.36 vs 7.82 ms, release 7.74 vs 9.57 ms; kết quả cả bốn lượt `[74, "", ""]`; `process_peak_rss_mb` **93.11 MB**;
  - corpus 98/98 file, front 3031.78 ms: pilot sinh IR **1510.88 ms** (1326 hàm, **55 MIR / 1271 fallback = 4.15%**, 10501110 chars, `analysis_builds=34`, `analysis_hits=69`, `certificate_hits=13`); AST **1328.59 ms** (10432654 chars) — pilot còn chậm hơn AST ~13.7% trên corpus fallback-heavy; so baseline 1695.40/1369.60 (~1.24×) đã giảm còn ~1.14× (bench này) và 1.116× (A/B tối ưu 2).
  - **Ghi chú trung thực**: `analysis_builds` corpus tăng 27→34 và `certificate_hits` giảm so với baseline vì `discard_pending` gỡ các hàm chưa verify của ca gate từ chối; khi hàm phụ thuộc được dùng lại thì bị lower lại (phân tích CFG mới); tổng thời gian vẫn giảm như A/B cho thấy. Số tuyệt đối giữa các lần chạy khác nhau trên máy này dao động mạnh, nên chỉ A/B cùng tiến trình/cặp xen kẽ là so sánh đáng tin.
- **Đối chiếu yêu cầu RFC GĐ11**: đã đo check, sinh IR, build debug/release, thời gian chạy, bộ nhớ (tracemalloc + peak RSS), số analysis build/hit, tỷ lệ MIR/AST và benchmark compile-time diện rộng trên corpus; tối ưu có bằng chứng và không nới verifier/evidence.
- **Giới hạn còn lại**: corpus fallback-heavy (chỉ 4.15% hàm đi MIR) nên pilot vẫn chậm hơn AST ~14% trên corpus do phải thử precheck/lower trước khi quay lại AST; các khoảng trống Phase 8–9 chưa làm gồm Vec sở hữu/mut Vec, sort_by/closure capture, clear-plan loop hoist trong MIR, enum payload DIType chi tiết, ContractPlan trạng thái hoisted/conditional_fast_path và prover đọc MIR facts sâu hơn.

### Xác nhận full gate sau Giai đoạn 10–11

- `python -B tests/run_tests.py -j 4` (Python 3.13, Clang/LLD 23.1.7, GPU Intel Arc qua OpenCL; bỏ `PYTHONPATH`): **1535 cases in 460 jobs, 0 jobs failed, 371s** (chậm nhất `test_random_loops` 57s, `test_same_as_with_every_check` 37s, `test_advanced` 36s). So với gate cuối GĐ9 (1531 cases / 456 jobs) là **+4 case / +4 job** đúng bằng 4 test hồi quy mới của GĐ10–11 (`test_pilot_fallback_groups_report_explicit_reasons`, `test_pilot_clear_plan_runs_only_for_unproven_index_loops`, `test_lowering_session_defers_and_discards_rejected_functions`, `test_pilot_debug_copy_move_sites_follow_assignment_lines`); **0 job lỗi**.

### Rà soát sau Giai đoạn 10–11 và đối chiếu nhánh nghiên cứu `audit/kaelo-19fda49`

- **Sửa điểm audit còn treo (`mir_call_matches` bị bỏ qua)**: `tools/proof/contracts.py::_identified` trước đây gọi `self.mir_call_matches(name, site)` nhưng không dùng kết quả (ghi trong `Kaelo-Audit-19fda49.md`). Nay kết quả được dùng làm điều kiện: chỉ lấy `callee_require` từ MIR obligation ids của callee khi MIR facts của caller không phủ nhận call site (`confirmed is not False`); nếu `False` (hoặc caller không hạ được MIR → `None`) thì `identity` dựng lại `callee_require` từ slot AST như cũ. Test mới `test_mir_call_site_mismatch_is_not_trusted_for_call_obligation_ids` (xóa `call_sites` của facts caller → `mir_call_matches` False nhưng `obligation_id` của call promise giữ nguyên nhờ fallback AST).
- **Đối chiếu nhánh nghiên cứu** (chỉ đọc, không merge/push nhánh): đọc `docs/audit/19fda49/Kaelo-Audit-19fda49.md`, `docs/audit/19fda49/Kaelo-Syntax-Review-cca609e.md`, `docs/audit/9669986/README.md` (mục 4 "Thứ tự nghiên cứu đề xuất cho Kaelo") và chạy bộ probe kèm theo trên `main` hiện tại:
  - `kit/check_expectations.py`: **59 checks, 0 failed**.
  - `kit/run.py`: không còn `DIFFERENCE`/`ORDER`; ma trận số 169/169, logic 72/72; `tests/cases` accepted 575/575 + rejected 371/371; fmt ổn định 116/116 file, 37/37 guide, 575/575 case. 5 `parse_err` trên Windows là do `kacorpus.py` của kit kiểm `str(path).startswith("std/")` nên trượt `std\*` trên Windows (bản Linux gốc parsed 121/121) — lỗi của probe kit, không phải compiler.
  - `kit/debug_ir.py`: failed cases 0 (4 ca tham số; vòng `llvm-as`/`llvm-dis` tự skip vì máy không có).
  - `kit/sort_ir.py`: không chạy trọn trên Windows host vì probe dựng target `linux64` bằng clang Windows (`-fPIC` unsupported); kiểm riêng ma trận `win64` debug/release: `i8/u8/i16/u16/isize` fallback `vec_sort element type ...` không phát `sort_numbers`; `i32/u32/u64/usize/int` đi MIR có `call void @sort_numbers` — khớp bản sửa A1.
  - Các ca bổ sung ở `Kaelo-Syntax-Review-cca609e.md` (xuống dòng trước `[0]`, tuple 1 phần tử, `-x ?? 7`) nay đều bị chẩn đoán đúng trên `main`.
  - Hướng nghiên cứu mục 4 của README (đo `bench/versus` p50/p95, thí điểm CPU/GPU/RAM/incremental build) là đề xuất nghiên cứu tiếp theo, không phải lỗi hiện tại; `bench/versus/run.py` hiện đã giữ mẫu qua `rounds`, in min/median/p95, peak RAM và đối chiếu kết quả giữa các ngôn ngữ.
- **Rà lại các thay đổi GĐ10–11**: không phát hiện thêm lỗi; giữ nguyên prefilter clear-plan, `parallel_info` O(1), hoãn verify sau gate (mọi MIR được phát đều qua verifier trước khi emit; MIR bị gate loại bị hủy khỏi session) và Copy/Move debug site. Giới hạn trung thực: `sort_ir.py` chưa kiểm được target `linux64` trên máy Windows này.
- **Kiểm chứng sau sửa**: `tests.test_decisions tests.test_obligations tests.test_architecture tests.test_mir` → **Ran 60 tests in 14.320s ... OK**; `tests.test_prove` → **Ran 32 tests in 16.175s ... OK**. Không chạy lại full gate vì các phần không đổi đã có kết quả cố định ở trên; thay đổi mới chỉ ảnh hưởng `tools/proof/contracts.py` và đã được hai nhóm test trên phủ.

### Chuẩn hóa kiến trúc & tối ưu hạ tầng test (không giảm độ phủ)

- **`tests/cases.py` lazy-import**: bỏ import nặng ở cấp module (`codegen.generate`, `extensions.registry`, `interp.machine`, `syntax.modules`, `sema`, `syntax.parser`, `core.clang`, `runtime.cache`); registry/policy khởi tạo lần đầu `check()`, `generate`/`ensure_llvm_path`/`linker_flags`/`check_program` chỉ nạp trong `compile_library`, `Interpreter` chỉ trong `run_cases`, `effects`/`load_program` trong hàm tương ứng. Đo `python -B -X importtime -c "import cases"`: **~588 ms → ~115–128 ms**; job chỉ dùng `kaelo`/`run_program` không còn kéo theo sema/codegen/registry.
- **`tests/run_tests.py` gom batch unittest**: `BATCH=4`, gom method cùng lớp vào một job cách ly dùng `loadTestsFromNames` thay vì spawn một tiến trình cho mỗi method (319 → **93 job unittest**, tổng **461 → 235 job**; tổng số case/test method giữ nguyên 1536); giữ timeout/isolation theo batch, `-k`, `--sanitize`, in top 6 slowest. Đo nhanh: `-k test_architecture` 15 cases/4 job 3s; `-k everyday` 144 cases/6 job 5s; `-k test_mir_pilot` 24 cases/6 job 20s (trước 24 job riêng). Không xóa/giảm test nào; quét AST xác nhận không có method test trùng thân chính xác trong `tests/test_*.py`.
- **Sửa hồi quy do lazy-import**: `OtherSystems.test_objects` trước dựa vào side effect `cases` import gọi `ensure_llvm_path()`; nay tự gọi `ensure_llvm_path()` trước `shutil.which("llvm-objdump")`. Lần full gate đầu sau đổi runner lộ đúng 1 lỗi này (1536 cases/235 jobs/288s, 1 job lỗi), đã sửa và chạy lại `-k OtherSystems` 3 cases/1 job OK.

### Chuẩn hóa kiến trúc — gom helper trùng lặp (giữ oracle độc lập có chủ đích)

- `core/types.py::array_parts` là định nghĩa duy nhất cho `Array[T,N]`; `mir/aggregates.TypeTable.array_parts` gọi lại; `codegen/mir_pilot.py` bỏ `_array_parts` riêng và dùng chung (bớt 20 chỗ lặp logic).
- `core/decisions.py::short_hash` dùng chung với `tools/obligations.py` (giữ đúng digest size 8 ký tự cho obligations và 6 cho decisions); bỏ bản `blake2b` trùng.
- `interp/library.py::lib_args` dùng chung với `interp/builtins.py` (`_eval_args = lib_args`); bỏ closure eval trùng.
- `sema/names/namespace.py`: bỏ `_key` (bản sao của `interface`), gọi `self.interface`.
- `codegen/opencl.py`: `do_fptoui = do_ptrtoint` (cùng thân chuyển sang `ulong`).
- `mir/builtins.py`: `_numeric_key` dùng chung cho `vec_sort` và nhánh natural của `lib_sort_by` (NaN cuối, -0.0 trước +0.0).
- `tests/test_architecture.py`: gom hai closure `reach` trùng thành `_reach(graph, start)`.
- **Cố ý giữ**: các bản sao giữa `interp/machine.py` và `mir/scalars.py` (`ieee_div`, `_trunc_rem`, `ensure_cap`, `push`), giữa `interp/library.py` và `mir/builtins.py` (sort helpers) vì AST interpreter và MIR interpreter/native là các oracle độc lập theo RFC — gộp sẽ che mất lệch hành vi chéo; các helper một dòng `kinds` trong `tools/autotest.py`/`tools/diff.py` cũng giữ vì quá nhỏ và khác ngữ cảnh.
- **Kiểm chứng**: `tests.test_architecture tests.test_obligations tests.test_audit_syntax` → **Ran 33 tests in 9.333s ... OK**; `tests.test_stdlib_parity tests.test_mir` → **Ran 25 tests in 4.068s ... OK**; `tests.test_tools.Gpu tests.test_tools.OtherSystems` → **Ran 22 tests in 64.785s ... OK**.

### Giai đoạn 3 (bổ sung) — quyết định bounds cho guard của builtin

- **Khoảng trống đã ghi trước đây**: báo cáo quyết định mới phủ `Index` bounds và `require`; guard bounds của builtin (`slice_view`, `slice_swap`/`vec_swap`, `copy_from_slice`...) không có record.
- **Thay đổi**:
  - `core/decisions.py::BOUNDS_REASONS` thêm `kept_builtin_guard` ("no proof is recorded for this builtin bounds guard; the runtime check is kept").
  - `codegen/base.py::record_builtin_guard_decision(e, guard, mir_certificate=None)` ghi vào cùng `DecisionLog` (`kind="bounds"`, identity `bounds_id` theo structural slot + `render(node)`), evidence có `guard_kind`, dependency `guard:<kind>`, outcome `kept`, reason `debug_profile` (debug) / `kept_builtin_guard` (release), `sema_proof`/`proof` = `unproven` (không có chứng chỉ, giữ nguyên kiểm tra runtime).
  - AST: `cg_slice_view` (bounded), `cg_slice_swap`, `cg_slice_copy`, `cg_vec_swap`, `cg_vec_try_pop` khi `vec_swap_remove` ghi quyết định.
  - MIR pilot: `slice_view` (bounded), `slice_swap`, `slice_copy_from_slice` ghi cùng record với `mir_certificate="not_certified"`; `vec_swap`/`vec_swap_remove` chưa vào pilot nên fallback AST ghi record như trước.
- **Kiểm chứng**: test mới `test_builtin_bounds_guards_are_recorded_in_both_backends` kiểm release/debug × AST/pilot: tập `guard_kind` gồm `slice_view`, `slice_swap`, `slice_copy_from_slice`, `vec_swap`; record AST == pilot theo key (id, function, kind, line, text, sema_proof, outcome, reason, proof, guard_kind, profile); outcome `kept`; pilot functions `views`/`mutate` đi `"mir"` với `mir_certificate=not_certified`, `vecswap` fallback AST `not_applicable`; `tests.test_decisions tests.test_obligations tests.test_architecture` → **Ran 42 tests in 19.147s ... OK**.

### Giai đoạn 6 (bổ sung) — certificate `vec_literal_guard` cho Vec literal sau `vec_new` + `vec_push`

- **Khoảng trống đã ghi trước đây**: `static_guard_evidence` chỉ phủ hằng số/array literal/index hằng/FnRef đơn; chưa có rule cho Vec literal sau `vec_push`.
- **Thay đổi**:
  - `core/evidence.py`: thêm `vec_literal_guard` vào `EVIDENCE_RULE_KINDS` (`slice_guard`) và `RULE_VERSIONS` v1.
  - `mir/bounds_proof.py`: rule versioned v1 với shape `{status, rule, rule_version, index, length}`; checker độc lập `_check_vec_literal` + `_vec_literal_length` chỉ chấp nhận hàm một block là entry (terminator `Return`/`Trap`/`Unreachable`, không vòng), `Builtin vec_new` + chuỗi `Alias`/`Move` + đếm `vec_push` trước site; chỉ cho phép đọc `lib_len`/`__iter_item`/`__getitem`/`vec_capacity` trên cùng root, mọi thao tác khác (đổi độ dài, call, copy, drop, alias lạ...) đều từ chối; index phải hằng, khớp facts và `0 <= index < length`.
  - `static_guard_evidence`: đề xuất facts `vec_literal_guard` cho `__getitem`/`__setitem` khi receiver là Vec literal (kể cả push tường minh trong khối thẳng: `var v = [1, 2]; v.push(3); v[1]` ⇒ length 3); `mir/lower.py` cho phép nâng cấp evidence `unproven` bằng rule mới rồi verifier kiểm lại độc lập.
- **Giới hạn trung thực**: chưa phủ hàm đa khối/vòng lặp/`__setitem` (evidence vẫn `unproven`, runtime check giữ nguyên); pilot chưa nhận Vec sở hữu nên certificate này chưa bỏ check trong pilot — nó hoàn thiện evidence/verifier độc lập và mở đường cho Vec pilot sau này.
- **Kiểm chứng**: test mới `test_vec_literal_guard_certificate_is_independent_and_rejects_tampering` (literal length 3 certified; `pushed` length 3 certified; hàm có `if` giữ `unproven`/`False`; sửa length/index/rule_version/rule → `certified_site` False và `validate_evidence` ném `ValueError`; thêm một `vec_push` vào CFG → certificate cũ bị từ chối). `tests.test_decisions tests.test_mir tests.test_mir_parity tests.test_obligations tests.test_architecture tests.test_mir_pilot` → **Ran 89 tests in 71.705s ... OK**.

### Giai đoạn 9 (bổ sung) — DIType payload enum theo từng variant

- `codegen/debug_info.py`: gom phần dựng `DICompositeType` vào `_add_composite(tag, ...)`; thêm `add_union_type`; `add_struct_type` giữ nguyên format cũ.
- `codegen/mir_pilot.py::_debug_type`: enum giờ là struct ngoài `{ tag: i32, payload }` (tag offset 0, payload offset 64 bit); payload là `DICompositeType(tag: DW_TAG_union_type, name: "<E>.payload")` với một member cho mỗi variant có payload, mỗi member trỏ tới struct `<E>.<Variant>` có field `0..n` đúng kiểu `_debug_type` và offset theo `flat_slot_len`; enum không có payload giữ nguyên chỉ tag; enum lồng/queue dùng `seen` như cũ.
- **Kiểm chứng**: test mới `test_pilot_debug_enum_payload_types_describe_variants` kiểm IR debug có `E` structure, `E.payload` union, `E.One`/`E.Pair` struct, member `One`/`Pair`; build debug AST↔pilot khớp kết quả `7`. Kiểm tay thêm: clang `-c` IR debug có union không in cảnh báo `invalid debug info` (chỉ cảnh báo override target triple).
- **Giới hạn**: mới kiểm metadata IR + build/run; chưa có test lldb `frame variable` đọc payload union; nếu debugger không hiển thị đẹp thì vẫn không ảnh hưởng tính đúng đắn.

### Giai đoạn 7 (bổ sung) — trạng thái quyết định chuẩn hóa cho từng check

- **Khoảng trống đã ghi**: `ContractPlan`/báo cáo quyết định mới có `outcome` (`kept`/`removed`/`conditional_fast_path`) và reason rời; chưa có một trường trạng thái chuẩn phủ đủ `kept/removed/hoisted/conditional_fast_path/disabled_by_configuration` cho từng record.
- **Thay đổi**: `core/decisions.py` thêm `DECISION_STATUSES` và `decision_status(entry)`:
  - `conditional_fast_path` → `conditional_fast_path`;
  - `removed` + lý do loop hoist (`loop_hoist_precheck`, `loop_static_fixed_array`, `cleared_by_loop_analysis`) → `hoisted`;
  - `removed` + lý do cấu hình (`CONFIG_REASONS` hoặc `disabled_by_configuration`) → `disabled_by_configuration`;
  - `removed` còn lại → `removed`; `kept` → `kept`.
  Mỗi entry trong `DecisionLog.report(config)["checks"]` có thêm `status`; `_summary` trong `compare_reports` cũng có `status` (tính từ entry). Các trường cũ `outcome`/`reason`/`evidence`/`dependencies` giữ nguyên nên so sánh và `.cert.json` cũ vẫn tương thích (chỉ thêm trường).
- **Kiểm chứng**: test mới `test_decision_status_covers_kept_removed_hoisted_conditional_and_disabled`: require debug/kept, release default/disabled_by_configuration, keep-contracts proven/removed, unproven/kept; ensure debug/kept, release default/disabled_by_configuration, proven/removed; bounds loop proven/removed, debug/kept, fast loop/conditional_fast_path; helper trực tiếp `hoisted`/`removed`/`kept`. `tests.test_decisions tests.test_obligations` → **Ran 29 tests in 10.064s ... OK**.
- **Giới hạn trung thực**: `hoisted` là tên trạng thái khi record `removed` mang lý do hoist; trường hợp vừa bỏ nhánh nhanh vừa giữ nhánh chậm vẫn là `conditional_fast_path` (không nâng thành đã chứng minh/bỏ hẳn).

### Kiểm chứng cuối đợt chuẩn hóa + xử lý khoảng trống

- **Full gate**: `python -B tests/run_tests.py -j 4` (bỏ `PYTHONPATH`, Python 3.13, Clang/LLD 23.1.7, GPU Intel Arc qua OpenCL): **1540 cases in 236 jobs, 0 jobs failed, 236s** (chậm nhất `Guides.test_advanced+4` 50s, `test_random_loops` 41s, `BrokenText.test_names_1+4` 35s, `Loops.test_no_check_is_left+4` 33s, `MemoryTest.test_edits_1+4` 29s, `test_left_to_right` 29s). So với gate trước đợt này (1535 cases/460 jobs/371s) và gate tạm sau runner (1536/235/288s, 1 lỗi `test_objects` đã sửa): **+5 test mới** (1 test mir_call_matches kỳ trước + 4 test đợt này: builtin guard, vec_literal_guard, enum debug, decision status), **job giảm 460→236**, wall **371s→236s** (~-36%, có nhiễu máy) mà không xóa/giảm test nào.
- **Benchmark checkpoint** sau đợt này (`bench/phase11_bench.py --repeats 5 --corpus --corpus-repeats 1`, một lần chạy): check 7.57 ms; micro pilot **4.97 ms** (min 4.71, 0.22 MB, 37379 chars, 11 MIR/1 fallback `main`, builds 3, hits 4, cert hits 4) vs AST **6.75 ms** (30801 chars); corpus pilot **1487.85 ms** vs AST **1319.78 ms** (55 MIR/1271 fallback = 4.15%, builds 37); native compile debug 307.79 vs 262.34 ms, release 232.79 vs 225.56 ms; chạy exe ~7.5–8.3 ms; cả 4 lượt trả `74`; peak RSS 92.03 MB. Không thấy hồi quy đáng kể so với mốc `aeed53b` (4.92/6.60 micro, 1510.88/1328.59 corpus); số tuyệt đối vẫn nhiễu giữa các lần chạy.
- **Các khoảng trống lớn còn lại (chưa làm trong đợt này, lý do)**:
  - GĐ8: Vec sở hữu/mut (`literals`, `vec_push/pop/drop/clone`, `__setitem`), `sort_by`/closure capture, clear-plan loop hoist vào MIR pilot — cần mở rộng emitter/ABI lớn và kiểm chứng native rộng; certificate `vec_literal_guard` và quyết định guard builtin đã sẵn sàng nhưng pilot vẫn fallback các nhóm này (corpus 4.15% hàm MIR).
  - GĐ1: `mir/builtins.py::validate_builtin` vẫn dùng nhánh kiểu riêng theo kind, chưa chuyển toàn bộ sang spec dữ liệu trong `core/ops.py`.
  - GĐ7: prover vẫn phân tích điều kiện/vòng lặp/số học từ AST; MIR facts mới dùng cho obligation id/call site/evidence counts, chưa thay đầu vào prover; trạng thái quyết định chuẩn hóa nằm ở `DecisionLog` (ContractPlan vẫn là kế hoạch clause per-build).
  - GĐ9: enum payload union mới kiểm metadata IR + build/run, chưa có test lldb `frame variable`; debugger coverage vẫn là mức tối thiểu.
  - GĐ11: incremental object/build cache (tách khỏi runtime) chưa triển khai, mới có benchmark compile-time; đo vẫn một máy, dao động lớn.
  - Test: các test nặng còn lại là oracle/integration có chủ đích (`Guides`, `test_random_loops`, `test_loops`, `BrokenText`, `MemoryTest`...); không tìm thấy method test trùng thân chính xác, nên muốn nhanh hơn nữa phải giảm độ phủ oracle hoặc cơ chế cache build — chưa làm.

### Sửa các finding kiểm toán sau `944761f`

#### Finding 4 + 6 — `array_of.meta["len"]` và đồng bộ registry evidence

- `mir/builtins.py::validate_builtin`: `array_of` từ chối `meta["len"]` không phải int hoặc khác số phần tử của `result_typ` (`Array[T,N]`).
- `mir/bounds_proof.py::_check_const_slice` và `static_guard_evidence`: với `array_of`, độ dài lấy từ `result_typ` + `len(args)` (không tin `meta["len"]`); nếu `meta["len"]` có mặt và lệch thì certificate bị từ chối / producer không đề xuất. Tampering `meta["len"]=3` trên `Array[i64,2]` giờ làm `certified_site` False và `verify_function` ném `MirVerifyError`.
- `core/evidence.py`: `RULE_VERSIONS` bổ sung `const_arith_safe`, `fnref_nonnull`, `const_slice_guard`; `EVIDENCE_RULE_KINDS` đổi giá trị sang tuple kind hợp lệ (`const_arith_safe` → `("overflow","shift","div")`, các rule khác 1 phần tử) để mọi phần tử nằm trong `EVIDENCE_KINDS`.
- Test mới `test_array_of_metadata_and_evidence_registry_stay_consistent` kiểm registry khớp `bounds_proof.supported_rules()`, `validate_builtin` từ chối meta lệch, certificate gốc True, tampered meta False + verifier từ chối. `tests.test_decisions tests.test_mir tests.test_architecture tests.test_obligations` → **Ran 64 tests in 14.659s ... OK**.

#### Finding 2 — `contract_hash` băm phụ thuộc thực thể mà clause/default tham chiếu

- `sema/types/contracts.py`: thêm `_ContractDependencies` + `fill_contract_hashes(typed)`; `compute_contract_hash(fn, dependencies=())` bổ sung `default` của từng tham số và danh sách dependency digest. Dependency gồm:
  - hằng số hằng/clause tham chiếu (declaration + giá trị đã tính; module root chuẩn hóa `<self>` để không phụ thuộc tên file),
  - function được gọi/function pointer trong clause hoặc default (AST đầy đủ + đệ quy dependency của hàm đó; hỗ trợ cả tee cached qua `tf.before.runs`/namespace symbols),
  - định nghĩa struct/enum/tuple/container type được dùng trong signature/clause/field (field type, variant, lồng nhau),
  - hằng số/biến thể được dùng trong default expression (resolve qua `Namespace.constants`/`resolve_call`/`resolve_type`).
- `sema/common.py`: `TypedFunction.contract_hash_value` + property `contract_hash` ưu tiên giá trị tính trước khi seal (fallback hash cũ cho đối tượng dựng tay).
- `sema/__init__.py`: gọi `fill_contract_hashes` sau ownership, trước `seal()`; bỏ qua hàm thư viện `of_library`.
- Test mới `test_contract_hash_covers_referenced_entities` (trong `tests/test_tools.py::Commands`): đổi giá trị `const K`, thân hàm `g` được `ensure` gọi, default literal, default dùng `K`, đổi giá trị `K` khi default dùng `K`, đổi field type `P.a` → hash đều đổi; thụt lề lại (format) và đổi thân hàm `other` không liên quan → hash giữ nguyên; `kaelo contract --expect` báo E218 khi `g` đổi thân. Kiểm thêm: hash ổn định giữa `kaelo check` lần đầu và lần dùng memory cache. Lưu ý: thêm/đổi chữ ký một hàm khác vẫn đổi hash file-level vì hash file gồm mọi contract của file (thiết kế sẵn có).
- **Kiểm chứng**: `test_contracts`, `test_contract_hash_covers_referenced_entities`, `test_a_contract_tries_methods_and_loops`, `tests.test_architecture`, `tests.test_obligations` → **27 tests OK** (một tên test không tồn tại trong lệnh rà soát không ảnh hưởng).

#### Finding 1 — `replace-fn` guard cho method/generic/file cũ lỗi/attributes (và fix `type_digest`)

- `tools/fmt.py::_find_tf` nhận thêm `plain_name(short)` cho method (`P__f` ↔ `P.f`), method generic (`Owner__args__method` ↔ `Owner.method`) và generic function (`id__i64` ↔ `id`).
- `replace_fn` không còn bỏ qua guard khi `before_checked is None`/không tìm thấy `TypedFunction`: parse AST hàm cũ/mới từ text (`_function_node`) và so `_contract_parts` = (attributes canonical, requires canonical, ensures canonical, uses sorted đúng bằng nhau) — áp dụng cả khi file cũ lỗi type (chỉ cần parse được). Thêm/bớt/đổi thuộc tính (`@export_c`, `@test`, `@gpu`...) giờ cần `--allow-contract-change`; test `test_replace_a_function_with_attributes` cập nhật có căn cứ: đổi `@test(stops="no")` → `@test` bị từ chối rồi cho phép với flag.
- `sema/types/contracts.py::type_digest`: ép `type_node(t).args` (TypeNode) sang `str` khi duyệt phụ thuộc kiểu — sửa crash phát hiện qua test `Writing.HOLES`/`two_versions` (type generic/`???`).
- Test mới `test_replace_fn_contract_guard_covers_methods_generics_and_broken_old_file`: method `P.f`/generic `id` đổi contract bị từ chối, method cùng contract thay được; file cũ lỗi body (`"wrong"`) vẫn chặn xóa `require` khi thiếu flag và cho phép khi `--allow-contract-change`.
- **Kiểm chứng**: `tests.test_tools.Writing`, `tests.test_obligations`, `tests.test_mcp.Asked.test_replace_fn_contract_guardrails`, `tests.test_tools.Commands.test_contract_hash_covers_referenced_entities` → **Ran 18 tests in 16.747s ... OK**.

#### Finding 3 — generic function nhận named argument và default argument

- `sema/names/instances.py`: thêm `_generic_arguments(e, fn, unit_id)` sắp đối số theo tên tham số (giữ thứ tự xuất hiện gốc để suy luận), điền default qua `_default`, kiểm tra trùng/không tồn tại/thiếu/thứ tự named giống `_arranged`; `_resolve_generic` dùng các cặp `(pattern, arg)` này để suy luận `T` (kể cả từ biểu thức default như `f()` với `x: T = 1`), sau đó đường call chung `_arranged`/`_ordered_call` vẫn thực hiện sắp xếp, chèn default và đảm bảo thứ tự đánh giá trái→phải theo mã nguồn.
- Test mẫu mới trong `tests/samples/generic_methods.klo`: `generic_id(x: 2)`, `generic_pair(b: 2, a: 3)`, `generic_default(a: 4)` (default `b: T = 5`), và `generic_pair(b: generic_bump(mut x), a: generic_bump(mut x))` cho kết quả `21` (đánh giá đúng thứ tự nguồn).
- **Kiểm chứng**: `tests.test_mir tests.test_mir_pilot tests.test_stdlib_parity tests.test_audit_syntax tests.test_obligations` → **Ran 68 tests in 58.902s ... OK**; `tests/run_tests.py -k generic_methods` → **4 cases, 0 failed**.

#### Finding 5 — từ chối `mut` trong pattern thay vì bỏ qua âm thầm

- `syntax/patterns.py`: trước đây `self.accept("mut")` bị bỏ qua ở binding thường và field enum; nay báo `E101_UNEXPECTED_TOKEN: 'mut' cannot be used in a pattern` kèm gợi ý `bind the value with 'let' or 'var' in the arm's block, then change it there` (áp dụng cho `match` pattern, tuple pattern và `E { mut x }`). `for mut x in ...` và `if let mut ...` vẫn dùng đường parser riêng nên không đổi (`keyed_places` 10 cases OK).
- Test mới `test_mut_in_pattern_is_rejected_with_actionable_error` trong `tests/test_audit_syntax.py`; `tests.test_audit_syntax tests.test_mir` → **Ran 29 tests in 1.476s ... OK**; `run_tests.py -k keyed_places` → **10 cases, 0 failed**.

#### Finding 7 — `node_id` duy nhất cho wrapper `main` synthetic

- `syntax/parser.py::Parser.main`: parser lồng cho wrapper `fn main() -> i32 { match __main() ... }` dùng chung bộ đếm (`nested.next_id = self.next_id`, ghi lại sau khi parse), `Var` đối số của `Call("__main")` nhận `self.new_id()` thay vì 0, và params wrapper là bản sao fresh (`self.fresh(fn.params)`) thay vì chia sẻ node với `__main`. Kết quả: `walk(program)` trên chương trình có helper + `main() -> int or str` cho **29 node, 29 node_id duy nhất, không có 0**; check/sema không đổi.
- Test mới `test_main_wrapper_has_unique_node_ids`; `tests.test_audit_syntax tests.test_mir` → **Ran 30 tests in 1.488s ... OK**; `run_tests.py -k language` → **52 cases, 0 failed**.

#### Finding 8 — `kaelo cert` chỉ đọc trong phạm vi note và từ chối note sai cấu trúc sạch sẽ

- `tools/cert_note.py::trust_root(folder)`: gốc tin cậy của một note là thư mục gần nhất đi lên có `kaelo.toml` (project), nếu không có thì chính thư mục chứa note. `kaelo cert --root FOLDER` cho phép người dùng chỉ định gốc rộng hơn (vd. note đặt trong `out/` còn nguồn ở thư mục cha); không có `--root` thì chỉ trong gốc trên.
- `tools/cert.py::_inside(here, root, value, what)`: mọi đường dẫn note nhắc tới (`sources`, `built.from`, `link_files`, `include_dirs`, `search_dirs`, `project_path`) được resolve từ thư mục note rồi kiểm `is_relative_to(root)`; đường tuyệt đối hoặc `..` thoát ra ngoài bị từ chối bằng diagnostic rõ ràng ("lies outside"), không đọc/hash. `kaelo build --cert` không đổi hành vi (vẫn ghi note trỏ nguồn ngoài thư mục bằng `../...`); `kaelo cert` mặc định từ chối note đó, trừ khi người dùng đưa `--root`. Project build mặc định `build/release/...` vẫn `ok` không cần cờ vì gốc là thư mục project. `--root` trỏ tới thư mục không tồn tại bị từ chối.
- `tools/cert.py::_is_note`: kiểm cấu trúc format-2 (`format` đúng int 2, `file` basename không rỗng/`.`/`..`, `sha256`, `sources` dict str→str, `uses`/`unsafe` list str, `built` có `from`/`compiler`/`clang` str + `how` dict, `functions` list entry có `name`/`signature`/`uses`/`require`/`not_shown`/`ensure` với `text` str, `proven` bool, `reason` tùy chọn str) → thiếu/sai báo "is not a note" thay vì `KeyError`/`AttributeError` traceback. `options()` kiểm thêm tên option tồn tại và `choices` (`target`/`cpu`/`emit`/`gpu_backend`...) cùng bắt `SystemExit` của argparse như backstop → "there is no such way to build", không in usage/SystemExit.
- Test mới trong `tests/test_tools.py::Notes`: `test_a_note_reaches_only_its_folder_or_its_project` (escape qua `sources`/`built.from`/`link_files`/`include_dirs`/`search_dirs`/`project_path` bị từ chối "lies outside"; `--root` mở đúng thư mục được chỉ định; note ngoài thư mục nguồn `out/loose.dll --cert` vẫn build bình thường, `cert` mặc định từ chối và `cert --root <cha>` xác minh `ok`; project build `build/release` + cert vẫn `ok`), `test_malformed_notes_are_refused_cleanly` (15 biến thể thiếu/sai cấu trúc → "is not a note"; `target` lạ, `fast: 1`, `link_files` dạng chuỗi → "there is no such way to build"; note gốc trả lại vẫn `ok`), tất cả không có traceback.
- **Kiểm chứng**: `tests.test_tools.Notes` → **Ran 9 tests in 43.849s ... OK**; các test cert hiện có (`Commands.test_what_is_not_proven_is_said_and_can_be_kept`, `Commands.test_main_require_cross_module_indirect_and_vacuous_cert`, `Compiler.test_require_runtime_error_and_legacy_cert_and_fast_trace`, `Regressions.test_cert_with_an_explicit_project`, `Decisions.test_cert_note_contains_build_decisions`) → **Ran 5 tests in 28.916s ... OK**.
- **Giới hạn**: note đặt ngoài project trỏ `..` tới nguồn (output khác thư mục) cần `kaelo cert --root FOLDER` chỉ đúng thư mục tin cậy; mặc định bị từ chối. Biên tin cậy dựa trên sự hiện diện của `kaelo.toml` ở tổ tiên gần nhất, giống `tools/project.py::inside`. Test `Compiler.test_drop_in_extension` (nguồn ở thư mục cha của note) dùng `--root` tương ứng.

#### Sửa hồi quy lộ ra khi chạy full gate sau Finding 1–8 (commit kế tiếp của `ab2ba03`)

- **Full gate lần đầu sau Finding 8** (`ab2ba03`, 1549 cases/238 jobs): 4 job fail, không do Finding 8 trừ `Compiler.test_drop_in_extension`:
  - `MemoryTest.test_edits_1..3` (`want != said` ở `extra`): `sema/types/contracts.py::_ContractDependencies.function_digest` trộn đường semantic cho hàm fresh (`collect_tf_deps`, body thật) với đường `tf.before` cho hàm cache (body đã bị `replace(fn, body=())`), nên digest của `step()` (được default `extra(by = step())` gọi) khác giữa check thường và check dùng memory. Sửa gốc: `function_digest` luôn tính từ AST gốc của symbol (`ns.function_symbols`/`method_symbols.node`) + `plain_ast_deps` thuần cú pháp cho cả hai trường hợp; `plain_ast_deps` thêm `MethodCall` (phụ thuộc bảo thủ mọi method cùng tên để hash độc lập với cache); generic instance không có symbol node vẫn dùng `tf.ast` fallback.
  - `Compiler.test_one_reader_of_types`: `tools/fmt.py::_find_tf` (Finding 1) dùng `split("__")` trực tiếp, vi phạm quy ước chỉ `core/types.py` biết cách tách tên canonical. Thêm `core/types.py::name_parts(name)` và dùng trong `_find_tf`.
  - `Writing.test_one_layout`: `tests/samples/generic_methods.klo` (Finding 3) chưa được format; chạy `kaelo fmt` (chỉ đổi cách xuống dòng của `generic_bump`/`t3`, kết quả test giữ nguyên).
  - `Compiler.test_drop_in_extension`: nguồn `tagged.klo` ở thư mục cha của note (`core/`), trước đây cert đọc được; thêm cờ `kaelo cert --root FOLDER` (CLI `tools/cli.py`, `tools/cert.py`) làm gốc tin cậy tường minh và test gọi `cert ... --root <self.tmp>`; `kaelo build --cert` giữ nguyên hành vi (không từ chối note trỏ ngoài thư mục), chỉ phía đọc `cert` siết mặc định.
- **Kiểm chứng**: 9 test từng fail → **Ran 9 tests in 59.444s ... OK**; nhóm rộng `Writing`, `Memory`, `obligations`, `architecture`, `prove` → **Ran 75 tests in 61.355s ... OK**.
- **Full gate `eec62ad`**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1549 cases in 238 jobs, 0 jobs failed, 238s** (slowest `Guides.test_advanced+4` 50s, `test_random_loops` 40s, `BrokenText.test_names_1+4` 34s, `Loops.test_no_check_is_left+4` 32s, `MemoryTest.test_edits_1+4` 28s, `test_left_to_right` 28s). Toàn bộ Finding 1–8 của báo cáo audit đã xử lý; các khoảng trống dài hạn giữ nguyên trong mục kiểm kê của commit `944761f`.

### Sửa các finding kiểm toán sau `5108e70`

#### P0 — Chứng minh giới hạn MIR không dùng giá trị tham số bị gán sau / gán có điều kiện

- Nguyên nhân gốc: `_Analysis.const_int/origin`, `_const_from_defs/_origin_from_defs`, `_origin_instruction`, `_check_*` coi một lần ghi bất kỳ trong hàm là định nghĩa duy nhất, bỏ qua giá trị vào của tham số và thứ tự/dominance. `a[i]` trước `i = 0` (hoặc `if c { i = 0 }`) bị chứng minh `index=0`; MIR release bỏ bounds check và verifier vẫn chấp nhận certificate.
- Sửa: `mir/bounds_proof.py`: thêm `_Analysis.at_def(lid, label, pos)` (một định nghĩa duy nhất, phải dominate điểm dùng và đứng trước trong cùng block), `const_int_at`/`origin_at` nhận điểm dùng; `_const_from_at`/`_origin_from_at` dùng chung cho verifier và `static_guard_evidence`; mọi site (`_check_const_arith`, `_check_fnref`, `_check_const_slice`, `_check_vec_literal`, `_proof_problem` loop, `length_locals`, `_length_of`, `_vec_literal_length`) truyền đúng (block, pos) và kiểm thứ tự alias; `origin` bỏ qua tham số có ghi; bỏ `_scan_defs/_const_from_defs/_origin_from_defs` cũ.
- Kết quả P0: `reassigned`, `conditional`, `later_sequence`, `arith`, `divi` không còn evidence `proven_sema`; certificate giả bị `certified_site`/`validate_evidence`/`verify_program` từ chối; đối chứng `good` (`i = 0` trước `a[i]`), `div_good` (`x = 2` trước `100 / x`) vẫn được chứng minh.
- Test mới `test_bounds_proof_respects_parameter_values_and_definition_order` (`tests/test_decisions.py`). Kiểm chứng: 13 test bounds/evidence hiện có → **Ran 13 tests in 1.755s OK**; test mới OK; `tests.test_mir tests.test_mir_pilot tests.test_obligations tests.test_stdlib_parity tests.test_prove` → **Ran 91 tests in 77.758s OK**.
- Giới hạn: phân tích bảo thủ — tham số bị gán lại bất kỳ đâu không được coi là hằng trừ khi một lần gán duy nhất dominate điểm dùng; không thêm phân tích reaching-def đầy đủ nhiều nhánh.

#### P1/P2 — Đối số named/đối số thường/generic: thứ tự đánh giá, suy luận kiểu, `mut` và gộp logic sắp đối số

- `sema/forms/arguments.py`: gộp phần đọc positional/named, kiểm trùng/tên lạ/thứ tự vào `_place_arguments(args, names, hidden)` dùng chung cho `_arranged` và `_generic_arguments` (trước đây hai bản lặp gần như toàn bộ logic).
- P1 receiver order: `_ordered_call` trước đây không chốt receiver `Var` trước khi các let đối số (do named arg) chạy; `p.read(a: bump(mut p))` đọc receiver *sau* khi `bump` sửa `p` (22 thay vì 12). Nay receiver `Var` bị `_changed_by(raws, receiver)` thì được bind `let __self = p` trước các let đối số như mọi biểu thức receiver khác.
- P2 mất kiểu: các let đối số trong `_ordered_call` không có kiểu dự kiến → literal/tổng `1 + 1` thành `int` thay vì `i32`, `[2, 3]` thành `[int]` thay vì `[int; 2]`. Nay `_ordered_call(..., expected=entry["param_types"]...)` (method: `[1:]`) truyền kiểu tham số và `_bind(..., typ=...)` ghi `type_ann` cho từng đối số.
- P2 generic + named + `mut`: `_generic_arguments` chỉ unwrap `InOutArg` cho positional, nên `inc(v: 3, x: mut y)` đưa `InOutArg` vào `check_expr` → `E210 'mut' stands only in front of an argument of a call`. Nay unwrap `InOutArg` cho cả NamedArg khi suy luận kiểu; đường `_arranged`/`_ordered_call`/`_check_args_against` vẫn giữ `InOutArg` gốc để kiểm `mut`.
- Test mới trong `tests/test_audit_syntax.py`: `test_named_argument_keeps_receiver_evaluation_order` (AST + MIR = 23*1000+23), `test_named_arguments_keep_parameter_types_and_generic_mut` (`take(x: 1 + 1, a: [2, 3])` = 322; `inc(v: 3, x: mut y) + y` = 4). Kiểm chứng: `tests.test_audit_syntax` → **Ran 13 tests in 0.651s OK**; nhóm rộng MIR/obligations/stdlib/prove → **91 tests OK**.

#### P1 — `contract_hash` theo dõi hàm generic được gọi gián tiếp

- Nguyên nhân: `_ContractDependencies` chỉ đăng ký `ns.function_symbols` (hàm thường); `plain_ast_deps` gọi `ns.resolve_call` thất bại với tên hàm generic (template nằm trong `unit.program.generics.declared`, không ở `functions_by_module`) nên bỏ qua phụ thuộc; đổi thân `h[T]` trong `g() -> h(1)` không đổi hash của `f` có `ensure result == g()`.
- Sửa `sema/types/contracts.py`: đăng ký mọi `Function` template trong `generics.declared` vào `_function_nodes`/`_function_modules` theo canonical `prefix + name`; `_plain_call_deps` và nhánh `Var` fallback sang `_template_deps(module_id, name)` qua `ns.template(...)` để băm `function_digest(template)` (AST template + phụ thuộc cú pháp đệ quy).
- Test mới `test_contract_hash_tracks_generic_function_called_indirectly` trong `tests/test_tools.py::Commands`: giữ nguyên hash khi build lại, đổi `h` từ `1` sang `2` → hash đổi và `kaelo contract --expect` báo E218. Kiểm chứng cùng `test_contract_hash_covers_referenced_entities` → **Ran 2 tests in 4.124s OK**.
- Ghi chú: 8 `except Exception` trong `_ContractDependencies` vẫn giữ để fallback khi namespace/typed thiếu trường; sẽ thu hẹp ở đợt dọn kiến trúc sau.

#### P2 — LSP completion theo đúng phạm vi lồng nhau

- Nguyên nhân: `Server.completion` chọn `Var` cùng tên gần vị trí cursor nhất theo thứ tự văn bản trong cả hàm, không xét block/scope; sau khi ra khỏi `if` có `let item = B`, `item.` ngoài block vẫn gợi ý field của `B` thay vì `A`.
- Sửa `tools/lsp.py`: thêm `_line_offsets`, `_brace_pairs` (bỏ qua comment/string/char) và `_variable_bindings(tf, source)` thu `(active_from, brace_path, scope_end, name, type)` cho `Param`, `LetStmt`, `TupleLetStmt`, `PatternBind`, `ForStmt`, `ParallelForStmt`, `Quantifier`, `LockStmt`; scope_end = min(cặp ngoặc gần nhất, node scope ảo Function/Closure/Match/MatchArm/BlockExpr/If/loop...). `completion` chọn binding có `brace_path` là tiền tố đường ngoặc tại cursor, `active_from <= cursor < scope_end`, sâu nhất/mới nhất; giữ heuristic cũ làm fallback khi không tìm thấy binding.
- Test mới `test_completion_follows_nested_scopes` (`tests/test_lsp.py::Edited`): ngoài block sau inner shadow → `A.x`; trong block inner → `B.y`; block `if` anh em không rò binding → `A.x`. Kiểm chứng: `tests.test_lsp` → **Ran 10 tests in 6.955s OK**.

#### P1 (kiểm toán kiến trúc) — `LoweringSession` khôi phục policy mặc định đúng

- Lỗi: `mir/lower.py::LoweringSession.lower_unverified` gọi 1) mặc định, 2) policy tắt require/ensure, 3) quay lại mặc định (`contract_policy=None`) thì `_effective(..., None)` tính lại đủ clause nhưng không xoá entry cũ trong `lowerer.contract_policy`; `_Lowerer.ensure` vẫn đọc policy tắt → MIR vẫn tắt contract dù đã quay lại mặc định.
- Sửa: khi `entry is None` thì `pop(name)` khỏi `lowerer.contract_policy`; khi `prev_eff != new_eff` thì luôn bỏ kết quả đã lower + `_verified`/`_pending` của `name`, kể cả khi `name` không còn trong `result` (trước đây chỉ discard verified bên trong nhánh `name in result`).
- Test mới `test_lowering_session_contract_policy_restores_default` (`tests/test_mir_pilot.py`): full blocks ≠ tắt blocks, quay lại mặc định blocks == full blocks, policy không còn entry. Kiểm chứng cùng `test_lowering_session_defers_and_discards_rejected_functions` → **Ran 2 tests in 0.408s OK**.

#### P1 (kiểm toán kiến trúc) — Prover dùng chung một `LoweringSession` cho MIR facts

- Lỗi: `tools/proof/contracts.py::Prover.mir_contract_facts` gọi `lower_program(self.typed, [name])` mới cho từng hàm; mỗi lần lower lại toàn bộ chuỗi callee → chi phí bậc hai theo số hàm (chuỗi 8/16/32/64 hàm: 36/136/528/2080 lượt dựng MIR như báo cáo).
- Sửa: Prover giữ `self._mir_session = None`, tạo một `LoweringSession(self.typed)` rồi gọi `session.lower(name)` cho từng hàm; session chỉ lower hàm chưa có và chỉ verify phần mới (`verify_pending`), lỗi `MirError`/`KeyError` vẫn trả facts `None` và rollback pending của session.
- Test mới `test_contract_facts_share_one_mir_lowering_session` (`tests/test_decisions.py`): chuỗi 7 hàm `f0..f6`, đếm `_Builder` được dựng → mỗi hàm đúng 1 lần, đủ 7 hàm. Đo lại trên máy này (cùng script chuỗi hàm có `ensure`): số lượt dựng MIR **8/16/32/64 → 8/16/32/64** (tuyến tính), thời gian đo 5.4/2.7/5.2/10.8 ms (dao động do cache ấm; không so trực tiếp với số 909 ms→37 ms của báo cáo vì khác script/máy).
- **Giới hạn còn lại**: `codegen/mir_pilot.py::try_emit` vẫn dựng callee trong session rồi `discard_pending` khi `_mir_gate` từ chối caller (báo cáo: 436/496 lượt dựng callee bị bỏ khi fallback AST); chưa cache/hoãn các callee này vì cần bảo đảm gate/verifier độc lập — ghi nhận cho đợt tối ưu sau.

#### P1 (kiểm toán kiến trúc) — `tests/local.py` chọn đúng test theo phạm vi ảnh hưởng

- Bổ sung ánh xạ còn sót: `mir/` (gồm `mir/bounds_proof.py`) → `test_mir_pilot`, `test_decisions`; `sema/` (gồm `sema/forms/arguments.py`) → `test_audit_syntax`; `core/decisions.py` (area architecture) → `test_decisions`; thêm area `contracts` cho `sema/types/contracts.py`, `tools/contract.py`, `tools/proof/contracts.py` → các test contract/`replace_fn` trong `test_tools.Writing`/`test_tools.Commands` + `test_obligations`; `tests/test_audit_syntax.py` có đường ánh xạ riêng qua area sema.
- `main`: điều kiện báo lỗi "pick an area..." giờ chỉ khi không có cả area/path lẫn `extra_cases`/`extra_programs`; thay đổi chỉ ở `tests/samples/*.klo` (hoặc `tests/cases/*.txt`, `tests/programs/*.klo`) chạy case tương ứng thay vì thoát mã 2.
- Test mới trong `tests/test_architecture.py::LocalImpact`: `test_changed_sources_select_the_tests_that_cover_them` kiểm 5 file ánh xạ đủ selector; `test_a_changed_sample_runs_its_cases_without_an_area` giả lập `git_changed` trả `tests/samples/generic_methods.klo` → `main(["--changed"])` gọi `run_local([], extra_cases=["generic_methods"])`. Kiểm chứng: `tests.test_architecture` → **Ran 17 tests in 4.644s OK**.

#### Dọn code chết, gộp helper trùng và thu hẹp `except Exception` (đợt rà soát kiến trúc)

- Xoá code chết đã xác nhận không còn tham chiếu (kể cả tests): `interp/library.py::_eval_set`, `_eval_map`, `_lib_eval_with_args`; `mir/lower.py::_Builder._owned_temp`; `codegen/containers.py` import `vec_ll_type` không dùng; `extensions/registry.py::known_attributes`; `mir/aggregates.py::TypeTable.is_scalar/is_text`; `core/ops.py::OpSpec.rule_id`.
- Gộp trùng thật:
  - `sema/forms/arguments.py::_place_arguments` (đã làm ở commit đối số) dùng chung cho `_arranged` và `_generic_arguments`.
  - `tools/fmt.py`: `_one_function` và `_function_node` dùng chung `_parsed_functions`.
  - `interp/library.py`: set/map `new/clear/keys` dùng chung `_lib_table_new/_lib_table_clear/_lib_table_keys` (registry trỏ cùng handler).
  - `mir/bounds_proof.py`: `_const_slice_shape`/`_vec_literal_shape` dùng chung `_index_length_shape`; `_check_vec_literal`/`_check_const_slice` dùng chung `_check_constant_index`.
  - `core/ops.py`: bảng `INT_PLAIN_OPS`, `INT_OVERFLOW_OPS`, `INT_BITWISE_OPS`, `DIV_ZERO_TEXT`, `SHIFT_RANGE_TEXT`, `next_tmp`, `next_label` dùng chung cho `codegen/expressions.py`, `codegen/base.py`, `codegen/mir_pilot.py`.
  - `syntax/display.py::plain_name` dùng `core/types.py::name_parts` thay vì tự `.replace("__", ".", 1)`.
  - `sema/types/contracts.py`: 9 `except Exception` thu hẹp về `ResolutionError`/`(AttributeError, KeyError, TypeError, ValueError)` theo đúng nguồn lỗi của `Namespace`/`constants`/`type_node`.
- Không gộp: `trust_root` (cert_note.py) vs `find_project_toml` (project.py) và `cert._inside` vs `project.py::inside` — khác ngữ nghĩa (leo vô hạn vs tối đa 8 cấp, thông báo lỗi và gốc `--root` riêng); các bản sao oracle interp↔MIR/native giữ nguyên có chủ đích.
- Kiểm chứng: `tests.test_architecture tests.test_stdlib_parity tests.test_mir_pilot tests.test_audit_syntax tests.test_lsp tests.test_tools.Writing` → **Ran 79 tests in 72.983s OK**.
- **Việc lớn còn lại của hợp nhất kiến trúc (chưa làm)**: checker 19 mixin còn phụ thuộc chéo; các hàm lớn `mir/verify.py::verify_function` (779 dòng), `mir/builtins.py::validate_builtin` (729), `execute` (628), `codegen/mir_pilot.py::_emit_instr` (467), `_mir_gate` (363), `mir/interpret.py::_run_function` (346), `mir/lower.py::_Builder` (2.815); chuẩn hoá toàn bộ `validate_builtin` sang spec `core/ops.py`; tránh dựng callee MIR bị bỏ khi pilot fallback AST; chuyển dần production codegen sang MIR. Các mục này cần một đợt riêng có tiêu chí đo (số dòng/hàm, phụ thuộc mixin, tỷ lệ MIR) trước khi sửa.
- **Full gate `a78a628`**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1558 cases in 241 jobs, 0 jobs failed, 275s** (slowest `Guides.test_advanced+4` 60s, `BrokenText.test_names_1+4` 45s, `test_random_loops` 44s, `Loops.test_no_check_is_left+4` 42s, `MemoryTest.test_edits_1+4` 36s, `test_left_to_right` 30s; +9 test so với gate `eec62ad`, máy chậm hơn ~15% nên wall 275s). Toàn bộ 6 lỗi báo cáo kiểm toán, 3 lỗi kiến trúc D/C/E và đợt dọn dead code/trùng/except đã khép; working tree sạch, đã push.

### Hợp nhất kiến trúc giai đoạn 2 (baseline tại `df57802`)

- **Hàm lớn nhất** (AST, dòng): `mir/verify.py::verify_function` 779; `mir/builtins.py::validate_builtin` 729; `mir/builtins.py::execute` 628; `codegen/mir_pilot.py::_emit_instr` 465; `codegen/mir_pilot.py::_mir_gate` 363; `mir/interpret.py::_run_function` 346; `mir/lower.py::_Builder.lower_expr` 338 (cả `_Builder` 2.815 dòng).
- **Checker**: 19 mixin, 361 method; phân tích `self.<method>` trỏ sang mixin khác cho 129 cặp có hướng (32 cặp gọi qua lại), 1.692 tham chiếu chéo; nhiều nhất `ExpressionsMixin` 15, `_CallsMixin` 14, `_MethodMixin`/`_StmtsMixin` 11.
- **MIR pilot lowering trên corpus** (`tests/samples` + `tests/programs`, 98 file, release, `mir_pilot=True`): 552 lần dựng `_Builder`, trong đó **435** hàm bị `discard_pending` (161 sự kiện gate reject/fallback) — phần lớn là callee bị lower rồi bỏ khi gate từ chối caller.
- Chủ trương: mỗi nhóm sửa nhỏ, có test hồi quy + đo lại trước/sau, giữ nguyên verifier độc lập và oracle AST↔MIR↔native; không thêm tầng IR.

#### P1 — Hoãn lower callee của MIR pilot tới khi `_mir_gate` nhận caller

- `mir/lower.py`: `_Lowerer` ghi `dependencies[name]` (callee + drop helper) khi `_register_lowered`; có `eager` (mặc định True giữ nguyên hành vi `lower_program`/`Prover`) và `resolve_dependencies(name)` duyệt đệ quy. `LoweringSession.lower_unverified(..., dependencies=False)` chỉ lower hàm chính (và closure nó tạo); `verify_pending(resolve=True)` mới lower nốt dependency, gom vào pending rồi verify; lỗi resolve rollback mọi hàm mới thêm, giữ pending gốc để `discard_pending` dọn.
- `codegen/mir_pilot.py::try_emit`: `lower_unverified(..., dependencies=False)` → `_mir_gate` → nếu nhận mới `verify_pending(resolve=True)`; bắt `MirUnsupported`/`KeyError` khi resolve để fallback AST đúng như trước (`mir unsupported: ...` / `mir function missing`); `MirVerifyError` vẫn lan như cũ.
- Kết quả đo lại cùng corpus: builders **552 → 278** (-50%), lượt hàm bị discard **435 → 161** (đúng 1 caller bị từ chối mỗi sự kiện, không còn callee bị dựng oan); 98/98 file vẫn build đúng.
- Test mới `test_lowering_session_defers_callees_until_gate_accepts` (`tests/test_mir_pilot.py`): `lower_unverified("caller", dependencies=False)` chỉ dựng `caller`, `dependencies["caller"] == ("helper",)`, discard không để lại helper; `verify_pending(resolve=True)` dựng nốt `helper` và cả hai được đánh dấu verified. `tests.test_mir_pilot` → **Ran 26 tests in 80.954s OK** (trước khi thêm test); 3 test LoweringSession → OK.

#### P1 — Chuẩn hoá đặc tả builtin MIR thành dữ liệu trong `core/ops.py`

- Thêm `BuiltinRule(receiver, args, result, check)` + bảng `BUILTIN_RULES` (96 kind = toàn bộ `mir/builtins.py::SUPPORTED_KINDS`): mô tả kiểu receiver (`vec`, `vec_array`, `seq`, `text`, `map`, `set`, `map_set`, `mutex`, `sized`, `any`, không receiver), pattern đối số (`integer`, `text`, `number`, `elem`, `seq_elem`, `map_key`, `map_value`, `set_key`, `mutex_inner`, `map_or_set_key`, `u8_seq`, type cụ thể) và kết quả (`void`, `vec_elem`, `option_vec_elem`, `seq_elem`, `option_seq_elem`, `map_value`, `option_map_value`, `map_key_vec`, `set_key_vec`, `mutex_inner`, `mutex_of_arg0`, `option_int`, `slice_u8`, `vec_text`, `enum_result_2`, `int`, `text`, type cụ thể).
- `mir/builtins.py::validate_builtin` từ 729 dòng còn hàm điều phối nhỏ: tra `BUILTIN_RULES`, dùng `_Validator` diễn giải pattern; 17 validator tên riêng (`_CUSTOM_CHECKS`: getitem/setitem/iter_item/const_seq/box/box_share/vec_new/clone/sort_by/array_of/array_fill/slice_view/map_new/set_new/atomic_new/atomic/text_new) giữ các kiểm tra phụ thuộc metadata/closure. Thông báo `metadata length` của `array_of` giữ nguyên.
- Test kiến trúc `test_builtin_ops_contract` bổ sung: `set(BUILTIN_RULES) == set(SUPPORTED_KINDS)`, mọi `rule.check` có trong `_CUSTOM_CHECKS`.
- Kiểm chứng: `tests.test_architecture tests.test_mir tests.test_decisions.Decisions.test_array_of_metadata_and_evidence_registry_stay_consistent` → **Ran 37 tests in 15.711s OK**. Kích thước: `mir/builtins.py` 1626→1418 dòng; `core/ops.py` 286→394 dòng (bảng dữ liệu); `validate_builtin` 729→~15 dòng, validator lớn nhất 30 dòng.

#### P2 — Tách `verify_function` và `execute` thành dispatcher + handler theo nhóm

- `mir/verify.py`: `verify_function` 779→16 dòng. Thêm `_Verify` (state `defined`/`writes`/`local`), `_verify_header` (47), `_verify_evidence`, `_verify_blocks`, `_verify_terminator`, `_verify_definitions`, `_verify_definite_assignment` (71), `_reads_of`/`_writes_of`/`_kills_of`, và 25 `_check_<instruction>` (lớn nhất `_check_builtin` 70, `_check_call` 63) tra qua `_HANDLERS[type(instr)]`; body từng handler giữ nguyên mã kiểm tra cũ để không đổi hành vi/thông báo lỗi.
- `mir/builtins.py`: `execute` 628→8 dòng, giữ `_Exec` (recv/rest/rtypes/rtype/targs/callback) + 6 handler `_execute_core` (68), `_execute_vectors` (131), `_execute_sequences` (107), `_execute_maps` (110), `_execute_shared` (74), `_execute_text` (145) và bảng `_EXEC_HANDLERS` phủ đúng 96 `SUPPORTED_KINDS`.
- Kiểm chứng: `tests.test_mir tests.test_stdlib_parity tests.test_mir_pilot` → **Ran 52 tests in 95.407s OK**; `tests.test_mir` riêng sau khi tách verifier → **Ran 19 tests in 2.755s OK**; architecture/ops contract giữ nguyên.

#### P2 — Tách `_run_function` của MIR interpreter

- `mir/interpret.py`: `_run_function` 346→~50 dòng (kiểm depth/arity, tạo `_Run`, vòng block + terminator). `_Run` giữ env/locals/blocks/funcs/budget/capture/depth và các method `read`, `destroy` (đệ quy drop), `drop_local`; instruction tra qua `_RUN_HANDLERS[type(instr)]` với 26 handler `_run_<kind>` (lớn nhất `_run_builtin` ~58 dòng); terminator vẫn trong `_run_function`.
- Kiểm chứng: `tests.test_mir tests.test_same_everywhere` → **Ran 20 tests in 105.944s OK**.

#### P2 — Tách `_mir_gate` và `_emit_instr` của MIR pilot

- `codegen/mir_pilot.py`: `_mir_gate` 363→~55 dòng: `_Gate` giữ typed/evidence/locals và predicate `value_type/memory_type/data_type/p_dest_mismatch`; kiểm tra instruction chia thành `_gate_aggregate`, `_gate_callable`, `_gate_scalar`, `_gate_builtin` tra qua `_GATE_HANDLERS[type(instr)]` (populate lần đầu trong `_mir_gate` để giữ import `mir.ir` lười); terminator/header vẫn trong `_mir_gate`.
- `_emit_instr` 465→~20 dòng dispatcher sang `_emit_aggregates` (89), `_emit_calls` (55), `_emit_values` (108), `_emit_builtin` (212), giữ nguyên body phát IR và `_PilotUnsupported` cũ.
- Kiểm chứng: `tests.test_mir_pilot` → **Ran 27 tests in 50.734s OK** (sau `_emit_instr` split; `_mir_gate` split chạy cùng bộ 27 tests OK trước đó).

#### P2 — Giảm phụ thuộc chéo Checker (đợt đầu) + architecture budget test

- Chuyển 5 helper thuần không dùng state của mixin sang `sema/common.py`: `kept_type` (từ `_AdaptMixin._kept_type`), `is_none_value` (`_AdaptMixin._is_none`), `is_int_lit` (`ExpressionsMixin._is_int_lit`), `held_type` (`_ArgumentMixin._holds`), `pair_key` (`_KeyMixin._pair_key`); cập nhật toàn bộ call site ở `adapt`, `exprs`, `stmts`, `calls`, `closures`, `methods`, `arguments`, `constants`, `instances`, `functions`, `loops`, `keys` và bỏ các method trùng.
- Đo lại bằng cùng script (`self.<method>` trỏ sang mixin khác): mixin 19, method **361→356**, cặp có hướng **129→126**, tham chiếu chéo **1.692→1.670**; số cặp gọi qua lại vẫn 32 (các cạnh còn lại là hợp tác lõi `check_expr`/`_new`/`_replace`/`_bind` giữa các tầng kiểm tra).
- Thêm test kiến trúc `test_checker_mixin_coupling_does_not_grow` (`tests/test_architecture.py`): chặn method >356, cạnh chéo >126, tham chiếu >1.670 và mixin ≠19 để không tái tích tụ.
- Kiểm chứng: `tests.test_audit_syntax tests.test_broken_text tests.test_order tests.test_architecture` → **Ran 40 tests in 69.840s OK** (gồm 18 test architecture với budget mới).

#### P2 — Tách `_Builder.lower_expr` trong MIR lowering

- `mir/lower.py`: `lower_expr` 338→28 dòng (typ + Match/Quantifier/OldExpr/void/require_type + dispatch theo nhóm node); tách `_lower_expr_apply` (MethodCall/EnumInit/StructLit/TupleLit/TupleIndex/Index/Field/Call), `_lower_expr_leaf` (Lit/Var), `_lower_expr_ops` (Unary/Binary/Compare/Cast/BoolOp/Implies), `_lower_expr_control` (IfExpr/BlockExpr); body giữ nguyên từng nhánh. Hàm lớn nhất trong `_Builder` còn lại `_lower_enum_match` ~120 dòng; bản thân `_Builder` vẫn là lớp lớn (còn ~2.8k dòng, 96 method) — ứng viên tách mixin trong đợt sau.
- Kiểm chứng: `tests.test_mir tests.test_mir_pilot` → **Ran 46 tests in 57.872s OK**.

#### Tổng kết đợt hợp nhất kiến trúc giai đoạn 2

| Hạng mục | Trước (`df57802`) | Sau (`46a0910`) |
|---|---:|---:|
| `mir/verify.py::verify_function` | 779 dòng | 16 dòng (25 handler, lớn nhất 70) |
| `mir/builtins.py::validate_builtin` | 729 | 15 (bảng `BUILTIN_RULES` 96 kind + 17 custom) |
| `mir/builtins.py::execute` | 628 | 8 (6 handler, lớn nhất 145) |
| `codegen/mir_pilot.py::_emit_instr` | 465 | 13 (4 handler, lớn nhất 212) |
| `codegen/mir_pilot.py::_mir_gate` | 363 | 44 (4 handler, lớn nhất 175) |
| `mir/interpret.py::_run_function` | 346 | 57 (26 handler) |
| `mir/lower.py::_Builder.lower_expr` | 338 | 27 (4 handler) |
| Checker mixin (method / cạnh chéo / tham chiếu) | 361 / 129 / 1692 | 356 / 126 / 1670 |
| MIR pilot corpus: lần dựng `_Builder` | 552 | 278 |
| MIR pilot corpus: hàm bị discard khi fallback | 435 | 161 |

- **Full gate `46a0910`**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1560 cases in 241 jobs, 0 jobs failed, 285s** (slowest `Guides.test_advanced+4` 67s, `BrokenText.test_names_1+4` 48s, `Loops.test_no_check_is_left+4` 45s, `test_random_loops` 43s, `MemoryTest.test_edits_1+4` 36s, `test_left_to_right` 31s; +2 test mới: deferred callee + checker budget; máy chậm hơn các lần trước ~10–15%).
- **Còn lại cho đợt sau (chưa làm, lý do rủi ro/khối lượng)**: tách lớp `mir/lower.py::_Builder` (~2.8k dòng, 96 method) thành mixin theo trách nhiệm; giảm tiếp cặp gọi qua lại Checker còn 32 (các cạnh lõi `check_expr`/`_new`/`_replace`/`_bind`); tách tiếp `_emit_builtin` 212 / `_gate_builtin` 175; chuyển hoàn toàn `validate_builtin` metadata phức tạp nếu cần; các khoảng trống MIR pilot (Vec sở hữu, closure, loop hoist) vẫn giữ trong kiểm kê `944761f`.

### Sửa các phát hiện audit sau đợt hợp nhất giai đoạn 2 (worktree tạm)

- **CI flaky theo tên thư mục tạm**: `tests/test_tools.py::test_messages_have_the_words_of_the_program` thay `str(self.tmp)` bằng `<dir>` trước khi `assertNotRegex(__\w+…)` (và kiểm tra GPU tương tự) để thư mục tạm kiểu `tmpsclwg__z` không bị bắt nhầm; chạy lại với `TMP=TEMP=.../kaelo__z_test` → OK.
- **Biến context thừa**: dọn alias không dùng theo AST: `mir/verify.py` 95, `mir/interpret.py` 218/286 (đúng số audit), `mir/builtins.py` 39, `codegen/mir_pilot.py` 4; bỏ import thừa `is_int_lit`/`Unary`.
- **Khôi phục hiệu năng MIR interpreter**: trước dọn đo `sum(120000)` 747.5ms / `fib(24)` 1822.3ms (mốc trước tách `f21b85a`: 474–480ms / 1692–1729ms). Sau bỏ alias thừa: 501–520ms / 1486–1548ms; sau inline 8 instruction nóng `Const, Copy, Alias, Move, Binary, Unary, Compare, Cast` vào `_run_function` (bảng `_RUN_HANDLERS` chỉ còn phần lạnh, `_RUN_INLINE` cho test phủ) → **428.4ms / 1444.8ms**, nhanh hơn mốc trước tách ~10–15%.
- **Verifier trùng block**: bỏ block lặp ở `_verify_header` (`if not fn.name`/return type/`locals_by_id`) và `_verify_blocks` (`if not fn.blocks`/`blocks`).
- **Test kiến trúc**: `test_checker_mixin_coupling_does_not_grow` dùng `assertLessEqual(len(classes), 19)`; ngân sách cập nhật sau khi chuyển thêm `is_float_lit`, `is_numeric_lit`, `counts_back` sang `sema/common.py`: method 353, cạnh chéo 124, tham chiếu 1659, cặp qua lại 30. Thêm `test_mir_handler_tables_cover_every_instruction_and_builtin`: `verify._HANDLERS` và `_RUN_HANDLERS|_RUN_INLINE` phủ đủ 26 instruction, `builtins._EXEC_HANDLERS` phủ đủ 96 kind, mọi `BuiltinRule.check` có trong `_CUSTOM_CHECKS`.
- **Tạm dừng tách `_Builder`**: revert thử nghiệm 7 mixin `_Builder` trong worktree theo khuyến nghị audit; tách tiếp `_emit_builtin` thành `_emit_builtin_sort_fill/slice_read/array/index`, `_gate_builtin` thành `_gate_builtin_slice/index`.
- **Kích thước 5 file MIR/codegen** (`verify, builtins, interpret, mir_pilot, lower`): 56fdb26 8.086 → worktree 8.031 dòng (verify 1035→1006, builtins 1474→1462, interpret 694→642, mir_pilot 1738→1776, lower giữ 3145); vẫn cao hơn mốc trước tách 7.555 dòng — ghi nhận nợ boilerplate dispatch cần giảm tiếp.
- **Full gate trong worktree tạm (`5650a4e`)**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1561 cases in 242 jobs, 0 jobs failed, 251s** (slowest `Guides.test_advanced+4` 51s, `test_random_loops` 46s, `BrokenText.test_names_1+4` 33s, `Loops.test_no_check_is_left+4` 32s, `MemoryTest.test_edits_1+4` 30s, `test_left_to_right` 30s; +1 test handler-coverage). Sau khi đạt gate mới merge nhánh vào `main`.

### Chuyển production codegen sang MIR — cột mốc 1 (worktree tạm, nhánh `mir-pilot-milestone1`)

- **Checked integer casts trong MIR pilot** (`a183d6b`): bỏ chặn `checked cast outside pilot` ở `_precheck` và `_gate_scalar` (chỉ còn yêu cầu hai đầu là kiểu nguyên); `_emit_values` phát `trunc`/`sext`/`zext` kèm guard tràn cho cast có dấu↔không dấu (`icmp slt` nguồn < 0) và cast thu hẹp (bit rộng lại khác giá trị gốc). Thêm `test_pilot_checked_integer_casts_match_ast_and_trap`: `f(5)==5`, `f(-1)` dừng mã 101 cùng thông báo `does not fit in usize` ở cả AST lẫn pilot. Cập nhật kỳ vọng fallback của fixture `checked_cast` từ `checked cast outside pilot` sang `call to library function`.
- **Vec sở hữu với phần tử scalar trong MIR pilot** (`d9dae58`): `_mir_gate` chấp nhận local `owned` là `Vec[scalar]` (int/bool), `Move`/`Drop`/`Forget` kiểm tra đúng loại Vec; thêm `_gate_builtin_vec` cho `vec_new` (kể cả `has_capacity`), `vec_push`, `vec_pop`, `vec_clear`, `vec_reserve`, `vec_capacity`, `vec_truncate`, `vec_swap`, `vec_swap_remove`, `vec_clone`/`deep_clone`/`__clone`; `__setitem` trên Vec trả lại header Vec như AST; `_emit_builtin_vec` phát đúng layout `{ptr,i64,i64}` (`%vec.<elem>`), cấp phát/realloc/free qua `kaelort_alloc/realloc/free`, tăng trưởng 0→4 hoặc gấp đôi, `slots_clone` cho clone, `vec_truncate` runtime, kiểm tra biên `pop`/`swap`/`swap_remove`; local Vec được zero khởi tạo, `Alias` chia sẻ slot header, `Move` chuyển header và xóa nguồn, `Drop` giải phóng buffer và zero header (drop vẫn an toàn nếu header rỗng).
- **Guard decision và source site**: `mir/lower.py` mang `site` (node id AST) vào metadata của các builtin Vec và `vec_new`; pilot dùng site cho vị trí trap debug và ghi `record_builtin_guard_decision` cho `vec_swap`/`vec_swap_remove`. `test_decisions.Decisions.test_builtin_bounds_guards_are_recorded_in_both_backends` giờ so khớp cả guard `vec_swap` giữa AST và pilot (`vecswap` chuyển từ fallback sang `mir`).
- **Sửa phụ thuộc closure khi lower hoãn**: khi `t2` gọi `all([127,...], false)` vượt gate nhờ Vec literal, `verify_pending(resolve=True)` mới lộ lỗi: `lower_closure` đăng ký hàm `...__closure_1` vào `result` nhưng không thêm vào `dependencies` của caller, nên closure của callee fallback không được duyệt transitive và verifier báo `Call to unknown callee 'std__order__i64'`. Thêm `self.pending.add(closure_name)` trong `_lower_sort_by` để `resolve_dependencies` duyệt cả closure; test `test_lowering_session_resolves_closure_callees_deferred` và `test_pilot_vec_caller_may_call_fallback_callee` (caller `mir` gọi callee fallback AST cùng kết quả native).
- **Kiểm chứng**: `tests.test_mir_pilot tests.test_decisions tests.test_architecture` 71 test → chỉ lỗi guard `vec_swap` đã sửa; sau bổ sung: `tests.test_mir_pilot` 30+ test OK; `tests.test_mir test_mir_parity test_same_everywhere test_memory test_order` **Ran 36 tests in 103.302s OK**. Probe tay: thư viện release/debug với các hàm Vec (vòng lặp push 10 phần tử, clone/clear/reassign/early return/bool Vec/read-only Vec param) cho kết quả bằng AST và `kaelort_live_bytes() == 0`; trap `pop` rỗng ở debug đúng vị trí `case.klo:4:3` như AST.
- **Đo lại MIR pilot trên corpus** (`tests/samples` + `tests/programs`, 98 file, release): trước `7a87890` user functions 656 / `mir` 61 / fallback 595, file lỗi 0; sau `d9dae58` user functions 656 / **`mir` 84** (+23) / fallback 572, file lỗi 0. Các lý do fallback hàng đầu hiện còn: entry point/synthetic 85, `_lit` Str 38, return String 27, return f64 16, owned String 14, ClosureExpr 11, attributes 11, call return Vec 10, return Result 10, parameter File/Str 19.
- **Còn lại của Vec trong pilot (chưa làm)**: tham số Vec `inout`/trả về Vec/field hoặc phần tử không scalar (`String`, Vec lồng nhau, struct), `vec_resize`, `vec_extend_from_slice`, `vec_reverse`, `vec_sort`/`sort_by`, `vec_try_pop`, các method/collection khác; tương lai thay AST codegen cho từng nhóm sau khi chốt độ phủ và oracle.
- **Full gate trong worktree tạm (`d9dae58` + docs)**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1565 cases in 243 jobs, 0 jobs failed, 278s** (slowest `Guides.test_advanced+4` 58s, `BrokenText.test_names_1+4` 46s, `test_random_loops` 41s, `MemoryTest.test_edits_1+4` 40s, `Loops.test_no_check_is_left+4` 40s, `test_left_to_right` 29s). Sau khi gate xanh mới fast-forward nhánh vào `main` và push.

### Hoàn tất Vec trong MIR pilot (worktree tạm, nhánh `mir-pilot-vec-complete`)

- **ABI Vec đầy đủ hơn**: chấp nhận tham số Vec `inout`, hàm trả về Vec và lời gọi trả Vec (cùng `%vec.<elem>` theo giá trị như AST); `_emit_calls` xóa local owned sau khi truyền vào tham số by-value mode `""` để callee sở hữu đúng một lần. Gate `_precheck`/`_gate_mir`/`_gate_callable` mở cho trả Vec/inout Vec.
- **Các method Vec còn lại**: `vec_resize` (co giãn, phát triển theo cấp phát chính xác, giữ fill đến hết rồi clone/drop đúng chủ sở hữu), `vec_reverse`, `vec_sort` (gọi `@sort_numbers` trên data động), `vec_extend_from_slice` (memmove cho phần tử không sở hữu; vòng clone cho phần tử sở hữu), `vec_try_pop` (Option[int] Some/None không trap). `slice_view`/`__iter_item` mở cho phần tử không scalar; `lib_sort_by` hỗ trợ natural order qua `sort_numbers`, closure so sánh tùy ý (kể cả capture, Slice, phần tử struct) bằng hàm closure pilot + wrapper `i1(ptr ctx, ptr a, ptr b)` đặt trong `result.glue` và buffer capture trên stack.
- **Phần tử không scalar**: mở `_is_vec`/`_is_slice` cho Vec/Slice có phần tử được `_vec_elem_supported` chấp nhận (scalar, `String`, Vec lồng nhau, struct/tuple/enum/… không nằm trong bộ nhớ); thêm `GetField`/`GetTuple` cờ `alias` và meta `alias` cho `__getitem` khi lowering tạo alias nơi (điểm đặt), pilot dùng local `ref` trỏ thẳng vào phần tử trong buffer để `v[0].push(...)`, `v[0].x = ...` sửa đúng chỗ. Drop/clone phần tử dùng glue helper sẵn có (`codegen.glue.glue`) đăng ký vào `result.glue` (`slots_apply`/`slots_clone` cho Vec lồng nhau, `text_copy`/`text_drop` cho String); `vec_push`/`vec_resize`/`__setitem`/Call tiêu thụ local owned bằng cách zero hóa sau khi chuyển, `__setitem` hủy phần tử cũ trước khi ghi đè, `__getitem` đọc phần tử owned sao chép sâu để bản sao độc lập.
- **Sửa lỗi bắt bởi full gate**: generic `keep[T](v: [T]) -> [T]`/`hand[T]` giờ được pilot nhận; thiếu zero hóa arg owned sau `Call` làm heap corruption (`0xC0000374`) khi main AST gọi `hand(v)`. Đã sửa trong `3e45868` và thêm test hồi quy `test_pilot_generic_vec_passthrough_consumes_arguments_once`.
- **Test mới/cập nhật**: `test_pilot_remaining_vec_methods_inout_and_return`, `test_pilot_nested_struct_and_string_vec_elements`, `test_pilot_sort_by_natural_custom_capture_and_struct`, `test_pilot_generic_vec_passthrough_consumes_arguments_once`; cập nhật kỳ vọng cũ `mut_vec`/`make_vec`/`sorted_by` từ fallback sang `mir`, giữ test contrast fallback cho caller Vec gọi callee fallback (`sorter` dùng literal chuỗi). `tests.test_mir_pilot test_decisions test_architecture` → **Ran 76 tests in 70.872s OK**; `test_mir test_mir_parity test_same_everywhere test_memory test_order` → **Ran 36 tests in 107.584s OK**. Probe thư viện release/debug trên các hàm Vec lồng nhau/struct/tuple/String (clone, resize co giãn, extend, swap_remove, clear, reassign) đều cho kết quả bằng AST và `kaelort_live_bytes() == 0`.
- **Đo phủ corpus** (`tests/samples` + `tests/programs`, 98 file, release): user functions 656 / `mir` **108** / fallback 548, file lỗi 0 (trước đợt này 84 mir; so với baseline 7a87890 là 61). Hạng mục fallback lớn còn lại đều là String/f64/Result/File/attributes/Defer/Closure thường và generic library.
- **Giới hạn còn lại**: hàm tạo/đọc chuỗi trực tiếp vẫn fallback (`local _lit type Str`, return String, owned String); `try_pop` với Option mang Vec/owned local fallback; sort_by có capture mutable (box) hoặc closure gọi library fallback; phần tử `Vec`/`Slice` cố định (`Vec[Array]`, `Vec[Slice]`) chưa mở; owned struct/String đứng riêng ngoài Vec vẫn ngoài pilot.
- **Full gate trong worktree tạm (`3e45868` + docs)**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1569 cases in 244 jobs, 0 jobs failed, 243s** (slowest `Guides.test_advanced+4` 49s, `test_random_loops` 39s, `BrokenText.test_names_1+4` 35s, `Loops.test_no_check_is_left+4` 33s, `MemoryTest.test_edits_1+4` 29s). Sau gate xanh mới fast-forward nhánh vào `main` và push.

### Xử lý các giới hạn còn lại của MIR pilot (worktree tạm, nhánh `mir-pilot-limits`)

- **Option mang Vec/owned và giá trị owned inline** (`5e3d008`): `_vec_elem_supported`/`_Gate.value_type`/`_is_memory` mở cho enum/struct/tuple/Vec/String owned inline và cả kiểu bộ nhớ chứa array; `Move`/`Copy`/`Drop`/`Forget`/`__clone` tổng quát dùng glue (`@__kaelo_clone_*`, `@__kaelo_drop_*`); `vec_try_pop` với `Option[Vec]` chạy trọn Some/None, copy `Option` qua clone glue. Mở rộng cho owned struct/enum/array trả về, tham số, local và field.
- **sort_by capture mutable dạng box**: closure nhận capture `inout` nhận con trỏ box qua buffer context trên stack; MIR lowering đánh dấu truy cập `__getitem` nội bộ bằng meta `internal` (cho cả `_lower_expr_leaf`, `_place`/`_index_meta` và `_lower_sort_by`) để gate/emitter bỏ yêu cầu `check_site` nhưng vẫn kiểm biên runtime; context layout hỗ trợ cả capture giá trị lẫn con trỏ inout; box `_cap_box` được tạo `owned=True` và `Drop` sau khi đọc lại, sửa rò 64 byte/ca (probe `kaelort_live_bytes()==0`).
- **Vec[Array]**: `_vec_elem_supported` chấp nhận array/struct bộ nhớ và phần tử slice; `Vec[Slice]` bị sema từ chối sẵn (`cannot store borrowed data`) nên không có ca hợp lệ; `Vec[Array[int,3]]` chạy push/pop/setitem/swap_remove/reverse/sort_by/clear với cùng kết quả AST.
- **String/Str cơ bản**: `Str`/`String` là handle i64 trong pilot; `Const` text dùng literal pool (`text_constant`, `text_copy` cho String owned); thêm `TextLength`, `TextEqual`, `TextConvert`; gate/emitter cho `lib_new`, `lib_from_str`, `lib_str_clone`, `lib_as_str`, `lib_as_bytes`, `lib_push_str/i64/u64/byte/word`, `lib_word_at`, `lib_str_contains/starts_with/ends_with`, `lib_cmp`, `lib_eq`, `lib_trim`, `lib_cut` (scratch `[3 x i64]` theo từng lệnh), `lib_split` (Vec[String]), `lib_text_i64/u64`, `lib_print_str/println_str/eprintln`; hỗ trợ f-string số nguyên, `trim/cut/split/as_bytes`, duyệt `Vec[String]` và `Slice[u8]`.
- **Sửa ownership bắt bởi full gate** (`3a582a4`, `38e13e4`): `MakeStruct`/`MakeEnum`/`MakeTuple` tiêu thụ field owned (zero hóa local nguồn sau khi chép để Drop sau đó không giải phóng lần hai — sửa `Account.add`, nhiều ca `ends_*`); chặn clone phần tử không clone được bằng `can_clone` cho `__getitem`/`vec_resize`/`vec_extend_from_slice` (fallback AST thay vì crash `cannot be copied`); gán đè tham số owned `inout` trong `mir/lower.py` chuyển giá trị cũ sang temp owned rồi Drop trước khi ghi mới (sửa `Holder.drop` tự thay thế, `ends_replaced_itself`); `_vec_elem_supported` có tập `seen` chống đệ quy kiểu tự tham chiếu (`Node?` trong `SYNTAX.klo`).
- **Test mới**: `test_pilot_option_of_owned_vec_copy_and_try_pop`, `test_pilot_sort_by_mutable_capture_box`, `test_pilot_vec_of_fixed_arrays`, `test_pilot_text_values_methods_and_formatting`, `test_pilot_owned_struct_fields_consume_and_custom_drop_replaces` trong `tests/test_mir_pilot.py`; cập nhật `test_pilot_composites` (`str` giờ `mir`) và fallback-callee contrast dùng local f64. Probe thư viện release/debug cho Option[Vec], capture box, text methods, Vec[Array] cho kết quả bằng AST và `kaelort_live_bytes()==0`.
- **Đo phủ corpus** (`tests/samples` + `tests/programs`, 98 file, release): user functions 656 / `mir` **281** / fallback 375, file lỗi 0 (trước đợt này 108; baseline 7a87890 là 61). Lý do fallback hàng đầu còn lại: entry/synthetic 85, call to library 53, `ReleaseVariant` 21, return f64 16, local f64 12, attributes 11, parameter self File/Bank/Node..., Defer 6, Vec[f64], HashMap/Set, generic library.
- **Giới hạn còn lại (ngoài phạm vi đợt này)**: số thực f64/f32 và `lib_text_f64/f32`/`text_fixed`; `lib_str_find/find_last`, `lib_str_parse_i64/f64`, `lib_utf8`; `ReleaseVariant`/enum match có drop; HashMap/Set/Map/Mutex/Atomic/Channel/Arena/File/IO; Defer; closure thường; kiểu tự tham chiếu; generic library functions; repeat/array copy nâng cao.
- **Full gate trong worktree tạm (`38e13e4` + docs)**: `Remove-Item Env:\PYTHONPATH -ErrorAction SilentlyContinue; & $py -B tests/run_tests.py -j 4` → **1574 cases in 245 jobs, 0 jobs failed, 459s** (slowest `Guides.test_advanced+4` 97s, `BrokenText.test_names_1+4` 87s, `Loops.test_no_check_is_left+4` 70s, `test_random_loops` 60s, `MemoryTest.test_edits_1+4` 42s, `test_left_to_right` 42s). Sau gate xanh mới merge vào `main` và push.
### Verifier MIR — quyền sở hữu qua cạnh CFG

- Trên `c3acfc4`, trạng thái truyền giữa các block chỉ cộng biến đã ghi. Giá trị bị move, drop, forget hoặc truyền theo giá trị ở một nhánh vẫn có thể được đọc sau điểm nhập nhánh. Verifier giờ giao các tập local còn giá trị ở các đường đi đến và xét lại block khi tập này thu hẹp, kể cả cạnh quay về entry. Dùng chung `_writes_of` để đếm số lần ghi và xét biến đã khởi tạo.
- Hồi quy `test_ownership_transfers_reach_successors_and_loop_headers` kiểm tra nhánh, vòng lặp, đích move và gán lại. Test kiến trúc lấy danh sách instruction từ `ir.Instruction`, kiểm tra builtin đăng ký trùng và đo các lớp thực sự tham gia Checker. Test CLI cố định tình huống tên thư mục chứa `__tmp_i64`.
- Đối chiếu cục bộ với `c3acfc4`: 670 ca AST/MIR khớp, 41 ca ngoài phạm vi. LLVM IR debug/release của bảng 454 hàm khớp sau khi chuẩn hóa đường dẫn, sử dụng khai báo runtime lưu sẵn. Máy kiểm tra thiếu Clang nên việc chạy native thuộc CI. Phạm vi bảo đảm ở đây là MIR.

### Thực thi Đợt 0 + Đợt 1 audit Rattle (worktree tạm, nhánh `audit-01-proof-report`)

#### Đợt 0 — Rà và tích hợp PR #3 (`fix/mir-ownership-cfg`)

- Đã đối chiếu `origin/fix/mir-ownership-cfg` (`3e7dffb`, hai commit trên nền `c3acfc4`) với `main` hiện tại `9daaa2b`: PR sửa `mir/verify.py` để giao trạng thái quyền sở hữu qua cạnh CFG (worklist theo tập local còn giá trị, kể cả cạnh quay về), test hồi quy `test_ownership_transfers_reach_successors_and_loop_headers`, test kiến trúc lấy instruction từ `ir.Instruction`, và sửa test CLI cố định tên thư mục tạm chứa `__tmp_i64` bằng cách resolve như CLI. Không có xung đột mã với bốn commit MIR pilot sau `c3acfc4`; chỉ `docs/ARCHITECTURE_PROGRESS.md` cần nối đoạn mới sau mục hiện có.
- Cherry-pick nguyên hai commit lên nhánh tạm: `9a2f7a2` (quyền sở hữu qua CFG + test + docs) và `1b4099d` (đường dẫn thư mục tạm trong test CLI). Không viết bản sửa quyền sở hữu thứ hai. Các ca liên quan đã chạy xanh: `test_mir`, `test_architecture` và `test_require_runtime_error_and_legacy_cert_and_fast_trace` (gồm test CLI tên thư mục tạm) qua runner không đặt `PYTHONPATH`.

#### Đợt 1 — Lỗi A/B: mất proof và lý do prover khi chuyển sang báo cáo build

- **Tái hiện trước khi sửa** (probe trên `9daaa2b`): thay thân `id` thành `x + 1` làm `plan_proven` đổi nhưng báo cáo release mặc định vẫn ghi `proof=not_evaluated` ở cả trước/sau và `compare_reports` trả `proof_source_changed`; với `--keep-ensure` trả `enabled_by_configuration`; chỉ `--keep-contracts` trả `proof_lost` đúng. Với ensure của hàm thân `panic("oops")` hoặc require mâu thuẫn không có caller, `--keep-contracts` vẫn báo `reason=proven_at_all_callers`, `proof=proven` và so sánh tự coi là `unchanged`.
- **Truyền lý do gốc qua `ContractPlan`**: `tools/compile.py::plan_contracts` lưu cho mỗi ensure `(proven, proof_reason, content_proof)` cùng cờ build, trong đó `proof_reason` là lý do gốc của prover (`proven`, `not_proven`, `vacuous_require`, `unreachable_return`, `fuel_exhausted`, `unsupported`, ...) qua `raw_proof_reason`; tiêu chí proof có nội dung dùng chung `has_content_proof` (`proven=True` và lý do đúng `proven`). Lý do chính sách build được tách riêng: `debug_profile`, `kept_ensure`, `proven_postcondition`, `unproven_postcondition`, `release_profile_default`; ensure không còn dùng `proven_at_all_callers` (chỉ require mới có “mọi nơi gọi”).
- **DecisionLog/compare_reports**: thêm `proof_reason` và trạng thái proof `vacuous` (proven nhưng rỗng nghĩa: luôn panic hoặc require mâu thuẫn) bên cạnh `proven`/`unproven`/`sema_only`/`not_evaluated`. `codegen/base.py::_note_ensure_decisions` lấy proof state/lý do từ evidence của `ContractPlan`, không suy từ việc có phát lệnh hay không; chỉ ghi `not_evaluated` khi kế hoạch thật sự chưa đánh giá (debug bỏ qua `plan_contracts`). `compare_reports` so riêng backend, evidence (gồm `proof_reason`, `plan_proven`, `plan_content_proof`), và policy; báo cáo cũ thiếu `proof_reason` trả `proof_data_missing` (không tính unchanged, không suy proof mới); proof rỗng giữ nguyên nhân và không bị coi là proof có nội dung; vacuous khác nguyên nhân ra `proof_source_changed`; mất proof thật do sửa nguồn ra `proof_lost` ở cả ba chính sách (và `proof_gained` chiều ngược); cùng nguồn đổi flag chỉ đổi policy (không che proof change), đổi cả flag và nguồn vẫn ra `proof_lost`/`proof_gained` với causes `policy` + `evidence`.
- **Tiêu chí dùng chung và chứng chỉ cũ**: `tools/obligations.py::_proven` dùng `has_content_proof` để proof rỗng không được tính là proof có nội dung. `tools/cert.py` thêm chuẩn hoá khi đọc chứng chỉ cũ: ngoài việc bỏ `reason` thiếu trên `functions.ensure` như trước, `check_decisions` cũ thiếu `proof_reason` ở ensure được so theo phần ổn định (giữ outcome/id/text/evidence cũ), không che thay đổi thật; `tests/test_tools.py` bổ sung ca chứng chỉ cũ thiếu `proof_reason` vẫn xác minh được.
- **Test A/B** (`tests/test_decisions.py`): cập nhật kỳ vọng cũ `proven_at_all_callers` → `proven_postcondition`; thêm `test_ensure_proof_loss_is_reported_through_all_build_policies` (release, `--keep-ensure`, `--keep-contracts`; hai chiều; cùng nguồn đổi flag; đổi cả flag và nguồn) và `test_ensure_proof_reasons_survive_build_reports_and_comparison` (không caller, require mâu thuẫn `vacuous_require`, luôn panic `unreachable_return`, hết ngân sách `fuel_exhausted` với `STEPS=5`, tính năng chưa hỗ trợ `unsupported`, vacuous khác nguyên nhân hai chiều, báo cáo cũ thiếu `proof_reason` cả với báo cáo mới và hai báo cáo cũ). `tests/test_decisions.py` 25 test OK; `test_obligations`, `test_architecture`, `test_mir` 48 test OK; test chứng chỉ cũ OK.
- **Chứng minh LLVM IR không đổi**: so từng byte LLVM IR sinh bởi `9daaa2b` và nhánh cuối trên 29 file nguồn (23 `tests/samples/*.klo` + 6 ca tự tạo gồm ensure chứng minh được/đổi thân/panic, require mâu thuẫn, defer chưa hỗ trợ, vòng lặp bounds) × 5 bộ cờ (mặc định, `--keep-ensure`, `--keep-contracts`, `--debug`, `--fast`) = **145/145 build giống hệt**, với `PYTHONHASHSEED=0` để loại bỏ tính không xác định sẵn có giữa các tiến trình của thứ tự global trong IR. Không có thay đổi codegen/MIR lowering trong Đợt 1.
- **Giới hạn/ghi chú**: chỉ làm Đợt 0 + Đợt 1; không đổi cú pháp, prover, runtime hay chính sách tối ưu; các mục C (phân tích khả năng dừng lỗi) và Đợt 2–5 ngoài phạm vi. Báo cáo cũ thiếu lý do được báo thiếu dữ kiện thay vì đoán; chứng chỉ cũ thiếu `proof_reason` vẫn đọc được nhưng không tạo proof mới.
- **Full gate trong worktree tạm (nhánh `audit-01-proof-report`)**: `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1577 cases in 246 jobs, 0 jobs failed, 417s** (slowest `Guides.test_advanced+4` 88s, `test_random_loops` 79s, `BrokenText.test_names_1+4` 66s, `Loops.test_no_check_is_left+4` 61s, `test_left_to_right` 51s, `MemoryTest.test_edits_1+4` 50s). Sau gate xanh mới fast-forward nhánh vào `main`, push `origin/main` và dọn worktree/nhánh tạm.

### Đợt 2 — Tín hiệu chẩn đoán dừng lỗi độc lập với `ensure` (worktree tạm, nhánh `audit-02-error-stops`)

- **Lệnh riêng `kaelo safety FILE [--json] [--fn NAME]`** (`tools/safety.py`, `tools/cli.py`): phân tích từng hàm do file khai báo xem có thể dừng lỗi hay không, không suy từ kết quả `ensure` và không đưa kết quả vào `check`/`diagnose`/`--strict`. Kết quả mỗi hàm có `status` một trong ba giá trị: `counterexample` (có đầu vào cụ thể chạy tới lỗi), `safe` (đã đi hết các đường thuộc phạm vi hỗ trợ, không thấy lỗi) và `unknown` (chưa kết luận). JSON có `analysis: "error_stops_v1"`, `ok: true`; lệnh luôn trả mã 0 vì đây mới là tín hiệu chẩn đoán, chưa phải thuộc tính được compiler bảo toàn. Chưa thêm cú pháp `@no_panic`/`@total` hay chế độ bảo toàn nào.
- **Phạm vi lỗi được mô hình hoá**: `panic`, tràn số nguyên (`+ - *` và đổi dấu/`abs`), chia hoặc `%` cho 0, chia tràn `min / -1`, dịch bit ngoài khoảng, ép kiểu checked (chuyển đổi ngầm `i64`/`isize`/`usize`), chỉ số mảng/chuỗi và ghi `v[i] = ...`, cắt slice. Mỗi lỗi có `kind`, `line`, `problem`, `arguments`, `args_text`, `witness`, `runtime`; ứng viên từ solver được xác nhận lại bằng interpreter (`_Machine`) trước khi ghi `counterexample`, nên phản ví dụ là đầu vào thật sự gây dừng lỗi.
- **Cách làm**: `tools/proof/engine.py` thêm hook no-op `safety_guard`/`safety_may_stop` và tham số `kind` ở các điểm `goes_on`/`may_stop`/`fits` (gồm cả ghi chỉ số trong `assign`); `tools/safety.py::_SafetyWalk` kế thừa `_Walk`, tận dụng trạng thái ký hiệu và bộ giải tuyến tính sẵn có nhưng chạy ở chế độ chẩn đoán riêng. `require` được giả định đúng để loại bỏ đường lỗi; `helper` theo thân hàm ngắn để lan phản ví dụ qua lời gọi nội bộ; khi solver không tìm được mẫu, thử thêm các giá trị biên đơn giản cho tham số nguyên/bool và vẫn xác nhận bằng interpreter. Không có thông tin callee, builtin chưa mô hình, `extern`/FFI, `@gpu`/`parallel for`, `defer`, closure, `unsafe`, vòng lặp không phân tích được hoặc hết ngân sách đều cho `unknown`, không bao giờ bị báo `safe`.
- **Tái hiện Đợt 2**: `fn f(x:int)->int ensure result == x { if x == 0 { panic("zero") } else { x } }` vẫn chứng minh `ensure` nhưng `kaelo safety` báo `counterexample` `panic` với `x=0`; `fn inc(x:int)->int ensure result > x { x + 1 }` báo `overflow` với `x=9223372036854775807`. Các ca `require x < 9223372036854775807`, `require x > 0`, `require b != 0`, `require n >= 0`/`n < 64`, `require i >= 0`/`i < v.len` cho `safe`; ca `defer`, `print` builtin, `@gpu`, `extern "C"` cho `unknown`.
- **Test** (`tests/test_safety.py`): 6 test phủ panic tại 0 + ensure độc lập, tràn tại int lớn nhất, require đủ mạnh cho mọi nhóm lỗi, counterexample cho chia 0/dịch/checked cast/bounds đọc-ghi, trạng thái `unknown` cho defer/builtin/GPU/FFI, và CLI `safety --json`/human. Không thay đổi kỳ vọng test cũ; giữ tương thích `--strict` và memory cache của `check` vì không nhét phân tích mới vào đường check/ghi chú.
- **Kiểm chứng**: `test_safety` 6 test OK; `test_prove` 35 test qua runner 15s; `test_architecture` 19 test OK sau khi thêm `safety.py` vào bản đồ `ARCHITECTURE.md`; **LLVM IR** của `bebcb30` và nhánh cuối giống từng byte trên 42 file nguồn × 5 bộ cờ = **210/210 build**. Full gate trong worktree tạm: `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1583 cases in 248 jobs, 0 jobs failed, 277s** (slowest `Guides.test_advanced+4` 61s, `test_random_loops` 47s, `BrokenText.test_names_1+4` 42s, `Loops.test_no_check_is_left+4` 40s, `MemoryTest.test_edits_1+4` 38s, `test_left_to_right` 29s).

### Đợt 3 — Chuẩn hoá ngữ nghĩa và kiểm chứng MIR theo nhóm lệnh (worktree tạm, nhánh `audit-03-mir-semantics`)

- **Đặc tả ngữ nghĩa**: thêm [docs/MIR_SEMANTICS.md](MIR_SEMANTICS.md) (link từ `ARCHITECTURE.md`) mô tả cho từng nhóm `Move`, `Copy/Alias` + extractor, `Drop/Forget/ReleaseVariant`, `Call/Invoke`, đọc/ghi mảng (`__getitem`/`__setitem`), số nguyên/so sánh/cast/numeric method: điều kiện đầu vào verifier kiểm, đọc/ghi/tiêu thụ, trạng thái sau, trap runtime, test và phần giả định. Tách rõ “verified on every verify_program” / “verified by interpreter và test” / “assumed, not proved by MIR verifier”.
- **Khoá chặt kiểm chứng gốc** (`mir/verify.py`): `Copy` kiểu owned không được có cả hai đầu owned (không double ownership); `Move` tự trỏ về cùng local bị từ chối; `Forget` yêu cầu đúng local owned kiểu owned; `GetField`/`GetTuple` với `alias=True` không được ghi vào local owned; `Call`/`Invoke` trả kiểu owned bắt buộc destination owned; `Call.inout` bắt buộc target và argument local không trùng nhau; mutating builtin theo `OpSpec.mutates_receiver` chỉ được nhận receiver mutable/temp/slice view sau khi lần theo `Alias`; `Builtin __getitem`/`__setitem` trên sequence phải có đúng một provenance `check_site` (có trong `check_evidence` và được `bounds_proof` kiểm độc lập) hoặc `internal=True`, cấm cả hai/thiếu/sai kiểu, cấm metadata trùng key, và kiểm kiểu `alias`; map dùng rule riêng (`lib_insert`/`map_slot`).
- **Gộp suy luận dùng chung, tránh lặp**: thêm `mir/ir.py::param_modes_of` làm một nguồn cho mode tham số hiệu lực (dùng bởi verifier, definite-assignment kills và interpreter thay ba bản fallback trùng nhau); `_scan_writes` gom một lượt duy nhất cả số lần ghi lẫn nguồn `Alias` cho `_verify_definitions`/kiểm receiver; cache local map của callee trong verifier. Quy tắc số học vẫn dùng chung `mir/scalars.py`; bộ kiểm chứng chứng chỉ `bounds_proof.py` được giữ độc lập có chủ ý (không gọi lại kết luận của bên tạo proof) theo yêu cầu “bộ kiểm chứng có thể tự bác bỏ bằng chứng sai”.
- **Test** (`tests/test_mir_semantics.py`, 6 test): ma trận biên cho cộng/trừ/nhân/wrap/chia/lấy dư/dịch/đổi dấu/cast (gồm `min`, `max`, `max+1`, `min / -1`, bit width, wrap 300→44/-1→255), forged `const_arith_safe` bị bác; đọc/ghi mảng trong biên, rỗng, âm, vượt biên, map, provenance thiếu/cả hai/sai kiểu; Move/Copy/Alias/extractor, drop sau move là no-op, destructor chạy và panic, đọc sau drop/move bị bắt; Call/Invoke inout, owned arg bị tiêu thụ, read không tiêu thụ, owned return cần dest owned, inout trùng target/arg, mode fallback không `param_modes` vẫn tiêu thụ; trap runtime còn nguyên. Cập nhật fixture thủ công trong `tests/test_mir.py` thêm `internal=True` cho `__getitem` hợp lệ theo hợp đồng provenance mới.
- **Kiểm chứng**: `test_mir` 20 test + `test_mir_semantics` 6 test OK; `test_mir_parity` 3 test OK (14s, gồm native debug/release); `test_architecture` 19 test OK. Full gate trong worktree tạm: `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1589 cases in 250 jobs, 0 jobs failed, 324s** (slowest `Guides.test_advanced+4` 67s, `test_random_loops` 57s, `BrokenText.test_names_1+4` 52s, `Loops.test_no_check_is_left+4` 47s, `test_left_to_right` 36s, `MemoryTest.test_edits_1+4` 35s).
- **Giới hạn/giả định**: verifier không chứng minh phần “assumed” trong `MIR_SEMANTICS.md` (alias liveness qua block join, phần cũ của destination trong `Move`, drop phần tử cũ trước `__setitem` owned, variant động của `ReleaseVariant`, tính đúng của lowering/sema và LLVM backend); đây là đặc tả + kiểm chứng theo nhóm lệnh, không thêm IR/codegen mới và không gộp bộ kiểm chứng độc lập vào bên tạo proof.
- **Giới hạn**: chỉ là tín hiệu chẩn đoán ban đầu; chưa chứng minh kết thúc (vòng lặp/đệ quy vẫn tách thành việc riêng), chưa mô hình hóa số thực/closure/builtin thư viện/FFI/GPU; `safe` chỉ có nghĩa trong phạm vi các đường đã đi hết và được hỗ trợ; chưa có chế độ compiler bảo toàn tính chất này.

### Đợt 4 — Mở rộng MIR theo dữ liệu đo: ReleaseVariant, số thực và numeric method (worktree tạm, nhánh `audit-04-mir-data`)

- **Đo lại trước khi làm** (`bench/pilot_audit.py` trên 98 file `tests/samples` + `tests/programs`, 0 file lỗi): user functions 656 / `mir` 281 / fallback 375; tombstone phổ biến sau các đợt Str/String sở hữu trước đó: entry/synthetic 85, call to library 53, `ReleaseVariant` 21, nhóm số thực (trả về/local/Vec/Option/Result/tham số f64/f32) khoảng 50, attributes 11, nhiều `self` kiểu struct/enum chứa map/owned. Chọn nhóm theo số liệu: `ReleaseVariant` (21) rồi `f64`/`f32` + numeric method (`Intrinsic`, khoảng 52) — không thêm nhóm mới ngoài dữ liệu.
- **MIR pilot cho `ReleaseVariant`**: thêm vào gate `_gate_aggregate` (kiểm enum/variant/keep/local owned), dispatcher và `_emit_aggregates`: duyệt payload slots bằng `flat_slot_len`, gọi drop glue (`_elem_drop_at`) cho từng field owned không nằm trong `keep`, rồi zero hóa local; đúng semantics đã đặc tả ở Đợt 3. Tăng 281 → 302 hàm user đi MIR (+21).
- **MIR pilot cho `f64`/`f32` và numeric method**: mở type predicates (`_is_float`, `_is_numeric`, `_is_scalar`) cho literal/arithmetic/compare/cast/Intrinsic/slice/Vec/Option/struct/enum; emit `fadd/fsub/fmul/fdiv`, `fneg`, `fcmp` (dùng chung bảng `FLOAT_CMP`), cast int↔float/float↔float/float→int có trap range đúng AST, literal bit-pattern qua `double_literal`/`float_literal`, debug type `DW_ATE_float`, và `Intrinsic` qua `codegen.numbers.lower_number`; mở `vec_sort`/sort_by natural cho `f64`/`f32` (`sort_numbers_kind` đã hỗ trợ sẵn). Tăng 302 → 354 hàm user đi MIR (+52), 0 file lỗi; tỷ lệ tổng 281/1332 (21.1%) → 354/1332 (26.6%); user 42.8% → 54.0%.
- **Gộp cơ chế dùng chung, tránh lặp suy luận**: chuyển `FLOAT_CMP`, `INT_CMP_SIGNED`, `INT_CMP_UNSIGNED` về `codegen/numbers.py` để AST codegen và MIR pilot dùng một bảng thay vì hai bản; pilot dùng lại `codegen.numbers.lower_number` cho `Intrinsic` (không viết lại bảng numeric method) và adapter `ll_type`/`emit_binary` tái dùng `_emit_binary_value` chung cho cả `Binary` lẫn `lower_number` (abs số nguyên); khai báo thêm intrinsic còn thiếu (`umin`, `ctpop/cttz/ctlz` cho i32) trong `codegen/module.py` để AST và pilot cùng có đủ symbol. Các kiểm tra type/gate và emitter vẫn dùng cùng các predicate `_is_plain/_is_data/_is_value/_vec_elem_supported` (gate từ chối trước khi emit, không có đường đã nhận rồi bỏ dở).
- **Test**: thêm `tests/test_mir_pilot.py::test_pilot_float_scalars_casts_methods_and_collections_match_ast` (float arithmetic/compare/casts methods `max/min/abs/sqrt/popcnt/clz/ctz`, `[float]`, `float?`, native debug/release so AST), `test_pilot_float_cast_traps_match_ast` (tràn float→int, NaN→u64 trap khớp AST), `test_pilot_owned_enum_match_releases_unkept_fields` (enum owned + drop field khi bỏ/giữ binding, so AST native); cập nhật fixture fallback callee `test_pilot_vec_caller_may_call_fallback_callee` từ float (nay đã hỗ trợ) sang `defer` để giữ mục đích contrast. `test_mir_pilot` 42 case OK; `test_mir_parity` 3 test OK (20s, gồm native debug/release); `test_mir_semantics` 6 test OK; `test_architecture` 19 test OK.
- **Đo hiệu năng/RAM/branch AST** (`bench/phase11_bench.py --repeats 3 --corpus --corpus-repeats 1`, cùng CPU/cờ/corpus, so `d69c51a` và nhánh cuối): check cold 232.0→254.7ms, check warm 18.8→23.8ms, check peak 5.53MB không đổi, process RSS 93.89→94.12MB; corpus pilot IR 3674→3944ms, AST IR 2740→2819ms (một lượt đo, nhiễu; chưa có kết luận nhanh hơn — số hàm MIR tăng làm chi phí lowering/verify nhiều hơn); pilot IR chars corpus 11.26M→11.57M; native release compile 401.8→423.2ms (pilot) / 444.1→458.8ms (AST), run 13.7→15.6ms / 12.4→13.4ms (một mẫu benchmark nhỏ, không đại diện). Các số này ghi nhận trung thực, không dùng để tuyên bố tăng tốc.
- **Full gate trong worktree tạm**: `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1592 cases in 251 jobs, 0 jobs failed, 436s** (slowest `test_random_loops` 85s, `Guides.test_advanced+4` 82s, `BrokenText.test_names_1+4` 63s, `Loops.test_no_check_is_left+4` 55s, `test_left_to_right` 53s, `MemoryTest.test_edits_1+4` 48s).
- **Giới hạn còn lại**: entry point/synthetic 85 (chủ yếu `main` 75), call to library 63, attributes 11, nhiều `self` kiểu struct/enum chứa map/owned và các nhóm HashMap/Set/Map, Defer/BlockExpr, i128 cast, `lib_push_f64/f32` formatting; không thay đổi cú pháp/sema/runtime/optimizer; float path chỉ trong phạm vi pilot hiện có (không thêm kiểu, không đổi ABI).

### Tối ưu compile-time MIR pilot và giảm nợ cấu trúc (worktree tạm, nhánh `audit-05-mir-perf`)

- **Baseline**: `67ac0f2` (`main = origin/main`), corpus `tests/samples/*.klo` + `tests/programs/*.klo` 98 file, 1332 functions (user 656 / library 676), coverage `354/656` user = `354/1332` tổng, 978 fallback, 0 file lỗi.
- **Nút thắt và thay đổi gốc**:
  - `mir/lower.py`: `LoweringSession` cũ tạo `set(result)`, `dict(result)` và quét toàn bộ bảng hàm đã hạ trong mỗi `lower_unverified`/`verify_pending` (chi phí bậc hai theo số hàm/module). Thêm `_Lowerer.added_log` ghi hàm mới, `_pending` dạng dict có thứ tự, `_rollback_added(marker)` và chỉ xử lý phần thêm của từng lần lower/verify; giữ nguyên verifier, dependency resolution, rollback khi fallback và contract policy.
  - `codegen/mir_pilot.py`: `_precheck` chỉ đi AST một lượt; `_Gate`/`_MirPilot` dùng chung `_pilot_type_memo` gắn theo `CodegenResult` cho `_vec_elem_supported`/`_is_data`/`_is_memory`/`_is_value`, bỏ cache kiểu trùng theo emitter; `_MirPilot.let` inline bộ đếm tmp.
  - `codegen/base.py`: cache `ll_type`, `elem_size_align`/`align_of`, `in_memory`, `owns` dùng chung theo `CodegenResult`; `emit` bỏ `lstrip()` khi không bật debug; `let` tránh hai lớp gọi lại bộ đếm.
  - `mir/aggregates.py`: cache `TypeTable.is_owned`.
  - `codegen/module.py`: gom quét regex `@name`/`define` thành một lượt trên chuỗi các part đã nối (pattern precompile); memo hóa kết quả `cached_runtime` theo cfg/clang/cache_dir/mtime nguồn runtime trong tiến trình, không sửa `runtime/`.
- **Test hồi quy**: thêm 2 test trong `tests/test_mir_pilot.py` cho rollback khi dependency lowering thất bại (eager lẫn `verify_pending(resolve=True)`) và policy change vô hiệu hóa pending/verified rồi phục hồi; không sửa giá trị mong đợi test cũ. `test_mir` 80 case, `lowering_session` 7 case, `test_architecture` 19 case OK.
- **Đo hiệu năng lặp**: do tải nền máy biến động rất mạnh giữa các khối đo, dùng 2 worker preload sẵn corpus và gửi lệnh xen kẽ từng lượt (`base`/`branch` đảo thứ tự mỗi cặp, 9 cặp, `PYTHONHASHSEED=0`, `env -u PYTHONPATH`, release/checked/`mir_pilot=True`, clear `bounds_proof` cache trước mỗi lượt): wall baseline median **3593.85 ms** (min 3373.85 / max 3868.81), branch median **2830.89 ms** (min 2214.79 / max 3226.59), giảm median theo cặp **20.89%**; CPU process baseline median 3421.88 ms (min 3171.88 / max 3734.38) vs branch median 2718.75 ms (min 2031.25 / max 3000.00), giảm **20.55%**. IR chars pilot 11,572,310 giữ nguyên; functions 1332 / MIR 354 / fallback 978 / failed 0 / builders 529 / discards 130 giữ nguyên.
- **Cold/warm/RSS**: `bench/phase11_bench.py --repeats 7 --corpus --corpus-repeats 7` chạy baseline và branch (2 lượt đảo chiều): check warm 15.7–20.64 vs 18.23–19.35 ms, check cold 162.65–259.8 vs 201.8–232.96 ms (đường check không đổi; dao động do tải nền, cùng dải với baseline), check peak traced 5.53 MB cả hai, process peak RSS 94.52–94.67 vs 94.29–94.75 MB (không tệ hơn ngoài nhiễu); IR chars corpus bằng đúng; native release outcome đều 74. Một lượt official corpus có lúc bị nhiễu tải nền rất lớn nên số liệu chính là paired worker ở trên.
- **Tương đương IR**: sha256 LLVM IR branch giống hệt `67ac0f2` trên toàn bộ 98 file corpus ở cả `mir_pilot=True` và `False` (release/checked, `PYTHONHASHSEED=0`), 0 khác biệt; `bench/pilot_audit.py`: 354/656 user (354/1332 tổng), 978 fallback, 0 file fail.
- **Kích thước `mir_pilot.py`**: net +83 dòng chủ yếu là plumbing memo kiểu dùng chung (`_pilot_memo`, tham số `_memo` cho 4 predicate, `vec_supported`/`vec_type_ok` thay cache trùng); không tách file cho có, không thêm nhóm fallback, không đổi cú pháp/sema/prover/runtime/optimizer/ABI/contract policy, không xóa AST codegen, không làm Đợt 5.
- **Full gate**: `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1594 cases in 252 jobs, 0 jobs failed, 376s** (slowest `test_random_loops` 79s, `Guides.test_advanced+4` 79s, `BrokenText.test_names_1+4` 56s, `MemoryTest.test_edits_1+4` 50s, `Loops.test_no_check_is_left+4` 50s, `test_left_to_right` 42s). Sau gate xanh mới fast-forward `main`, push `origin/main` và dọn worktree/nhánh tạm.
- **Giới hạn**: không viết lại lowering/verify/emitter MIR sâu hơn; phần chi phí còn lại lớn nhất nằm ở AST fallback (`base.generate`, `clear.plan`/`Tops`, `clear._measured`, `tree.walk`) và verifier MIR. Các ý tưởng cache `clear.plan` giữa `_precheck`/`Tops`/`plan_for`, tối ưu `clear._measured`/`tree.walk` hay gộp sâu verifier bị bỏ vì rủi ro đổi logic/IR hoặc ngoài phạm vi tối ưu an toàn; `clear.plan` vẫn tính lại ở các đường `Tops`/`plan_for` khác tracked. Runtime memo chỉ sống trong tiến trình và khóa theo cấu hình/clang/cache_dir/mtime nguồn; các `cached_runtime` call trực tiếp ngoài `codegen.module` vẫn đi đường cũ.

### Sửa lỗi kiểm toán mở rộng: snapshot, ABI, verifier, prover và tính trung thực của bằng chứng (worktree tạm, nhánh `audit-06-mir-correctness`)

- **Cơ sở**: `main = 875e65d` (đã gồm tối ưu MIR pilot) + các fix kiểm toán trên `67ac0f2`; chạy trong worktree tạm rồi rebase lên `main` trước khi gate.
- **Snapshot contract dùng chung, có vòng đời rõ**:
  - `sema/owners/snapshots.py` (`plan_contract_snapshots`) là một nguồn duy nhất xác định các root/place tham số mà `old(...)` trong các `ensure` được chọn đọc; AST (`codegen/base.py::_remember_old`) và MIR (`mir/lower.py::_setup_contracts`) cùng dùng kế hoạch này, nên chỉ snapshot tham số thực sự được `old()` đọc, không clone mọi tham số không scalar.
  - Snapshot `Slice[T]` không còn chép header con trỏ/độ dài: lowering tạo buffer `Vec[T]` sở hữu riêng, `vec_extend_from_slice` clone sâu phần tử, rồi `slice_view` full cho `old()` đọc; buffer được `Drop` sau các `ensure` trên đường return. Snapshot kiểu owned (`Vec`, `String`, struct sở hữu...) được đánh dấu owned và drop sau ensure; kiểu scalar/không sở hữu giữ Copy; shared/Arena không bị drop nhầm.
  - `mir/ir.py`, `interp/machine.py`, `codegen/expressions.py`, `codegen/mir_pilot.py`, `mir/lower.py`: thống nhất thứ tự hủy field enum (last field first) cho cả bốn backend, kể cả field bị bỏ trong pattern; `TrapText` mang `site` để panic báo đúng vị trí; `Intrinsic` mang `site` cho chẩn đoán overflow; test mới `test_parts_of_a_matched_enum_end_last_first`, `test_a_stop_says_where_and_why`.
- **ABI và hợp đồng gọi**:
  - `codegen/mir_pilot.py::_ensure_sort_helpers`: wrapper comparator dùng đúng quy ước tham số MIR (`Slice` → `(ptr, i64)`, memory struct → `ptr`, inout → `ptr`, còn lại theo giá trị), cho cả element và captured context; sửa crash của `sort_by` trên struct chứa mảng cố định.
  - `sema/types/exprs.py`: hàm có tham số `mut`/inout không thể gán thành function pointer `fn(...) -> ...` (trước đây callee nhận con trỏ còn caller truyền giá trị); `_gate_intrinsic` cho phép numeric method trả `bool` (`is_nan/is_inf/is_finite`).
  - `sema/types/contracts.py`: `require`/`ensure` bắt buộc kiểu `bool` (E207), không nhận truthiness của `int`; `sema/facts/effects.py`: purity contract truyền qua helper có callback cũng bị từ chối (E215); `sema/forms/arguments.py`, `sema/names/constants.py`, `sema/names/instances.py`, `sema/types/exprs.py`: tên helper default argument gồm hash của canonical chủ sở hữu nên hai method cùng tên/param ở hai type không va chạm khi gọi từ module khác; `sema/forms/patterns.py`: pattern enum lặp cùng tên trường bị từ chối (E217) thay vì gộp dict làm mất điều kiện.
- **Tách chữ ký khỏi thân hàm và fallback caller**:
  - `mir/ir.py::MirSignature`; `mir/lower.py::_Lowerer.signature` tạo bảng chữ ký cho mọi hàm typed; `LoweringSession` dùng `ChainMap(result, signatures)` khi verify nên verifier kiểm tra call/FnRef theo chữ ký mà không cần lower thân callee.
  - `try_emit` gọi `verify_pending(resolve=True, skip_unsupported=True)`: callee không lower được được giữ làm fallback AST, caller vẫn đi MIR; API mặc định của `LoweringSession` giữ strict để không đổi hành vi/test cũ. Dependency resolution vẫn dùng `added_log`/marker nên không tái tạo quét bảng O(n²).
- **Verifier/prover/proof-site**:
  - `mir/verify.py`: thêm dataflow discriminant (chỉ `GetVariantField`/`ReleaseVariant` khi mọi đường tới đều biết đúng variant qua `MakeEnum`/`EnumTest`/branch) và lan truyền alias: Drop/Move/consume của owner loại các alias của nó khỏi tập local hợp lệ.
  - `mir/bounds_proof.py`: `_Analysis` chỉ mục `site_instructions`/`check_ops` theo proof-site một lần thay vì quét toàn hàm cho từng site; `_equality_proved` dùng định nghĩa length-local tại vị trí so sánh (local bị gán lại làm mất chứng chỉ), không chỉ ID.
  - `tools/proof/engine.py`: helper ghi mảng phải chứng minh index hợp lệ trên mọi đường như đọc (không giả định rồi bỏ đường dừng), và safety walker ghi nhận call qua function value là `unknown` thay vì `safe`; `tools/proof/integer.py::_sum_bounds` xử lý hằng số và tổng nhiều atom có biên (loop số bước hằng đi được nhánh Higham).
- **Tin cậy tooling và runtime**:
  - `tools/compile.py`, `python/kaelo/importer.py`: fingerprint cache gồm thư mục `mir/`.
  - `tools/build.py`: `--emit=ll` không `-o` dùng đuôi `.ll` (không ghi đè DLL); `core/layout.py`, `tools/compile.py`, `tools/cli.py`: thêm triple `win64` (`x86_64-pc-windows-msvc`) và bỏ cờ PIC/visibility không cần cho target Windows.
  - `tools/lsp.py`: cache typed program kiểm revision của text mở + mtime/size các file import; `tools/mcp.py`: JSON bị cắt trả JSON `ok=false/truncated` và `isError=true`, không trả success với chuỗi JSON hỏng; `tools/fmt.py::replace_fn`: kiểm revision file trước khi `os.replace`, từ chối nếu file đổi trong lúc kiểm chứng.
  - `std/json.klo`: chỉ dựng thông báo `json_bad` khi escape/Unicode thực sự lỗi, tránh quét prefix O(n²) cho escape hợp lệ; `mir/builtins.py`: capacity của MIR interpreter sau `vec_resize`/`vec_extend_from_slice` khớp công thức hai emitter; `runtime/gpu.c`: phân biệt `CARD_EXEC_ERROR`/`CARD_TRANSFER_ERROR`, không bỏ qua lỗi đọc trạng thái dừng, báo thông điệp riêng cho lỗi truyền dữ liệu và lan truyền lỗi launch/wait/copy.
- **Test kiểm toán**: thêm `tests/test_audit_correctness.py` (13 test) và siết `tests/test_mir_parity.py` (mọi function table ngoài danh sách fallback tường minh phải đi MIR, trap native phải exit 101 + `stopped: ... at parity.klo:` thay vì chỉ nonzero); `tests/test_mir_pilot.py` có thêm test thứ tự hủy enum và vị trí dừng/overflow. Toàn bộ test cũ giữ nguyên expected value.
- **Kiểm chứng**: full gate `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` trên cây kết hợp: **1609 cases in 256 jobs, 0 jobs failed, 304s** (slowest `Guides.test_advanced+4` 57s, `test_random_loops` 51s, `Notes.test_a_note_reaches_only_its_folder_or_its_project+4` 44s, `MemoryTest.test_edits_1+4` 39s, `BrokenText.test_names_1+4` 35s, `Loops.test_no_check_is_left+4` 34s).
- **Giới hạn/chưa làm**: không thêm API feature mới (không thêm borrowing iterator cho `windows(k)`); không thay đổi lịch CPU/GPU, allocator hay AST codegen; tối ưu zero-init Vec của MIR native (khác AST fast path) chỉ là ghi nhận hiệu năng, chưa đo/không đổi; các contract snapshot của tham số shared/Arena dùng Copy theo semantics tham chiếu hiện có; điều kiện fallback mới chỉ nới cho callee không lower được, không nới các nhóm fallback khác.

### Đợt 4 — Gọi hàm thư viện từ MIR pilot (worktree tạm, nhánh `audit-07-mir-libcalls`)

- **Cơ sở và nhóm chọn**: `main = dcd94fa` (`origin/main`), 98 file corpus, 0 file lỗi; coverage trước nhóm `356/656` user (`356/1332` tổng, fallback 976). Nhóm fallback lớn nhất còn ý nghĩa là `call to library function` (63 function user); không gom HashMap/Set/Defer/attributes hay FnRef thư viện vào đợt này.
- **Thay đổi gốc**:
  - `codegen/mir_pilot.py::_gate_callable`: bỏ chặn `of_library(callee.ast.span)` cho `MCall` để caller MIR được gọi hàm thư viện; vẫn giữ kiểm tra callee tồn tại, attributes, `main`, kiểu tham số/trả về, mode `read`/`inout` và cặp inout; `FnRef` tới hàm thư viện vẫn bị chặn (`FnRef callee outside pilot`). Hàm thư viện vẫn do AST codegen phát, không hạ body chúng sang MIR.
  - `codegen/mir_pilot.py::_emit_calls`: thay lỗi `call to function that takes a caller place` bằng ABI thật khi `em.is_told(callee_tf)` (debug_traps + module `$std`): thêm đối số cuối `ptr @.at...` lấy từ `em.caller_of(p.node_for(instr.site))`, cùng vị trí gọi mà AST emitter truyền, để stop/panic/assert trong thư viện báo đúng file:dòng:cột của caller MIR ở cả debug lẫn release.
- **Test mới**: `tests/test_mir_pilot.py` thêm `test_pilot_library_calls_match_ast_in_debug_and_release` (sum/upper/parse Option/join Slice[str]/push_front-pop_front inout/sort_by_key/vec reversed/byte predicates/text_reversed; native debug+release AST vs pilot), `test_pilot_library_stops_report_caller_location` (`replace` panic và `remove` assert dừng mã 101 đúng `stopped: ... at case.klo:2:11` / `7:10` ở cả AST/pilot, debug/release), `test_pilot_library_owned_memory_matches_ast` (test runner `@test`, 20 vòng tạo/drop Vec/String trả về và tham số owned, code 0, live_bytes 0, số allocation AST = pilot = 200); cập nhật kỳ vọng `library_caller`/`checked_cast` từ fallback sang `mir`; bỏ 6 tên vừa lên MIR khỏi `KNOWN_PILOT_FALLBACKS` (`agg_truth`, `agg_truth_false`, `s3_std_list`, `s3_string_mut`, `s3_text_replace`, `s3_vec_ops`).
- **Coverage đo lại** (`bench/pilot_audit.py`, release, 98 file, 0 file lỗi): user `416/656` = 63.41% MIR (fallback 240), tổng `416/1332` = 31.23% (fallback 916); +60 function (59 gọi thư viện trực tiếp + 1 closure `sort_by_key`); 3 function trước đây fallback vì library call vẫn fallback ở lý do kế tiếp: `keyed_places.t4` (`slice_last result type Option[St]`), `not_a_number.sorted`/`heap` (`builtin lib_push_f64`), `paths.shortest` (`__getitem element type Vec[Edge]`).
- **Tương đương IR** (98 file, release/checked, `PYTHONHASHSEED=0`): AST oracle (`mir_pilot=False`) sha256 giống hệt trước/sau `d134d53f4479d287a71d57d922198d9c7cde267e5e161853820cf96989b86c82`; pilot `ccbfff30fbf82185e072fdede3b344a365aa9113b0fa6788305a0d544d09d30c` → `ce543732c183711bed4aa7a65946cb29363aa6c9a7c65e5a6e9722713a165361` (khác do 60 function chuyển AST→MIR có chủ đích; test parity/trap/memory chứng minh hành vi tương đương, không có thay đổi AST codegen).
- **Đo hiệu năng sau khi ghép fix kiểm toán** (`bench/phase11_bench.py --repeats 7 --corpus --corpus-repeats 5`, 3 lượt xen kẽ `dcd94fa`/nhánh, ghi median và range): check warm 9.17 vs 7.40 ms, cold 89.62 vs 88.47 ms, peak 5.54 MB cả hai; RSS tiến trình 95.53 vs 96.50 MB; IR nguồn bench 4.97 (4.86–5.04) vs 4.77 (4.76–5.36) ms pilot / 6.16 (6.00–6.60) vs 6.34 (6.02–6.35) ms AST (nguồn bench không gọi thư viện nên IR chars pilot 37636 không đổi); corpus IR pilot 1375.6 (1353.9–1386.2) → 1441.3 (1441.1–1473.5) ms (+4.8%), AST 997.8 (986.3–1035.8) → 1007.2 (989.3–1016.1) ms; native compile debug_pilot 310.9→312.3 ms, release_pilot 221.2→211.2 ms, debug_ast 257.5→267.2, release_ast 227.2→222.2 ms; run median 7.77/6.59 vs 6.72/6.79 ms (nhiễu tải nền lớn, không kết luận nhanh hơn). Trung thực: pilot corpus vẫn chậm hơn AST trong các lượt đo này (~1441 vs ~1007 ms), không tối ưu mù; chi phí còn lại chủ yếu AST fallback (`clear.plan`, `tree.walk`) và MIR verifier.
- **Kiểm chứng**: full gate `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1612 cases in 257 jobs, 0 jobs failed, 272s** (slowest `Guides.test_advanced+4` 51s, `test_random_loops` 40s, `BrokenText.test_names_1+4` 36s, `Loops.test_no_check_is_left+4` 35s, `MemoryTest.test_edits_1+4` 29s, `test_left_to_right` 28s).
- **Chưa làm/giới hạn**: không lower body hàm thư viện sang MIR; không đụng các nhóm fallback còn lại (Map/Set/HashMap owned, Defer/BlockExpr, attributes, FnRef thư viện, i128, lib_push_f64, slice_last Option, Vec[Edge] indexing); không xóa AST codegen; không làm Đợt 5; không thêm syntax/GPU/allocator/scheduling; không tối ưu thêm khi chưa có profile nút thắt mới.

### Sửa hai lỗi kiểm toán: dataflow `Move` của verifier và strictness của `LoweringSession` (worktree tạm, nhánh `audit-07b-mir-fixes`)

- **Cơ sở**: `main = a0af413` (`origin/main`), cây sạch; coverage giữ nguyên `416/656` user (`416/1332` tổng, 0 file lỗi).
- **Lỗi 1 — verifier chấp nhận MIR sai sau `Move`**: probe `enum E { A(i64), B(i64) }`, `y` là `A`, `EnumTest` + `Branch` thu hẹp `possible[y] = {A}`, `x` là `B`, trong nhánh then `Move(y <- x)` rồi `GetVariantField(y, A)` bị `verify_program` ACCEPT dù sau `Move` `y` là `B`; đồng thời `Move` đúng variant `B` lại bị REJECT. Nguyên nhân: nhánh `Copy`/`Move` trong `mir/verify.py::_verify_discriminants` chỉ cập nhật `possible` cho `Copy`, bỏ quên `Move` nên trạng thái cũ `{A}` còn sót. Sửa: với cả `Copy` và `Move`, luôn `tests.pop(dest, None)`, lấy `possible` của source root; nếu source root có trạng thái thì gán cho dest root, nếu không có thì gán `full[dest_typ]`; giữ nguyên `Alias`/`ReleaseVariant`/`GetVariantField`, nhánh `Branch`, merge/back-edge và trường hợp dest/source cùng root (alias).
- **Lỗi 1 — test đỏ trước khi sửa**: thêm `tests/test_audit_correctness.py::test_verifier_move_updates_discriminant_dataflow` (forged probe phải `MirVerifyError`; `Move`/`Copy` đúng variant phải pass; nhánh/merge với `Move` phải reject; `ReleaseVariant` sau `Move` sai variant reject, đúng variant pass; alias sau `Move` đúng variant pass, sai variant reject; cùng root alias pass). Trước khi sửa test fail đúng lỗi: probe forged ACCEPT và `Move`/`Copy` đúng variant bị REJECT.
- **Lỗi 2 — strictness rò qua cache `unlowerable`**: probe `helper` dùng `Channel` (không lower được), `caller` gọi `helper`, `verify_pending(resolve=True, skip_unsupported=True)` thành công và `unlowerable={'helper'}`; sau đó `caller2` gọi `helper`, `verify_pending(resolve=True)` mặc định **không raise**. Nguyên nhân: `resolve_dependencies` bỏ qua callee đã có trong `unlowerable` ở mọi mode. Sửa: chỉ bỏ qua cache `unlowerable` khi `skip_unsupported=True`; strict (`verify_pending(resolve=True)` mặc định hoặc `lower`) thử lower và phải raise `MirUnsupported`; `_register_lowered` xóa tên khỏi `unlowerable` khi lower thành công; pilot `skip_unsupported=True` vẫn giữ caller MIR + callee fallback AST.
- **Dọn sổ sách `added_log`**: thêm `_added_pos` + `_record_added`/`_forget_added`/`_trim_added`/`_forget_added_many` để `added_log` luôn khớp duy nhất với `result` (không tên trùng, không entry stale). Khi policy đổi (`prev_eff != new_eff`) pop `name` khỏi `result` thì bỏ luôn entry khỏi `added_log` trước khi lấy marker; `discard_pending` và nhánh rollback/verify failure dọn đúng các entry liên quan qua suffix fast path, không quét `result` O(n²), giữ marker/log tăng dần; dependency/closure deferred vẫn hoạt động.
- **Lỗi 2 + log — test đỏ trước khi sửa**: thêm `tests/test_mir_pilot.py::test_lowering_session_strict_resolution_does_not_reuse_skip_cache` và `test_lowering_session_added_log_cleanup_keeps_deferred_closure_flow` (strict-after-skip raise; pilot skip vẫn chạy; lặp policy change + discard + rollback + lower lại; `added_log` không phình/trùng; closure `sort_by` resolve deferred). Trước khi sửa strict không raise và `added_log` có 2 entry cho 1 `result`.
- **Coverage/tương đương IR**: `bench/pilot_audit.py`: 98 file, 0 lỗi, user `416/656` (63.41%), tổng `416/1332`, fallback 916 — không đổi. Với `PYTHONHASHSEED=0` trên 98 file: AST oracle trước/sau đều `d134d53f4479d287a71d57d922198d9c7cde267e5e161853820cf96989b86c82`, pilot trước/sau đều `ce543732c183711bed4aa7a65946cb29363aa6c9a7c65e5a6e9722713a165361` (không đổi IR; các fix chỉ siết MIR không hợp lệ và mode strict/cache).
- **Kiểm chứng**: `test_mir` 87 cases/24 jobs/0 failed (37s), `audit_correctness` 14 cases/4 jobs/0 failed (4s), `architecture` 19 cases/6 jobs/0 failed (4s); full gate `env -u PYTHONPATH $py -B tests/run_tests.py -j 4` → **1615 cases in 257 jobs, 0 jobs failed, 282s** (slowest `Guides.test_advanced+4` 55s, `test_random_loops` 46s, `BrokenText.test_names_1+4` 37s, `Loops.test_no_check_is_left+4` 35s, `MemoryTest.test_edits_1+4` 33s, `Notes.test_a_note_reaches_only_its_folder_or_its_project+4` 29s).
- **Chưa làm/giới hạn**: không mở thêm nhóm fallback, không thêm cú pháp, không sửa prover/runtime/optimizer/ABI/contract policy, không xóa/yếu verifier/test/gate, không sửa expected cũ; các giới hạn MIR/fallback còn lại giữ như đợt trước.

### Đợt 4 — DeferStmt và BlockExpr trong MIR pilot (worktree tạm, nhánh `mir-defer-block`)

- **Cơ sở và nhóm chọn**: `main = 5834af5` (`origin/main`), coverage `416/656` user. Đo `bench/pilot_audit.py`: fallback còn `entry/synthetic` 85 (bỏ qua), `parameter self type …` / HashMap/HashSet ~60+, `attributes` 11, `DeferStmt` 8 + `BlockExpr` 4, các nhóm lẻ khác. Chọn nhóm `DeferStmt` + `BlockExpr` vì `mir/lower.py` đã lower sẵn (defer bodies, block value/return, scope cleanup) nhưng `_precheck` vẫn chặn; không thêm cú pháp/sema/ABI.
- **Thay đổi**:
  - `codegen/mir_pilot.py`: thêm `DeferStmt`, `BlockExpr` vào `_ALLOWED_AST` (import `DeferStmt`); gate/emitter hiện có xử lý các instruction MIR do lower sinh ra. Không nới gate instruction hay thêm đường tắt nào khác.
  - **Sửa lỗi phát hiện khi bật BlockExpr**: closure có capture mutable kiểu struct dùng box `Vec[Struct]` do MIR sinh (không có trong typed types); `_emit_function` zero-init local `%vec.S5S` nhưng `heap_types` không thấy nên thiếu định nghĩa LLVM (`invalid type for null constant`). Thêm `CodegenResult.pilot_vec_elems`; `_MirPilot._note_vec_types()` quét return/locals (đệ quy struct/enum/tuple/array/Vec) và đăng ký element type; `codegen/module.py` hợp `memory["lists"]` với `pilot_vec_elems` khi phát `%vec.<elem> = type { ptr, i64, i64 }`. AST codegen (`mir_pilot=False`) không đổi vì set rỗng.
- **Coverage**: `bench/pilot_audit.py` (98 file, 0 lỗi): user `416/656` → **`427/656` = 65.09%** MIR (fallback `240 → 229`), tổng `427/1332` = 32.06% (fallback `905`); +11 function nhờ Defer/BlockExpr.
- **Test**: thêm `tests/test_mir_pilot.py::test_pilot_defer_and_block_expressions_match_ast` (closure block expr + mutable struct capture + defer, debug/release AST↔pilot native); cập nhật `closure_capture` fallback expectation → `mir`; đổi fixture `test_pilot_vec_caller_may_call_fallback_callee` từ `defer` sang `Channel` (defer không còn fallback); siết `KNOWN_PILOT_FALLBACKS` bỏ 5 entry nay đã MIR (`defer_panic_native`, `defer_value`, `s5_closure_field`, `s5_closure_owned_reassign`, `s5_closure_struct`). `test_mir_pilot` 53 test, `test_audit_correctness` 14, `test_mir_parity` 3 đều xanh.
- **Full gate** (`env -u PYTHONPATH $py -B tests/run_tests.py -j 4`): **1616 cases in 258 jobs, 0 jobs failed, 399s** (slowest `Guides.test_advanced+4` 83s, `test_random_loops` 75s, `Loops.test_no_check_is_left+4` 63s, `BrokenText.test_names_1+4` 60s, `MemoryTest.test_edits_1+4` 55s).
- **Giới hạn còn lại**: không mở nhóm `HashMap/HashSet/Map` hay `parameter self` chứa map/owned, không xử lý attributes, i128, `lib_push_f64`, `windows(k)`; không tối ưu thêm compile-time; không xóa AST codegen/Đợt 5. MIR pilot vẫn chậm hơn AST ở benchmark trước (chưa đo lại đợt này).
