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

## Giai ?o?n 6 ? Ho?n thi?n b?ng ch?ng v? b?o c?o quy?t ??nh

Tr?ng th?i: **?? ho?n t?t v? nghi?m thu c?c b?** (bao g?m hai ph?t hi?n ki?m to?n t?i `3819840`).

### Quy?t ??nh k? thu?t

- **H?p ??ng b?ng ch?ng chung**: th?m `core/evidence.py` (`Evidence`, `RULE_VERSIONS`, `span`, `assumptions_from_facts`) l?m d?ng chu?n cho b?ng ch?ng/quy?t ??nh; `mir/bounds_proof.py` c? registry `CERTIFICATE_RULES` theo rule + version (`loop_range_bounds` v1), ki?m shape c?a t?ng rule v? dispatch checker ??c l?p theo `(rule, rule_version)`; rule/version l? b? t? ch?i.
- **Tr??ng b?o c?o t?ch bi?t**: m?i record trong `check_decisions` c? `rule`, `rule_version`, `assumptions`, `dependencies`, `source_span` (`function`/`line`/`text`), `scope` (`function`/`loop`/`branch`), b?n c?nh `sema_proof` / `mir_certificate` / `proof` / `outcome`; `obligation_id` ?n ??nh g?m slot c?u tr?c + hash v?n b?n + version (`|v1`); `_summary` c?a so s?nh c?ng mang c?c tr??ng n?y.
- **S?a ki?m to?n 1 ? chuy?n backend MIR ? AST fallback**: `compare_reports` t?ch 3 tr?c `backend` / `evidence` / `policy` (tr??ng `causes`), th?m ph?n lo?i `backend_changed`. Khi m?t b?n c? `mir_certificate=not_applicable` (AST fallback) th? kh?ng bao gi? b?o `mir_certification_lost`/`gained`; ch? b?o c?c ph?n lo?i ?? khi c? hai b?n ??u ch?y MIR. ??i backend k?m ??i policy ? `configuration_changed` (kh?ng ph?i m?t ch?ng ch? MIR); ??i b?ng ch?ng sema th?t v?n `proof_lost`/`proof_gained`/`proof_source_changed`.
- **S?a ki?m to?n 2 ? `validate_evidence` kh?ng d?ng CFG v? ?i?u ki?n**: b? `_analysis_for(fn)` kh?i ??u `validate_evidence`; CFG analysis ch? ???c d?ng trong `_proof_problem` khi g?p certificate `proven_sema`. Cache ph?n t?ch d?ng chung theo kh?a `(id(locals), id(blocks), entry, params)`; test x?c nh?n kh?ng d?ng analysis cho evidence r?ng/unproven, d?ng l?i cache cho c?ng shape, t?o analysis m?i v? t? ch?i khi CFG ??i (k? c? alias ghi hai l?n).
- **Ki?m ch?ng ti?u c?c**: rule l?, version t??ng lai/bool, thi?u `loop_var`, s?a CFG (??i `<` th?nh `==`), ch?p ch?ng ch? sang site kh?c, th?m `v.push` ??i ?? d?i, alias local ghi hai l?n ? t?t c? b? verifier t? ch?i ho?c b? `filter_proven_evidence` h? xu?ng `unproven` v? gi? ki?m tra runtime.

### T?p thay ??i ch?nh

- `core/evidence.py` (m?i), `core/decisions.py`, `mir/bounds_proof.py`, `tests/test_decisions.py`, `bench/phase6_evidence_bench.py` (m?i), `ARCHITECTURE.md`, `docs/ARCHITECTURE_PROGRESS.md`.

### B?ng ch?ng ki?m ch?ng

- `python -B -m unittest tests.test_decisions` ? `Ran 14 tests ... OK` (g?m backend switch AST?MIR, mirror certified loss/gain only both-MIR, validate_evidence lazy CFG, fields/rule registry, negative alias/version/rule/CFG tests).
- `python -B -m unittest tests.test_mir tests.test_decisions tests.test_mir_pilot tests.test_architecture tests.test_obligations` ? `Ran 62 tests in 58.114s ... OK`.
- Benchmark `python -B bench/phase6_evidence_bench.py`:
  - kh?ng c? evidence: `validate_evidence({})` 0.0005 ms, unproven 0.0014 ms, `verify_program` d?ng **0** analysis (???ng c? ?p d?ng analysis 0.0134 ms ? nhanh h?n ~10? v? kh?ng c?n CFG work);
  - c? evidence (12 site trong 1 v?ng l?p): cold `validate_evidence` 1.1182 ms d?ng ??ng **1** analysis; warm 0.0892 ms; `certified_site` 12 site 0.1104 ms (d?ng chung cache).

### B? sung ho?n thi?n Giai ?o?n 6 ? overflow / shift / div / null / slice guard

- `core/evidence.py`: th?m `EVIDENCE_KINDS` (`require`, `ensure`, `bounds`, `overflow`, `shift`, `div`, `null_guard`, `slice_guard`) v? `EVIDENCE_RULE_KINDS` ?nh x? rule -> lo?i; `Evidence` l? c?u tr?c chu?n d?ng chung cho m?i lo?i.
- `mir/bounds_proof.py`: registry m? r?ng th?nh 4 rule versioned v1:
  - `loop_range_bounds` (bounds, checker CFG c?);
  - `const_arith_safe` (overflow/div/shift): checker ??c l?p t?m ??ng instruction `Binary`/`Unary` t?i `site`, t? ph?n gi?i to?n h?ng h?ng t? CFG (`Const`/`Copy`/`Alias`), ki?m `+ - *` kh?ng tr?n theo `int_range`, `/ %` chia kh?c 0 v? kh?ng `min / -1`, `<< >>` l??ng d?ch trong `[0, bits)`, `-` ??n kh?ng tr?n;
  - `fnref_nonnull` (null guard): ki?m `Invoke` t?i `site` c? local h?m truy v? ??ng m?t `FnRef` (kh?ng null) v?i `callee` kh?p;
  - `const_slice_guard` (slice guard): ki?m `__getitem`/`__setitem` t?i `check_site`, truy receiver v? `__const_seq`/`array_of` c? ?? d?i h?ng v? index h?ng trong `[0, length)`.
- **Producer th?ng nh?t**: `static_guard_evidence(fn)` ?? xu?t ch?ng ch? t? CFG MIR; `mir/lower.py` g?p v?o `check_evidence` (ch? n?ng c?p entry `unproven` b?ng `const_slice_guard`, kh?ng ghi ?? ch?ng ch? kh?c), sau ?? `filter_proven_evidence`/`verify_program` ki?m ch?ng l?i ??c l?p. `Invoke` c? `site` ?? g?n ch?ng ch? null guard; `Binary`/`Unary` ?? c? `site`.
- **Ki?m ch?ng ti?u c?c** (`test_versioned_rules_for_arith_null_and_slice_guards`): s?a `guard`/`op`/`typ`/`rule_version`/`index`/`length`/`callee` ??u b? t? ch?i; s?a CFG (??i literal `20 -> 40` l?m tr?n `i8`, ??i index `0 -> 5`, ??i `FnRef` callee) l?m `certified_site` False v? `verify_program` n?m `MirVerifyError`.
- **B?ng ch?ng t?ng h?p**: `tests.test_decisions tests.test_mir tests.test_mir_pilot tests.test_architecture tests.test_obligations` ? `Ran 67 tests in 74.999s ... OK`; benchmark evidence gi? nguy?n (kh?ng evidence: 0 analysis build; 12 site: 1 build cold, warm 0.1133 ms).

### Ghi nh?n gi?i h?n c?n l?i

- Producer `static_guard_evidence` m?i ph? h?ng s?/array literal/index h?ng/FnRef ??n; phi?n b?n ch?ng ch? cho `Vec` literal sau `vec_push` ho?c guard null c?a Option/box ch?a c? rule ri?ng (v?n gi? ki?m tra runtime, kh?ng b? check).
- `assumptions` hi?n l? c?c fact c?a ch?ng ch? (v? d? `sema_loop_range=0..<len`); v?i require l? c?c `plan_*` fact khi c?.

## Giai ?o?n 7 ? Contract, prover v? ph?n t?ch d?ng MIR

Tr?ng th?i: **ho?n t?t ph?n n?n t?ng (lowering h?p ??ng d?ng chung + obligation_id + facts)**; prover v?n ??c bi?u th?c h?p ??ng c?p ngu?n cho gi?i th?ch (MIR facts d?ng cho b?o c?o/verifier), ghi r? gi?i h?n.

### Quy?t ??nh k? thu?t

- **H?p ??ng tr?n MIR**: `mir/lower.py` ?? h? `require`/`ensure`/`old()`/quantifier th?nh CFG + `Trap`/`TrapText` + snapshot s?u; b? sung `contract_policy` (map function -> ch? s? `requires`/`ensures` ???c ph?t) ?? codegen d?ng c?ng lowering v?i ch?nh s?ch `ContractPlan` thay v? t? d?ng l?i. M?i `Trap` h?p ??ng mang `site` (AST node) v? `obligation_id` ?n ??nh (`require_id`/`ensure_id`, g?m structural slot + hash v?n b?n + version `|v1`).
- **MIR ? LLVM d?ng c?ng lowering cho contracts**: `codegen/mir_pilot.py` b? ch?n "attributes or contracts"; `_precheck` ch? c?n ch?n attributes; `_mir_gate` cho ph?p terminator `Trap`; `try_emit` truy?n `contract_policy` t?nh t? `ContractPlan.checked_requires(...)` v? `ContractPlan.kept` (debug gi? t?t c?; release theo plan). Pilot ghi decisions `require`/`ensure` qua `_note_require_decisions`/`_note_ensure_decisions`; th?ng b?o d?ng h?p ??ng (`'require ?' does not hold in 'fn'`) ?? ??ng nh?t gi?a AST codegen, MIR interpreter v? MIR pilot.
- **Quy?t ??nh ensure**: `DecisionLog` th?m kind `ensure` (`ENSURE_REASONS`, `ensure_id`, `rule=ensure_plan`, `rule_version=1`, `scope=function`); debug ? `kept/debug_profile`; release m?c ??nh ? `removed/release_profile_default`; `--keep-contracts` gi? `kept/kept_ensure` cho ?i?u ki?n ch?a ch?ng minh.
- **MIR facts**: `mir/facts.py` cung c?p `ContractObligation`, `contract_obligations(fn)`, `function_facts(fn)` (obligations + evidence counts + call edges + type counts) b?t bi?n, d?ng cho b?o c?o/ki?m tra ch?o thay v? ??c l?i AST.
- **M?t ngu?n lu?t**: `core/ops.py::OpSpec` th?m `rule_version` + `rule_id` (`builtin:<kind>@vN`); `bounds_proof.py` registry rule versioned t? giai ?o?n 6.

### T?p thay ??i ch?nh

- `mir/ir.py` (`Trap.site`, `Trap.obligation_id`), `mir/lower.py` (`contract_policy`, obligation ids), `mir/facts.py` (m?i), `codegen/mir_pilot.py` (contracts qua MIR lowering, Trap terminator, contract policy), `codegen/base.py` (ensure decisions + message th?ng nh?t), `core/decisions.py` (`ensure_id`, `ENSURE_REASONS`), `core/evidence.py`, `core/ops.py`, `tests/test_mir_pilot.py`, `tests/test_decisions.py`, `ARCHITECTURE.md`.

### B?ng ch?ng ki?m ch?ng

- `python -B -m unittest tests.test_architecture tests.test_mir tests.test_decisions tests.test_mir_pilot` ? `Ran 55 tests in 61.412s ... OK`.
- Test m?i `test_pilot_contracts_require_ensure_old_match_ast`: h?m c? `require`, `ensure result == old(n)+1` ?i MIR pilot; native debug/release AST vs pilot kh?p returncode/stdout/stderr cho ca ??ng, `require` sai v? `ensure` sai; debug in ??ng th?ng b?o `'require ?' does not hold in 'inc'`; IR pilot ch?a ph?p so s?nh `icmp sge/eq`; release m?c ??nh b? require theo policy gi?ng AST.
- Test `test_mir_facts_match_contract_obligation_ids_and_ensure_decisions`: obligation_id c?a `Trap` MIR kh?p `check_decisions` c?a c? require/ensure ? 4 t? h?p debug/release ? pilot/AST; ensure debug kept/debug_profile, release removed/release_profile_default.

### Ghi nh?n gi?i h?n

- Prover production v?n sinh ?i?u ki?n t? AST (c?n bi?u th?c ngu?n cho gi?i th?ch/editor); MIR facts cung c?p obligation/evidence/call edges cho verifier/b?o c?o, ch?a thay th? to?n b? ??u v?o prover.
- Contracts c? snapshot s?u ki?u `Vec`/struct trong `ensure` v?n ch?a ?i pilot (g?p `__clone` ? fallback AST c? l? do).

## Giai ?o?n 8 ? M? r?ng MIR ? LLVM

Tr?ng th?i: **m? r?ng nh?m (1) g?i n?i b? ??n gi?n v? nh?m (5) contract trapping/ensure**; c?c nh?m composite/Vec/method/closure v?n fallback AST c? l? do.

### Quy?t ??nh k? thu?t

- **Nh?m (5) contracts**: `codegen/mir_pilot.py` ch?p nh?n `require`/`ensure`/`old()` (scalar) qua c?ng MIR lowering (`contract_policy`); ph?t `Trap` th?nh `stop_at` (debug) / `llvm.trap` (release), gi? nguy?n th?ng b?o v? v? tr? d?ng nh? AST codegen; ghi decision `require`/`ensure`. Snapshot s?u ki?u `Vec`/struct trong `ensure` g?p `__clone` ? fallback `mir unsupported: builtin __clone` (c? l? do).
- **Nh?m (1) g?i n?i b? ??n gi?n**: `_precheck` cho ph?p node `Call`; `_mir_gate` nh?n th?m `typed`, ch? nh?n `Call` kh?ng c? inout, tham s?/tr? v? scalar, callee t?n t?i trong `typed.functions`, kh?ng ph?i library/attribute/main; emitter ph?t `call` c?ng ABI `@kaelo_<name>`, gi? `c_ext` cho s? h?p. H?m c? inout (ho?c callee c? inout) fallback r? r?ng (`source node InOutArg outside pilot` / `callee has inout parameters` / `call with inout arguments`).
- **Gate to?n ph?n**: m?i lo?i ngo?i ph?m vi v?n ghi l? do v?o `pilot`; kh?ng c? fallback n?a ch?ng sau khi nh?n h?m.
- **Ki?m ch?ng**: `test_pilot_internal_scalar_calls_match_ast` (native debug/release AST vs pilot: `calc(5) == 14`, ABI k?t qu?/exit code kh?p; ca inout fallback); `test_pilot_routes...` c?p nh?t `with_contract`/`calls` ?i `mir`; whole `tests.test_mir_pilot` 9 test OK (n?m trong 66 test nh?m d??i).

### Ghi nh?n gi?i h?n

- C?c nh?m (2) struct/enum/tuple, (3) Vec/slice method/fixed array, (4) method/closure/function pointer, (6) parallel/GPU v?n fallback AST (??ng th? t? RFC; ch?a m? r?ng trong ??t n?y). Kh?ng x?a AST codegen khi c?n fallback.

## Giai ?o?n 9 ? Debug metadata, diagnostics, source mapping

Tr?ng th?i: **?? c? `!dbg` t?i thi?u cho h?m MIR pilot v? v? tr? d?ng h?p ??ng**.

### Quy?t ??nh k? thu?t

- `codegen/mir_pilot.py`: khi `debug_info` t?n t?i, t?o `DISubprogram` cho h?m pilot (`!dbg !N` tr?n header), g?n `DILocation` cho t?ng instruction/branch/call theo `node.site` (Binary/Unary/Cast/Compare `site`, `check_site` c?a Builtin, `Trap.site` c?a contract) v? fallback v? span h?m; th?ng b?o/d?ng c?a contract d?ng ??ng message `'require ?' does not hold in 'fn'` v? node clause nh? AST.
- Diagnostics/report: decision record c? `rule`, `rule_version`, `assumptions`, `dependencies`, `source_span` (`function`/`line`/`text`), `scope`; `ensure`/`require`/bounds ??u ghi c?ng c?u tr?c; `kaelo decisions` gi? ph?n bi?t backend/evidence/policy.
- **Ki?m ch?ng**: `test_pilot_debug_metadata_and_contract_source_locations`: IR pilot debug c? `!dbg !`, `!DISubprogram`, `!DILocation` (line 1 c?a clause), `!llvm.dbg.cu`; c?c test build native debug (`test_pilot_contracts_require_ensure_old_match_ast`, trap matrix) bi?n d?ch/ch?y v?i `!dbg` v? kh?p AST.

### Ghi nh?n gi?i h?n

- `!dbg` pilot m?i ? m?c line/column theo instruction/site, ch?a c? lexical scope/bi?n ??y ??; b??c step t?ng d?ng ph? thu?c clang/LLVM t?i ?u, ch?a c? test debugger t? ??ng (ch? test metadata IR + th?ng b?o d?ng/v? tr?).

## Giai ?o?n 10 ? X?a codegen AST tr?ng l?p ?? ???c MIR thay th?

Tr?ng th?i: **gi? AST codegen d?ng chung c? l? do; ch?a x?a nh?nh n?o**.

- MIR pilot ?? ph? th?m contracts v? g?i n?i b? scalar, nh?ng fallback v?n c?n AST cho struct/enum/tuple, Vec/slice methods, fixed array, method/closure/function pointer, parallel/GPU, library. V? v?y c?c h?m d?ng chung trong `codegen/base.py`, `expressions.py`, `statements.py`, `clear.py` kh?ng ph?i b?n sao ch? cho nh?m pilot; x?a s? ph? fallback.
- ?? g? tr?ng l?p quy?t ??nh/th?c thi trong ph?m vi pilot: contract lowering d?ng chung `mir/lower.py` (kh?ng c?n codegen t? d?ng l?i require/ensure/old cho pilot), `Trap` mang obligation_id thay v? t? sinh l?i b?ng; c?c tr??ng h?p ngo?i ph?m vi ghi `mir_pilot` reason.
- Theo d?i fallback qua `made["mir_pilot"]` (test `test_pilot_routes...` ki?m t?ng nh?m l? do: attribute, Vec parameter, field access, array, method/generic, parallel...). Ch?a c? nh?m n?o ?? ?i?u ki?n (a)-(d) ?? x?a nh?nh AST t??ng ?ng.

## Giai ?o?n 11 ? T?i ?u th?i gian bi?n d?ch, b? nh? v? hi?u n?ng th?c thi

- **T?i ?u c? b?ng ch?ng (t? ki?m to?n 3819840)**: `validate_evidence` ch? d?ng CFG analysis khi c? certificate `proven_sema`; cache d?ng chung theo shape MIR; benchmark `bench/phase6_evidence_bench.py`:
  - kh?ng evidence: `validate_evidence({})` 0.0005 ms, unproven 0.0014 ms, `verify_program` 0 analysis build (???ng c? ?p analysis 0.0134 ms);
  - c? evidence (12 site): cold 1.1182 ms ? 1 analysis build, warm 0.0892 ms, `certified_site` 12 site 0.1104 ms.
- **Gi?m vi?c l?p l?i**: contract policy ???c truy?n v?o `lower_program` ?? pilot kh?ng h? c?c clause ?? b? policy lo?i; `mir/facts.py` cung c?p view b?t bi?n (obligations/evidence/calls) thay v? qu?t l?i AST; `bounds_proof` cache per-site certificate v? shared analysis.
- **?o hi?n t?i**: `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations` ? `Ran 66 tests in 74.619s ... OK`; `fuzz`/oracle to?n h?c prover gi? nguy?n (`tests.test_prover_math`, `test_prove` kh?ng ??i m? ngu?n prover).
- **Ghi nh?n gi?i h?n**: ch?a c? benchmark b? nh? RSS/compile-time ??y ?? tr?n nhi?u m?y; c?c t?i ?u m?i d?a tr?n ?o ??n m?y, kh?ng tuy?n b? t??ng ???ng m? m?y; m?i quy?t ??nh b? check v?n d?a tr?n b?ng ch?ng ?? x?c minh (`certified_site`/`proof`), kh?ng ??nh ??i t?nh ??ng ??n.

## C?p nh?t ti?p Giai ?o?n 8?11

- **G?8 nh?m (4) function pointer**: `codegen/mir_pilot.py` h? tr? local/parameter ki?u `fn(...)`, `FnRef` (n?p ??a ch? `@kaelo_<callee>`), `Invoke` (null guard `icmp eq ptr fp, null` v?i c?ng th?ng b?o/v? tr? nh? AST, g?i gi?n ti?p c?ng ABI `c_ext`). Closure kh?ng escape ???c sema n?i tuy?n (v? d? `|y| y + x`) c?ng ?i pilot. Test `test_pilot_function_pointer_calls_match_ast`: native debug/release AST?pilot kh?p (`apply(9) + call_with(4, twice) == 12`), IR c? null guard, `half/twice/apply/call_with` ??u `"mir"`; closure capture boxed/Vec/struct v?n fallback `parameter ... / owned local ...`.
- **C?n fallback G?8**: struct/enum/tuple, Vec/slice method, fixed array, closure c? capture boxed, method, parallel/GPU (ghi l? do trong `pilot`).
- **G?9**: `Invoke.site` ???c g?n ?? `!dbg` c?a l?i g?i gi?n ti?p tr? ??ng node Call; debug metadata pilot v?n gi? line/column cho contract Trap v? bounds guard.
- **G?10**: ch?a x?a AST codegen (fallback v?n c?n cho c?c nh?m tr?n); c?c nh?nh contract/function pointer ?? d?ng chung MIR lowering + `invoke` emitter thay cho ???ng ri?ng.
- **G?11 benchmark ??y ?? h?n** (`bench/phase11_bench.py`, m?t ngu?n 8 h?m: contract, loop/slice, g?i n?i b?, function pointer, Vec fallback):
  - check (parse+sema): **229.57 ms**, peak traced **5.46 MB**;
  - sinh IR Python: pilot **148.51 ms / 0.16 MB** (6 h?m `mir`, 2 fallback: `takes_vec: parameter v type Vec[i64]`, `main: entry point`), AST **118.86 ms / 0.12 MB**; cache: pilot 4 analysis builds, 4 certificate entries; AST 0 analysis builds;
  - native compile (clang): debug pilot 688.87 ms vs AST 591.85 ms; release pilot 467.67 ms vs AST 474.98 ms; ch?y exe (median 5 l?n) ~16?17 ms c? hai; k?t qu? native kh?p `28` (exit code).
  - Nh?n x?t trung th?c: pilot t?n th?m ~30 ms Python/codegen tr?n file nh? do sinh MIR + verify + static evidence; l?i ?ch hi?n t?i l? m?t ngu?n ng? ngh?a/ch?ng ch?, ch?a ph?i t?c ?? compile nhanh h?n; c?c s? l? ?o ??n m?y.

## C?p nh?t ti?p Giai ?o?n 8 ? nh?m (2) composite v? (3) fixed array

- **Struct/tuple** trong `codegen/mir_pilot.py`: `_is_data` cho ph?p struct/tuple kh?ng owned, kh?ng in-memory (kh?ng ch?a fixed array tr?c ti?p; struct ch?a array ?i theo ???ng by-address), ch?n boxed struct (`__held`) v? enum optional box; `MakeStruct`/`GetField`/`MakeTuple`/`GetTuple` ph?t `insertvalue`/`extractvalue` (ho?c GEP field cho gi? tr? in-memory), gi? nguy?n layout `%struct.X`/tuple `{...}` v? ABI truy?n/tr? theo gi? tr? nh? AST. Struct l?ng nhau, g?n field (MIR rebuild b?ng `GetField`+`MakeStruct`), tuple destructuring (`TupleLetStmt`), tuple index ??u qua pilot.
- **Fixed array**: MIR coi array l? value type (`array_of`, `__getitem`, `__setitem` tr? array m?i), AST ABI truy?n/tr? by-address (`ptr` param, `sret` first ptr + `void` return). Pilot l?m theo ??ng ABI n?y: local in-memory l? alloca c?a `[N x T]`, `Array` param copy v?o alloca, return `memcpy` v?o `%result`, call in-memory truy?n `ptr` t?i alloca ??ch/ngu?n; `array_of` ghi t?ng ph?n t? b?ng GEP, `__getitem`/`__setitem` d?ng GEP + bounds guard/decision nh? slice, `lib_len` tr? h?ng `N`; struct/tuple ch?a array d?ng c?ng ???ng in-memory (field GEP + memcpy/`_store_at`/`_receive_ptr`).
- **Enum** kh?ng owned/kh?ng pointer/kh?ng in-memory: `MakeEnum` ghi tag `i32` + payload v?o slot ph?ng `{i32, i64...}` ??ng offset `flat_slot_len` nh? AST; `EnumTest` so tag; `GetVariantField` GEP ??ng slot r?i n?p theo ki?u field; enum payload scalar/struct/tuple/slice/struct l?ng ??u kh?p AST (?? th? `E { A, B(int, int), C }` v? `F { N, P(P, int) }`). Match tr?n enum ?i qua pilot (`EnumInit`, `Match`/pattern ???c ph?p trong precheck).
- **Ph??ng th?c (method) v? generic monomorphized**: `_precheck` cho ph?p `tf.is_method` (canonical `P__sum`) v? function canonical ?? monomorphize (`id__i64`, `BoxT__i64__get`); `MethodCall`/`InOutArg` ???c ph?p ? precheck; MIR h? l?i g?i method th?nh `Call` t?i canonical k?m `self` v? pilot ph?t ??ng symbol `@kaelo_<canonical>`. ?? ki?m ch?ng method tr?n struct l?ng, method tr? struct/scalar, generic free function v? generic method instantiated.
- **Slice view**: th?m builtin `slice_view` (ch? d?ng `full`, v? d? `a.as_slice()` / `a.as_mut_slice()` tr?n fixed array ho?c slice): k?t qu? l? c?p `(ptr, len)` nh? ABI slice; v?i array l?y ??a ch? ph?n t? 0 + h?ng `N`, v?i slice sao ch?p c?p. `Call` trong pilot ch?p nh?n tham s? slice (`ptr, i64`) v? ph?t ??ng ABI v?i `_is_slice` callee/arg; `inout` slice call (writeback c? c?p) v?n fallback `call with inout arguments` c? l? do.
- **Ki?m ch?ng**: test m?i `test_pilot_composites_struct_tuple_array_enum_match_ast` ph? struct l?ng, tuple, array s?a ph?n t?/??c ??ng, array tr? v?/truy?n v?o h?m, struct ch?a array, enum + match, enum truy?n/tr?; IR c? `insertvalue`/`extractvalue`, `llvm.memcpy`, GEP array, tag enum; test `test_pilot_methods_generics_and_slice_views_match_ast` ph? method/generic/slice view v? fallback inout slice; native debug/release AST?pilot kh?p returncode/stdout/stderr. `tests.test_mir_pilot` 11 test OK; nh?m `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations` ? **70 tests OK (84.414s)**.
- **Fallback c?n l?i c? l? do**: `Vec` owned/text/boxed struct/optional box/in-memory enum; slice method kh?c/`slice_first`/`slice_last`; bounded `slice_view`; closure c? capture; parallel/GPU; inout scalar/struct call; c?c builtin ngo?i danh s?ch pilot.
- **V?ng l?p for-each v? `slice.first/last`**: th?m builtin `__iter_item` cho Slice/fixed Array (GEP ph?n t? theo ch? s? v?ng l?p, kh?ng ph?t th?m bounds guard v? v?ng l?p ?? gi?i h?n b?i `lib_len`), v? `slice_first`/`slice_last` tr? `Option[T]` d?ng tr?c ti?p trong alloca ??ch (nh?nh r?ng ghi tag `None`, nh?nh kh?c ghi tag `Some` + payload GEP v?o slot 1 ??ng layout enum); d?ng cho c? `Slice[T]` v? fixed `Array` mi?n ph?n t? l? integer. Test `test_pilot_iteration_and_slice_first_last_match_ast`: native debug/release AST?pilot kh?p; `tests.test_mir_pilot` 12 test OK.

### S?a ng? ngh?a alias b? nh? c?a pilot + benchmark Giai ?o?n 11 m? r?ng

- **Alias gi? tr? in-memory (array/struct/tuple ch?a array)**: ph?t hi?n qua `tests.test_mir_parity::s5_slice_field` (`h.arr.as_mut_slice(); s[0] = x; h.arr[0]`): b?n ??u pilot copy field array v?o local t?m n?n ghi qua slice view kh?ng t?i field g?c (native debug in `3` thay v? `9`). ?? s?a b?ng storage gi?n ti?p cho local in-memory: m?i local in-memory c? `alloca ptr` tr? t?i `alloca d? li?u` (kh?i t?o entry), `addr(lid)` l? ??a ch? storage th?t; `Alias` tr?n ki?u in-memory bind l?i con tr? t?i storage ngu?n (chia s? nh? interpreter), `Copy` v?n `memcpy` (gi? ng? ngh?a value-copy: `let b = a` r?i s?a `a` kh?ng ??i `b`); `GetField`/`GetTuple` tr?n struct/tuple in-memory tr? alias ??a ch? field cho ki?u in-memory (field array), c?n l?y gi? tr? th??ng v?n copy. Native debug/release gi? kh?p AST cho `fld/loc/cp` (`1023`), `s5_slice_field = 9`, to?n b? b?ng parity 318 ca OK.
- **Test h?i quy**: `test_pilot_memory_aliases_and_copy_semantics_match_ast` (alias field, alias local, copy semantics; IR c? `maddr`); `tests.test_mir_pilot` 12 test OK.
- **Ki?m ch?ng t?ng**: `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations tests.test_mir_parity tests.test_prover_math` ? **Ran 78 tests in 154.856s ... OK**.
- **Benchmark Giai ?o?n 11 c?p nh?t** (`bench/phase11_bench.py`, 12 h?m g?m contract, loop/slice, method struct, enum+match, fixed array+for-each+`last()`, function pointer, Vec fallback; ch?y l?i sau s?a alias):
  - check (parse+sema): **304.23 ms**, peak traced **5.49 MB**;
  - sinh IR Python: pilot **408.79 ms / 0.21 MB**, `ir_chars=36071`, **10 h?m `mir`**, 2 fallback (`takes_vec: parameter v type Vec[i64]`, `main: entry point`), analysis_builds 4, 4 certificate entries; AST **312.6 ms / 0.16 MB**, `ir_chars=30740`, 0 analysis build;
  - native clang: debug pilot **752.48 ms** vs AST 646.79 ms; release pilot **517.24 ms** vs AST 515.57 ms; ch?y exe median 5 l?n: debug 16.76 vs 16.94 ms, release 15.05 vs 16.15 ms; k?t qu? native c? b?n l??t kh?p exit code `74` (c?ng m?t k?t qu? ch??ng tr?nh).
  - Nh?n x?t trung th?c: pilot v?n t?n th?m th?i gian sinh IR Python (do th?m MIR lowering/verify/static evidence) v? kh?ng nhanh h?n AST khi bi?n d?ch tr?n ch??ng tr?nh nh?; l?i ?ch l? m?t ngu?n ng? ngh?a/ch?ng ch? v? ph? MIR r?ng h?n (10/12 h?m so v?i tr??c 6/8). ??y l? s? ?o m?t m?y, m?t l?n ch?y, kh?ng suy r?ng.

### M? r?ng nh?m (1)/(4): tham s? `inout` non-slice v? method `mut`

- **H?p nh?t ABI**: `codegen/mir_pilot.py` h? tr? tham s? `inout` cho scalar, struct/tuple theo gi? tr? v? fixed array/struct ch?a array (in-memory):
  - C? hai ph?a d?ng c?ng ABI v?i AST codegen: `ptr noalias %arg_<pid>` cho non-slice; slice `inout` v?n gi? c?p `(ptr, i64)` nh? c?.
  - Callee copy-in t? con tr? v?o local (non-memory), ho?c bind th?ng storage in-memory v?o con tr? caller (array/struct ch?a array); `Return` ghi ng??c (`inout_writebacks`) m?i tham s? `inout` non-memory tr??c khi tr? v?; `Trap` kh?ng ghi ng??c (kh?p ngh?a d?ng ch??ng tr?nh).
  - T?i call site, MIR `Call.inout` ?nh x? `(param_index, caller_local)`; pilot truy?n ??a ch? c?a `caller_local` (kh?ng ph?i local t?m c?a argument) n?n method `mut fn` nh? `p.bump(2)` (MIR t?o b?n copy t?m cho `self`) ghi ??ng v?o `p`. Gate ki?m tra ki?u, mode v? t?nh nh?t qu?n c?a t?ng c?p `inout`; **slice `inout` call** (c?n writeback c? c?p ptr/len) v?n fallback r? r?ng `call with inout slice arguments`.
- **Ki?m ch?ng**: test m?i `test_pilot_inout_scalar_struct_array_method_match_ast` ph? `fn bump(mut y: int)`, `fn bump_p(mut p: P)`, method `mut fn bump`, `fn put(mut a: [int; 3])`; IR c? `ptr noalias %arg_`; native debug/release AST?pilot kh?p (`9331`); `test_pilot_internal_scalar_calls_match_ast` c?p nh?t ca `bump(mut a)` ?i MIR v? ca slice inout v?n fallback. `tests.test_mir_pilot` 13 test OK; nh?m `tests.test_mir_pilot tests.test_mir tests.test_decisions tests.test_architecture tests.test_obligations tests.test_mir_parity tests.test_prover_math` ? **Ran 79 tests in 160.410s ... OK** (ch?y b?ng Python 3.13, ghi log b?ng `*>`).
- **Gi?i h?n c?n l?i**: `inout` slice call (writeback c?p), `inout` function pointer, Vec/closure capture/parallel v?n fallback AST c? l? do.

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
