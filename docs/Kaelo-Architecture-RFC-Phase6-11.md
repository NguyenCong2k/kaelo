# Kaelo — RFC nối tiếp giai đoạn 6–11

Tài liệu gốc: [`Kaelo-Architecture-RFC-43781a2.md`](Kaelo-Architecture-RFC-43781a2.md), tiến độ và bằng chứng: [`ARCHITECTURE_PROGRESS.md`](ARCHITECTURE_PROGRESS.md).
Kiến trúc đích giữ nguyên: **Source → Typed AST → MIR → {Prover, Evidence Verifier, Interpreter, LLVM Codegen} → Decision Reports / Native**.
Không thêm tầng IR mới. Mọi thay đổi phải giữ các oracle độc lập (AST interpreter, MIR interpreter, native debug/release, bộ kiểm chứng bằng chứng, các oracle toán học của prover).

## Nguyên tắc xuyên suốt

1. Một quy tắc ngôn ngữ chỉ có một định nghĩa vận hành.
2. Một bằng chứng được nhiều thành phần dùng chung, nhưng mọi bằng chứng đều có thể bị kiểm chứng lại độc lập.
3. Quyết định bỏ kiểm tra chỉ dựa trên bằng chứng đã xác minh; thiếu bằng chứng thì giữ kiểm tra runtime.
4. Tách rõ ba lớp thông tin: yêu cầu của chương trình, bằng chứng/quy tắc, và quyết định của bản build.
5. Chuyển xong phần nào, đo và kiểm chứng tương đương rồi mới xóa đường cũ trong phạm vi đó.
6. Mỗi giai đoạn có test hồi quy, bằng chứng đo được, tài liệu cập nhật và commit riêng.

## Giai đoạn 6 — Hoàn thiện bằng chứng và báo cáo quyết định

Mục tiêu: khép kín vòng “yêu cầu → bằng chứng → xác minh → quyết định” cho toàn bộ kiểm tra bị bỏ.

- **Hợp nhất nguồn sự thật của bằng chứng**: một cấu trúc `Evidence`/chứng chỉ chung cho `require`, `ensure`, bounds, overflow/shift/div, null/slice guard... thay vì mỗi kiểm tra tự mô tả rời rạc. `mir/bounds_proof.py` mở rộng thành bộ kiểm chứng chứng chỉ theo loại rule, có version.
- **Tách trường báo cáo**: giữ `sema_proof` / `mir_certificate` / `proof` / `outcome` cho từng check; thêm `rule`, `assumptions`, `dependencies`, `source_span`, `scope` (function/loop/branch). Không dùng một cờ `proven` duy nhất.
- **So sánh hai bản build**: so cả chữ ký bằng chứng; báo `proof_lost`, `mir_certification_lost`, `configuration_changed`, `proof_source_changed`, `unmatched` độc lập; hỗ trợ ghép theo `obligation_id` ổn định (structural slot + text hash + rule version). Khi không ghép chắc chắn thì ghi `unmatched`, không đoán.
- **Caching và vòng đời phân tích**: cache CFG/proof key theo hình dạng MIR bất biến; xóa/đổi khi blocks, locals, params hoặc entry đổi; test chứng minh không dùng cache cũ sau khi sửa CFG. Đo thời gian check/build trước–sau.
- **Kiểm chứng tiêu cực**: với mỗi loại bằng chứng có bộ test sửa metadata, xóa rule, đổi version, sửa CFG, chép chứng chỉ sang site khác, thêm đường đổi độ dài/ alias — tất cả phải bị từ chối hoặc hạ xuống unproven và giữ kiểm tra.
- **Tiêu chí nghiệm thu**: không còn trường `proof=proven` cho bằng chứng chưa được kiểm chứng độc lập; mọi ca sửa bằng chứng/báo cáo trong kiểm toán đều có test hồi quy; `kaelo decisions` phân biệt được mất proof thật với đổi cấu hình ở cả Debug/Debug, Release/Release, Debug/Release, `--keep-contracts`, `--fast`, indirect call và đổi độ dài.

## Giai đoạn 7 — Contract, prover và phân tích dùng MIR

Mục tiêu: giảm nơi phải sửa khi thêm/đổi luật ngôn ngữ và tránh hai định nghĩa ngữ nghĩa.

- **Contract trên MIR**: lower `require`/`ensure`/`old()`/quantifier thành MIR chuẩn (CFG + trap + snapshot), gắn `obligation_id` ổn định; MIR interpreter và LLVM codegen dùng cùng lowering thay vì codegen tự dựng lại từ AST.
- **Prover đọc MIR**: chuyển dần phân tích điều kiện/ vòng lặp/ số học sang dữ liệu MIR (hoặc facts do MIR sinh), giữ biểu thức hợp đồng cấp nguồn cho giải thích/editor và oracle toán học độc lập.
- **Một nguồn cho luật kiểm tra**: `core/ops.py`/spec mô tả vai trò, kiểu, điều kiện cần kiểm tra, cách lower sang MIR; validator/builtins/verifier/codegen đọc spec thay vì lặp bảng tay. Phần quy tắc phức tạp giữ trong hàm riêng nhưng có tham chiếu rule id/version.
- **Bằng chứng và quyết định trong build**: `ContractPlan` mở rộng thành kế hoạch quyết định theo từng obligation/check, giải thích được lý do `kept/removed/hoisted/conditional_fast_path/disabled_by_configuration`.
- **Tiêu chí nghiệm thu**: thêm một builtin/rule kiểu mới chỉ sửa một nơi định nghĩa + handler đích máy; prover cho cùng kết quả trên corpus hiện có và trên MIR facts; không làm yếu `require`/`ensure`/`old()`; test đối chiếu AST interpreter ↔ MIR ↔ native vẫn khớp.

## Giai đoạn 8 — Mở rộng MIR → LLVM

Mục tiêu: mở rộng vùng phủ MIR→LLVM theo từng nhóm hàm nhỏ, có kiểm chứng và đường fallback rõ ràng.

- Thứ tự nhóm đề xuất: (1) call nội bộ đơn giản, (2) struct/enum/tuple và giá trị composite, (3) `Vec`/slice method và fixed array, (4) method/closure/function pointer, (5) contract trapping/ensure, (6) parallel/GPU vẫn fallback AST cho tới khi có thiết kế đồng thời phù hợp.
- Mỗi nhóm phải giữ nguyên ABI ký hiệu/tham số với AST codegen, quy tắc copy/move/drop, thứ tự hiệu ứng, loại lỗi, thông báo và vị trí dừng.
- MIR gate phải toàn phần: sau khi nhận một hàm, không có fallback nửa chừng; mọi ca ngoài phạm vi ghi lý do vào `mir_pilot`/báo cáo.
- **Tiêu chí nghiệm thu**: bảng 3 chiều AST/MIR/native debug+release mở rộng cho từng nhóm; thêm test đối chiếu “hàm đủ điều kiện đi MIR” và “hàm ngoài phạm vi fallback có lý do”; không có khác biệt về giá trị/ký ức/lỗi/vị trí dừng trên bộ kiểm thử; đo số hàm/thao tác qua MIR tăng có kiểm soát.

## Giai đoạn 9 — Debug metadata, diagnostics, source mapping

Mục tiêu: chẩn đoán và debug ngang nhau trên cả đường AST và MIR.

- Gắn `source_span`/`source_node` tối thiểu cho từng instruction/terminator cần báo lỗi/vị trí dừng (không chép cả AST vào mỗi lệnh); dùng bảng per-function cho phần lớn metadata.
- Phát `!dbg` (subprogram, lexical scope, location, variable) cho hàm MIR pilot tương đương AST; ít nhất giữ đúng line/column cho `stop_at`, trap và `panic`.
- Diagnostics từ verifier/evidence/pilot phải nêu rule id, function, site, lý do và gợi ý; không lộ chênh lệch giữa AST và MIR.
- **Tiêu chí nghiệm thu**: test so khớp trap message + file/line/column giữa AST và MIR native; debugger step tối thiểu qua hàm pilot; không còn hàm đủ điều kiện thiếu debug metadata trong phạm vi được công bố.

## Giai đoạn 10 — Xóa codegen AST trùng lặp đã được MIR thay thế

Mục tiêu: một đường production cho mỗi phạm vi đã chứng minh tương đương.

- Chỉ xóa phần AST codegen khi: (a) nhóm hàm tương ứng luôn đi MIR, (b) không còn ca fallback trong phạm vi, (c) test tương đương native + verifier + oracle độc lập bao phủ, (d) đường AST không còn được test/oracle cần (giữ oracle bằng interpreter/test riêng).
- Theo dõi số lần quay về AST (`made["mir_pilot"]`) trong test/corpus; xóa dần từng nhánh (bounds check, toán tử, vòng lặp, struct...) sau khi đã đủ điều kiện.
- Giữ AST interpreter cho `run`, `trace`, `autotest` và oracle độc lập; không xóa nếu còn phụ thuộc thực tế.
- **Tiêu chí nghiệm thu**: diff xóa code thật; full test xanh; không tăng fallback/khác biệt hành vi; báo cáo rõ phần nào đã xóa và phần nào còn phải giữ.

## Giai đoạn 11 — Tối ưu thời gian biên dịch, bộ nhớ và hiệu năng thực thi

- Đo trên cùng máy/đầu vào/cờ: check, build debug/release, thời gian chạy, bộ nhớ, số lần phân tích CFG/proof, cache hit, tỷ lệ hàm qua MIR vs AST.
- Tối ưu có bằng chứng: cache phân tích MIR không đổi, tránh lower/verify lặp lại, gộp pass, giảm cấp phát/lưu trữ tạm; không đánh đổi tính đúng đắn hoặc bỏ qua verifier.
- Không tuyên bố tối ưu đã được kiểm chứng nếu chưa có bộ kiểm tra độc lập cho phép tối ưu đó; mọi quyết định bỏ kiểm tra phải có bằng chứng và lý do.

## Ghi chú thực thi

- Mỗi giai đoạn bắt đầu bằng quét mã nguồn hiện tại và test baseline, cập nhật `ARCHITECTURE_PROGRESS.md` với quyết định, bằng chứng lệnh/test, giới hạn.
- Không giữ hai đường production trùng lặp lâu dài; khi mở rộng MIR phải giảm dần codegen AST tương ứng ở giai đoạn 10 sau khi có đủ bằng chứng.
- Nếu phát hiện RFC mâu thuẫn thực tế, ghi rõ lý do điều chỉnh và giữ nguyên các nguyên tắc trên.
