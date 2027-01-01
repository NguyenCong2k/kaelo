# Kaelo | Kiểm toán cú pháp và bàn giao lượt sửa kế tiếp

Mốc [19fda499545c7669c890bc7bf1292073db4a5ef3](https://github.com/NguyenCong2k/kaelo/commit/19fda499545c7669c890bc7bf1292073db4a5ef3). So với [3819840](https://github.com/NguyenCong2k/kaelo/compare/3819840...19fda49) có 17 commit. Trong lúc rà soát, bản [0ec5324](https://github.com/NguyenCong2k/kaelo/commit/0ec5324) bổ sung sort mảng cố định và bản 19fda49 bổ sung thông tin debug. Đã tái lập cả hai mốc từ 3819840 và đối chiếu mã blob của các file thay đổi với GitHub. Không sửa repository.

**Quyết định đề xuất** — giữ phong cách bề mặt của Kaelo, hoãn đóng băng đặc tả. Sửa hai sai lệch codegen trước, sau đó xử lý các cú pháp có thể âm thầm chạy khác ý người viết. Không cần thêm IR hay hệ thống quản trị.

## Lệnh giao Codex

```text
/goal
Tại HEAD hiện tại của NguyenCong2k/kaelo, đọc ARCHITECTURE.md, tiến độ RFC và báo cáo này.
Nếu HEAD đã đi xa hơn 19fda49, so diff và tái hiện từng lỗi. Không ghi đè công việc đang chạy.
Thực hiện một lượt ổn định cú pháp và codegen, theo thứ tự A → B → C ở dưới.
Mỗi lỗi phải có ca hồi quy thất bại trước khi sửa và đối chứng hợp lệ sau khi sửa.
Dùng cơ chế có sẵn, giữ oracle độc lập. Không thêm IR, không mở rộng backend sang tính năng mới.
Không ép viết một dòng. Không âm thầm đổi nghĩa chương trình cũ. Với cú pháp mơ hồ,
báo vị trí và đưa cả hai cách viết rõ nghĩa. Ghi chú thay đổi tương thích trong GUIDE.
Chạy test theo từng nhóm, sau đó chạy full gate trên LLVM 22. Đối chiếu kết quả cụ thể,
thứ tự hiệu ứng, đường codegen, cảnh báo LLVM và metadata còn lại sau khi LLVM đọc IR.
Commit riêng từng nhóm. Báo SHA, lệnh, số ca, giới hạn, phần chưa làm và lý do.
Dừng khi hết lượt này. Không tự đánh dấu hoàn tất toàn bộ RFC 6–11.
```

Bộ kèm theo Kaelo-Probes-19fda49.zip chứa mã nguồn thử và kết quả quan sát. Các mã như scope16 tra trong results/core.jsonl, các mã extra và fn_cba tra trong results/extended.jsonl. Chuyển ca quan trọng vào test sẵn có. Không sao chép toàn bộ bộ thử vào compiler.

## A. Sửa hai hồi quy trên đường MIR → LLVM

### A1 · P0 · Chọn sai hàm runtime cho Array.sort()

[Gate](https://github.com/NguyenCong2k/kaelo/blob/19fda49/codegen/mir_pilot.py#L417-L430) chấp nhận cả số nguyên 8 và 16 bit. [Emitter](https://github.com/NguyenCong2k/kaelo/blob/19fda49/codegen/mir_pilot.py#L1170-L1176) tự mã hóa kind, trong khi [runtime](https://github.com/NguyenCong2k/kaelo/blob/19fda49/runtime/runtime.c#L1039-L1043) chỉ chọn bước 4 hoặc 8 byte. [Đường AST](https://github.com/NguyenCong2k/kaelo/blob/19fda49/codegen/containers.py#L154-L162) giới hạn theo [NUMBERS](https://github.com/NguyenCong2k/kaelo/blob/19fda49/sema/facts/natural.py#L9). Thử 10 kiểu × 2 profile × 2 target. Cả 16 tổ hợp của i8, u8, i16, u16 đều đi vào sort_numbers ở pilot. AST dùng đường tổng quát. Đây là bất nhất về kích thước phần tử đã xác nhận ở IR. Chưa chạy các binary tương ứng.

**Sửa tối thiểu.** Chặn kiểu chưa được runtime hỗ trợ ngay tại gate để cả hàm dùng AST, ghi lý do. Dùng chung quyết định chọn kiểu và cách tính kind với codegen/glue.py. Xem xét isize riêng theo ABI, vì AST cũng đang chọn đường khác nhưng đây là kiểu 64 bit trên hai target đã thử. Không kết luận isize có cùng lỗi kích thước với i8.

**Nghiệm thu.** Kiểm tra IR thực tế của từng hàm. Sau khi gate đúng mới chạy native, so toàn bộ mảng với đáp án độc lập cho tăng, giảm, lặp, số âm, cực trị, mảng trong struct và tham số mut. Cả hai profile, cả hai target. Không sửa bằng cách tắt toàn bộ pilot. Dùng sort_ir.py làm phép đo lại.

### A2 · P1 · Mọi tham số đều có số thứ tự 1

[debug_info.py](https://github.com/NguyenCong2k/kaelo/blob/19fda49/codegen/debug_info.py#L92-L98) nhận bool và luôn phát arg: 1. [mir_pilot.py](https://github.com/NguyenCong2k/kaelo/blob/19fda49/codegen/mir_pilot.py#L877-L907) truyền phép kiểm tra thành viên. Với hàm sau, ba tham số đều được ghi là tham số thứ nhất.

```kaelo
fn area(width: int, height: int, depth: int) -> int {
  let n = width * height
  n + depth
}
```

LLVM 19 báo “conflicting debug info for argument”, sau đó “ignoring invalid debug info”. Sau khi đọc lại IR, còn 0 mục DILocalVariable. Chỉ sửa số thứ tự trong IR tạm thành 1, 2, 3 thì giữ đủ 4 mục, gồm cả n. Hàm hai tham số cũng từ 0 lên 2. Nếu tham số đầu là slice bị bỏ qua thì index đứng thứ hai vẫn cần số 2. Đây là kết quả trên LLVM 19, chưa xác nhận thông báo tương ứng trên LLVM 22.

**Nghiệm thu.** Tính số thứ tự một lần từ danh sách tham số nguồn trước khi bỏ qua biến không hỗ trợ. Biến cục bộ không có arg. Thử 1, 2, 3 tham số, slice đứng đầu, mut và hai biến trùng tên ở hai phạm vi. Kiểm cả cảnh báo lẫn metadata sau llvm-as → llvm-dis trên toolchain dự án. Build thành công hoặc IR đầu vào chứa !dbg chưa đủ. Chạy debug_ir.py.

## B. Những ca cần sửa trước khi chốt cú pháp

### B1 · Dấu trừ đầu dòng và biểu thức bị bỏ quên

```kaelo
fn f() -> int {
  let width = 1200
  let side = 18
  let inside = width
    -side
  inside
}
```

Chỉ thêm một khoảng trắng thành `- side` đổi kết quả từ 1200 sang 1182. Cả hai qua check. [begins_line](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/expressions.py#L111-L113) nhìn khoảng cách sau dấu. [Kiểm tra biểu thức thừa](https://github.com/NguyenCong2k/kaelo/blob/19fda49/sema/types/stmts.py#L380-L386) bỏ sót Unary. Ca g() xuống dòng -2 ở cuối hàm cũng đổi từ -2 thành 8 khi g trả 10. Kiểm tra biểu thức thừa riêng lẻ sẽ không bắt được ca cuối này.

**Quy tắc đề xuất.** Khi dòng trước có thể kết thúc, dòng sau cũng có thể là phép trừ tiếp hoặc một giá trị âm độc lập, từ chối cả hai cách tách mơ hồ ngoài ngoặc. Đưa hai cách sửa cụ thể. Viết `width -` rồi xuống dòng, hoặc `(width` rồi xuống dòng `- side)`. Nếu muốn trả số âm, dùng `return -side` hoặc đặt ở đầu khối có ngữ cảnh rõ. Giữ `-1 =>` trong match, `else { -1 }`, và giá trị âm trong danh sách. Xử lý riêng dấu | mở closure và dấu & theo văn phạm. Không lấy số dấu cách để đoán ý nghĩa. Không tự sửa chương trình cũ sang phép tính khác. Kiểm extra35–42, extra60–61 và ba dòng VALUE.

### B2 · Thứ tự hiệu ứng của đối số có tên

```kaelo
fn bump(mut x: int) -> int {
  x += 1
  x
}

fn pair(a: int, b: int) -> int { 10 * a + b }

fn f() -> int {
  var x = 0
  pair(b: bump(mut x), a: bump(mut x))
}
```

Theo nguyên tắc trái sang phải trong [GUIDE](https://github.com/NguyenCong2k/kaelo/blob/19fda49/docs/GUIDE.md#L102), b nhận 1 và a nhận 2 nên kết quả là 21. Thực tế cả AST và MIR trả 12. [sema/forms/arguments.py](https://github.com/NguyenCong2k/kaelo/blob/19fda49/sema/forms/arguments.py#L15-L45) sắp biểu thức theo tham số khai báo trước khi thực thi. Thử đủ 6 hoán vị a,b,c cho mỗi họ. Hàm, method và enum mỗi nhóm lệch 5/6. Struct đúng 6/6. Đảo c,b,a cho 123 ở ba nhóm đầu và 321 ở struct. Sáu ca generic bị từ chối với “unsupported expression NamedArg”, cần chẩn đoán rõ nếu chưa hỗ trợ.

**Sửa.** Tách thứ tự đánh giá khỏi vị trí truyền. Đánh giá đúng một lần theo thứ tự viết, rồi gán kết quả vào đúng tham số. Với mut phải giữ vị trí gốc và thời điểm tính chỉ số, tránh copy làm mất cập nhật. Kiểm named, positional, default, method receiver, struct, enum và tình huống đối số trước dừng, đối số sau chưa được chạy. Không viết bốn bản sửa ở bốn backend.

### B3 · Closure tách tuple thay nhầm tên ở scope con

```kaelo
fn f() -> int {
  let v = [(2, 3)]
  v.map(|(x, y)| [8].map(|x| x + y).sum()).sum()
}
```

Kết quả là 5. Chỉ đổi tên x bên trong thành z và đổi lần sử dụng của nó thì ra 11. Ví dụ `let x = 8` trong thân closure cũng cho 5, còn tách tuple thủ công bằng let thì ra 11. Đây là lỗi đổi tên biến cục bộ làm thay đổi nghĩa. Xem [closure](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/expressions.py#L383-L410) và [fresh](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/base.py#L137-L149).

**Sửa.** Tận dụng cơ chế khai báo và tách tuple sẵn có hoặc thay thế theo binding. Không thay mọi Var chỉ dựa trên tên. Kiểm scope16–20, extra48–49. Từ chối binding lặp trong cùng mẫu như |x,x|, |(x,x)|. Với match (x,x), phải có quy tắc rõ thay vì im lặng lấy giá trị sau. Cho phép nhiều dấu _ theo quy tắc bỏ qua.

### B4 · Tên cục bộ che mất module sau khi ra khỏi khối

`math.PI as int` cho 3. Thêm `if true { let math = 1 }` trước đó làm câu sau báo E205. Cũng tái hiện với tham số closure và biến vòng for. Xem [quản lý local](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/statements.py#L20-L30) và [phân giải module](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/expressions.py#L447-L462). Khôi phục binding ở đúng ranh giới block, closure, nhánh match, for, if let. Đừng làm mất biến của scope ngoài hoặc cho binding xuất hiện trong biểu thức khởi tạo của chính nó. Kiểm scope9–12, extra15–17 và module import có alias.

### B5 · Dấu và thuộc tính bị bỏ qua

- [pattern_number](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/patterns.py#L74-L81) đọc dấu âm nhưng trả mã ký tự dương. `match 65 { -'A' => 1, _ => 0 }` trả 1. Biểu thức đơn `-'A'` lại bị từ chối do u8. Dùng cùng luật literal cho pattern, kể cả hai đầu range. Kiểm pattern0–3.
- [parser.program](https://github.com/NguyenCong2k/kaelo/blob/19fda49/syntax/parser.py#L63-L77) đọc attrs nhưng không chuyển tiếp cho const, enum và interface. `@nonsense const SIZE = 3`, `@test enum E { A, B }` và `@gpu enum E { A }` qua check. Báo lỗi tại thuộc tính chưa hỗ trợ cho loại khai báo đó. Đối chiếu extra0–7 với fn và struct.
- `v[1..=]` và `v[1..]` đều được nhận như nhau. Nên yêu cầu cận trên sau ..=, hoặc ghi rõ nếu cố ý cho phép. Ca slice0–3, extra57.
- `let x: int? = None` rồi `-x ?? 7` cho -7. Với quy tắc hiện tại unary bao ngoài phép lấy mặc định. GUIDE nói dùng ngoặc khi kết hợp ?? với toán tử khác. Chọn cách viết tường minh `-(x ?? 7)`, đồng thời giữ `x ?? -7` hợp lệ. Đây là đề xuất đặc tả, không phải lỗi số học.

## C. Chốt trải nghiệm viết code trong phạm vi hẹp

1. Giữ 2 dấu cách, ngoặc nhọn, let/var, mut, biểu thức cuối, contract theo dòng, chuỗi method bắt đầu bằng dấu chấm. Giá trị sau return hoặc fail bắt đầu cùng dòng, có thể mở ngoặc để trải nhiều dòng. Không bắt dấu nối dòng, không đặt giới hạn cứng số ký tự.
2. Dùng chung quyết định phân tách câu lệnh giữa parser và formatter. Khi còn thiếu toán hạng, cho phép tiếp dòng. Trong ngoặc cho phép ngắt giữa các thành phần. Cho phép dấu chấm, and, or tiếp dòng khi đã rõ ngữ cảnh. Ghi rõ vị trí được ngắt với ?? và dấu gán. Không cắt bên trong token.
3. [fmt.gap](https://github.com/NguyenCong2k/kaelo/blob/19fda49/tools/fmt.py#L146-L159) gộp `int? ?` thành `int??` khiến formatter báo E101 dù check chấp nhận nguồn. File gốc còn nguyên. Giữ ranh giới token hoặc chuẩn hóa về `(int?)?` sau khi so AST. Kiểm nested0–2 và thử fmt hai lần.
4. Căn thân if khác mức với điều kiện dài. Giữ comment giữa điều kiện cùng cấp phần nó chú thích. Nếu điều kiện nhiều dòng có thể đặt { riêng ở cấp if. Dòng tiếp của require phải sâu hơn require. Tách các câu lệnh độc lập viết sát nhau khi parser đã xác định chắc chắn ranh giới. Kiểm extra26–32, extra39–42. Mốc 100 ký tự chỉ là gợi ý. Không tự ngắt chuỗi, literal hay biểu thức có thể đổi nghĩa.
5. Cải thiện lỗi cho tên ngữ cảnh như lock, unsafe, implies. Tên Price dùng làm biến mảng hiện qua khai báo nhưng Price[0] bị đọc như kiểu. Chọn quy tắc phân giải nhất quán hoặc báo từ khai báo. Kiểm chênh lệch chữ Việt ghép sẵn và dấu tổ hợp. Chưa tự chuẩn hóa tên khi chưa có quy ước về trùng tên.
6. Sửa phần chữ Việt đã biến thành dấu hỏi trong docs/ARCHITECTURE_PROGRESS.md bằng bản gốc hoặc viết lại theo bằng chứng. Không thể phục hồi chữ đã mất chỉ bằng lưu lại UTF-8.

## Nghiệm thu và giới hạn

| Phép kiểm | Kết quả quan sát |
|---|---|
| 254 ca tự viết | 196 trả giá trị, 5 dừng, 53 bị từ chối. AST và MIR khớp giá trị hoặc trạng thái dừng ở 201 ca được nhận. Cùng dùng chung frontend nên có thể cùng sai. |
| Độ ưu tiên | 169 tổ hợp số và bit, 72 tổ hợp logic, khớp bộ tính tham chiếu. Bộ số dùng giá trị nhỏ dương, chưa phủ tràn và số âm. |
| 494 biến thể của 20 chương trình | 473 được nhận, 21 bị từ chối. 3 đổi kết quả, đều liên quan dấu trừ đầu dòng. |
| tests/cases | 575 ca được chấp nhận, 371 ca bị từ chối với mã dự kiến. |
| Định dạng | 121 tệp, 37 đoạn hướng dẫn, 575 ca hợp lệ giữ AST theo bộ so của fmt và ổn định ở lần hai. Các nhóm có giao nhau. |
| 44 thử nghiệm CLI tại 0ec5324 | 36 chạy được, 8 bị từ chối. 36 kết quả giữ nguyên sau lượt fmt, trong đó nested2 bị fmt từ chối và giữ file cũ. |
| Độ phủ 454 hàm tại 19fda49 | 362 hàm MIR ở release và 360 ở debug. Mốc 3819840 là 330 ở mỗi chế độ. Đây là đo đường sinh IR trên bảng test. |
| Quét AST và MIR tại 0ec5324 | 668 khớp, 41 ngoài phạm vi. Không so lịch đa luồng hay mọi chi tiết lỗi. |

Kiểm tra cũ về phân tích CFG lười, backend_changed và debug/debug đã qua các ca tương ứng. Giai đoạn 7 mới dùng MIR facts cho một phần danh tính và điểm gọi. [contracts.py](https://github.com/NguyenCong2k/kaelo/blob/19fda49/tools/proof/contracts.py#L108-L123) tính mir_call_matches nhưng không dùng kết quả trả về tại chỗ này. Chưa có căn cứ coi đó là xác nhận độc lập của lời gọi. Giai đoạn 10 vẫn còn AST fallback hợp lệ. Tiếp tục giữ các đường đối chứng.

Môi trường kiểm toán thiếu Clang 22. Dùng khai báo runtime từ cache để sinh và đọc IR. Kiểm tra metadata riêng bằng thư viện LLVM 19. Không tuyên bố đã kiểm chứng native trên hai nền tảng. Rerun run.py và ma trận IR trên 19fda49 cho kết quả trùng mốc 0ec5324. Các phép đo này không bao phủ mọi chương trình, FFI, parallel hoặc GPU.

**Điểm dừng của lượt sửa.** Các ca A và B có test theo kết quả mong đợi độc lập, không chỉ so hai backend. Soát thay đổi cú pháp cũ, bổ sung ví dụ vào GUIDE. Chạy test kiến trúc, MIR, decision, thứ tự hiệu ứng, formatter và LSP. Cuối cùng chạy python -B tests/run_tests.py -j 4 với LLVM 22. Báo riêng những phần nhóm C chưa thực hiện. Không đánh đổi tính đúng đắn để nâng tỷ lệ hàm đi MIR.
