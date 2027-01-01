# Kaelo · Chốt cách viết trước khi đóng băng cú pháp

Rà theo [main tại cca609e](https://github.com/NguyenCong2k/kaelo/commit/cca609ea1088b30952f7969e4f75784ba5a2dcec). Tài liệu này bổ sung cho [đợt kiểm toán 19fda49](https://github.com/NguyenCong2k/kaelo/blob/9029be79d41ea38709301df411bd6cd955516f1d/docs/audit/19fda49/Kaelo-Audit-19fda49.md). Các kết quả dưới đây là quan sát trước khi sửa. Các quy tắc đề xuất cần được kiểm chứng về tương thích. Chưa thay đổi mã nguồn hay goal đang chạy.

**Đề xuất quyết định** — Giữ hình thức hiện tại của Kaelo. Chưa đóng băng đặc tả. Một người đọc phải đoán đúng kết quả khi nhìn mã, xuống dòng theo cấu trúc và dán lại kiểu mà trình soạn thảo hiển thị. Dùng cùng quy tắc cho mã do người và AI viết.

Khi kết thúc rà soát, [9669986](https://github.com/NguyenCong2k/kaelo/compare/cca609e...9669986) bổ sung một commit đổi ba tệp codegen và test MIR pilot. Không có thay đổi parser, sema, formatter hay LSP trong diff này. Số liệu vẫn được ghi theo cca609e.

## 1. Một ví dụ làm chuẩn

Hai tủ rộng 1.200 và 1.600 mm, mỗi bên một tấm 18 mm. Tổng chiều rộng lọt lòng bằng 1.164 + 1.564 = 2.728 mm. Giả định kích thước đầu vào hợp lệ. Kiểm tra dữ liệu nhập thực tế bằng nhánh báo lỗi rõ ràng trước khi gọi hàm có điều kiện đầu vào.

```kaelo
fn inside_width(width: int, side: int) -> int
  require side > 0
  require width > 2 * side
{
  width - 2 * side
}

fn total_inside_width() -> int {
  let widths = [1200, 1600]
  widths
    .map(|w| inside_width(width: w, side: 18))
    .sum()
}
```

Đã chạy hàm total_inside_width bằng trình thông dịch AST và MIR. Cả hai trả 2728. Bản gọi theo vị trí và bản vòng lặp dưới đây cũng trả 2728. Formatter giữ nguyên cả ba.

```kaelo
fn total_inside_width() -> int {
  let widths = [1200, 1600]
  var total = 0
  for width in widths {
    total += inside_width(width, 18)
  }
  total
}
```

Dạy vòng lặp trước. Dùng chuỗi phương thức khi mỗi bước chỉ làm một việc và có thể đọc từ trên xuống. Khi có nhiều nhánh, thay đổi dữ liệu hoặc dừng sớm, vòng lặp thường rõ hơn. Formatter không tự đổi giữa hai cách.

## 2. Quy ước mặc định cho GUIDE, ví dụ và công cụ

| Tình huống | Cách viết ưu tiên | Giới hạn |
|---|---|---|
| Tên | Biến và hàm dùng snake_case, kiểu và biến thể dùng PascalCase, hằng dùng UPPER_SNAKE_CASE | Đây là phong cách. Không để đổi hoa/thường âm thầm biến phép lấy chỉ số thành tham số kiểu. Phân giải theo khai báo hoặc chẩn đoán ngay. |
| Khai báo | Mặc định let, dùng var khi gán lại. Suy kiểu cục bộ khi rõ, ghi kiểu ở tham số và kết quả hàm | Giữ mut ở chỗ khai báo và truyền tham số thay đổi. Với mut fn, công cụ cần hiển thị rõ phương thức thay đổi self. |
| Thân hàm | Biểu thức cuối cho kết quả chính, return để thoát sớm. Một câu lệnh độc lập mỗi dòng | Cho phép hàm một biểu thức và guard ngắn nằm một dòng. Tách khi có nhiều hành động. |
| Gọi hàm | Gọi theo vị trí nếu đọc tên đã đủ. Dùng tên đối số cho nhiều số cùng kiểu hoặc cờ dễ nhầm | Không tự đảo thứ tự hoặc tự chèn tên vào mã cũ. Tính đúng một lần từ trái sang phải theo thứ tự viết. |
| Kiểu và dữ liệu | Dùng [T] cho danh sách, [T; N] cho mảng cố định, Slice[T] cho góc nhìn dữ liệu. Tuple cho nhóm nhỏ cục bộ, struct cho trường mang ý nghĩa lâu dài | Giữ Map[K, V], Set[T] và cú pháp generic đang có. Dạy riêng khác biệt giữa truy cập chỉ số và đối số kiểu. |
| Điều kiện | if cho nhánh đơn giản, match cho biến thể hoặc nhiều trường hợp. Dùng and, or, not | Dùng ngoặc khi trộn toán tử dễ đọc nhầm. Không thêm toán tử ba ngôi. |
| Vòng lặp | for x in xs lấy phần tử, for i, x in xs lấy chỉ số và phần tử, for (a, b) in pairs tách cặp | Giữ chẩn đoán khi dùng dạng tách cặp với danh sách số. Không tự bỏ ngoặc. |
| Vắng giá trị và thất bại | T? cho có thể thiếu, T or E cho thất bại có lý do. Dùng x? để truyền tiếp, x ?? fallback cho giá trị mặc định | Dùng if let khi chỉ cần nhánh có giá trị, let … else khi cần thoát sớm, match khi phải xử lý nguyên nhân. Không biến mọi lỗi thành 0. |
| Dữ liệu thay đổi | Ưu tiên tên mô tả cho giá trị trung gian. Khai báo trùng tên ở phạm vi con phải được phân giải nhất quán | Đổi tên biến cục bộ đúng phạm vi phải giữ nghĩa. Kiểm tra cả closure, match, for, import và gợi ý trình soạn thảo. |
| Hàm dài và hợp đồng | Danh sách tham số dài mỗi dòng một mục. Giữ kiểu kết quả cạnh dấu đóng khi vừa. Mỗi require, ensure một dòng, dòng tiếp sâu hơn | Dùng uses theo cú pháp có sẵn. Đặt dấu mở thân hàm trên dòng riêng sau hợp đồng. Không đổi thứ tự điều kiện hay hiệu ứng. |
| Module và tính năng chuyên sâu | Giữ import có alias, pub, interface, generic, @test. Đặt ví dụ FFI, GPU, parallel, lock và quản lý tài nguyên trong phần nâng cao | Áp dụng nguyên tắc ngắt dòng chung. Không tự di chuyển lệnh qua biên khối, defer, lock hay unsafe. Chưa kiểm thử runtime cho các nhóm chuyên sâu trong lượt này. |

## 3. Xuống dòng mà không đổi nghĩa

Phân biệt ba việc. Parser quyết định nguồn hợp lệ. Formatter chỉ chọn cách trình bày tương đương. Trình soạn thảo và tài liệu phải mô tả đúng hai việc đó.

| Vị trí | Quy tắc đề xuất |
|---|---|
| Sau dấu mở ngoặc, dấu phẩy, dấu gán, toán tử còn thiếu vế phải | Cho tiếp dòng. Với biểu thức toán học dài, ưu tiên đặt toán tử cuối dòng hoặc bao ngoặc cả biểu thức. |
| Đầu dòng là dấu chấm, and, or | Cho tiếp nếu còn biểu thức phù hợp. Căn các bước của chuỗi cùng cấp. |
| Sau return hoặc fail | Bắt đầu giá trị ngay trên dòng đó, có thể mở ngoặc rồi xuống dòng. Giữ return trống trong hàm không trả giá trị. |
| Giữa tên và dấu gọi, lấy chỉ số hoặc hậu tố | Giữ cùng dòng ngoài ngoặc. Khi dài, ngắt sau dấu mở. Không tự ghép hai câu lệnh hợp lệ. Báo lỗi khi phần sau trở thành giá trị thừa vô nghĩa. |
| Dấu trừ đầu dòng | Nếu hai cách hiểu đều hợp lệ ngoài ngoặc, báo vị trí mơ hồ và nêu hai cách viết. Không dựa vào dấu cách sau dấu trừ. Giữ số âm ở đầu nhánh, danh sách và mẫu match. |
| Dấu ?? và biểu thức pha toán tử | Ưu tiên ngắt sau ??, thêm ngoặc khi kết hợp với toán tử khác theo quy tắc của GUIDE. Phân biệt -(x ?? 7) và x ?? -7. |
| Điều kiện dài, danh sách và chú thích | Mỗi điều kiện tiếp theo cùng cấp. Nếu điều kiện kéo dài, đặt dấu mở khối ở cấp if để phân biệt thân. Giữ chú thích cạnh ý nó giải thích. Dấu phẩy cuối chỉ áp dụng nơi đã xác nhận không đổi cấu trúc. |

**Thứ tự xử lý trong fmt** — Giữ các điểm ngắt hợp lý người viết đã chọn. Tách câu lệnh và nhánh độc lập trước. Với dòng quá dài, thử tách theo nhóm ngoài cùng như tham số, lời gọi, trường dữ liệu hoặc chuỗi phương thức, sau đó mới xét nhóm con. Không tháo rời biểu thức ngắn chỉ vì nó nằm trong lời gọi dài. Mốc 100 ký tự là gợi ý. Không cắt tên, literal, chuỗi hoặc chú thích. Khi không có chỗ ngắt an toàn, giữ nguyên dòng. Không bổ sung cờ phong cách mới.

Đây là thay đổi hành vi có chủ đích so với [GUIDE](https://github.com/NguyenCong2k/kaelo/blob/cca609e/docs/GUIDE.md#L778) và [fmt](https://github.com/NguyenCong2k/kaelo/blob/cca609e/tools/fmt.py#L1) vốn giao điểm ngắt cho tác giả. Phải cập nhật tài liệu và kiểm tra mức thay đổi khi định dạng cả kho. Chạy thử trên bản sao, không trộn một đợt định dạng hàng loạt vào bản sửa lỗi.

## 4. Bằng chứng cần thêm vào nhóm B và C

### Bổ sung B1 · Dấu mở ngoặc vuông tách khỏi tên

```kaelo
fn f() -> int {
  let v = [[1, 2, 3], [4, 5]]
  let row = v
    [0]
  row.len as int
}
```

AST và MIR đều trả **2**. Viết cùng dòng `let row = v[0]` cho **3**. Viết `v[` rồi xuống dòng trước 0, hoặc đặt cả biểu thức trong ngoặc tròn, đều cho 3. Dạng đầu gán cả v vào row rồi tạo một danh sách [0] bị bỏ đi. Formatter chạy hai lần ổn định nhưng không phát hiện ý định này.

Xem [postfix](https://github.com/NguyenCong2k/kaelo/blob/cca609e/syntax/expressions.py#L132) và [biểu thức bị bỏ quên](https://github.com/NguyenCong2k/kaelo/blob/cca609e/sema/types/stmts.py#L372). Đề xuất chẩn đoán dạng giá trị thừa trên, chỉ đúng vị trí và gợi ý v[0]. Không nối mọi dấu [ đầu dòng. Thử riêng biểu thức cuối trả danh sách, danh sách có hiệu ứng và cách bỏ giá trị có chủ ý trước khi mở rộng luật.

### Bổ sung B5 · Tuple một phần tử

`let p: (int,) = 18` được chấp nhận như int. `let p = (18,)` rồi dùng `p.0` bị từ chối. Cách viết `let (item,) = (18,)` cũng bị từ chối. [Parser kiểu](https://github.com/NguyenCong2k/kaelo/blob/cca609e/syntax/types.py#L36) và [parser biểu thức](https://github.com/NguyenCong2k/kaelo/blob/cca609e/syntax/expressions.py#L328) đang xử lý khác nhau.

Đề xuất tối giản là giữ (x) để nhóm, tuple từ hai phần tử, báo lỗi có hướng sửa cho dạng một phần tử sau khi kiểm tra tương thích. Nếu dự án đã cam kết tuple một phần tử thì triển khai nhất quán ở kiểu, biểu thức, mẫu và truy cập. Tuyệt đối không áp dụng quy tắc này cho f(x,) và [x,].

### Bổ sung C · Kiểu mà trình soạn thảo hiển thị phải dán lại được

Thử qua textDocument/hover trên khai báo `fn read(item: T) -> int { 1 }`. Thay T bằng các kiểu dưới đây. Cả bảy nguồn gốc đều không có chẩn đoán. Dán chữ ký nhận được, thêm lại thân hàm và kiểm tra kiểu của tham số.

| Đã viết | Hover hiển thị | Kết quả khi dán lại |
|---|---|---|
| `(fn(int) -> int)?` | `fn(int) -> int?` | Từ hàm có thể vắng thành hàm trả số có thể vắng |
| `(fn(int) -> int) or str` | `fn(int) -> int or str` | Lỗi chuyển từ giá trị hàm vào kết quả hàm |
| `(int?)?` | `int??` | Không phân tích được |
| `(int or str) or int` | `int or str or int` | Không phân tích được |
| `(int or str)?`, `int?`, `int or str` | Giữ nguyên cả ba | Cùng kiểu |

Sửa việc đặt ngoặc khi hiển thị kiểu ở [shown](https://github.com/NguyenCong2k/kaelo/blob/cca609e/syntax/types.py#L86). Kiểm tra [signature](https://github.com/NguyenCong2k/kaelo/blob/cca609e/syntax/display.py#L55), hover và thông báo lỗi dùng chung kết quả. Tiêu chí là viết kiểu → phân tích → hiển thị → phân tích lại phải giữ nguyên cấu trúc kiểu. Việc formatter giữ đúng mã nguồn không đủ để chứng minh tiêu chí này.

### Bổ sung C · Gợi ý trường theo phạm vi

```kaelo
struct Panel { width: int }
struct Cabinet { height: int }
fn main() {
  let item = Panel { width: 1200 }
  if true {
    let item = Cabinet { height: 1800 }
    print(item.height)
  }
  print(item.width)
}
```

Trong mã hợp lệ trên, gửi textDocument/completion ở ngay sau cả hai dấu chấm. Cả hai nơi đều chỉ gợi ý width. Bên trong khối phải có height, ra khỏi khối mới là width. [completion](https://github.com/NguyenCong2k/kaelo/blob/cca609e/tools/lsp.py#L217) lấy tên khớp đầu tiên trong hàm. Dùng khai báo thực tế tại con trỏ. Khi văn bản đang gõ chưa đủ để xác định, tránh đề xuất chắc chắn sai. Kiểm thêm closure, tên ở hàm khác và trường hợp đang gõ dở.

## 5. Nghiệm thu trước khi chốt

- **Bằng chứng tại mốc rà soát.** Chạy lại 494 biến thể từ 20 chương trình. 473 được nhận, 21 bị từ chối, 3 đổi giá trị vì dấu trừ đầu dòng. Ca tách [0] ở trên là phép thử bổ sung ngoài 494 ca. Với 1.200 và 18, xuống dòng trước -side cho 1200, trước - side cho 1182. Đặt dấu trừ cuối dòng trước cho 1182.
- **Thứ tự và phạm vi.** Tái hiện lại hai ca của báo cáo cũ. pair(b: bump(mut x), a: bump(mut x)) cho 12 thay vì 21 theo thứ tự viết. Closure tách (x, y) với x nội bộ cho 5 thay vì 11. Hai trình thông dịch cùng sai. Cần đáp án độc lập, kiểm cả số lần và thứ tự đánh giá.
- **Định dạng.** Sau fmt trên 121 tệp .klo thuộc docs, examples, std, bench và tests có 109 trên 6.096 dòng vượt 100 ký tự khi bỏ dòng trống và dòng chỉ có chú thích. Có tính chú thích cuối dòng. Dòng 210 ký tự ở [encoding.klo](https://github.com/NguyenCong2k/kaelo/blob/cca609e/std/encoding.klo#L44) là chuỗi if nhiều nhánh. Ưu tiên tách cấu trúc này dù ngưỡng ký tự thay đổi. Một dòng dài tự nó không phải lỗi.
- **Kiểm tra bắt buộc khi sửa.** So AST trước và sau định dạng, kết quả quan sát được, vị trí chú thích và lần fmt thứ hai. Thêm ca sửa một tham số trong danh sách nhiều dòng, kiểm tra diff chỉ đổi phần liên quan. Kiểm tra thông báo lỗi có vị trí và cách sửa thật sự chạy được. Nguồn bị từ chối phải còn nguyên.
- **Trình soạn thảo.** 9 test hiện có của tests.test_lsp đều qua trên bản chưa sửa. Bổ sung 7 ca chữ ký và ca gợi ý tên trùng ở trên. Thử cùng câu hỏi qua CLI và trình soạn thảo. Giữ một nguồn quyết định cho mỗi quy tắc, không nhân bản bộ phân giải tên hay parser.
- **Khả năng sử dụng.** Chưa có đo lường trên người dùng hoặc nhiều mô hình AI. Đề xuất cho người mới và AI làm các bài tương đương về đọc kết quả, thêm tham số, sửa lỗi dữ liệu thiếu và thay một nhánh match. So số câu đúng ngay lần đầu, số lần cần xem tài liệu, số lần sửa mới chạy đúng và số dòng thay đổi ngoài ý muốn. Công bố ví dụ thất bại. Không suy từ số test compiler ra kết luận dễ dùng nhất.
- **Phạm vi.** Đối chiếu diff từ 19fda49 đến cca609e, dùng bản dựng lại từ các tệp đã đối chiếu GitHub. Kiểm tra trên parser, sema, AST, MIR, fmt và LSP. Không chạy native LLVM 22 hay full gate trong lượt rà soát này. Khi triển khai, giữ kế hoạch kiểm chứng native và full gate trong báo cáo gốc.

## 6. Đoạn giao việc chèn vào goal đang chạy

> Giữ goal hiện có. Bổ sung vào nhóm B và C của đợt kiểm toán 19fda49. Đối chiếu HEAD rồi tái hiện từng ca trong mục 4, viết kiểm thử hồi quy và đối chứng trước khi sửa. Ưu tiên trường hợp chạy ra giá trị khác, sau đó là chữ ký và gợi ý sai, cuối cùng mới đến cách trình bày. Áp dụng quy tắc mục 2–3 trong phạm vi tương thích, ghi rõ thay đổi và minh họa trong GUIDE. Không tự đổi nghĩa nguồn cũ, không thêm IR, không tạo formatter hay cú pháp riêng cho AI. Đối chiếu tiêu chí mục 5, báo rõ những gì chưa kiểm chứng rồi tiếp tục goal cũ. Không coi việc sửa xong các ca này là bằng chứng đã đạt mức dễ dùng nhất.
