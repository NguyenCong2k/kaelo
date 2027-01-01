# Kaelo • Một quy tắc dùng chung, mỗi quyết định bỏ kiểm tra đều truy được lý do

**Đề xuất kỹ thuật · 01/01/2027 · [main tại 43781a2](https://github.com/NguyenCong2k/kaelo/tree/43781a2f83ac7c436da96e8741be5f54511739fa)**

## Quyết định đề xuất

Giữ Typed AST, MIR và LLVM. Dùng MIR hiện có để biểu diễn một lần thứ tự thực thi, vị trí dữ liệu, quyền đối với từng toán hạng và các điều kiện cần kiểm tra. Cho prover, interpreter và codegen đọc những thông tin đó theo nhu cầu riêng. Giữ biểu thức hợp đồng cấp nguồn để prover còn nhận ra quan hệ toán học và trình soạn thảo còn giải thích được lỗi.

Dùng mảng cố định làm nhóm kiểm thử đầu tiên, tiếp đó là quyền sở hữu của vec_push và chứng minh giới hạn chỉ số. Mục tiêu sản phẩm đầu tiên là khi sửa một hàm, lập trình viên thấy kiểm tra nào vừa được chứng minh, kiểm tra nào trở lại lúc chạy, kiểm tra nào bị tắt và dòng sửa nào làm thay đổi kết quả. Khi chưa theo dõi được nguyên nhân, báo rõ chưa xác định.

## 1. Bằng chứng từ mã và thí nghiệm

### Một thay đổi chung cho nhiều lỗi

Thí nghiệm cục bộ trên Linux x86-64, Python 3.12 và Clang 22.1.8. Mỗi ô là một hàm Kaelo riêng. Kết quả mong đợi được tính trước. AST, native debug và native release khớp cả 36 ô. Bảng ghi MIR ở mốc cũ a414939 để thấy lỗi trước khi sửa. Trên 43781a2, toàn bộ 36 ô đều đạt. Dấu × chỉ kết quả sai.

| Mảng nằm ở đâu | sort | sort_by | as_mut_slice | split_at | Sửa bản sao | Gán trực tiếp |
|---|---|---|---|---|---|---|
| Biến cục bộ | ✓ | × | ✓ | × | ✓ | ✓ |
| Trường struct | × | × | × | × | ✓ | ✓ |
| Phần tử tuple | × | × | × | × | ✓ | ✓ |
| Mảng trong mảng | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |
| Trường struct lồng nhau | × | × | × | × | ✓ | ✓ |
| Mảng trong vector | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

Mảng đầu là `[3,1,2,4]`. Đọc bốn phần tử theo thứ tự và ghép thành số. Hai phép sắp xếp tăng dần phải trả 1234. Ghi 9 qua slice phải trả 9124. Ghi 9 và 8 vào đầu hai nửa phải trả 9184. Sửa bản sao phải để nguyên 3124. Gán trực tiếp phần tử đầu thành 9 phải trả 9124.

~~~rust
struct S { v: [int; 4] }
fn sample() -> int {
  var a = S { v: [3,1,2,4] }
  let (l,r) = split_at(mut a.v,2)
  l[0] = 9
  r[0] = 8
  a.v[0]*1000 + a.v[1]*100 + a.v[2]*10 + a.v[3]
}
~~~

**Xác minh bản đã push.** Commit 43781a2 thêm Alias để giữ vùng dữ liệu cho receiver và place. Chạy lại ma trận trên đúng commit này đạt **36/36**, so với **22/36** ở a414939. Cả 38 test thuộc test_mir, test_mir_parity, test_architecture và test_prover_math đều qua. Sáu ca số thực kiểm tra riêng khớp giữa AST, MIR và hai bản native. Hai ca literal nguyên không biểu diễn chính xác dưới f32 bị từ chối với E103 và E224 như dự kiến. Khóa lại cùng Mutex qua phương thức dừng đúng trên cả bốn đường. Đây là ca có chủ đích, không suy rộng thành tỷ lệ lỗi toàn ngôn ngữ. Không cần áp dụng bản thử cũ.

### Thử thách tiếp theo cho verifier

~~~rust
fn t0() -> int {
  var v: [[int]] = []
  let w = [2]
  v.push(w)
  v[0][0]
}
~~~

Hàm hợp lệ trả 2. Sau khi hạ xuống MIR, chọn vec_push có toán hạng thứ hai là vector sở hữu dữ liệu. Chèn vec_clear lên chính local đã chuyển ngay sau lệnh đẩy.

| Biến thể MIR dựng tay | Kết quả trên 43781a2 |
|---|---|
| Giữ moved=(1,) | Verifier từ chối đọc lại local, đúng dự kiến |
| Đổi thành moved=() | Verifier chấp nhận. Lúc chạy, mảng con bị xóa và truy cập phần tử đầu bị dừng |
| Thử riêng, đánh dấu đích Alias của receiver là owned | Verifier chấp nhận dù nguồn vẫn là chủ sở hữu |

Đây là phép thử khả năng phát hiện MIR mâu thuẫn, chưa có bằng chứng chương trình nguồn hợp lệ sinh ra các biến thể này. [validate_builtin](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/builtins.py#L60) đã kiểm chữ ký. [Verifier](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/verify.py#L540) kiểm tra các chỉ số moved được khai báo nhưng còn thiếu bước suy ra danh sách bắt buộc. Cần phân biệt thao tác cất phần tử sở hữu với trường hợp hộp tạm dùng chung biến của closure. Đừng áp dụng máy móc luật “mọi vector đều phải move”.

### Có bằng chứng và có kiểm tra là hai câu hỏi riêng

Thử `positive(x)` có `require x > 0` và trả về x. Bộ gọi đầu chỉ có `positive(7)`. Bộ thứ hai thêm một hàm nhận x bất kỳ rồi gọi `positive(x)`. Đối chiếu kế hoạch build và LLVM IR Kaelo sinh ra trước tối ưu.

| Tập lời gọi nội bộ | Debug | Release mặc định | Release --keep-contracts |
|---|---|---|---|
| Chỉ gọi với 7 | Giữ | Bỏ | Bỏ vì đã chứng minh |
| Thêm lời gọi với x chưa biết | Giữ | Bỏ theo cấu hình | Giữ ở đầu hàm |

Dòng gọi với 7 vẫn được chứng minh ở cả hai chương trình. Một lời gọi mới làm cả hàm có thêm kiểm tra trong bản giữ hợp đồng. Cần báo quyết định ở cả nơi gọi và nơi thực thi. Chưa đo chi phí sau tối ưu LLVM.

## 2. Dùng lại những gì đã có

| Điểm tựa trong repo | Thay đổi có giới hạn |
|---|---|
| [core/ops.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/core/ops.py) và [test_architecture.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/tests/test_architecture.py#L306) | OpSpec có 156 tên. Khai báo vai trò từng toán hạng, ràng buộc kiểu và cách hạ xuống MIR cho nhóm đầu tiên. Cho verifier kiểm tra trực tiếp. Giữ quy tắc phức tạp trong hàm riêng. |
| [sema/owners/places.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/sema/owners/places.py) và [mir/lower.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/lower.py#L708) | Tách đường dẫn tới dữ liệu khỏi thao tác đọc, sao chép, mượn hay chuyển quyền. Tính chỉ số đúng một lần. Giữ quan hệ giữa view và vùng gốc. |
| [mir/verify.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/verify.py#L683) và [mir/interpret.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/interpret.py#L307) | Suy ra toán hạng bị tiêu thụ từ chữ ký đã giải kiểu. Giữ các bản sửa Call và constructor. Khép phần còn thiếu cho Builtin và Alias. Từ chối MIR mâu thuẫn trước khi chạy. |
| [tools/obligations.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/tools/obligations.py) và [tools/compile.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/tools/compile.py#L162) | Dùng ID hiện có để đối chiếu giữa phiên bản. Gắn vị trí nguồn với phép kiểm tra MIR. Giữ quyết định theo từng bản build bên ngoài TypedProgram. |
| [codegen/expressions.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/codegen/expressions.py#L179) và [codegen/clear.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/codegen/clear.py#L1241) | Phân biệt kiểm tra đã chứng minh, đã chuyển ra trước vòng lặp, chỉ bỏ trên nhánh nhanh có điều kiện, và vẫn giữ tại chỗ. |
| [tools/cert_note.py](https://github.com/NguyenCong2k/kaelo/blob/43781a2/tools/cert_note.py#L56) | Báo cáo quyết định đã dùng trong build. Tránh chạy lại prover để suy đoán codegen đã làm gì. Giữ thông tin tái lập bản build. |

MIR có 95 tên Builtin, 87 trùng OpSpec và 8 nội bộ. Không lấy 87/156 làm độ phủ. Một phép như split_at được triển khai qua nhiều lệnh. Kiểm tra độ phủ theo ba trường hợp gồm thực thi trực tiếp, phân rã có kiểm thử và từ chối rõ ràng. Tách riêng các lệnh nội bộ.

## 3. Một quyết định có thể kiểm tra lại

Tách ba câu hỏi để tránh biến mọi thứ thành một cờ `proven`.

| Câu hỏi | Dữ liệu cần giữ | Ví dụ |
|---|---|---|
| Chương trình yêu cầu gì? | Vị trí nguồn, hàm, phép toán, điều kiện, vùng dữ liệu và phiên bản của vùng đó | i nằm trong [0, len(v)) tại lúc đọc |
| Vì sao có thể tin điều đó? | Quy tắc, giả thiết, nhánh điều khiển, trạng thái chứng minh | i là biến vòng lặp, cận trên là chiều dài của cùng v, chưa có thay đổi chiều dài |
| Bản build thực hiện gì? | Cấu hình, vị trí kiểm tra thực tế, nhánh nhanh và nhánh dự phòng, lý do | Debug giữ tại chỗ, release bỏ khi bằng chứng còn hợp lệ |

**Thí điểm với chỉ số.** Cùng là `v[i]`, bên trong `for i in 0..v.len` thì sema ghi nhận bounds_proven. Khi hàm nhận i bất kỳ, sema không ghi nhận điều này. Thí nghiệm trên 43781a2 cho thấy hai lệnh MIR __getitem đều có meta rỗng. Liên kết từ thao tác tới chứng cứ chưa nằm trên hai lệnh này. Trong bước chuyển đổi, dùng bảng ánh xạ riêng theo hàm thay vì sao chép toàn bộ AST vào mỗi lệnh.

Lúc đầu chỉ ghi nhận quyết định của đường sinh LLVM hiện có. Đối chiếu với IR sinh ra trước tối ưu. Sau đó thử một bộ kiểm tra nhỏ cho mẫu vòng lặp đơn giản. Trước khi cho phép bỏ kiểm tra, xác minh đúng biến chỉ số, đúng đối tượng, cùng giới hạn, đường vào hợp lệ và mọi đường từ lúc lấy độ dài tới lúc đọc đều không làm mất điều kiện đó. Gặp lời gọi chưa rõ tác động, alias có thể đổi độ dài hoặc sửa cấu trúc luồng điều khiển thì kiểm chứng lại hoặc giữ kiểm tra. Việc ghi một phần tử và việc thay đổi độ dài có tác động khác nhau.

ID trong báo cáo giúp ghép hai phiên bản. Tái sử dụng kết quả cần rà lại nội dung hàm, phụ thuộc, cấu hình số học, phiên bản quy tắc và biến đổi MIR liên quan. Nếu chưa theo dõi đủ, tính lại. Khi đối chiếu giữa hai bản sửa không chắc chắn, ghi nhận chưa ghép được.

**Giới hạn.** Báo cáo giải thích quyết định ở cấp Kaelo. LLVM có thể tiếp tục thay đổi mã. Chỉ nên tuyên bố một phép tối ưu đã được kiểm chứng độc lập khi có bộ kiểm tra riêng cho phép đó. Bản .cert.json và việc tái lập tệp thực thi chưa chứng minh sự tương đương từ mã nguồn tới mã máy.

## 4. Thứ tự chuyển đổi và điều kiện dừng

1. **Thống nhất nơi định nghĩa luật.** Dùng cùng hàm làm tròn cho ngữ nghĩa thực thi f32 sau khi đối chiếu sai khác ở biên. Hiện còn ba nơi xử lý số nguyên lớn trong [core](https://github.com/NguyenCong2k/kaelo/blob/43781a2/core/layout.py#L17), [interpreter](https://github.com/NguyenCong2k/kaelo/blob/43781a2/interp/library.py#L17) và [MIR](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/scalars.py#L31). Giữ độc lập oracle phân số chính xác và làm tròn hướng ra ngoài của prover. Bắt đầu quyền sở hữu với vec_push. Đối chiếu metadata bắt buộc, thừa và thiếu. Giữ riêng trường hợp box dùng chung. Hoàn tất khi cả ba biến thể MIR sai bị từ chối và closure hợp lệ vẫn qua.
2. **Hợp nhất cách xác định vị trí.** So sánh [\_place](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/lower.py#L708) và [\_lower_alias](https://github.com/NguyenCong2k/kaelo/blob/43781a2/mir/lower.py#L2026). Dùng chung cách đi qua biến, trường, tuple và chỉ số. Giữ khác biệt giữa đọc giá trị, tạo alias và ghi trả. Chỉ thay phần trùng sau khi có test cho old, chỉ số có hiệu ứng, alias lồng nhau và thứ tự drop. Không làm mất quy tắc copy.
3. **Ghi và so sánh quyết định.** Thực hiện trước cho require và giới hạn chỉ số. Thử hai bản positive ở trên, đổi debug và release, thêm lời gọi gián tiếp, thêm đường đổi độ dài. Phải phân biệt mất chứng minh với việc tắt kiểm tra do cấu hình. Giữ nguyên chính sách release hiện hành trong thí điểm. Kết quả không chắc chắn không được tự nâng thành “đã chứng minh”.
4. **Thử đường MIR tới LLVM theo hàm.** Chọn hàm thuần dùng số nguyên, slice và vòng lặp nhỏ. Bổ sung kiểm thử kiến trúc cho phép codegen đọc riêng cấu trúc dữ liệu MIR. Hiện [MAY_USE](https://github.com/NguyenCong2k/kaelo/blob/43781a2/tests/test_architecture.py#L8) chưa cho phép điều này. Tách import nặng của mir/__init__.py để lệnh check vẫn nhẹ. Đối chiếu giá trị, thay đổi bộ nhớ, thứ tự hiệu ứng, loại lỗi và vị trí dừng với đường cũ. Chưa thay đường parallel hay GPU vì MIR đang mô phỏng tuần tự. Ghi rõ mọi trường hợp phải quay lại AST.
5. **Xóa trùng lặp đã kiểm chứng.** Khi nhóm hàm đã chạy ổn định và không còn trường hợp cần AST codegen trong phạm vi đó, gỡ phần cũ tương ứng. Giữ oracle độc lập cho kiểm thử. Chưa gỡ AST interpreter khi run, trace và autotest còn phụ thuộc vào nó.

## 5. Đo thành công

- Đếm số nơi phải thay **quy tắc** cho một thay đổi thực tế, tách khỏi số nơi thêm test hoặc triển khai đích máy riêng. Thử trước với vec_push và f32. Một luật chỉ có một định nghĩa vận hành.
- Với nhóm đã chuyển, yêu cầu không còn sai lệch chưa giải thích về kết quả, hiệu ứng và lỗi. Mọi quyết định bỏ kiểm tra phải có lý do và phụ thuộc. Chủ động làm sai chứng cứ để xác nhận compiler từ chối dùng.
- Theo dõi thời gian check và build khi cache trống hoặc đã có, bộ nhớ, tốc độ chương trình và số lần quay lại AST. So cùng máy, cùng đầu vào, cùng cờ. Không dùng số kiểm tra bị bỏ làm thước đo duy nhất.
- Kết quả quét độc lập 43781a2 với tối đa 100 triệu bước MIR mỗi ca, so giá trị trả về hoặc cùng dừng giữa AST và MIR. Trong tests/cases có 473 khớp, 40 chưa hỗ trợ. Trong tests/samples có 195 khớp, 1 chưa hỗ trợ. Tổng 668 khớp, 41 chưa hỗ trợ, không có lệch hay lỗi bất ngờ ở phép so này. Không kiểm tra từng thông báo dừng hay mọi lịch chạy đa luồng trong lần quét.

## 6. Những ý tưởng nên học và giới hạn của đề xuất

- [Rust MIR](https://rustc-dev-guide.rust-lang.org/mir/) mô tả vị trí dữ liệu và cách đọc, sao chép hoặc chuyển quyền. [MLIR ODS](https://mlir.llvm.org/docs/DefiningDialects/Operations/) cho thấy kiểm tra kiểu và cấu trúc có thể sinh từ đặc tả, vẫn chừa chỗ cho luật riêng. Kaelo có thể thử trực tiếp bằng Python hiện có.
- [Gradual C0](https://arxiv.org/abs/2210.02428) kết hợp kiểm chứng tĩnh và kiểm tra lúc chạy. [SPARK](https://docs.adacore.com/spark2014-docs/html/ug/en/gnatprove.html) đặt trọng tâm vào tính nhất quán của chú thích khi chứng minh và thực thi. [LLVM Remarks](https://llvm.org/docs/Remarks.html) giải thích quyết định tối ưu.
- Cơ hội của Kaelo là nối các ý tưởng này vào trải nghiệm sửa mã. Người viết xem được bằng chứng bị mất, lý do, chế độ build bị ảnh hưởng và kiểm tra nào quay lại. Chưa có cơ sở khẳng định đây là phát minh đầu tiên hay hiệu năng đã tăng.
