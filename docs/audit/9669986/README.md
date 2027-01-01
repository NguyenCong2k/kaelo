# Kaelo · Thử chọn cách chạy và chia đơn vị biên dịch

Câu hỏi thực nghiệm là khi nào nên dùng một vòng for tuần tự, khi nào nên dùng parallel for và bao nhiêu luồng là đủ. Bộ này không thay đổi compiler, không triển khai tự động phân việc CPU/GPU. Không có kết quả GPU, Windows hoặc LLVM 22 trong gói này.

## 1. Cách đọc dữ liệu

Các lệnh dưới đây chỉ cần Python 3 và dữ liệu có sẵn. Từ thư mục gốc của gói, chạy lần lượt trong cùng một terminal.

```sh
cd samples
python -B ../results.py
python -B ../report_build.py
python -B ../analyze.py
python -B ../stats.py data1.csv data2.csv
```

Để chạy lại thí nghiệm gốc trên Linux x86-64 hỗ trợ AVX2, dùng Python 3.12, libLLVM.so.19.1 và GCC 14. Từ thư mục gốc của gói, chạy lệnh sau với bản mã nguồn Kaelo có sẵn. Kết quả mới được ghi trong thư mục tạm riêng, không ghi đè mẫu. Thời gian thực chạy có thể khác nhau đáng kể.

```sh
bash rerun.sh /path/to/kaelo
```

Đề nghị dùng [mốc 9669986](https://github.com/NguyenCong2k/kaelo/commit/9669986f9bfe15450e4ce2f8977aba625e4dae12). Đợt đo CPU ban đầu dùng mốc cca609e. Tôi đã dựng lại bốn tệp thay đổi tới 9669986, kiểm tra SHA blob và so được file thực thi hiệu chuẩn cùng file object thử nghiệm giống từng byte. Phần build trong samples/build.csv đo tại 9669986. Mã test riêng biệt, không cần ghép nhánh kiểm toán vào main.

## 2. Kết quả chính trên CPU

Máy ảo Linux báo AMD EPYC 9V74, 9 CPU logic, không ghim lõi. Hai phép tính trên hai mảng float 64 bit tách rời. Light tính x × 2 + 1. Heavy cập nhật y = y × 0,875 + 0,125 liên tiếp 32 lần. Kích thước 4.194.304 phần tử dùng tổng cộng 64 MiB cho hai vùng dữ liệu chính. Không có đo băng thông phần cứng hay đỉnh RAM toàn tiến trình.

- Hiệu chuẩn riêng trên 256, 4.096, 65.536, 1.048.576 và 8.388.608 phần tử, với bốn cách chạy tuần tự, 2, 4 và 8 luồng. Hai lượt độc lập, mỗi lượt có 24 mẫu sau 4 lượt làm nóng mỗi cấu hình. Với từng loại vòng lặp, policy.py chọn phương án có tích hai trung vị nhỏ nhất ở hai mốc kề kích thước cần đo. Không học từ số đo kiểm tra.
- Kiểm tra trên bốn kích thước khác nhưng cùng hai phép tính. validation.c đo riêng từng ứng viên và mặc định. direct.c so trực tiếp mặc định của parallel for với bộ chọn viết bằng C, gồm cả tra bảng. Thứ tự xen kẽ, ba tiến trình × 32 mẫu sau khi làm nóng, tổng 96 mẫu mỗi cặp bài và cách chạy. Mỗi mẫu là thời gian trung bình mỗi lời gọi trong một lô 96, 24, 4 hoặc 1 lần tùy cỡ. P95 là phân vị của trung bình lô, không phải đuôi trễ từng lời gọi riêng lẻ.
- Kiểm tra từng phần tử với vòng lặp C tham chiếu khi làm nóng và ở mẫu cuối của direct.c. Thời gian kiểm tra không tính vào thời gian chạy. Tất cả lượt đo đã qua kiểm tra này. Không tính cấp phát ban đầu, khởi động tiến trình, thời gian hiệu chuẩn hay biên dịch vào mỗi phép đo.
- Các hàm @export_c trong phép thử đều dùng đường AST sinh LLVM IR. Các kết quả CPU này không đo tốc độ của MIR. Compiler tạo cả hàm for và parallel for, bộ chọn gọi hai hàm khác nhau. Chênh lệch bao gồm cả chất lượng mã sinh ra, đồng bộ và chi phí hệ điều hành. So với việc yêu cầu parallel for ở mọi kích thước. Người viết for từ đầu không nhận được lợi ích tương tự ở bài nhỏ.
- Mã máy được tạo từ LLVM IR của Kaelo qua LLVM 19.1, default<O3>, +avx2, đối tượng ELF. Runtime Kaelo biên dịch bằng GCC 14.2, thêm biểu thức tương đương cho builtin Clang trong phần xử lý chuỗi không dùng ở đây. Phép đo ban đầu dùng khai báo runtime từ cache. Bản phát lại chỉ khai báo hàm kaelort_parallel_for cần dùng, đã so file object. Không dùng tùy chọn --fast. Đây là quy trình đo riêng, không thay thế bản build chính thức.

### Trung vị theo micro giây cho mỗi lời gọi

| Bài | Số phần tử | Mặc định | Có bộ chọn | Đường được chọn |
|---|---:|---:|---:|---|
| Nhẹ | 1.024 | 76,494 | 0,100 | Tuần tự |
| Nhẹ | 16.384 | 70,046 | 2,420 | Tuần tự |
| Nhẹ | 262.144 | 314,711 | 81,021 | Tuần tự |
| Nhẹ | 4.194.304 | 5.136,025 | 5.264,241 | 2 luồng |
| Nặng | 1.024 | 114,711 | 8,673 | Tuần tự |
| Nặng | 16.384 | 308,799 | 142,901 | Tuần tự |
| Nặng | 262.144 | 1.952,155 | 1.914,612 | 4 luồng |
| Nặng | 4.194.304 | 15.385,772 | 15.433,553 | 8 luồng |

Năm trường hợp chọn tuần tự có trung vị tốt hơn trong cả ba tiến trình. Các cải thiện rất lớn ở bài nhỏ tương ứng vài chục micro giây tiết kiệm được trong môi trường ảo. Ba ca còn lại không đủ để kết luận có lợi. Riêng bài nặng 262.144, trung vị gộp trông nhỉnh hơn nhưng trung vị từng lượt đều chậm hơn mặc định. Đọc từng lượt trước khi kết luận. Chưa chứng minh ngưỡng này áp dụng được cho máy hoặc thuật toán khác.

### Tệp dữ liệu

- data1.csv và data2.csv là số đo hiệu chuẩn. valid1.csv và valid2.csv là các lần đo ứng viên trên cỡ mới. Mỗi dòng gồm loại bài (0 nhẹ, 1 nặng), kích thước, cấu hình (0 tuần tự, 2/4/8 là số luồng, 99 là mã cho mặc định), số thứ tự mẫu, micro giây mỗi lần.
- direct1.csv tới direct3.csv cùng cấu trúc nhưng cột thứ ba là 0 cho mặc định và 1 cho chọn qua bảng. summary.csv có tiêu đề. ratio lớn hơn 1 nghĩa là bộ chọn nhanh hơn. choices.h là bảng đã sinh cho đúng đợt đo đó. Không chép ngưỡng này vào compiler.
- Giới hạn bảng là mô hình tĩnh theo từng phép tính và cỡ dữ liệu. Chưa có chi phí khám phá tự động, quyết định trên mã lạ hoặc bảo đảm khi phần cứng đang bận. Bộ chọn này chỉ dùng cho hai vòng lặp độc lập, không dùng cho tác vụ cần chờ nhau.

## 3. Chi phí build

unitcost.py đo 128 hàm độc lập cộng các phần tử của Slice[int]. Cả 128 đi qua MIR. Sáu lượt đổi thứ tự đo giữa một khối 128 hàm và tám khối 16 hàm. Thay đổi một hằng trong hàm số 13 giữa các lượt. Mỗi khối được check, sinh IR, kiểm tra qua LLVM 19, tối ưu, ghi IR tối ưu và phát object. Các bước diễn ra tuần tự trong cùng tiến trình đã khởi động. Trung vị ở 9669986 như sau.

| Cách đo | Thời gian | Số byte object |
|---|---:|---:|
| Một khối 128 hàm | 604,4 ms | 11.248 |
| Tám khối 16 hàm, làm lại tất cả | 647,6 ms | 14.600 |
| Chỉ chi phí khối 16 hàm chứa chỗ sửa | 83,3 ms | 1.808 |

Dòng cuối trích từ phép đo toàn bộ tám khối. Đây là giả định bảy khối kia có thể tái sử dụng. Chưa thực hiện kiểm tra phụ thuộc, lưu/đọc cache object, ghép module, xử lý hàm dùng chung, lập kế hoạch contract liên hàm hoặc link. Không được dùng tỉ lệ 604/83 để quảng cáo tốc độ build. Có nhiễu từ tải khác trên máy. Cần kiểm lại trên project thật, nhất là khi thay đổi kiểu công khai, generic, mã thư viện và điều kiện chứng minh.

## 4. Thứ tự nghiên cứu đề xuất cho Kaelo

1. Sửa cách đo ở bench/versus. Giữ từng mẫu thay cho chỉ lưu lần tốt nhất của vòng lặp con. Báo p50, p95, số mẫu, cold/warm và số lần tính đúng. Tách thời gian khởi động, cấp phát, thực thi, chuyển dữ liệu, đồng bộ và build. Đo cả lúc máy bận. Không đánh đồng variant --fast với checked.
2. Chọn CPU trước cho parallel for do compiler tự quyết định số luồng. Xem runtime/threads.c tại kaelort_parallel_for và codegen/statements.py tại gen_parallel_for. Thử trước nhánh đã có khi threads bằng 1 để gọi worker trên toàn dải, so với for và mặc định. Đo xem còn cần thêm một bản mã riêng hay không. Giữ lựa chọn luồng tường minh, giữ các tác vụ together cần chạy đồng thời. Chứng minh tương đương thứ tự lỗi, ghi dữ liệu, reduction và tương tác nhớ trước khi mở rộng.
3. Tối ưu RAM bằng số byte phải đọc, ghi và sao chép trên mỗi phần tử. Kiểm tra các đường đã gộp map/filter/sum ở sema/forms/loops.py. Giữ đúng thứ tự hiệu ứng và nơi dừng khi có lỗi. Dùng bộ đếm cấp phát, peak RSS, cache miss và băng thông để xác định lợi ích trước khi đổi bố trí dữ liệu.
4. Đo GPU riêng trên RTX 3060 12 GB với LLVM 22 và driver được ghi rõ. Ưu tiên examples/gpu/src/kernels.klo gồm saxpy, matvec và sweep. Thêm blur lặp 1, 10, 100 lượt. Thử dữ liệu ban đầu ở RAM, ở VRAM và phải trả về CPU giữa các lượt. Đối chiếu CPU tuần tự, đa luồng, CUDA Kaelo, CUDA C++ cùng thuật toán và thư viện tối ưu nếu có. Đo cold start, warm, byte H2D/D2H, thời gian từng kernel, đồng bộ, peak VRAM và thời gian từ đầu đến cuối. KAELO_GPU=say giúp thấy fallback, cần xác thực bằng trace thiết bị. Không dùng kaelo run/test để suy tốc độ GPU.
5. Trong runtime/gpu.c đã có điều chỉnh số vòng mỗi lần phóng, luồng truyền theo phần và tái sử dụng bộ đệm. codegen/stay.py xác định khi nào giữ dữ liệu trên GPU. Đo chi phí của việc bring(1) trả nhiều vùng đã ghi về CPU. Ưu tiên giữ vùng còn cần, chỉ trả vùng cần đọc khi có đủ thông tin alias, vòng đời và thứ tự lỗi. Thử block 128/256, kích thước phần truyền và số stream theo thiết bị nếu trace cho thấy đó là nút thắt. Không cộng cơ học thời gian các công đoạn có thể chồng lấp.
6. Tách tối ưu build khỏi runtime. Đo build sạch, không đổi, sửa thân một hàm, sửa API, thay điều kiện contract. Chỉ thí điểm cache object khi biết cách loại bỏ đúng những kết quả cũ phụ thuộc kiểu, ABI, cờ, tập lời gọi, quyết định proof và phiên bản compiler. Đối chiếu build sạch với incremental cả hành vi và quyết định giữ/bỏ kiểm tra. Tối ưu chuyên sâu hoặc dò tham số nên có ngân sách riêng, tránh lặp trong mỗi lần sửa.
7. Tiêu chí đề nghị cho thử nghiệm tiếp theo, chưa phải kết quả. Chốt trước tập bài và máy kiểm tra độc lập. So từng quyết định với phương án nhanh nhất đã đo trong tập ứng viên, tính cả chi phí chọn. Báo cả trường hợp chậm đi. Mục tiêu thử là mỗi nhóm có p50 cách phương án tốt nhất không quá 10% sau làm nóng, với dung sai tuyệt đối đã đo cho công việc cực ngắn. Từ chối thay đổi làm sai kết quả, vượt ngân sách bộ nhớ hoặc gây giảm tốc p95 lặp lại đáng kể. Đo số lượt cần để bù chi phí hiệu chuẩn.

## 5. Tài liệu tham chiếu

- [Futhark, PPoPP 2019](https://futhark-lang.org/publications/ppopp19.pdf) về các phương án song song tương đương và ngưỡng chọn.
- [StarPU](https://starpu.gitlabpages.inria.fr/features.html) về chi phí điều phối và vị trí dữ liệu trong hệ CPU/GPU.
- [Ansor, OSDI 2020](https://www.usenix.org/conference/osdi20/presentation/zheng) về tìm kiếm phương án có ngân sách cho chương trình tensor.
- [NVIDIA CUDA Best Practices](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html) về truyền dữ liệu và sử dụng tài nguyên GPU.
- [LLVM ThinLTO](https://clang.llvm.org/docs/ThinLTO.html) về cache và tính song song khi liên kết.

## 6. Tái chạy

samples/recheck chứa dữ liệu đợt chạy lại trọn gói bằng rerun.sh trên bản cca609e. Các tệp CPU mới vẫn chọn cùng cách chạy cho 8 ca kiểm tra. Có sự chồng lấp tải ở giai đoạn hiệu chuẩn với một phép đo build khác. Năm ca chọn tuần tự thắng về trung vị ở cả sáu tiến trình của hai đợt. Ba ca còn lại thay đổi theo lượt. Cần đo lại trên máy vật lý trước khi dùng chính sách này. Tệp build.csv trong thư mục con ứng với cca609e, tách riêng khỏi số liệu chính ở 9669986. Chạy python -B ../../results.py từ samples/recheck để tổng hợp lại.
