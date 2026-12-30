#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif
#include <atomic>
#include <chrono>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstdio>
#include <mutex>
#include <thread>
#include <vector>

static void disable_eco_qos() {
#ifdef _WIN32
    THREAD_POWER_THROTTLING_STATE s{THREAD_POWER_THROTTLING_CURRENT_VERSION, THREAD_POWER_THROTTLING_EXECUTION_SPEED, 0};
    SetThreadInformation(GetCurrentThread(), ThreadPowerThrottling, &s, sizeof(s));
#endif
}

struct Pool {
    int n;
    std::vector<std::thread> workers;
    std::mutex m;
    std::condition_variable cv_work, cv_done;
    void (*tramp)(void*, int64_t, int64_t) = nullptr;
    void *ctx = nullptr;
    int64_t total = 0;
    int parts = 0;
    std::atomic<int> next_part{0};
    int epoch = 0;
    int done_count = 0;
    bool stop = false;

    explicit Pool(int threads) : n(threads > 1 ? threads : 1) {
        disable_eco_qos();
        workers.reserve(n - 1);
        for (int t = 1; t < n; ++t) {
            workers.emplace_back([this]() {
                disable_eco_qos();
                int my_epoch = 0;
                for (;;) {
                    {
                        std::unique_lock<std::mutex> lk(m);
                        cv_work.wait(lk, [&] { return stop || epoch != my_epoch; });
                        if (stop) return;
                        my_epoch = epoch;
                    }
                    work_loop();
                    {
                        std::lock_guard<std::mutex> lk(m);
                        if (++done_count == n - 1) cv_done.notify_one();
                    }
                }
            });
        }
    }

    void work_loop() {
        int p = parts;
        int64_t tot = total;
        int64_t each = tot / p;
        int64_t rem = tot % p;
        for (;;) {
            int i = next_part.fetch_add(1, std::memory_order_relaxed);
            if (i >= p) break;
            int64_t lo = i * each + (i < rem ? i : rem);
            int64_t hi = lo + each + (i < rem ? 1 : 0);
            tramp(ctx, lo, hi);
        }
    }

    template <class F>
    void parallel_for(int64_t tot, F &&f) {
        if (n <= 1 || tot < 2) { f(0, tot); return; }
        int p = n * 4;
        if (p > tot) p = (int)tot;
        ctx = (void*)&f;
        tramp = [](void *c, int64_t lo, int64_t hi) { (*(F*)c)(lo, hi); };
        total = tot;
        parts = p;
        next_part.store(0, std::memory_order_relaxed);
        { std::lock_guard<std::mutex> lk(m); done_count = 0; epoch++; }
        cv_work.notify_all();
        work_loop();
        { std::unique_lock<std::mutex> lk(m); cv_done.wait(lk, [&] { return done_count == n - 1; }); }
    }

    ~Pool() {
        { std::lock_guard<std::mutex> lk(m); stop = true; }
        cv_work.notify_all();
        for (auto &w : workers) w.join();
    }
};

static int64_t bench_matmul(Pool &pool) {
    const int N = 512;
    std::vector<double> a(N * N), b(N * N), c(N * N, 0.0);
    for (int i = 0; i < N * N; ++i) {
        a[i] = (double)((i * 17 + 3) % 97) * 0.01;
        b[i] = (double)((i * 31 + 7) % 89) * 0.01;
    }
    pool.parallel_for(N, [&](int64_t lo, int64_t hi) {
        for (int64_t i = lo; i < hi; ++i) {
            double * __restrict ci = &c[i * N];
            const double * __restrict ai = &a[i * N];
            for (int k = 0; k < N; ++k) {
                double aik = ai[k];
                const double * __restrict bk = &b[k * N];
                if (k == 0) { for (int j = 0; j < N; ++j) ci[j] = aik * bk[j]; }
                else { for (int j = 0; j < N; ++j) ci[j] += aik * bk[j]; }
            }
        }
    });
    double s = 0.0;
    for (int i = 0; i < N * N; ++i) s += c[i];
    return (int64_t)s;
}

static int64_t bench_nbody(Pool &pool) {
    const int N = 2048;
    std::vector<double> lx(N), ly(N), lz(N), lvx(N, 0.0), lvy(N, 0.0), lvz(N, 0.0), m(N), ax(N), ay(N), az(N);
    for (int i = 0; i < N; ++i) {
        lx[i] = (double)((i * 73 + 11) % 1000) * 0.01;
        ly[i] = (double)((i * 41 + 23) % 1000) * 0.01;
        lz[i] = (double)((i * 19 + 5) % 1000) * 0.01;
        m[i] = 1.0 + (double)(i % 7) * 0.1;
    }
    for (int step = 0; step < 8; ++step) {
        pool.parallel_for(N, [&](int64_t lo, int64_t hi) {
            const double * __restrict px = lx.data(), * __restrict py = ly.data(), * __restrict pz = lz.data(), * __restrict pm = m.data();
            for (int64_t i = lo; i < hi; ++i) {
                double xi = px[i], yi = py[i], zi = pz[i];
                double fx = 0.0, fy = 0.0, fz = 0.0;
                for (int j = 0; j < N; ++j) {
                    double dx = px[j] - xi, dy = py[j] - yi, dz = pz[j] - zi;
                    double d2 = dx * dx + dy * dy + dz * dz + 0.01;
                    double inv = 1.0 / std::sqrt(d2);
                    double inv3 = inv * inv * inv * pm[j];
                    fx += dx * inv3; fy += dy * inv3; fz += dz * inv3;
                }
                ax[i] = fx; ay[i] = fy; az[i] = fz;
            }
        });
        for (int i = 0; i < N; ++i) {
            lvx[i] += ax[i] * 0.001; lvy[i] += ay[i] * 0.001; lvz[i] += az[i] * 0.001;
            lx[i] += lvx[i] * 0.001; ly[i] += lvy[i] * 0.001; lz[i] += lvz[i] * 0.001;
        }
    }
    double s = 0.0;
    for (int i = 0; i < N; ++i) s += lx[i] + ly[i] + lz[i];
    return (int64_t)(s * 1000.0);
}

static int64_t bench_primes(Pool &pool) {
    const int64_t HALF = 2000000;
    std::atomic<int64_t> total{1};
    pool.parallel_for(HALF, [&](int64_t lo, int64_t hi) {
        int64_t cnt = 0;
        for (int64_t k = lo; k < hi; ++k) {
            int64_t n = 2 * k + 1;
            if (n < 3) continue;
            bool ok = true;
            for (int64_t d = 3; d * d <= n; d += 2) {
                if (n % d == 0) { ok = false; break; }
            }
            if (ok) cnt++;
        }
        total.fetch_add(cnt, std::memory_order_relaxed);
    });
    return total.load();
}

static int64_t bench_blur(Pool &pool) {
    const int N = 2000000;
    std::vector<double> cur(N), nxt(N, 0.0);
    for (int i = 0; i < N; ++i) cur[i] = (double)(i % 100) * 0.5;
    for (int step = 0; step < 20; ++step) {
        pool.parallel_for(N, [&](int64_t lo, int64_t hi) {
            const double * __restrict p = cur.data();
            double * __restrict q = nxt.data();
            for (int64_t i = lo; i < hi; ++i) {
                if (i == 0 || i + 1 == N) q[i] = p[i];
                else q[i] = (p[i - 1] + p[i] + p[i + 1]) * (1.0 / 3.0);
            }
        });
        cur.swap(nxt);
    }
    double s = 0.0;
    for (int i = 0; i < N; ++i) s += cur[i];
    return (int64_t)s;
}

static int64_t run_one(Pool &pool, int k) {
    switch (k) {
        case 0: return bench_matmul(pool);
        case 1: return bench_nbody(pool);
        case 2: return bench_primes(pool);
        default: return bench_blur(pool);
    }
}

int main() {
    Pool pool((int)std::thread::hardware_concurrency());
    for (int k = 0; k < 4; ++k) {
        double best = 1e300;
        int64_t ans = 0;
        for (int r = 0; r < 9; ++r) {
            auto t0 = std::chrono::steady_clock::now();
            ans = run_one(pool, k);
            double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
            if (ms < best) best = ms;
        }
        std::printf("%lld\n%.17g\n", (long long)ans, best);
    }
    return 0;
}
