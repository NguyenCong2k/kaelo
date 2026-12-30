// The multi-core kernels of parallel.cpp and parallel.klo in Rust (no external crates).
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::Instant;

#[cfg(windows)]
fn disable_eco_qos() {
    #[repr(C)]
    struct State {
        version: u32,
        control_mask: u32,
        state_mask: u32,
    }
    extern "system" {
        fn GetCurrentThread() -> *mut core::ffi::c_void;
        fn SetThreadInformation(h: *mut core::ffi::c_void, cls: i32, info: *const State, size: u32) -> i32;
    }
    let s = State { version: 1, control_mask: 1, state_mask: 0 };
    unsafe { SetThreadInformation(GetCurrentThread(), 3, &s, std::mem::size_of::<State>() as u32); }
}

#[cfg(not(windows))]
fn disable_eco_qos() {}

struct Job {
    tramp: fn(usize, usize, usize),
    ctx: usize,
    total: usize,
    parts: usize,
    epoch: usize,
    done: usize,
    stop: bool,
}

struct Shared {
    state: Mutex<Job>,
    cv_work: Condvar,
    cv_done: Condvar,
    next_part: AtomicUsize,
}

struct Pool {
    n: usize,
    shared: Arc<Shared>,
    workers: Vec<thread::JoinHandle<()>>,
}

impl Pool {
    fn new(threads: usize) -> Self {
        disable_eco_qos();
        let n = threads.max(1);
        let shared = Arc::new(Shared {
            state: Mutex::new(Job { tramp: |_, _, _| {}, ctx: 0, total: 0, parts: 0, epoch: 0, done: 0, stop: false }),
            cv_work: Condvar::new(),
            cv_done: Condvar::new(),
            next_part: AtomicUsize::new(0),
        });
        let mut workers = Vec::with_capacity(n - 1);
        for _ in 1..n {
            let sh = Arc::clone(&shared);
            workers.push(thread::spawn(move || {
                disable_eco_qos();
                let mut my_epoch = 0usize;
                loop {
                    let (tramp, ctx, total, parts) = {
                        let mut g = sh.state.lock().unwrap();
                        while !g.stop && g.epoch == my_epoch {
                            g = sh.cv_work.wait(g).unwrap();
                        }
                        if g.stop { return; }
                        my_epoch = g.epoch;
                        (g.tramp, g.ctx, g.total, g.parts)
                    };
                    Self::work_loop(&sh.next_part, tramp, ctx, total, parts);
                    let mut g = sh.state.lock().unwrap();
                    g.done += 1;
                    if g.done == n - 1 { sh.cv_done.notify_one(); }
                }
            }));
        }
        Self { n, shared, workers }
    }

    #[inline]
    fn work_loop(next_part: &AtomicUsize, tramp: fn(usize, usize, usize), ctx: usize, total: usize, parts: usize) {
        let each = total / parts;
        let rem = total % parts;
        loop {
            let i = next_part.fetch_add(1, Ordering::Relaxed);
            if i >= parts { break; }
            let lo = i * each + i.min(rem);
            let hi = lo + each + usize::from(i < rem);
            tramp(ctx, lo, hi);
        }
    }

    fn parallel_for<F: Fn(usize, usize) + Sync>(&self, total: usize, f: F) {
        if self.n <= 1 || total < 2 { f(0, total); return; }
        let parts = (self.n * 4).min(total);
        fn call<F: Fn(usize, usize) + Sync>(ctx: usize, lo: usize, hi: usize) {
            let f = unsafe { &*(ctx as *const F) };
            f(lo, hi);
        }
        let ctx = (&f as *const F) as usize;
        self.shared.next_part.store(0, Ordering::Relaxed);
        {
            let mut g = self.shared.state.lock().unwrap();
            g.tramp = call::<F>;
            g.ctx = ctx;
            g.total = total;
            g.parts = parts;
            g.done = 0;
            g.epoch += 1;
        }
        self.shared.cv_work.notify_all();
        Self::work_loop(&self.shared.next_part, call::<F>, ctx, total, parts);
        let mut g = self.shared.state.lock().unwrap();
        while g.done < self.n - 1 {
            g = self.shared.cv_done.wait(g).unwrap();
        }
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        { self.shared.state.lock().unwrap().stop = true; }
        self.shared.cv_work.notify_all();
        for w in self.workers.drain(..) { let _ = w.join(); }
    }
}

#[derive(Copy, Clone)]
struct MutPtr(*mut f64);
unsafe impl Send for MutPtr {}
unsafe impl Sync for MutPtr {}

fn bench_matmul(pool: &Pool) -> i64 {
    let n = 512usize;
    let a: Vec<f64> = (0..n * n).map(|i| ((i * 17 + 3) % 97) as f64 * 0.01).collect();
    let b: Vec<f64> = (0..n * n).map(|i| ((i * 31 + 7) % 89) as f64 * 0.01).collect();
    let mut c = vec![0.0f64; n * n];
    let c_ptr = MutPtr(c.as_mut_ptr());
    pool.parallel_for(n, |lo, hi| {
        let p = c_ptr;
        for i in lo..hi {
            let ci = unsafe { std::slice::from_raw_parts_mut(p.0.add(i * n), n) };
            let ai = &a[i * n..(i + 1) * n];
            for k in 0..n {
                let aik = ai[k];
                let bk = &b[k * n..(k + 1) * n];
                if k == 0 {
                    for j in 0..n { ci[j] = aik * bk[j]; }
                } else {
                    for j in 0..n { ci[j] += aik * bk[j]; }
                }
            }
        }
    });
    c.iter().sum::<f64>() as i64
}

fn bench_nbody(pool: &Pool) -> i64 {
    let n = 2048usize;
    let mut lx: Vec<f64> = (0..n).map(|i| ((i * 73 + 11) % 1000) as f64 * 0.01).collect();
    let mut ly: Vec<f64> = (0..n).map(|i| ((i * 41 + 23) % 1000) as f64 * 0.01).collect();
    let mut lz: Vec<f64> = (0..n).map(|i| ((i * 19 + 5) % 1000) as f64 * 0.01).collect();
    let mut lvx = vec![0.0f64; n];
    let mut lvy = vec![0.0f64; n];
    let mut lvz = vec![0.0f64; n];
    let m: Vec<f64> = (0..n).map(|i| 1.0 + (i % 7) as f64 * 0.1).collect();
    let mut ax = vec![0.0f64; n];
    let mut ay = vec![0.0f64; n];
    let mut az = vec![0.0f64; n];
    for _ in 0..8 {
        let (axp, ayp, azp) = (MutPtr(ax.as_mut_ptr()), MutPtr(ay.as_mut_ptr()), MutPtr(az.as_mut_ptr()));
        pool.parallel_for(n, |lo, hi| {
            let (pax, pay, paz) = (axp, ayp, azp);
            for i in lo..hi {
                let (xi, yi, zi) = (lx[i], ly[i], lz[i]);
                let (mut fx, mut fy, mut fz) = (0.0, 0.0, 0.0);
                for j in 0..n {
                    let dx = lx[j] - xi;
                    let dy = ly[j] - yi;
                    let dz = lz[j] - zi;
                    let d2 = dx * dx + dy * dy + dz * dz + 0.01;
                    let inv = 1.0 / d2.sqrt();
                    let inv3 = inv * inv * inv * m[j];
                    fx += dx * inv3;
                    fy += dy * inv3;
                    fz += dz * inv3;
                }
                unsafe {
                    *pax.0.add(i) = fx;
                    *pay.0.add(i) = fy;
                    *paz.0.add(i) = fz;
                }
            }
        });
        for i in 0..n {
            lvx[i] += ax[i] * 0.001; lvy[i] += ay[i] * 0.001; lvz[i] += az[i] * 0.001;
            lx[i] += lvx[i] * 0.001; ly[i] += lvy[i] * 0.001; lz[i] += lvz[i] * 0.001;
        }
    }
    let s: f64 = (0..n).map(|i| lx[i] + ly[i] + lz[i]).sum();
    (s * 1000.0) as i64
}

fn bench_primes(pool: &Pool) -> i64 {
    let half = 2_000_000usize;
    let total = AtomicI64::new(1);
    pool.parallel_for(half, |lo, hi| {
        let mut cnt = 0i64;
        for k in lo..hi {
            let n = 2 * (k as i64) + 1;
            if n < 3 { continue; }
            let mut ok = true;
            let mut d = 3i64;
            while d * d <= n {
                if n % d == 0 { ok = false; break; }
                d += 2;
            }
            if ok { cnt += 1; }
        }
        total.fetch_add(cnt, Ordering::Relaxed);
    });
    total.load(Ordering::Relaxed)
}

fn bench_blur(pool: &Pool) -> i64 {
    let n = 2_000_000usize;
    let mut cur: Vec<f64> = (0..n).map(|i| (i % 100) as f64 * 0.5).collect();
    let mut nxt = vec![0.0f64; n];
    for _ in 0..20 {
        let q = MutPtr(nxt.as_mut_ptr());
        pool.parallel_for(n, |lo, hi| {
            let out = q;
            for i in lo..hi {
                let v = if i == 0 || i + 1 == n {
                    cur[i]
                } else {
                    (cur[i - 1] + cur[i] + cur[i + 1]) * (1.0 / 3.0)
                };
                unsafe { *out.0.add(i) = v; }
            }
        });
        std::mem::swap(&mut cur, &mut nxt);
    }
    cur.iter().sum::<f64>() as i64
}

fn run_one(pool: &Pool, k: usize) -> i64 {
    match k {
        0 => bench_matmul(pool),
        1 => bench_nbody(pool),
        2 => bench_primes(pool),
        _ => bench_blur(pool),
    }
}

fn main() {
    let cores = thread::available_parallelism().map(|x| x.get()).unwrap_or(1);
    let pool = Pool::new(cores);
    for k in 0..4 {
        let mut best = f64::INFINITY;
        let mut ans = 0i64;
        for _ in 0..9 {
            let t0 = Instant::now();
            ans = run_one(&pool, k);
            best = best.min(t0.elapsed().as_secs_f64() * 1e3);
        }
        println!("{ans}\n{best}");
    }
}
