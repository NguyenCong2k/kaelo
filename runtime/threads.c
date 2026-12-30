/* Threads: a pool that is kept, the Mutex and the Channel. Part of runtime.c.

   Each `parallel` is a Job that lies on the stack of the thread that started it. While it still has parts to give out, it stands
   in the list of open jobs, and any idle worker may join it. The thread that started it takes parts as well, so a job always
   ends, whether anyone comes to help or not. That is why jobs can start jobs. */
extern void *realloc(void *, U);
extern void free(void *);
typedef void (*KaeloRangeFn)(void *, U, U);
typedef void (*KaeloTaskFn)(void *);

#ifdef _WIN32
typedef unsigned long (*WinThreadFn)(void *);
extern void *CreateThread(void *, U, WinThreadFn, void *, unsigned long, unsigned long *);
extern unsigned long WaitForSingleObject(void *, unsigned long);
extern int CloseHandle(void *);
extern unsigned long GetActiveProcessorCount(unsigned short);
extern int SetThreadStackGuarantee(unsigned long *);
extern void *GetCurrentThread(void);
extern int SetThreadInformation(void *, int, void *, unsigned);
extern void AcquireSRWLockExclusive(void *);
extern void ReleaseSRWLockExclusive(void *);
extern int SleepConditionVariableSRW(void *, void *, unsigned long, unsigned long);
extern void WakeConditionVariable(void *);
extern void WakeAllConditionVariable(void *);

typedef struct { void *p; } Lock;
typedef struct { void *p; } Signal;
typedef void *Thread;

static void lock_make(Lock *l) { l->p = 0; }
static void lock_end(Lock *l) { (void)l; }
static void lock(Lock *l) { AcquireSRWLockExclusive(l); }
static void unlock(Lock *l) { ReleaseSRWLockExclusive(l); }
static void signal_make(Signal *s) { s->p = 0; }
static void signal_end(Signal *s) { (void)s; }
static void signal_wait(Signal *s, Lock *l) { SleepConditionVariableSRW(s, l, 0xFFFFFFFFUL, 0); }
static int signal_wait_for(Signal *s, Lock *l, unsigned ms) { return SleepConditionVariableSRW(s, l, ms, 0); }
static void signal_one(Signal *s) { WakeConditionVariable(s); }
static void signal_all(Signal *s) { WakeAllConditionVariable(s); }

static Lock pool_lock = {0}, waits_lock = {0}, card_lock = {0}, cl_lock = {0};
static Signal pool_wake = {0};
static void pool_ready(void) {}
#else
typedef unsigned long Thread;
typedef struct { _Alignas(16) U raw[8]; } Lock;  /* pthread_mutex_t and pthread_cond_t have 64 bytes or less */
typedef struct { _Alignas(16) U raw[8]; } Signal;
extern long sysconf(int);
extern int pthread_create(Thread *, const void *, void *(*)(void *), void *);
extern int pthread_join(Thread, void **);
extern int pthread_once(void *, void (*)(void));
extern int pthread_mutex_init(void *, const void *);
extern int pthread_mutex_lock(void *);
struct KaeloTimespec { long long tv_sec; long long tv_nsec; };
extern int clock_gettime(int, struct KaeloTimespec *);
extern int pthread_mutex_unlock(void *);
extern int pthread_mutex_destroy(void *);
extern int pthread_cond_init(void *, const void *);
extern int pthread_cond_wait(void *, void *);
extern int pthread_cond_timedwait(void *, void *, const void *);
extern int pthread_cond_signal(void *);
extern int pthread_cond_broadcast(void *);
extern int pthread_cond_destroy(void *);

static void lock_make(Lock *l) { if (pthread_mutex_init(l, 0)) stop("the system has no room for another lock"); }
static void lock_end(Lock *l) { pthread_mutex_destroy(l); }
static void lock(Lock *l) { pthread_mutex_lock(l); }
static void unlock(Lock *l) { pthread_mutex_unlock(l); }
static void signal_make(Signal *s) { if (pthread_cond_init(s, 0)) stop("the system has no room for another lock"); }
static void signal_end(Signal *s) { pthread_cond_destroy(s); }
static void signal_wait(Signal *s, Lock *l) { pthread_cond_wait(s, l); }
/* 0 if nothing came within this time. */
static int signal_wait_for(Signal *s, Lock *l, unsigned ms) {
    struct KaeloTimespec until;
    clock_gettime(0, &until);
    until.tv_nsec += ms * 1000000LL;
    if (until.tv_nsec >= 1000000000) { until.tv_sec++; until.tv_nsec -= 1000000000; }
    return pthread_cond_timedwait(s, l, &until) == 0;
}
static void signal_one(Signal *s) { pthread_cond_signal(s); }
static void signal_all(Signal *s) { pthread_cond_broadcast(s); }

static Lock pool_lock, waits_lock, card_lock, cl_lock;
static Signal pool_wake;
#ifdef __APPLE__
static struct { long signature; char rest[8]; } pool_once = {0x30B1BCBA, {0}};
#else
static int pool_once = 0;
#endif
static void pool_make(void) { lock_make(&pool_lock); lock_make(&waits_lock); lock_make(&card_lock); lock_make(&cl_lock); signal_make(&pool_wake); }
static void pool_ready(void) { pthread_once(&pool_once, pool_make); }
/* Shared objects are compiled with -fvisibility=hidden. */
__attribute__((visibility("default"))) void kaelort_pool_shutdown(void);
__attribute__((visibility("default"))) long long kaelort_threads_spawned(void);
__attribute__((visibility("default"))) long long kaelort_handles_closed(void);
#endif

/* ---- a stop that somebody takes ----
   A program that stops itself is over. A library must not end the program that called it: whoever says KaeloTakeStops(1) gets the
   words of the stop instead, and goes on. So an exported function runs inside a Take, and so does each part of a `parallel` that it
   starts: the part writes down why it stopped, and the thread that started the job stops with those words once all parts are
   through. What the function held is not given back, and what it was changing stays half done.
   Nobody takes a stop where others may wait for this thread for ever: between parts that wait for each other through a Channel, and
   in a part that holds a Mutex. Nor one that is no fault of the function: no more stack, no more memory. That still ends all. */
#ifdef _WIN32
extern int set_jump(void *, void *) __asm__("_setjmp") __attribute__((returns_twice));
#define SET_JUMP(t) set_jump((t)->registers, 0)  /* 0: longjmp goes there at once, and does not look at each function on the way */
#else
extern int set_jump(void *) __asm__("_setjmp") __attribute__((returns_twice));
#define SET_JUMP(t) set_jump((t)->registers)
#endif
extern void jump(void *, int) __asm__("longjmp") __attribute__((noreturn));
typedef struct { U len; Byte text[1000]; } Said;
typedef struct Take {
    _Alignas(16) U registers[64];
    struct Take *outer;
    struct Job *job;                   /* what this thread was working at */
    U holds;                           /* how many Mutexes it had locked */
    int stays, entered;                /* see gpu.c */
} Take;
static _Thread_local Take *take = 0;
static _Thread_local Said said;        /* the last stop of this thread that was taken */
static int stops_are_taken = 0;

typedef struct Job {
    struct Job *next;
    KaeloRangeFn range;                /* either one function for all numbers from `start` on, */
    void *ctx;
    U start, total;
    KaeloTaskFn *tasks;                /* or a function for each part */
    void **ctxs;
    U parts, taken;                    /* how many there are; how many are given out */
    U room, helpers;                   /* how many more workers may come; how many are here */
    int together;                      /* the parts wait for each other, so each has to have a thread */
    int waiting;                       /* the thread that started it has nothing left to do but wait */
    U failed, stopped;                 /* the first part in which a round stops the program, ~0 if none does; how many threads did so */
    struct Job *outer; U outer_part;   /* the job in a part of which it was started */
    Said *said;                        /* where the first part that stops says why, if a stop is taken here */
    Signal done;
} Job;
typedef struct { Job *job; U part; } Doing;
static _Thread_local Doing doing;       /* what this thread works at */

typedef struct Worker { struct Worker *next; Thread thread; } Worker;

/* All of this is guarded by pool_lock. */
static Job *open_jobs = 0;
static U pool_open = 0;
static Worker *workers = 0;
static U workers_alive = 0, workers_idle = 0;
static U workers_promised = 0;         /* idle workers that jobs whose parts wait for each other count on */
static int pool_stopping = 0;
#ifdef __x86_64__
#define breathe() __builtin_ia32_pause()
#else
#define breathe() __asm__ volatile("yield")
#endif

static long long helpers_came = 0, helpers_left = 0;
long long kaelort_threads_spawned(void) { return __atomic_load_n(&helpers_came, __ATOMIC_SEQ_CST); }
long long kaelort_handles_closed(void) { return __atomic_load_n(&helpers_left, __ATOMIC_SEQ_CST); }

/* ---- a program in which every thread waits ----
   The low half counts the threads that are inside a job, the high half those of them that wait for a channel or for helpers.
   Who wakes a thread takes it off the count, not the thread itself: once the halves are equal, nobody is left to wake anyone. */
#define WAITS (1ULL << 32)
#define ENDLESS "this waits for ever: the channel is never closed, or nobody else sends to it or receives from it"
#define CROSSED "this waits for ever: another thread holds this Mutex, and waits for one that this thread holds. Lock them in the same order everywhere"
#define STUCK "this waits for ever: the thread that holds this Mutex waits too"
#define HELD "this thread holds this Mutex already"
static U crew = 0;
static _Thread_local struct Holder {
    struct Mutex *wants;               /* what it has waited for so long that it is one of long_waiters */
    U inside;                          /* how many jobs this thread is in */
    U holds;                           /* how many it has locked */
} self;

typedef struct Place { struct Place *next; const char *file; long long line, col; } Place;
static Place *waits_at = 0;            /* where threads wait for a channel, the last one first; guarded by waits_lock */

static void crew_change(U by) {
    U now = __atomic_add_fetch(&crew, by, __ATOMIC_SEQ_CST);
    if ((U)(unsigned)now == now >> 32 && (unsigned)now) {
        lock(&waits_lock);
        Place at = waits_at ? *waits_at : (Place){0};
        unlock(&waits_lock);
        stop_now(ENDLESS, at.file, at.line, at.col);
    }
}
static void crew_join(void) { if (!self.inside++) crew_change(1); }
static void crew_leave(void) { if (!--self.inside) crew_change(-1ULL); }

/* ---- jobs ---- */
/* The oldest job that has work for this worker: where jobs start jobs, it has the largest parts.
   Jobs whose parts wait for each other were promised a worker, so they go first. */
static Job *job_for_worker(void) {
    Job *found = 0;
    for (Job *j = open_jobs; j; j = j->next) {
        if (!j->room || __atomic_load_n(&j->taken, __ATOMIC_RELAXED) >= j->parts) continue;
        if (j->together) return j;
        found = j;
    }
    return found;
}

static void job_enough(Job *j) {
    if (j->together) { workers_promised -= j->room; crew_change(-j->room); }
    j->room = 0;
}

static void job_part(Job *j, U i) {
    if (j->tasks) { j->tasks[i](j->ctxs[i]); return; }
    U each = j->total / j->parts, more = j->total % j->parts;
    U lo = j->start + i * each + (i < more ? i : more);
    j->range(j->ctx, lo, lo + each + (i < more));
}

static int can_take(void) { return take && take->job == doing.job && self.holds == take->holds; }
static void card_state(Take *t);
static void card_back(Take *t);
static void take_set(Take *t) {
    t->outer = take; t->job = doing.job; t->holds = self.holds;
    card_state(t);
    take = t;
}
static void take_over(Take *t) {  /* a stop came: this thread is what it was at `take_set` */
    take = t->outer;
    doing.job = t->job;
    self.holds = t->holds;
    card_back(t);
}

/* 1 if the part stops itself. */
static __attribute__((noinline)) int part_stops(Job *j, U i) {
    Take here;
    take_set(&here);
    if (!SET_JUMP(&here)) {
        job_part(j, i);
        take = here.outer;
        return 0;
    }
    take_over(&here);
    lock(&pool_lock);
    if (i < j->failed) { *j->said = said; __atomic_store_n(&j->failed, i, __ATOMIC_RELAXED); }
    unlock(&pool_lock);
    return 1;
}

static void job_work(Job *j) {
    Doing before = doing;
    for (doing.job = j;;) {
        U i = doing.part = __atomic_fetch_add(&j->taken, 1, __ATOMIC_RELAXED);
        if (i >= j->parts || i > __atomic_load_n(&j->failed, __ATOMIC_RELAXED)) break;
        if (j->together && i + 1 == j->parts) {  /* nobody else has to come */
            lock(&pool_lock);
            job_enough(j);
            unlock(&pool_lock);
        }
        if (!j->said) job_part(j, i);
        else if (part_stops(j, i)) break;
    }
    doing = before;
}

/* This thread is about to stop the program. Of the rounds of a loop that do, the one with the lowest number is the one to report, as if
   one came after the other. Parts are given out in their order, so whoever could stop earlier is at work already: when all who still
   work at the job have stopped too, or are through, it is known who was first, and the others stay here.
   Nobody waits where the parts wait for each other: there the first that comes speaks for all of them in the job around it. Nor
   does anybody wait with a Mutex that others may need, nor longer than LATEST: a round may wait for what this one will never do. */
#define LATEST 2000000000ULL /* ns */
static U ticks(void);
static void rest(double seconds);
static void first_to_stop(void) {
    if (self.holds) return;
    U latest = ticks() + LATEST;
    U part = doing.part;
    for (Job *j = doing.job; j; part = j->outer_part, j = j->outer) {
        lock(&pool_lock);
        if (part < j->failed && !(j->together && j->stopped)) __atomic_store_n(&j->failed, part, __ATOMIC_RELAXED);
        j->stopped++;
        while (!j->together && j->helpers + !j->waiting > j->stopped && ticks() < latest) {
            unlock(&pool_lock);
            rest(0.0005);
            lock(&pool_lock);
        }
        int first = j->failed == part;
        unlock(&pool_lock);
        if (!first) for (;;) rest(1e9);
    }
}

#ifdef _WIN32
static unsigned long worker_main(void *arg) {
    unsigned long spare = 65536;  /* room to report that the stack is full; each thread asks for its own */
    SetThreadStackGuarantee(&spare);
    /* Windows takes a thread nobody sees for one that may be slow, and wakes it on a slow core that others wait for too. */
    struct { unsigned version, chosen, on; } saves_power = {1, 1, 0};
    SetThreadInformation(GetCurrentThread(), 3, &saves_power, sizeof saves_power);
#else
static void *worker_main(void *arg) {
#endif
    (void)arg;
    lock(&pool_lock);
    int spun = 0;
    for (;;) {
        Job *j = job_for_worker();
        if (!j) {
            if (__atomic_load_n(&pool_stopping, __ATOMIC_ACQUIRE)) break;
            if (!spun && !workers_promised) {
                spun = 1;
                unlock(&pool_lock);
                for (int k = 0; k < 4000; k++) {
                    if (__atomic_load_n(&pool_open, __ATOMIC_ACQUIRE) || __atomic_load_n(&pool_stopping, __ATOMIC_ACQUIRE)) break;
                    breathe();
                }
                lock(&pool_lock);
                continue;
            }
            signal_wait(&pool_wake, &pool_lock);
            spun = 0;
            continue;
        }
        spun = 0;
        workers_idle--;
        if (j->together) workers_promised--;
        j->room--;
        __atomic_store_n(&j->helpers, j->helpers + 1, __ATOMIC_RELEASE);
        __atomic_fetch_add(&helpers_came, 1, __ATOMIC_SEQ_CST);
        if (j->together) self.inside++;  /* it was counted when it was promised */
        else crew_join();
        if (job_for_worker()) { signal_one(&pool_wake); signal_one(&pool_wake); }
        unlock(&pool_lock);
        job_work(j);
        lock(&pool_lock);
        U left = j->helpers - 1;
        __atomic_store_n(&j->helpers, left, __ATOMIC_RELEASE);
        if (!left && j->waiting) {
            j->waiting = 0;
            crew_change(-WAITS);
            signal_one(&j->done);
        }
        crew_leave();
        workers_idle++;
        __atomic_fetch_add(&helpers_left, 1, __ATOMIC_SEQ_CST);
    }
    workers_idle--;
    unlock(&pool_lock);
    return 0;
}

/* As many threads as the machine runs at once. */
static U pool_cores(void) {
#ifdef _WIN32
    U n = GetActiveProcessorCount(0xFFFF);
#elif defined(__APPLE__)
    U n = (U)sysconf(58);
#else
    U n = (U)sysconf(84);
#endif
    return n && n <= 1024 ? n : 1;
}

static int worker_start(void) {
    Worker *w = realloc(0, sizeof *w);  /* not counted among what the program takes */
    if (!w) return 0;
#ifdef _WIN32
    w->thread = CreateThread(0, 0, worker_main, 0, 0, 0);
    int fine = w->thread != 0;
#else
    int fine = pthread_create(&w->thread, 0, worker_main, 0) == 0;
#endif
    if (!fine) { free(w); return 0; }
    w->next = workers;
    workers = w;
    workers_alive++;
    workers_idle++;  /* from now on: it looks for work before it sleeps */
    return 1;
}

static void stop_again(const Said *why) __attribute__((noreturn, cold));
static void job_run(Job *j, U room, U most_workers) {
    Said why;
    j->said = !j->together && can_take() ? &why : 0;
    pool_ready();
    crew_join();
    signal_make(&j->done);
    j->failed = ~0ULL;
    j->outer = doing.job;
    j->outer_part = doing.part;
    lock(&pool_lock);
    U unasked = workers_idle - workers_promised;
    while (unasked < room && (j->together || workers_alive < most_workers) && worker_start()) unasked++;
    if (j->together && unasked < room) stop_now("the system gives this program no more threads", 0, 0, 0);
    j->room = room;
    if (j->together) { workers_promised += room; crew_change(room); }
    if (room) {
        j->next = open_jobs;
        open_jobs = j;
        __atomic_store_n(&pool_open, pool_open + 1, __ATOMIC_RELEASE);
        if (room > 1) signal_all(&pool_wake);
        else signal_one(&pool_wake);
    }
    unlock(&pool_lock);
    job_work(j);
    if (room) {
        lock(&pool_lock);
        for (Job **at = &open_jobs; ; at = &(*at)->next) if (*at == j) { *at = j->next; break; }
        __atomic_store_n(&pool_open, pool_open - 1, __ATOMIC_RELEASE);
        job_enough(j);
        if (!j->together && __atomic_load_n(&j->helpers, __ATOMIC_ACQUIRE)) {
            unlock(&pool_lock);
            for (int k = 0; k < 4000 && __atomic_load_n(&j->helpers, __ATOMIC_ACQUIRE); k++) breathe();
            lock(&pool_lock);
        }
        if (j->helpers) {
            j->waiting = 1;
            crew_change(WAITS);
            while (j->waiting) signal_wait(&j->done, &pool_lock);
        }
        unlock(&pool_lock);
    }
    signal_end(&j->done);
    crew_leave();
    if (j->said && ~j->failed) stop_again(&why);
}

/* The host calls this after its last call, before unloading a shared library. Never join threads under the Windows loader lock
   in DllMain. */
static void card_end(void);
void kaelort_pool_shutdown(void) {
    pool_ready();
    card_end();
    lock(&pool_lock);
    __atomic_store_n(&pool_stopping, 1, __ATOMIC_RELEASE);
    signal_all(&pool_wake);
    Worker *w = workers;
    workers = 0;
    unlock(&pool_lock);
    while (w) {
        Worker *next = w->next;
#ifdef _WIN32
        if (WaitForSingleObject(w->thread, 0xffffffffUL) || !CloseHandle(w->thread)) stop("a thread cannot be ended");
#else
        if (pthread_join(w->thread, 0)) stop("a thread cannot be ended");
#endif
        free(w);
        w = next;
    }
    lock(&pool_lock);
    workers_alive = 0;
    __atomic_store_n(&pool_stopping, 0, __ATOMIC_RELEASE);
    unlock(&pool_lock);
}

/* `threads` is ~0 when the program does not say how many. */
void kaelort_parallel_for(U start, U end, U threads, int together, KaeloRangeFn fn, void *ctx) {
    if (end <= start) return;
    U total = end - start, cores = threads == ~0ULL || threads > 1024 ? pool_cores() : 1;
    if (threads == ~0ULL) threads = cores;
    if (threads > total) threads = total;
    if (threads <= 1 && !together) { fn(ctx, start, end); return; }
    /* More parts than threads: when some take longer, the others do more of them. */
    U parts = total / 4 < threads ? total : total >= threads * 32 ? threads * 12 : total >= threads * 16 ? threads * 8 : threads * 4;
    Job j = {.range = fn, .ctx = ctx, .start = start, .total = total, .parts = parts, .together = together};
    job_run(&j, threads - 1, (threads > cores ? threads : cores) - 1);
}

void kaelort_run_parallel_tasks(KaeloTaskFn *fns, void **ctxs, U count, int together) {
    Job j = {.tasks = fns, .ctxs = ctxs, .parts = count, .together = together};
    U cores = pool_cores();
    job_run(&j, count - 1, (count > cores ? count : cores) - 1);
}

/* ---- Mutex: this, and behind it the value ----
   Whoever has waited for LONG writes down what it waits for, and from then on looks now and then whether anyone can still go on.
   Nobody else pays for that. What stands in the list of those who wait changes under waits_lock only, and who stands there lets no
   Mutex go: so while waits_lock is held, `holder` of a Mutex is true if it names one of them. */
typedef struct Holder Holder;
typedef struct Mutex {
    int state;                          /* 0: free; 1: taken; 2: taken, and somebody may wait */
    Holder *holder;                     /* set after it is taken, and cleared before it is let go */
    Lock guard;                         /* only for those who wait */
    Signal free;
} Mutex;
typedef struct Waiter { struct Waiter *next; Mutex *wants; } Waiter;
static Waiter *long_waiters = 0;
#define LONG 100 /* ms */
#define VALUE ((sizeof(Mutex) + 63) & ~63ULL)

U mutex_make(U size) {
    Byte *p = kaelort_alloc(VALUE + size);
    Mutex *m = (Mutex *)p;
    m->state = 0;
    m->holder = 0;
    lock_make(&m->guard);
    signal_make(&m->free);
    return (U)(p + VALUE);
}
/* Stops the program if this thread can never go on. waits_lock is held. */
static void mutex_look(Mutex *m, const char *file, long long line, long long col) {
    Holder *first = __atomic_load_n(&m->holder, __ATOMIC_SEQ_CST);
    for (Holder *h = first; h; h = h->wants ? __atomic_load_n(&h->wants->holder, __ATOMIC_SEQ_CST) : 0)
        if (h == &self) stop_now(h == first ? HELD : CROSSED, file, line, col);
    /* Everyone in a job waits, some of them for a channel or for helpers: then no Mutex is ever let go. */
    U before = __atomic_load_n(&crew, __ATOMIC_SEQ_CST), waiting = before >> 32;
    for (Waiter *w = long_waiters; w; w = w->next) {
        Holder *h = __atomic_load_n(&w->wants->holder, __ATOMIC_SEQ_CST);
        if (!h || !__atomic_load_n(&h->inside, __ATOMIC_SEQ_CST)) return;
        waiting++;
    }
    if (waiting == (unsigned)before && before == __atomic_load_n(&crew, __ATOMIC_SEQ_CST)) stop_now(STUCK, file, line, col);
}
static __attribute__((noinline)) void mutex_wait(Mutex *m, const char *file, long long line, long long col) {
    Waiter here = {0, m};
    lock(&m->guard);
    while (__atomic_exchange_n(&m->state, 2, __ATOMIC_ACQUIRE)) {
        if (signal_wait_for(&m->free, &m->guard, LONG)) continue;
        unlock(&m->guard);
        lock(&waits_lock);
        if (!self.wants) {
            self.wants = m;
            here.next = long_waiters;
            long_waiters = &here;
        }
        mutex_look(m, file, line, col);
        unlock(&waits_lock);
        lock(&m->guard);
    }
    unlock(&m->guard);
    if (!self.wants) return;
    lock(&waits_lock);
    self.wants = 0;
    for (Waiter **at = &long_waiters; ; at = &(*at)->next) if (*at == &here) { *at = here.next; break; }
    unlock(&waits_lock);
}
void mutex_lock(U h, const char *file, long long line, long long col) {
    Mutex *m = (Mutex *)(h - VALUE);
    for (unsigned tries = 0;;) {        /* most are held for a moment only */
        int is = 0;
        if (__atomic_compare_exchange_n(&m->state, &is, 1, 0, __ATOMIC_ACQUIRE, __ATOMIC_RELAXED)) break;
        if (++tries == 10) { mutex_wait(m, file, line, col); break; }
        for (unsigned n = 1u << tries; n; n--) breathe();
    }
    __atomic_store_n(&m->holder, &self, __ATOMIC_RELEASE);
    self.holds++;
}
void mutex_unlock(U h) {
    Mutex *m = (Mutex *)(h - VALUE);
    self.holds--;
    __atomic_store_n(&m->holder, 0, __ATOMIC_RELAXED);
    if (__atomic_exchange_n(&m->state, 0, __ATOMIC_RELEASE) == 2) {
        lock(&m->guard);
        signal_one(&m->free);
        unlock(&m->guard);
    }
}
void mutex_free(U h, SlotFn drop) {
    if (!h) return;
    if (drop) drop((void *)h);
    Mutex *m = (Mutex *)(h - VALUE);
    signal_end(&m->free);
    lock_end(&m->guard);
    kaelort_free(m);
}

/* ---- Channel: a queue with room for `cap` values, which move from the thread that sends to the one that receives ---- */
typedef struct {
    Lock guard;
    Signal can_send, can_receive;
    U cap, size, first, count;
    U senders, receivers;               /* how many wait */
    U sends_free, receives_free;        /* how many of them were told to go on, and have not done so yet */
    int closed;
    Byte *room;
} Channel;

U chan_make(U cap, U size) {
    U bytes;
    if (__builtin_mul_overflow(cap, size, &bytes) || bytes >> 48) stop("a channel cannot be that large");
    Channel *c = kaelort_alloc(sizeof *c);
    lock_make(&c->guard);
    signal_make(&c->can_send);
    signal_make(&c->can_receive);
    c->cap = cap;
    c->size = size;
    c->first = c->count = c->senders = c->receivers = c->sends_free = c->receives_free = 0;
    c->closed = 0;
    c->room = kaelort_alloc(bytes ? bytes : 1);
    return (U)c;
}

static void chan_wait(Channel *c, Signal *s, U *waiting, U *freed, const char *file, long long line, long long col) {
    if (!self.inside) stop_now(ENDLESS, file, line, col);
    Place here = {0, file, line, col};
    lock(&waits_lock);
    here.next = waits_at;
    waits_at = &here;
    unlock(&waits_lock);
    ++*waiting;
    crew_change(WAITS);
    while (!*freed) signal_wait(s, &c->guard);
    --*freed;
    lock(&waits_lock);
    for (Place **at = &waits_at; ; at = &(*at)->next) if (*at == &here) { *at = here.next; break; }
    unlock(&waits_lock);
}
static void chan_free_one(Signal *s, U *waiting, U *freed) {
    if (!*waiting) return;
    --*waiting;
    ++*freed;
    crew_change(-WAITS);
    signal_one(s);
}

void chan_send(U h, const void *value, const char *file, long long line, long long col) {
    Channel *c = (Channel *)h;
    lock(&c->guard);
    while (c->count == c->cap && !c->closed) chan_wait(c, &c->can_send, &c->senders, &c->sends_free, file, line, col);
    if (c->closed) {
        unlock(&c->guard);  /* whoever stops first may wait for others, and they for this */
        stop_at("this channel is closed: nothing can be sent any more", file, line, col);
    }
    U at = c->first + c->count++;
    copy_bytes(c->room + (at < c->cap ? at : at - c->cap) * c->size, value, c->size);
    chan_free_one(&c->can_receive, &c->receivers, &c->receives_free);
    unlock(&c->guard);
}
/* 0 once the channel is closed and everything that was sent is received. */
int chan_receive(U h, void *out, const char *file, long long line, long long col) {
    Channel *c = (Channel *)h;
    lock(&c->guard);
    while (!c->count && !c->closed) chan_wait(c, &c->can_receive, &c->receivers, &c->receives_free, file, line, col);
    int any = c->count != 0;
    if (any) {
        copy_bytes(out, c->room + c->first * c->size, c->size);
        if (++c->first == c->cap) c->first = 0;
        c->count--;
        chan_free_one(&c->can_send, &c->senders, &c->sends_free);
    }
    unlock(&c->guard);
    return any;
}
void chan_close(U h) {
    Channel *c = (Channel *)h;
    lock(&c->guard);
    c->closed = 1;
    while (c->receivers) chan_free_one(&c->can_receive, &c->receivers, &c->receives_free);
    while (c->senders) chan_free_one(&c->can_send, &c->senders, &c->sends_free);
    unlock(&c->guard);
}
void chan_free(U h, SlotFn drop) {
    Channel *c = (Channel *)h;
    if (!c) return;
    for (U i = 0; drop && i < c->count; i++) drop(c->room + (c->first + i) % c->cap * c->size);
    lock_end(&c->guard);
    signal_end(&c->can_send);
    signal_end(&c->can_receive);
    kaelort_free(c->room);
    kaelort_free(c);
}
