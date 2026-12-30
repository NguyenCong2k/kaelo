/* Finds memory that two threads use at the same time: `kaelo build --sanitize=thread` on Windows, for which clang has no such library.

   clang puts a call before every use of memory (`__tsan_read8` and the like), and the linker sends locks, threads and the heap
   through here (`/wrap`). Each thread has a clock. A lock, an atomic number or a thread that ends hands on what its last user knew
   of the clocks of all threads, so two uses are ordered if the later one knows the clock of the earlier one. If it does not, only
   luck decided which came first, even if all went well this time.

   Of each 8 bytes the last few uses are known; what is forgotten may hide a race, but nothing makes one up. */
typedef unsigned long long U;
typedef unsigned int W;
typedef unsigned char Byte;
typedef unsigned long (*ThreadFn)(void *);
extern void *__real_malloc(U);
extern void *__real_calloc(U, U);
extern void *__real_realloc(void *, U);
extern void __real_free(void *);
extern void *__real_VirtualAlloc(void *, U, unsigned, unsigned);
extern int __real_VirtualFree(void *, U, unsigned);
extern void *__real_CreateThread(void *, U, ThreadFn, void *, unsigned long, unsigned long *);
extern unsigned long __real_WaitForSingleObject(void *, unsigned long);
extern void __real_AcquireSRWLockExclusive(void *);
extern void __real_ReleaseSRWLockExclusive(void *);
extern int __real_SleepConditionVariableSRW(void *, void *, unsigned long, unsigned long);
extern U _msize(void *);
extern int SwitchToThread(void);
extern void *GetStdHandle(unsigned long);
extern int WriteFile(void *, const void *, unsigned long, unsigned long *, void *);
extern void *GetCurrentProcess(void);
extern int TerminateProcess(void *, unsigned);
extern void *LoadLibraryA(const char *);
extern void *GetProcAddress(void *, const char *);
extern int snprintf(char *, U, const char *, ...);

enum { THREADS = 512, THINGS = 1 << 13, CELLS = 1 << 20, USES = 3, STARTS = 4096 };
enum { WRITE = 1, ATOMIC = 2 };

/* ---- clocks ---- */
static W clocks[THREADS][THREADS];                     /* what each thread knows of the others; its own one counts what it handed on */
static int threads;                                    /* so many of them have a clock */
static int unused[THREADS], left_over, places_busy;    /* the clocks of threads that are gone: who comes later goes on with one */
static int blind;                                      /* there were too many at once: what is not known of one could make up a race of others */
static _Thread_local int me = -1;                      /* THREADS: it has no clock */

typedef struct { U key; int busy; W known[THREADS]; } Thing;  /* a lock, an atomic number, a thread that ends */
static Thing things[THINGS];
static Thing crowd;                                    /* stands for all that have no place of their own */
static Thing ended;                                    /* what threads knew that are gone: their stacks are used again */

static void take(int *busy) { for (W tries = 0; __atomic_exchange_n(busy, 1, __ATOMIC_ACQUIRE);) if (++tries % 64 == 0) SwitchToThread(); }
static void leave(int *busy) { __atomic_store_n(busy, 0, __ATOMIC_RELEASE); }
static int many(void) { return __atomic_load_n(&threads, __ATOMIC_ACQUIRE); }

static void warn(const char *text) {
    unsigned long n, size = 0;
    while (text[size]) size++;
    WriteFile(GetStdHandle(-12), text, size, &n, 0);
}
static int self(void) {
    if (me < 0) {
        take(&places_busy);
        if (left_over) me = unused[--left_over];
        else if (threads < THREADS) {
            me = threads;
            clocks[me][me] = 1;
            __atomic_store_n(&threads, me + 1, __ATOMIC_RELEASE);
        } else {
            me = THREADS;
            if (!__atomic_exchange_n(&blind, 1, __ATOMIC_RELAXED)) warn("note: more than 512 threads run at once, so nobody looks for races from here on\n");
        }
        leave(&places_busy);
    }
    return me;
}
static void gone(void) {
    if (me < THREADS) { take(&places_busy); unused[left_over++] = me; leave(&places_busy); }
    me = THREADS;
}
static Thing *thing(const void *at) {
    U key = (U)at, first = key * 11400714819323198485ULL >> 51;
    for (U i = 0; i < 64; i++) {
        Thing *t = &things[(first + i) % THINGS];
        U found = __atomic_load_n(&t->key, __ATOMIC_ACQUIRE);
        if (found == key || !found && __atomic_compare_exchange_n(&t->key, &found, key, 0, __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE) || found == key) return t;
    }
    return &crowd;
}
static void learn(Thing *t) {
    int m = self();
    if (m < THREADS) for (int i = 0, n = many(); i < n; i++) if (t->known[i] > clocks[m][i]) clocks[m][i] = t->known[i];
}
static void teach(Thing *t) {
    int m = self();
    if (m == THREADS) return;
    for (int i = 0, n = many(); i < n; i++) if (clocks[m][i] > t->known[i]) t->known[i] = clocks[m][i];
    clocks[m][m]++;
}
static void acquired(const void *at) { Thing *t = thing(at); take(&t->busy); learn(t); leave(&t->busy); }
static void released(const void *at) { Thing *t = thing(at); take(&t->busy); teach(t); leave(&t->busy); }

/* ---- memory ---- */
typedef struct { W clock; unsigned short thread; Byte bytes, how; const void *where; } Use;
typedef struct { U at; int busy, turn; Use uses[USES]; } Cell;  /* `at` changes only while it is busy, but `fresh` looks at it before */
static Cell cells[CELLS];
#define NOW_AT(c, x) __atomic_store_n(&(c)->at, x, __ATOMIC_RELAXED)
static Cell *cell(U at) { return &cells[at * 11400714819323198485ULL >> 44]; }

/* ---- what is said ---- */
typedef struct { unsigned long size, type; U rest[2]; unsigned long index, length; U base; unsigned long flags; U value, address; unsigned long reg, scope, tag, name_len, max_len; char name[256]; } Symbol;
typedef struct { unsigned long size; void *key; unsigned long line; char *file; U address; } Line;
static char said[2048];
static U said_len;
#define SAY(...) do { int n_ = snprintf(said + said_len, sizeof said - said_len, __VA_ARGS__); if (n_ > 0) said_len += n_; if (said_len > sizeof said) said_len = sizeof said; } while (0)

static void say_use(const char *what, Use u, int first) {
    static int (*of_name)(void *, U, U *, Symbol *), (*of_line)(void *, U, unsigned long *, Line *);
    if (first) {
        void *help = LoadLibraryA("dbghelp.dll");
        int (*start)(void *, const char *, int) = help ? GetProcAddress(help, "SymInitialize") : 0;
        unsigned long (*choose)(unsigned long) = help ? GetProcAddress(help, "SymSetOptions") : 0;
        if (choose) choose(0x10 /* lines */ | 0x2 /* plain names */);
        if (start && start(GetCurrentProcess(), 0, 1)) { of_name = GetProcAddress(help, "SymFromAddr"); of_line = GetProcAddress(help, "SymGetLineFromAddr64"); }
    }
    static Symbol s;
    s = (Symbol){.size = 88, .max_len = 255};
    Line l = {.size = sizeof l};
    U off = 0, address = (U)u.where - 1;
    unsigned long column = 0;
    SAY("  %s by thread %d in ", what, u.thread);
    SAY("%s", of_name && of_name(GetCurrentProcess(), address, &off, &s) ? s.name : "a function without a name");
    if (of_line && of_line(GetCurrentProcess(), address, &column, &l)) SAY(" at %s:%lu", l.file, l.line);
    SAY("\n");
}
static void race(Use now, Use before, const void *at) {
    static int busy;
    take(&busy);  /* never given back: the program ends here */
    static const char *const names[] = {"a read", "a write", "an atomic read", "an atomic write"};
    SAY("stopped: two threads use the same memory, and nothing says who comes first (address %p)\n", at);
    say_use(names[now.how], now, 1);
    say_use(names[before.how], before, 0);
    unsigned long n;
    WriteFile(GetStdHandle(-12), said, (unsigned long)said_len, &n, 0);
    TerminateProcess(GetCurrentProcess(), 66);
}

static __attribute__((always_inline)) void look(U at, W bytes, int how, const void *where) {
    int m = self();
    if (m == THREADS || __atomic_load_n(&blind, __ATOMIC_RELAXED)) return;
    Cell *c = cell(at);
    Use now = {clocks[m][m], (unsigned short)m, (Byte)bytes, (Byte)how, where};
    take(&c->busy);
    if (c->at != at) { NOW_AT(c, at); for (int i = 0; i < USES; i++) c->uses[i].clock = 0; }
    int place = -1, done = 0;
    for (int i = 0; i < USES; i++) {
        Use u = c->uses[i];
        if (!u.clock) { place = i; continue; }
        if (u.thread == m) {
            if (u.how == how && u.bytes == bytes) { if (u.clock == now.clock) done = 1; place = i; }
            else if (u.how == how && !(u.bytes & ~bytes)) place = i;
            continue;
        }
        int ordered = u.clock <= clocks[m][u.thread];
        if (!ordered && u.bytes & bytes && (u.how | how) & WRITE && !(u.how & how & ATOMIC)) race(now, u, (void *)(at << 3));
        if (ordered && place < 0 && how & WRITE && !(u.bytes & ~bytes)) place = i;  /* who meets the old one meets this one, too */
    }
    if (!done) c->uses[place < 0 ? c->turn++ % USES : place] = now;
    leave(&c->busy);
}
static __attribute__((always_inline)) void use(const void *p, U size, int how, const void *where) {
    U first = (U)p >> 3, last = ((U)p + size - 1) >> 3;
    W low = 0xFFu << ((U)p & 7) & 0xFF, high = 0xFFu >> (7 - (((U)p + size - 1) & 7));
    if (first == last) { look(first, low & high, how, where); return; }
    look(first, low, how, where);
    for (U i = first + 1; i < last; i++) look(i, 0xFF, how, where);
    look(last, high, how, where);
}
/* This memory belongs to somebody new. */
static void fresh(const void *p, U size) {
    if (!p || !size) return;
    if (size >> 3 >= CELLS) {
        for (U i = 0; i < CELLS; i++) { Cell *c = &cells[i]; take(&c->busy); if (c->at - ((U)p >> 3) <= size >> 3) NOW_AT(c, 0); leave(&c->busy); }
        return;
    }
    for (U i = (U)p >> 3; i <= ((U)p + size - 1) >> 3; i++) {
        Cell *c = cell(i);
        if (__atomic_load_n(&c->at, __ATOMIC_RELAXED) != i) continue;
        take(&c->busy);
        if (c->at == i) NOW_AT(c, 0);
        leave(&c->busy);
    }
}

#define HERE __builtin_return_address(0)
#define SIZE(n) \
    void __tsan_read##n(void *p) { use(p, n, 0, HERE); } \
    void __tsan_write##n(void *p) { use(p, n, WRITE, HERE); } \
    void __tsan_read_write##n(void *p) { use(p, n, WRITE, HERE); } \
    void __tsan_unaligned_read##n(void *p) { use(p, n, 0, HERE); } \
    void __tsan_unaligned_write##n(void *p) { use(p, n, WRITE, HERE); } \
    void __tsan_unaligned_read_write##n(void *p) { use(p, n, WRITE, HERE); }
SIZE(1) SIZE(2) SIZE(4) SIZE(8) SIZE(16)
void __tsan_read_range(void *p, U n) { if (n) use(p, n, 0, HERE); }
void __tsan_write_range(void *p, U n) { if (n) use(p, n, WRITE, HERE); }
void __tsan_vptr_read(void *p) { use(p, 8, 0, HERE); }
void __tsan_vptr_update(void *p, void *now) { (void)now; use(p, 8, WRITE, HERE); }
void __tsan_init(void) {}
void *__tsan_memcpy(void *to, const void *from, U n) { if (n) { use(from, n, 0, HERE); use(to, n, WRITE, HERE); } return __builtin_memcpy(to, from, n); }
void *__tsan_memmove(void *to, const void *from, U n) { if (n) { use(from, n, 0, HERE); use(to, n, WRITE, HERE); } return __builtin_memmove(to, from, n); }
void *__tsan_memset(void *to, int with, U n) { if (n) use(to, n, WRITE, HERE); return __builtin_memset(to, with, n); }

/* ---- atomic numbers: the order is LLVM's, 0 relaxed, 2 acquire, 3 release, 4 both, 5 one order for all ---- */
#define TAKES(order) ((order) != 0 && (order) != 3)
#define GIVES(order) ((order) >= 3)
#define CHANGE(T, p, order, does) \
    use(p, sizeof(T), ATOMIC | WRITE, HERE); \
    if (!(order)) { does; return was; } \
    Thing *t = thing(p); \
    take(&t->busy); \
    does; \
    if (TAKES(order)) learn(t); \
    if (GIVES(order)) teach(t); \
    leave(&t->busy); \
    return was;
#define NUMBER(bits, T) \
    T __tsan_atomic##bits##_load(const volatile T *p, int order) { \
        use((void *)p, sizeof(T), ATOMIC, HERE); \
        if (!order) return __atomic_load_n(p, __ATOMIC_SEQ_CST); \
        Thing *t = thing((void *)p); \
        take(&t->busy); \
        T was = __atomic_load_n(p, __ATOMIC_SEQ_CST); \
        learn(t); \
        leave(&t->busy); \
        return was; \
    } \
    static T store##bits(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = 0; __atomic_store_n(p, v, __ATOMIC_SEQ_CST)) } \
    void __tsan_atomic##bits##_store(volatile T *p, T v, int order) { store##bits(p, v, order); } \
    T __tsan_atomic##bits##_exchange(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_exchange_n(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_fetch_add(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_fetch_add(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_fetch_sub(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_fetch_sub(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_fetch_and(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_fetch_and(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_fetch_or(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_fetch_or(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_fetch_xor(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_fetch_xor(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_fetch_nand(volatile T *p, T v, int order) { CHANGE(T, (void *)p, order, T was = __atomic_fetch_nand(p, v, __ATOMIC_SEQ_CST)) } \
    T __tsan_atomic##bits##_compare_exchange_val(volatile T *p, T was, T v, int order, int other) { \
        use((void *)p, sizeof(T), ATOMIC | WRITE, HERE); \
        if (!(order | other)) { __atomic_compare_exchange_n(p, &was, v, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST); return was; } \
        Thing *t = thing((void *)p); \
        take(&t->busy); \
        int changed = __atomic_compare_exchange_n(p, &was, v, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);  /* one that fails only reads */ \
        if (TAKES(changed ? order : other)) learn(t); \
        if (changed && GIVES(order)) teach(t); \
        leave(&t->busy); \
        return was; \
    }
NUMBER(8, Byte) NUMBER(16, unsigned short) NUMBER(32, W) NUMBER(64, U)
void __tsan_atomic_thread_fence(int order) { (void)order; static int all; __atomic_thread_fence(__ATOMIC_SEQ_CST); acquired(&all); released(&all); }
void __tsan_atomic_signal_fence(int order) { (void)order; }

/* ---- locks ---- */
void __wrap_AcquireSRWLockExclusive(void *l) { __real_AcquireSRWLockExclusive(l); acquired(l); }
void __wrap_ReleaseSRWLockExclusive(void *l) { released(l); __real_ReleaseSRWLockExclusive(l); }
int __wrap_SleepConditionVariableSRW(void *s, void *l, unsigned long ms, unsigned long how) {
    released(l);
    int fine = __real_SleepConditionVariableSRW(s, l, ms, how);
    acquired(l);
    return fine;
}

/* ---- threads ---- */
typedef struct { ThreadFn fn; void *arg, *handle; } Start;
static Start *starts[STARTS];
static int starts_busy;

static unsigned long begin(void *given) {
    Start *s = given;
    take(&ended.busy); learn(&ended); leave(&ended.busy);
    acquired(s);
    unsigned long code = s->fn(s->arg);
    released(s);
    take(&ended.busy); teach(&ended); leave(&ended.busy);
    gone();
    return code;
}
void *__wrap_CreateThread(void *a, U stack, ThreadFn fn, void *arg, unsigned long flags, unsigned long *id) {
    Start *s = __real_malloc(sizeof *s);  /* kept: somebody may wait for it at any time */
    if (!s) return 0;
    *s = (Start){fn, arg, 0};
    released(s);
    take(&starts_busy);
    s->handle = __real_CreateThread(a, stack, begin, s, flags, id);
    if (s->handle) for (int i = 0; i < STARTS; i++) if (!starts[i] || starts[i]->handle == s->handle) { starts[i] = s; break; }
    leave(&starts_busy);
    return s->handle;
}
unsigned long __wrap_WaitForSingleObject(void *handle, unsigned long ms) {
    unsigned long why = __real_WaitForSingleObject(handle, ms);
    Start *found = 0;
    take(&starts_busy);
    for (int i = 0; i < STARTS && starts[i]; i++) if (starts[i]->handle == handle) found = starts[i];
    leave(&starts_busy);
    if (!why && found) acquired(found);
    return why;
}

/* ---- the heap ---- */
void *__wrap_malloc(U size) { void *p = __real_malloc(size); fresh(p, size); return p; }
void *__wrap_calloc(U n, U size) { void *p = __real_calloc(n, size); fresh(p, n * size); return p; }
void __wrap_free(void *p) {
    if (!p) return;
    U size = _msize(p);
    if (size) use(p, size < 4096 ? size : 4096, WRITE, HERE);  /* does another thread still use it? */
    fresh(p, size);
    __real_free(p);
}
void *__wrap_realloc(void *p, U size) {
    if (p) {
        U had = _msize(p);
        if (had) use(p, had < 4096 ? had : 4096, WRITE, HERE);
        fresh(p, had);
    }
    void *now = __real_realloc(p, size);
    fresh(now, size);
    return now;
}
int __wrap_VirtualFree(void *p, U size, unsigned how) {
    if (how & 0x8000 /* release */) use(p, 4096, WRITE, HERE);
    return __real_VirtualFree(p, size, how);
}
void *__wrap_VirtualAlloc(void *at, U size, unsigned how, unsigned may) {
    void *p = __real_VirtualAlloc(at, size, how, may);
    if (how & 0x2000 /* reserve */) fresh(p, size);
    return p;
}
