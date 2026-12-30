/* Freestanding support, compiled to LLVM with the selected Clang target. */
typedef unsigned long long U;
typedef unsigned char Byte;
extern void *kaelort_alloc(U);
extern void *kaelort_realloc(void *, U);
extern void kaelort_free(void *);
void stop_at(const char *reason, const char *file, long long line, long long col) __attribute__((noreturn, cold));
static void stop_now(const char *reason, const char *file, long long line, long long col) __attribute__((noreturn, cold));
static void stop(const char *reason) __attribute__((noreturn, cold));
#define INLINE static inline __attribute__((always_inline))
typedef struct { U len; U cap; Byte *p; } Text;
static void copy_bytes(Byte *out, const Byte *in, U n) {
    if (n) __builtin_memcpy(out, in, n);
}
static inline U load8(const Byte *p) { U w; __builtin_memcpy(&w, p, 8); return w; }
static inline U load4(const Byte *p) { unsigned w; __builtin_memcpy(&w, p, 4); return w; }
/* All of up to 8 bytes in one number; the two loads may overlap. */
static inline U load_short(const Byte *p, U n) {
    if (n >= 4) return load4(p) | load4(p + n - 4) << 32;
    return n ? p[0] | (U)p[n / 2] << 8 | (U)p[n - 1] << 16 : 0;
}
static inline int same_bytes(const Byte *a, const Byte *b, U n) {
    if (n <= 8) return load_short(a, n) == load_short(b, n);
    if (n <= 16) return load8(a) == load8(b) && load8(a + n - 8) == load8(b + n - 8);
    return !__builtin_memcmp(a, b, n);
}
#ifdef KAELO_FAST_HEAP
/* The sizes of small blocks: 16, 32 ... 128, then four on the way to twice as much, up to 1 MB. Size 0 is no size. */
#define LARGEST (1ULL << 20)
#define SIZES 61
#define SIZE_OF(size) ((size) <= 8 ? (size) * 16 : (4 + ((size) - 1) % 4 + 1) << (4 + ((size) - 1) / 4 - 1))
static inline U size_for(U bytes) {
    if (bytes <= 128) return (bytes + 15) / 16;
    U up = 61 - __builtin_clzll(bytes - 1);  /* bytes is at most 8 << up, and more than 4 << up */
    return 4 * (up - 3) + ((bytes - 1) >> up) - 3;
}
#endif
#if defined(KAELO_FAST_HEAP) && defined(_WIN32)
/* The Windows heap copies a large block each time it grows. A block that grows past BIG moves once,
   to the start of a much larger range of addresses, and from then on grows where it is. Memory is
   taken only for the part in use. It starts 64 bytes into its range, after a header that names it.
   One that is large from the start has such a range at once. */
#define BIG LARGEST
extern void *malloc(U);
extern void *calloc(U, U);
extern void *VirtualAlloc(void *, U, unsigned, unsigned);
extern int VirtualFree(void *, U, unsigned);
extern U _msize(void *);
extern void *realloc(void *, U);
extern void free(void *);
typedef struct { U name, reserved, taken, pinned, opened; Byte unused[24]; } Range;  /* pinned, opened: see gpu.c */
static void let_go(Range *);
static Range *range_of(void *p) {
    /* The header would lie in the page of `p`, so it can be read whoever `p` belongs to. */
    if (__builtin_expect(((U)p & 0xFFFF) != sizeof(Range), 1)) return 0;
    Range *r = (Range *)p - 1;
    return r->name == ((U)p ^ (U)&range_of * 11400714819323198485ULL) ? r : 0;
}
static U block_size(const void *);
static void small_free(void *, U);
static __attribute__((noinline)) void *grow_range(void *p, U size, Range *old) {
    if (size > 1ULL << 46) return 0;
    if (old && old->pinned) let_go(old);
    U need = size + sizeof(Range), reserved = need * 16;
    if (old && need <= old->reserved) {
        if (need > old->taken) {
            if (!VirtualAlloc(old, need, 0x1000 /* commit */, 4 /* read and write */)) return 0;
            old->taken = need;
        }
        return p;
    }
    Range *r = VirtualAlloc(0, reserved, 0x2000 /* reserve */, 4);
    if (!r) r = VirtualAlloc(0, reserved = need, 0x2000, 4);
    if (!r) return 0;
    if (!VirtualAlloc(r, need, 0x1000, 4)) { VirtualFree(r, 0, 0x8000 /* release */); return 0; }
    *r = (Range){.name = (U)(r + 1) ^ (U)&range_of * 11400714819323198485ULL, .reserved = reserved, .taken = need};
    U small = p ? block_size(p) : 0, had = old ? old->taken - sizeof(Range) : small ? SIZE_OF(small) : p ? _msize(p) : 0;
    copy_bytes((Byte *)(r + 1), p, had < size ? had : size);
    if (old) VirtualFree(old, 0, 0x8000); else if (small) small_free(p, small); else free(p);
    return r + 1;
}
#endif
/* A heap string. Short text lives beside its header, so it costs one allocation. */
typedef struct { Text t; Byte small[24]; } Owned;
#ifdef KAELO_FAST_HEAP
/* Blocks of a few sizes. Each thread keeps the freed ones in lists for the next of that size, so it asks nobody else.
   A thread that only frees hands its surplus, in batches, to threads that only create.
   On Windows the place of a block tells its size; elsewhere only boxes and headers of strings lie here, and they tell it when
   they are freed. */
typedef struct Spare { struct Spare *next, *batch; } Spare;
typedef struct { Spare *first; U count; } Pool;
static _Thread_local Pool pools[SIZES];
static Spare *batches[SIZES][2];  /* [1]: the system has the memory of these, but for the first page of each block */
static U kept[SIZES];  /* how much lies in batches[..][0] */
#define ENOUGH (16ULL << 20)
static int batches_lock;
#ifdef _WIN32
extern int SwitchToThread(void);
#define give_way() SwitchToThread()
#else
extern int sched_yield(void);
#define give_way() sched_yield()
#endif
/* The holder may be off the processor: a waiter that has tried for a while lets others run. */
static void lock_batches(void) {
    for (unsigned tries = 0; __atomic_exchange_n(&batches_lock, 1, __ATOMIC_ACQUIRE);)
        if (++tries % 64 == 0) give_way();
}
static void unlock_batches(void) { __atomic_store_n(&batches_lock, 0, __ATOMIC_RELEASE); }
/* How many blocks move at once: 128 KB of them, but 1 at least and 256 at most. */
static U batch_of(U size) { U n = 131072 / SIZE_OF(size); return n < 1 ? 1 : n < 256 ? n : 256; }
#ifdef _WIN32
/* All of these blocks lie in one range of addresses, where each 64 KB hold blocks of one size. */
#define FIELD (1ULL << 36)
#define NOWHERE ((Byte *)(1ULL << 63)) /* no address of a program lies within FIELD bytes behind it */
static Byte *field = NOWHERE;
static U field_used, field_ready;
static Byte field_sizes[FIELD >> 16];
static inline int in_field(const void *p) { return (U)p - (U)__atomic_load_n(&field, __ATOMIC_ACQUIRE) < FIELD; }
static U block_size(const void *p) { return in_field(p) ? field_sizes[((U)p - (U)field) >> 16] : 0; }
/* Room for `*bytes` or somewhat more, for blocks of this size; 0 if there is no more. The lock is held. */
static Byte *more_blocks(U size, U *bytes) {
    if (field == NOWHERE) {
        if (field_used) return 0;
        Byte *all = VirtualAlloc(0, FIELD, 0x2000 /* reserve */, 4);
        if (!all) { field_used = FIELD; return 0; }
        __atomic_store_n(&field, all, __ATOMIC_RELEASE);
    }
    U room = *bytes = (*bytes + 65535) & ~65535ULL;
    if (room > FIELD - field_used) return 0;
    while (field_ready < field_used + room) {
        if (!VirtualAlloc(field + field_ready, BIG, 0x1000 /* commit */, 4)) return 0;
        field_ready += BIG;
    }
    Byte *block = field + field_used;
    for (; room; room -= 65536, field_used += 65536) field_sizes[field_used >> 16] = size;
    return block;
}
static void use_pages(Spare *first, U size, int use) {
    U rest = SIZE_OF(size) - 4096;
    for (Spare *s = first; s; s = s->next) {
        Byte *p = (Byte *)s + 4096;
        if (use ? !VirtualAlloc(p, rest, 0x1000, 4) : !VirtualFree(p, rest, 0x4000 /* decommit */)) stop_now("no memory is left", 0, 0, 0);
    }
}
#define let_box_go heap_release
void heap_release(void *);
#else
#define let_box_go kaelort_free
#define in_field(p) 1
static void use_pages(Spare *first, U size, int use) {}
static Byte *more_blocks(U size, U *bytes) { return kaelort_alloc(*bytes); }
#endif
static void add_batch(Spare *first, U size, int gone) {
    first->batch = batches[size][gone];
    batches[size][gone] = first;
    if (!gone) kept[size] += batch_of(size) * SIZE_OF(size);
}
static __attribute__((noinline)) int refill(U size) {
    Pool *pool = &pools[size];
    U n = batch_of(size), each = SIZE_OF(size), room = n * each;
    lock_batches();
    if (!batches[size][0] && !batches[size][1]) {
        Byte *block = more_blocks(size, &room);
        for (; block && room >= n * each; room -= n * each, block += n * each) {
            Spare *first = 0;
            for (U i = n; i-- > 0;) { Spare *s = (Spare *)(block + each * i); s->next = first; first = s; }
            add_batch(first, size, 0);
        }
    }
    int gone = !batches[size][0];
    Spare *first = batches[size][gone];
    if (first) {
        batches[size][gone] = first->batch;
        if (!gone) kept[size] -= n * each;
        pool->first = first;
        pool->count = n;
    }
    unlock_batches();
    if (gone) use_pages(first, size, 1);
    return first != 0;
}
static __attribute__((noinline)) void hand_over(U size) {
    Pool *pool = &pools[size];
    U n = batch_of(size);
    Spare *first = pool->first, *last = first;
    for (U i = 1; i < n; i++) last = last->next;
    pool->first = last->next;
    last->next = 0;
    pool->count -= n;
    int gone = SIZE_OF(size) >= 16384 && __atomic_load_n(&kept[size], __ATOMIC_RELAXED) > ENOUGH;
    if (gone) use_pages(first, size, 0);
    lock_batches();
    add_batch(first, size, gone);
    unlock_batches();
}
static inline void *small_alloc(U size) {
    Pool *pool = &pools[size];
    if (__builtin_expect(!pool->first, 0) && !refill(size)) return 0;
    Spare *s = pool->first;
    pool->first = s->next;
    pool->count--;
    return s;
}
static inline void small_free_here(void *p, U size) {
    Pool *pool = &pools[size];
    Spare *s = p;
    s->next = pool->first;
    pool->first = s;
    if (__builtin_expect(++pool->count >= 3 * batch_of(size), 0)) hand_over(size);
}
/* A box is freed with the size that it was made with, so a small one needs no look into field_sizes; only when no block was
   left for it does it lie somewhere else. */
void *box_alloc(U bytes) {
    void *p = bytes - 1 < 128 ? small_alloc((bytes + 15) / 16) : 0;
    return p ? p : kaelort_alloc(bytes + !bytes);
}
#ifdef _WIN32
static void small_free(void *p, U size) { small_free_here(p, size); }
void *heap_make(U bytes) {
    if (bytes <= LARGEST) { void *p = small_alloc(size_for(bytes)); if (p) return p; }
    return bytes >= 8 * BIG ? grow_range(0, bytes, 0) : malloc(bytes);
}
void *heap_zero(U bytes) {
    if (bytes <= LARGEST) {
        void *p = small_alloc(size_for(bytes));
        if (p) { __builtin_memset(p, 0, bytes); return p; }
    }
    return bytes >= 8 * BIG ? grow_range(0, bytes, 0) : calloc(1, bytes);
}
void heap_release(void *p) {
    U size = block_size(p);
    if (size) { small_free_here(p, size); return; }
    Range *r = range_of(p);
    if (!r) { free(p); return; }
    if (r->pinned) let_go(r);
    VirtualFree(r, 0, 0x8000);
}
void *heap_resize(void *p, U bytes) {
    U size = block_size(p);
    if (!size) {
        Range *r = range_of(p);
        return r || bytes >= BIG ? grow_range(p, bytes, r) : realloc(p, bytes);
    }
    U had = SIZE_OF(size);
    if (bytes <= had && (bytes > LARGEST || size_for(bytes) == size)) return p;
    if (bytes >= BIG) return grow_range(p, bytes, 0);
    void *now = heap_make(bytes);
    if (now) { copy_bytes(now, p, had < bytes ? had : bytes); small_free_here(p, size); }
    return now;
}
#endif
void box_free(void *p, U bytes) { if (bytes - 1 < 128 && in_field(p)) small_free_here(p, (bytes + 15) / 16); else let_box_go(p); }
#else
void *box_alloc(U bytes) { return kaelort_alloc(bytes + !bytes); }
void box_free(void *p, U bytes) { kaelort_free(p); }
#endif
static inline Owned *new_owned(void) { return box_alloc(sizeof(Owned)); }
static inline void free_owned(Owned *p) { box_free(p, sizeof(Owned)); }
U text_make(const Byte *p,U n) {
    Owned *s=new_owned();
    int fits = n <= sizeof s->small;
    s->t = (Text){n, fits ? sizeof s->small : n, fits ? s->small : kaelort_alloc(n)};
    copy_bytes(s->t.p,p,n);
    return (U)s;
}
U text_copy(U h) {
    Text *s=(Text*)h;
    return text_make(s->p,s->len);
}
static Byte *text_heap(Text *a) { return a->p == ((Owned *)a)->small ? 0 : a->p; }
void text_drop(U h) {
    if (h) { kaelort_free(text_heap((Text*)h)); free_owned((Owned*)h); }
}
static __attribute__((noinline)) void text_grow(Text *a, U need) {
    U cap = a->cap < 16 ? 16 : a->cap;
    while (cap < need) {
        if (cap > (~(U)0 >> 1)) stop("a text cannot be that long");
        cap *= 2;
    }
    Byte *old = text_heap(a), *p = kaelort_realloc(old, cap);
    if (!old) copy_bytes(p, a->p, a->len);
    a->p = p;
    a->cap = cap;
}
static inline void text_push_bytes(Text *a, const Byte *p, U n) {
    U len = a->len + n;
    if (len < n) stop("a text cannot be that long");
    if (len > a->cap) text_grow(a, len);
    copy_bytes(a->p + a->len, p, n);
    a->len = len;
}
void text_push(U dst, U src) {
    Text *b = (Text *)src;
    text_push_bytes((Text *)dst, b->p, b->len);
}
void text_push_word(U dst, U word) {
    text_push_bytes((Text *)dst, (Byte *)&word, 8);
}
U text_word_at(U h, U at) {
    Text *t = (Text *)h;
    if (at > t->len || t->len - at < 8) stop("this reads behind the end of a text");
    return load8(t->p + at);
}
void text_push_byte(U dst, Byte ch) {
    Text *a = (Text *)dst;
    U len = a->len + 1;
    if (len < a->len) stop("a text cannot be that long");
    if (len > a->cap) text_grow(a, len);
    a->p[a->len] = ch;
    a->len = len;
}
int text_starts_with(U hay, U pfx) {
    Text *h = (Text *)hay, *p = (Text *)pfx;
    return p->len <= h->len && same_bytes(h->p, p->p, p->len);
}
int text_ends_with(U hay, U sfx) {
    Text *h = (Text *)hay, *s = (Text *)sfx;
    return s->len <= h->len && same_bytes(h->p + (h->len - s->len), s->p, s->len);
}
/* 128 in each of the 8 bytes at p that equals the one that `each` repeats, 0 in the others. */
static inline U marks(const Byte *p, U each) {
    U x, low = 0x7f7f7f7f7f7f7f7fULL;
    __builtin_memcpy(&x, p, 8);
    x ^= each;
    return ~(((x & low) + low) | x | low);
}
/* Two-Way string matching (Crochemore and Perrin): never looks at a byte of the text more than a few times, whatever both hold.
   The place of the first b in a, or n. With `by` = -1 both are read from their end: `a` and `b` point to their last bytes. */
static __attribute__((noinline)) U two_way(const Byte *a, U n, const Byte *b, U m, long long by) {
#define A(i) a[(long long)(i) * by]
#define B(i) b[(long long)(i) * by]
    U cut = 0, period = 1;  /* where b is cut in two: its greatest end, in the order of the bytes or in the other one */
    for (int other = 0; other < 2; other++) {
        U best = 0, next = 1, same = 0, p = 1;
        while (next + same < m) {
            Byte x = B(best + same), y = B(next + same);
            if (x == y) { if (++same == p) { next += p; same = 0; } }
            else if (other ? x < y : x > y) { next += same + 1; same = 0; p = next - best; }
            else { best = next++; same = 0; p = 1; }
        }
        if (best >= cut) { cut = best; period = p; }
    }
    U repeats = 1, known = 0;
    for (U i = 0; i < cut && repeats; i++) repeats = B(i) == B(i + period);
    if (!repeats) period = (cut > m - cut ? cut : m - cut) + 1;
    for (U at = 0; at + m <= n;) {
        U i = cut > known ? cut : known;
        while (i < m && B(i) == A(at + i)) i++;
        if (i < m) { at += i - cut + 1; known = 0; continue; }
        for (i = cut; i > known && B(i - 1) == A(at + i - 1);) i--;
        if (i <= known) return at;
        at += period;
        known = repeats ? m - period : 0;
    }
    return n;
#undef A
#undef B
}
/* Is b at p? `spent` grows with what was read for nothing: a text that looks like b nearly everywhere is left to two_way. */
static inline int is_at(const Byte *p, Text b, U *spent) {
    if (b.len <= 16) return same_bytes(p, b.p, b.len);
    if (load8(p) != load8(b.p)) return 0;
    *spent += b.len;
    return !__builtin_memcmp(p + 8, b.p + 8, b.len - 8);
}
#define TOO_MUCH(spent, gone) __builtin_expect((spent) > 4096 + 8 * (gone), 0)
/* The place of the first b in a[from..), or a.len. A place counts only where the first and the last byte are right. */
static U next_place(Text a, Text b, U from) {
    typedef Byte Row __attribute__((vector_size(32), aligned(1)));
    if (b.len > a.len) return a.len;
    U end = a.len - b.len + 1, i = from, spent = 0;
    const Byte *tail = a.p + b.len - 1;
    Byte first = b.p[0], last = b.p[b.len - 1];
    U each = first * 0x0101010101010101ULL, each_last = last * 0x0101010101010101ULL;
    while (i < end && end - i >= 8) {
        if (end - i >= 32 && !__builtin_reduce_or((*(const Row *)(a.p + i) == first) & (*(const Row *)(tail + i) == last))) { i += 32; continue; }
        for (int k = 0; k < 4 && end - i >= 8; k++, i += 8)
            for (U found = marks(a.p + i, each) & marks(tail + i, each_last); found; found &= found - 1) {
                U at = i + __builtin_ctzll(found) / 8;
                if (is_at(a.p + at, b, &spent)) return at;
                if (TOO_MUCH(spent, at - from)) return at + two_way(a.p + at, a.len - at, b.p, b.len, 1);
            }
    }
    for (; i < end; i++) if (same_bytes(a.p + i, b.p, b.len)) return i;
    return a.len;
}
long long text_find(U hay, U needle) {
    Text a = *(Text *)hay, b = *(Text *)needle;
    if (b.len == 0) return 0;
    U at = next_place(a, b, 0);
    return at < a.len ? (long long)at : -1;
}
long long text_find_last(U hay, U needle) {
    Text a = *(Text *)hay, b = *(Text *)needle;
    if (b.len > a.len) return -1;
    if (b.len == 0) return a.len;
    U end = a.len - b.len, spent = 0;
    for (U at = end + 1; at-- > 0;) {
        if (a.p[at] != b.p[0] || a.p[at + b.len - 1] != b.p[b.len - 1]) continue;
        if (is_at(a.p + at, b, &spent)) return at;
        if (TOO_MUCH(spent, end - at)) {
            U left = at + b.len - 1, back = two_way(a.p + left - 1, left, b.p + b.len - 1, b.len, -1);
            return back < left ? (long long)(left - back - b.len) : -1;
        }
    }
    return -1;
}
int text_contains(U hay, U needle) {
    return text_find(hay, needle) >= 0;
}
int kaelort_str_parse_i64(U h, long long *out) {
    Text *t = (Text *)h;
    if (!t || t->len == 0) return 0;
    U i = 0;
    int neg = 0;
    if (t->p[0] == '-') { neg = 1; i = 1; }
    else if (t->p[0] == '+') { i = 1; }
    if (i >= t->len) return 0;
    U limit = neg ? (1ULL << 63) : ((1ULL << 63) - 1ULL);
    U acc = 0;
    for (; i < t->len; ++i) {
        Byte c = t->p[i];
        if (c < '0' || c > '9') return 0;
        U d = (U)(c - '0');
        if (acc > (limit - d) / 10ULL) return 0;
        acc = acc * 10ULL + d;
    }
    if (neg) {
        *out = (acc == (1ULL << 63)) ? (-9223372036854775807LL - 1LL) : -(long long)acc;
    } else {
        *out = (long long)acc;
    }
    return 1;
}
static int word_is(const Byte *p, U n, const char *w) {
    U i = 0;
    for (; i < n && w[i]; ++i) if ((p[i] | 32) != (Byte)w[i]) return 0;
    return i == n && !w[i];
}
#include "decimal.c"
int text_cmp(U a,U b) {
    Text *x=(Text*)a,*y=(Text*)b;
    U n = x->len < y->len ? x->len : y->len;
    int r = n ? __builtin_memcmp(x->p, y->p, n) : 0;
    if (r) return r < 0 ? -1 : 1;
    return (x->len>y->len)-(x->len<y->len);
}
static int valid(const Byte *p,U n) {
    for(U i=0;i<n;) {
        unsigned c=p[i++];
        if (c<128) continue;
        if (c<194 || c>244) return 0;
        U left=c<224?1:c<240?2:3;
        if (n-i<left) return 0;
        if ((c==224 && p[i]<160) || (c==237 && p[i]>=160) ||
            (c==240 && p[i]<144) || (c==244 && p[i]>=144)) return 0;
        while (left--) if ((p[i++] & 192)!=128) return 0;
    }
    return 1;
}
/* Bytes that may be no text: each one that cannot be read becomes U+FFFD. */
static U text_lossy(const Byte *p, U n) {
    if (valid(p, n)) return text_make(p, n);
    U t = text_make(p, 0);
    for (U i = 0, size; i < n; i += size) {
        for (size = 1; size < 4 && i + size <= n && !valid(p + i, size); size++) {}
        if (i + size <= n && valid(p + i, size)) text_push_bytes((Text *)t, p + i, size);
        else { text_push_bytes((Text *)t, (const Byte *)"\xEF\xBF\xBD", 3); size = 1; }
    }
    return t;
}
U text_utf8(const void *data, U n) { return valid(data, n) ? text_make(data, n) : 0; }

typedef void (*SlotFn)(void *);
typedef void (*ValDrop)(U);
typedef U (*ValClone)(U);
typedef struct { Byte *p; U len; U cap; } BoxVec;
/* Ends what a box holds, and the box. A box may hold a box, and so on: a list of a million items would need a million calls inside
   each other. From DEEPEST on they are written down, and the first of them all ends them one after another. */
#define DEEPEST 1000
typedef struct { void *box; U bytes; SlotFn drop; } Later;
static _Thread_local struct { U deep, n, cap; Later *later; } ends;
static __attribute__((noinline)) void box_later(void *p, U bytes, SlotFn drop) {
    if (ends.n == ends.cap) ends.later = kaelort_realloc(ends.later, (ends.cap = ends.cap ? ends.cap * 2 : 16) * sizeof(Later));
    ends.later[ends.n++] = (Later){p, bytes, drop};
}
static __attribute__((noinline)) void box_rest(void) {
    while (ends.n) {
        Later x = ends.later[--ends.n];
        x.drop(x.box);
        box_free(x.box, x.bytes);
    }
    kaelort_free(ends.later);
    ends.later = 0;
    ends.cap = 0;
}
void box_drop(void *p, U bytes, SlotFn drop) {
    if (!drop) { box_free(p, bytes); return; }
    if (__builtin_expect(ends.deep == DEEPEST, 0)) { box_later(p, bytes, drop); return; }
    ends.deep++;
    drop(p);
    box_free(p, bytes);
    if (__builtin_expect(ends.deep == 1 && ends.n, 0)) box_rest();
    ends.deep--;
}
void slots_apply(Byte *p, U n, U stride, SlotFn fn) {
    if (fn) while(n) fn(p + --n * stride);
}
void slots_clone(BoxVec *v, U stride, SlotFn clone) {
    U bytes = v->len * stride;
    Byte *p = kaelort_alloc(bytes);
    copy_bytes(p, v->p, bytes);
    v->p = p;
    v->cap = v->len;
    slots_apply(p, v->len, stride, clone);
}
U box_clone(U h, U size, SlotFn clone) {
    void *p = kaelort_alloc(size);
    copy_bytes(p, (const Byte *)h, size);
    if (clone) clone(p);
    return (U)p;
}

/* A table keeps its items in the order they were added, one after another. `slots` finds them:
   0 is free, else the upper half holds 32 bits of the hash and the lower half the item's number + 1.
   A removed item keeps its place, marked in `dead`, until the table is built anew.
   For text keys `words` holds, for each item, the whole text if it is short and else its hash, so
   that looking up a short key never follows a pointer. */
typedef struct { U key, val; } Item;
typedef struct {
    U len, used, room, cap;  /* items alive, places taken, places there are, slots (a power of two) */
    Item *items; U *slots, *words, *dead;
    ValDrop val_drop; ValClone val_clone;
    U seed;  /* 0, or the secret of a table whose keys were made to collide */
} Table;
#define TEXT_KEYS 1   /* the kind of a table, known where it is used */
#define OWNED_VALUES 2
#define TOMB 0xFFFFFFFFULL
static U mix(U h) { h *= 11400714819323198485ULL; return h ^ h >> 32; }
/* SipHash-1-3, whose results nobody can foretell without the seed. The fast hash above has texts
   that collide whatever it starts from, so a table that is under attack changes to this one. */
static __attribute__((noinline)) U sip(const Byte *p, U n, U seed) {
    U k = seed * 0xD6E8FEB86659FD93ULL ^ seed >> 29, last = n << 56;
    U a = seed ^ 0x736F6D6570736575ULL, b = k ^ 0x646F72616E646F6DULL, c = seed ^ 0x6C7967656E657261ULL, d = k ^ 0x7465646279746573ULL;
#define TURN(x, r) (x << r | x >> (64 - r))
#define ROUND (a += b, b = TURN(b, 13) ^ a, a = TURN(a, 32), c += d, d = TURN(d, 16) ^ c, \
               a += d, d = TURN(d, 21) ^ a, c += b, b = TURN(b, 17) ^ c, c = TURN(c, 32))
    for (; n >= 8; n -= 8, p += 8) { U w = load8(p); d ^= w; ROUND; a ^= w; }
    for (U i = 0; i < n; i++) last |= (U)p[i] << 8 * i;
    d ^= last; ROUND; a ^= last; c ^= 0xFF; ROUND; ROUND; ROUND;
#undef ROUND
#undef TURN
    return a ^ b ^ c ^ d;
}
/* The top bits of the product choose the slot: keys that share low bits still spread. */
static inline U slot_of(const Table *m, U mark) { return mark >> (__builtin_clzll(m->cap) + 1); }
/* What a key is compared by: a number itself; up to 7 bytes of text with their count above them;
   the hash of a longer text, its top bit set. */
INLINE U key_word(U k, U seed, int kind) {
    if (!(kind & TEXT_KEYS)) return k;
    Text *t = (Text *)k;
    U h = t->len, n = t->len;
    if (n <= 7) {  /* byte by byte: a wide load of text that was just written would wait for it */
        U w = (n | 8) << 56;
        for (U i = 0; i < n; i++) w |= (U)t->p[i] << 8 * i;
        return w;
    }
    if (__builtin_expect(seed != 0, 0)) return sip(t->p, n, seed) | 1ULL << 63;
    for (const Byte *p = t->p, *last = p + n - 8; p < last; p += 8) h = mix(h ^ load8(p));
    return mix(h ^ load8(t->p + n - 8)) | 1ULL << 63;
}
/* The upper half of a slot, never zero there. */
INLINE U key_mark(U word, U seed) {
    U h = __builtin_expect(seed != 0, 0) ? sip((const Byte *)&word, 8, ~seed) : word * 11400714819323198485ULL;
    return (h | 1ULL << 32) & ~TOMB;
}
static int same_text(U a, U b) {
    Text *x = (Text *)a, *y = (Text *)b;
    return x->len == y->len && same_bytes(x->p, y->p, x->len);
}
static inline int alive(const Table *m, U i) { return !m->dead || !(m->dead[i / 64] >> i % 64 & 1); }
/* The slot of key `k`, or the free slot where the search ended. */
INLINE U *find(Table *m, U k, U word, U mark, int kind) {
    for (U pos = slot_of(m, mark);; pos++) {
        U *s = &m->slots[pos & (m->cap - 1)];
        if (!*s) return s;
        if ((*s & ~TOMB) == mark) {
            U i = (*s & TOMB) - 1;
            if (!(kind & TEXT_KEYS)) { if (m->items[i].key == k) return s; }
            else if (m->words[i] == word && (!(word >> 63) || same_text(m->items[i].key, k))) return s;
        }
    }
}
static __attribute__((noinline)) void table_rebuild(Table *m, U cap, int kind) {
    if (cap > 1ULL << 32) stop("a map or a set cannot be that large");
    U room = cap / 4 * 3, n = 0;
    Item *items = m->items;
    U *slots = kaelort_alloc(cap * sizeof(U));
    __builtin_memset(slots, 0, cap * sizeof(U));
    if (room > m->room) {
        items = kaelort_realloc(items, room * sizeof(Item));
        if (kind & TEXT_KEYS) m->words = kaelort_realloc(m->words, room * sizeof(U));
    }
    Table old = *m;
    m->items = items; m->slots = slots; m->cap = cap;
    if (room > m->room) m->room = room;
    /* The old slots still know every hash. */
    if (old.slots && !old.dead) {
        for (U i = 0; i < old.cap; i++) if (old.slots[i]) {
            U pos = slot_of(m, old.slots[i]);
            while (slots[pos & (cap - 1)]) pos++;
            slots[pos & (cap - 1)] = old.slots[i];
        }
    } else if (old.slots) {
        U *moved = kaelort_alloc((old.used + 1) * sizeof(U));
        for (U i = 0; i < old.used; i++) if (alive(&old, i)) {
            items[n] = items[i];
            if (kind & TEXT_KEYS) m->words[n] = m->words[i];
            moved[i] = ++n;
        }
        for (U i = 0; i < old.cap; i++) if (old.slots[i] > TOMB) {
            U pos = slot_of(m, old.slots[i]);
            while (slots[pos & (cap - 1)]) pos++;
            slots[pos & (cap - 1)] = (old.slots[i] & ~TOMB) | moved[(old.slots[i] & TOMB) - 1];
        }
        kaelort_free(moved);
        m->used = n;
    }
    kaelort_free(old.slots); kaelort_free(old.dead);
    m->dead = 0;
}
/* The hash above is fast and known to everyone, so whoever chooses the keys can make them all collide
   and each search a walk over the whole table. Keys that end up this far from their slot do not
   happen by chance: from then on the table uses a hash with a random secret. */
#define TOO_FAR 512
extern U kaelort_random_u64(void);
static __attribute__((noinline)) void table_harden(Table *m, int kind) {
    m->seed = kaelort_random_u64() | 1;
    __builtin_memset(m->slots, 0, m->cap * sizeof(U));
    for (U i = 0; i < m->used; i++) if (alive(m, i)) {
        U word = key_word(m->items[i].key, m->seed, kind), mark = key_mark(word, m->seed), pos = slot_of(m, mark);
        if (kind & TEXT_KEYS) m->words[i] = word;
        while (m->slots[pos & (m->cap - 1)]) pos++;
        m->slots[pos & (m->cap - 1)] = mark | (i + 1);
    }
}
U table_new(U n, ValDrop drop, ValClone clone, int kind) {
    Table *m = kaelort_alloc(sizeof *m);
    *m = (Table){.val_drop = drop, .val_clone = clone};
    if (n) {
        U cap = 8;
        if (n > 1ULL << 32) stop("a map or a set cannot be that large");
        while (cap / 4 * 3 < n) cap *= 2;
        table_rebuild(m, cap, kind);
    }
    return (U)m;
}
/* Add a key that is not there; `s` is where the search for it ended. */
INLINE void table_add(Table *m, U k, U v, U word, U mark, U *s, int kind) {
    if (__builtin_expect(m->used >= m->room, 0)) {
        /* Half of the places dead: the same size is enough. */
        table_rebuild(m, !m->cap ? 8 : m->len * 2 > m->room ? m->cap * 2 : m->cap, kind);
        s = 0;
    } else if (__builtin_expect((((U)(s - m->slots) - slot_of(m, mark)) & (m->cap - 1)) > TOO_FAR, 0) && !m->seed) {
        table_harden(m, kind);
        word = key_word(k, m->seed, kind);
        mark = key_mark(word, m->seed);
        s = 0;
    }
    if (!s) {
        U pos = slot_of(m, mark);
        while (m->slots[pos & (m->cap - 1)]) pos++;
        s = &m->slots[pos & (m->cap - 1)];
    }
    m->items[m->used] = (Item){k, v};
    if (kind & TEXT_KEYS) m->words[m->used] = word;
    *s = mark | ++m->used;
    m->len++;
}
/* A key that is only `lent` is copied if it is new; any other belongs to the table from here on. */
INLINE void insert(Table *m, U k, U v, int kind, int lent) {
    U word = key_word(k, m->seed, kind), mark = key_mark(word, m->seed), *s = m->cap ? find(m, k, word, mark, kind) : 0;
    if (s && *s) {  /* the equal key that is there stays */
        Item *e = &m->items[(*s & TOMB) - 1];
        if (kind & TEXT_KEYS && !lent) text_drop(k);
        if (kind & OWNED_VALUES) m->val_drop(e->val);
        e->val = v;
        return;
    }
    table_add(m, lent ? text_copy(k) : k, v, word, mark, s, kind);
}
INLINE int add_to_set(Table *m, U k, int kind) {
    U word = key_word(k, m->seed, kind), mark = key_mark(word, m->seed), *s = m->cap ? find(m, k, word, mark, kind) : 0;
    if (s && *s) {
        if (kind & TEXT_KEYS) text_drop(k);
        return 0;
    }
    table_add(m, k, 1, word, mark, s, kind);
    return 1;
}
INLINE U lookup(Table *m, U k, int kind) {
    if (!m->len) return 0;
    U word = key_word(k, m->seed, kind), *s = find(m, k, word, key_mark(word, m->seed), kind);
    return *s ? (U)&m->items[(*s & TOMB) - 1].val : 0;
}
INLINE int take_out(Table *m, U k, int kind) {
    if (!m->len) return 0;
    U word = key_word(k, m->seed, kind), *s = find(m, k, word, key_mark(word, m->seed), kind);
    if (!*s) return 0;
    U i = (*s & TOMB) - 1;
    if (kind & TEXT_KEYS) text_drop(m->items[i].key);
    if (kind & OWNED_VALUES) m->val_drop(m->items[i].val);
    if (!m->dead) {
        U size = (m->room / 64 + 1) * sizeof(U);
        m->dead = kaelort_alloc(size);
        __builtin_memset(m->dead, 0, size);
    }
    m->dead[i / 64] |= 1ULL << i % 64;
    *s = TOMB;
    m->len--;
    return 1;
}
/* One function per kind of table: INLINE keeps the compiler from sharing one body among them.
   A lookup is small enough to go where it is called, which saves reading a text just built. */
#define FOR_KIND(n) \
    void table_insert##n(U h, U k, U v) { insert((Table *)h, k, v, n, 0); } \
    int table_remove##n(U h, U k) { return take_out((Table *)h, k, n); }
#define FOR_KEYS(n) \
    __attribute__((always_inline)) U table_lookup##n(U h, U k) { return lookup((Table *)h, k, n); } \
    int set_insert##n(U h, U k) { return add_to_set((Table *)h, k, n); }
FOR_KIND(0) FOR_KIND(1) FOR_KIND(2) FOR_KIND(3) FOR_KEYS(0) FOR_KEYS(1)
void table_keep1(U h, U k, U v) { insert((Table *)h, k, v, 1, 1); }
void table_keep3(U h, U k, U v) { insert((Table *)h, k, v, 3, 1); }
void table_clear(U h, int kind) {
    Table *m = (Table *)h;
    if (!h || !m->used) return;
    for (U i = m->used; i--;) if (alive(m, i)) {  /* the last one first, like every other list */
        if (kind & TEXT_KEYS) text_drop(m->items[i].key);
        if (kind & OWNED_VALUES) m->val_drop(m->items[i].val);
    }
    __builtin_memset(m->slots, 0, m->cap * sizeof(U));
    kaelort_free(m->dead);
    m->dead = 0;
    m->len = m->used = 0;
}
/* The item after `at` (the first one for 0), or 0. */
__attribute__((always_inline)) Item *table_next(U h, Item *at) {
    Table *m = (Table *)h;
    if (!m) return 0;
    for (U i = at ? (U)(at - m->items) + 1 : 0; i < m->used; i++) if (alive(m, i)) return &m->items[i];
    return 0;
}
void table_keys(U h, int kind, U elem_sz, void **out_p, U *out_len, U *out_cap) {
    Table *m = (Table *)h;
    *out_p = 0;
    *out_len = *out_cap = m ? m->len : 0;
    if (!*out_len) return;
    Byte *buf = kaelort_alloc(m->len * elem_sz), *p = buf;
    for (U i = 0; i < m->used; i++) if (alive(m, i)) {
        U k = kind & TEXT_KEYS ? text_copy(m->items[i].key) : m->items[i].key;
        if (elem_sz == 8) __builtin_memcpy(p, &k, 8); else __builtin_memcpy(p, &k, elem_sz);
        p += elem_sz;
    }
    *out_p = buf;
}
void table_drop(U h, int kind) {
    if (!h) return;
    Table *m = (Table *)h;
    table_clear(h, kind);
    kaelort_free(m->items);
    kaelort_free(m->slots);
    kaelort_free(m->words);
    kaelort_free(m);
}
U table_copy(U h, int kind) {
    Table *m = (Table *)h;
    U copy = table_new(m->len, m->val_drop, m->val_clone, kind);
    for (U i = 0; i < m->used; i++) if (alive(m, i))
        insert((Table *)copy, kind & TEXT_KEYS ? text_copy(m->items[i].key) : m->items[i].key,
               kind & OWNED_VALUES ? m->val_clone(m->items[i].val) : m->items[i].val, kind, 0);
    return copy;
}
/* The value behind what a lookup found, as a copy; 0 for nothing. */
U table_get(U h, U p) { return p ? ((Table *)h)->val_clone(*(U *)p) : 0; }
U table_peek(U p) { return p ? *(U *)p : 0; }

/* ---- Sorting numbers of 64 and 32 bits ----
   Functions marked INLINE take the size of an element, 8 or 4, and are compiled once for each. */
typedef long long I;
INLINE I number(const Byte *p, U i, int size) {
    if (size == 8) return ((const I *)p)[i];
    return ((const int *)p)[i];
}
INLINE void put(Byte *p, U i, I x, int size) {
    if (size == 8) ((I *)p)[i] = x; else ((int *)p)[i] = (int)x;
}
#ifdef __AVX2__
#include <immintrin.h>
typedef __m256i V;
#define FEW 32
#define MIDDLE 1024
/* Four numbers, as 64-bit ones. */
INLINE V load_four(const Byte *p, int size) {
    return size == 8 ? _mm256_loadu_si256((const V *)p) : _mm256_cvtepi32_epi64(_mm_loadu_si128((const __m128i *)p));
}
/* For each set of lanes that are too large: the order that moves them to the end. */
#define P(a, b, c, d) {2 * a, 2 * a + 1, 2 * b, 2 * b + 1, 2 * c, 2 * c + 1, 2 * d, 2 * d + 1}
#define ORDERS P(0,1,2,3), P(1,2,3,0), P(0,2,3,1), P(2,3,0,1), P(0,1,3,2), P(1,3,0,2), P(0,3,1,2), P(3,0,1,2), \
               P(0,1,2,3), P(1,2,0,3), P(0,2,1,3), P(2,0,1,3), P(0,1,2,3), P(1,0,2,3), P(0,1,2,3), P(0,1,2,3)
static const int split_order[16][8] __attribute__((aligned(32))) = {ORDERS};
#undef P
#define P(a, b, c, d) {2 * a, 2 * b, 2 * c, 2 * d}
static const int split_order_32[16][8] __attribute__((aligned(32))) = {ORDERS};
#undef P
/* Store four numbers at both places, those up to `limit` first; how many are above it. */
INLINE U split_four(V x, V limit, Byte *a, Byte *b, int size) {
    unsigned bits = (unsigned)_mm256_movemask_pd((__m256d)_mm256_cmpgt_epi64(x, limit));
    V order = _mm256_load_si256((const V *)(size == 8 ? split_order : split_order_32)[bits]);
    V y = _mm256_permutevar8x32_epi32(x, order);
    if (size == 8) { _mm256_storeu_si256((V *)a, y); _mm256_storeu_si256((V *)b, y); }
    else { _mm_storeu_si128((__m128i *)a, _mm256_castsi256_si128(y)); _mm_storeu_si128((__m128i *)b, _mm256_castsi256_si128(y)); }
    return (U)__builtin_popcount(bits);
}
/* Put the elements of from[0..n) up to `limit` first, in to[0..n), and count them: n <= MIDDLE,
   and `to` may be `from`. The others wait in a buffer, which fills from its end. */
INLINE U split_middle(const Byte *from, U n, Byte *to, I limit, int size) {
    I room[MIDDLE + 4];
    Byte *large = (Byte *)room, *first = large + (MIDDLE + 4) * size, *few = to;
    U i = 0;
    V limits = _mm256_set1_epi64x(limit);
    for (; i + 4 <= n; i += 4) {
        U c = split_four(load_four(from + i * size, size), limits, few, first - 4 * size, size);
        few += (4 - c) * size; first -= c * size;
    }
    for (; i < n; i++) {
        I x = number(from, i, size);
        put(few, 0, x, size); put(first - size, 0, x, size);
        few += x <= limit ? size : 0; first -= x > limit ? size : 0;
    }
    __builtin_memcpy(few, first, (U)(to + n * size - few));
    return (U)(few - to) / size;
}
/* Put the elements up to `limit` first; how many they are. */
INLINE U split(Byte *p, U n, I limit, int size) {
    if (n <= MIDDLE) return split_middle(p, n, p, limit, size);
    V limits = _mm256_set1_epi64x(limit);
    /* 32 elements of each end wait in a buffer; reading at the end with less room keeps enough of it. */
    enum { STEP = 32 };
    I room[3 * STEP];
    Byte *kept = (Byte *)room;
    U step = STEP * size;
    __builtin_memcpy(kept, p, step);
    __builtin_memcpy(kept + step, p + n * size - step, step);
    Byte *l = p + step, *r = p + n * size - step, *to = p, *end = p + n * size;
    while ((U)(r - l) >= step) {
        int left = l - to <= end - r;
        Byte *from = left ? l : r - step;
        l += left ? step : 0; r -= left ? 0 : step;
        V x[8];
        for (int i = 0; i < 8; i++) x[i] = load_four(from + 4 * i * size, size);
        for (int i = 0; i < 8; i++) {
            U c = split_four(x[i], limits, to, end - 4 * size, size);
            to += (4 - c) * size; end -= c * size;
        }
    }
    U rest = (U)(r - l);
    __builtin_memcpy(kept + 2 * step, l, rest);
    U k = split_middle(kept, 2 * STEP + rest / size, kept, limit, size);
    __builtin_memcpy(to, kept, 2 * step + rest);
    return (U)(to - p) / size + k;
}
static inline void order(V *a, V *b) {
    V swap = _mm256_and_si256(_mm256_xor_si256(*a, *b), _mm256_cmpgt_epi64(*a, *b));
    *a = _mm256_xor_si256(*a, swap);
    *b = _mm256_xor_si256(*b, swap);
}
static inline V reversed(V v) { return _mm256_permute4x64_epi64(v, 0x1B); }
/* Sort within every pair of vectors of a bitonic sequence. */
static inline void finish(V *a, V *b) {
    V x = _mm256_permute2x128_si256(*a, *b, 0x20), y = _mm256_permute2x128_si256(*a, *b, 0x31);
    order(&x, &y);
    V u = _mm256_unpacklo_epi64(x, y), w = _mm256_unpackhi_epi64(x, y);
    order(&u, &w);
    x = _mm256_unpacklo_epi64(u, w); y = _mm256_unpackhi_epi64(u, w);
    *a = _mm256_permute2x128_si256(x, y, 0x20); *b = _mm256_permute2x128_si256(x, y, 0x31);
}
/* Merge the sorted halves of v[0..n), n vectors, a power of two. */
INLINE void merge_halves(V *v, int n) {
    #pragma clang loop unroll(full)
    for (int i = 0; i < n / 2; i++) {
        V hi = reversed(v[n - 1 - i]);
        order(&v[i], &hi);
        v[n - 1 - i] = hi;  /* the upper half stays in reverse; a bitonic sequence may */
    }
    for (int d = n / 4; d; d /= 2)
        for (int i = 0; i < n; i += 2 * d) for (int j = i; j < i + d; j++) order(&v[j], &v[j + d]);
    for (int i = 0; i < n; i += 2) finish(&v[i], &v[i + 1]);
}
static inline void turn(V *a, V *b, V *c, V *d) {
    V e = _mm256_unpacklo_epi64(*a, *b), f = _mm256_unpackhi_epi64(*a, *b);
    V g = _mm256_unpacklo_epi64(*c, *d), h = _mm256_unpackhi_epi64(*c, *d);
    *a = _mm256_permute2x128_si256(e, g, 0x20); *b = _mm256_permute2x128_si256(f, h, 0x20);
    *c = _mm256_permute2x128_si256(e, g, 0x31); *d = _mm256_permute2x128_si256(f, h, 0x31);
}
/* Sort n <= 4 * rows elements; the places that are left over hold the largest number. */
INLINE void sort_rows(Byte *p, U n, int rows, int size) {
    V v[8], used[8], count = _mm256_set1_epi64x((I)n), most = _mm256_set1_epi64x(0x7FFFFFFFFFFFFFFFLL);
    const V halves = _mm256_setr_epi32(0, 2, 4, 6, 0, 2, 4, 6);
    #pragma clang loop unroll(full)
    for (int i = 0; i < rows; i++) {
        V x, m = _mm256_cmpgt_epi64(count, _mm256_setr_epi64x(4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3));
        if (size == 8) x = _mm256_maskload_epi64((I *)p + 4 * i, m);
        else x = _mm256_cvtepi32_epi64(_mm_maskload_epi32((int *)p + 4 * i, _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(m, halves))));
        used[i] = m;
        v[i] = _mm256_blendv_epi8(most, x, m);
    }
    static const Byte net4[5][2] = {{0,2},{1,3},{0,1},{2,3},{1,2}};
    static const Byte net8[19][2] = {{0,2},{1,3},{4,6},{5,7},{0,4},{1,5},{2,6},{3,7},{0,1},{2,3},{4,5},{6,7},
                                     {2,4},{3,5},{1,4},{3,6},{1,2},{3,4},{5,6}};
    #pragma clang loop unroll(full)
    for (int i = 0; i < (rows == 4 ? 5 : 19); i++)
        if (rows == 4) order(&v[net4[i][0]], &v[net4[i][1]]); else order(&v[net8[i][0]], &v[net8[i][1]]);
    turn(v, v + 1, v + 2, v + 3);
    if (rows == 4) {
        merge_halves(v, 2); merge_halves(v + 2, 2);
        merge_halves(v, 4);
    } else {
        turn(v + 4, v + 5, v + 6, v + 7);
        V w[8] = {v[0], v[4], v[1], v[5], v[2], v[6], v[3], v[7]};
        merge_halves(w, 4); merge_halves(w + 4, 4);
        merge_halves(w, 8);
        #pragma clang loop unroll(full)
        for (int i = 0; i < 8; i++) v[i] = w[i];
    }
    #pragma clang loop unroll(full)
    for (int i = 0; i < rows; i++) {
        if (size == 8) _mm256_maskstore_epi64((I *)p + 4 * i, used[i], v[i]);
        else _mm_maskstore_epi32((int *)p + 4 * i, _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(used[i], halves)),
                                 _mm256_castsi256_si128(_mm256_permutevar8x32_epi32(v[i], halves)));
    }
}
INLINE void sort_small(Byte *p, U n, int size) {
    if (n > 16) sort_rows(p, n, 8, size);
    else if (n > 1) sort_rows(p, n, 4, size);
}
#else
#define FEW 24
INLINE U split(Byte *p, U n, I limit, int size) {
    U k = 0;
    for (U i = 0; i < n; i++) {
        I x = number(p, i, size);
        put(p, i, number(p, k, size), size); put(p, k, x, size);
        k += x <= limit;
    }
    return k;
}
INLINE void sort_small(Byte *p, U n, int size) {
    for (U i = 1; i < n; i++) {
        I x = number(p, i, size), y;
        U j = i;
        for (; j && (y = number(p, j - 1, size)) > x; j--) put(p, j, y, size);
        put(p, j, x, size);
    }
}
#endif
static inline I median3(I a, I b, I c) {
    I lo = a < b ? a : b, hi = a < b ? b : a;
    return c < lo ? lo : c > hi ? hi : c;
}
INLINE void swap_numbers(Byte *p, U i, U j, int size) {
    I x = number(p, i, size);
    put(p, i, number(p, j, size), size); put(p, j, x, size);
}
INLINE void sort_heap(Byte *p, U n, int size) {
    for (U i = n + n / 2; i-- > 0;) {
        U r = 0, m = i;
        if (i >= n) { r = i - n; m = n; } else swap_numbers(p, 0, i, size);
        for (U c; (c = 2 * r + 1) < m; r = c) {
            if (c + 1 < m && number(p, c, size) < number(p, c + 1, size)) c++;
            if (number(p, r, size) >= number(p, c, size)) break;
            swap_numbers(p, r, c, size);
        }
    }
}
/* A loop over the larger part; `self` sorts the smaller one, `cut` is split(). */
INLINE void quicksort(Byte *p, U n, int depth, int size, void (*self)(Byte *, U, int), U (*cut)(Byte *, U, I)) {
    while (n > FEW) {
        if (!depth--) { sort_heap(p, n, size); return; }
        U s = n / 8;
        #define AT(i) number(p, i, size)
        I pivot = median3(AT(s), AT(4 * s), AT(7 * s));
        if (n > 128) pivot = median3(pivot, median3(AT(2 * s), AT(3 * s + 1), AT(5 * s)), median3(AT(s + 3), AT(6 * s), AT(7 * s + 5)));
        #undef AT
        U k = cut(p, n, pivot);
        if (k == n) {  /* the pivot is the largest: those equal to it are in place */
            if (pivot == (I)(1ULL << 63)) return;
            n = cut(p, n, pivot - 1);
            continue;
        }
        Byte *right = p + k * size;
        if (k < n - k) { self(p, k, depth); p = right; n -= k; } else { self(right, n - k, depth); n = k; }
    }
    sort_small(p, n, size);
}
#define FOR_SIZE(size) \
    static __attribute__((noinline)) U split_##size(Byte *p, U n, I limit) { return split(p, n, limit, size); } \
    static void sort_##size(Byte *p, U n, int depth) { quicksort(p, n, depth, size, sort_##size, split_##size); }
FOR_SIZE(8) FOR_SIZE(4)
enum { SIGNED, UNSIGNED, FLOATING, DOWN = 4, HALF = 8 };
/* Numbers of each kind as signed ones in the same order, and back again. -0.0 comes before 0.0, and
   what is not a number after all numbers. */
INLINE void to_signed(Byte *p, U n, int kind, int back) {
    U flip = kind & DOWN ? ~0ULL : 0, top = 1ULL << 63, none = 0x7FF8ULL << 48;
    if (kind & HALF) {
        unsigned *q = (unsigned *)p;
        for (U i = 0; i < n; i++) {
            unsigned x = q[i];
            if (back) x ^= (unsigned)flip;
            if ((kind & 3) == FLOATING) {
                if (!back && (x & 0x7FFFFFFF) > 0x7F800000) x = 0x7FC00000;
                x ^= (unsigned)((int)x >> 31) >> 1;
            } else if (kind & 3) x ^= 1U << 31;
            q[i] = back ? x : x ^ (unsigned)flip;
        }
        return;
    }
    U *q = (U *)p;
    for (U i = 0; i < n; i++) {
        U x = q[i];
        if (back) x ^= flip;
        if ((kind & 3) == FLOATING) {
            if (!back && (x & ~top) > 0x7FFULL << 52) x = none;
            x ^= (U)((I)x >> 63) >> 1;
        } else if (kind & 3) x ^= top;
        q[i] = back ? x : x ^ flip;
    }
}
void sort_numbers(Byte *p, U n, int kind) {
    int size = kind & HALF ? 4 : 8;
    if (n < 2) return;
    if (kind & 7) to_signed(p, n, kind, 0);
    U run = 1;
    while (run < n && number(p, run - 1, size) <= number(p, run, size)) run++;
    if (run == 1) while (run < n && number(p, run - 1, size) > number(p, run, size)) run++;
    if (run < n) { if (size == 8) sort_8(p, n, 64); else sort_4(p, n, 64); }
    else if (number(p, 0, size) > number(p, 1, size)) for (U i = 0; i < n / 2; i++) swap_numbers(p, i, n - 1 - i, size);
    if (kind & 7) to_signed(p, n, kind, 1);
}

#include "threads.c"
#include "system.c"

/* ---- the clock ----
   In a test nobody waits: sleep() puts the clock forward and lets the other threads go on. */
static int testing;
static U test_seed, slept;
#ifdef _WIN32
extern int QueryPerformanceCounter(long long *);
extern int QueryPerformanceFrequency(long long *);
static U ticks(void) {
    long long cnt = 0, freq = 1;
    QueryPerformanceCounter(&cnt);
    QueryPerformanceFrequency(&freq);
    if (freq <= 0) return 0;
    U c = (U)cnt, f = (U)freq;
    return (c / f) * 1000000000ULL + ((c % f) * 1000000000ULL) / f;
}
#elif defined(__APPLE__)
static U ticks(void) {
    struct KaeloTimespec ts = {0, 0};
    /* CLOCK_UPTIME_RAW = 8 on Apple Darwin (arm64/x86_64) */
    if (clock_gettime(8, &ts) != 0) return 0;
    return (U)ts.tv_sec * 1000000000ULL + (U)ts.tv_nsec;
}
#else
static U ticks(void) {
    struct KaeloTimespec ts = {0, 0};
    if (clock_gettime(1, &ts) != 0) return 0;
    return (U)ts.tv_sec * 1000000000ULL + (U)ts.tv_nsec;
}
#endif

#ifdef _WIN32
extern void Sleep(unsigned long);
extern int SwitchToThread(void);
#define let_others_go_on SwitchToThread
#else
extern int nanosleep(const struct KaeloTimespec *, struct KaeloTimespec *);
extern int sched_yield(void);
#define let_others_go_on sched_yield
#endif
extern void exit(int) __attribute__((noreturn));
extern int fflush(KaeloFile *);
U kaelort_clock_ns(void) { return ticks() + __atomic_load_n(&slept, __ATOMIC_RELAXED); }
double kaelort_now(void) { return (double)kaelort_clock_ns() / 1e9; }
static long long asked_time(int here) {
#ifdef _WIN32
    unsigned t[2];
#else
    long long t[1];
#endif
    time_now(t);
    return (here ? on_the_wall(t) : since_1970(t)) + (long long)(__atomic_load_n(&slept, __ATOMIC_RELAXED) / 1000000000);
}
long long kaelort_clock_unix(void) { return asked_time(0); }
long long kaelort_clock_local(void) { return asked_time(1); }
static void rest(double seconds) {
#ifdef _WIN32
    for (double ms = seconds * 1000; ms > 0; ms -= 1e6) Sleep(ms > 1e6 ? 1000000 : (unsigned)(ms + 0.999));
#else
    struct KaeloTimespec ts = {(long long)seconds, (long long)((seconds - (double)(long long)seconds) * 1e9)};
    while (nanosleep(&ts, &ts) != 0) {}
#endif
}
void kaelort_sleep(double seconds) {
    if (!(seconds > 0)) return;
    if (seconds > 1e9) seconds = 1e9;
    if (!testing) { rest(seconds); return; }
    __atomic_fetch_add(&slept, (U)(seconds * 1e9), __ATOMIC_RELAXED);
    let_others_go_on();
}

/* ---- random(): ChaCha with 20 rounds, started by the system, so nobody can work out the next number ---- */
#ifdef _WIN32
extern int rand_s(unsigned *);
static void entropy(unsigned *out, U n) { for (U i = 0; i < n; i++) if (rand_s(&out[i])) stop("the system gives no random numbers"); }
#else
extern int getentropy(void *, U);
static void entropy(unsigned *out, U n) { if (getentropy(out, n * 4)) stop("the system gives no random numbers"); }
#endif
#define TURN(a, b, c, d) a += b; d ^= a; d = d << 16 | d >> 16; c += d; b ^= c; b = b << 12 | b >> 20; \
    a += b; d ^= a; d = d << 8 | d >> 24; c += d; b ^= c; b = b << 7 | b >> 25;
static U test_round, test_thread;  /* which test it is, and how many threads have asked in it: `kaelo test` repeats every number */
U kaelort_random_u64(void) {
    static __thread struct { unsigned key[8]; U round, left, test; U out[8]; } r;
    if (testing && r.test != test_round) {
        U thread = __atomic_fetch_add(&test_thread, 1, __ATOMIC_RELAXED);
        r.test = test_round; r.round = 1; r.left = 0;
        r.key[0] = (unsigned)test_seed; r.key[1] = (unsigned)(test_seed >> 32); r.key[2] = (unsigned)thread;
    }
    if (!r.left) {
        if (r.round++ % 65536 == 0 && !testing) entropy(r.key, 8);
        unsigned in[16] = {0x61707865, 0x3320646e, 0x79622d32, 0x6b206574}, x[16];
        for (int i = 0; i < 8; i++) in[4 + i] = r.key[i];
        in[12] = (unsigned)r.round; in[13] = (unsigned)(r.round >> 32);
        for (int i = 0; i < 16; i++) x[i] = in[i];
        for (int i = 0; i < 10; i++) {
            TURN(x[0], x[4], x[8], x[12]) TURN(x[1], x[5], x[9], x[13]) TURN(x[2], x[6], x[10], x[14]) TURN(x[3], x[7], x[11], x[15])
            TURN(x[0], x[5], x[10], x[15]) TURN(x[1], x[6], x[11], x[12]) TURN(x[2], x[7], x[8], x[13]) TURN(x[3], x[4], x[9], x[14])
        }
        for (int i = 0; i < 8; i++) r.out[i] = (U)(x[2 * i] + in[2 * i]) << 32 | (x[2 * i + 1] + in[2 * i + 1]);
        r.left = 8;
    }
    U v = r.out[--r.left];
    r.out[r.left] = 0;  /* a number that was given out is not kept */
    return v;
}
/* Every byte is looked at, whatever the first ones were. */
U secret_differ(U a, U b) {
    Text *x = (Text *)a, *y = (Text *)b;
    U other = x->len ^ y->len;
    if (!other) for (U i = 0; i < x->len; i++) other |= ((volatile Byte *)x->p)[i] ^ ((volatile Byte *)y->p)[i];
    return other;
}
/* `volatile`: the compiler may not skip it because nobody reads the bytes again. */
void secret_wipe(U h) {
    Text *t = (Text *)h;
    for (U i = 0; i < t->cap; i++) ((volatile Byte *)t->p)[i] = 0;
    /* A text that has grown began in here. */
    if (t->cap) for (U i = 0; i < sizeof ((Owned *)t)->small; i++) ((volatile Byte *)((Owned *)t)->small)[i] = 0;
}
double kaelort_random_unit(void) { return (double)(kaelort_random_u64() >> 11) * (1.0 / 9007199254740992.0); }
/* Every number from lo to last equally often. */
long long kaelort_random_between(long long lo, long long last) {
    if (last < lo) stop("random() needs a range that is not empty");
    U span = (U)last - (U)lo + 1, low, v;
    if (!span) return (long long)kaelort_random_u64();
    low = -span % span;
    do v = kaelort_random_u64(); while (v < low);
    return (long long)((U)lo + v % span);
}

/* ---- Rng, printing, and stopping with a reason ---- */
U kaelort_rng_next_u64(U *state) {
    U z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

double kaelort_rng_next_f64(U *state) {
    U r = kaelort_rng_next_u64(state) >> 11;
    return (double)r * (1.0 / 9007199254740992.0);
}

long long kaelort_rng_range_i64(U *state, long long lo, long long hi) {
    if (hi <= lo) stop("random numbers need a range that is not empty");
    U span = (U)hi - (U)lo;   /* unsigned: hi - lo can exceed INT64_MAX */
    return (long long)((U)lo + kaelort_rng_next_u64(state) % span);
}

extern int printf(const char *, ...);
extern int fflush(KaeloFile *);
extern int fprintf(KaeloFile *, const char *, ...);
#ifdef _WIN32
extern KaeloFile *__acrt_iob_func(unsigned);
static KaeloFile *kaelort_stderr(void) { return __acrt_iob_func(2); }
static KaeloFile *kaelort_stdout(void) { return __acrt_iob_func(1); }
#elif defined(__APPLE__)
extern KaeloFile *__stderrp;
static KaeloFile *kaelort_stderr(void) { return __stderrp; }
extern KaeloFile *__stdoutp;
static KaeloFile *kaelort_stdout(void) { return __stdoutp; }
#else
extern KaeloFile *stderr;
static KaeloFile *kaelort_stderr(void) { return stderr; }
extern KaeloFile *stdout;
static KaeloFile *kaelort_stdout(void) { return stdout; }
#endif

void kaelort_println_str(U text_h) {
    if (!text_h) return;
    Text *t = (Text *)text_h;
    if (t->len) fwrite(t->p, 1, t->len, kaelort_stdout());
    fwrite("\n", 1, 1, kaelort_stdout());
    fflush(kaelort_stdout());
}

void kaelort_print_str(U text_h) {
    if (!text_h) return;
    Text *t = (Text *)text_h;
    if (t->len) fwrite(t->p, 1, t->len, kaelort_stdout());
    fflush(kaelort_stdout());
}

extern void exit(int) __attribute__((noreturn));
extern long long kaelort_alloc_count(void);
extern long long kaelort_free_count(void);
extern long long kaelort_live_bytes(void);

static U kaelort_cur_fuzz_seed_g = 0;
static int kaelort_in_fuzz_g = 0;

void kaelort_set_fuzz_seed(U seed, int active) {
    kaelort_cur_fuzz_seed_g = seed;
    kaelort_in_fuzz_g = active;
}

/* One thread ends the program. Another one that wants to, too, waits here until that is done: two at once would mix their words. */
static void alone(void) {
    static int ending;
    static _Thread_local int me;
    if (__atomic_exchange_n(&ending, 1, __ATOMIC_ACQ_REL) && !me) for (;;) rest(1e9);
    me = 1;
}
static __attribute__((noreturn, cold)) void stop_with(const Byte *reason, U size, const char *file, long long line, long long col) {
    alone();
    fflush(kaelort_stdout());
    fprintf(kaelort_stderr(), "stopped: ");
    fwrite(reason, 1, size, kaelort_stderr());
    if (file) fprintf(kaelort_stderr(), " at %s:%lld:%lld", file, line, col);
    fprintf(kaelort_stderr(), kaelort_in_fuzz_g ? "\nseed %llu\n" : "\n", (unsigned long long)kaelort_cur_fuzz_seed_g);
    fflush(kaelort_stderr());
    exit(101);
}
/* Also where a lock of this runtime is held, and where no thread of the program will ever go on. */
static void stop_now(const char *reason, const char *file, long long line, long long col) {
    U size = 0;
    while (reason[size]) size++;
    stop_with((const Byte *)reason, size, file, line, col);
}
static void say(const Byte *p, U n) {
    if (n > sizeof said.text - 1 - said.len) {
        n = sizeof said.text - 1 - said.len;
        while (n && (p[n] & 0xC0) == 0x80) n--;  /* not in the middle of a letter */
    }
    copy_bytes(said.text + said.len, p, n);
    said.text[said.len += n] = 0;
}
static void say_words(const char *s) { U n = 0; while (s[n]) n++; say((const Byte *)s, n); }
static void say_number(long long x) {
    Byte digits[20];
    U n = sizeof digits;
    do digits[--n] = (Byte)('0' + x % 10); while (x /= 10);
    say(digits + n, sizeof digits - n);
}
/* Goes on where the stop is taken, if it is. */
static void stop_taken(const Byte *reason, U size, const char *file, long long line, long long col) {
    if (!can_take()) return;
    said.len = 0;
    say(reason, size);
    if (file) { say_words(" at "); say_words(file); say_words(":"); say_number(line); say_words(":"); say_number(col); }
    jump(take->registers, 1);
}
static void stop_again(const Said *why) {
    stop_taken(why->text, why->len, 0, 0, 0);
    first_to_stop();
    stop_with(why->text, why->len, 0, 0, 0);
}
/* What an exported function does, for whoever calls it; 1 if it stopped itself, and kaelort_stop_text then says why. */
int kaelort_take(void (*work)(void *), void *frame) {
    said.len = 0;
    said.text[0] = 0;
    if (!__atomic_load_n(&stops_are_taken, __ATOMIC_RELAXED)) { work(frame); return 0; }
    Take here;
    take_set(&here);
    if (!SET_JUMP(&here)) {
        work(frame);
        take = here.outer;
        said.len = 0;  /* of a function that this one called from outside */
        return 0;
    }
    take_over(&here);
    return 1;
}
void kaelort_take_stops(int on) { __atomic_store_n(&stops_are_taken, on, __ATOMIC_RELAXED); }
/* Why the last exported function that this thread called stopped itself; 0 if it did not. */
const char *kaelort_stop_text(void) { return said.len ? (const char *)said.text : 0; }

void stop_at(const char *reason, const char *file, long long line, long long col) {
    U size = 0;
    while (reason[size]) size++;
    stop_taken((const Byte *)reason, size, file, line, col);
    first_to_stop();
    stop_now(reason, file, line, col);
}
static void stop(const char *reason) { stop_at(reason, 0, 0, 0); }
void kaelort_exit(int code) { alone(); fflush(0); exit(code); }

#include "gpu.c"

/* ---- tests ---- */
typedef struct {
    const char *name;
    long long rounds;   /* 0: runs once; otherwise fn takes a random generator and runs this often */
    void *fn;
} KaeloTest;

/* RESULT, name, exit code (103: memory is left behind), allocations, bytes left, seed */
static int kaelort_test_result(const KaeloTest *t, long long made, long long freed, long long left, U seed) {
    int code = left != 0 || made != freed ? 103 : 0;
    if (code) fprintf(kaelort_stderr(), "stopped: %lld of %lld pieces of memory are left behind (%lld bytes)\n", made - freed, made, left);
    printf("RESULT\t%s\t%d\t%lld\t%lld\t%llu\n", t->name, code, made, left, (unsigned long long)seed);
    fflush(0);
    return code;
}

static void begin_test(U seed) {
    testing = 1;
    test_seed = seed;
    test_thread = 0;
    test_round++;
}
static int kaelort_run_one_test(const KaeloTest *t, U seed, int once) {
    begin_test(seed);
    long long made = kaelort_alloc_count(), freed = kaelort_free_count(), left = kaelort_live_bytes();
    if (!t->rounds) {
        ((void (*)(void))t->fn)();
        return kaelort_test_result(t, kaelort_alloc_count() - made, kaelort_free_count() - freed, kaelort_live_bytes() - left, 0);
    }
    for (long long i = 0; i < (once ? 1 : t->rounds); ++i, ++seed) {
        U rng = seed;
        begin_test(seed);
        kaelort_set_fuzz_seed(seed, 1);
        ((void (*)(U *))t->fn)(&rng);
        kaelort_set_fuzz_seed(0, 0);
        if (kaelort_live_bytes() != left || kaelort_alloc_count() - made != kaelort_free_count() - freed) break;
    }
    return kaelort_test_result(t, kaelort_alloc_count() - made, kaelort_free_count() - freed, kaelort_live_bytes() - left, seed);
}

/* program SEED ONCE NAME...: runs these tests and ends at the first that fails */
int kaelort_test_worker_main(int argc, char **argv, const KaeloTest *tests, long long count) {
    if (argc < 3) return 2;
    U seed = 0;
    for (const char *s = argv[1]; *s >= '0' && *s <= '9'; ++s) seed = seed * 10 + (U)(*s - '0');
    for (int a = 3; a < argc; ++a) {
        for (long long i = 0; i < count; ++i) {
            const char *x = tests[i].name, *y = argv[a];
            while (*x && *x == *y) ++x, ++y;
            if (*x == *y) {
                int code = kaelort_run_one_test(&tests[i], seed, argv[2][0] == '1');
                if (code) return code;
            }
        }
    }
    return 0;
}

/* Two-limb division. Use only word operations even at -O0 on Win64. */
typedef struct { U lo, hi; } KaeloI128;
static KaeloI128 neg128(KaeloI128 x) {
    KaeloI128 y = {0 - x.lo, ~x.hi + (x.lo == 0)};
    return y;
}
/* The caller has made sure that `d` is not 0 and that the result fits. */
static void divide128(KaeloI128 *out, KaeloI128 x, KaeloI128 d, int sign, int rem) {
    int nx = sign && (x.hi >> 63), nd = sign && (d.hi >> 63);
    if (nx) x = neg128(x);
    if (nd) d = neg128(d);
    KaeloI128 r = {0,0}, q = {0,0};
    for (int i = 127; i >= 0; --i) {
        r.hi = (r.hi << 1) | (r.lo >> 63);
        r.lo = (r.lo << 1) | (((i >= 64 ? x.hi : x.lo) >> (i & 63)) & 1);
        if (r.hi > d.hi || (r.hi == d.hi && r.lo >= d.lo)) {
            r.hi -= d.hi + (r.lo < d.lo);
            r.lo -= d.lo;
            if (i >= 64) q.hi |= 1ULL << (i - 64);
            else q.lo |= 1ULL << i;
        }
    }
    *out = rem ? (nx ? neg128(r) : r) : (nx != nd ? neg128(q) : q);
}
#define DIV128(name, sign, rem) \
void kaelort_##name(KaeloI128 *out, const KaeloI128 *x, const KaeloI128 *y) { \
    divide128(out, *x, *y, sign, rem); \
}
DIV128(i128_div, 1, 0)
DIV128(i128_rem, 1, 1)
DIV128(u128_div, 0, 0)
DIV128(u128_rem, 0, 1)

void *kaelort_c_string(U h) {
    Text *s=(Text*)h;
    if (text_has_nul(s)) return 0;
    Byte *p=kaelort_alloc(s->len+1);
    copy_bytes(p,s->p,s->len);
    p[s->len]=0;
    return p;
}
U kaelort_from_cstr(const Byte *p) {
    if (!p) return 0;
    U n=0;
    while (p[n]) n++;
    return valid(p,n) ? text_make(p,n) : 0;
}

void vec_truncate(BoxVec *v,U n,U s,SlotFn drop) {
    if(n>=v->len) return;
    slots_apply(v->p+n*s,v->len-n,s,drop);
    v->len=n;
}
static int whitespace(Byte b) { return b==' ' || (b>=9 && b<=13); }
U text_trim(U h,Text *out) {
    Text t=*(Text*)h;
    while(t.len && whitespace(t.p[t.len-1])) --t.len;
    while(t.len && whitespace(*t.p)) { --t.len; ++t.p; }
    t.cap=t.len;
    *out=t;
    return (U)out;
}
U text_cut(U h,U lo,U hi,Text *out) {
    Text t=*(Text*)h;
    if(lo>hi || hi>t.len) return 0;
    if((lo && lo<t.len && (t.p[lo]&0xC0)==0x80) || (hi && hi<t.len && (t.p[hi]&0xC0)==0x80)) return 0; /* inside a character */
    *out=(Text){hi-lo,hi-lo,t.p+lo};
    return (U)out;
}
void kaelort_panic(U h, const char *file, long long line, long long col) {
    Text *t = (Text *)h;
    stop_taken(t->p, t->len, file, line, col);
    first_to_stop();
    stop_with(t->p, t->len, file, line, col);
}
#ifdef _WIN32
#define kaelort_stdin() __acrt_iob_func(0)
#elif defined(__APPLE__)
extern KaeloFile *__stdinp;
#define kaelort_stdin() __stdinp
#else
extern KaeloFile *stdin;
#define kaelort_stdin() stdin
#endif
/* One line without its end, or 0 when the input is used up. */
#ifdef _WIN32
extern void _lock_file(KaeloFile *), _unlock_file(KaeloFile *);
extern int _fgetc_nolock(KaeloFile *);
#define lock_file _lock_file
#define unlock_file _unlock_file
#define next_byte _fgetc_nolock
#else
extern void flockfile(KaeloFile *), funlockfile(KaeloFile *);
extern int getc_unlocked(KaeloFile *);
#define lock_file flockfile
#define unlock_file funlockfile
#define next_byte getc_unlocked
#endif
U read_line(void) {
    U h=text_make((Byte*)"",0);
    KaeloFile *in=kaelort_stdin();
    lock_file(in);  /* once for the whole line, not for each byte */
    int c=next_byte(in), any=0;
    for(;c>=0 && c!='\n';c=next_byte(in)) { text_push_byte(h,(Byte)c); any=1; }
    unlock_file(in);
    Text *t=(Text*)h;
    if(t->len && t->p[t->len-1]=='\r') t->len--;
    if(c<0 && !any) { text_drop(h); return 0; }
    if(valid(t->p,t->len)) return h;
    U text=text_lossy(t->p,t->len);
    text_drop(h);
    return text;
}
static void add_text(BoxVec *v,U t) {
    if(v->len==v->cap) {
        if(v->cap>~0ULL/16) stop("a list cannot be that long");
        v->cap=v->cap?v->cap*2:4;
        v->p=kaelort_realloc(v->p,v->cap*sizeof(U));
    }
    ((U*)v->p)[v->len++]=t;
}
/* The parts of a text between separators, one after the other: `word` looks into the text. */
typedef struct { Text word; const Byte *p; U len, start, look, found, done; } Parts;
void text_parts(U h, Parts *w) {
    Text *a = (Text *)h;
    *w = (Parts){.p = a->p, .len = a->len};
}
int text_next_part(Parts *w, U sep) {
    if (w->done) return 0;
    Text b = *(Text *)sep;
    U at = w->len;
    if (!b.len) stop("split() needs a separator that is not empty");
    if (b.len > 1) at = next_place((Text){.len = w->len, .p = (Byte *)w->p}, b, w->start);
    else {  /* one look tells of up to eight ends: `found` keeps those not used yet, all below `look` */
        U each = b.p[0] * 0x0101010101010101ULL;
        while (!w->found && w->len - w->look >= 8) { w->found = marks(w->p + w->look, each); w->look += 8; }
        if (w->found) { at = w->look - 8 + __builtin_ctzll(w->found) / 8; w->found &= w->found - 1; }
        else for (U i = w->look; i < w->len; i++) if (w->p[i] == b.p[0]) { at = i; w->look = i + 1; break; }
    }
    w->done = at == w->len;
    w->word = (Text){at - w->start, at - w->start, (Byte *)w->p + w->start};
    w->start = at + b.len;
    return 1;
}
void text_split(U h, U sep, BoxVec *out) {
    Parts w;
    text_parts(h, &w);
    while (text_next_part(&w, sep)) add_text(out, text_make(w.word.p, w.word.len));
}
void eprintln(U h) {
    Text *t=(Text*)h;
    if(t->len) fwrite(t->p,1,t->len,kaelort_stderr());
    fprintf(kaelort_stderr(),"\n");
}
static int argc_saved;
static char **argv_saved;
#ifdef _WIN32
extern int _configure_wide_argv(int);
extern unsigned short ***__p___wargv(void);
extern int WideCharToMultiByte(unsigned,unsigned,const unsigned short*,int,char*,int,const char*,int*);
#endif
#ifdef _WIN32
extern void *AddVectoredExceptionHandler(unsigned long, long (*)(void *));
/* It sees every exception first, also those with which AddressSanitizer gets the memory for its own notes. */
__attribute__((no_sanitize("address", "undefined"))) static long on_fault(void *info) {
    if (**(unsigned **)info != 0xC00000FDu) return 0;
    stop_now("stack overflow, usually a recursion that never ends", 0, 0, 0);
    return 0;
}
#endif
void store_args(int n,char **args) {
    argc_saved=n; argv_saved=args;
#ifdef _WIN32
    unsigned long spare=65536;
    SetThreadStackGuarantee(&spare);
    AddVectoredExceptionHandler(1,on_fault);
    if(_configure_wide_argv(1)) stop("the system does not give the words of the command line");
#endif
}
void env_args(BoxVec *out) {
    for(int i=1;i<argc_saved;i++) {
#ifdef _WIN32
        unsigned short *s=(*__p___wargv())[i];
        int len=WideCharToMultiByte(65001,0,s,-1,0,0,0,0);
        if(len<=0) stop("the system does not give the words of the command line");
        char *p=kaelort_alloc(len);
        if(!WideCharToMultiByte(65001,0,s,-1,p,len,0,0)) stop("the system does not give the words of the command line");
        add_text(out,text_make((Byte*)p,len-1));
        kaelort_free(p);
#else
        U n=0; while(argv_saved[i][n]) n++;
        add_text(out,text_lossy((Byte*)argv_saved[i],n));
#endif
    }
}
#ifdef _WIN32
extern unsigned short *_wgetenv(const unsigned short *);
U env_var(U name) {
    char *s=text_cstr(name);
    if (!s) return 0;
    int n=MultiByteToWideChar(65001U,0U,s,-1,0,0);
    unsigned short *w=n>0 ? kaelort_alloc((U)n*2) : 0;
    unsigned short *v=w && MultiByteToWideChar(65001U,0U,s,-1,w,n)>0 ? _wgetenv(w) : 0;
    kaelort_free(s); kaelort_free(w);
    int len=v ? WideCharToMultiByte(65001,0,v,-1,0,0,0,0) : 0;
    if (len<=0) return 0;
    char *p=kaelort_alloc((U)len);
    U h=WideCharToMultiByte(65001,0,v,-1,p,len,0,0) ? text_make((Byte*)p,(U)len-1) : 0;
    kaelort_free(p);
    return h;
}
#else
extern char *getenv(const char *);
U env_var(U name) {
    char *s=text_cstr(name);
    if (!s) return 0;
    U h=kaelort_from_cstr((Byte*)getenv(s));
    kaelort_free(s);
    return h;
}
#endif
