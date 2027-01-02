/* The loops of @gpu functions on a graphics card: one of NVIDIA through CUDA, any other through opencl.c. Part of runtime.c.

   The driver is asked for when the first such loop runs. Without a card, or when anything goes wrong before a loop has changed
   something that only the card has, the threads of the processor run it: codegen/card.py writes both, and they compute the same.

   A loop reads what stands around it through its context, a struct with values, and with addresses of lists and of variables.
   The card gets a copy of that struct whose addresses lead to copies of what they point to.

   A thread that uses the card has a lane there: the lists it lent to the card, and an order of work of its own, so several threads
   use the card together, and one that waits for it leaves the processor to others. After a loop the lists come home. Inside
   kaelort_gpu_stay they stay for the next loop, and nobody waits for the card, until kaelort_gpu_home: the compiler calls it before
   the processor touches anything but plain numbers.

   If each round only looks at its own element of large lists, they go through the card in pieces, so they may also be larger than
   its memory. */

typedef struct { U at, size; int kind, use; } CardField;       /* what stands at `at` in the context */
enum { LIST_VIEW = 1, LIST, MEMORY };                          /* an address and a length; the address of a list; of `size` bytes */
enum { WRITTEN = 1, EACH = 2, OWN = 4 };                       /* OWN: round i only looks at element i; EACH: and sets it, whatever it was */
typedef struct { const char *reason, *file; U line, col; } CardStop;
typedef struct {
    const char *code, *cl;  /* of all loops of the program, for CUDA and for OpenCL; the second is 0 if it cannot say this loop */
    const char *name;
    U size;                 /* of the context */
    const CardField *fields; U count;
    const CardStop *stops;  /* of all loops */
    void *kernel;           /* once it is loaded */
    U part;                 /* how many rounds it does in about a tenth of a second, as far as is known */
    U opened;               /* which opening of the card the kernel belongs to */
} CardLoop;

#if defined(_WIN32) || (defined(__linux__) && defined(__x86_64__))
typedef struct { Byte *home; U size, there, room; int written, once; } Lent;  /* `room` bytes on the card, and what they are a copy of */
enum { WAYS = 3 };
/* What the card notes at a stop: which launch of this lane it was, which round of it, and which of the stops. It keeps the least. */
enum { NOTED = 40, ROUNDS = 1 << 24, STOPS = 0xFFFF };
enum { CARD_OK = 0, CARD_EXEC_ERROR = 1, CARD_TRANSFER_ERROR = 2 };
typedef struct Lane {
    struct Lane *next;
    void *stream;
    Lent *lent; U count, places;  /* from `count` on they are free: room that a list had */
    U heads, heads_room, heads_used;  /* copies of lists on the card, whose addresses lead there */
    BoxVec *heads_here;     /* the same here: the card fetches them some time later, so they stay until it has been waited for */
    const CardStop *stops;
    U stopped;              /* where the card notes the first stop that this lane reaches: see NOTED */
    U order;                /* how many kernels were launched since the card was last found to be well */
    int fault;              /* CARD_OK, CARD_EXEC_ERROR or CARD_TRANSFER_ERROR */
    void *ways[WAYS];       /* more orders of work, for lists that go through in pieces */
} Lane;
static struct {
    int asked, works;       /* all of this is guarded by card_lock */
    U opened;
    void *context, *module;
    int by_cl;              /* a card that OpenCL found */
    int says;               /* what it does, for whoever asked */
    int tight;              /* it takes no list of more than 1 MB: so the tests see what happens when it is full */
    Lane *lanes;
    char name[100];
} card;
static _Thread_local Lane *lane;
static _Thread_local int stays;
static _Thread_local int entered;  /* how often the context of the card was put before that of the program, and not taken back yet */
static _Thread_local int no_room;  /* the card has not enough memory for what this thread asked for last */

#define CARD_CALLS(X) \
    X(init, "cuInit", (unsigned)) \
    X(device, "cuDeviceGet", (int *, int)) \
    X(device_name, "cuDeviceGetName", (char *, int, int)) \
    X(context, "cuCtxCreate_v2", (void **, unsigned, int)) \
    X(use, "cuCtxPushCurrent_v2", (void *)) \
    X(leave, "cuCtxPopCurrent_v2", (void **)) \
    X(module, "cuModuleLoadData", (void **, const char *)) \
    X(kernel, "cuModuleGetFunction", (void **, void *, const char *)) \
    X(alloc, "cuMemAlloc_v2", (U *, U)) \
    X(free, "cuMemFree_v2", (U)) \
    X(end, "cuCtxDestroy_v2", (void *)) \
    X(stream, "cuStreamCreate", (void **, unsigned)) \
    X(to_card, "cuMemcpyHtoDAsync_v2", (U, const void *, U, void *)) \
    X(pin, "cuMemHostRegister_v2", (void *, U, unsigned)) \
    X(unpin, "cuMemHostUnregister", (void *)) \
    X(from_card, "cuMemcpyDtoHAsync_v2", (void *, U, U, void *)) \
    X(launch, "cuLaunchKernel", (void *, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, unsigned, void *, void **, void **)) \
    X(wait, "cuStreamSynchronize", (void *))
static struct {
#define X(name, symbol, takes) int (*name) takes;
    CARD_CALLS(X)
#undef X
} cu;

#ifdef _WIN32
extern void *LoadLibraryExW(const Letter *, void *, unsigned long);
extern void *GetProcAddress(void *, const char *);
#define library(windows, others) LoadLibraryExW(L"" windows, 0, 0x800)  /* from the folder of the system, and from nowhere else */
#define driver_call GetProcAddress
extern void GetCurrentThreadStackLimits(U *, U *);
#define stack_limits GetCurrentThreadStackLimits
#else
extern char *getenv(const char *);
extern void *dlopen(const char *, int);
extern void *dlsym(void *, const char *);
#define library(windows, others) dlopen(others, 2)
#define driver_call dlsym
extern Thread pthread_self(void);
extern int pthread_getattr_np(Thread, void *);
extern int pthread_attr_getstack(const void *, void **, U *);
extern int pthread_attr_destroy(void *);
static void stack_limits(U *low, U *high) {
    _Alignas(16) U attributes[16];  /* pthread_attr_t has 56 bytes */
    void *from = 0;
    U size = 0;
    if (pthread_getattr_np(pthread_self(), attributes)) { *high = ~0ULL; return; }  /* then everything may lie there */
    pthread_attr_getstack(attributes, &from, &size);
    pthread_attr_destroy(attributes);
    *low = (U)from;
    *high = (U)from + size;
}
#endif

#include "opencl.c"

static int cuda_opens(const char *code) {
    void *from = library("nvcuda.dll", "libcuda.so.1");
    int device = 0;
    if (!from) return 0;
#define X(name, symbol, takes) if (!(cu.name = (int (*) takes)driver_call(from, symbol))) return 0;
    CARD_CALLS(X)
#undef X
    if (cu.init(0) || cu.device(&device, 0) || cu.device_name(card.name, sizeof card.name, device)
        || cu.context(&card.context, 4, device)) return 0;  /* 4: a thread that waits sleeps */
    int well = !cu.module(&card.module, code);
    cu.leave(&card.context);  /* a program that holds this library may have a context of its own */
    if (!well) cu.end(card.context);
    return well;
}

static int card_alloc(U *there, U size) {
    return no_room = card.tight && size > 1 << 20 || cu.alloc(there, size);
}

static int asks_for(const char *word) {  /* KAELO_GPU=off, KAELO_GPU=say, KAELO_GPU=opencl, KAELO_GPU=tight */
#ifdef _WIN32
    Letter found[8];
    unsigned long n = GetEnvironmentVariableW(L"KAELO_GPU", found, 8);
    if (n >= 8) n = 0;
#else
    const char *found = getenv("KAELO_GPU");
    U n = 0;
    while (found && found[n]) n++;
#endif
    U i = 0;
    for (; i < n && word[i]; i++) if (found[i] != (unsigned char)word[i]) return 0;
    return n && i == n && !word[i];
}

static int card_ready(CardLoop *loop) {
    pool_ready();
    lock(&card_lock);
    if (!card.asked) {
        card.asked = 1;
        card.opened++;
        int only_cl = asks_for("opencl");
        card.tight = asks_for("tight");
        card.says = only_cl || card.tight || asks_for("say");
        card.by_cl = only_cl || !(card.works = !asks_for("off") && cuda_opens(loop->code));
        if (card.by_cl) card.works = !asks_for("off") && cl_opens();
        if (card.says) fprintf(kaelort_stderr(), !card.works ? "gpu: none, so the processor does its work\n" : card.by_cl ? "gpu: %s, through OpenCL\n" : "gpu: %s\n", card.name);
    }
    int ready = card.works && !cu.use(card.context);
    if (ready && loop->opened != card.opened) {  /* asked once: without a kernel it is for the processor from now on */
        loop->opened = card.opened;
        if (card.by_cl ? cl_kernel(loop) : cu.kernel(&loop->kernel, card.module, loop->name)) {
            loop->kernel = 0;
            if (card.says) fprintf(kaelort_stderr(), "gpu: the processor does the loop %s\n", loop->name);
        }
    }
    if (ready && !loop->kernel) {
        ready = 0;
        cu.leave(&card.context);
    }
    unlock(&card_lock);
    entered += ready;
    return ready;
}
static void card_leave(void) { entered--; cu.leave(&card.context); }

static int lane_opens(void) {
    static const U none = ~0ULL;
    return cu.stream(&lane->stream, 0) || cu.alloc(&lane->stopped, sizeof none) || cu.to_card(lane->stopped, &none, sizeof none, lane->stream) || cu.wait(lane->stream);
}
static int lane_take(void) {
    if (lane) return 1;
    lock(&card_lock);
    if ((lane = card.lanes)) card.lanes = lane->next;
    unlock(&card_lock);
    if (lane) return 1;
    if (!(lane = realloc(0, sizeof *lane))) return 0;
    *lane = (Lane){0};
    if (!lane_opens()) return 1;
    free(lane);
    lane = 0;
    return 0;
}
static void lane_give(void) {
    lock(&card_lock);
    lane->next = card.lanes;
    card.lanes = lane;
    unlock(&card_lock);
    lane = 0;
}

/* Large lists are pinned before they go to the card, or come from it: it reaches them itself then, while the driver makes a second
   copy of others on the way (256 MB: 20 ms, not 32). To pin a list costs almost as much as one way saves, so it stays pinned until
   its memory is given back; that is known only of memory that has a range of its own. */
static void pin(Byte *home, U size) {
#if defined(KAELO_FAST_HEAP) && defined(_WIN32)
    Range *r = range_of(home);
    if (!r || size < 8 << 20) return;
    lock(&card_lock);
    if (!r->pinned || r->opened != card.opened) {
        U all = r->taken - sizeof *r;
        r->pinned = cu.pin(home, all, 0) ? 0 : all;
        r->opened = card.opened;
    }
    unlock(&card_lock);
#endif
}
#if defined(KAELO_FAST_HEAP) && defined(_WIN32)
static void let_go(Range *r) {
    lock(&card_lock);
    if (r->opened == card.opened && card.context && !cu.use(card.context)) {
        cu.unpin(r + 1);
        cu.leave(&card.context);
    }
    r->pinned = 0;
    unlock(&card_lock);
}
#endif

/* What the card was asked for is done. */
static int lane_waits(void) {
    lane->heads_used = 0;
    return cu.wait(lane->stream);
}

static void card_fail(int fault) __attribute__((noreturn, cold));
static void card_fail(int fault) {
    stop(fault == CARD_TRANSFER_ERROR
         ? "the graphics card did not return its data"
         : "the graphics card was lost, and with it what it had computed");
}

/* Read the stop the card noted. Returns 0 on a failed read or wait, telling execution and transfer failures apart in lane->fault. */
static int look_for_stop(int failed) {
    U stopped = ~0ULL;
    if (failed) {
        if (!lane->fault) lane->fault = CARD_EXEC_ERROR;
        return 0;
    }
    if (cu.from_card(&stopped, lane->stopped, sizeof stopped, lane->stream)) {
        if (!lane->fault) lane->fault = CARD_TRANSFER_ERROR;
        return 0;
    }
    if (lane_waits()) {
        if (!lane->fault) lane->fault = CARD_EXEC_ERROR;
        return 0;
    }
    if (stopped == ~0ULL) { lane->order = 0; return 1; }
    const CardStop *s = &lane->stops[(stopped & STOPS) - 1];
    if (s->reason) stop_at(s->reason, s->file, s->line, s->col);
    __builtin_trap();
}

/* The lists come home; those that were lent for one loop only, or all of them. */
static void bring(int all) {
    lane->fault = CARD_OK;
    if (!look_for_stop(0)) card_fail(lane->fault);
    int lost = 0;
    for (U i = lane->count; i--;) {
        Lent one = lane->lent[i];
        if (!all && !one.once) continue;
        if (one.written) pin(one.home, one.size);
        if (one.written && cu.from_card(one.home, one.there, one.size, lane->stream)) lost = 1;
        lane->lent[i] = lane->lent[--lane->count];
        lane->lent[lane->count] = one;
    }
    if (lost) card_fail(CARD_TRANSFER_ERROR);
    if (lane_waits()) card_fail(CARD_EXEC_ERROR);
}

/* Room for `size` bytes, at the end of what is lent. */
static Lent *lend(Byte *home, U size) {
    U best = lane->count;
    for (U i = lane->count; i < lane->places; i++) {
        U room = lane->lent[i].room, had = lane->lent[best].room;
        if (room >= size ? had < size || room < had : had < size && room < had) best = i;  /* the tightest; else the least loss */
    }
    if (best == lane->places) {
        U places = lane->places * 2 + 8;
        Lent *more = realloc(lane->lent, places * sizeof *more);
        if (!more) return 0;
        for (U i = lane->places; i < places; i++) more[i] = (Lent){0};
        lane->lent = more;
        lane->places = places;
    }
    Lent one = lane->lent[best];
    if (one.room < size) {
        if (one.room && (lane_waits() || cu.free(one.there))) return 0;
        lane->lent[best].room = 0;
        one.room = (size + 0xFFFF) & ~0xFFFFULL;
        if (card_alloc(&one.there, one.room)) {  /* what lists had here before takes the room */
            if (lane_waits()) return 0;
            for (U i = lane->count; i < lane->places; i++) if (lane->lent[i].room) { cu.free(lane->lent[i].there); lane->lent[i].room = 0; }
            if (card_alloc(&one.there, one.room)) return 0;
        }
    }
    lane->lent[best] = lane->lent[lane->count];
    one.home = home; one.size = size; one.written = one.once = 0;
    lane->lent[lane->count] = one;
    return &lane->lent[lane->count++];
}

/* A program that is about to end a function takes no notice of its variables: what lies on the stack is lent for one loop only. */
static int on_stack(const Byte *p) {
    static _Thread_local U low, high;
    if (!high) stack_limits(&low, &high);
    return (U)p >= low && (U)p < high;
}

/* Room for the `n` lists of a loop, on the card and here. */
static int heads_make(U n) {
    if (lane->heads_used + n <= lane->heads_room) return 1;
    if (lane->heads_room && lane_waits()) return 0;
    if (n <= lane->heads_room) return 1;
    if (lane->heads_room && cu.free(lane->heads)) return 0;
    lane->heads_room = 0;
    U room = n * 32;
    BoxVec *here = realloc(lane->heads_here, room * sizeof *here);
    if (!here) return 0;
    lane->heads_here = here;
    if (card_alloc(&lane->heads, room * sizeof *here)) return 0;
    lane->heads_room = room;
    return 1;
}

/* The card has nothing else to do for the screen while a kernel runs, and Windows ends one that takes two seconds: a long loop
   is given to it in parts. */
static int card_works_off(CardLoop *loop, void *context, const U *lists, U start, U end) {
    U part = __atomic_load_n(&loop->part, __ATOMIC_RELAXED);
    if (!part) part = 4096;
    while (start < end) {
        U stop = end - start > part ? start + part : end;
        if (lane->order == ROUNDS - 1 && !look_for_stop(0)) return 0;
        U order = lane->order++ << NOTED;
        void *given[] = {context, &start, &stop, &order, &lane->stopped};
        long long began = kaelort_clock_ns();
        if (card.by_cl ? cl_launch(loop, lane->stream, context, lists, start, stop, order, lane->stopped)
            : cu.launch(loop->kernel, (unsigned)((stop - start + 127) / 128), 1, 1, 128, 1, 1, 0, lane->stream, given, 0)) {
            lane->fault = CARD_EXEC_ERROR;
            return 0;
        }
        if (stop < end) {
            if (lane_waits()) { lane->fault = CARD_EXEC_ERROR; return 0; }
            long long took = kaelort_clock_ns() - began;
            if (took < 25000000 && part < ROUNDS) part *= 4;
            else if (took > 200000000 && part > 128) part /= 4;
        }
        start = stop;
    }
    __atomic_store_n(&loop->part, part, __ATOMIC_RELAXED);
    return 1;
}

/* Room for the heads of this loop's lists; then it writes them there, and into the context where each of them is. OpenCL has no
   addresses for a context: the lists are arguments, and the context says how long they are. */
static int heads_send(CardLoop *loop, U *copy, const BoxVec *heads, U used) {
    if (card.by_cl) for (U i = 0, nth = 0; i < loop->count; i++) if (loop->fields[i].kind == LIST) copy[loop->fields[i].at / 8] = heads[nth++].len;
    if (!used || card.by_cl) return 1;
    if (!heads_make(used)) return 0;
    U first = lane->heads_used, nth = 0, there = lane->heads + first * sizeof(BoxVec);
    for (U i = 0; i < loop->count; i++) if (loop->fields[i].kind == LIST) copy[loop->fields[i].at / 8] = there + nth++ * sizeof(BoxVec);
    copy_bytes((Byte *)(lane->heads_here + first), (const Byte *)heads, used * sizeof(BoxVec));
    lane->heads_used += used;
    if (cu.to_card(there, lane->heads_here + first, used * sizeof(BoxVec), lane->stream)) {
        if (!lane->fault) lane->fault = CARD_TRANSFER_ERROR;
        return 0;
    }
    return 1;
}

typedef struct { Byte *home; U len, each, there[WAYS]; int use; } Sliding;
enum { SLIDES_FROM = 32 << 20, PIECE = 32 << 20 };  /* bytes of all lists together */

/* Runs the loop piece by piece, each of them on a way of its own: it comes, the card works on it, it goes home. A card and a
   driver that can do these at the same time then do. Returns 0 if this is not such a loop, or if the processor can still do it. */
static int on_card_in_pieces(CardLoop *loop, U start, U end, Byte *context) {
    Sliding lists[loop->count + 1];
    U all = 0, each = 0, n = loop->count;
    int again = 1;  /* may the processor do it when some pieces went home already? */
    for (U i = 0; i < n; i++) {
        const CardField *f = &loop->fields[i];
        if (!(f->use & OWN)) return 0;
        Byte *at = *(Byte **)(context + f->at);
        Sliding one = {at, *(U *)(context + f->at + 8), f->size, {0}, f->use};
        if (f->kind == LIST) { one.home = ((BoxVec *)at)->p; one.len = ((BoxVec *)at)->len; }
        U size = one.len * one.each;
        for (U k = 0; k < i; k++)
            if ((one.use | lists[k].use) & WRITTEN && one.home < lists[k].home + lists[k].len * lists[k].each && lists[k].home < one.home + size) return 0;
        if ((one.use & (WRITTEN | EACH)) == WRITTEN) again = 0;
        all += size;
        each += one.each;
        lists[i] = one;
    }
    if (all < SLIDES_FROM) return 0;
    lane->fault = CARD_OK;
    for (int k = 0; k < WAYS; k++) if (!lane->ways[k] && cu.stream(&lane->ways[k], 0)) return 0;
    U rounds = PIECE / each & ~127ULL, copy[(loop->size + 15) / 8], places[n + 1];
    if (!rounds) rounds = 128;
    int well = 1, begun = 0, lost = 0;
    for (U i = 0; well && i < n; i++) for (int k = 0; well && k < WAYS; k++) {
        Lent *room = lend(0, rounds * lists[i].each);
        if ((well = room != 0)) lists[i].there[k] = room->there;
    }
    lane->count = 0;  /* nothing of this has to come home by itself */
    if (!well || !heads_make(n * WAYS)) return 0;
    for (U i = 0; i < n; i++) pin(lists[i].home, lists[i].len * lists[i].each);
    copy_bytes((Byte *)copy, context, loop->size);
    void *own = lane->stream;
    for (U from = start, k = 0; well && from < end; from += rounds, k = (k + 1) % WAYS) {
        U to = end - from > rounds ? from + rounds : end;
        lane->stream = lane->ways[k];
        if ((well = !cu.wait(lane->stream)) == 0) {  /* what went this way before is at home */
            lane->fault = CARD_EXEC_ERROR;
            break;
        }
        for (U i = 0; well && i < n; i++) {
            Sliding *one = &lists[i];
            U last = to < one->len ? to : one->len, there = one->there[k] - from * one->each;  /* where element 0 would be */
            if (from < last && !(one->use & EACH) && cu.to_card(one->there[k], one->home + from * one->each, (last - from) * one->each, lane->stream)) {
                well = 0;
                lane->fault = CARD_TRANSFER_ERROR;
                break;
            }
            places[i] = there;
            if (loop->fields[i].kind == LIST && card.by_cl) there = one->len;
            else if (loop->fields[i].kind == LIST) {
                BoxVec *head = lane->heads_here + k * n + i;
                *head = (BoxVec){(Byte *)there, one->len, one->len};
                there = lane->heads + (k * n + i) * sizeof *head;
                if (cu.to_card(there, head, sizeof *head, lane->stream)) {
                    well = 0;
                    lane->fault = CARD_TRANSFER_ERROR;
                    break;
                }
            }
            copy[loop->fields[i].at / 8] = there;
        }
        well = well && card_works_off(loop, copy, places, from, to);
        for (U i = 0; well && i < n; i++) {
            Sliding *one = &lists[i];
            U last = to < one->len ? to : one->len;
            begun = 1;
            if (from < last && one->use & WRITTEN && cu.from_card(one->home + from * one->each, one->there[k], (last - from) * one->each, lane->stream)) {
                well = 0;
                lane->fault = CARD_TRANSFER_ERROR;
                break;
            }
        }
    }
    for (int k = 0; k < WAYS; k++) if (cu.wait(lane->ways[k])) {
        lost = 1;
        if (!lane->fault) lane->fault = CARD_EXEC_ERROR;
    }
    lane->stream = own;
    well = well && !lost;
    if (!look_for_stop(!well)) well = 0;
    if (!well && begun && !again) card_fail(lane->fault ? lane->fault : CARD_EXEC_ERROR);
    return well;
}

static int on_card(CardLoop *loop, U start, U end, Byte *context, int keep) {
    if (!lane_take()) return 0;
    lane->fault = CARD_OK;
    if (!keep && lane->count) bring(1);
    lane->stops = loop->stops;
    if (!keep && on_card_in_pieces(loop, start, end, context)) { lane_give(); return 1; }
    lane->fault = CARD_OK;
    int only_there = 0, twins = 0, once = 0, well = 1;
    no_room = 0;
    for (U i = 0; i < lane->count; i++) only_there |= lane->lent[i].written;
    U copy[(loop->size + 15) / 8], places[loop->count + 1];
    BoxVec heads[loop->count + 1];
    U used = 0, before = lane->count;
    copy_bytes((Byte *)copy, context, loop->size);
    for (U i = 0; well && i < loop->count; i++) {
        const CardField *f = &loop->fields[i];
        Byte *home = *(Byte **)(context + f->at);
        U size = f->size, there = 0;
        if (f->kind == LIST) { heads[used] = *(BoxVec *)home; home = heads[used].p; size *= heads[used].len; }
        else if (f->kind == LIST_VIEW) size *= *(U *)(context + f->at + 8);
        if (size) {
            Lent *found = 0;
            for (U k = 0; k < lane->count && !found; k++) {
                Lent *one = &lane->lent[k];
                if (home >= one->home && home + size <= one->home + one->size) found = one;
                else if (home < one->home + one->size && one->home < home + size) {
                    if (k < before) {  /* a part of it is there already: begin again with nothing there */
                        bring(1);
                        return on_card(loop, start, end, context, keep);
                    }
                    twins = 1;  /* this loop reads both, or its threads would meet */
                }
            }
            if (!found) {
                found = lend(home, size);
                pin(home, size);
                int each = f->use & EACH && !start && size / f->size == end;
                if (!found) { well = 0; break; }
                if (!each && cu.to_card(found->there, home, size, lane->stream)) {
                    well = 0;
                    lane->fault = CARD_TRANSFER_ERROR;
                    break;
                }
                once |= found->once = f->kind == MEMORY || on_stack(home);
            }
            found->written |= f->use & WRITTEN;
            there = found->there + (home - found->home);
        }
        if (f->kind == LIST) { heads[used].p = (Byte *)there; used++; }
        copy[f->at / 8] = places[i] = there;
    }
    well = well && heads_send(loop, copy, heads, used);
    if (!well && no_room && !lane_waits()) {  /* the card has not begun: what earlier loops left there is as good as before */
        lane->count = before;
        if (before) {  /* it takes room */
            bring(1);
            return on_card(loop, start, end, context, keep);
        }
        if (card.says) fprintf(kaelort_stderr(), "gpu: no room for the lists of the loop %s, so the processor does it\n", loop->name);
        if (!keep) lane_give();
        return 0;
    }
    well = well && card_works_off(loop, copy, places, start, end);
    if (well && !keep) {
        if (lane_waits()) {
            well = 0;
            lane->fault = CARD_EXEC_ERROR;
        }
    }
    if (!well) {
        if (only_there) card_fail(lane->fault ? lane->fault : CARD_EXEC_ERROR);
        lane->count = 0;
        lock(&card_lock);
        card.works = 0;  /* its memory or its driver is not what it was: it is not asked again */
        unlock(&card_lock);
        return 0;
    }
    if (!keep || twins) bring(1);
    else if (once) bring(0);
    if (!keep) lane_give();
    return 1;
}

/* The next loop finds the card as the first one did. All other threads have ended, and with them what they had there. */
static void card_end(void) {
    lock(&card_lock);
    for (Lane *one; (one = card.lanes);) {
        card.lanes = one->next;
        if (card.by_cl) {  /* CUDA ends them together with the context */
            cl.clReleaseCommandQueue(one->stream);
            for (int k = 0; k < WAYS; k++) if (one->ways[k]) cl.clReleaseCommandQueue(one->ways[k]);
        }
        free(one->lent);
        free(one->heads_here);
        free(one);
    }
    if (card.context) cu.end(card.context);  /* this frees whatever is on the card */
    card.context = 0;
    card.asked = card.works = 0;
    unlock(&card_lock);
}
#else
static void card_end(void) {}
#endif

void kaelort_gpu_home(void) {
#ifdef CARD_CALLS
    if (!lane || !lane->count) return;
    if (cu.use(card.context)) stop("the graphics card was lost, and with it what it had computed");
    entered++;
    bring(1);
    card_leave();
#endif
}
#ifdef CARD_CALLS
static void card_state(Take *t) { t->stays = stays; t->entered = entered; }
/* A stop was taken. What lies on the card for the functions that are over is forgotten, and does not come home. */
static void card_back(Take *t) {
    stays = t->stays;
    if (lane) {
        static const U none = ~0ULL;
        if (entered == t->entered && !cu.use(card.context)) entered++;
        int lost = lane_waits();
        for (int k = 0; k < WAYS; k++) if (lane->ways[k]) lost |= cu.wait(lane->ways[k]);
        for (U i = lane->count; i--;) {
            Lent one = lane->lent[i];
            if (stays && !one.once) continue;
            lane->lent[i] = lane->lent[--lane->count];
            lane->lent[lane->count] = one;
        }
        lane->order = 0;
        if (lost || cu.to_card(lane->stopped, &none, sizeof none, lane->stream) || lane_waits()) lane = 0;  /* the card is lost: a new lane says so */
        else if (!stays) lane_give();
    }
    while (entered > t->entered) card_leave();
}
#else
static void card_state(Take *t) { (void)t; }
static void card_back(Take *t) { (void)t; }
#endif
void kaelort_gpu_stay(int by) {
#ifdef CARD_CALLS
    stays += by;
    if (stays) return;
    kaelort_gpu_home();
    if (lane) lane_give();
#endif
}

void kaelort_gpu_for(U start, U end, U threads, void (*fn)(void *, U, U), void *context, CardLoop *loop, int may_stay) {
    if (start >= end) return;
    int done = 0;
#ifdef CARD_CALLS
    if (card_ready(loop)) {
        done = on_card(loop, start, end, context, may_stay && stays);
        card_leave();
    }
#endif
    if (done) return;
    kaelort_gpu_home();
    kaelort_parallel_for(start, end, threads, 0, fn, context);
}
