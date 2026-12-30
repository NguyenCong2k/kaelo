/* Cards that are not from NVIDIA, through OpenCL 1.2. Part of gpu.c, which sees the same functions as with CUDA.

   OpenCL has no addresses on the card, only objects and places in them. An address of gpu.c is a number here: which object of
   `cl.rooms`, and how far from its middle, so that it may also lead to a place before the object: a piece of a list has its
   first element where that of the whole list would be. */

#define CL_CALLS(X) \
    X(void *, clCreateContext, (const U *, unsigned, void **, void *, void *, int *)) \
    X(void *, clCreateCommandQueue, (void *, void *, U, int *)) \
    X(void *, clCreateProgramWithSource, (void *, unsigned, const char **, const U *, int *)) \
    X(void *, clCreateKernel, (void *, const char *, int *)) \
    X(void *, clCreateBuffer, (void *, U, U, void *, int *)) \
    X(int, clGetPlatformIDs, (unsigned, void **, unsigned *)) \
    X(int, clGetDeviceIDs, (void *, U, unsigned, void **, unsigned *)) \
    X(int, clGetDeviceInfo, (void *, unsigned, U, void *, U *)) \
    X(int, clBuildProgram, (void *, unsigned, void **, const char *, void *, void *)) \
    X(int, clGetProgramBuildInfo, (void *, void *, unsigned, U, void *, U *)) \
    X(int, clSetKernelArg, (void *, unsigned, U, const void *)) \
    X(int, clEnqueueWriteBuffer, (void *, void *, unsigned, U, U, const void *, unsigned, void *, void *)) \
    X(int, clEnqueueReadBuffer, (void *, void *, unsigned, U, U, void *, unsigned, void *, void *)) \
    X(int, clEnqueueNDRangeKernel, (void *, void *, unsigned, const U *, const U *, const U *, unsigned, void *, void *)) \
    X(int, clFlush, (void *)) \
    X(int, clFinish, (void *)) \
    X(int, clReleaseMemObject, (void *)) \
    X(int, clReleaseKernel, (void *)) \
    X(int, clReleaseProgram, (void *)) \
    X(int, clReleaseCommandQueue, (void *)) \
    X(int, clReleaseContext, (void *))
enum { CL_GPU = 4, CL_NAME = 0x102B, CL_FLOATS = 0x101B, CL_SHARES_MEMORY = 0x1035, CL_EXTENSIONS = 0x1030 };
enum { CL_TINY = 1, CL_INFINITE = 2, CL_NEAREST = 4, CL_DIVIDES = 128 };  /* how a card computes with numbers of 32 bits */
enum { CL_PLACE = 40 };
static struct {
#define X(gives, name, takes) gives (*name) takes;
    CL_CALLS(X)
#undef X
    void *device, *context;
    const char *way;      /* what the compiler of the card is told */
    void **rooms; U count;
    void **kernels; U kernel_count;
} cl;

static int cl_uses(void *context) { (void)context; return 0; }
static int cl_leaves(void **context) { (void)context; return 0; }
static int cl_pins(void *p, U size, unsigned how) { (void)p; (void)size; (void)how; return 1; }
static int cl_unpins(void *p) { (void)p; return 0; }
static int cl_stream(void **out, unsigned how) {
    int wrong = how;
    *out = cl.clCreateCommandQueue(cl.context, cl.device, 0, &wrong);
    return wrong;
}
static int cl_waits(void *stream) { return cl.clFinish(stream); }

/* The object that an address leads to, and the place in it. */
static void *cl_room(U there, U *at) {
    lock(&cl_lock);
    void *room = cl.rooms[(there >> CL_PLACE) - 1];
    unlock(&cl_lock);
    *at = (there & (1ULL << CL_PLACE) - 1) - (1ULL << (CL_PLACE - 1));
    return room;
}
static int cl_alloc(U *there, U size) {
    int wrong = 0;
    void *room = cl.clCreateBuffer(cl.context, 1, size, 0, &wrong);
    if (wrong) return wrong;
    lock(&cl_lock);
    U i = 0;
    while (i < cl.count && cl.rooms[i]) i++;
    if (i == cl.count) {
        void **more = realloc(cl.rooms, (cl.count * 2 + 16) * sizeof *more);
        if (!more) { unlock(&cl_lock); cl.clReleaseMemObject(room); return 1; }
        cl.rooms = more;
        for (cl.count = cl.count * 2 + 16; i < cl.count; i++) more[i] = 0;
        i = (cl.count - 16) / 2;
    }
    cl.rooms[i] = room;
    unlock(&cl_lock);
    *there = (i + 1) << CL_PLACE | 1ULL << (CL_PLACE - 1);
    return 0;
}
static int cl_free(U there) {
    U at;
    void *room = cl_room(there, &at);
    lock(&cl_lock);
    cl.rooms[(there >> CL_PLACE) - 1] = 0;
    unlock(&cl_lock);
    return cl.clReleaseMemObject(room);
}
static int cl_to_card(U there, const void *from, U size, void *stream) {
    U at;
    void *room = cl_room(there, &at);
    return cl.clEnqueueWriteBuffer(stream, room, 0, at, size, from, 0, 0, 0) || cl.clFlush(stream);
}
static int cl_from_card(void *to, U there, U size, void *stream) {
    U at;
    void *room = cl_room(there, &at);
    return cl.clEnqueueReadBuffer(stream, room, 0, at, size, to, 0, 0, 0) || cl.clFlush(stream);
}

/* Compiles one loop for this card; the names of the others stay undefined, so their text is no work. */
static int cl_kernel(CardLoop *loop) {
    char how[300];
    U n = 0;
    if (!loop->cl) return 1;
    for (const char *p = "-D ONLY_"; *p; p++) how[n++] = *p;
    for (const char *p = loop->name; *p && n < 250; p++) how[n++] = *p;
    for (const char *p = cl.way; *p; p++) how[n++] = *p;
    how[n] = 0;
    int wrong = 0;
    void *program = cl.clCreateProgramWithSource(cl.context, 1, &loop->cl, 0, &wrong);
    if (wrong) return wrong;
    wrong = cl.clBuildProgram(program, 1, &cl.device, how, 0, 0);
    if (wrong && card.says) {
        char why[1000];
        U size = 0;
        cl.clGetProgramBuildInfo(program, cl.device, 0x1183, sizeof why, why, &size);
        fprintf(kaelort_stderr(), "gpu: %.*s\n", (int)(size < sizeof why ? size : sizeof why), why);
    }
    if (!wrong) loop->kernel = cl.clCreateKernel(program, loop->name, &wrong);
    cl.clReleaseProgram(program);  /* the kernel keeps what it needs */
    if (wrong) return wrong;
    void **more = realloc(cl.kernels, (cl.kernel_count + 1) * sizeof *more);
    if (!more) return 1;
    cl.kernels = more;
    more[cl.kernel_count++] = loop->kernel;
    return 0;
}

static int cl_launch(CardLoop *loop, void *stream, const void *context, const U *lists, U start, U end, U order, U stopped) {
    U at, rounds = (end - start + 127) & ~127ULL;
    void *room = cl_room(stopped, &at);
    unsigned nth = 0;
    int wrong = 0;
    lock(&cl_lock);  /* a kernel has one set of arguments, whoever sets them */
#define GIVE(x) wrong |= cl.clSetKernelArg(loop->kernel, nth++, sizeof (x), &(x))
    GIVE(room);
    GIVE(order);
    for (U i = 0; i < loop->count; i++) {
        room = lists[i] ? cl.rooms[(lists[i] >> CL_PLACE) - 1] : 0;
        at = lists[i] ? (lists[i] & (1ULL << CL_PLACE) - 1) - (1ULL << (CL_PLACE - 1)) : 0;
        GIVE(room);
        GIVE(at);
    }
    wrong |= cl.clSetKernelArg(loop->kernel, nth++, (loop->size + 7) & ~7ULL, context);
    GIVE(start);
    GIVE(end);
#undef GIVE
    wrong = wrong || cl.clEnqueueNDRangeKernel(stream, loop->kernel, 1, 0, &rounds, 0, 0, 0, 0);
    unlock(&cl_lock);
    return wrong || cl.clFlush(stream);
}

static int cl_ends(void *context) {
    for (U i = 0; i < cl.count; i++) if (cl.rooms[i]) cl.clReleaseMemObject(cl.rooms[i]);
    for (U i = 0; i < cl.kernel_count; i++) cl.clReleaseKernel(cl.kernels[i]);
    free(cl.rooms);
    free(cl.kernels);
    cl.rooms = cl.kernels = 0;
    cl.count = cl.kernel_count = 0;
    return cl.clReleaseContext(context);
}

static int says(const Byte *text, const char *word) {
    for (; *text; text++) {
        U n = 0;
        while (word[n] && text[n] == (Byte)word[n]) n++;
        if (!word[n]) return 1;
    }
    return 0;
}

/* The best card that computes as the processor does: one with memory of its own before one inside the processor. */
static int cl_device(void) {
    void *platforms[8], *devices[8];
    unsigned found = 0, count = 0;
    int best = 0;
    if (cl.clGetPlatformIDs(8, platforms, &found)) return 0;
    for (unsigned p = 0; p < found && p < 8; p++) {
        if (cl.clGetDeviceIDs(platforms[p], CL_GPU, 8, devices, &count)) continue;
        for (unsigned d = 0; d < count && d < 8; d++) {
            U floats = 0, doubles = 0;
            unsigned shares = 1;
            Byte can[8192] = {0};
            const U needs = CL_TINY | CL_INFINITE | CL_NEAREST;
            cl.clGetDeviceInfo(devices[d], CL_FLOATS, 8, &floats, 0);
            cl.clGetDeviceInfo(devices[d], 0x1032, 8, &doubles, 0);  /* the same for 64 bits: 0 if it has none */
            cl.clGetDeviceInfo(devices[d], CL_SHARES_MEMORY, 4, &shares, 0);
            cl.clGetDeviceInfo(devices[d], CL_EXTENSIONS, sizeof can - 1, can, 0);
            if (!says(can, "cl_khr_int64_extended_atomics") || (floats & needs) != needs || !(floats & CL_DIVIDES || doubles) || best > !shares) continue;
            best = 1 + !shares;
            cl.device = devices[d];
            cl.way = floats & CL_DIVIDES ? " -w -cl-fp32-correctly-rounded-divide-sqrt" : " -w -D BY_DOUBLE";
        }
    }
    return best;
}

static int cl_opens(void) {
    void *from = library("OpenCL.dll", "libOpenCL.so.1");
    int wrong = 0;
    if (!from) return 0;
#define X(gives, name, takes) if (!(cl.name = (gives (*) takes)driver_call(from, #name))) return 0;
    CL_CALLS(X)
#undef X
    if (!cl_device() || cl.clGetDeviceInfo(cl.device, CL_NAME, sizeof card.name, card.name, 0)) return 0;
    card.context = cl.context = cl.clCreateContext(0, 1, &cl.device, 0, 0, &wrong);
    if (wrong) { card.context = 0; return 0; }
    cu.use = cl_uses; cu.leave = cl_leaves; cu.alloc = cl_alloc; cu.free = cl_free; cu.end = cl_ends; cu.stream = cl_stream;
    cu.to_card = cl_to_card; cu.from_card = cl_from_card; cu.pin = cl_pins; cu.unpin = cl_unpins; cu.wait = cl_waits;
    return 1;
}
