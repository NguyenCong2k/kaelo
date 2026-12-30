/* Files, folders and other programs. Part of runtime.c.

   What can go wrong returns 0 when it went well, and otherwise one of these; `why_not` in std/files.klo has the words. */
enum { NOT_THERE = 1, DENIED, THERE_ALREADY, NO_TEXT, NOT_EMPTY, IN_USE, BAD_NAME, IS_FOLDER, DISK_FULL, REFUSED, NO_FOLDER };

typedef void KaeloFile;
extern KaeloFile *fopen(const char *, const char *);
extern U fread(void *, U, U, KaeloFile *);
extern U fwrite(const void *, U, U, KaeloFile *);
extern int fclose(KaeloFile *);
extern int ferror(KaeloFile *);
#ifdef _WIN32
#define file_seek _fseeki64
#define file_tell _ftelli64
#else
#define file_seek fseeko
#define file_tell ftello
#endif
extern int file_seek(KaeloFile *, long long, int);
extern long long file_tell(KaeloFile *);

static int text_has_nul(const Text *t) {
    for (U i = 0; i < t->len; ++i) if (t->p[i] == 0) return 1;
    return 0;
}
static char *text_cstr(U h) {
    Text *t = (Text *)h;
    if (!t || text_has_nul(t)) return 0;
    char *s = kaelort_alloc(t->len + 1);
    copy_bytes((Byte *)s, t->p, t->len);
    s[t->len] = 0;
    return s;
}

/* A path as the system wants it: 16 bits a letter on Windows. */
#ifdef _WIN32
typedef unsigned short Letter;
extern int MultiByteToWideChar(unsigned, unsigned, const char *, int, Letter *, int);
extern int WideCharToMultiByte(unsigned, unsigned, const Letter *, int, char *, int, const char *, int *);
extern KaeloFile *_wfopen(const Letter *, const Letter *);
extern unsigned long GetLastError(void);
extern unsigned long GetFileAttributesW(const Letter *);
extern unsigned long GetFullPathNameW(const Letter *, unsigned long, Letter *, Letter **);
extern int CreateDirectoryW(const Letter *, void *);
extern int RemoveDirectoryW(const Letter *);
extern int DeleteFileW(const Letter *);
extern int MoveFileExW(const Letter *, const Letter *, unsigned long);
typedef struct { unsigned attributes, times[6], size[2], unused[2]; Letter name[260], short_name[14]; } Found;
extern void *FindFirstFileW(const Letter *, Found *);
extern int FindNextFileW(void *, Found *);
extern int FindClose(void *);

static int slash(Letter c) { return c == '/' || c == '\\'; }
static Letter *wide(const char *s) {
    int n = MultiByteToWideChar(65001, 0, s, -1, 0, 0);
    Letter *w = kaelort_alloc((U)n * sizeof *w);
    MultiByteToWideChar(65001, 0, s, -1, w, n);
    return w;
}
/* Windows takes 259 letters, and 247 for a folder, unless the name is whole and has this in front. */
#define LONGEST 247
static Letter *path_of(U h) {
    char *s = ((Text *)h)->len ? text_cstr(h) : 0;
    if (!s) return 0;
    Letter *w = wide(s);
    kaelort_free(s);
    U n = GetFullPathNameW(w, 0, 0, 0);
    if (n <= LONGEST + 1 || (slash(w[0]) && slash(w[1]) && (w[2] == '?' || w[2] == '.'))) return w;
    Letter *whole = kaelort_alloc((n + 8) * sizeof *whole), *at = whole + 8;
    n = GetFullPathNameW(w, (unsigned long)n, at, 0);
    kaelort_free(w);
    static const Letter there[] = L"\\\\?\\UNC\\";
    int server = at[0] == '\\' && at[1] == '\\';  /* \\server\share becomes \\?\UNC\server\share */
    if (server) at += 2;
    n -= (U)server * 2;
    U front = server ? 8 : 4;
    __builtin_memmove(whole + front, at, (n + 1) * sizeof *whole);
    __builtin_memcpy(whole, there, front * sizeof *whole);
    return whole;
}
static int why(void) {
    switch (GetLastError()) {
        case 2: case 3: return NOT_THERE;
        case 267: return NO_FOLDER;
        case 5: case 19: return DENIED;
        case 80: case 183: return THERE_ALREADY;
        case 145: return NOT_EMPTY;
        case 32: case 33: return IN_USE;
        case 87: case 123: case 161: case 206: return BAD_NAME;
        case 39: case 112: return DISK_FULL;
        default: return REFUSED;
    }
}
static int is_folder(const Letter *path) {
    unsigned a = (unsigned)GetFileAttributesW(path);
    return a != ~0u && a & 16;
}
static int is_there(const Letter *path) { return (unsigned)GetFileAttributesW(path) != ~0u; }
static KaeloFile *file_open(const Letter *path, char mode) { return _wfopen(path, (Letter[]){mode, 'b', 0}); }
static int make_one(const Letter *path) { return CreateDirectoryW(path, 0); }
#define make_private make_one  /* the folder for this is the user's own */
#define OTHER_SLASH 1
#else
typedef char Letter;
#ifdef __APPLE__
extern int *__error(void);
#define errno (*__error())
#define NAME_AT 21
#define FOLDER_NOT_EMPTY 66
#else
extern int *__errno_location(void);
#define errno (*__errno_location())
#define NAME_AT 19
#define FOLDER_NOT_EMPTY 39
#endif
extern int access(const char *, int);
extern int mkdir(const char *, unsigned);
extern int remove(const char *);
extern int rename(const char *, const char *);
extern void *opendir(const char *);
extern Byte *readdir(void *);  /* the name lies at NAME_AT, on every system this is built for */
extern int closedir(void *);

static Letter *path_of(U h) { return ((Text *)h)->len ? text_cstr(h) : 0; }
static int why(void) {
    switch (errno) {
        case 2: return NOT_THERE;
        case 20: return NO_FOLDER;
        case 1: case 13: case 30: return DENIED;
        case 17: return THERE_ALREADY;
        case FOLDER_NOT_EMPTY: return NOT_EMPTY;
        case 16: case 26: return IN_USE;
        case 22: case 36: case 63: return BAD_NAME;
        case 21: return IS_FOLDER;
        case 28: return DISK_FULL;
        default: return REFUSED;
    }
}
static int is_folder(const Letter *path) {
    void *d = opendir(path);
    if (d) closedir(d);
    return d != 0;
}
static int is_there(const Letter *path) { return access(path, 0) == 0; }
/* rename() that never writes over anything. */
#ifdef __APPLE__
extern int renamex_np(const char *, const char *, unsigned);
static int move_new(const Letter *a, const Letter *b) { return renamex_np(a, b, 4); }
#else
extern long syscall(long, ...);
#ifdef __aarch64__
#define RENAMEAT2 276
#else
#define RENAMEAT2 316
#endif
static int move_new(const Letter *a, const Letter *b) {
    if (!syscall(RENAMEAT2, -100, a, -100, b, 1)) return 0;
    return errno == 22 || errno == 38 ? rename(a, b) : -1;  /* a file system or a system that cannot do it: is_there has to be enough */
}
#endif
static KaeloFile *file_open(const Letter *path, char mode) { return fopen(path, (char[]){mode, 'b', 0}); }
static int make_one(const Letter *path) { return mkdir(path, 0777) == 0; }
static int make_private(const Letter *path) { return mkdir(path, 0700) == 0; }
static int slash(Letter c) { return c == '/'; }
#define OTHER_SLASH 0
#endif

/* ---- files ---- */
static int file_read(U path, BoxVec *out) {
    Letter *p = path_of(path);
    if (!p) return BAD_NAME;
    KaeloFile *f = file_open(p, 'r');
    int bad = f ? 0 : is_folder(p) ? IS_FOLDER : why();
    kaelort_free(p);
    if (bad) return bad;
    /* The size is a first guess only: the file may change meanwhile, and a pipe has none. */
    long long guess = file_seek(f, 0, 2) ? 0 : file_tell(f);
    if (guess > 0) file_seek(f, 0, 0);
    if (guess >> 40) guess = 0;  /* what a folder says here */
    U room = guess > 0 ? (U)guess + 1 : 4096, n = 0, got;
    Byte *buf = kaelort_alloc(room);
    while ((got = fread(buf + n, 1, room - n, f)))
        if ((n += got) == room) buf = kaelort_realloc(buf, room *= 2);
    if (ferror(f)) bad = why();
    fclose(f);
    if (bad) { kaelort_free(buf); return bad; }
    *out = (BoxVec){kaelort_realloc(buf, n), n, n};
    return 0;
}
int read_bytes(U path, BoxVec *out) { return file_read(path, out); }
int fs_read(U path, U *out) {
    BoxVec v;
    int bad = file_read(path, &v);
    if (bad) return bad;
    if (!valid(v.p, v.len)) { kaelort_free(v.p); return NO_TEXT; }
    U mark = v.len >= 3 && v.p[0] == 0xEF && v.p[1] == 0xBB && v.p[2] == 0xBF ? 3 : 0;  /* some editors put it in front; it is no part of the text */
    if (mark) __builtin_memmove(v.p, v.p + mark, v.len - mark);
    Text *t = (Text *)new_owned();
    t->len = v.len - mark;
    t->cap = v.len;
    t->p = v.p;
    *out = (U)t;
    return 0;
}

static int file_write(U path, const Byte *data, U n, char mode, int *out) {
    Letter *p = path_of(path);
    if (!p) return BAD_NAME;
    KaeloFile *f = file_open(p, mode);
    int bad = f ? 0 : is_folder(p) ? IS_FOLDER : why();
    kaelort_free(p);
    if (bad) return bad;
    if (n && fwrite(data, 1, n, f) != n) bad = why();
    if (fclose(f) && !bad) bad = why();  /* what was kept back reaches the disk here, so a full disk may show up here */
    *out = 0;
    return bad;
}
int fs_write(U path, U text, int *out) { return file_write(path, ((Text *)text)->p, ((Text *)text)->len, 'w', out); }
int fs_append(U path, U text, int *out) { return file_write(path, ((Text *)text)->p, ((Text *)text)->len, 'a', out); }
int write_bytes(U path, const Byte *data, U n, int *out) { return file_write(path, data, n, 'w', out); }

/* ---- folders ---- */
static int asks(U path, int (*what)(const Letter *)) {
    Letter *p = path_of(path);
    int yes = p && what(p);
    if (p) kaelort_free(p);
    return yes;
}
int fs_exists(U path) { return asks(path, is_there); }
int fs_is_folder(U path) { return asks(path, is_folder); }

/* Makes the folders above it, too. */
int fs_make_folder(U path, int *out) {
    Letter *p = path_of(path);
    if (!p) return BAD_NAME;
    int bad = 0, begun = 0;  /* what stands in front of the first folder is the name of a drive or of a server */
    for (U i = 1; ; i++) {
        Letter c = p[i];
        if (c && (!slash(c) || slash(p[i - 1]) || p[i - 1] == ':')) continue;
        p[i] = 0;
        bad = is_folder(p) || make_one(p) ? 0 : why();
        if (bad && is_folder(p)) bad = 0;  /* someone else was faster */
        p[i] = c;
        begun |= !bad;
        if ((bad && begun) || !c) break;
    }
    kaelort_free(p);
    *out = 0;
    return bad;
}

/* A new, empty folder that nobody else knows, where the system keeps what is for a short time; `kaelo test` says another place. */
extern U env_var(U);
static void entropy(unsigned *, U);
#ifdef _WIN32
/* GetTempPathW counts on the same names, and makes nothing good of an empty one. */
static U usual_place(void) {
    U asked = text_make((const Byte *)"LOCALAPPDATA", 12), found = env_var(asked);
    text_drop(asked);
    if (!found || !((Text *)found)->len) {
        if (found) text_drop(found);
        return text_make((const Byte *)".", 1);
    }
    text_push_bytes((Text *)found, (const Byte *)"/Temp", 5);
    return found;
}
#else
static U usual_place(void) { return text_make((const Byte *)"/tmp", 4); }
#endif
int fs_temp_folder(U name, U *out) {
    static const char *const places[] = {"KAELO_TEMP", "TMPDIR", "TEMP", "TMP"};
    Text *t = (Text *)name, *base = 0;
    if (!t->len) return BAD_NAME;
    for (U i = 0; i < t->len; i++) if (!t->p[i] || t->p[i] == '/' || t->p[i] == '\\' || t->p[i] == ':') return BAD_NAME;
    for (int i = 0; i < 4 && !(base && base->len); i++) {
        U asked = text_make((const Byte *)places[i], __builtin_strlen(places[i]));
        if (base) text_drop((U)base);
        base = (Text *)env_var(asked);
        text_drop(asked);
    }
    if (!base || !base->len) {
        if (base) text_drop((U)base);
        base = (Text *)usual_place();
    }
    Byte *p = kaelort_alloc(base->len + t->len + 18);
    U n = 0;
    unsigned number[2];
    entropy(number, 2);  /* a test, too, needs a new one each time */
    for (U i = 0; i < base->len; i++) p[n++] = base->p[i] == '\\' && OTHER_SLASH ? '/' : base->p[i];
    if (p[n - 1] != '/') p[n++] = '/';
    copy_bytes(p + n, t->p, t->len);
    n += t->len;
    p[n++] = '-';
    for (int i = 0; i < 16; i++) p[n++] = "0123456789abcdef"[number[i / 8] >> i % 8 * 4 & 15];
    U made = text_make(p, n);
    text_drop((U)base);
    kaelort_free(p);
    Letter *path = path_of(made);
    int bad = !path ? BAD_NAME : make_private(path) ? 0 : why();
    if (path) kaelort_free(path);
    if (bad) text_drop(made);
    else *out = made;
    return bad;
}

/* A file, or a folder with nothing in it. */
int fs_remove(U path, int *out) {
    Letter *p = path_of(path);
    if (!p) return BAD_NAME;
#ifdef _WIN32
    int bad = (is_folder(p) ? RemoveDirectoryW(p) : DeleteFileW(p)) ? 0 : why();
#else
    int bad = remove(p) ? why() : 0;
#endif
    kaelort_free(p);
    *out = 0;
    return bad;
}

/* ---- what is known about a file ---- */
#ifdef _WIN32
typedef struct { unsigned attributes, made[2], read[2], written[2], size[2]; } About;  /* a size begins with its upper half */
extern int GetFileAttributesExW(const Letter *, int, About *);
extern int CopyFileW(const Letter *, const Letter *, int);
extern void GetSystemTimeAsFileTime(unsigned *);
extern int FileTimeToSystemTime(const unsigned *, unsigned short *);
extern int SystemTimeToTzSpecificLocalTime(const void *, const unsigned short *, unsigned short *);
extern int SystemTimeToFileTime(const unsigned short *, unsigned *);
static long long since_1970(const unsigned *t) { return (long long)(((U)t[1] << 32 | t[0]) / 10000000) - 11644473600; }
/* As the clock on the wall showed it then. */
static long long on_the_wall(const unsigned *t) {
    unsigned short there[8], here[8];
    unsigned moved[2];
    if (!FileTimeToSystemTime(t, there) || !SystemTimeToTzSpecificLocalTime(0, there, here) || !SystemTimeToFileTime(here, moved)) return since_1970(t);
    return since_1970(moved);
}
static int about(const Letter *p, long long *size, long long *written) {
    About a;
    if (!GetFileAttributesExW(p, 0, &a)) return why();
    *size = a.attributes & 16 ? -1 : (long long)((U)a.size[0] << 32 | a.size[1]);
    *written = on_the_wall(a.written);
    return 0;
}
static int is_link(const Letter *p) {
    Found f;
    void *search = FindFirstFileW(p, &f);
    if (search == (void *)~0ULL) return 0;
    FindClose(search);
    return f.attributes & 1024 && (f.unused[0] == 0xA0000003u || f.unused[0] == 0xA000000Cu);
}
static int copy_new(const Letter *a, const Letter *b) { return CopyFileW(a, b, 1) ? 0 : why(); }
static void time_now(unsigned *t) { GetSystemTimeAsFileTime(t); }
#else
extern int stat(const char *, void *);
extern long readlink(const char *, char *, U);
extern long long time(long long *);
extern void *localtime_r(const long long *, void *);
#ifdef __APPLE__
#define SIZE_AT 12
#define WRITTEN_AT 6
#else
#define SIZE_AT 6
#define WRITTEN_AT 11
#endif
static long long since_1970(const long long *t) { return *t; }
static long long on_the_wall(const long long *t) {
    long long there[16];
    return localtime_r(t, there) ? *t + there[5] : *t;
}
static int about(const Letter *p, long long *size, long long *written) {
    long long a[32];
    if (stat(p, a)) return why();
    *size = is_folder(p) ? -1 : a[SIZE_AT];
    *written = on_the_wall(&a[WRITTEN_AT]);
    return 0;
}
static int is_link(const Letter *p) { char c; return readlink(p, &c, 1) >= 0; }
static int copy_new(const Letter *a, const Letter *b) {
    KaeloFile *from = fopen(a, "rb"), *to = from ? fopen(b, "wbx") : 0;
    int bad = to ? 0 : why();
    Byte *part = kaelort_alloc(65536);
    for (U n; !bad && (n = fread(part, 1, 65536, from));) if (fwrite(part, 1, n, to) != n) bad = why();
    if (!bad && ferror(from)) bad = why();
    kaelort_free(part);
    if (from) fclose(from);
    if (to && fclose(to) && !bad) bad = why();
    return bad;
}
static void time_now(long long *t) { *t = time(0); }
#endif
int fs_is_link(U path) { return asks(path, is_link); }

static int ask_about(U path, long long *size, long long *written) {
    Letter *p = path_of(path);
    if (!p) return BAD_NAME;
    int bad = about(p, size, written);
    kaelort_free(p);
    return bad;
}
int fs_size(U path, long long *out) {
    long long written;
    int bad = ask_about(path, out, &written);
    return bad ? bad : *out < 0 ? IS_FOLDER : 0;
}
int fs_modified(U path, long long *out) {
    long long size;
    return ask_about(path, &size, out);
}

/* Never writes over anything. */
int fs_copy(U from, U to, int *out) {
    Letter *a = path_of(from), *b = path_of(to);
    int bad = !a || !b ? BAD_NAME : is_folder(a) ? IS_FOLDER : is_there(a) && is_there(b) ? THERE_ALREADY : copy_new(a, b);
    if (a) kaelort_free(a);
    if (b) kaelort_free(b);
    *out = 0;
    return bad;
}

/* Never writes over anything. */
int fs_move(U from, U to, int *out) {
    Letter *a = path_of(from), *b = path_of(to);
    int bad = !a || !b ? BAD_NAME : !is_there(a) ? NOT_THERE : is_there(b) ? THERE_ALREADY : 0;  /* the system looks again below */
#ifdef _WIN32
    if (!bad && !MoveFileExW(a, b, 2)) bad = why();
#else
    if (!bad && move_new(a, b)) bad = why();
#endif
    if (a) kaelort_free(a);
    if (b) kaelort_free(b);
    *out = 0;
    return bad;
}

static void names_add(BoxVec *v, const Byte *name, U n) {
    if (name[0] == '.' && (n == 1 || (n == 2 && name[1] == '.'))) return;
    if (v->len == v->cap) v->p = kaelort_realloc(v->p, (v->cap = v->cap ? v->cap * 2 : 16) * 8);
    ((U *)v->p)[v->len++] = text_lossy(name, n);
}
int fs_list(U path, BoxVec *out) {
    Letter *p = path_of(path);
    if (!p) return BAD_NAME;
    *out = (BoxVec){0, 0, 0};
#ifdef _WIN32
    U n = 0;
    while (p[n]) n++;
    p = kaelort_realloc(p, (n + 3) * sizeof *p);
    if (!slash(p[n - 1])) p[n++] = '\\';
    p[n] = '*', p[n + 1] = 0;
    Found f;
    void *search = FindFirstFileW(p, &f);
    kaelort_free(p);
    if (search == (void *)~0ULL) return why();
    do {
        char name[1024];
        int len = WideCharToMultiByte(65001, 0, f.name, -1, name, sizeof name, 0, 0);
        if (len > 1) names_add(out, (Byte *)name, (U)len - 1);
    } while (FindNextFileW(search, &f));
    FindClose(search);
#else
    void *d = opendir(p);
    kaelort_free(p);
    if (!d) return why();
    for (Byte *e; (e = readdir(d));) {
        U n = 0;
        while (e[NAME_AT + n]) n++;
        names_add(out, e + NAME_AT, n);
    }
    closedir(d);
#endif
    return 0;
}

/* ---- other programs ---- */
typedef struct { int code; U text, errors; } Output;

typedef struct { Byte *p; U len, cap; } Bytes;
static Byte *bytes_room(Bytes *b) {
    if (b->cap - b->len < 4096) b->p = kaelort_realloc(b->p, b->cap = b->cap ? b->cap * 2 : 8192);
    return b->p + b->len;
}
static U bytes_text(Bytes *b) {
    U t = text_lossy(b->p, b->len);
    if (b->p) kaelort_free(b->p);
    return t;
}

#ifdef _WIN32
typedef struct { unsigned size, pad; Letter *reserved, *desktop, *title; unsigned place[8]; unsigned short show, more; void *rest, *in, *out, *err; } Startup;
typedef struct { void *process, *thread; unsigned ids[2]; } Started;
typedef struct { unsigned size, pad; void *descriptor; int inherit, pad2; } Security;
extern int CreatePipe(void **, void **, Security *, unsigned long);
extern int SetHandleInformation(void *, unsigned long, unsigned long);
extern int ReadFile(void *, void *, unsigned long, unsigned long *, void *);
extern void *CreateFileW(const Letter *, unsigned long, unsigned long, Security *, unsigned long, unsigned long, void *);
extern int CreateProcessW(const Letter *, Letter *, void *, void *, int, unsigned long, void *, const Letter *, Startup *, Started *);
extern int GetExitCodeProcess(void *, unsigned long *);
extern unsigned long SearchPathW(const Letter *, const Letter *, const Letter *, unsigned long, Letter *, Letter **);
extern unsigned long GetEnvironmentVariableW(const Letter *, Letter *, unsigned long);

static Lock starting = {0};  /* a program that starts meanwhile would keep our ends of the pipes open */

typedef struct { void *from; Bytes got; } Reader;
static unsigned long read_all(void *arg) {
    Reader *r = arg;
    for (unsigned long n;;) {
        Byte *to = bytes_room(&r->got);
        if (!ReadFile(r->from, to, 4096, &n, 0) || !n) return 0;
        r->got.len += n;
    }
}

/* One word of the command line, so that the program finds exactly this word again. */
static void word_add(Bytes *line, const Text *t) {
    U slashes = 0;
#define PUT(c) (bytes_room(line)[0] = (c), line->len++)
    if (line->len) PUT(' ');
    PUT('"');
    for (U i = 0; i < t->len; i++) {
        if (t->p[i] == '"') for (slashes++; slashes; slashes--) PUT('\\');
        else if (t->p[i] == '\\') { slashes++; PUT('\\'); continue; }
        slashes = 0;
        PUT(t->p[i]);
    }
    while (slashes--) PUT('\\');
    PUT('"');
#undef PUT
}

/* The file `name`, or `name.exe` if it has no '.', in this folder: its length in `full`, or 0. SearchPathW would take a ';' in the
   name of the folder for the end of it. */
static unsigned long in_folder(const Letter *folder, const Letter *name, Letter *full) {
    Letter file[1024];
    U n = 0;
    int dot = 0;
#define PUT(c) do { if (n == 1023) return 0; file[n++] = (c); } while (0)
    for (U i = 0; folder[i]; i++) PUT(folder[i]);
    PUT('\\');
    for (U i = 0; name[i]; i++) { PUT(name[i]); dot |= name[i] == '.'; }
    for (const char *end = ".exe"; !dot && *end; end++) PUT(*end);
#undef PUT
    file[n] = 0;
    unsigned long len = GetFullPathNameW(file, 1024, full, 0);
    return !is_there(file) || is_folder(file) || len >= 1024 ? 0 : len;
}

/* The file of a program: the one that is named, or `name.exe` in a folder of PATH. The folder we are in is not searched:
   whoever may write there could put a program of that name into it. */
static int find_program(const Letter *name, Letter *full) {
    int named = 0;
    U n = 0;
    for (; name[n]; n++) named |= slash(name[n]) || name[n] == ':';
    Letter *folders = 0;
    if (!named) {
        unsigned long size = GetEnvironmentVariableW(L"PATH", 0, 0);
        if (!size) return NOT_THERE;
        folders = kaelort_alloc(size * sizeof *folders);
        GetEnvironmentVariableW(L"PATH", folders, size);
    }
    unsigned long len = named ? SearchPathW(L".", name, L".exe", 1024, full, 0) : 0;
    /* One folder after the other: for Windows an empty one between two ';' is the folder we are in, and so is '.'. */
    for (Letter *from = folders, *to; from && !len; from = to) {
        /* One whose name holds a ';' stands in quotes there, and any other may: they are no part of the name. */
        int quoted = 0;
        Letter *end = from;
        for (to = from; *to && (quoted || *to != ';'); to++) {
            if (*to == '"') quoted = !quoted;
            else *end++ = *to;
        }
        int more = *to != 0;
        *end = 0;
        if (slash(from[0]) || (from[0] && from[1] == ':' && slash(from[2]))) len = in_folder(from, name, full);
        to = more ? to + 1 : 0;
    }
    if (folders) kaelort_free(folders);
    if (!len || len >= 1024) return NOT_THERE;
    /* cmd.exe would run these, and it reads their words in its own way: a word could become a command. */
    if (len < 4) return 0;
    U end = 0;
    for (int i = 1; i <= 4; i++) end = end << 8 | (full[len - 5 + i] < 128 ? full[len - 5 + i] | 32 : 0);
    return end == ('.' << 24 | 'b' << 16 | 'a' << 8 | 't') || end == ('.' << 24 | 'c' << 16 | 'm' << 8 | 'd') ? DENIED : 0;
}

int proc_run(U program, const U *words, U count, Output *out) {
    for (U i = 0; i < count; i++) if (text_has_nul((Text *)words[i])) return BAD_NAME;
    Letter *name = path_of(program), full[1024];
    if (!name) return BAD_NAME;
    int bad = find_program(name, full);
    kaelort_free(name);
    if (bad) return bad;
    Bytes line = {0, 0, 0};
    word_add(&line, (Text *)program);
    for (U i = 0; i < count; i++) word_add(&line, (Text *)words[i]);
    bytes_room(&line)[0] = 0;
    Letter *command = wide((char *)line.p);
    kaelort_free(line.p);

    Security given = {sizeof given, 0, 0, 1, 0};
    Startup how = {.size = sizeof how, .more = 0};
    how.place[7] = 0x100;  /* use these three */
    Started it;
    Reader text = {0}, errors = {0};
    lock(&starting);
    how.in = CreateFileW(L"NUL", 0x80000000UL, 3, &given, 3, 0, 0);
    bad = CreatePipe(&text.from, &how.out, &given, 0) && CreatePipe(&errors.from, &how.err, &given, 0) ? 0 : REFUSED;
    if (!bad) {
        SetHandleInformation(text.from, 1, 0);
        SetHandleInformation(errors.from, 1, 0);
        bad = CreateProcessW(full, command, 0, 0, 1, 0, 0, 0, &how, &it) ? 0 : why();
    }
    CloseHandle(how.in);
    if (how.out) CloseHandle(how.out);
    if (how.err) CloseHandle(how.err);
    unlock(&starting);
    kaelort_free(command);
    if (!bad) {
        void *other = CreateThread(0, 0, read_all, &errors, 0, 0);
        if (!other) stop("the system gives this program no more threads");
        read_all(&text);
        WaitForSingleObject(other, 0xffffffffUL);
        CloseHandle(other);
        WaitForSingleObject(it.process, 0xffffffffUL);
        unsigned long code = 0;
        GetExitCodeProcess(it.process, &code);
        CloseHandle(it.process);
        CloseHandle(it.thread);
        out->code = (int)code;
        out->text = bytes_text(&text.got);
        out->errors = bytes_text(&errors.got);
    }
    if (text.from) CloseHandle(text.from);
    if (errors.from) CloseHandle(errors.from);
    return bad;
}
#else
typedef struct { int fd; short want, got; } Poll;
extern int poll(Poll *, unsigned long, int);
extern int pipe(int *);
extern int fcntl(int, int, ...);
extern int fork(void);
extern int dup2(int, int);
extern int open(const char *, int, ...);
extern int close(int);
extern long long read(int, void *, U);
extern long long write(int, const void *, U);
extern int execvp(const char *, char *const *);
extern int waitpid(int, int *, int);
extern void _exit(int);

static int read_some(int fd, Bytes *b) {
    for (;;) {
        long long n = read(fd, bytes_room(b), 4096);
        if (n > 0) b->len += (U)n;
        if (n >= 0 || errno != 4) return n > 0;
    }
}

int proc_run(U program, const U *words, U count, Output *out) {
    char **args = kaelort_alloc((count + 2) * sizeof *args);
    int bad = !(args[0] = path_of(program));
    for (U i = 0; i < count; i++) bad |= !(args[i + 1] = text_cstr(words[i]));
    args[count + 1] = 0;
    int ends[6] = {-1, -1, -1, -1, -1, -1}, pid = -1;  /* its text, its errors, and why it did not start */
    bad = bad ? BAD_NAME : pipe(ends) || pipe(ends + 2) || pipe(ends + 4) ? REFUSED : 0;
    if (!bad) {
        for (int i = 0; i < 6; i++) fcntl(ends[i], 2, 1);  /* not for programs that start meanwhile */
        pid = fork();
        if (!pid) {
            int nothing = open("/dev/null", 0);
            if (nothing < 0) close(0);
            else if (nothing) { dup2(nothing, 0); close(nothing); }
            dup2(ends[1], 1);
            dup2(ends[3], 2);
            execvp(args[0], args);
            int reason = errno;
            write(ends[5], &reason, sizeof reason);
            _exit(127);
        }
        if (pid < 0) bad = why();
    }
    for (int i = 1; i < 6; i += 2) if (ends[i] >= 0) close(ends[i]);
    if (!bad) {
        Bytes text = {0, 0, 0}, errors = {0, 0, 0};
        Poll both[2] = {{ends[0], 1, 0}, {ends[2], 1, 0}};
        while (both[0].fd >= 0 || both[1].fd >= 0) {
            if (poll(both, 2, -1) < 0) continue;
            for (int i = 0; i < 2; i++) if (both[i].fd >= 0 && both[i].got && !read_some(both[i].fd, i ? &errors : &text)) both[i].fd = -1;
        }
        int reason = 0, status = 0;
        if (read(ends[4], &reason, sizeof reason) == sizeof reason) { errno = reason; bad = why(); }
        while (waitpid(pid, &status, 0) < 0 && errno == 4) {}
        out->code = status & 127 ? 128 + (status & 127) : status >> 8 & 255;
        out->text = bytes_text(&text);
        out->errors = bytes_text(&errors);
        if (bad) { text_drop(out->text); text_drop(out->errors); }
    }
    for (int i = 0; i < 6; i += 2) if (ends[i] >= 0) close(ends[i]);
    for (U i = 0; i <= count; i++) if (args[i]) kaelort_free(args[i]);
    kaelort_free(args);
    return bad;
}
#endif
