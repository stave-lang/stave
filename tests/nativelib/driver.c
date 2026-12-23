#define _GNU_SOURCE
#include <asm/prctl.h>
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define KIND_BOUNDS 0
#define KIND_ASSERT 3
#define KIND_OOM 4
#define KIND_STACK 5
#define KIND_CPU 7
#define KIND_POISONED 10
#define MSG_CAP 4096
#define TEXT_CAP 3512
#define MXCSR_ODD 0xffc0u
#define CW_ODD 0x0f7f

typedef struct stave_hooks {
    uint32_t size, version;
    void *ctx;
    void *(*alloc)(void *, size_t, size_t);
    void (*free)(void *, void *, size_t, size_t);
    void *(*realloc)(void *, void *, size_t, size_t, size_t);
    void *(*map)(void *, size_t, size_t);
    void (*unmap)(void *, void *, size_t);
    void (*panic)(void *, const uint8_t *, size_t, uint32_t);
    void (*abort)(void *);
    int32_t (*wait)(void *, uint32_t *, uint32_t, uint64_t);
    void (*wake)(void *, uint32_t *, uint32_t);
} stave_hooks;

uint64_t nl_call_checked(void *fn, const uint64_t *args);
extern uint64_t nl_mask;

static int out_fd = 2;
static int fails;

static void say(const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    vdprintf(out_fd, fmt, ap);
    va_end(ap);
}

#define CHECK(c, ...) do { if (!(c)) { fails++; say("FAIL %s:%d: ", __FILE__, __LINE__); say(__VA_ARGS__); say("\n"); } } while (0)
#define REQUIRE(c, ...) do { if (!(c)) { say("FAIL %s:%d: ", __FILE__, __LINE__); say(__VA_ARGS__); say("\n"); exit(1); } } while (0)

struct record {
    int calls;
    uint32_t kind;
    pid_t tid;
    int aligned, on_stack, env_ok;
    void *ctx;
    size_t len;
    char *msg;
};

static __thread struct record rec;
static __thread char *stack_lo, *stack_hi;
static __thread uint64_t tls_canary = 0x7e57c0de;
static int hook_ctx;
static int hook_pipe = -1;

static void thread_setup(void) {
    pthread_attr_t a;
    void *lo;
    size_t n;
    REQUIRE(pthread_getattr_np(pthread_self(), &a) == 0, "pthread_getattr_np");
    pthread_attr_getstack(&a, &lo, &n);
    pthread_attr_destroy(&a);
    stack_lo = lo;
    stack_hi = (char *)lo + n;
    rec.msg = calloc(1, MSG_CAP);
    REQUIRE(rec.msg, "calloc");
}

static void thread_done(void) {
    free(rec.msg);
    rec.msg = NULL;
}

static inline uint32_t get_mxcsr(void) {
    uint32_t v;
    __asm__ volatile("stmxcsr %0" : "=m"(v));
    return v;
}

static inline void set_mxcsr(uint32_t v) {
    __asm__ volatile("ldmxcsr %0" : : "m"(v));
}

static inline uint16_t get_cw(void) {
    uint16_t v;
    __asm__ volatile("fnstcw %0" : "=m"(v));
    return v;
}

static inline void set_cw(uint16_t v) {
    __asm__ volatile("fldcw %0" : : "m"(v));
}

static void panic_hook(void *ctx, const uint8_t *msg, size_t len, uint32_t kind) {
    volatile char local = 0;
    uint64_t flags;
    size_t n = len < MSG_CAP - 1 ? len : MSG_CAP - 1;
    int aligned = ((uintptr_t)__builtin_frame_address(0) & 15) == 0;
    __asm__ volatile("pushfq; popq %0" : "=r"(flags));
    rec.calls++;
    rec.kind = kind;
    rec.tid = gettid();
    rec.aligned = aligned;
    rec.on_stack = (char *)&local >= stack_lo && (char *)&local < stack_hi;
    rec.env_ok = (get_mxcsr() & 0xffc0) == 0x1f80 && !(flags & 0x400);
    rec.ctx = ctx;
    rec.len = len;
    if (rec.msg) {
        memcpy(rec.msg, msg, n);
        rec.msg[n] = 0;
    }
    if (hook_pipe >= 0) {
        ssize_t w = write(hook_pipe, "H", 1);
        (void)w;
    }
}

static void check_hook(int before, uint32_t kind, const char *what, const char *part) {
    CHECK(rec.calls == before + 1, "%s: panic hook ran %d times", what, rec.calls - before);
    if (rec.calls == before)
        return;
    CHECK(rec.kind == kind, "%s: kind %u, want %u (%s)", what, rec.kind, kind, rec.msg);
    CHECK(rec.tid == gettid(), "%s: hook on thread %d, call on %d", what, rec.tid, gettid());
    CHECK(rec.aligned, "%s: hook entered with a misaligned stack", what);
    CHECK(rec.on_stack, "%s: hook not on the calling thread's stack", what);
    CHECK(rec.env_ok, "%s: hook saw non-default MXCSR or DF", what);
    CHECK(rec.ctx == &hook_ctx, "%s: hook ctx is not the registered one", what);
    CHECK(part == NULL || strstr(rec.msg, part), "%s: message lacks \"%s\": %s", what, part, rec.msg);
}

static const int sentinel_sigs[] = {SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGTRAP, SIGABRT, SIGPIPE, SIGCHLD};

static void sentinel(int s) {
    if (s != SIGPIPE && s != SIGCHLD) {
        say("FAIL: the process received signal %d\n", s);
        _exit(99);
    }
}

static volatile sig_atomic_t storm_ticks;

static void storm_handler(int s) {
    volatile char pad[8192];
    for (size_t i = 0; i < sizeof pad; i += 64)
        pad[i] = (char)s;
    storm_ticks++;
}

struct state {
    struct sigaction act[65];
    int have[65];
    stack_t ss;
    sigset_t mask;
    uint64_t fs, gs;
    int threads;
};

static int threads_now(void) {
    char buf[8192];
    int fd = open("/proc/self/status", O_RDONLY);
    ssize_t n = fd < 0 ? -1 : read(fd, buf, sizeof buf - 1);
    char *p;
    if (fd >= 0)
        close(fd);
    if (n <= 0)
        return -1;
    buf[n] = 0;
    p = strstr(buf, "Threads:");
    return p ? atoi(p + 8) : -1;
}

static void take_state(struct state *s) {
    memset(s, 0, sizeof *s);
    for (int i = 1; i <= 64; i++)
        s->have[i] = sigaction(i, NULL, &s->act[i]) == 0;
    sigaltstack(NULL, &s->ss);
    pthread_sigmask(SIG_BLOCK, NULL, &s->mask);
    syscall(SYS_arch_prctl, ARCH_GET_FS, &s->fs);
    syscall(SYS_arch_prctl, ARCH_GET_GS, &s->gs);
    s->threads = threads_now();
}

static void sleep_ms(long ms) {
    struct timespec t = {ms / 1000, (ms % 1000) * 1000000};
    while (nanosleep(&t, &t) != 0 && errno == EINTR) {
    }
}

static double now_s(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}

static void check_state(const struct state *a) {
    struct state b;
    for (int i = 0; i < 200 && threads_now() != a->threads; i++)
        sleep_ms(5);
    take_state(&b);
    for (int i = 1; i <= 64; i++) {
        if (!a->have[i])
            continue;
        CHECK(a->act[i].sa_handler == b.act[i].sa_handler && a->act[i].sa_flags == b.act[i].sa_flags, "signal %d handler changed", i);
        CHECK(memcmp(&a->act[i].sa_mask, &b.act[i].sa_mask, 8) == 0, "signal %d handler mask changed", i);
    }
    CHECK(a->ss.ss_flags == b.ss.ss_flags && a->ss.ss_sp == b.ss.ss_sp && a->ss.ss_size == b.ss.ss_size, "sigaltstack changed");
    for (int i = 1; i <= 64; i++)
        CHECK(sigismember(&a->mask, i) == sigismember(&b.mask, i), "signal mask changed at %d", i);
    CHECK(a->fs == b.fs, "FS base changed");
    CHECK(a->gs == b.gs, "GS base changed");
    CHECK(a->threads == b.threads, "library left threads: %d -> %d", a->threads, b.threads);
    CHECK(tls_canary == 0x7e57c0de, "host TLS clobbered");
}

static void query_handler(int s);

static void install_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = sentinel;
    for (size_t i = 0; i < sizeof sentinel_sigs / sizeof *sentinel_sigs; i++) {
        sa.sa_flags = sentinel_sigs[i] == SIGSEGV ? SA_ONSTACK : 0;
        sigaction(sentinel_sigs[i], &sa, NULL);
    }
    sa.sa_handler = storm_handler;
    sa.sa_flags = SA_RESTART;
    sigaction(SIGRTMIN, &sa, NULL);
    sa.sa_handler = query_handler;
    sigaction(SIGRTMIN + 1, &sa, NULL);
}

static int capture[2][2];

static void capture_output(void) {
    out_fd = fcntl(2, F_DUPFD, 10);
    REQUIRE(out_fd >= 0, "dup stderr");
    for (int i = 0; i < 2; i++) {
        REQUIRE(pipe2(capture[i], O_NONBLOCK) == 0, "pipe");
        REQUIRE(dup2(capture[i][1], i + 1) == i + 1, "dup2");
    }
}

static void check_output(void) {
    for (int i = 0; i < 2; i++) {
        char buf[256];
        ssize_t n = read(capture[i][0], buf, sizeof buf - 1);
        if (n > 0) {
            buf[n] = 0;
            CHECK(0, "the library wrote to fd %d: %s", i + 1, buf);
        }
    }
}

static void *lib;

static void *sym(const char *name) {
    void *p = dlsym(lib, name);
    REQUIRE(p, "missing export %s", name);
    return p;
}

static void load(const char *path) {
    lib = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    REQUIRE(lib, "dlopen: %s", dlerror());
}

typedef uint64_t (*raw0)(void);
typedef uint64_t (*raw1)(uint64_t);
typedef uint64_t (*raw2)(uint64_t, uint64_t);
typedef uint64_t (*raw3)(uint64_t, uint64_t, uint64_t);
typedef int64_t (*add8_fn)(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
typedef double (*f9_fn)(double, double, double, double, double, double, double, double, double);
typedef double (*scale_fn)(double, double);
typedef uint32_t (*set_hooks_fn)(const stave_hooks *);
typedef uint64_t (*count_fn)(void);
typedef size_t (*copy_fn)(uint8_t *, size_t);
typedef const uint8_t *(*ptr_fn)(void);

static const uint64_t G = 0xabcdef0000000000ull;

static uint64_t fn_u64(const char *name, uint64_t a) {
    return ((raw1)sym(name))(G | a);
}

static uint32_t fn_u32(const char *name, uint64_t a) {
    return (uint32_t)fn_u64(name, a);
}

static uint64_t work_want(uint64_t n) {
    return n ? 3 * n * (n - 1) / 2 : 0;
}

static uint64_t deep_want(uint64_t n) {
    return n * (n + 1) / 2 + 1;
}

static double garbage_f32(float f) {
    uint32_t b;
    uint64_t v;
    double d;
    memcpy(&b, &f, 4);
    v = G | b;
    memcpy(&d, &v, 8);
    return d;
}

static uint32_t count_now(void) {
    return (uint32_t)((count_fn)sym("stave_panic_count"))();
}

static stave_hooks panic_only(void) {
    stave_hooks h;
    memset(&h, 0, sizeof h);
    h.size = sizeof h;
    h.version = 1;
    h.ctx = &hook_ctx;
    h.panic = panic_hook;
    return h;
}

static void *no_alloc(void *c, size_t n, size_t a) {
    (void)c;
    (void)n;
    (void)a;
    return NULL;
}

static void check_bad_hooks(set_hooks_fn set, const stave_hooks *good) {
    stave_hooks h = *good;
    h.size = 4;
    CHECK((uint32_t)set(&h) == 2, "set_hooks accepted a bad size");
    h = *good;
    h.version = 99;
    CHECK((uint32_t)set(&h) == 2, "set_hooks accepted a bad version");
    h = *good;
    h.alloc = no_alloc;
    h.free = NULL;
    CHECK((uint32_t)set(&h) == 3, "set_hooks accepted alloc without free");
}

static void set_panic_hook(void) {
    stave_hooks h = panic_only();
    set_hooks_fn set = (set_hooks_fn)sym("stave_set_hooks");
    check_bad_hooks(set, &h);
    REQUIRE((uint32_t)set(&h) == 0, "stave_set_hooks failed");
    CHECK((uint32_t)set(&h) == 1, "a second stave_set_hooks must return 1");
}

static void checked(const char *name, const uint64_t *args, uint64_t want, int width) {
    uint64_t r = nl_call_checked(sym(name), args);
    uint64_t m = width == 64 ? ~0ull : (1ull << width) - 1;
    REQUIRE(nl_mask == 0, "%s broke the calling convention, mask %#lx (rbx rbp r12-r15 mxcsr cw df)", name, (unsigned long)nl_mask);
    CHECK((r & m) == (want & m), "%s returned %#lx, want %#lx", name, (unsigned long)r, (unsigned long)want);
}

static void abi_values(void) {
    add8_fn add8 = (add8_fn)sym("nl_add8");
    int64_t want = -128 + 255 - 32768 + 65535 - 2147483648ll + 4294967295ll + 5 + 1000;
    CHECK(add8(G | 0x80, G | 0xff, G | 0x8000, G | 0xffff, G | 0x80000000ull, G | 0xffffffffull, 5, G | 1) == want, "nl_add8: narrow args");
    CHECK(add8(G, G, G, G, G, G, -7, 0xff00) == -7, "nl_add8: bits above a bool read");

    float v[9] = {1.5f, 2.25f, -3.0f, 4.5f, 5.0f, -6.5f, 7.0f, 8.125f, 1024.0f};
    double fw = 0;
    for (int i = 0; i < 9; i++)
        fw += (double)(i + 1) * (double)v[i];
    f9_fn f9 = (f9_fn)sym("nl_f9");
    CHECK(f9(garbage_f32(v[0]), garbage_f32(v[1]), garbage_f32(v[2]), garbage_f32(v[3]), garbage_f32(v[4]), garbage_f32(v[5]), garbage_f32(v[6]), garbage_f32(v[7]), garbage_f32(v[8])) == fw, "nl_f9");

    scale_fn scale = (scale_fn)sym("nl_scale");
    CHECK(scale(garbage_f32(1.5f), -2.25) == -3.375, "nl_scale");

    uint8_t buf[320];
    uint32_t sum = 0;
    for (int i = 0; i < 300; i++) {
        buf[i] = (uint8_t)i;
        sum += buf[i];
    }
    CHECK((uint32_t)((raw2)sym("nl_sum"))((uintptr_t)buf, G | 300) == sum, "nl_sum");
    memset(buf, 0x11, sizeof buf);
    ((raw3)sym("nl_fill"))((uintptr_t)buf + 8, G | 100, G | 0x5a);
    int ok = 1;
    for (int i = 0; i < 320; i++)
        ok &= buf[i] == (i >= 8 && i < 108 ? 0x5a : 0x11);
    CHECK(ok, "nl_fill wrote the wrong bytes");

    CHECK((fn_u64("nl_is_odd", 3) & 0xff) == 1, "nl_is_odd(3)");
    CHECK((fn_u64("nl_is_odd", 4) & 0xff) == 0, "nl_is_odd(4)");
    CHECK((fn_u64("nl_is_odd", 0x103) & 0xff) == 1, "nl_is_odd: bits above a u8 read");
    CHECK(fn_u32("nl_helper", 7) == 21, "nl_helper");
    CHECK(fn_u64("nl_work", 100) == work_want(100), "nl_work");

    uint64_t a[8] = {G | 0x80, G | 0xff, G | 0x8000, G | 0xffff, G | 0x80000000ull, G | 0xffffffffull, 5, G | 1};
    checked("nl_add8", a, (uint64_t)want, 64);
    uint64_t w[8] = {G | 50};
    checked("nl_work", w, work_want(50), 64);
}

static void step_abi(void) {
    uint32_t mx0 = get_mxcsr();
    uint16_t cw0 = get_cw();
    abi_values();
    REQUIRE(!fails, "ABI checks failed");

    volatile float tiny = 1e-40f;
    volatile double tinyd = 1e-310;
    double want_f = (double)tiny, want_d = tinyd;
    double arg_f = garbage_f32(tiny);
    scale_fn scale = (scale_fn)sym("nl_scale");
    set_mxcsr(MXCSR_ODD);
    set_cw(CW_ODD);
    double got_f = scale(arg_f, 1.0);
    double got_d = scale(garbage_f32(1.0f), tinyd);
    uint32_t mx1 = get_mxcsr();
    uint16_t cw1 = get_cw();
    uint64_t a[8] = {G | 1, G | 2, G | 3, G | 4, G | 5, G | 6, 7, G};
    nl_call_checked(sym("nl_add8"), a);
    uint64_t mask = nl_mask;
    set_mxcsr(mx0);
    set_cw(cw0);
    CHECK((mx1 & 0xffc0) == MXCSR_ODD && cw1 == CW_ODD, "MXCSR or x87 CW not restored: %#x %#x", mx1, cw1);
    CHECK(mask == 0, "nl_add8 under a non-default FP environment, mask %#lx", (unsigned long)mask);
    CHECK(memcmp(&got_f, &want_f, 8) == 0, "nl_scale flushed a subnormal f32 under DAZ");
    CHECK(memcmp(&got_d, &want_d, 8) == 0, "nl_scale flushed a subnormal f64 under FTZ");
}

static void step_values(void) {
    double k = 2.0000706057553987, c = 3.8774700541695277;
    double got = ((double (*)(double))sym("nl_consts"))(1.5);
    CHECK(got == 1.5 * k + c, "nl_consts(1.5) returned %a", got);
    if (dlsym(lib, "nl_dead"))
        CHECK(fn_u32("nl_dead", 41) == 42, "nl_dead(41)");
}

static void *worker(void *arg) {
    uintptr_t id = (uintptr_t)arg;
    uint64_t ok = 1;
    thread_setup();
    raw1 work = (raw1)sym("nl_work");
    for (uint32_t i = 0; i < 2000; i++) {
        uint32_t n = (uint32_t)(i % 97 + id);
        ok &= work(G | n) == work_want(n);
    }
    errno = (int)id;
    ok &= tls_canary == 0x7e57c0de && errno == (int)id && rec.calls == 0;
    thread_done();
    return (void *)ok;
}

static void *small_worker(void *arg) {
    uint64_t ok = 1;
    (void)arg;
    thread_setup();
    errno = 77;
    ok &= fn_u64("nl_work", 100) == work_want(100);
    ok &= fn_u64("nl_deep", 20000) == deep_want(20000);
    ok &= tls_canary == 0x7e57c0de && errno == 77 && rec.calls == 0;
    thread_done();
    return (void *)ok;
}

static void with_stack(size_t kib, void *(*fn)(void *), void *arg, const char *what) {
    pthread_attr_t a;
    pthread_t t;
    void *r;
    pthread_attr_init(&a);
    pthread_attr_setstacksize(&a, kib * 1024);
    REQUIRE(pthread_create(&t, &a, fn, arg) == 0, "pthread_create with a %zu KiB stack", kib);
    pthread_attr_destroy(&a);
    pthread_join(t, &r);
    CHECK(r == (void *)1, "%s on a %zu KiB stack", what, kib);
}

static void step_threads(void) {
    pthread_t t[8];
    for (uintptr_t i = 0; i < 8; i++)
        REQUIRE(pthread_create(&t[i], NULL, worker, (void *)(i + 1)) == 0, "pthread_create");
    for (int i = 0; i < 8; i++) {
        void *r;
        pthread_join(t[i], &r);
        CHECK(r == (void *)1, "worker %d: wrong result, TLS or errno", i);
    }
    with_stack(16, small_worker, NULL, "nl_work and nl_deep");
    errno = 5;
    CHECK(fn_u64("nl_work", 10) == work_want(10) && errno == 5, "errno after a call");
}

static void step_panic(void) {
    uint32_t c0 = count_now();
    int n = rec.calls;
    CHECK(fn_u32("nl_panic", 1) == 2 && rec.calls == n, "nl_panic(1) must succeed without the hook");
    uint32_t r = fn_u32("nl_panic", 9);
    CHECK(r == 0, "nl_panic(9) returned %u", r);
    check_hook(n, KIND_BOUNDS, "nl_panic", "panic: Bounds at ");
    CHECK(strstr(rec.msg, "nl_panic") != NULL, "message does not name nl_panic: %s", rec.msg);
    CHECK(count_now() == c0 + 1, "stave_panic_count: %u, want %u", count_now(), c0 + 1);

    uint8_t copy[MSG_CAP];
    copy_fn cp = (copy_fn)sym("stave_last_panic_copy");
    memset(copy, 0x7f, sizeof copy);
    size_t len = cp(copy, sizeof copy);
    CHECK(len == rec.len && len < MSG_CAP && memcmp(copy, rec.msg, len) == 0, "stave_last_panic_copy differs from the hook's message");
    memset(copy, 0x7f, sizeof copy);
    CHECK(cp(copy, 4) == rec.len && memcmp(copy, rec.msg, 4) == 0 && copy[4] == 0x7f, "stave_last_panic_copy with a short buffer");
    const uint8_t *p = ((ptr_fn)sym("stave_last_panic_ptr"))();
    uint32_t plen = (uint32_t)((count_fn)sym("stave_last_panic_len"))();
    CHECK(plen == rec.len && memcmp(p, rec.msg, plen) == 0, "stave_last_panic_ptr/len differ from the hook's message");

    uint64_t a[8] = {G | 9};
    n = rec.calls;
    checked("nl_panic", a, 0, 32);
    check_hook(n, KIND_BOUNDS, "nl_panic (register check)", NULL);
    uint32_t mx0 = get_mxcsr();
    uint16_t cw0 = get_cw();
    n = rec.calls;
    set_mxcsr(MXCSR_ODD);
    set_cw(CW_ODD);
    nl_call_checked(sym("nl_panic"), a);
    uint64_t mask = nl_mask;
    uint32_t mx1 = get_mxcsr();
    uint16_t cw1 = get_cw();
    set_mxcsr(mx0);
    set_cw(cw0);
    CHECK(mask == 0 && (mx1 & 0xffc0) == MXCSR_ODD && cw1 == CW_ODD, "failed call under a non-default FP environment, mask %#lx", (unsigned long)mask);
    check_hook(n, KIND_BOUNDS, "nl_panic (FP environment)", NULL);
    CHECK(fn_u64("nl_work", 20) == work_want(20), "a call after a panic");
}

static void step_text(void) {
    int n = rec.calls;
    ((void (*)(uint32_t))sym("nl_say"))(0);
    check_hook(n, KIND_ASSERT, "nl_say", "panic: Assert at ");
    size_t base = rec.len;
    for (uint32_t k = (uint32_t)(TEXT_CAP - base) - 3; k < TEXT_CAP - base + 4 && !fails; k++) {
        ((void (*)(uint32_t))sym("nl_say"))(k);
        size_t want = base + k < TEXT_CAP ? base + k : TEXT_CAP;
        CHECK(rec.len == want, "a report of %zu bytes arrived as %zu", base + k, rec.len);
        CHECK(((count_fn)sym("stave_last_panic_len"))() == rec.len, "stave_last_panic_len");
    }
}

static void *join_within(pthread_t t, int seconds, const char *what);

static copy_fn query_copy;
static count_fn query_count;
static volatile int query_stop;
static volatile unsigned query_runs, query_full, query_torn;

static void query_handler(int s) {
    static __thread uint8_t text[MSG_CAP];
    (void)s;
    query_count();
    memset(text, 0, sizeof text);
    size_t n = query_copy(text, sizeof text);
    __atomic_fetch_add(&query_runs, 1, __ATOMIC_RELAXED);
    if (n == 0)
        return;
    __atomic_fetch_add(&query_full, 1, __ATOMIC_RELAXED);
    const uint8_t *line = n <= TEXT_CAP ? memchr(text, '\n', n) : NULL;
    size_t at = line ? (size_t)(line - text) + 1 : n, m = 0;
    while (at + m < n && text[at + m] >= 'a')
        m++;
    int whole = line && strlen((char *)text) == n && memcmp(text, "panic: ", 7) == 0 && (at + m == n || (at + m + 1 == n && text[n - 1] == '\n'));
    for (size_t k = 0; whole && k < m; k++)
        whole = text[at + k] == 'a' + m % 26;
    if (!whole)
        __atomic_fetch_add(&query_torn, 1, __ATOMIC_RELAXED);
}

static void *query_worker(void *arg) {
    uint32_t len = (uint32_t)(uintptr_t)arg;
    void (*say_n)(uint32_t) = (void (*)(uint32_t))sym("nl_say");
    thread_setup();
    while (!query_stop)
        say_n(len);
    thread_done();
    return NULL;
}

static void step_query_in_handler(void) {
    pthread_t t[3];
    query_copy = (copy_fn)sym("stave_last_panic_copy");
    query_count = (count_fn)sym("stave_panic_count");
    query_stop = 0;
    ((void (*)(uint32_t))sym("nl_say"))(1);
    uint32_t c0 = count_now();
    for (uintptr_t i = 0; i < 3; i++)
        REQUIRE(pthread_create(&t[i], NULL, query_worker, (void *)(i * 700)) == 0, "pthread_create");
    double until = now_s() + 1.0;
    unsigned sent = 0;
    while (now_s() < until) {
        for (int i = 0; i < 3; i++)
            pthread_kill(t[i], SIGRTMIN + 1);
        sent++;
        usleep(20);
    }
    query_stop = 1;
    for (int i = 0; i < 3; i++)
        join_within(t[i], 10, "a failing call interrupted by a query");
    CHECK(query_runs > 100 && query_full > 100, "%u queries, %u with a text, %u rounds of signals", query_runs, query_full, sent);
    CHECK(count_now() - c0 > 100, "%u failed calls while the queries ran", count_now() - c0);
    CHECK(query_torn == 0, "%u of %u queries read a torn report", query_torn, query_full);
}

struct locker {
    const char *name;
    volatile int started, done;
    uint32_t ret;
    double done_at;
    struct record got;
    char msg[MSG_CAP];
    int hook_ok;
};

static void *locker_run(void *arg) {
    struct locker *l = arg;
    thread_setup();
    if (strcmp(l->name, "nl_lock_wait") == 0)
        while (!(((raw0)sym("nl_held"))() & 0xff))
            sleep_ms(1);
    l->started = 1;
    l->ret = (uint32_t)((raw0)sym(l->name))();
    l->done_at = now_s();
    l->got = rec;
    memcpy(l->msg, rec.msg, MSG_CAP);
    l->hook_ok = rec.calls == 1 && rec.tid == gettid() && rec.aligned && rec.on_stack && rec.env_ok;
    l->done = 1;
    thread_done();
    return NULL;
}

static void *join_within(pthread_t t, int seconds, const char *what) {
    void *r = NULL;
    struct timespec until;
    clock_gettime(CLOCK_REALTIME, &until);
    until.tv_sec += seconds;
    REQUIRE(pthread_timedjoin_np(t, &r, &until) == 0, "%s did not return", what);
    return r;
}

static void step_poison(void) {
    static struct locker a, b;
    pthread_t ta, tb;
    uint32_t c0 = count_now();
    a.name = "nl_lock_hold";
    b.name = "nl_lock_wait";
    REQUIRE(pthread_create(&ta, NULL, locker_run, &a) == 0, "pthread_create");
    REQUIRE(pthread_create(&tb, NULL, locker_run, &b) == 0, "pthread_create");
    for (int i = 0; i < 5000 && !b.started; i++)
        sleep_ms(1);
    REQUIRE(b.started, "nl_held never became true");
    sleep_ms(100);
    CHECK(!a.done && !b.done, "a locked call returned before nl_go");
    double t0 = now_s();
    ((raw0)sym("nl_go"))();
    join_within(ta, 10, "nl_lock_hold");
    join_within(tb, 10, "nl_lock_wait (blocked on a poisoned mutex)");
    CHECK(a.ret == 0 && a.hook_ok && a.got.kind == KIND_BOUNDS, "nl_lock_hold: ret %u kind %u", a.ret, a.got.kind);
    CHECK(b.ret == 0 && b.hook_ok && b.got.kind == KIND_POISONED, "nl_lock_wait: ret %u kind %u (%s)", b.ret, b.got.kind, b.msg);
    CHECK(strstr(b.msg, "Poisoned") != NULL, "message does not say Poisoned: %s", b.msg);
    CHECK(b.done_at - t0 < 1.0, "the blocked thread took %.1f s", b.done_at - t0);
    CHECK(fn_u32("nl_other", 0) == 2, "nl_other after a poisoned mutex");
    CHECK(count_now() == c0 + 2, "stave_panic_count: %u, want %u", count_now(), c0 + 2);
}

static void storm_calls(void) {
    struct sigevent ev;
    struct itimerspec on = {{0, 100000}, {0, 100000}}, off = {{0, 0}, {0, 0}};
    timer_t timer;
    memset(&ev, 0, sizeof ev);
    ev.sigev_notify = SIGEV_THREAD_ID;
    ev.sigev_signo = SIGRTMIN;
    ev._sigev_un._tid = gettid();
    REQUIRE(timer_create(CLOCK_MONOTONIC, &ev, &timer) == 0, "timer_create: %s", strerror(errno));
    const char *names[] = {"nl_deep", "nl_fnrec"};
    for (int i = 0; i < 2; i++) {
        raw1 f = (raw1)sym(names[i]);
        for (int k = 0; k < 10; k++) {
            int n = rec.calls;
            timer_settime(timer, 0, &on, NULL);
            uint64_t r = f(G | 100000000u);
            timer_settime(timer, 0, &off, NULL);
            CHECK(r == 0, "%s(1e8) returned %lu", names[i], (unsigned long)r);
            check_hook(n, KIND_STACK, names[i], "StackOverflow");
            timer_settime(timer, 0, &on, NULL);
            r = f(G | 1000);
            timer_settime(timer, 0, &off, NULL);
            CHECK(r == deep_want(1000), "%s(1000) after an overflow returned %lu", names[i], (unsigned long)r);
            if (fails)
                break;
        }
    }
    timer_delete(timer);
}

static void *storm_worker(void *arg) {
    (void)arg;
    thread_setup();
    int before = fails;
    storm_calls();
    thread_done();
    return (void *)(uintptr_t)(fails == before);
}

static void step_deep(void) {
    storm_calls();
    with_stack(64, storm_worker, NULL, "stack overflow under signals");
}

static int exit_of(pid_t p) {
    int st = 0;
    while (waitpid(p, &st, 0) < 0 && errno == EINTR) {
    }
    return st;
}

static void restore_default(int sig) {
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = SIG_DFL;
    sigaction(sig, &sa, NULL);
}

#define DIE_PLAIN 0
#define DIE_BLOCKED 1
#define DIE_CAUGHT 2

static void returns(int s) {
    (void)s;
}

static void expect_abort(int hooked, int how) {
    int err[2], hk[2];
    REQUIRE(pipe(err) == 0 && pipe(hk) == 0, "pipe");
    pid_t p = fork();
    REQUIRE(p >= 0, "fork");
    if (p == 0) {
        restore_default(SIGABRT);
        if (how == DIE_BLOCKED) {
            sigset_t all;
            sigfillset(&all);
            sigprocmask(SIG_BLOCK, &all, NULL);
        } else if (how == DIE_CAUGHT) {
            signal(SIGABRT, returns);
        }
        dup2(err[1], 2);
        close(err[0]);
        close(hk[0]);
        hook_pipe = hk[1];
        ((raw1)sym("nl_panic"))(G | 9);
        _exit(0);
    }
    close(err[1]);
    close(hk[1]);
    char text[8192], calls[16];
    size_t len = 0;
    ssize_t n;
    while (len < sizeof text - 1 && (n = read(err[0], text + len, sizeof text - 1 - len)) > 0)
        len += (size_t)n;
    text[len] = 0;
    ssize_t nc = 0;
    while (nc < (ssize_t)sizeof calls && (n = read(hk[0], calls + nc, sizeof calls - (size_t)nc)) > 0)
        nc += n;
    int st = exit_of(p);
    close(err[0]);
    close(hk[0]);
    CHECK(WIFSIGNALED(st) && WTERMSIG(st) == SIGABRT, "a failed call must end in SIGABRT (case %d), status %#x", how, st);
    CHECK(nc == (hooked ? 1 : 0), "panic hook ran %zd times before the abort", nc);
    CHECK(strstr(text, "panic: ") && strstr(text, "nl_panic"), "no report on fd 2: \"%s\"", text);
}

#define MAX_BLOCKS 65536

static struct block {
    char *p;
    size_t size, mapped;
} blocks[MAX_BLOCKS];
static int nblocks, live_blocks, nmaps, fail_alloc, bad_hook_calls;
static size_t map_size;
static pthread_mutex_t block_lock = PTHREAD_MUTEX_INITIALIZER;

#define HOOK_CHECK(c, what) do { if (!(c)) { __atomic_add_fetch(&bad_hook_calls, 1, __ATOMIC_SEQ_CST); say("FAIL hook: %s\n", what); } } while (0)

static void *count_alloc(void *ctx, size_t size, size_t align) {
    HOOK_CHECK(((uintptr_t)__builtin_frame_address(0) & 15) == 0, "alloc: misaligned stack");
    HOOK_CHECK(ctx == &hook_ctx, "alloc: wrong ctx");
    HOOK_CHECK(align && !(align & (align - 1)) && align <= 4096, "alloc: bad align");
    if (__atomic_load_n(&fail_alloc, __ATOMIC_SEQ_CST))
        return NULL;
    size_t mapped = (size + 4095) & ~(size_t)4095;
    if (!mapped)
        mapped = 4096;
    void *p = mmap(NULL, mapped, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED)
        return NULL;
    pthread_mutex_lock(&block_lock);
    HOOK_CHECK(!map_size || size != map_size, "alloc asked for a context-sized block");
    int i = 0;
    while (i < nblocks && blocks[i].p)
        i++;
    if (i == MAX_BLOCKS) {
        say("FAIL: too many live blocks\n");
        _exit(1);
    }
    if (i == nblocks)
        nblocks++;
    blocks[i].p = p;
    blocks[i].size = size;
    blocks[i].mapped = mapped;
    live_blocks++;
    pthread_mutex_unlock(&block_lock);
    return p;
}

static void count_free(void *ctx, void *p, size_t size, size_t align) {
    HOOK_CHECK(((uintptr_t)__builtin_frame_address(0) & 15) == 0, "free: misaligned stack");
    HOOK_CHECK(ctx == &hook_ctx, "free: wrong ctx");
    HOOK_CHECK(align && !(align & (align - 1)), "free: bad align");
    pthread_mutex_lock(&block_lock);
    int i = 0;
    while (i < nblocks && blocks[i].p != p)
        i++;
    HOOK_CHECK(i < nblocks && blocks[i].size == size, "free of a block alloc did not return, or with another size");
    if (i < nblocks) {
        munmap(blocks[i].p, blocks[i].mapped);
        blocks[i].p = NULL;
        live_blocks--;
    }
    pthread_mutex_unlock(&block_lock);
}

static void *count_map(void *ctx, size_t size, size_t align) {
    HOOK_CHECK(((uintptr_t)__builtin_frame_address(0) & 15) == 0, "map: misaligned stack");
    HOOK_CHECK(ctx == &hook_ctx, "map: wrong ctx");
    HOOK_CHECK(size == align && size && !(size & (size - 1)), "map: size and align must be one power of two");
    char *p = mmap(NULL, 2 * size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED)
        return NULL;
    char *q = (char *)(((uintptr_t)p + size - 1) & ~(uintptr_t)(size - 1));
    if (q != p)
        munmap(p, (size_t)(q - p));
    munmap(q + size, (size_t)(p + size - q));
    pthread_mutex_lock(&block_lock);
    map_size = size;
    nmaps++;
    for (int i = 0; i < nblocks; i++)
        HOOK_CHECK(!blocks[i].p || blocks[i].size != size, "alloc was asked for a context-sized block");
    pthread_mutex_unlock(&block_lock);
    return q;
}

static void *hooked_worker(void *arg) {
    uintptr_t id = (uintptr_t)arg;
    uint64_t ok = 1;
    thread_setup();
    for (uint32_t i = 0; i < 50; i++) {
        uint32_t n = (uint32_t)(i % 37 + id);
        ok &= fn_u64("nl_work", n) == work_want(n);
    }
    ok &= rec.calls == 0;
    thread_done();
    return (void *)ok;
}

static void hooked_threads(const char *what) {
    pthread_t t[4];
    for (uintptr_t i = 0; i < 4; i++)
        REQUIRE(pthread_create(&t[i], NULL, hooked_worker, (void *)(i + 1)) == 0, "pthread_create");
    for (int i = 0; i < 4; i++)
        CHECK(join_within(t[i], 30, what) == (void *)1, "%s: wrong result on thread %d", what, i);
    CHECK(fn_u64("nl_work", 64) == work_want(64), "%s", what);
}

static void step_hooked(void) {
    pid_t p = fork();
    REQUIRE(p >= 0, "fork");
    if (p == 0) {
        restore_default(SIGILL);
        ((raw1)sym("nl_work"))(G | 4);
        _exit(0);
    }
    int st = exit_of(p);
    CHECK(WIFSIGNALED(st) && WTERMSIG(st) == SIGILL, "without hooks the first export must die by SIGILL, status %#x", st);

    stave_hooks h = panic_only();
    h.alloc = count_alloc;
    h.free = count_free;
    h.map = count_map;
    set_hooks_fn set = (set_hooks_fn)sym("stave_set_hooks");
    check_bad_hooks(set, &h);
    stave_hooks partial = panic_only();
    CHECK((uint32_t)set(&partial) == 3, "hooks mode accepted no alloc, free and map");
    REQUIRE((uint32_t)set(&h) == 0, "stave_set_hooks failed");
    CHECK((uint32_t)set(&h) == 1, "a second stave_set_hooks must return 1");

    int n = rec.calls;
    CHECK(fn_u64("nl_work", 1000) == work_want(1000) && rec.calls == n, "nl_work through the hooks");
    hooked_threads("nl_work on threads through the hooks");
    CHECK(nmaps > 0, "map was never called");
    CHECK(nblocks > 0, "alloc was never called");
    CHECK(live_blocks == 0, "%d blocks still live after successful calls", live_blocks);

    static char *before[MAX_BLOCKS];
    for (int i = 0; i < nblocks; i++)
        before[i] = blocks[i].p;
    int seen = nblocks;
    n = rec.calls;
    CHECK(fn_u32("nl_panic", 9) == 0, "nl_panic(9)");
    check_hook(n, KIND_BOUNDS, "nl_panic", "nl_panic");
    int sealed = 0;
    for (int i = 0; i < nblocks; i++) {
        if (!blocks[i].p || (i < seen && blocks[i].p == before[i]))
            continue;
        REQUIRE(mprotect(blocks[i].p, blocks[i].mapped, PROT_NONE) == 0, "mprotect");
        sealed++;
    }
    CHECK(sealed > 0, "the failed call left no block to seal");
    hooked_threads("calls on other threads after sealing the failed call's blocks");

    __atomic_store_n(&fail_alloc, 1, __ATOMIC_SEQ_CST);
    n = rec.calls;
    CHECK(fn_u64("nl_work", 100) == 0, "nl_work with a failing alloc");
    check_hook(n, KIND_OOM, "nl_work with a failing alloc", "OutOfMemory");
    __atomic_store_n(&fail_alloc, 0, __ATOMIC_SEQ_CST);
    CHECK(fn_u64("nl_work", 100) == work_want(100), "a call after OutOfMemory");
    CHECK(bad_hook_calls == 0, "%d bad hook calls", bad_hook_calls);
}

int main(int argc, char **argv) {
    static struct state before;
    stack_t ss;
    if (argc != 3) {
        say("usage: driver LIB.so all|hooked|abort|nohook|nocpu\n");
        return 2;
    }
    const char *mode = argv[2];
    thread_setup();
    install_handlers();
    capture_output();
    memset(&ss, 0, sizeof ss);
    ss.ss_flags = SS_DISABLE;
    sigaltstack(&ss, NULL);
    take_state(&before);
    load(argv[1]);
    if (strcmp(mode, "all") == 0) {
        set_panic_hook();
        step_abi();
        step_values();
        if (!fails)
            step_threads();
        if (!fails)
            step_panic();
        if (!fails)
            step_text();
        if (!fails)
            step_query_in_handler();
        if (!fails)
            step_poison();
        if (!fails)
            step_deep();
    } else if (strcmp(mode, "hooked") == 0) {
        step_hooked();
        step_values();
    } else if (strcmp(mode, "abort") == 0) {
        set_panic_hook();
        for (int how = DIE_PLAIN; how <= DIE_CAUGHT; how++)
            expect_abort(1, how);
    } else if (strcmp(mode, "nohook") == 0) {
        expect_abort(0, DIE_PLAIN);
    } else if (strcmp(mode, "nocpu") == 0) {
        set_panic_hook();
        int n = rec.calls;
        CHECK((fn_u64("nl_is_odd", 3) & 0xff) == 0, "a -v3 library ran on a CPU without AVX2");
        check_hook(n, KIND_CPU, "first call of a -v3 library", "UnsupportedCpu");
    } else {
        say("driver: unknown mode %s\n", mode);
        return 2;
    }
    check_state(&before);
    check_output();
    say("driver %s %s: %s\n", mode, argv[1], fails ? "FAILED" : "ok");
    return fails != 0;
}
