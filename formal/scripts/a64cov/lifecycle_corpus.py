import argparse
import json
import os


GIVEN_ANNOTATIONS = {
    'req_alloc': {'arena_alloc': 'request', 'may_bailout': True},
    'req_reset': {'arena_reset': 'request'},
    'emalloc': {'arena_alloc': 'request', 'may_bailout': True},
    'may_bail': {'may_bailout': True},
    'arena_cache_ok_rshutdown': {'shutdown': True},
    'arena_struct_hop_ok_rshutdown': {'shutdown': True},
    'bailout_companion_bad_shutdown': {'shutdown': True},
    'bailout_companion_ok_shutdown': {'shutdown': True},
    'bailout_free_clear_bad_shutdown': {'shutdown': True},
    'bailout_free_clear_ok_shutdown': {'shutdown': True},
    'bailout_publish_uninit_bad_shutdown': {'shutdown': True},
    'bailout_publish_uninit_ok_shutdown': {'shutdown': True},
    'nullable_rollback_bad_shutdown': {'shutdown': True},
    'nullable_rollback_ok_shutdown': {'shutdown': True},
}


TWINS = [
    {
        'name': 'arena_cache',
        'kind': 'arena_escape',
        'bad_fn': 'arena_cache_bad_store',
        'ok_fn': 'arena_cache_ok_store',
        'bad_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);

static int *g_arena_cache_bad = NULL;

__attribute__((noinline))
void arena_cache_bad_store(void) {
    int *p = (int *)req_alloc(64);
    p[0] = 42;
    g_arena_cache_bad = p;
}

__attribute__((noinline))
int arena_cache_bad_read(void) {
    if (g_arena_cache_bad != NULL) {
        return g_arena_cache_bad[0];
    }
    return 0;
}
""",
        'ok_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);

static int *g_arena_cache_ok = NULL;

__attribute__((noinline))
void arena_cache_ok_store(void) {
    int *p = (int *)req_alloc(64);
    p[0] = 42;
    g_arena_cache_ok = p;
}

__attribute__((noinline))
int arena_cache_ok_read(void) {
    if (g_arena_cache_ok != NULL) {
        return g_arena_cache_ok[0];
    }
    return 0;
}

__attribute__((noinline))
void arena_cache_ok_rshutdown(void) {
    g_arena_cache_ok = NULL;
}
""",
    },
    {
        'name': 'arena_struct_hop',
        'kind': 'arena_escape',
        'bad_fn': 'arena_struct_hop_bad_store',
        'ok_fn': 'arena_struct_hop_ok_store',
        'bad_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);

typedef struct {
    int pad;
    int *cur;
} HopCtxBad;

static HopCtxBad g_hop_ctx_bad_storage = {0, NULL};
HopCtxBad *g_hop_ctx_bad = &g_hop_ctx_bad_storage;

__attribute__((noinline))
void arena_struct_hop_bad_store(void) {
    int *p = (int *)req_alloc(64);
    p[0] = 7;
    g_hop_ctx_bad->cur = p;
}

__attribute__((noinline))
int arena_struct_hop_bad_read(void) {
    HopCtxBad *c = g_hop_ctx_bad;
    if (c != NULL && c->cur != NULL) {
        return c->cur[0];
    }
    return 0;
}
""",
        'ok_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);

typedef struct {
    int pad;
    int *cur;
} HopCtxOk;

static HopCtxOk g_hop_ctx_ok_storage = {0, NULL};
HopCtxOk *g_hop_ctx_ok = &g_hop_ctx_ok_storage;

__attribute__((noinline))
void arena_struct_hop_ok_store(void) {
    int *p = (int *)req_alloc(64);
    p[0] = 7;
    g_hop_ctx_ok->cur = p;
}

__attribute__((noinline))
int arena_struct_hop_ok_read(void) {
    HopCtxOk *c = g_hop_ctx_ok;
    if (c != NULL && c->cur != NULL) {
        return c->cur[0];
    }
    return 0;
}

__attribute__((noinline))
void arena_struct_hop_ok_rshutdown(void) {
    HopCtxOk *c = g_hop_ctx_ok;
    if (c != NULL) {
        c->cur = NULL;
    }
}
""",
    },
    {
        'name': 'arena_bailout_leak',
        'kind': 'bailout_arena_leak',
        'bad_fn': 'arena_bailout_leak_bad_store',
        'ok_fn': 'arena_bailout_leak_ok_store',
        'bad_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);
extern void may_bail(void);

static int *g_cur_bad = NULL;

__attribute__((noinline))
void arena_bailout_leak_bad_store(void) {
    int *old = g_cur_bad;
    int *p = (int *)req_alloc(64);
    p[0] = 9;
    g_cur_bad = p;
    may_bail();
    g_cur_bad = old;
}

__attribute__((noinline))
int arena_bailout_leak_bad_read(void) {
    if (g_cur_bad != NULL) {
        return g_cur_bad[0];
    }
    return 0;
}
""",
        'ok_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);
extern void no_bail(void);

static int *g_cur_ok = NULL;

__attribute__((noinline))
void arena_bailout_leak_ok_store(void) {
    int *old = g_cur_ok;
    int *p = (int *)req_alloc(64);
    p[0] = 9;
    g_cur_ok = p;
    no_bail();
    g_cur_ok = old;
}

__attribute__((noinline))
int arena_bailout_leak_ok_read(void) {
    if (g_cur_ok != NULL) {
        return g_cur_ok[0];
    }
    return 0;
}
""",
    },
    {
        'name': 'bailout_companion',
        'kind': 'bailout_init',
        'bad_fn': 'bailout_companion_bad_init',
        'ok_fn': 'bailout_companion_ok_init',
        'bad_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);
extern void may_bail(void);

typedef struct {
    unsigned long ready;
    int *table;
} CompModBad;

static CompModBad g_comp_bad = {0, NULL};

__attribute__((noinline))
void bailout_companion_bad_init(void) {
    g_comp_bad.ready = 1;
    may_bail();
    g_comp_bad.table = (int *)req_alloc(64);
    g_comp_bad.table[0] = 11;
}

__attribute__((noinline))
int bailout_companion_bad_shutdown(void) {
    if (g_comp_bad.ready != 0) {
        volatile int v = g_comp_bad.table[0];
        g_comp_bad.ready = 0;
        g_comp_bad.table = NULL;
        return v;
    }
    return 0;
}
""",
        'ok_src': """\
#include <stddef.h>

extern void *req_alloc(size_t n);
extern void may_bail(void);

typedef struct {
    unsigned long ready;
    int *table;
} CompModOk;

static CompModOk g_comp_ok = {0, NULL};

__attribute__((noinline))
void bailout_companion_ok_init(void) {
    int *t = (int *)req_alloc(64);
    t[0] = 11;
    may_bail();
    g_comp_ok.table = t;
    g_comp_ok.ready = 1;
}

__attribute__((noinline))
int bailout_companion_ok_shutdown(void) {
    if (g_comp_ok.ready != 0) {
        volatile int v = g_comp_ok.table[0];
        g_comp_ok.ready = 0;
        g_comp_ok.table = NULL;
        return v;
    }
    return 0;
}
""",
    },
    {
        'name': 'bailout_free_clear',
        'kind': 'bailout_init',
        'bad_fn': 'bailout_free_clear_bad_reset',
        'ok_fn': 'bailout_free_clear_ok_reset',
        'bad_src': """\
#include <stddef.h>

extern void *emalloc(size_t n);
extern void efree(void *p);
extern void may_bail(void);

typedef struct {
    void *ptr;
} FreeModBad;

static FreeModBad g_free_bad = {NULL};

__attribute__((noinline))
void bailout_free_clear_bad_init(void) {
    g_free_bad.ptr = emalloc(64);
}

__attribute__((noinline))
void bailout_free_clear_bad_reset(void) {
    if (g_free_bad.ptr != NULL) {
        efree(g_free_bad.ptr);
        may_bail();
        g_free_bad.ptr = NULL;
    }
}

__attribute__((noinline))
void bailout_free_clear_bad_shutdown(void) {
    if (g_free_bad.ptr != NULL) {
        efree(g_free_bad.ptr);
        g_free_bad.ptr = NULL;
    }
}
""",
        'ok_src': """\
#include <stddef.h>

extern void *emalloc(size_t n);
extern void efree(void *p);
extern void may_bail(void);

typedef struct {
    void *ptr;
} FreeModOk;

static FreeModOk g_free_ok = {NULL};

__attribute__((noinline))
void bailout_free_clear_ok_init(void) {
    g_free_ok.ptr = emalloc(64);
}

__attribute__((noinline))
void bailout_free_clear_ok_reset(void) {
    void *p = g_free_ok.ptr;
    if (p != NULL) {
        g_free_ok.ptr = NULL;
        efree(p);
        may_bail();
    }
}

__attribute__((noinline))
void bailout_free_clear_ok_shutdown(void) {
    if (g_free_ok.ptr != NULL) {
        efree(g_free_ok.ptr);
        g_free_ok.ptr = NULL;
    }
}
""",
    },
    {
        'name': 'bailout_publish_uninit',
        'kind': 'bailout_init',
        'bad_fn': 'bailout_publish_uninit_bad_init',
        'ok_fn': 'bailout_publish_uninit_ok_init',
        'bad_src': """\
#include <stddef.h>

extern void *emalloc(size_t n);
extern void may_bail(void);

typedef struct {
    void (*fn)(void);
} PubObjBad;

typedef struct {
    PubObjBad *obj;
} PubModBad;

static PubModBad g_pub_bad = {NULL};

static void pub_cb_bad(void) {
}

__attribute__((noinline))
void bailout_publish_uninit_bad_init(void) {
    PubObjBad *p = (PubObjBad *)emalloc(sizeof(PubObjBad));
    g_pub_bad.obj = p;
    may_bail();
    p->fn = pub_cb_bad;
}

__attribute__((noinline))
void bailout_publish_uninit_bad_shutdown(void) {
    if (g_pub_bad.obj != NULL) {
        g_pub_bad.obj->fn();
        g_pub_bad.obj = NULL;
    }
}
""",
        'ok_src': """\
#include <stddef.h>

extern void *emalloc(size_t n);
extern void may_bail(void);

typedef struct {
    void (*fn)(void);
} PubObjOk;

typedef struct {
    PubObjOk *obj;
} PubModOk;

static PubModOk g_pub_ok = {NULL};

static void pub_cb_ok(void) {
}

__attribute__((noinline))
void bailout_publish_uninit_ok_init(void) {
    PubObjOk *p = (PubObjOk *)emalloc(sizeof(PubObjOk));
    p->fn = pub_cb_ok;
    may_bail();
    g_pub_ok.obj = p;
}

__attribute__((noinline))
void bailout_publish_uninit_ok_shutdown(void) {
    if (g_pub_ok.obj != NULL) {
        g_pub_ok.obj->fn();
        g_pub_ok.obj = NULL;
    }
}
""",
    },
    {
        'name': 'nullable_rollback',
        'kind': 'nullable_alloc_rollback',
        'bad_fn': 'nullable_rollback_bad_init',
        'ok_fn': 'nullable_rollback_ok_init',
        'bad_src': """\
#include <stddef.h>
#include <stdlib.h>

typedef struct {
    unsigned long ready;
    unsigned char *buf;
} NullModBad;

static NullModBad g_null_bad = {0, NULL};

__attribute__((noinline))
int nullable_rollback_bad_init(void) {
    g_null_bad.ready = 1;
    unsigned char *p = (unsigned char *)malloc(64);
    if (p == NULL) {
        return -1;
    }
    p[0] = 5;
    g_null_bad.buf = p;
    return 0;
}

__attribute__((noinline))
int nullable_rollback_bad_shutdown(void) {
    if (g_null_bad.ready != 0) {
        volatile unsigned char v = g_null_bad.buf[0];
        free(g_null_bad.buf);
        g_null_bad.buf = NULL;
        g_null_bad.ready = 0;
        return (int)v;
    }
    return 0;
}
""",
        'ok_src': """\
#include <stddef.h>
#include <stdlib.h>

typedef struct {
    unsigned long ready;
    unsigned char *buf;
} NullModOk;

static NullModOk g_null_ok = {0, NULL};

__attribute__((noinline))
int nullable_rollback_ok_init(void) {
    g_null_ok.ready = 1;
    unsigned char *p = (unsigned char *)malloc(64);
    if (p == NULL) {
        g_null_ok.ready = 0;
        return -1;
    }
    p[0] = 5;
    g_null_ok.buf = p;
    return 0;
}

__attribute__((noinline))
int nullable_rollback_ok_shutdown(void) {
    if (g_null_ok.ready != 0) {
        volatile unsigned char v = g_null_ok.buf[0];
        free(g_null_ok.buf);
        g_null_ok.buf = NULL;
        g_null_ok.ready = 0;
        return (int)v;
    }
    return 0;
}
""",
    },
]


HARNESS_C = """\
/*
 * Ground-truth Linux/QEMU harness for the lifecycle twin corpus.
 * Build with: cc -O2 -Wl,--wrap=malloc harness.c *_bad.c *_ok.c -o harness
 * (Omitting -Wl,--wrap=malloc disables forced NULL returns in nullable_rollback.)
 */
#define _DEFAULT_SOURCE
#define _POSIX_C_SOURCE 200809L
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define ARENA_BYTES 65536
#define MAX_FREED 128

static unsigned char *g_arena = NULL;
static size_t g_arena_off = 0;
static jmp_buf g_bail_env;
static int g_should_bail = 0;
static sigjmp_buf g_fault_env;
static volatile sig_atomic_t g_in_probe = 0;
static void *g_freed[MAX_FREED];
static size_t g_freed_len = 0;
static volatile int g_double_free = 0;
static int g_fail_malloc = 0;

static void segv_handler(int sig) {
    (void)sig;
    if (g_in_probe) {
        siglongjmp(g_fault_env, 1);
    }
    _exit(128 + SIGSEGV);
}

static void install_fault_handler(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = segv_handler;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
}

void req_reset(void) {
    if (g_arena != NULL) {
        mprotect(g_arena, ARENA_BYTES, PROT_NONE);
    }
    g_freed_len = 0;
    g_double_free = 0;
}

static void arena_fresh(void) {
    if (g_arena != NULL) {
        munmap(g_arena, ARENA_BYTES);
    }
    g_arena = (unsigned char *)mmap(
        NULL, ARENA_BYTES, PROT_READ | PROT_WRITE,
        MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (g_arena == MAP_FAILED) {
        perror("mmap");
        exit(2);
    }
    g_arena_off = 0;
    g_freed_len = 0;
    g_double_free = 0;
}

void *req_alloc(size_t n) {
    size_t aligned = (n + 15u) & ~(size_t)15u;
    if (g_arena == NULL || g_arena_off + aligned > ARENA_BYTES) {
        if (g_should_bail) {
            longjmp(g_bail_env, 1);
        }
        return NULL;
    }
    void *p = g_arena + g_arena_off;
    g_arena_off += aligned;
    return p;
}

void *emalloc(size_t n) {
    return req_alloc(n);
}

void efree(void *p) {
    if (p == NULL) {
        return;
    }
    for (size_t i = 0; i < g_freed_len; i++) {
        if (g_freed[i] == p) {
            g_double_free = 1;
            raise(SIGSEGV);
            return;
        }
    }
    if (g_freed_len < MAX_FREED) {
        g_freed[g_freed_len++] = p;
    }
}

void may_bail(void) {
    if (g_should_bail) {
        longjmp(g_bail_env, 1);
    }
}

void no_bail(void) {
}

#ifdef __GNUC__
extern void *__real_malloc(size_t n) __attribute__((weak));
void *__wrap_malloc(size_t n) {
    if (g_fail_malloc) {
        return NULL;
    }
    if (__real_malloc != NULL) {
        return __real_malloc(n);
    }
    return NULL;
}
#endif

extern void arena_cache_bad_store(void);
extern int arena_cache_bad_read(void);
extern void arena_cache_ok_store(void);
extern int arena_cache_ok_read(void);
extern void arena_cache_ok_rshutdown(void);

extern void arena_struct_hop_bad_store(void);
extern int arena_struct_hop_bad_read(void);
extern void arena_struct_hop_ok_store(void);
extern int arena_struct_hop_ok_read(void);
extern void arena_struct_hop_ok_rshutdown(void);

extern void arena_bailout_leak_bad_store(void);
extern int arena_bailout_leak_bad_read(void);
extern void arena_bailout_leak_ok_store(void);
extern int arena_bailout_leak_ok_read(void);

extern void bailout_companion_bad_init(void);
extern int bailout_companion_bad_shutdown(void);
extern void bailout_companion_ok_init(void);
extern int bailout_companion_ok_shutdown(void);

extern void bailout_free_clear_bad_init(void);
extern void bailout_free_clear_bad_reset(void);
extern void bailout_free_clear_bad_shutdown(void);
extern void bailout_free_clear_ok_init(void);
extern void bailout_free_clear_ok_reset(void);
extern void bailout_free_clear_ok_shutdown(void);

extern void bailout_publish_uninit_bad_init(void);
extern void bailout_publish_uninit_bad_shutdown(void);
extern void bailout_publish_uninit_ok_init(void);
extern void bailout_publish_uninit_ok_shutdown(void);

extern int nullable_rollback_bad_init(void);
extern int nullable_rollback_bad_shutdown(void);
extern int nullable_rollback_ok_init(void);
extern int nullable_rollback_ok_shutdown(void);

static int run_probe(void (*fn)(void)) {
    g_in_probe = 1;
    if (sigsetjmp(g_fault_env, 1) != 0) {
        g_in_probe = 0;
        return 1;
    }
    fn();
    g_in_probe = 0;
    return g_double_free ? 1 : 0;
}

static void probe_arena_cache_bad(void) { (void)arena_cache_bad_read(); }
static void probe_arena_cache_ok(void) { (void)arena_cache_ok_read(); }
static void probe_struct_hop_bad(void) { (void)arena_struct_hop_bad_read(); }
static void probe_struct_hop_ok(void) { (void)arena_struct_hop_ok_read(); }
static void probe_bailout_leak_bad(void) { (void)arena_bailout_leak_bad_read(); }
static void probe_bailout_leak_ok(void) { (void)arena_bailout_leak_ok_read(); }
static void probe_companion_bad(void) { (void)bailout_companion_bad_shutdown(); }
static void probe_companion_ok(void) { (void)bailout_companion_ok_shutdown(); }
static void probe_free_clear_bad(void) { bailout_free_clear_bad_shutdown(); }
static void probe_free_clear_ok(void) { bailout_free_clear_ok_shutdown(); }
static void probe_publish_bad(void) { bailout_publish_uninit_bad_shutdown(); }
static void probe_publish_ok(void) { bailout_publish_uninit_ok_shutdown(); }
static void probe_nullable_bad(void) { (void)nullable_rollback_bad_shutdown(); }
static void probe_nullable_ok(void) { (void)nullable_rollback_ok_shutdown(); }

static int report(const char *name, int bad_fault, int ok_fault) {
    int pass = (bad_fault == 1 && ok_fault == 0);
    printf("%s: bad=%s ok=%s %s\\n",
           name, bad_fault ? "FAULT" : "CLEAN", ok_fault ? "FAULT" : "CLEAN",
           pass ? "PASS" : "FAIL");
    return pass ? 0 : 1;
}

int main(void) {
    int fails = 0;
    install_fault_handler();

    arena_fresh();
    g_should_bail = 0;
    arena_cache_bad_store();
    req_reset();
    int bad1 = run_probe(probe_arena_cache_bad);
    arena_fresh();
    arena_cache_ok_store();
    arena_cache_ok_rshutdown();
    req_reset();
    int ok1 = run_probe(probe_arena_cache_ok);
    fails += report("arena_cache", bad1, ok1);

    arena_fresh();
    g_should_bail = 0;
    arena_struct_hop_bad_store();
    req_reset();
    int bad2 = run_probe(probe_struct_hop_bad);
    arena_fresh();
    arena_struct_hop_ok_store();
    arena_struct_hop_ok_rshutdown();
    req_reset();
    int ok2 = run_probe(probe_struct_hop_ok);
    fails += report("arena_struct_hop", bad2, ok2);

    arena_fresh();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        arena_bailout_leak_bad_store();
    }
    req_reset();
    int bad3 = run_probe(probe_bailout_leak_bad);
    arena_fresh();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        arena_bailout_leak_ok_store();
    }
    req_reset();
    int ok3 = run_probe(probe_bailout_leak_ok);
    fails += report("arena_bailout_leak", bad3, ok3);

    arena_fresh();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        bailout_companion_bad_init();
    }
    int bad4 = run_probe(probe_companion_bad);
    arena_fresh();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        bailout_companion_ok_init();
    }
    int ok4 = run_probe(probe_companion_ok);
    fails += report("bailout_companion", bad4, ok4);

    arena_fresh();
    g_should_bail = 0;
    bailout_free_clear_bad_init();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        bailout_free_clear_bad_reset();
    }
    int bad5 = run_probe(probe_free_clear_bad);
    arena_fresh();
    g_should_bail = 0;
    bailout_free_clear_ok_init();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        bailout_free_clear_ok_reset();
    }
    int ok5 = run_probe(probe_free_clear_ok);
    fails += report("bailout_free_clear", bad5, ok5);

    arena_fresh();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        bailout_publish_uninit_bad_init();
    }
    int bad6 = run_probe(probe_publish_bad);
    arena_fresh();
    g_should_bail = 1;
    if (setjmp(g_bail_env) == 0) {
        bailout_publish_uninit_ok_init();
    }
    int ok6 = run_probe(probe_publish_ok);
    fails += report("bailout_publish_uninit", bad6, ok6);

    arena_fresh();
    g_fail_malloc = 1;
    (void)nullable_rollback_bad_init();
    int bad7 = run_probe(probe_nullable_bad);
    (void)nullable_rollback_ok_init();
    int ok7 = run_probe(probe_nullable_ok);
    g_fail_malloc = 0;
    fails += report("nullable_rollback", bad7, ok7);

    return fails ? 1 : 0;
}
"""


def generate(out_dir):
    """Write all twin C files, given.json, and harness.c into out_dir."""
    os.makedirs(out_dir, exist_ok=True)
    twins = []
    for spec in TWINS:
        name = spec['name']
        bad_path = os.path.join(out_dir, f'{name}_bad.c')
        ok_path = os.path.join(out_dir, f'{name}_ok.c')
        with open(bad_path, 'w') as f:
            f.write(spec['bad_src'])
        with open(ok_path, 'w') as f:
            f.write(spec['ok_src'])
        twins.append({
            'name': name,
            'kind': spec['kind'],
            'bad_path': bad_path,
            'ok_path': ok_path,
            'bad_fn': spec['bad_fn'],
            'ok_fn': spec['ok_fn'],
        })
    given_path = os.path.join(out_dir, 'given.json')
    with open(given_path, 'w') as f:
        json.dump(GIVEN_ANNOTATIONS, f, indent=2, sort_keys=True)
        f.write('\n')
    harness_path = os.path.join(out_dir, 'harness.c')
    with open(harness_path, 'w') as f:
        f.write(HARNESS_C)
    return {
        'twins': twins,
        'given_path': given_path,
        'harness_path': harness_path,
    }


def main():
    p = argparse.ArgumentParser(description='Generate lifecycle twin-pair C corpus and harness.')
    p.add_argument('--out', required=True, help='Output directory for generated files.')
    args = p.parse_args()
    manifest = generate(args.out)
    print(json.dumps(manifest, indent=2))


if __name__ == '__main__':
    main()
