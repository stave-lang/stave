#define _GNU_SOURCE
#include <errno.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <time.h>
#include <unistd.h>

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

extern uint32_t stave_set_hooks(const stave_hooks *);
extern uint64_t stave_panic_count(void);
extern size_t stave_last_panic_copy(uint8_t *, size_t);
extern uint64_t hd_sum(uint32_t), hd_locks(uint32_t), hd_lock(uint32_t), hd_drops(void), hd_append(uint32_t), hd_hold(void);
extern uint32_t hd_once(uint32_t), hd_held(void);
extern void hd_go(void), hd_keep(uintptr_t), hd_make(uintptr_t), hd_keep_in(uintptr_t, uintptr_t);
extern uint64_t hd_give(uintptr_t);
extern uint32_t hd_fail(void), hd_try(void);

extern uint64_t hd_try_pair(uint32_t), hd_pair(uint32_t, uint32_t), hd_free_pair(void), hd_moved(uint32_t), hd_under(uint32_t), hd_second(void), hd_inner(void), hd_tried(uint32_t);
extern uint32_t hd_twice(void), hd_try_low(void), hd_later(uint32_t), hd_outer(uint32_t);

enum { BOUNDS = 0, OOM = 4, POISONED = 10, LOCKS = 17, LISTED = 16, THREADS = 8 };
enum { GOOD, NOTHING, SHIFTED, HIGH };

static __thread char text[4096];
static __thread uint32_t kind;
static __thread int calls;
static int maps, how, waits, late, wakes, bad;

#define CHECK(c, ...) do { if (!(c)) { bad++; printf("held:%d: ", __LINE__); printf(__VA_ARGS__); printf("\n"); } } while (0)

static void *on_alloc(void *ctx, size_t n, size_t align) {
  (void)ctx;
  void *p = NULL;
  return posix_memalign(&p, align < 16 ? 16 : align, n ? n : 1) == 0 ? p : NULL;
}

static void on_free(void *ctx, void *p, size_t n, size_t align) {
  (void)ctx;
  (void)align;
  memset(p, 0x5a, n);
  free(p);
}

static void *on_map(void *ctx, size_t n, size_t align) {
  (void)ctx;
  __atomic_add_fetch(&maps, 1, __ATOMIC_SEQ_CST);
  if (how == NOTHING) return NULL;
  if (how == HIGH) return (void *)((uintptr_t)1 << 47);
  char *p = mmap(NULL, n + align, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) return NULL;
  char *q = (char *)(((uintptr_t)p + align - 1) & ~(uintptr_t)(align - 1));
  return how == SHIFTED ? q + 4096 : q;
}

static void on_panic(void *ctx, const uint8_t *p, size_t n, uint32_t k) {
  (void)ctx;
  calls++;
  kind = k;
  if (n > sizeof text - 1) n = sizeof text - 1;
  memcpy(text, p, n);
  text[n] = 0;
}

static int32_t on_wait(void *ctx, uint32_t *at, uint32_t expected, uint64_t ns) {
  (void)ctx;
  (void)ns;
  __atomic_add_fetch(&waits, 1, __ATOMIC_SEQ_CST);
  struct timespec t = {20, 0};
  long r = syscall(SYS_futex, at, FUTEX_WAIT_PRIVATE, expected, &t, NULL, 0);
  if (r != 0 && errno == ETIMEDOUT) __atomic_add_fetch(&late, 1, __ATOMIC_SEQ_CST);
  return (int32_t)r;
}

static void on_wake(void *ctx, uint32_t *at, uint32_t n) {
  (void)ctx;
  __atomic_add_fetch(&wakes, 1, __ATOMIC_SEQ_CST);
  syscall(SYS_futex, at, FUTEX_WAKE_PRIVATE, n > 0x7fffffff ? 0x7fffffff : n, NULL, NULL, 0);
}

static stave_hooks all(void) {
  stave_hooks h;
  memset(&h, 0, sizeof h);
  h.size = sizeof h;
  h.version = 1;
  h.alloc = on_alloc;
  h.free = on_free;
  h.map = on_map;
  h.panic = on_panic;
  h.wait = on_wait;
  h.wake = on_wake;
  return h;
}

static void reported(const char *what, uint32_t want, const char *part) {
  CHECK(calls == 1, "%s: %d panics reported, want 1", what, calls);
  CHECK(kind == want, "%s: kind %u, want %u: %s", what, kind, want, text);
  CHECK(strstr(text, part) != NULL, "%s: no `%s` in `%s`", what, part, text);
  calls = 0;
}

static void failed(const char *what, uint32_t want, const char *part) {
  reported(what, want, part);
  char copy[4096];
  size_t n = stave_last_panic_copy((uint8_t *)copy, sizeof copy - 1);
  CHECK(n == strlen(text) && memcmp(copy, text, n) == 0, "%s: the kept text is not the reported one", what);
}

static void fine(const char *what, uint64_t got, uint64_t want) {
  CHECK(calls == 0 && got == want, "%s: %llu, want %llu, %d panics", what, (unsigned long long)got, (unsigned long long)want, calls);
  calls = 0;
}

static void *setter(void *arg) {
  (void)arg;
  stave_hooks h = all();
  return (void *)(uintptr_t)stave_set_hooks(&h);
}

static void set_once(void) {
  stave_hooks h = all();
  h.size--;
  CHECK(stave_set_hooks(&h) == 2, "a wrong size");
  h = all();
  h.map = NULL;
  CHECK(stave_set_hooks(&h) == 3, "no map");
  h = all();
  h.wake = NULL;
  CHECK(stave_set_hooks(&h) == 3, "wait without wake");
  CHECK(stave_set_hooks(NULL) == 2, "no hooks");
  pthread_t t[THREADS];
  int won = 0, lost = 0;
  for (int i = 0; i < THREADS; i++) pthread_create(&t[i], NULL, setter, NULL);
  for (int i = 0; i < THREADS; i++) {
    void *r;
    pthread_join(t[i], &r);
    won += r == (void *)0;
    lost += r == (void *)1;
  }
  CHECK(won == 1 && lost == THREADS - 1, "%d threads set the hooks, %d were late", won, lost);
  fine("a sum", hd_sum(1000), 499500);
  h = all();
  CHECK(stave_set_hooks(&h) == 1, "hooks after an export");
}

static void lists(void) {
  fine("all locks", hd_locks(LOCKS), LOCKS * (LOCKS - 1) / 2);
  hd_once(1);
  failed("a once whose fn fails", BOUNDS, "Bounds at src/lib.stv");
  hd_once(0);
  failed("the once after it", POISONED, "Poisoned at src/lib.stv");
  hd_locks(LISTED - 1);
  failed("a call with a full list", BOUNDS, "Bounds at src/lib.stv");
  for (uint32_t k = 0; k < LISTED; k++) {
    hd_lock(k);
    failed("a lock it held", POISONED, "Poisoned at src/lib.stv");
  }
  fine("a lock it did not hold", hd_lock(LISTED), LISTED + 1);
  fine("a sum after it", hd_sum(10), 45);
}

static void dies(void) {
  hd_locks(LOCKS - 1);
  failed("a call that holds more than the list", BOUNDS, "Bounds at src/lib.stv");
  int seen = maps;
  for (int i = 0; i < 3; i++) {
    CHECK(hd_sum(10) == 0, "a dead library ran a call");
    failed("a dead library", POISONED, "Bounds at src/lib.stv");
  }
  CHECK(maps == seen, "a dead library asked for memory");
  CHECK(stave_panic_count() == 4, "%llu panics", (unsigned long long)stave_panic_count());
}

static void drops(void) {
  for (int i = 0; i < 200; i++) {
    hd_drops();
    failed("a drop that fails", BOUNDS, "Bounds at src/lib.stv");
  }
  hd_append(2);
  failed("an append that fails", BOUNDS, "Bounds at src/lib.stv");
  hd_append(9);
  failed("the vector after it", POISONED, "Poisoned at src/lib.stv");
  fine("a sum after them", hd_sum(1000), 499500);
  CHECK(maps == 1, "%d contexts for one call at a time", maps);
}

static void memory(void) {
  for (how = NOTHING; how <= HIGH; how++) {
    CHECK(hd_sum(10) == 0, "a call without a context ran");
    failed("a call without a context", OOM, "OutOfMemory");
  }
  how = GOOD;
  fine("a sum", hd_sum(1000), 499500);
  how = NOTHING;
  fine("a sum in the same context", hd_sum(1000), 499500);
  CHECK(maps == 4, "%d calls of map, want 4", maps);
}

static void *holder(void *arg) {
  (void)arg;
  hd_hold();
  reported("the holder", BOUNDS, "Bounds at src/lib.stv");
  return NULL;
}

static void *waiter(void *arg) {
  (void)arg;
  hd_lock(0);
  reported("the waiter", POISONED, "Poisoned at src/lib.stv");
  return NULL;
}

static void sleeps(void) {
  pthread_t a, b[THREADS];
  pthread_create(&a, NULL, holder, NULL);
  while (hd_held() == 0) sched_yield();
  for (int i = 0; i < THREADS; i++) pthread_create(&b[i], NULL, waiter, NULL);
  while (__atomic_load_n(&waits, __ATOMIC_SEQ_CST) < THREADS) sched_yield();
  hd_go();
  pthread_join(a, NULL);
  for (int i = 0; i < THREADS; i++) pthread_join(b[i], NULL);
  CHECK(late == 0, "%d waits ended by their time", late);
  CHECK(wakes > 0, "nobody was woken");
  CHECK(maps <= THREADS + 2, "%d contexts for %d calls at once", maps, THREADS + 2);
}

static void *failer(void *arg) {
  (void)arg;
  hd_fail();
  reported("a call of another thread", BOUNDS, "Bounds at src/lib.stv");
  return NULL;
}

static void kept(void) {
  static uint64_t guard[8] __attribute__((aligned(64))), mutex[8] __attribute__((aligned(64)));
  hd_keep((uintptr_t)guard);
  fine("a try while the host keeps the lock", hd_try(), 0);
  hd_fail();
  failed("a call that holds nothing", BOUNDS, "Bounds at src/lib.stv");
  fine("the lock given back", hd_give((uintptr_t)guard), 17);
  fine("a try after it", hd_try(), 1);
  hd_keep((uintptr_t)guard);
  pthread_t t;
  pthread_create(&t, NULL, failer, NULL);
  pthread_join(t, NULL);
  fine("a try after a failed call of another thread", hd_try(), 0);
  fine("the lock given back again", hd_give((uintptr_t)guard), 17);
  hd_make((uintptr_t)mutex);
  hd_keep_in((uintptr_t)mutex, (uintptr_t)guard);
  memset(mutex, 0x11, sizeof mutex);
  hd_fail();
  failed("a call after the memory of the mutex is used again", BOUNDS, "Bounds at src/lib.stv");
  for (int i = 0; i < 8; i++) CHECK(mutex[i] == 0x1111111111111111, "word %d of the host was written: %llx", i, (unsigned long long)mutex[i]);
  CHECK(maps <= 2, "%d contexts", maps);
}

static void refused(void) {
  hd_under(1);
  failed("a call that holds a lock", BOUNDS, "Bounds at src/lib.stv");
  for (int i = 0; i < 3; i++) {
    hd_under(0);
    failed("the lock it held", POISONED, "Poisoned at src/lib.stv");
  }
  fine("a lock it did not reach", hd_lock(3), 4);
  hd_second();
  failed("a refused lock under a free one", POISONED, "Poisoned at src/lib.stv");
  hd_lock(1);
  failed("the one that call held", POISONED, "Poisoned at src/lib.stv");
  hd_lock(2);
  failed("the one that refused", POISONED, "Poisoned at src/lib.stv");
  fine("a lock no failed call held", hd_try_low(), 1);
  hd_locks(0);
  failed("a call that holds the lowest", BOUNDS, "Bounds at src/lib.stv");
  for (int i = 0; i < 3; i++) {
    hd_try_low();
    failed("a try of a poisoned lock", POISONED, "Poisoned at src/lib.stv");
  }
  hd_tried(1);
  failed("a call that holds what it tried", BOUNDS, "Bounds at src/lib.stv");
  hd_tried(0);
  failed("a try of it", POISONED, "Poisoned at src/lib.stv");
  hd_outer(1);
  failed("a once whose fn holds a lock and fails", BOUNDS, "Bounds at src/lib.stv");
  for (int i = 0; i < 2; i++) {
    hd_outer(0);
    failed("the once after it", POISONED, "Poisoned at src/lib.stv");
  }
  hd_inner();
  failed("the lock its fn held", POISONED, "Poisoned at src/lib.stv");
  fine("a sum after them", hd_sum(10), 45);
  CHECK(maps == 1, "%d contexts for one call at a time", maps);
}

static void given(void) {
  fine("a try of a lock this call holds", hd_twice(), 1);
  fine("the lock after it", hd_lock(1), 2);
  fine("a guard that ends in a fn", hd_moved(0), 1);
  hd_moved(1);
  failed("a call that fails after its guard ended", BOUNDS, "Bounds at src/lib.stv");
  fine("the lock it gave back", hd_lock(0), 1);
  hd_later(1);
  failed("a call that fails after a once is ready", BOUNDS, "Bounds at src/lib.stv");
  fine("the value of the once", hd_later(0), 8);
  fine("both locks of a pair", hd_free_pair(), 300);
}

static void pairs(uint32_t turned, uint32_t second) {
  hd_pair(turned, second);
  failed("a pair with one guard ended", BOUNDS, "Bounds at src/lib.stv");
  uint32_t kept = turned ^ second ^ 1;
  hd_try_pair(kept);
  failed("the lock whose guard lived", POISONED, "Poisoned at src/lib.stv");
  fine("the lock whose guard ended", hd_try_pair(kept ^ 1), kept ? 100 : 200);
  hd_free_pair();
  failed("a pair with a poisoned lock", POISONED, "Poisoned at src/lib.stv");
}

static void pair0(void) { pairs(0, 0); }
static void pair1(void) { pairs(0, 1); }
static void pair2(void) { pairs(1, 0); }
static void pair3(void) { pairs(1, 1); }

int main(int argc, char **argv) {
  static const struct { const char *name; void (*run)(void); } modes[] = {
      {"set", set_once}, {"lists", lists}, {"dies", dies}, {"drops", drops}, {"memory", memory}, {"sleeps", sleeps}, {"kept", kept},
      {"refused", refused}, {"given", given}, {"pair0", pair0}, {"pair1", pair1}, {"pair2", pair2}, {"pair3", pair3}};
  const char *mode = argc > 1 ? argv[1] : "";
  for (size_t i = 0; i < sizeof modes / sizeof *modes; i++) {
    if (strcmp(mode, modes[i].name) != 0) continue;
    stave_hooks h = all();
    if (modes[i].run != set_once && stave_set_hooks(&h) != 0) return 9;
    modes[i].run();
    printf("held %s: %s\n", mode, bad ? "FAILED" : "ok");
    return bad != 0;
  }
  return 2;
}
