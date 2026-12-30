#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>
#include "truth_run.h"

void __ubsan_get_current_report_data(const char **kind, const char **msg, const char **file, unsigned *line, unsigned *col, char **addr);
int __asan_get_report_access_type(void);
void *__asan_get_report_pc(void);
void *__asan_get_report_address(void);
size_t __asan_get_report_access_size(void);
const char *__asan_get_report_description(void);
void __asan_set_error_report_callback(void (*)(const char *));
void __asan_poison_memory_region(void const volatile *, size_t);

static int now_f, now_i;
static void out(const char *s) { size_t n = strlen(s); while (n) { long r = write(1, s, n); if (r <= 0) break; s += r; n -= r; } }
static void seen(u64 at, int first) { (void)at; (void)first; }
static void tell(const char *what) { str(what); ch('\t'); str(funs[now_f].name); ch('\t'); num(now_i); }

void __ubsan_on_report(void) {
  const char *kind, *msg, *file; unsigned line, col; char *addr;
  __ubsan_get_current_report_data(&kind, &msg, &file, &line, &col, &addr);
  static u64 old[64]; static int n;
  u64 key = (u64)now_f << 40 ^ (u64)now_i << 32 ^ line << 8 ^ col ^ (u64)kind << 20;
  for (int i = 0; i < n; i++) if (old[i] == key) return;
  if (n < 64) old[n++] = key;
  tell("U"); ch('\t'); str(kind); ch('\t'); num(line); ch('\t'); num(col); ch('\t');
  for (const char *c = msg; *c; c++) ch(*c == '\t' || *c == '\n' ? ' ' : *c);
  flush();
}

static void on_error(const char *text) {
  u64 a = (u64)__asan_get_report_address(); i64 off = 0; u64 size = 0;
  for (int i = 0; i < nregions && a; i++) if (a + 512 >= regions[i].at && a < regions[i].at + regions[i].len + 512) { off = a - regions[i].at; size = regions[i].len; break; }
  tell("A"); ch('\t'); str(__asan_get_report_description()); ch('\t'); hex((u64)__asan_get_report_pc()); ch('\t'); num(__asan_get_report_access_type() ? 2 : 1); ch('\t'); num(__asan_get_report_access_size()); ch('\t'); num(off); ch('\t'); num(size); ch('\t');
  while (*text) {
    const char *e = text; while (*e && *e != '\n') e++;
    static char l[600]; u64 n = e - text < 590 ? e - text : 590; memcpy(l, text, n); l[n] = 0;
    if (strstr(l, "<== Memory access") || strstr(l, "global variable")) { for (char *c = l; *c; c++) ch(*c == '\t' ? ' ' : *c); str(" / "); }
    text = *e ? e + 1 : e;
  }
  flush();
  _exit(40);
}

static u64 grab(u64 len, int heap, int arg, const struct ty *t) {
  u64 at;
  if (nregions >= MAXREG) return 0;
  if (len > 1ul << 22) {
    if (len > 1ul << 38) len = 1ul << 38;
    void *p = mmap(0, (len + 0x30fff) & ~0xffful, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (p == MAP_FAILED) return 0;
    at = (u64)p + 0x10000;
  } else at = len ? (u64)malloc(len) : heap ? (u64)malloc(0) : (u64)malloc(16) + 16;
  regions[nregions++] = (struct region){at, len, 1, heap, arg, 0, t};
  return at;
}

static struct region *live(void *p) { for (int i = 0; i < nregions; i++) if (regions[i].at == (u64)p && regions[i].live) return &regions[i]; return 0; }
static u64 fresh(u64 n) {
  int k = nalloc++;
  if (null_plan >> (k & 63) & 1 || n > 1ul << 22 || nregions >= MAXREG) return 0;
  u64 p = (u64)malloc(n);
  memset((void *)p, PAINT, n);
  regions[nregions++] = (struct region){p, n, 1, 1, -1, 1, 0};
  return p;
}
void *t_malloc(u64 n) { return (void *)fresh(n); }
void *t_calloc(u64 a, u64 b) { u64 n; if (__builtin_mul_overflow(a, b, &n)) return 0; u64 p = fresh(n); if (p) memset((void *)p, 0, n); return (void *)p; }
void t_free(void *p) { struct region *r = live(p); if (r) r->live = 0; free(p); }
void *t_realloc(void *p, u64 n) {
  if (!p) return (void *)fresh(n);
  struct region *r = live(p);
  if (!r) { free(p); return 0; }
  u64 q = fresh(n);
  if (!q) return 0;
  memcpy((void *)q, p, r->len < n ? r->len : n);
  r->live = 0; free(p);
  return (void *)q;
}
static void done(void) { tell("H"); ch('\t'); num(ENDED); ch('\t'); hex(digest(1)); flush(); _exit(41); }
void t_abort(void) { done(); }
void t_exit(int c) { (void)c; done(); }
void t__exit(int c) { (void)c; done(); }
void t_ext_fail(void) { done(); }
void t___assert_fail(void) { done(); }
u64 t_any(void) { return any(); }
u32 t_ext_get(u32 x) { (void)x; return any(); }
void t_ext_put(u32 x) { (void)x; }
i64 t_ext_read(u8 *p, u64 n) {
  if (n) { *(volatile u8 *)p; *(volatile u8 *)(p + n - 1); }
  if (rnd() % 8 == 0) return -1;
  u64 k = n ? rnd() % (n + 1) : 0; if (k > 4096) k = 4096; if (rnd() % 3 == 0 && n <= 4096) k = n;
  for (u64 i = 0; i < k; i++) p[i] = rnd();
  return k;
}
u32 t_ext_sum(const u8 *p, u64 n) { u32 h = 0; for (u64 i = 0; i < n && i < 65536; i++) h = h * 31 + p[i]; return h; }
void t_ext_log(const char *f, ...) { volatile u64 n = strlen(f); (void)n; }
int t_printf(const char *f, ...) { return strlen(f); }
int t_puts(const char *f) { return strlen(f); }
int t_putchar(int c) { return c; }
static u64 word(void *v) { return __builtin_va_arg(*(__builtin_va_list *)v, u64); }
int t_snprintf(char *b, u64 n, const char *f, ...) {
  __builtin_va_list v; __builtin_va_start(v, f);
  static char tmp[8192];
  u64 k = text_out(tmp, sizeof tmp, f, v, word, &v);
  __builtin_va_end(v);
  if (n) { u64 m = k < n - 1 ? k : n - 1; if (m > 8191) m = 8191; for (u64 i = 0; i < m; i++) b[i] = tmp[i]; b[m] = 0; }
  return k;
}
void truth_touch(u64 at, u64 n, int dir) { for (u64 i = 0; i < n; i++) { volatile u8 *p = (volatile u8 *)at + i; u8 x = *p; if (dir & 2) *p = x ^ (u8)i; } }
int truth_holds(u64 a, u64 n, int heap) { (void)a; (void)n; (void)heap; return 1; }
void truth_broken(int arg, int why) { (void)arg; (void)why; }
static u64 callback_at(void) { return (u64)t_ext_get; }

u64 call_x86(void *fn, u64 *x, double *d, u64 *st, u64 ns, double *fd);
__asm__(".text\n.globl call_x86\ncall_x86:\npush %rbp\nmov %rsp,%rbp\npush %rbx\npush %r12\npush %r13\npush %r14\n"
"mov %rdi,%r11\nmov %rsi,%rbx\nmov %rdx,%r12\nmov %r9,%r13\n"
"mov %r8,%rax\nadd $1,%rax\nand $-2,%rax\nshl $3,%rax\nsub %rax,%rsp\nxor %eax,%eax\n"
"1: cmp %r8,%rax\njae 2f\nmov (%rcx,%rax,8),%r10\nmov %r10,(%rsp,%rax,8)\ninc %rax\njmp 1b\n2:\n"
"movsd (%r12),%xmm0\nmovsd 8(%r12),%xmm1\nmovsd 16(%r12),%xmm2\nmovsd 24(%r12),%xmm3\nmovsd 32(%r12),%xmm4\nmovsd 40(%r12),%xmm5\nmovsd 48(%r12),%xmm6\nmovsd 56(%r12),%xmm7\n"
"mov (%rbx),%rdi\nmov 8(%rbx),%rsi\nmov 16(%rbx),%rdx\nmov 24(%rbx),%rcx\nmov 32(%rbx),%r8\nmov 40(%rbx),%r9\nmov $8,%eax\ncall *%r11\n"
"movsd %xmm0,(%r13)\nlea -32(%rbp),%rsp\npop %r14\npop %r13\npop %r12\npop %rbx\npop %rbp\nret\n");

static void late(int s) { (void)s; nline = 0; tell("L"); flush(); _exit(42); }
static void crash(int s) { nline = 0; tell("C"); ch('\t'); num(s); flush(); _exit(43); }

static void one(const struct fun *f) {
  static u64 x[8], st[48]; static double d[8], fd; int ng = 0, nd = 0, ns = 0;
  inputs(f, now_i);
  for (int i = 0; i < f->nargs; i++) {
    const struct ty *t = f->args[i];
    if (t->kind == VAR) { for (int k = 0; k < nextra; k++) { if (ng < 6) x[ng++] = extra_[k]; else st[ns++] = extra_[k]; } continue; }
    u64 v = args_[i];
    if (t->kind == INT && t->size < 4 && t->sgn) v = (u32)sext(v, t->size);
    if (t->kind == FLT) { if (nd < 8) memcpy(&d[nd++], &v, 8); else st[ns++] = v; }
    else if (ng < 6) x[ng++] = v; else st[ns++] = v;
  }
  u64 r = call_x86(f->at, x, d, st, ns, &fd), v; memcpy(&v, &fd, 8);
  tell("H"); ch('\t'); num(OK); ch('\t'); hex(digest(result(f->ret, r, v))); flush();
}

int main(int argc, char **argv) {
  __asan_set_error_report_callback(on_error);
  int each = argc > 1 && !strcmp(argv[1], "each"), bare = argc > 1 && !strcmp(argv[1], "show");
  for (now_f = 0; now_f < nfuns; now_f++) {
    int at = 0, bad = 0, slow = 0;
    if (bare) { for (now_i = 0; now_i < NIN - 2; now_i++) { inputs(&funs[now_f], now_i); if (nregions < 40) show(&funs[now_f], now_i); } continue; }
    while (at < NIN && slow < 3 && bad < 40) {
      int fd[2], st; if (pipe(fd)) return 1;
      pid_t p = fork();
      if (!p) {
        close(fd[0]);
        static char alt[65536]; stack_t ss = {alt, 0, sizeof alt}; sigaltstack(&ss, 0);
        struct sigaction sa; memset(&sa, 0, sizeof sa); sa.sa_handler = crash; sa.sa_flags = SA_ONSTACK;
        sigaction(SIGFPE, &sa, 0); sigaction(SIGILL, &sa, 0); sigaction(SIGTRAP, &sa, 0);
        sa.sa_handler = late; sigaction(SIGVTALRM, &sa, 0);
        for (now_i = at; now_i < NIN && (!each || now_i == at); now_i++) {
          struct itimerval it = {{0, 0}, {0, now_i >= NIN - 2 ? 80000 : 160000}}; setitimer(ITIMER_VIRTUAL, &it, 0);
          if (write(fd[1], &now_i, 4) != 4) _exit(1);
          one(&funs[now_f]);
        }
        _exit(0);
      }
      close(fd[1]);
      int k; while (read(fd[0], &k, 4) == 4) at = k;
      close(fd[0]);
      waitpid(p, &st, 0);
      if (WIFEXITED(st) && WEXITSTATUS(st) == 0) { if (!each) break; at++; continue; }
      if (WIFSIGNALED(st)) { now_i = at; tell("C"); ch('\t'); num(WTERMSIG(st)); flush(); }
      if (WIFEXITED(st) && WEXITSTATUS(st) == 42) slow++;
      if (WIFEXITED(st) && WEXITSTATUS(st) != 42 && WEXITSTATUS(st) != 41) bad++;
      at++;
    }
    for (; at < NIN; at++) { now_i = at; tell("N"); flush(); }
  }
  return 0;
}
