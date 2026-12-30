#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned long u64;
typedef long i64;

#define ARENA 0x4000000000ul
#define ASIZE (48ul << 20)
#define TOP (ARENA + (4ul << 20) - 65536)
#define DEEP (1ul << 20)
#define BUFS (ARENA + (8ul << 20))
#define HEAP (ARENA + (24ul << 20))
#define MAXA 512

struct area { u64 at, size; int heap, live, base; };
struct sym { u64 at, size; int fn; const char *name; };
struct sec { u64 at, size; u64 flags; };

static u8 *A, *sh, *img;
static struct area ar[MAXA];
static int nar;
static struct sym *sy;
static int nsy;
static struct sec sc[64];
static int nsc;
static u64 imlo, imhi, retpc, txlo, txhi, stlo, sthi;
static u8 *text, *keep;
static u64 dlo, dhi;
static pid_t kid;
static struct user_regs_struct r;
static struct user_fpsimd_struct v;
static u64 total, seed, logh, bump, nullmask, mallocs;
static int dirty, seen[64], stop;
static char own[200];
static const char *kinds[] = {"read", "write", "null", "freed", "freed_twice", "unwritten", "div0", "min_div", "shift", "contract", "nullfn", "end", "align",
  "float_int", "const_write", "dangling", "heap_unwritten", "falls", "stack", "format", "brk", "trap", "fault", 0};
enum { READ, WRITE, NUL, FREED, TWICE, UNWR, DIV0, MIND, SHIFT, CONTRACT, NULLFN, END, ALIGN, FLOATI, CONSTW, DANGLE, HUNWR, FALLS, STACK, FORMAT, BRK, TRAP, FAULT };

static void setd(int i, u64 lo, u64 hi) {
  memcpy(&v.vregs[i], &lo, 8);
  memcpy((u8 *)&v.vregs[i] + 8, &hi, 8);
}

static u64 rnd(void) {
  seed = seed * 6364136223846793005ul + 1442695040888963407ul;
  return seed ^ seed >> 29;
}

static void die(const char *s) {
  fprintf(stderr, "ub_run: %s: %s\n", s, strerror(errno));
  if (kid > 0) kill(kid, SIGKILL);
  exit(2);
}

static void getr(void) {
  struct iovec io = {&r, sizeof r};
  if (ptrace(PTRACE_GETREGSET, kid, NT_PRSTATUS, &io)) die("getregs");
}

static void setr(void) {
  struct iovec io = {&r, sizeof r};
  if (ptrace(PTRACE_SETREGSET, kid, NT_PRSTATUS, &io)) die("setregs");
}

static void getv(void) {
  struct iovec io = {&v, sizeof v};
  if (ptrace(PTRACE_GETREGSET, kid, NT_PRFPREG, &io)) die("getfp");
}

static void setv(void) {
  struct iovec io = {&v, sizeof v};
  if (ptrace(PTRACE_SETREGSET, kid, NT_PRFPREG, &io)) die("setfp");
}

static struct sym *find(u64 a, int fn) {
  for (int i = 0; i < nsy; i++)
    if (sy[i].fn == fn && a >= sy[i].at && a < sy[i].at + sy[i].size) return &sy[i];
  return 0;
}

static struct sym *codeof(u64 a) {
  static struct sym *last;
  if (last && a >= last->at && a < last->at + last->size) return last;
  struct sym *s = find(a, 1);
  if (s) last = s;
  return s;
}

static void event(int k, u64 pc, const char *fmt, u64 a, u64 b) {
  if (seen[k]) return;
  seen[k] = 1;
  struct sym *s = codeof(pc);
  printf("E %s %lx %s %lx ", kinds[k], pc, s ? s->name : "-", s ? pc - s->at : 0);
  printf(fmt, a, b);
  putchar('\n');
}

static struct sec *secof(u64 a) {
  for (int i = 0; i < nsc; i++)
    if (a >= sc[i].at && a < sc[i].at + sc[i].size) return &sc[i];
  return 0;
}

static int judge(u64 a, u64 n, int wr, u64 sp) {
  if (a < 65536) return NUL;
  if (a >= ARENA && a < BUFS) {
    if (a < TOP - DEEP) return STACK;
    if (a + n > TOP) return wr ? WRITE : READ;
    return a < sp ? DANGLE : -1;
  }
  if (a >= ARENA && a < ARENA + ASIZE) {
    int dead = 0;
    for (int i = 0; i < nar; i++)
      if (a + n > ar[i].at && a < ar[i].at + ar[i].size) {
        if (!ar[i].live) dead = 1;
        else if (a >= ar[i].at && a + n <= ar[i].at + ar[i].size) return -1;
      }
    return dead ? FREED : wr ? WRITE : READ;
  }
  struct sec *s = secof(a);
  if (s) {
    if (wr && !(s->flags & SHF_WRITE)) return CONSTW;
    struct sym *o = find(a, 0), *e = find(a + n - 1, 0);
    if (o != e || (o && strncmp(o->name, own, strlen(own)) && !(strchr(o->name, '.') && !strchr(o->name, '_')))) return wr ? WRITE : READ;
    return -1;
  }
  return wr ? WRITE : READ;
}

static int heaparea(u64 a) {
  for (int i = 0; i < nar; i++)
    if (ar[i].heap && a >= ar[i].at && a < ar[i].at + ar[i].size) return 1;
  return 0;
}

static int hard(int k) { return k == READ || k == WRITE || k == NUL || k == FREED || k == CONSTW || k == DANGLE || k == STACK; }

static void touch(u64 pc, u64 a, u64 n, int wr, u64 elem, u64 sp) {
  int k = judge(a, n, wr, sp);
  if (k >= 0) {
    event(k, pc, wr ? "store of %lu bytes at %lx" : "load of %lu bytes at %lx", n, a);
    if (hard(k)) stop = 1;
    return;
  }
  if (elem && a % elem) event(ALIGN, pc, "%lu bytes at %lx", n, a);
  if (a >= ARENA && a < ARENA + ASIZE) {
    u8 *s = sh + (a - ARENA);
    if (wr) memset(s, 1, n);
    else
      for (u64 i = 0; i < n; i++)
        if (!s[i]) {
          event(heaparea(a) ? HUNWR : UNWR, pc, "load of %lu bytes at %lx", n, a);
          break;
        }
  } else if (wr) dirty = 1;
}

static u64 X(int n) { return n == 31 ? 0 : r.regs[n]; }
static u64 B(int n) { return n == 31 ? r.sp : r.regs[n]; }
static i64 sx(u64 x, int n) { return (i64)(x << (64 - n)) >> (64 - n); }

static void access_(u32 w, u64 pc) {
  if ((w & 0x0a000000) != 0x08000000) return;
  int rn = w >> 5 & 31, rm = w >> 16 & 31, V = w >> 26 & 1, size = w >> 30, opc = w >> 22 & 3;
  u64 base = B(rn);
  if ((w & 0x3b000000) == 0x18000000) return;
  if ((w & 0x3a000000) == 0x28000000) {
    int mode = w >> 23 & 3, scale = V ? 2 + size : 2 + (size >> 1), load = w >> 22 & 1;
    i64 off = sx(w >> 15 & 127, 7) * (1l << scale);
    u64 a = mode == 1 ? base : base + off, sp = r.sp;
    if (rn == 31 && mode == 3 && a < sp) sp = a;
    touch(pc, a, 2ul << scale, !load, 1ul << scale, sp);
    return;
  }
  if ((w & 0x3f000000) == 0x08000000) {
    int pair = (w >> 21 & 1) && !(w >> 23 & 1), load = w >> 22 & 1;
    if ((w >> 21 & 1) && ((w >> 23 & 1) || size < 2)) {
      touch(pc, base, size < 2 && !(w >> 23 & 1) ? 8ul << (size & 1) : 1ul << size, 0, 1ul << size, r.sp);
      if (!stop) touch(pc, base, size < 2 && !(w >> 23 & 1) ? 8ul << (size & 1) : 1ul << size, 1, 1ul << size, r.sp);
      return;
    }
    touch(pc, base, (1ul << size) << pair, !load, 1ul << size, r.sp);
    return;
  }
  if ((w & 0xbf000000) == 0x0c000000 || (w & 0xbf000000) == 0x0d000000) {
    int single = w >> 24 & 1, load = w >> 22 & 1, q = w >> 30 & 1, op = w >> 12 & 15, sz = w >> 10 & 3;
    u64 n, el;
    if (!single) {
      int regs = op == 0 || op == 2 ? 4 : op == 4 || op == 6 ? 3 : op == 7 ? 1 : 2;
      n = (8ul << q) * regs;
      el = 1ul << sz;
    } else {
      int cnt = ((w >> 13 & 1) << 1 | (w >> 21 & 1)) + 1, o = op >> 2;
      el = o == 0 ? 1 : o == 1 ? 2 : o == 2 ? (sz & 1 ? 8 : 4) : 1ul << sz;
      n = el * cnt;
    }
    touch(pc, base, n, !load, el, r.sp);
    return;
  }
  int scale = V && (opc & 2) ? 4 : size, wr = V ? !(opc & 1) : opc == 0;
  if (!V && size == 3 && opc == 2) return;
  u64 n = 1ul << scale, a, sp = r.sp;
  if ((w & 0x3b000000) == 0x39000000) a = base + ((u64)(w >> 10 & 0xfff) << scale);
  else if ((w & 0x3b200000) == 0x38000000) {
    int mode = w >> 10 & 3;
    a = mode == 1 ? base : base + sx(w >> 12 & 0x1ff, 9);
    if (rn == 31 && mode == 3 && a < sp) sp = a;
  } else if ((w & 0x3b200c00) == 0x38200800) {
    int o = w >> 13 & 7;
    u64 i = X(rm);
    i = o == 2 ? (u32)i : o == 6 ? (u64)(i64)(int)i : i;
    a = base + (i << (w >> 12 & 1 ? scale : 0));
  } else if ((w & 0x3b200c00) == 0x38200000) {
    touch(pc, base, n, 0, n, sp);
    if (!stop) touch(pc, base, n, 1, n, sp);
    return;
  } else return;
  touch(pc, a, n, wr, n, sp);
}

static void conv(double x, int sf, int uns, u64 pc) {
  u64 raw;
  memcpy(&raw, &x, 8);
  double lo = uns ? -1.0 : sf ? -9223372036854777856.0 : -2147483649.0;
  double hi = uns ? (sf ? 18446744073709551616.0 : 4294967296.0) : sf ? 9223372036854775808.0 : 2147483648.0;
  if (!(x > lo && x < hi)) event(FLOATI, pc, sf ? "to %lu bits, bits of the number %lx" : "to %lu bits, bits of the number %lx", sf ? 64 : 32, raw);
}

static double lane(int reg, int dbl, int i) {
  u8 *p = (u8 *)&v.vregs[reg];
  if (dbl) { double d; memcpy(&d, p + 8 * i, 8); return d; }
  float f;
  memcpy(&f, p + 4 * i, 4);
  return f;
}

static void arith(u32 w, u64 pc) {
  int rn = w >> 5 & 31, rm = w >> 16 & 31, sf = w >> 31;
  if ((w & 0x7fe0f800) == 0x1ac00800) {
    u64 a = X(rn), b = X(rm);
    if (!sf) { a = (u32)a; b = (u32)b; }
    if (!b) event(DIV0, pc, "%lu by %lu", a, b);
    else if ((w >> 10 & 1) && (sf ? a == 1ul << 63 && b == ~0ul : a == 0x80000000u && b == 0xffffffffu)) event(MIND, pc, "%lx by %lx", a, b);
  } else if ((w & 0x7fe0f000) == 0x1ac02000) {
    u64 b = X(rm);
    if (!sf) b = (u32)b;
    if (b >= (sf ? 64 : 32)) event(SHIFT, pc, "amount %lu, width %lu", b, sf ? 64 : 32);
  } else if ((w & 0x7f3efc00) == 0x1e380000) {
    getv();
    conv(lane(rn, w >> 22 & 3, 0), sf, w >> 16 & 1, pc);
  } else if ((w & 0x7f3e0000) == 0x1e180000) {
    getv();
    conv(ldexp(lane(rn, w >> 22 & 3, 0), 64 - (int)(w >> 10 & 63)), sf, w >> 16 & 1, pc);
  } else if ((w & 0x9fbffc00) == 0x0ea1b800 || (w & 0xdfbffc00) == 0x5ea1b800) {
    int dbl = w >> 22 & 1, n = (w >> 28 & 1) ? 1 : (w >> 30 & 1 ? 16 : 8) / (dbl ? 8 : 4);
    getv();
    for (int i = 0; i < n; i++) conv(lane(rn, dbl, i), dbl, w >> 29 & 1, pc);
  }
}

static int peek(u64 a, void *out, u64 n) {
  if (a >= ARENA && a + n <= ARENA + ASIZE) { memcpy(out, A + (a - ARENA), n); return 1; }
  struct iovec l = {out, n}, m = {(void *)a, n};
  return process_vm_readv(kid, &l, 1, &m, 1, 0) == (ssize_t)n;
}

static void poke(u64 a, const void *in, u64 n) {
  if (a >= ARENA && a + n <= ARENA + ASIZE) { memcpy(A + (a - ARENA), in, n); memset(sh + (a - ARENA), 1, n); return; }
  struct iovec l = {(void *)in, n}, m = {(void *)a, n};
  if (process_vm_writev(kid, &l, 1, &m, 1, 0) != (ssize_t)n) stop = 1;
  dirty = 1;
}

static u64 lib;

static int needs(u64 a, u64 n, int wr) {
  if (!n) return 1;
  int k = n > ASIZE ? (wr ? WRITE : READ) : judge(a, n, wr, r.sp);
  if (k < 0) {
    if (!wr && a >= ARENA && a < ARENA + ASIZE)
      for (u64 i = 0; i < n; i++)
        if (!sh[a - ARENA + i]) { event(heaparea(a) ? HUNWR : UNWR, lib, "call reads %lu bytes at %lx", n, a); break; }
    return 1;
  }
  event(CONTRACT, lib, wr ? "call writes %lu bytes at %lx" : "call reads %lu bytes at %lx", n, a);
  event(k, lib, "call, %lu bytes at %lx", n, a);
  stop = 1;
  return 0;
}

static u64 slen(u64 a, u64 max) {
  for (u64 n = 0; n < max; n++) {
    u8 c;
    if (!needs(a + n, 1, 0) || !peek(a + n, &c, 1)) return ~0ul;
    if (!c) return n;
  }
  return max;
}

static void hash(const void *p, u64 n) {
  for (u64 i = 0; i < n; i++) logh = (logh ^ ((const u8 *)p)[i]) * 1099511628211ul;
}

static u64 newblock(u64 n) {
  if (nullmask >> (mallocs++ & 63) & 1 || n > (1ul << 20) || nar >= MAXA) return 0;
  u64 a = bump;
  bump += (n + 15) / 16 * 16 + 64;
  if (bump > ARENA + ASIZE) return 0;
  ar[nar++] = (struct area){a, n, 1, 1, 0};
  for (u64 i = 0; i < n; i++) A[a - ARENA + i] = (u8)rnd();
  memset(sh + (a - ARENA), 0, n);
  return a;
}

static int endblock(u64 a) {
  if (!a) return 1;
  for (int i = 0; i < nar; i++)
    if (ar[i].heap && ar[i].at == a) {
      if (!ar[i].live) { event(TWICE, lib, "block of %lu bytes at %lx", ar[i].size, a); stop = 1; return 0; }
      ar[i].live = 0;
      return 1;
    }
  event(TWICE, lib, "not the start of a block: %lx%.0lu", a, 0);
  stop = 1;
  return 0;
}

static u64 put(u64 buf, u64 cap, u64 at, const char *s, u64 n) {
  for (u64 i = 0; i < n; i++, at++)
    if (at + 1 < cap) poke(buf + at, s + i, 1);
  hash(s, n);
  return at;
}

static u64 format(u64 buf, u64 cap, u64 f, int next) {
  int fp = 0;
  u64 over = r.sp, at = 0, n = slen(f, 4096);
  if (n == ~0ul) return 0;
  if (cap && !needs(buf, 1, 1)) return 0;
  getv();
  for (u64 i = 0; i < n && !stop; i++) {
    char c, spec[32], out[512];
    peek(f + i, &c, 1);
    if (c != '%') { at = put(buf, cap, at, &c, 1); if (cap && at < cap) needs(buf + at, 1, 1); continue; }
    int k = 0, wide = 0, prec = -1, dot = 0;
    spec[k++] = '%';
    for (;;) {
      peek(f + ++i, &c, 1);
      if (c == '*') {
        u64 a = 0;
        if (next < 8) a = r.regs[next++];
        else { needs(over, 8, 0); peek(over, &a, 8); over += 8; }
        if (dot) prec = (int)a;
        k += snprintf(spec + k, sizeof spec - k, "%d", (int)a % 100);
        continue;
      }
      if (c == '.') { dot = 1; prec = 0; }
      if (dot && c >= '0' && c <= '9') prec = prec * 10 + c - '0';
      if (c == 'l' || c == 'z') wide = 1;
      if (k < 28) spec[k++] = c;
      if (!c || strchr("diuxXocspfFgGeEn%", c)) break;
    }
    spec[k] = 0;
    if (c == '%') { at = put(buf, cap, at, "%", 1); continue; }
    if (!c) break;
    int m = 0;
    if (strchr("fFgGeE", c)) {
      double d = 0;
      if (fp < 8) d = lane(fp++, 1, 0);
      else { needs(over, 8, 0); peek(over, &d, 8); over += 8; }
      m = snprintf(out, sizeof out, spec, d);
    } else {
      u64 a = 0;
      if (next < 8) a = r.regs[next++];
      else { needs(over, 8, 0); peek(over, &a, 8); over += 8; }
      if (stop) break;
      if (c == 's') {
        u64 l = slen(a, prec >= 0 ? (u64)prec : 1ul << 20);
        if (l == ~0ul) { event(FORMAT, lib, "text at %lx%.0lu", a, 0); break; }
        for (u64 q = 0; q < l; q++) { char z; peek(a + q, &z, 1); at = put(buf, cap, at, &z, 1); }
        continue;
      }
      if (c == 'n') { if (needs(a, wide ? 8 : 4, 1)) poke(a, &at, wide ? 8 : 4); continue; }
      m = wide ? snprintf(out, sizeof out, spec, a) : snprintf(out, sizeof out, spec, (u32)a);
    }
    if (m > (int)sizeof out - 1) m = sizeof out - 1;
    if (m < 0) m = 0;
    at = put(buf, cap, at, out, m);
  }
  if (cap && !stop) {
    u64 z = at < cap ? at : cap - 1;
    if (needs(buf, z + 1, 1)) poke(buf + z, "", 1);
  }
  return at;
}

static u8 big[1 << 21];

static void call(const char *n, u64 from) {
  u64 a = r.regs[0], b = r.regs[1], c = r.regs[2], res = rnd();
  int back = 1;
  lib = from;
#define IS(s) (!strcmp(n, s))
  if (IS("memcpy") || IS("memmove")) {
    if (c && IS("memcpy") && a < b + c && b < a + c) { event(CONTRACT, lib, "areas of memcpy overlap: %lx and %lx", a, b); }
    if (needs(b, c, 0) && needs(a, c, 1)) { peek(b, big, c); poke(a, big, c); }
    res = a;
  } else if (IS("memset")) {
    if (needs(a, c, 1)) { memset(big, (int)b, c); poke(a, big, c); }
    res = a;
  } else if (IS("memcmp")) {
    if (needs(a, c, 0) && needs(b, c, 0) && c < sizeof big / 2) { peek(a, big, c); peek(b, big + sizeof big / 2, c); int m = memcmp(big, big + sizeof big / 2, c); res = (u32)(m < 0 ? -1 : m > 0); }
  } else if (IS("strlen")) res = slen(a, ~0ul);
  else if (IS("strcpy") || IS("strcat")) {
    u64 at = IS("strcat") ? slen(a, ~0ul) : 0, m = stop ? 0 : slen(b, ~0ul);
    if (!stop) {
      if (a + at < b + m + 1 && b < a + at + m + 1) event(CONTRACT, lib, "texts overlap: %lx and %lx", a, b);
      if (needs(a + at, m + 1, 1)) { peek(b, big, m + 1); poke(a + at, big, m + 1); }
    }
    res = a;
  } else if (IS("strncpy")) {
    u64 m = slen(b, c);
    if (!stop && needs(a, c, 1)) { memset(big, 0, c); peek(b, big, m); poke(a, big, c); }
    res = a;
  } else if (IS("strcmp")) {
    u64 m = slen(a, ~0ul), k = stop ? 0 : slen(b, ~0ul);
    if (!stop) { peek(a, big, m + 1); peek(b, big + sizeof big / 2, k + 1); int q = strcmp((char *)big, (char *)big + sizeof big / 2); res = (u32)(q < 0 ? -1 : q > 0); }
  } else if (IS("strchr")) {
    u64 m = slen(a, ~0ul);
    res = 0;
    if (!stop) { peek(a, big, m + 1); char *q = strchr((char *)big, (int)b); if (q) res = a + (u64)(q - (char *)big); }
  } else if (IS("malloc")) res = newblock(a);
  else if (IS("calloc")) {
    res = b && a > (1ul << 32) / b ? 0 : newblock(a * b);
    if (res) { memset(big, 0, a * b); poke(res, big, a * b); }
  } else if (IS("realloc")) {
    res = newblock(b);
    if (res && a) {
      u64 m = 0;
      for (int i = 0; i < nar; i++) if (ar[i].at == a && ar[i].heap) m = ar[i].size;
      if (m > b) m = b;
      if (endblock(a)) { memcpy(A + (res - ARENA), A + (a - ARENA), m); memcpy(sh + (res - ARENA), sh + (a - ARENA), m); }
    }
  } else if (IS("free")) { endblock(a); }
  else if (IS("abort") || IS("exit") || IS("ext_fail")) { back = 0; }
  else if (IS("snprintf")) res = format(a, b, c, 3);
  else if (IS("printf")) res = format(0, 0, a, 1);
  else if (IS("ext_get")) { u32 q = (u32)a; hash(&q, 4); u64 h = logh * 0x9e3779b97f4a7c15ul; res = (res & ~0xfffffffful) | (h >> 61 ? (u32)(h >> 32) : (u32)(h >> 40 & 63)); }
  else if (IS("ext_put")) { u32 q = (u32)a; hash(&q, 4); }
  else if (IS("ext_sum")) { if (needs(a, b, 0) && b < sizeof big) { peek(a, big, b); hash(big, b); } u32 q = (u32)(logh >> 32); res = q; }
  else if (IS("ext_read")) {
    i64 m = (i64)(logh * 0x9e3779b97f4a7c15ul >> 33) % (i64)((b > 4096 ? 4096 : b) + 2) - 1;
    if (needs(a, b, 1) && m > 0) { for (i64 i = 0; i < m; i++) big[i] = (u8)(logh >> (i & 31)); poke(a, big, m); }
    hash(&m, 8);
    res = (u64)m;
  } else if (IS("ext_log")) { u64 m = slen(a, 4096); hash(&m, 8); }
  else { printf("E fault %lx %s 0 unknown extern %s\n", from, "-", n); stop = 1; }
  if (!back) { stop = 2; return; }
  if (stop) return;
  getv();
  for (int i = 0; i < 18; i++) r.regs[i] = rnd();
  for (int i = 0; i < 32; i++) if (i < 8 || i > 15) setd(i, rnd(), rnd());
  setv();
  r.regs[0] = res;
  r.pc = r.regs[30];
  r.pstate = (r.pstate & ~0xf0000000ul) | (rnd() & 0xf0000000ul);
  setr();
}

static int load(const char *p) {
  int fd = open(p, O_RDONLY);
  struct stat st;
  if (fd < 0 || fstat(fd, &st)) die(p);
  img = mmap(0, st.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
  Elf64_Ehdr *e = (void *)img;
  Elf64_Phdr *ph = (void *)(img + e->e_phoff);
  Elf64_Shdr *s = (void *)(img + e->e_shoff);
  imlo = ~0ul;
  dlo = ~0ul;
  for (int i = 0; i < e->e_phnum; i++)
    if (ph[i].p_type == PT_LOAD) {
      if (ph[i].p_vaddr < imlo) imlo = ph[i].p_vaddr;
      if (ph[i].p_vaddr + ph[i].p_memsz > imhi) imhi = ph[i].p_vaddr + ph[i].p_memsz;
      if (ph[i].p_flags & PF_X) { text = img + ph[i].p_offset; txlo = ph[i].p_vaddr; txhi = txlo + ph[i].p_filesz; }
      if (ph[i].p_flags & PF_W) { if (ph[i].p_vaddr < dlo) dlo = ph[i].p_vaddr; if (ph[i].p_vaddr + ph[i].p_memsz > dhi) dhi = ph[i].p_vaddr + ph[i].p_memsz; }
    }
  for (int i = 0; i < e->e_shnum; i++) {
    int fixed = !strncmp((char *)img + s[e->e_shstrndx].sh_offset + s[i].sh_name, ".data.rel.ro", 12);
    if (s[i].sh_flags & SHF_ALLOC && nsc < 64) sc[nsc++] = (struct sec){s[i].sh_addr, s[i].sh_size, fixed ? s[i].sh_flags & ~(u64)SHF_WRITE : s[i].sh_flags};
    if (s[i].sh_type != SHT_SYMTAB) continue;
    Elf64_Sym *q = (void *)(img + s[i].sh_offset);
    const char *str = (char *)img + s[s[i].sh_link].sh_offset;
    int n = s[i].sh_size / sizeof *q;
    sy = calloc(n, sizeof *sy);
    for (int k = 0; k < n; k++) {
      int t = ELF64_ST_TYPE(q[k].st_info);
      const char *nm = str + q[k].st_name;
      if (!strcmp(nm, "u_ret")) retpc = q[k].st_value;
      if (!strcmp(nm, "u_stubs")) stlo = q[k].st_value;
      if (!strcmp(nm, "u_stubs_end")) sthi = q[k].st_value;
      if ((t == STT_FUNC || t == STT_OBJECT) && q[k].st_size) sy[nsy++] = (struct sym){q[k].st_value, q[k].st_size, t == STT_FUNC, nm};
    }
  }
  return 0;
}

static void start(const char *p, int fd) {
  kid = fork();
  if (!kid) {
    dup2(fd, 9);
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    execl(p, p, (char *)0);
    _exit(1);
  }
  int st;
  waitpid(kid, &st, 0);
  ptrace(PTRACE_SETOPTIONS, kid, 0, PTRACE_O_EXITKILL);
  ptrace(PTRACE_CONT, kid, 0, 0);
  waitpid(kid, &st, 0);
  if (!WIFSTOPPED(st) || WSTOPSIG(st) != SIGTRAP) die("image did not start");
  if (dhi > dlo) {
    keep = malloc(dhi - dlo);
    struct iovec l = {keep, dhi - dlo}, m = {(void *)dlo, dhi - dlo};
    if (process_vm_readv(kid, &l, 1, &m, 1, 0) < 0) die("data");
  }
}

struct init { u64 regs[8]; u64 d[8]; u8 *mem; int n; struct { u64 at, size; int heap, raw; } a[64]; u64 end; };

static void run(u64 fn, struct init *in, u64 limit, int ret, u64 s0, int wide) {
  seed = s0;
  logh = 14695981039346656037ul;
  nar = 0;
  mallocs = 0;
  stop = 0;
  bump = HEAP;
  if (dirty) {
    struct iovec l = {keep, dhi - dlo}, m = {(void *)dlo, dhi - dlo};
    process_vm_writev(kid, &l, 1, &m, 1, 0);
    dirty = 0;
  }
  static u64 low = TOP - DEEP;
  for (u64 a = low & ~7ul; a < TOP + 65536; a += 8) *(u64 *)(A + (a - ARENA)) = rnd() | 0x0101010101010101ul;
  memset(sh + (low - ARENA), 0, TOP + 65536 - low);
  low = TOP;
  for (u64 a = BUFS; a < BUFS + in->end; a += 8) *(u64 *)(A + (a - ARENA)) = rnd() | 0x0101010101010101ul;
  memset(sh + (BUFS - ARENA), 0, in->end + 8);
  for (int i = 0; i < in->n; i++) {
    ar[nar++] = (struct area){in->a[i].at, in->a[i].size, in->a[i].heap, 1, 0};
    if (in->a[i].raw) continue;
    memcpy(A + (in->a[i].at - ARENA), in->mem + (in->a[i].at - BUFS), in->a[i].size);
    memset(sh + (in->a[i].at - ARENA), 1, in->a[i].size);
  }
  memset(&v, 0, sizeof v);
  for (int i = 0; i < 32; i++) setd(i, rnd(), rnd());
  for (int i = 0; i < 8; i++) if (wide >> (16 + i) & 1) setd(i, in->d[i], rnd());
  setv();
  getr();
  for (int i = 0; i < 30; i++) r.regs[i] = rnd();
  for (int i = 0; i < 8; i++) if (wide >> i & 1) r.regs[i] = wide >> (8 + i) & 1 ? in->regs[i] : (r.regs[i] << 32) | (u32)in->regs[i];
  r.regs[30] = retpc;
  r.sp = TOP;
  r.pc = fn;
  r.pstate &= ~0xf0000000ul;
  setr();
  u64 steps = 0, min = TOP;
  int st;
  for (;;) {
    u64 pc = r.pc;
    if (pc == retpc) break;
    if (pc >= stlo && pc < sthi) {
      struct sym *s = find(pc, 1);
      call(s ? s->name : "?", r.regs[30] - 4);
      if (stop) break;
      if (r.pc != retpc) {
        struct sym *a = codeof(r.pc - 4);
        if (a != codeof(r.pc)) { event(FALLS, r.pc - 4, "returns behind the end%.0lx%.0lx", 0, 0); break; }
      }
      continue;
    }
    if (pc < txlo || pc >= txhi) { event(FAULT, pc, "pc %lx%.0lu", pc, 0); break; }
    u32 w = *(u32 *)(text + (pc - txlo));
    if ((w & 0xffe0001f) == 0xd4200000) { event(BRK, pc, "number %lx%.0lu", w >> 5 & 0xffff, 0); break; }
    if (!(w >> 16)) { event(TRAP, pc, "udf%.0lu%.0lu", 0, 0); break; }
    access_(w, pc);
    if (stop) break;
    arith(w, pc);
    if (++steps > limit) { event(END, pc, "%lu steps%.0lu", steps, 0); break; }
    u64 sp = r.sp;
    if (ptrace(PTRACE_SINGLESTEP, kid, 0, 0)) die("step");
    waitpid(kid, &st, 0);
    if (!WIFSTOPPED(st)) die("gone");
    getr();
    if (WSTOPSIG(st) != SIGTRAP) { event(FAULT, pc, "signal %lu%.0lu", WSTOPSIG(st), 0); break; }
    if (r.sp > sp && r.sp <= TOP && sp >= ARENA) memset(sh + (sp - ARENA), 0, r.sp - sp);
    if (r.sp < min) min = r.sp;
    if (r.sp < low && r.sp >= TOP - DEEP) low = r.sp;
    if (r.sp < TOP - DEEP) { low = TOP - DEEP; event(STACK, pc, "%lu bytes%.0lu", TOP - r.sp, 0); break; }
    u64 to = r.pc;
    if (to == retpc) break;
    int reg = (w & 0xfe000000) == 0xd6000000, back = reg && (w >> 21 & 3) == 2;
    int jump = (w & 0x7c000000) == 0x14000000;
    struct sym *a = codeof(pc), *b = codeof(to);
    if (reg && !back) {
      if (!b || (b != a && to != b->at)) { event(NULLFN, pc, "goes to %lx%.0lu", to, 0); break; }
    } else if (back) {
      if (!b || codeof(to - 4) != b) { event(FALLS, to - 4, "returns behind the end%.0lx%.0lx", 0, 0); break; }
    } else if (!jump && to == pc + 4 && a != b) { event(FALLS, pc, "goes on behind the end%.0lx%.0lx", 0, 0); break; }
  }
  total += steps;
  u64 res = 0;
  int ok = r.pc == retpc && !stop;
  if (ok) {
    if (ret == 132 || ret == 164) { getv(); memcpy(&res, &v.vregs[0], 8); ret -= 100; }
    else res = r.regs[0];
    if (ret < 64) res = ret ? res & ((1ul << ret) - 1) : 0;
    hash(&res, 8);
    for (int i = 0; i < nar; i++) {
      hash(sh + (ar[i].at - ARENA), ar[i].size);
      for (u64 k = 0; k < ar[i].size; k++) if (sh[ar[i].at - ARENA + k]) hash(A + (ar[i].at - ARENA + k), 1);
    }
  }
  printf("Z %s %lu %lu %lx %lx\n", ok ? "ret" : stop == 2 ? "exit" : "stop", steps, TOP - min, res, ok || stop == 2 ? logh : 0);
}

int main(int argc, char **argv) {
  if (argc < 3) return 2;
  if (argc > 3) {
    cpu_set_t c;
    CPU_ZERO(&c);
    CPU_SET(atoi(argv[3]), &c);
    sched_setaffinity(0, sizeof c, &c);
  }
  int fd = memfd_create("arena", 0);
  if (ftruncate(fd, ASIZE)) die("arena");
  A = mmap(0, ASIZE, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
  sh = mmap(0, ASIZE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  load(argv[1]);
  start(argv[1], fd);
  FILE *f = fopen(argv[2], "r");
  if (!f) die(argv[2]);
  static char line[1 << 17];
  static struct init in;
  static u8 mem[1 << 20];
  in.mem = mem;
  u64 fn = 0, limit = 200000;
  int ret = 0, wide = 0, no = 0, over = 0;
  while (fgets(line, sizeof line, f)) {
    char nm[200];
    u64 a, b, c, d;
    line[strcspn(line, "\n")] = 0;
    if (line[0] == 'F') {
      sscanf(line + 2, "%199s %d %lu", nm, &ret, &limit);
      fn = 0;
      for (int i = 0; i < nsy; i++) if (sy[i].fn && !strcmp(sy[i].name, nm)) fn = sy[i].at;
      printf("F %s %d\n", nm, fn != 0);
      no = 0;
      over = 0;
      strcpy(own, nm);
      own[strcspn(own, "_")] = 0;
    } else if (line[0] == 'I') {
      in.n = 0;
      in.end = 64;
      wide = 0;
      nullmask = strtoul(line + 1, 0, 16);
    } else if (line[0] == 'A') {
      char fl[16] = "";
      int used = 0;
      sscanf(line + 2, "%lu %lu %15s %n", &a, &b, fl, &used);
      u64 at = (in.end + 79) / 16 * 16 + b;
      in.a[in.n].at = BUFS + at;
      in.a[in.n].size = a;
      in.a[in.n].heap = !!strchr(fl, 'h');
      in.a[in.n].raw = !!strchr(fl, 'o');
      in.n++;
      in.end = at + a + 64;
      if (in.end > sizeof mem - 4096 || in.n >= 64) die("input too large");
      const char *h = line + 2 + used;
      for (u64 i = 0; i < a; i++) {
        unsigned x = 0;
        if (*h && h[1]) { sscanf(h, "%2x", &x); h += 2; }
        mem[at + i] = (u8)x;
      }
    } else if (line[0] == 'P') {
      sscanf(line + 2, "%lu %lu %lu %lu", &a, &b, &c, &d);
      u64 t = in.a[c].at + d;
      memcpy(mem + (in.a[a].at - BUFS) + b, &t, 8);
    } else if (line[0] == 'Z') {
      sscanf(line + 2, "%lu %lu", &a, &b);
      memset(mem + (in.a[a].at - BUFS) + b, 0, 8);
    } else if (line[0] == 'Y') {
      sscanf(line + 2, "%lu %lu %199s", &a, &b, nm);
      u64 t = 0;
      for (int i = 0; i < nsy; i++) if (sy[i].fn && !strcmp(sy[i].name, nm)) t = sy[i].at;
      memcpy(mem + (in.a[a].at - BUFS) + b, &t, 8);
    } else if (line[0] == 'R' || line[0] == 'W') {
      sscanf(line + 2, "%lu %lx", &a, &b);
      in.regs[a] = b;
      wide |= 1 << a | (line[0] == 'R') << (8 + a);
    } else if (line[0] == 'Q') {
      sscanf(line + 2, "%lu %lu %lu", &a, &b, &c);
      in.regs[a] = in.a[b].at + c;
      wide |= 0x101 << a;
    } else if (line[0] == 'G') {
      sscanf(line + 2, "%lu %199s", &a, nm);
      in.regs[a] = 0;
      for (int i = 0; i < nsy; i++) if (sy[i].fn && !strcmp(sy[i].name, nm)) in.regs[a] = sy[i].at;
      wide |= 0x101 << a;
    } else if (line[0] == 'D') {
      sscanf(line + 2, "%lu %lx", &a, &b);
      in.d[a] = b;
      wide |= 1 << (16 + a);
    } else if (line[0] == 'E') {
      if (!fn || over) continue;
      for (int g = 0; g < 2; g++) {
        printf("I %d %d\n", no, g);
        memset(seen, 0, sizeof seen);
        run(fn, &in, limit, ret, g ? 0x1234567890abcdeful : 0x0fedcba987654321ul, wide);
        if (seen[END] || seen[STACK]) over = 1;
      }
      no++;
      fflush(stdout);
    }
  }
  fprintf(stderr, "steps %lu\n", total);
  kill(kid, SIGKILL);
  return 0;
}
