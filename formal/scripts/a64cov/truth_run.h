typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long u64;
typedef int i32;
typedef long i64;

enum { INT, FLT, PTR, FN, VAR };
enum { COUNT, LEN, SIZE, ZERO, LENAT };
enum { OK, OUTSIDE, FREED, FREED_TWICE, NULLP, READONLY, CONTRACT, BADFREE, RETADDR, FALL, TRAP, SIGNAL, LONG, ENDLESS, STACK, SSP, JUMP, UNWRITTEN, ENDED, RESULT };
enum { C_MEM = 1, C_DIV = 2, C_SHIFT = 4, C_ENTRY = 8, C_RET = 16, C_FALL = 32, C_JUMP = 64, C_CALL = 128 };

struct ty;
struct fld { int at; const struct ty *t; };
struct ty {
  u8 kind, size, sgn, isbool, mode, null, heap, isstruct;
  short a0, a1;
  long mul, add, count;
  int lat; u8 lsize, lsgn;
  const struct ty *el;
  const struct fld *f; int nf;
  const int *link; int nl;
  int stride;
};
struct fun { const char *name; void *at; int nargs; const struct ty *const *args; const struct ty *ret; int id; };
struct var { int fn; int base; int off; int size; int obj; };
struct sect { u64 lo, hi; int writable; int obj; };
struct site { u32 pc, insn, cls, fn; u64 tmp, cont; };

extern const struct fun funs[];
extern const int nfuns;
extern const u64 lits[];
extern const int nlits;
extern const u64 seed;
struct leaf { void *at; u8 size, isbool, flt; };
extern const struct leaf leaves[];
extern const int nleaves;

#ifndef TRUTH_TYPES
#define NIN 64
#define MAXREG 512
struct region { u64 at, len; int live, heap, arg, fresh; const struct ty *t; };
static struct region regions[MAXREG];
static int nregions;
static u64 rng, args_[32], extra_[16], fargs_[32];
static int nextra, input_no, paint, nalloc, budget, huge;
static u64 null_plan;

static u64 rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (rng * 0x2545f4914f6cdd1dul) >> 16 ^ rng >> 40; }

static u64 mask(u64 v, int size) { return size >= 8 ? v : v & ((1ul << (8 * size)) - 1); }

static u64 edge(int size) {
  static const u64 e[] = {0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x10000, 0x7fffffff, 0x80000000, 0xffffffff, 0x40000000, 0x40000001, 0x20000001, 0x10000001, 0xfffffffe,
                          0xffffffff80000000ul, 0xfffffffffffffffful, 0xfffffffffffffffeul, 0x7ffffffffffffffful, 0x8000000000000000ul, 0x100000000ul, 0x4000000000000001ul, 0x2000000000000001ul, 10, 100, 1000, 12, 13, 24, 48, 57, 97};
  return mask(e[rnd() % (sizeof e / 8)], size);
}

static u64 fedge(int size) {
  static const u64 d[] = {0, 0x3ff0000000000000ul, 0xbff0000000000000ul, 0x3fe0000000000000ul, 0x4202a05f20000000ul, 0xc202a05f20000000ul, 0x7ff8000000000000ul, 0x7ff0000000000000ul, 0xfff0000000000000ul, 0x4059000000000000ul, 0x4008000000000000ul, 0x8000000000000000ul, 0x40f0000000000000ul, 0xc000000000000000ul};
  static const u32 f[] = {0, 0x3f800000, 0xbf800000, 0x3f000000, 0x501502f9, 0xd01502f9, 0x7fc00000, 0x7f800000, 0xff800000, 0x42c80000, 0x40400000, 0x80000000, 0x47800000, 0xc0000000};
  u64 k = rnd() % 16;
  if (k >= 14) return mask(rnd() ^ rnd() << 32, size);
  return size == 4 ? f[k] : d[k];
}

static u64 scalar(const struct ty *t) {
  if (t->isbool) return rnd() & 1;
  if (t->kind == FLT) return fedge(t->size);
  if (nlits && rnd() % 3 == 0) return mask(lits[rnd() % nlits] + rnd() % 3 - 1, t->size);
  u64 k = rnd() % 10, v = k < 4 ? rnd() % 41 : k < 7 ? edge(t->size) : k < 8 ? 0 - (rnd() % 20) : rnd() ^ rnd() << 32;
  return mask(v, t->size);
}

static void put(u64 at, u64 v, int size) {
  if (size == 1) *(u8 *)at = v;
  else if (size == 2) *(u16 *)at = v;
  else if (size == 4) *(u32 *)at = v;
  else *(u64 *)at = v;
}

static u64 get(u64 at, int size) { return size == 1 ? *(u8 *)at : size == 2 ? *(u16 *)at : size == 4 ? *(u32 *)at : *(u64 *)at; }

static u64 sext(u64 v, int size) { return size >= 8 ? v : (u64)((i64)(v << (64 - 8 * size)) >> (64 - 8 * size)); }

static u64 grab(u64 len, int heap, int arg, const struct ty *t);
static u64 callback_at(void);
__attribute__((weak)) void truth_go(const struct fun *f, int no);
__attribute__((weak)) int truth_call(u64 to);
__attribute__((weak)) void truth_need(u64 at, u64 *x);

static void fill(u64 p, u64 n, const struct ty *t) {
  static const char text[] = "0123456789 +-.,:;=abcxyzABC\"\\/%&#\n\t(){}[]<>*_e01239 ==";
  u64 m = rnd() % 10, last = 0, few[4], nfew = 1 + rnd() % 4;
  if (seed) for (u64 i = 0; i < nfew; i++) few[i] = nlits && rnd() % 4 ? lits[rnd() % nlits] + (rnd() % 4 ? 0 : 1) : (u64)text[rnd() % (sizeof text - 1)];
  if (seed > 3 && rnd() % 2) m = 8;
  if (n > 100000) return;
  for (u64 i = 0; i < n; i++) {
    u64 v, k = m == 7 ? rnd() % 7 : m;
    if (t->isbool) v = rnd() & 1;
    else if (t->kind == FLT || (t->el && t->el->kind == FLT)) v = fedge(t->size);
    else if (t->isstruct && t->size == 8) {
      u64 a = rnd() % 4 ? rnd() % 20 : edge(4), b = rnd() % 4 ? rnd() % 20 : edge(4);
      v = k == 0 ? rnd() ^ rnd() << 32 : k == 1 ? 0 : k == 2 ? ~0ul : a | (rnd() % 2 ? b << 32 : 0);
    } else if (k == 0) v = rnd() ^ rnd() << 32;
    else if (k == 1) v = 0;
    else if (k == 2) v = ~0ul;
    else if (k == 3) v = rnd() % 8;
    else if (k == 4) v = rnd() % (n + 2);
    else if (seed && k == 8) v = few[rnd() % nfew];
    else if (nlits && k == 9 && rnd() % 2) v = lits[rnd() % nlits] + rnd() % 3 - 1;
    else if (k == 5 || k == 8) v = text[rnd() % (sizeof text - 1)];
    else if (k == 6) v = last += rnd() % 5;
    else v = edge(t->size);
    if (t->mode == ZERO) {
      if (!mask(v, t->size)) v = 1 + rnd() % 100;
      if (i == n - 1) v = 0;
    }
    put(p + i * t->size, mask(v, t->size), t->size);
  }
}

static u64 small(void) { u64 k = rnd() % 8; return k < 3 ? rnd() % 10 : k < 4 ? 8 : k < 5 ? 16 : rnd() % 41; }

static u64 make(const struct ty *t, int depth, long n, int arg, int first) {
  if (t->kind == FN) return callback_at();
  int none = t->null && !(first && input_no % 2) && rnd() % 3 == 0;
  if (none && t->mode != LEN && t->mode != SIZE && t->mode != LENAT) return 0;
  if (t->mode == COUNT) n = t->count;
  else if (t->mode == ZERO) n = small() + 1;
  else if (t->mode == LEN) {
    n = args_[t->a0];
    if (t->lsgn) n = sext(n, t->lsize);
    if (n < 0) n = 0;
  } else if (t->mode == SIZE) {
    n = t->mul * (long)args_[t->a0] + t->add;
    if (t->a1 >= 0) n = t->mul * (long)args_[t->a0] * (long)args_[t->a1] + t->add;
    if (n < 0) n = 0;
  }
  if (none && n <= 0) return 0;
  u64 p = grab((u64)n * t->size, t->heap, arg, t);
  if (!p) return 0;
  if (t->el && t->el->kind == PTR) {
    for (long i = 0; i < n && nregions < MAXREG - 40; i++) put(p + 8 * i, depth < 6 ? make(t->el, depth + 1, 0, arg, 0) : 0, 8);
    return p;
  }
  fill(p, n, t);
  if (!t->nf && !t->nl) return p;
  u64 step = t->stride ? t->stride : (u64)n * t->size;
  for (u64 s = p; step && s + step <= p + (u64)n * t->size && nregions < MAXREG - 40; s += step) {
    for (int i = 0; i < t->nf; i++) {
      const struct ty *f = t->f[i].t;
      long k = 0;
      if (f->mode == LENAT) {
        int again = 0;
        for (int j = 0; j < i; j++) again |= t->f[j].t->mode == LENAT && t->f[j].t->lat == f->lat;
        if (!again) put(s + f->lat, small(), f->lsize);
        k = get(s + f->lat, f->lsize) * f->mul;
      }
      put(s + t->f[i].at, depth < 6 ? make(f, depth + 1, k, arg, 0) : 0, 8);
    }
    for (int i = 0; i < t->nl; i++) {
      u64 to = 0;
      if (budget > 0 && rnd() % 4) { budget--; to = make(t, depth, n, arg, 1); }
      put(s + t->link[i], to, 8);
    }
  }
  return p;
}

static void other_globals(void) {
  u64 m = rnd() % 6;
  for (int i = 0; i < nleaves; i++) {
    const struct leaf *l = &leaves[i];
    u64 v = l->isbool ? (m < 2 ? 1 : m == 2 ? 0 : rnd() & 1) : l->flt ? fedge(l->size) : m == 0 ? rnd() ^ rnd() << 32 : rnd() % 3 ? rnd() % 41 : edge(l->size);
    put((u64)l->at, mask(v, l->size), l->size);
  }
}

static void inputs(const struct fun *f, int no) {
  u64 h = 1469598103934665603ul;
  for (const char *c = f->name; *c; c++) h = (h ^ (u8)*c) * 1099511628211ul;
  rng = (h ^ (u64)(no + 1 + 64 * seed) * 0x9e3779b97f4a7c15ul) | 1;
  for (int i = 0; i < 4; i++) rnd();
  input_no = no; nregions = 0; nextra = 0; nalloc = 0; budget = no % 8; huge = no >= NIN - 2;
  null_plan = no % 8 == 7 ? ~0ul : no % 4 == 3 ? 1ul << rnd() % 4 : 0;
  if (truth_go) { truth_go(f, no); return; }
  int role[32] = {0}, flat = 1;
  for (int i = 0; i < f->nargs; i++) {
    const struct ty *t = f->args[i];
    if (t->kind == VAR && i) role[i - 1] = 3;
    if (t->kind != PTR) continue;
    if (t->nf || t->nl || (t->el && t->el->kind == PTR)) flat = 0;
    if (t->mode == LEN) role[t->a0] = 1;
    if (t->mode == SIZE) { role[t->a0] = t->a1 >= 0 ? 2 : 1; if (t->a1 >= 0) role[t->a1] = 2; }
  }
  for (int pass = 0; pass < 2; pass++) for (int i = 0; i < f->nargs; i++) {
    const struct ty *t = f->args[i];
    if (t->kind != INT && t->kind != FLT || !role[i] != pass) continue;
    u64 v = scalar(t);
    if (!role[i] && t->kind == INT && !t->isbool && rnd() % 6 == 0) {
      static const u8 by[] = {1, 1, 1, 1, 2, 4, 8, 16, 32, 64};
      int j = rnd() % f->nargs;
      if (role[j] == 1 || role[j] == 2) v = args_[j] * by[rnd() % sizeof by] + rnd() % 3 - 1;
    }
    if (role[i] == 1) v = small();
    if (role[i] == 2) v = rnd() % 13;
    if (role[i] == 3) v = rnd() % 9;
    if (role[i] == 1 && huge && flat && t->size >= 4) v = no & 1 ? 0x7fffffff : 0x40000001;
    if (role[i] == 1 && t->sgn && no % 16 == 5) v = 0 - rnd() % 5;
    args_[i] = mask(v, t->size);
  }
  for (int i = 0; i < f->nargs; i++) {
    const struct ty *t = f->args[i];
    if (t->kind == PTR || t->kind == FN) args_[i] = make(t, 0, 0, i, 1);
    if (t->kind == VAR) { nextra = args_[i - 1] & 15; for (int k = 0; k < nextra; k++) extra_[k] = (u32)(rnd() % 2 ? rnd() % 40 : edge(4)); }
  }
  if (seed && no % 4 == 1) other_globals();
}

u64 truth_lend(u64 len, int heap, int arg) { static const struct ty words = {.kind = INT, .size = 8, .isstruct = 1}; return grab(len, heap, arg, &words); }
void truth_arg(int i, u64 v) { args_[i] = v; }

static u64 norm(u64 w) {
  for (int i = 0; i < nregions; i++) if (w >= regions[i].at && w <= regions[i].at + regions[i].len && regions[i].at) return 0x5a5a000000000000ul + i * 65536ul + (w - regions[i].at);
  return w;
}

static u64 digest(u64 h) {
  for (int i = 0; i < nregions; i++) {
    struct region *r = &regions[i];
    if (!r->live || r->fresh || r->len > 100000) continue;
    u64 k = 0;
    if (r->t && (r->t->isstruct || r->t->nf || r->t->nl || (r->t->el && r->t->el->kind == PTR))) for (; k + 8 <= r->len; k += 8) h = (h ^ norm(*(u64 *)(r->at + k))) * 1099511628211ul;
    for (; k < r->len; k++) h = (h ^ *(u8 *)(r->at + k)) * 1099511628211ul;
  }
  return h;
}

static u64 result(const struct ty *t, u64 x, u64 d) {
  if (!t) return 0;
  if (t->kind == PTR) return norm(x);
  if (t->kind == FLT) {
    u64 v = mask(d, t->size);
    if (t->size == 4 ? (v & 0x7fffffff) > 0x7f800000 : (v & ~(1ul << 63)) > 0x7ff0000000000000ul) return 0x7ff8;
    return v;
  }
  return t->isbool ? x & 1 : mask(x, t->size);
}

static u64 any(void) { u64 k = rnd() % 8; return k < 4 ? rnd() % 40 : k < 6 ? edge(4) : (u32)rnd(); }

static char line_[4096];
static int nline;
static void out(const char *s);
static void ch(char c) { if (nline < (int)sizeof line_ - 1) line_[nline++] = c; }
static void str(const char *s) { while (*s) ch(*s++); }
static void hex(u64 v) { char b[17]; int n = 0; do b[n++] = "0123456789abcdef"[v & 15]; while (v >>= 4); while (n) ch(b[--n]); }
static void num(i64 v) { if (v < 0) { ch('-'); v = -v; } char b[21]; int n = 0; do b[n++] = '0' + v % 10; while (v /= 10); while (n) ch(b[--n]); }
static void flush(void) { ch('\n'); line_[nline] = 0; out(line_); nline = 0; }

static void show(const struct fun *f, int no) {
  str("I\t"); str(f->name); ch('\t'); num(no); ch('\t');
  for (int i = 0; i < f->nargs; i++) {
    const struct ty *t = f->args[i];
    if (i) str(", ");
    if (t->kind == VAR) { ch('{'); for (int k = 0; k < nextra; k++) { if (k) ch(' '); str("0x"); hex(extra_[k]); } ch('}'); }
    else if (t->kind != PTR || !args_[i]) { str("0x"); hex(t->kind == FN ? 1 : args_[i]); }
    else {
      struct region *r = 0;
      for (int k = 0; k < nregions; k++) if (regions[k].at == args_[i] && regions[k].arg == i) { r = &regions[k]; break; }
      u64 n = r ? r->len / t->size : 0;
      ch('['); num(n); str(":");
      for (u64 k = 0; k < n && k < 40; k++) { u64 v = get(args_[i] + k * t->size, t->size); ch(' '); if (t->size == 8 && norm(v) != v) str("ptr"); else hex(v); }
      ch(']');
    }
  }
  flush();
}

static void seen(u64 at, int first);
static int text_out(char *buf, u64 n, const char *f, __builtin_va_list v, u64 (*word)(void *), void *w) {
  u64 at = 0;
#define O(c) do { if (n && at < n - 1) buf[at] = (c); at++; } while (0)
  (void)v;
  for (; *f; f++) {
    if (*f != '%') { O(*f); continue; }
    f++;
    int width = 0, zero = 0, lng = 0;
    if (*f == '0') { zero = 1; f++; }
    while (*f >= '0' && *f <= '9') width = width * 10 + *f++ - '0';
    while (*f == 'l' || *f == 'z') { lng = 1; f++; }
    if (*f == '%') { O('%'); continue; }
    if (*f == 's') { const char *s = (const char *)word(w); seen((u64)s, 1); while (*s) { O(*s); s++; seen((u64)s, 0); } continue; }
    if (*f == 'c') { O((char)word(w)); continue; }
    u64 x = word(w); int neg = 0; char b[24]; int k = 0; u64 base = *f == 'x' ? 16 : 10;
    if (!lng) x = *f == 'd' || *f == 'i' ? (u64)(i64)(i32)x : (u32)x;
    if ((*f == 'd' || *f == 'i') && (i64)x < 0) { neg = 1; x = -x; }
    do b[k++] = "0123456789abcdef"[x % base]; while (x /= base);
    if (neg) b[k++] = '-';
    while (k < width && k < 23) b[k++] = zero ? '0' : ' ';
    while (k) { k--; O(b[k]); }
    if (!*f) break;
  }
  if (n) buf[at < n ? at : n - 1] = 0;
#undef O
  return at;
}
#endif
