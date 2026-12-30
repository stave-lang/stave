#include "truth_run.h"

struct regs { u64 x[31], sp, nzcv, site; };
struct frame { u64 cfa, ret, fp, sp; int fn; };
struct hit { int obj; u32 count; u64 mask; i64 near; int nearobj, dir, size; };
#define NHIT 8

extern struct site sites[];
extern const int nsites;
extern struct hit hits[];
extern const u32 text_lo, text_hi;
extern const u32 site_of[];
extern const u32 fn_of[];
extern const struct sect sects[];
extern const int nsects;
extern const struct var vars[];
extern const int nvars;
extern const char *const fn_names[];
extern const u32 entries[];
extern const int nentries;

#define ARENA (64ul << 20)
#define ROOM (2ul << 20)
#define TOP 4096
static u64 arena, arena_at, stack_lo, stack_hi, wild_at;
static u8 *stack_seen, *heap_seen;
static u64 seen_low;
static struct frame frames[4096];
static int nframes;
static u64 entry_sp, stack_args;
static struct regs *now;
static struct site *here;
static int code, code_size, code_dir, code_obj;
static u32 code_pc;
static u64 code_addr;
static i64 code_near;
static const char *code_lib;
static struct hit scratch[NHIT];
static volatile int ticks, running;
static u64 unwritten_pc, nsteps, jumped;

struct call { u64 x[8], d[8], fn, sp, y[32], v[32]; };
struct regs hook_regs;
u64 back_sp, ret_x, ret_d, ret_sp;
u64 back_regs[20];
u8 hook_stack[65536] __attribute__((aligned(16)));
u8 alt_stack[65536] __attribute__((aligned(16)));
void enter(struct call *);
void leave(void) __attribute__((noreturn));
void ret_here(void);
void hook_common(void);

__asm__(
".arch_extension fp\n.arch_extension simd\n.text\n.globl enter\nenter:\n"
"adrp x9, back_regs\nadd x9, x9, :lo12:back_regs\n"
"stp x19,x20,[x9]\nstp x21,x22,[x9,#16]\nstp x23,x24,[x9,#32]\nstp x25,x26,[x9,#48]\nstp x27,x28,[x9,#64]\nstp x29,x30,[x9,#80]\n"
"stp d8,d9,[x9,#96]\nstp d10,d11,[x9,#112]\nstp d12,d13,[x9,#128]\nstp d14,d15,[x9,#144]\n"
"mov x10, sp\nadrp x11, back_sp\nstr x10,[x11,:lo12:back_sp]\n"
"mov x30, x0\n"
"ldr x10,[x30,#136]\nmov sp, x10\n"
"ldr x16,[x30,#128]\n"
"ldp d0,d1,[x30,#64]\nldp d2,d3,[x30,#80]\nldp d4,d5,[x30,#96]\nldp d6,d7,[x30,#112]\n"
"add x9, x30, #400\n"
"ldp d8,d9,[x9,#64]\nldp d10,d11,[x9,#80]\nldp d12,d13,[x9,#96]\nldp d14,d15,[x9,#112]\n"
"ldp d16,d17,[x9,#128]\nldp d18,d19,[x9,#144]\nldp d20,d21,[x9,#160]\nldp d22,d23,[x9,#176]\n"
"ldp d24,d25,[x9,#192]\nldp d26,d27,[x9,#208]\nldp d28,d29,[x9,#224]\nldp d30,d31,[x9,#240]\n"
"add x9, x30, #144\n"
"ldr x10,[x9,#80]\nldp x11,x12,[x9,#88]\nldp x13,x14,[x9,#104]\nldr x15,[x9,#120]\nldr x17,[x9,#136]\nldr x18,[x9,#144]\n"
"ldp x19,x20,[x9,#152]\nldp x21,x22,[x9,#168]\nldp x23,x24,[x9,#184]\nldp x25,x26,[x9,#200]\nldp x27,x28,[x9,#216]\nldr x29,[x9,#232]\n"
"ldr x8,[x9,#64]\n"
"ldp x0,x1,[x30]\nldp x2,x3,[x30,#16]\nldp x4,x5,[x30,#32]\nldp x6,x7,[x30,#48]\n"
"ldr x9,[x9,#72]\n"
"blr x16\n"
".globl ret_here\nret_here:\n"
"adrp x9, ret_x\nstr x0,[x9,:lo12:ret_x]\nadrp x9, ret_d\nstr d0,[x9,:lo12:ret_d]\nmov x10, sp\nadrp x9, ret_sp\nstr x10,[x9,:lo12:ret_sp]\n"
".globl leave\nleave:\n"
"adrp x9, back_sp\nldr x10,[x9,:lo12:back_sp]\nmov sp, x10\n"
"adrp x9, back_regs\nadd x9, x9, :lo12:back_regs\n"
"ldp x19,x20,[x9]\nldp x21,x22,[x9,#16]\nldp x23,x24,[x9,#32]\nldp x25,x26,[x9,#48]\nldp x27,x28,[x9,#64]\nldp x29,x30,[x9,#80]\n"
"ldp d8,d9,[x9,#96]\nldp d10,d11,[x9,#112]\nldp d12,d13,[x9,#128]\nldp d14,d15,[x9,#144]\n"
"ret\n"
".globl hook_common\nhook_common:\n"
"str x30,[x16,#16]\nadrp x30, hook_regs\nadd x30,x30,:lo12:hook_regs\n"
"stp x0,x1,[x30]\nstp x2,x3,[x30,#16]\nstp x4,x5,[x30,#32]\nstp x6,x7,[x30,#48]\nstp x8,x9,[x30,#64]\nstp x10,x11,[x30,#80]\nstp x12,x13,[x30,#96]\nstp x14,x15,[x30,#112]\n"
"str x17,[x30,#136]\nstp x18,x19,[x30,#144]\nstp x20,x21,[x30,#160]\nstp x22,x23,[x30,#176]\nstp x24,x25,[x30,#192]\nstp x26,x27,[x30,#208]\nstp x28,x29,[x30,#224]\n"
"ldr x0,[x16,#16]\nstr x0,[x30,#240]\nmrs x0, tpidr_el0\nstr x0,[x30,#128]\nmov x0, sp\nstr x0,[x30,#248]\nmrs x0, nzcv\nstr x0,[x30,#256]\nstr x16,[x30,#264]\n"
"adrp x0, hook_stack+65536\nadd x0,x0,:lo12:hook_stack+65536\nmov sp, x0\n"
"mov x0, x30\nmov x1, x16\nbl hook\n"
"adrp x30, hook_regs\nadd x30,x30,:lo12:hook_regs\n"
"ldr x0,[x30,#248]\nmov sp, x0\nldr x0,[x30,#256]\nmsr nzcv, x0\n"
"ldp x0,x1,[x30]\nldp x2,x3,[x30,#16]\nldp x4,x5,[x30,#32]\nldp x6,x7,[x30,#48]\nldp x8,x9,[x30,#64]\nldp x10,x11,[x30,#80]\nldp x12,x13,[x30,#96]\nldp x14,x15,[x30,#112]\n"
"ldr x17,[x30,#136]\nldp x18,x19,[x30,#144]\nldp x20,x21,[x30,#160]\nldp x22,x23,[x30,#176]\nldp x24,x25,[x30,#192]\nldp x26,x27,[x30,#208]\nldp x28,x29,[x30,#224]\n"
"ldr x16,[x30,#264]\nldr x30,[x30,#240]\nldr x16,[x16,#24]\nbr x16\n"
);

static long sys(long n, long a, long b, long c, long d, long e, long f) {
  register long x8 __asm__("x8") = n, x0 __asm__("x0") = a, x1 __asm__("x1") = b, x2 __asm__("x2") = c, x3 __asm__("x3") = d, x4 __asm__("x4") = e, x5 __asm__("x5") = f;
  __asm__ volatile("svc 0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory");
  return x0;
}

static char obuf[1 << 16];
static int nobuf;
static void drain(void) { int k = 0; while (k < nobuf) { long r = sys(64, 1, (long)(obuf + k), nobuf - k, 0, 0, 0); if (r <= 0) break; k += r; } nobuf = 0; }
static void out(const char *s) { while (*s) { if (nobuf == sizeof obuf) drain(); obuf[nobuf++] = *s++; } }
static u64 map(u64 len, u64 at) { long r = sys(222, at, len, 3, 0x22 | 0x4000 | (at ? 0x100000 : 0), -1, 0); return r < 0 && r > -4096 ? 0 : r; }

static void wipe(u8 *p, u64 n, u8 c) { for (; n && ((u64)p & 7); n--) *p++ = c; u64 w = c * 0x0101010101010101ul; for (; n >= 8; n -= 8, p += 8) *(u64 *)p = w; while (n--) *p++ = c; }

static void stop(int c) { code = c; running = 0; leave(); }

static u64 whole(void) {
  u64 h = rng ^ nregions * 1000003ul;
  for (int i = 0; i < nregions; i++) {
    struct region *r = &regions[i];
    if (r->len > 100000) return rnd();
    for (u64 k = 0; k < r->len; k++) h = (h ^ *(u8 *)(r->at + k)) * 1099511628211ul;
    h ^= r->live;
  }
  for (int i = 0; i < nsects; i++) if (sects[i].writable) {
    if (sects[i].hi - sects[i].lo > 65536) return rnd();
    for (u64 a = sects[i].lo; a < sects[i].hi; a++) h = (h ^ *(u8 *)a) * 1099511628211ul;
  }
  return h;
}

static u64 cook(void) {
  u64 h = whole();
  for (int i = 0; i < 31; i++) if (i != 16) h = (h ^ now->x[i]) * 1099511628211ul;
  h = (h ^ now->sp) * 1099511628211ul;
  h = (h ^ now->nzcv) * 1099511628211ul;
  h = (h ^ here->pc) * 1099511628211ul;
  u64 q[64];
  __asm__ volatile(".arch_extension fp\n.arch_extension simd\nstp q0,q1,[%0]\nstp q2,q3,[%0,#32]\nstp q4,q5,[%0,#64]\nstp q6,q7,[%0,#96]\nstp q16,q17,[%0,#128]\nstp q18,q19,[%0,#160]\nstp q20,q21,[%0,#192]\nstp q22,q23,[%0,#224]\nstp q24,q25,[%0,#256]\nstp q26,q27,[%0,#288]\nstp q28,q29,[%0,#320]\nstp q30,q31,[%0,#352]\nstp q8,q9,[%0,#384]\nstp q10,q11,[%0,#416]\nstp q12,q13,[%0,#448]\nstp q14,q15,[%0,#480]" ::"r"(q) : "memory");
  for (int i = 0; i < 64; i++) h = (h ^ q[i]) * 1099511628211ul;
  u64 lo = now->sp & ~7ul;
  if (lo < stack_lo || lo > stack_hi) return rnd();
  for (u64 a = lo; a + 8 <= stack_hi; a += 8) h = (h ^ *(u64 *)a) * 1099511628211ul;
  return h;
}

static u64 keep_state, keep_left, keep_next;
static u64 tick_state[128]; static int ntick;

static u32 site_at(u32 pc) { return pc >= text_lo && pc < text_hi ? site_of[(pc - text_lo) / 4] : 0; }

static void fault(int c, u64 addr, int size, int dir, i64 near, int obj) {
  code_addr = addr; code_size = size; code_dir = dir; code_near = near; code_obj = obj;
  code_pc = here ? here->pc : 0;
  stop(c);
}

static void note(struct site *s, int obj, u64 addr, int size, int dir, i64 near, int nearobj) {
  if (!s || paint) return;
  struct hit *h = &hits[(s - sites) * NHIT];
  for (int i = 0; i < NHIT; i++) {
    if (!h[i].count) { h[i].obj = obj; h[i].near = near; h[i].nearobj = nearobj; h[i].dir = dir; h[i].size = size; }
    if (h[i].obj == obj || i == NHIT - 1) { h[i].count++; h[i].mask |= 1ul << input_no; return; }
  }
  (void)addr;
}

static struct frame *owner(u64 a) { for (int i = nframes - 1; i >= 0; i--) if (a < frames[i].cfa) return &frames[i]; return 0; }

static int object_at(u64 a, i64 *near, int *nearobj) {
  struct frame *f = owner(a);
  *near = 1l << 40; *nearobj = -1;
  if (!f) return 2;
  int top = f == &frames[nframes - 1], best = 1, size = 1 << 30;
  for (int i = 0; i < nvars; i++) {
    const struct var *v = &vars[i];
    if (v->fn != f->fn) continue;
    u64 b = (v->base == 0 ? f->cfa : v->base == 1 ? (top ? now->x[29] : f->fp) : (top ? now->sp : f->sp)) + v->off;
    if (a >= b && a < b + v->size) { if (v->size < size) { best = v->obj; size = v->size; } }
    else if (a >= b + v->size && (i64)(a - b) < *near + 0 && a - b < 1ul << 32) { *near = a - b; *nearobj = v->obj; }
    else if (a < b && b - a < 64 && *nearobj < 0) { *near = (i64)(a - b); *nearobj = v->obj; }
  }
  return best;
}

static struct region *find(u64 a) {
  struct region *best = 0;
  for (int i = 0; i < nregions; i++) {
    struct region *r = &regions[i];
    if (a >= r->at && a < r->at + r->len) return r;
    if (a >= r->at - 512 && a <= r->at + r->len + 512 && !best) best = r;
  }
  return best;
}

static void check(u64 a, u64 n, int dir, struct site *s, int direct) {
  i64 near; int nearobj;
  if (!n) return;
  if (a >= stack_lo && a < stack_hi) {
    if (a < now->sp) {
      if (now->sp < stack_lo + 65536) fault(STACK, a, n, dir, 0, 0);
      fault(OUTSIDE, a, n, dir, (i64)(a - now->sp), 3);
    }
    if (a + n > entry_sp) {
      if (a >= entry_sp && a + n <= entry_sp + 8 * stack_args) return;
      fault(OUTSIDE, a, n, dir, (i64)(a + n - entry_sp), 2);
    }
    int o = object_at(a, &near, &nearobj);
    note(s, o, a, n, dir, near, nearobj);
    int e = object_at(a + n - 1, &near, &nearobj);
    if (e != o) note(s, e, a, n, dir, near, nearobj);
    u64 k = a - stack_lo, all = 0;
    if (dir & 1) {
      for (u64 i = 0; i < n; i++) all += stack_seen[k + i];
      if (!all && !paint) { if (!unwritten_pc && s) unwritten_pc = s->pc; note(s, 5, a, n, dir, 0, 0); }
    }
    if (dir & 2) { for (u64 i = 0; i < n; i++) stack_seen[k + i] = 1; if (a < seen_low) seen_low = a; }
    return;
  }
  (void)direct;
  if (a < stack_lo && a >= stack_lo - 65536) fault(STACK, a, n, dir, 0, 0);
  struct region *r = find(a);
  if (r) {
    if (!r->live) fault(FREED, a, n, dir, (i64)(a - r->at), (int)(r - regions));
    if (a < r->at || a + n > r->at + r->len) fault(OUTSIDE, a, n, dir, a < r->at ? (i64)(a - r->at) : (i64)(a + n - r->at - r->len), 100 + (int)(r - regions));
    note(s, 100, a, n, dir, 0, 0);
    if (r->fresh && a >= arena && a < arena + ARENA) {
      u64 k = a - arena, all = 0;
      if (dir & 1) { for (u64 i = 0; i < n; i++) all += heap_seen[k + i]; if (!all && !paint) { if (!unwritten_pc && s) unwritten_pc = s->pc; note(s, 5, a, n, dir, 0, 0); } }
      if (dir & 2) for (u64 i = 0; i < n; i++) heap_seen[k + i] = 1;
    }
    return;
  }
  int first = 0;
  for (int i = 0; i < nsects; i++) if (a >= sects[i].lo && a < sects[i].hi) {
    if ((dir & 2) && !sects[i].writable) fault(READONLY, a, n, dir, 0, sects[i].obj);
    if (a + n > sects[i].hi) {
      int over = -1;
      for (int k = 0; k < nsects; k++) if (a + n - 1 >= sects[k].lo && a + n - 1 < sects[k].hi) over = sects[k].obj;
      note(s, over < 0 ? 4 : over, a, n, dir, 0, sects[i].obj);
      if (over < 0) fault(OUTSIDE, a, n, dir, (i64)(a + n - sects[i].hi), sects[i].obj);
    }
    note(s, sects[i].obj, a, n, dir, 0, 0);
    first = 1;
    break;
  }
  if (first) return;
  if (a < 65536) fault(NULLP, a, n, dir, (i64)a, 0);
  fault(OUTSIDE, a, n, dir, 0, 0);
}

static int access(u32 w, struct regs *r, u64 *at, u64 *n, int *dir, int *direct) {
  u32 v = w >> 26 & 1, size = w >> 30, opc = w >> 22 & 3, rn = w >> 5 & 31;
  u64 b = rn == 31 ? r->sp : r->x[rn];
  *direct = rn == 31 || rn == 29;
  *at = b;
  *dir = w >> 22 & 1 ? 1 : 2;
  if ((w & 0x3b000000) == 0x18000000) return 0;
  if ((w & 0xbfbf0000) == 0x0c000000 || (w & 0xbfa00000) == 0x0c800000) {
    static const u8 k[16] = {4, 0, 4, 0, 3, 0, 3, 1, 2, 0, 2, 0, 0, 0, 0, 0};
    *n = k[w >> 12 & 15] * (w >> 30 & 1 ? 16 : 8);
    return *n != 0;
  }
  if ((w & 0xbf9f0000) == 0x0d000000 || (w & 0xbf800000) == 0x0d800000) {
    u32 op = w >> 13 & 7, sc = op >> 1, sel = ((op & 1) << 1 | (w >> 21 & 1)) + 1, sz = w >> 10 & 3;
    if (sc == 3) sc = sz; else if (sc == 2) sc = sz & 1 ? 3 : 2;
    *n = (u64)sel << sc;
    return 1;
  }
  if ((w & 0x3a000000) == 0x28000000) {
    u32 sc = v ? 2 + size : 2 + (size >> 1);
    u64 off = (u64)((i64)((u64)(w >> 15 & 127) << 57) >> 57) << sc;
    *at = (w >> 23 & 3) == 1 ? b : b + off;
    *n = 2ul << sc;
    return 1;
  }
  if ((w & 0x3f000000) == 0x08000000) {
    u32 o2 = w >> 23 & 1, o1 = w >> 21 & 1;
    if (o1 && o2) { *n = 1ul << size; *dir = 3; }
    else if (o1 && size < 2) { *n = 8ul << (w >> 30 & 1); *dir = 3; }
    else *n = o1 ? 2ul << size : 1ul << size;
    return 1;
  }
  if ((w & 0x3b200c00) == 0x19000000) {
    *at = b + (u64)((i64)((u64)(w >> 12 & 0x1ff) << 55) >> 55); *n = 1ul << size; *dir = opc ? 1 : 2;
    return 1;
  }
  if ((w & 0x38000000) != 0x38000000) return 0;
  u32 sc = v && opc & 2 ? 4 : size;
  *dir = v ? (opc & 1 ? 1 : 2) : opc ? 1 : 2;
  *n = 1ul << sc;
  if (!v && size == 3 && opc == 2 && (w & 0x01000000 || (w >> 10 & 3) == 0 || (w & 0x00200c00) == 0x00200800)) return 0;
  if ((w & 0x3b000000) == 0x39000000) { *at = b + ((u64)(w >> 10 & 0xfff) << sc); return 1; }
  if ((w & 0x3b200000) == 0x38000000) { *at = b + ((w >> 10 & 3) == 1 ? 0 : (u64)((i64)((u64)(w >> 12 & 0x1ff) << 55) >> 55)); return 1; }
  if ((w & 0x3b200c00) == 0x38200800) {
    u32 o = w >> 13 & 7, rm = w >> 16 & 31;
    u64 i = rm == 31 ? 0 : r->x[rm];
    i = o == 2 ? (u32)i : o == 6 ? (u64)(i64)(i32)i : i;
    *at = b + (i << (w >> 12 & 1 ? sc : 0));
    *direct = 0;
    return 1;
  }
  if ((w & 0x3b200c00) == 0x38200000) { *n = 1ul << size; *dir = (w >> 12 & 7) == 4 ? 1 : 3; return 1; }
  return 0;
}

static void entry(struct regs *r, struct site *s) {
  if (nframes) { frames[nframes - 1].fp = r->x[29]; frames[nframes - 1].sp = r->sp; }
  while (nframes && frames[nframes - 1].cfa <= r->sp) nframes--;
  if (nframes == 4096 || r->sp < stack_lo + 65536) fault(STACK, r->sp, 0, 0, 0, 0);
  frames[nframes++] = (struct frame){r->sp, r->x[30], r->x[29], r->sp, s->fn};
  if (seen_low < r->sp) { wipe(stack_seen + (seen_low - stack_lo), r->sp - seen_low, 0); seen_low = r->sp; }
}

void hook(struct regs *r, struct site *s) {
  now = r; here = s; code_lib = 0;
  u32 w = s->insn;
  if (s->cls & C_FALL) fault(FALL, s->pc, 0, 0, 0, 0);
  if (s->cls & C_ENTRY) { entry(r, s); if (truth_need && nframes > 1) truth_need(s->pc, r->x); }
  if (s->cls & C_RET) {
    u32 rn = w >> 5 & 31;
    if (rn == 30 || (w & 0xfffffbff) == 0xd65f0bff) {
      while (nframes && frames[nframes - 1].cfa < r->sp) nframes--;
      if (!nframes || frames[nframes - 1].cfa != r->sp || frames[nframes - 1].ret != r->x[30]) fault(RETADDR, r->x[30], 0, 0, 0, 0);
      nframes--;
    }
  }
  if (s->cls & C_JUMP) {
    jumped = s->pc;
    u64 to = r->x[w >> 5 & 31];
    int good = 0;
    if ((w >> 21 & 3) == 0 && to >= text_lo && to < text_hi && fn_of[(to - text_lo) / 4] == (u32)s->fn) good = 1;
    for (int i = 0; i < nentries && !good; i++) good = entries[i] == to;
    if (to == callback_at() || truth_call && truth_call(to)) good = 1;
    if (!good) fault(to < 65536 ? NULLP : JUMP, to, 0, 0, 0, 0);
  }
  if (s->cls & C_MEM) {
    u64 a, n, sp = r->sp; int dir, direct;
    if (access(w, r, &a, &n, &dir, &direct)) {
      if ((w >> 5 & 31) == 31 && a < sp && ((w & 0x3b800000) == 0x29800000 || (w & 0x3b200c00) == 0x38000c00)) r->sp = a;
      check(a, n, dir, s, direct);
      r->sp = sp;
    }
  }
  if (s->cls & C_DIV) {
    u32 x = w >> 31; u64 d = (w >> 16 & 31) == 31 ? 0 : r->x[w >> 16 & 31], a = (w >> 5 & 31) == 31 ? 0 : r->x[w >> 5 & 31];
    if (!x) { d = (u32)d; a = (u32)a; }
    if (!d) note(s, 6, 0, 0, 0, 0, 0);
    if (w >> 10 & 1 && d == (x ? ~0ul : 0xfffffffful) && a == (x ? 1ul << 63 : 1ul << 31)) note(s, 7, 0, 0, 0, 0, 0);
  }
  if (s->cls & C_SHIFT) {
    u32 x = w >> 31; u64 d = (w >> 16 & 31) == 31 ? 0 : r->x[w >> 16 & 31];
    if (!x) d = (u32)d;
    if (d >= (x ? 64 : 32)) note(s, 8, 0, 0, 0, 0, 0);
  }
  if (ticks > 8) {
    u64 h = cook();
    if (!keep_left) { keep_next = keep_next ? 2 * keep_next : 64; keep_left = keep_next; keep_state = h; }
    else { keep_left--; if (h == keep_state) fault(ENDLESS, 0, 0, 0, 0, 0); }
  }
}

static u64 grab_(u64 len, int heap, int arg, const struct ty *t, int fresh) {
  if (nregions >= MAXREG) return 0;
  u64 at;
  if (len > 1ul << 22) {
    if (len > 1ul << 38) len = 1ul << 38;
    at = map((len + 0x30fff) & ~0xffful, wild_at);
    if (!at) return 0;
    wild_at = at + ((len + 0x60fff) & ~0xffful);
    at += 0x10000;
  } else {
    at = (arena_at + 15) & ~15ul;
    if (at + len + 1024 > arena + ARENA) return 0;
    arena_at = at + len + 512;
    if (fresh) { wipe((u8 *)at, len, paint ? 0x5b : 0xa7); wipe(heap_seen + (at - arena), len, 0); }
  }
  regions[nregions++] = (struct region){at, len, 1, heap, arg, fresh, t};
  return at;
}
static u64 grab(u64 len, int heap, int arg, const struct ty *t) { return grab_(len, heap, arg, t, 0); }

int truth_holds(u64 a, u64 n, int heap) {
  i64 near; int nearobj;
  if (a >= stack_lo && a < stack_hi) {
    if (a < now->sp || heap) return 0;
    int o = object_at(a, &near, &nearobj);
    return o == 1 || o == object_at(a + n - 1, &near, &nearobj);
  }
  struct region *r = find(a);
  if (r) return r->live && a >= r->at && a + n <= r->at + r->len && (!heap || r->heap && a == r->at);
  for (int i = 0; i < nsects; i++) if (a >= sects[i].lo && a < sects[i].hi) return a + n <= sects[i].hi && !heap;
  return 0;
}
i64 truth_room(u64 a, int heap, int from) {
  if (a >= stack_lo && a < stack_hi) return -1;
  struct region *r = find(a);
  if (r && a >= r->at && a <= r->at + r->len) {
    if (!r->live || heap && (!r->heap || a != r->at) || from >= 0 && r->arg >= 0 && r->arg != from && r != find(args_[from])) return -1;
    return (i64)(r->at + r->len - a);
  }
  if (from >= 0 || heap) return -1;
  for (int i = 0; i < nsects; i++) if (a >= sects[i].lo && a < sects[i].hi) return (i64)(sects[i].hi - a);
  return -1;
}
__attribute__((weak)) int truth_ret(int id, u64 v, const u64 *x);
void truth_broken(int arg, int why) {
  int by = frames[nframes - 2].fn;
  note(here, 1000000 + 8 * arg + why, 0, 0, 0, (i64)((now->x[30] > text_lo && now->x[30] <= text_hi ? now->x[30] - 4 : jumped) - entries[by - 1]), by);
}

static struct site none;
static struct site *lib(const char *name, u64 ret, u64 sp, u64 fp) {
  u32 k = site_at((u32)ret - 4);
  struct site *s = k ? &sites[k] : 0;
  none.pc = (u32)ret - 4;
  now = &hook_regs;
  hook_regs.sp = sp;
  hook_regs.x[29] = fp;
  here = s ? s : &none;
  code_lib = name;
  return s;
}
#define LIB(name) struct site *s = lib(name, (u64)__builtin_return_address(0), (u64)__builtin_dwarf_cfa(), *(u64 *)__builtin_frame_address(0)); (void)s
static void range(struct site *s, u64 a, u64 n, int dir) {
  if (!n) return;
  if (a >= stack_lo && a < stack_hi) {
    if (n > 64) { check(a, 1, dir, s, 0); for (u64 i = 1; i < n; i++) check(a + i, 1, dir, s, 0); return; }
    for (u64 i = 0; i < n; i++) check(a + i, 1, dir, s, 0);
    return;
  }
  check(a, 1, dir, s, 0);
  check(a, n, dir, s, 0);
}
static struct site *seen_site;
static void seen(u64 at, int first) { (void)first; check(at, 1, 1, seen_site, 0); }
static u64 zlen(struct site *s, u64 p, u64 max) { u64 n = 0; for (; n < max; n++) { check(p + n, 1, 1, s, 0); if (!*(u8 *)(p + n)) break; } return n; }

void *memcpy(void *d, const void *a, u64 n) { for (u64 i = 0; i < n; i++) ((volatile u8 *)d)[i] = ((u8 *)a)[i]; return d; }
void *memset(void *d, int c, u64 n) { for (u64 i = 0; i < n; i++) ((volatile u8 *)d)[i] = c; return d; }
void *t_memcpy(void *d, const void *a, u64 n) {
  LIB("memcpy");
  range(s, (u64)a, n, 1); range(s, (u64)d, n, 2);
  if (n && (u64)d < (u64)a + n && (u64)a < (u64)d + n && d != a) fault(CONTRACT, (u64)d, n, 2, 0, 0);
  for (u64 i = 0; i < n; i++) ((volatile u8 *)d)[i] = ((u8 *)a)[i];
  return d;
}
void *t_memmove(void *d, const void *a, u64 n) {
  LIB("memmove");
  range(s, (u64)a, n, 1); range(s, (u64)d, n, 2);
  if ((u64)d < (u64)a) for (u64 i = 0; i < n; i++) ((volatile u8 *)d)[i] = ((u8 *)a)[i];
  else for (u64 i = n; i--;) ((volatile u8 *)d)[i] = ((u8 *)a)[i];
  return d;
}
void *t_memset(void *d, int c, u64 n) { LIB("memset"); range(s, (u64)d, n, 2); for (u64 i = 0; i < n; i++) ((volatile u8 *)d)[i] = c; return d; }
int t_memcmp(const void *a, const void *b, u64 n) {
  LIB("memcmp");
  range(s, (u64)a, n, 1); range(s, (u64)b, n, 1);
  for (u64 i = 0; i < n; i++) if (((u8 *)a)[i] != ((u8 *)b)[i]) return ((u8 *)a)[i] < ((u8 *)b)[i] ? -1 : 1;
  return 0;
}
void *t_memchr(const void *a, int c, u64 n) { LIB("memchr"); for (u64 i = 0; i < n; i++) { check((u64)a + i, 1, 1, s, 0); if (((u8 *)a)[i] == (u8)c) return (u8 *)a + i; } return 0; }
u64 t_strlen(const char *p) { LIB("strlen"); return zlen(s, (u64)p, ~0ul); }
u64 t_strnlen(const char *p, u64 n) { LIB("strnlen"); return zlen(s, (u64)p, n); }
char *t_strcpy(char *d, const char *a) { LIB("strcpy"); u64 n = zlen(s, (u64)a, ~0ul); range(s, (u64)d, n + 1, 2); for (u64 i = 0; i <= n; i++) ((volatile char *)d)[i] = a[i]; return d; }
char *t_strcat(char *d, const char *a) { LIB("strcat"); u64 k = zlen(s, (u64)d, ~0ul), n = zlen(s, (u64)a, ~0ul); range(s, (u64)d + k, n + 1, 2); for (u64 i = 0; i <= n; i++) ((volatile char *)d)[k + i] = a[i]; return d; }
char *t_strncpy(char *d, const char *a, u64 m) { LIB("strncpy"); u64 n = zlen(s, (u64)a, m); range(s, (u64)d, m, 2); for (u64 i = 0; i < m; i++) ((volatile char *)d)[i] = i < n ? a[i] : 0; return d; }
static int order(struct site *s, const char *a, const char *b, u64 m) {
  for (u64 i = 0; i < m; i++) { check((u64)a + i, 1, 1, s, 0); check((u64)b + i, 1, 1, s, 0); u8 x = a[i], y = b[i]; if (x != y) return x < y ? -1 : 1; if (!x) return 0; }
  return 0;
}
int t_strcmp(const char *a, const char *b) { LIB("strcmp"); return order(s, a, b, ~0ul); }
int t_strncmp(const char *a, const char *b, u64 n) { LIB("strncmp"); return order(s, a, b, n); }
char *t_strchr(const char *p, int c) { LIB("strchr"); for (u64 i = 0;; i++) { check((u64)p + i, 1, 1, s, 0); if (p[i] == (char)c) return (char *)p + i; if (!p[i]) return 0; } }
char *t_strrchr(const char *p, int c) { LIB("strrchr"); char *f = 0; for (u64 i = 0;; i++) { check((u64)p + i, 1, 1, s, 0); if (p[i] == (char)c) f = (char *)p + i; if (!p[i]) return f; } }
static u64 fresh(u64 n) { int k = nalloc++; if (null_plan >> (k & 63) & 1 || n > 1ul << 22) return 0; return grab_(n, 1, -1, 0, 1); }
void *t_malloc(u64 n) { LIB("malloc"); return (void *)fresh(n); }
void *t_calloc(u64 a, u64 b) { LIB("calloc"); u64 n; if (__builtin_mul_overflow(a, b, &n)) return 0; u64 p = fresh(n); if (p) { wipe((u8 *)p, n, 0); wipe(heap_seen + (p - arena), n, 1); } return (void *)p; }
static struct region *live(u64 p) {
  for (int i = 0; i < nregions; i++) if (regions[i].at == p) {
    if (!regions[i].live) fault(FREED_TWICE, p, 0, 0, 0, i);
    if (!regions[i].heap) break;
    return &regions[i];
  }
  fault(BADFREE, p, 0, 0, 0, 0);
  return 0;
}
void t_free(void *p) { LIB("free"); if (p) live((u64)p)->live = 0; }
void *t_realloc(void *p, u64 n) {
  LIB("realloc");
  if (!p) return (void *)fresh(n);
  struct region *r = live((u64)p);
  u64 q = fresh(n);
  if (!q) return 0;
  u64 k = r->len < n ? r->len : n;
  for (u64 i = 0; i < k; i++) { ((volatile u8 *)q)[i] = ((u8 *)p)[i]; heap_seen[q - arena + i] = r->fresh ? heap_seen[(u64)p - arena + i] : 1; }
  r->live = 0;
  return (void *)q;
}
void t_abort(void) { stop(ENDED); __builtin_unreachable(); }
void t_exit(int c) { (void)c; stop(ENDED); __builtin_unreachable(); }
void t__exit(int c) { t_exit(c); }
void t_ext_fail(void) { stop(ENDED); }
void t___assert_fail(void) { stop(ENDED); }
void t___stack_chk_fail(void) { LIB("__stack_chk_fail"); fault(SSP, 0, 0, 0, 0, 0); }
u64 t___stack_chk_guard = 0x5bd1e995a7c3f100ul;
u64 t_any(void) { return any(); }
u32 t_ext_get(u32 x) { (void)x; return any(); }
void t_ext_put(u32 x) { (void)x; }
i64 t_ext_read(u8 *p, u64 n) { LIB("ext_read"); range(s, (u64)p, n, 2); if (rnd() % 8 == 0) return -1; u64 k = n ? rnd() % (n + 1) : 0; if (k > 4096) k = 4096; if (rnd() % 3 == 0 && n <= 4096) k = n; for (u64 i = 0; i < k; i++) ((volatile u8 *)p)[i] = rnd(); return k; }
u32 t_ext_sum(const u8 *p, u64 n) { LIB("ext_sum"); range(s, (u64)p, n, 1); u32 h = 0; for (u64 i = 0; i < n && i < 65536; i++) h = h * 31 + p[i]; return h; }
static u64 word(void *v) { return __builtin_va_arg(*(__builtin_va_list *)v, u64); }
void t_ext_log(const char *f, ...) { LIB("ext_log"); zlen(s, (u64)f, ~0ul); }
int t_printf(const char *f, ...) { LIB("printf"); return zlen(s, (u64)f, ~0ul); }
int t_puts(const char *f) { LIB("puts"); return zlen(s, (u64)f, ~0ul); }
int t_putchar(int c) { return c; }
int t_snprintf(char *b, u64 n, const char *f, ...) {
  LIB("snprintf");
  __builtin_va_list v; __builtin_va_start(v, f);
  zlen(s, (u64)f, ~0ul);
  static char tmp[8192];
  seen_site = s;
  u64 k = text_out(tmp, sizeof tmp, f, v, word, &v);
  __builtin_va_end(v);
  if (n) { u64 m = k < n - 1 ? k : n - 1; if (m > 8191) m = 8191; range(s, (u64)b, m + 1, 2); for (u64 i = 0; i < m; i++) ((volatile char *)b)[i] = tmp[i]; ((volatile char *)b)[m] = 0; }
  return k;
}
static u64 callback_at(void) { return (u64)t_ext_get; }
void truth_touch(u64 at, u64 n, int dir) { range(here, at, n, dir); if (dir & 2) for (u64 i = 0; i < n; i++) ((volatile u8 *)at)[i] ^= (u8)i; }
void touch_atomic(u64 at, u64 n) { check(at, n, 3, here, 0); }

struct action { void (*fn)(int, void *, void *); u64 flags; void *restorer; u64 mask; };
static void on_signal(int sig, void *info, void *uc) {
  u64 *m = (u64 *)((u8 *)uc + 176);
  u64 pc = m[1 + 31 + 1];
  if (sig == 26) {
    if (!running) return;
    ticks++;
    if (ticks > (huge ? 10 : 24)) { code_pc = pc; if (pc < text_lo || pc >= text_hi) code_pc = here ? here->pc : 0; stop(LONG); }
    if (ticks > 8 && pc >= text_lo && pc < text_hi && ntick < 128) {
      u64 h = whole();
      for (int i = 1; i < 34; i++) h = (h ^ m[i]) * 1099511628211ul;
      u64 sp = m[32];
      if (sp >= stack_lo && sp <= stack_hi) for (u64 a = sp & ~7ul; a + 8 <= stack_hi; a += 8) h = (h ^ *(u64 *)a) * 1099511628211ul;
      u64 *q = (u64 *)((u8 *)uc + 176 + 8 * 34 + 8);
      while (((u64)q) & 15) q++;
      if (*(u32 *)q == 0x46508001) for (int i = 0; i < 66; i++) h = (h ^ q[i]) * 1099511628211ul;
      for (int i = 0; i < ntick; i++) if (tick_state[i] == h) { code_pc = pc; stop(ENDLESS); }
      tick_state[ntick++] = h;
    }
    return;
  }
  if (!running) { str("X\tsignal "); num(sig); ch(' '); hex(pc); flush(); drain(); sys(94, 3, 0, 0, 0, 0, 0); }
  code_pc = pc; code_addr = *(u64 *)((u8 *)info + 16);
  if (code_addr >= stack_lo - (1 << 20) && code_addr < stack_lo + 4096) stop(STACK);
  stop(sig == 5 ? TRAP : SIGNAL);
}

static struct { int code, obj, size, dir; u32 pc; u64 addr, hash; i64 near; const char *lib; } got;
static u64 globals_keep[1 << 15];

#define WILD 0x380000000000ul
static void clear(void) { if (wild_at > WILD) sys(215, WILD, wild_at - WILD, 0, 0, 0, 0); wild_at = WILD; }

static void run(const struct fun *f, int no, int p) {
  paint = p;
  arena_at = arena + 4096; wild_at = WILD;
  static struct call c;
  inputs(f, no);
  stack_args = 0;
  u64 seed = p ? 0x7c3a91d5e2b4680ful : 0x1f2e3d4c5b6a7980ul, keep = rng;
  rng = seed;
  int ng = 0, nd = 0; u64 st[48]; int ns = 0;
  for (int i = 0; i < 8; i++) { c.x[i] = rnd() << 32 ^ rnd(); c.d[i] = rnd() << 32 ^ rnd(); }
  for (int i = 0; i < 32; i++) { c.y[i] = rnd() << 32 ^ rnd(); c.v[i] = rnd() << 32 ^ rnd(); }
  c.y[29] = stack_hi - 64;
  for (int i = 0; i < f->nargs; i++) {
    const struct ty *t = f->args[i];
    if (t->kind == VAR) { for (int k = 0; k < nextra; k++) { u64 v = extra_[k] | (rnd() << 32); if (ng < 8) c.x[ng++] = v; else st[ns++] = v; } continue; }
    u64 v = args_[i];
    if (t->kind == INT && t->size < 8 && !t->isbool) {
      if (t->size < 4) v = t->sgn ? (u32)sext(v, t->size) : v;
      v |= rnd() << 32;
    }
    if (t->kind == FLT) { if (nd < 8) c.d[nd++] = v; else st[ns++] = v; }
    else if (ng < 8) c.x[ng++] = v; else st[ns++] = v;
  }
  rng = keep;
  stack_args = ns;
  entry_sp = (stack_hi - TOP - 8 * ns) & ~15ul;
  for (int i = 0; i < ns; i++) ((u64 *)entry_sp)[i] = st[i];
  u64 deep = seen_low < entry_sp ? seen_low : entry_sp;
  deep = deep > stack_lo + 16384 + 65536 ? deep - 16384 : stack_lo;
  wipe((u8 *)deep, entry_sp - deep, p ? 0x5b : 0xa7);
  wipe(stack_seen + (seen_low - stack_lo), stack_hi - seen_low, 0);
  seen_low = entry_sp;
  c.fn = (u64)f->at; c.sp = entry_sp;
  nframes = 0; code = OK; code_lib = 0; code_addr = 0; code_near = 0; code_obj = 0; code_size = 0; code_dir = 0; code_pc = 0; here = 0; unwritten_pc = 0;
  ticks = 0; ntick = 0; keep_left = 0; keep_next = 0;
  ret_x = ret_d = 0;
  now = &hook_regs;
  running = 1;
  enter(&c);
  running = 0;
  if (code == OK && truth_ret && (code_near = truth_ret(f->id, ret_x, args_))) { code = RESULT; code_addr = ret_x; }
  got.code = code; got.obj = code_obj; got.size = code_size; got.dir = code_dir; got.pc = code_pc; got.addr = code_addr; got.near = code_near; got.lib = code_lib;
  got.hash = code == OK ? digest(result(f->ret, ret_x, ret_d)) : code == ENDED ? digest(1) : 0;
  clear();
}

static void put_field(u64 v) { ch('\t'); hex(v); }

void main_(void) {
  arena = map(ARENA, 0x100000000ul); stack_lo = map(ROOM + 65536, 0x120000000ul) + 65536; stack_hi = stack_lo + ROOM;
  stack_seen = (u8 *)map(ROOM, 0); heap_seen = (u8 *)map(ARENA, 0);
  sys(226, stack_lo - 65536, 65536, 0, 0, 0, 0);
  seen_low = stack_hi;
  struct { void *sp; int flags; u64 size; } alt = {alt_stack, 0, sizeof alt_stack};
  sys(132, (long)&alt, 0, 0, 0, 0, 0);
  struct action a = {on_signal, 0x4 | 0x08000000 | 0x40000000, 0, 0};
  static const int sigs[] = {4, 5, 7, 8, 11, 26};
  for (int i = 0; i < 6; i++) sys(134, sigs[i], (long)&a, 0, 8, 0, 0);
  struct { i64 a, b, c, d; } it = {0, 5000, 0, 5000};
  sys(103, 1, (long)&it, 0, 0, 0, 0);
  u64 k = 0;
  for (int i = 0; i < nsects; i++) if (sects[i].writable) for (u64 q = sects[i].lo; q < sects[i].hi && k < sizeof globals_keep; q++) ((u8 *)globals_keep)[k++] = *(u8 *)q;
  for (int i = 0; i < nfuns; i++) {
    const struct fun *f = &funs[i];
    int shown = 0, slow = 0;
    for (int no = 0; no < NIN; no++) {
      if (slow > 2) { str("R\t"); str(f->name); ch('\t'); num(no); str("\tskipped"); flush(); continue; }
      u64 h[2]; int same = 1, bad = 0;
      for (int p = 0; p < 2; p++) {
        k = 0;
        for (int j = 0; j < nsects; j++) if (sects[j].writable) for (u64 q = sects[j].lo; q < sects[j].hi && k < sizeof globals_keep; q++) *(u8 *)q = ((u8 *)globals_keep)[k++];
        run(f, no, p);
        h[p] = got.hash ^ (u64)got.code << 56 ^ (got.code > OK && got.code < ENDED ? got.pc : 0);
        if (p == 0) {
          bad = got.code != OK && got.code != ENDED;
          if (got.code == LONG) slow++;
          str("R\t"); str(f->name); ch('\t'); num(no); ch('\t'); num(got.code); put_field(got.pc); put_field(got.addr); ch('\t'); num(got.near); ch('\t'); num(got.obj); ch('\t'); num(got.size); ch('\t'); num(got.dir); ch('\t'); str(got.lib ? got.lib : "-"); put_field(got.hash); put_field(unwritten_pc);
          if (got.code == LONG) { ch('\t'); str("one"); flush(); break; }
        } else { same = h[0] == h[1]; bad |= !same; ch('\t'); str(same ? "same" : "differ"); flush(); }
      }
      if (bad && shown < 3) { arena_at = arena + 4096; wild_at = WILD; inputs(f, no); if (nregions < 40 && !huge) show(f, no); clear(); shown++; }
    }
    for (int j = 1; j <= nsites; j++) for (int q = 0; q < NHIT; q++) {
      struct hit *x = &hits[j * NHIT + q];
      if (!x->count) break;
      str("S\t"); str(f->name); put_field(sites[j].pc); ch('\t'); num(x->obj); put_field(x->mask); ch('\t'); num(x->near); ch('\t'); num(x->nearobj); ch('\t'); num(x->dir); ch('\t'); num(x->size); flush();
      x->count = 0; x->mask = 0;
    }
  }
  str("E\tend"); flush();
  drain();
  sys(94, 0, 0, 0, 0, 0, 0);
}
__asm__(".text\n.globl _start\n_start:\nmov x29, xzr\nbl main_\nb .\n");
