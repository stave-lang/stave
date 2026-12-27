#define _GNU_SOURCE
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t u64;
typedef uint32_t u32;

struct state {
  u64 x[16];
  u64 q[32][2];
  u64 nzcv;
  u64 fpcr;
  u64 fpsr;
};

struct rec {
  u32 word, fpcr, nzcv, fpsr;
  u64 xn, xd;
  u64 vd[2], vn[2], vm[2], va[2];
  u64 oxd, ovd[2];
  u32 onzcv, ofpsr, status, pad;
};

_Static_assert(sizeof(struct rec) == 136, "record size");

void run_code(struct state *s, void *code);
__asm__(
    ".text\n.global run_code\nrun_code:\n"
    "stp x29, x30, [sp, #-176]!\n"
    "stp x19, x20, [sp, #16]\nstp x21, x22, [sp, #32]\nstp x23, x24, [sp, #48]\n"
    "stp x25, x26, [sp, #64]\nstp x27, x28, [sp, #80]\n"
    "stp d8, d9, [sp, #96]\nstp d10, d11, [sp, #112]\nstp d12, d13, [sp, #128]\nstp d14, d15, [sp, #144]\n"
    "mov x16, x0\nmov x17, x1\n"
    "add x15, x16, #128\n"
    "ldp q0, q1, [x15]\nldp q2, q3, [x15, #32]\nldp q4, q5, [x15, #64]\nldp q6, q7, [x15, #96]\n"
    "ldp q8, q9, [x15, #128]\nldp q10, q11, [x15, #160]\nldp q12, q13, [x15, #192]\nldp q14, q15, [x15, #224]\n"
    "ldp q16, q17, [x15, #256]\nldp q18, q19, [x15, #288]\nldp q20, q21, [x15, #320]\nldp q22, q23, [x15, #352]\n"
    "ldp q24, q25, [x15, #384]\nldp q26, q27, [x15, #416]\nldp q28, q29, [x15, #448]\nldp q30, q31, [x15, #480]\n"
    "ldr x0, [x16, #640]\nldr x1, [x16, #648]\nldr x2, [x16, #656]\n"
    "msr nzcv, x0\nmsr fpcr, x1\nmsr fpsr, x2\nisb\n"
    "ldp x0, x1, [x16]\nldp x2, x3, [x16, #16]\nldp x4, x5, [x16, #32]\nldp x6, x7, [x16, #48]\n"
    "ldp x8, x9, [x16, #64]\nldp x10, x11, [x16, #80]\nldp x12, x13, [x16, #96]\nldp x14, x15, [x16, #112]\n"
    "blr x17\n"
    "stp x0, x1, [x16]\nstp x2, x3, [x16, #16]\nstp x4, x5, [x16, #32]\nstp x6, x7, [x16, #48]\n"
    "stp x8, x9, [x16, #64]\nstp x10, x11, [x16, #80]\nstp x12, x13, [x16, #96]\nstp x14, x15, [x16, #112]\n"
    "mrs x0, nzcv\nmrs x2, fpsr\nmsr fpcr, xzr\n"
    "add x15, x16, #128\n"
    "str x0, [x16, #640]\nstr x2, [x16, #656]\n"
    "stp q0, q1, [x15]\nstp q2, q3, [x15, #32]\nstp q4, q5, [x15, #64]\nstp q6, q7, [x15, #96]\n"
    "stp q8, q9, [x15, #128]\nstp q10, q11, [x15, #160]\nstp q12, q13, [x15, #192]\nstp q14, q15, [x15, #224]\n"
    "stp q16, q17, [x15, #256]\nstp q18, q19, [x15, #288]\nstp q20, q21, [x15, #320]\nstp q22, q23, [x15, #352]\n"
    "stp q24, q25, [x15, #384]\nstp q26, q27, [x15, #416]\nstp q28, q29, [x15, #448]\nstp q30, q31, [x15, #480]\n"
    "ldp x19, x20, [sp, #16]\nldp x21, x22, [sp, #32]\nldp x23, x24, [sp, #48]\n"
    "ldp x25, x26, [sp, #64]\nldp x27, x28, [sp, #80]\n"
    "ldp d8, d9, [sp, #96]\nldp d10, d11, [sp, #112]\nldp d12, d13, [sp, #128]\nldp d14, d15, [sp, #144]\n"
    "ldp x29, x30, [sp], #176\nret\n");

static u64 seed = 0x9e3779b97f4a7c15ull;
static u64 rnd(void) {
  seed ^= seed << 13;
  seed ^= seed >> 7;
  seed ^= seed << 17;
  return seed * 0x2545f4914f6cdd1dull;
}

static sigjmp_buf back;
static void ill(int n) {
  (void)n;
  siglongjmp(back, 1);
}

static u32 *page;
static u32 current;
static struct state base;

static void place(u32 word) {
  if (current == word && page[0] == word) return;
  page[0] = word;
  page[1] = 0xd65f03c0u;
  __builtin___clear_cache((char *)page, (char *)(page + 2));
  current = word;
}

static void emit(u32 word, u32 fpcr, u32 nzcv, u32 fpsr, u64 xn, const u64 vn[2], const u64 vm[2], const u64 va[2]) {
  u32 rd = word & 31, rn = word >> 5 & 31, ra = word >> 10 & 31, rm = word >> 16 & 31;
  struct state s = base, t;
  struct rec r;
  memset(&r, 0, sizeof r);
  s.nzcv = nzcv;
  s.fpcr = fpcr;
  s.fpsr = fpsr;
  if (rn < 16) s.x[rn] = xn;
  memcpy(s.q[ra], va, 16);
  memcpy(s.q[rm], vm, 16);
  memcpy(s.q[rn], vn, 16);
  r.word = word;
  r.fpcr = fpcr;
  r.nzcv = nzcv;
  r.fpsr = fpsr;
  r.xn = rn < 16 ? s.x[rn] : 0;
  r.xd = rd < 16 ? s.x[rd] : 0;
  memcpy(r.vd, s.q[rd], 16);
  memcpy(r.vn, s.q[rn], 16);
  memcpy(r.vm, s.q[rm], 16);
  memcpy(r.va, s.q[ra], 16);
  t = s;
  place(word);
  if (sigsetjmp(back, 0) == 0) {
    run_code(&t, page);
    for (u32 i = 0; i < 16; i++)
      if (i != rd && t.x[i] != s.x[i]) r.status |= 2;
    for (u32 i = 0; i < 32; i++)
      if (i != rd && memcmp(t.q[i], s.q[i], 16)) r.status |= 4;
    r.oxd = rd < 16 ? t.x[rd] : 0;
    memcpy(r.ovd, t.q[rd], 16);
    r.onzcv = (u32)t.nzcv;
    r.ofpsr = (u32)t.fpsr;
  } else {
    u64 z = 0;
    __asm__ volatile("msr fpcr, %0" : : "r"(z));
    r.status = 1;
  }
  fwrite(&r, sizeof r, 1, stdout);
}

static const int width[3] = {16, 32, 64};
static const int frac[3] = {10, 23, 52};
static const u32 ptype[3] = {3, 0, 1};

static u64 pack(int p, u64 sign, u64 e, u64 f) {
  int w = width[p], m = frac[p];
  u64 emask = (1ull << (w - 1 - m)) - 1;
  return sign << (w - 1) | (e & emask) << m | (f & ((1ull << m) - 1));
}

static u64 table[3][256];
static int tables[3];
static u64 small[3][64];
static int smalls[3];

static void fill(void) {
  for (int p = 0; p < 3; p++) {
    int m = frac[p], w = width[p];
    u64 top = (1ull << m) - 1, emax = (1ull << (w - 1 - m)) - 1, bias = emax >> 1, q = 1ull << (m - 1);
    u64 v[][2] = {
        {0, 0}, {0, 1}, {0, 2}, {0, 3}, {0, q}, {0, q - 1}, {0, top}, {0, top - 1}, {1, 0}, {1, 1}, {1, top},
        {2, 0}, {2, 1}, {3, 0}, {bias / 2, 0}, {bias / 2, 1}, {bias / 2 + 1, top},
        {bias - m - 2, 1}, {bias - m - 1, 0}, {bias - m - 1, 1}, {bias - m, 0}, {bias - m, top}, {bias - 2, 0},
        {bias - 1, 0}, {bias - 1, 1}, {bias - 1, top}, {bias, 0}, {bias, 1}, {bias, 2}, {bias, q}, {bias, top},
        {bias, top - 1}, {bias + 1, 0}, {bias + 1, 1}, {bias + 1, q}, {bias + 1, top}, {bias + 2, q >> 1},
        {bias + m - 1, 1}, {bias + m, 0}, {bias + m, 1}, {bias + m, top}, {bias + m + 1, 0}, {bias + m + 1, 1},
        {bias + 15, 0}, {bias + 30, top}, {bias + 31, 0}, {bias + 31, 1}, {bias + 31, top}, {bias + 32, 0},
        {bias + 62, top}, {bias + 63, 0}, {bias + 63, 1}, {bias + 63, top}, {bias + 64, 0},
        {bias + bias / 2, 0}, {bias + bias / 2, top}, {bias + bias / 2 + 1, 0},
        {emax - 2, 0}, {emax - 2, top}, {emax - 1, 0}, {emax - 1, top - 1}, {emax - 1, top},
        {emax, 0}, {emax, 1}, {emax, q - 1}, {emax, q}, {emax, q | 1}, {emax, q | 5}, {emax, top}};
    u64 k[][2] = {{0, 0}, {0, 1}, {0, top}, {1, 0}, {1, top}, {bias / 2, 1}, {bias - m, 0}, {bias - 1, top},
                  {bias, 0}, {bias, 1}, {bias, q}, {bias + 1, 1}, {bias + m + 1, 0}, {emax - 1, top},
                  {emax, 0}, {emax, 1}, {emax, q}, {emax, q | 3}};
    for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++)
      for (u64 s = 0; s < 2; s++)
        if (v[i][0] <= emax) table[p][tables[p]++] = pack(p, s, v[i][0], v[i][1]);
    for (unsigned i = 0; i < sizeof k / sizeof k[0]; i++)
      for (u64 s = 0; s < 2; s++) small[p][smalls[p]++] = pack(p, s, k[i][0], k[i][1]);
  }
}

static u64 mant(int p) {
  int m = frac[p];
  u64 r = rnd(), top = (1ull << m) - 1;
  switch (r & 7) {
  case 0: return 0;
  case 1: return 1ull << (rnd() % m);
  case 2: return top;
  case 3: return top ^ (1ull << (rnd() % m));
  case 4: return (1ull << (rnd() % m)) | (1ull << (rnd() % m));
  case 5: return top << (rnd() % m) & top;
  default: return rnd() & top;
  }
}

static u64 value(int p, u64 near) {
  int m = frac[p];
  u64 emax = (1ull << (width[p] - 1 - m)) - 1, r = rnd();
  u64 e;
  if ((r & 63) == 0) return table[p][rnd() % (u64)tables[p]];
  if ((r & 7) == 1) e = 0;
  else if ((r & 7) == 2) e = rnd() % (u64)(m + 4);
  else if ((r & 7) == 3) e = emax - 1 - rnd() % 3;
  else if ((r & 7) == 4) e = rnd() & emax;
  else e = near + rnd() % (u64)(2 * m + 8) - (u64)(m + 4);
  return pack(p, r >> 40 & 1, e, mant(p));
}

static void widen(u64 out[2], int p, u64 v) {
  out[0] = v;
  out[1] = rnd();
  if (width[p] < 64) out[0] |= rnd() << width[p];
}

static u32 modes(u32 k) {
  return (k & 3) << 22 | (k >> 2 & 1) << 24 | (k >> 3 & 1) << 25 | (k >> 4 & 1) << 19;
}

static u32 any_mode(void) {
  u64 r = rnd();
  return (r & 1) ? 0 : modes((u32)(r >> 8 & 31));
}

static u64 near_exp(int p) {
  u64 emax = (1ull << (width[p] - 1 - frac[p])) - 1;
  return (rnd() & 1) ? emax >> 1 : rnd() & emax;
}

static u32 regs(u32 word, int three) {
  u64 r = rnd();
  u32 rd = r & 31, rn = r >> 5 & 31, rm = r >> 10 & 31, ra = r >> 15 & 31;
  if ((r >> 20 & 7) == 0) rn = rd;
  if ((r >> 23 & 7) == 0) rm = rn;
  return word | rm << 16 | (three ? ra << 10 : 0) | rn << 5 | rd;
}

static u32 xreg(void) {
  u32 r = rnd() & 31;
  return r > 16 ? 31 : r & 15;
}

static u64 integer(void) {
  u64 r = rnd(), v;
  int s = rnd() % 64;
  switch (r & 7) {
  case 0: v = 1ull << s; break;
  case 1: v = (1ull << s) - 1; break;
  case 2: v = (1ull << s) + 1; break;
  case 3: v = (1ull << s) | (1ull << (rnd() % 64)); break;
  case 4: v = (1ull << s) | (1ull << (rnd() % 64)) | (1ull << (rnd() % 64)); break;
  case 5: v = r >> 8 & 15; break;
  default: v = rnd() >> s; break;
  }
  if (r >> 20 & 1) v = -v;
  return v;
}

static void two(u32 op, u64 n) {
  for (int p = 0; p < 3; p++) {
    u32 b = 0x1e200800u | ptype[p] << 22 | op << 12, w = b | 2 << 16 | 1 << 5;
    u64 a[2], c[2], z[2] = {0, 0};
    for (u32 k = 0; k < 32; k++) {
      if ((k & 16) && p != 0) continue;
      if ((k & 4) && p == 0) continue;
      for (int i = 0; i < tables[p]; i++)
        for (int j = 0; j < tables[p]; j++) {
          widen(a, p, table[p][i]);
          widen(c, p, table[p][j]);
          emit(w, modes(k), 0, 0, 0, a, c, z);
        }
    }
    for (u64 i = 0; i < n; i++) {
      u64 e = near_exp(p), x = value(p, e), y = value(p, e);
      if ((i & 15) == 0) y = x;
      if ((i & 15) == 1) y = x ^ 1ull << (width[p] - 1);
      widen(a, p, x);
      widen(c, p, y);
      emit((i & 1023) ? w : regs(b, 0), any_mode(), (u32)(i & 15) << 28, (i & 7) ? 0 : (u32)(rnd() & 0x0800009f), 0, a, c, z);
    }
  }
}

static void one(u32 opc, u64 n) {
  for (int p = 0; p < 3; p++) {
    u32 b = 0x1e204000u | ptype[p] << 22 | opc << 15, w = b | 1 << 5;
    u64 a[2], z[2] = {0, 0};
    for (u32 k = 0; k < 32; k++) {
      u64 all = p == 0 ? 65536 : (u64)tables[p];
      for (u64 i = 0; i < all; i++) {
        widen(a, p, p == 0 ? i : table[p][i]);
        emit(w, modes(k), 0, 0, 0, a, z, z);
      }
    }
    for (u64 i = 0; i < n; i++) {
      widen(a, p, value(p, near_exp(p)));
      emit((i & 1023) ? w : regs(b, 0) & ~0x1f0000u, any_mode(), 0, 0, 0, a, z, z);
    }
  }
}

static void compare(u64 n) {
  for (int p = 0; p < 3; p++)
    for (u32 o = 0; o < 4; o++) {
      u32 w = 0x1e202020u | ptype[p] << 22 | o << 3;
      u64 a[2], c[2], z[2] = {0, 0};
      if (!(o & 1)) w |= 2 << 16;
      for (u32 k = 0; k < 32; k += 4)
        for (int i = 0; i < tables[p]; i++)
          for (int j = 0; j < ((o & 1) ? 1 : tables[p]); j++) {
            widen(a, p, table[p][i]);
            widen(c, p, table[p][j]);
            emit(w, modes(k), (u32)rnd() & 0xf0000000u, 0, 0, a, c, z);
          }
      for (u64 i = 0; i < n; i++) {
        u64 e = near_exp(p), x = value(p, e), y = value(p, e);
        if ((i & 3) == 0) y = x ^ (rnd() & 1) << (width[p] - 1) ^ (rnd() & 1);
        widen(a, p, x);
        widen(c, p, y);
        emit(w, any_mode(), (u32)rnd() & 0xf0000000u, 0, 0, a, c, z);
        emit(0x1e200420u | ptype[p] << 22 | 2 << 16 | ((u32)rnd() & 15) << 12 | (o & 2) << 3 | ((u32)rnd() & 15), any_mode(),
             (u32)rnd() & 0xf0000000u, 0, 0, a, c, z);
        emit(0x1e200c20u | ptype[p] << 22 | 2 << 16 | ((u32)rnd() & 15) << 12, any_mode(), (u32)rnd() & 0xf0000000u, 0, 0, a, c, z);
      }
    }
}

static void fused(u32 o1, u32 o0, u64 n) {
  for (int p = 0; p < 3; p++) {
    u32 b = 0x1f000000u | ptype[p] << 22 | o1 << 21 | o0 << 15, w = b | 2 << 16 | 3 << 10 | 1 << 5;
    u64 a[2], c[2], d[2];
    for (u32 k = 0; k < 32; k++) {
      if ((k & 16) && p != 0) continue;
      if ((k & 4) && p == 0) continue;
      for (int i = 0; i < smalls[p]; i++)
        for (int j = 0; j < smalls[p]; j++)
          for (int l = 0; l < smalls[p]; l++) {
            if ((k & 12) == 12 && (rnd() & 7)) continue;
            widen(a, p, small[p][i]);
            widen(c, p, small[p][j]);
            widen(d, p, small[p][l]);
            emit(w, modes(k), 0, 0, 0, a, c, d);
          }
    }
    for (u64 i = 0; i < n; i++) {
      u64 emax = (1ull << (width[p] - 1 - frac[p])) - 1, bias = emax >> 1;
      u64 e = near_exp(p), g = near_exp(p), x = value(p, e), y = value(p, g);
      u64 z = value(p, ((x >> frac[p] & emax) + (y >> frac[p] & emax) - bias) & emax);
      widen(a, p, x);
      widen(c, p, y);
      widen(d, p, z);
      emit((i & 1023) ? w : regs(b, 1), any_mode(), 0, 0, 0, a, c, d);
    }
  }
}

static void from_int(u64 n) {
  static const u64 v[] = {0, 1, 2, 3, 0x7fffffff, 0x80000000, 0x80000001, 0xffffffff, 0x100000000, 0x100000001,
                          0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, 0xffffffffffffffff,
                          0x7ffffffffffffc00, 0x7ffffffffffffbff, 0x7ffffffffffffdff, 0x7ffffffffffffe00, 0x7ffffffffffffe01,
                          0xfffffffffffffbff, 0xfffffffffffffc00, 0xfffffffffffff800, 65504, 65519, 65520, 65535, 65536};
  u64 z[2] = {0, 0};
  for (int p = 0; p < 3; p++)
    for (u32 sf = 0; sf < 2; sf++)
      for (u32 u = 0; u < 2; u++) {
        u32 w = sf << 31 | 0x1e220000u | ptype[p] << 22 | u << 16 | 1 << 5;
        for (u32 k = 0; k < 32; k++) {
          for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++) {
            emit(w, modes(k), 0, 0, v[i], z, z, z);
            emit(w, modes(k), 0, 0, -v[i], z, z, z);
          }
          emit(w | 0x3e0, modes(k), 0, 0, 0, z, z, z);
        }
        for (u64 i = 0; i < n; i++) emit(w, any_mode(), 0, 0, integer(), z, z, z);
      }
}

static void to_int(u32 rmode, u32 away, u64 n) {
  u64 z[2] = {0, 0}, a[2];
  for (int p = 0; p < 3; p++)
    for (u32 sf = 0; sf < 2; sf++)
      for (u32 u = 0; u < 2; u++) {
        u32 w = sf << 31 | 0x1e200000u | ptype[p] << 22 | rmode << 19 | away << 18 | u << 16 | 1 << 5;
        u64 emax = (1ull << (width[p] - 1 - frac[p])) - 1, bias = emax >> 1;
        for (u32 k = 0; k < 32; k += 4) {
          u64 all = p == 0 ? 65536 : (u64)tables[p];
          for (u64 i = 0; i < all; i++) {
            widen(a, p, p == 0 ? i : table[p][i]);
            emit(w, modes(k | ((u32)i & 3)), 0, 0, 0, a, z, z);
          }
        }
        for (u64 i = 0; i < n; i++) {
          u64 x = (i & 3) ? pack(p, rnd() & 1, bias - 3 + rnd() % 70, mant(p)) : value(p, bias);
          widen(a, p, x);
          emit((i & 1023) ? w : (w & ~31u) | xreg(), any_mode(), 0, 0, 0, a, z, z);
        }
      }
}

static void moves(void) {
  static const u32 v[] = {0x1e260000, 0x1e270000, 0x9e660000, 0x9e670000, 0x1ee60000, 0x1ee70000, 0x9ee60000, 0x9ee70000,
                          0x9eae0000, 0x9eaf0000, 0x1e220000, 0x9e630000, 0x9e780000, 0x1e390000};
  u64 z[2] = {0, 0}, a[2];
  for (unsigned i = 0; i < sizeof v / sizeof v[0]; i++)
    for (int j = 0; j < 4000; j++) {
      u32 rd = rnd() & 31, rn = rnd() & 31;
      if (v[i] >> 16 & 1) rn = xreg();
      else rd = xreg();
      if (v[i] == 0x1e220000) rn = xreg(), rd = rnd() & 31;
      if (v[i] == 0x1e390000) rd = xreg(), rn = rnd() & 31;
      a[0] = rnd();
      a[1] = rnd();
      emit(v[i] | rn << 5 | rd, 0, 0, 0, rnd(), a, z, z);
    }
  for (int p = 0; p < 3; p++)
    for (u32 i = 0; i < 256; i++)
      for (u32 k = 0; k < 32; k += 3) emit(0x1e201000u | ptype[p] << 22 | i << 13 | ((u32)rnd() & 31), modes(k), 0, 0, 0, z, z, z);
}

static void words(u64 n) {
  static const u32 top[] = {0x1e, 0x9e, 0x1f, 0x9f, 0x3e, 0x5e, 0x7e, 0x1e, 0x9e};
  for (u64 i = 0; i < n; i++) {
    u32 w = top[rnd() % 9] << 24 | ((u32)rnd() & 0xffffff);
    u64 a[2], c[2], d[2];
    int p = w >> 22 & 1 ? 2 : 1;
    if ((w >> 22 & 3) == 3) p = 0;
    if (i & 3) w = (w & ~0xfc00u) | ((u32)rnd() & 15) << 12 | ((w & 0x1f000000) == 0x1e000000 && (i & 4) ? 0 : (u32)rnd() & 0xc00);
    w &= ~(0x10u | 0x10u << 5);
    widen(a, p, value(p, near_exp(p)));
    widen(c, p, value(p, near_exp(p)));
    widen(d, p, value(p, near_exp(p)));
    emit(w, any_mode(), (u32)rnd() & 0xf0000000u, 0, integer(), a, c, d);
  }
}

static void control(u64 n) {
  for (u64 i = 0; i < n; i++) {
    u32 p = rnd() % 3, op = rnd() % 4;
    u64 a[2], c[2], z[2] = {0, 0}, e = near_exp((int)p);
    widen(a, (int)p, value((int)p, e));
    widen(c, (int)p, value((int)p, e));
    emit(0x1e220820u | ptype[p] << 22 | op << 12, any_mode() | (1u << (i % 3)), 0, 0, 0, a, c, z);
  }
}

struct mrec {
  u32 word, status;
  u64 win, x[16], q[32][2], ox[16], oq[32][2];
  u32 changed, pad;
  uint16_t at[16];
  uint8_t byte[16];
};

_Static_assert(sizeof(struct mrec) == 1352, "memory record size");

enum { WIN = 2048, MID = 1024 };

static void memory(u64 n) {
  static uint8_t arena[1 << 17] __attribute__((aligned(4096)));
  static uint8_t clean[WIN];
  uint8_t *win = arena + (96 << 10);
  for (u32 i = 0; i < WIN; i++) clean[i] = (uint8_t)(i * 167 + (i >> 8) * 59 + 13);
  for (u64 i = 0; i < n; i++) {
    u64 r = rnd(), v = rnd();
    u32 rn = (r & 3) ? 31 : (u32)(r >> 2) % 12, rm = (u32)(r >> 8) % 12, op = (u32)(r >> 16);
    u32 pair = r >> 60 & 1, wild = (r >> 56 & 7) == 0;
    if (rm == rn) rm = (rm + 1) % 12;
    if ((r >> 12 & 15) == 0) rm = 31;
    u32 word;
    if (pair) word = 0x6c000000u | (op & 0x01c00000u) | ((u32)v & 0x003ffc1fu);
    else {
      word = 0xfc000000u | ((u32)v & 0x01ffffffu);
      if (!wild) {
        word &= ~0x00800000u;
        if (!(word >> 24 & 1)) word = (word >> 21 & 1) ? (word & ~0xc00u) | 0x4800u : ((word & 0xc00u) == 0x800u ? word & ~0xc00u : word);
      }
    }
    if (pair) word |= (u32)(r >> 32 & 7) << 22;
    word = (word & ~(31u << 5)) | rn << 5;
    struct state s = base, t;
    struct mrec m;
    memset(&m, 0, sizeof m);
    u64 at = (u64)win + MID + (rnd() % 128) - 64;
    if (rn == 31 && (r >> 40 & 15)) at &= ~15ull;
    if (!pair && (word >> 24 & 1)) at -= (word >> 10 & 0xfff) * 8;
    if (!pair && !(word >> 24 & 1) && (word >> 21 & 1)) {
      word = (word & ~(31u << 16)) | rm << 16;
      u32 ext = word >> 13 & 7;
      int64_t k = (int64_t)(rnd() % 128) - 64;
      if (!(ext & 4)) k = k < 0 ? -k : k;
      if (rm < 16) s.x[rm] = (ext & 1) ? (u64)k : ((u64)k & 0xffffffffu) | rnd() << 32;
    }
    s.x[rn == 31 ? 13 : rn] = at;
    for (u32 j = 0; j < 32; j++)
      if (j == (word & 31) || j == (word >> 10 & 31)) s.q[j][0] = rnd(), s.q[j][1] = rnd();
    s.fpcr = s.fpsr = s.nzcv = 0;
    memcpy(win, clean, WIN);
    m.word = word;
    m.win = (u64)win;
    memcpy(m.x, s.x, sizeof m.x);
    memcpy(m.q, s.q, sizeof m.q);
    t = s;
    u32 code[6] = {0x910003ecu, 0x910001bfu, word, 0x910003edu, 0x9100019fu, 0xd65f03c0u};
    if (rn != 31) code[0] = word, code[1] = 0xd65f03c0u;
    memcpy(page, code, sizeof code);
    __builtin___clear_cache((char *)page, (char *)(page + 6));
    current = 0;
    if (sigsetjmp(back, 0) == 0) run_code(&t, page);
    else m.status = 1;
    memcpy(m.ox, t.x, sizeof m.ox);
    memcpy(m.oq, t.q, sizeof m.oq);
    for (u32 j = 0; j < WIN; j++)
      if (win[j] != clean[j]) {
        if (m.changed < 16) m.at[m.changed] = (uint16_t)j, m.byte[m.changed] = win[j];
        else m.status |= 8;
        m.changed++;
      }
    fwrite(&m, sizeof m, 1, stdout);
  }
}

int main(int argc, char **argv) {
  const char *part = argc > 1 ? argv[1] : "all";
  u64 n = argc > 2 ? strtoull(argv[2], 0, 10) : 100000;
  if (argc > 3) seed ^= strtoull(argv[3], 0, 10) * 0xd1342543de82ef95ull;
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_handler = ill;
  sa.sa_flags = SA_NODEFER;
  sigaction(SIGILL, &sa, 0);
  sigaction(SIGSEGV, &sa, 0);
  sigaction(SIGBUS, &sa, 0);
  sigaction(SIGFPE, &sa, 0);
  sigaction(SIGTRAP, &sa, 0);
  page = mmap(0, 4096, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (page == MAP_FAILED) return 2;
  static char buf[1 << 20];
  setvbuf(stdout, buf, _IOFBF, sizeof buf);
  fill();
  for (int i = 0; i < 16; i++) base.x[i] = rnd();
  for (int i = 0; i < 32; i++) base.q[i][0] = rnd(), base.q[i][1] = rnd();
  if (!strcmp(part, "add")) two(2, n);
  else if (!strcmp(part, "sub")) two(3, n);
  else if (!strcmp(part, "mul")) two(0, n);
  else if (!strcmp(part, "div")) two(1, n);
  else if (!strcmp(part, "nmul")) two(8, n);
  else if (!strcmp(part, "minmax")) for (u32 o = 4; o < 8; o++) two(o, n);
  else if (!strcmp(part, "unary")) for (u32 o = 0; o < 3; o++) one(o, n);
  else if (!strcmp(part, "sqrt")) one(3, n);
  else if (!strcmp(part, "cvt")) for (u32 o = 4; o < 8; o++) one(o, n);
  else if (!strcmp(part, "rint")) for (u32 o = 8; o < 16; o++) one(o, n);
  else if (!strcmp(part, "cmp")) compare(n);
  else if (!strcmp(part, "madd")) fused(0, 0, n);
  else if (!strcmp(part, "msub")) fused(0, 1, n);
  else if (!strcmp(part, "nmadd")) fused(1, 0, n);
  else if (!strcmp(part, "nmsub")) fused(1, 1, n);
  else if (!strcmp(part, "fromint")) from_int(n);
  else if (!strcmp(part, "toint")) to_int(3, 0, n);
  else if (!strcmp(part, "tointall")) { to_int(0, 0, n); to_int(1, 0, n); to_int(2, 0, n); to_int(0, 1, n); }
  else if (!strcmp(part, "move")) moves();
  else if (!strcmp(part, "words")) words(n);
  else if (!strcmp(part, "control")) control(n);
  else if (!strcmp(part, "memory")) memory(n);
  else return 2;
  return fflush(stdout) ? 3 : 0;
}
