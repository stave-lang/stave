import json, sys

U = ('typedef unsigned char u8;\ntypedef unsigned int u32;\ntypedef int i32;\ntypedef unsigned long long u64;\n'
     '#define NI __attribute__((noinline))\n#define COLD __attribute__((noinline, cold))\n'
     'extern u32 ext_get(u32);\nextern void ext_note(u32, u32);\n')

FUNS = [
 ('leaf_add', 'NI u32 leaf_add(u32 a, u32 b) { return a * 3 + b; }', ['u32', 'u32'], 'u32'),
 ('leaf_div', 'NI u32 leaf_div(u32 a, u32 b) { return a / (b + 1); }', ['u32', 'u32'], 'u32'),
 ('tail_own', 'u32 tail_own(u32 a, u32 b) { if (a > b) return leaf_add(b, a); return leaf_add(a, b + 1); }', ['u32', 'u32'], 'u32'),
 ('tail_own_bad', 'u32 tail_own_bad(u32 a, u32 b) { if (a > 5) return leaf_div(a, b); return leaf_add(a, b); }', ['u32', 'u32'], 'u32'),
 ('tail_ext', 'u32 tail_ext(u32 a, u32 b) { if (a == 3) return ext_get(b); if (a == 9) return ext_get(b + a); return a ^ b; }', ['u32', 'u32'], 'u32'),
 ('tail_buf_ok', 'u32 tail_buf_ok(u32 *p, u32 n, u32 i) { if (i < n) return ext_get(p[i]); return ext_get(n); }', [{'ptr': 'u32', 'len': 1}, 'u32', 'u32'], 'u32'),
 ('tail_buf_bad', 'u32 tail_buf_bad(u32 *p, u32 n, u32 i) { if (i <= n) return ext_get(p[i]); return ext_get(n); }', [{'ptr': 'u32', 'len': 1}, 'u32', 'u32'], 'u32'),
 ('fact', 'NI u32 fact(u32 n) { if (n < 2) return 1; return n * fact(n - 1); }', ['u32'], 'u32'),
 ('fib', 'NI u32 fib(u32 n) { if (n < 2) return n; return fib(n - 1) + fib(n - 2); }', ['u32'], 'u32'),
 ('gcd', 'NI u32 gcd(u32 a, u32 b) { if (b == 0) return a; return gcd(b, a % b); }', ['u32', 'u32'], 'u32'),
 ('power', 'NI u32 power(u32 b, u32 e) { if (e == 0) return 1; u32 h = power(b, e / 2); return e & 1 ? h * h * b : h * h; }', ['u32', 'u32'], 'u32'),
 ('even', 'NI u32 odd(u32 n); NI u32 even(u32 n) { return n == 0 ? 1 : odd(n - 1) + 3; }', ['u32'], 'u32'),
 ('odd', 'NI u32 odd(u32 n) { return n == 0 ? 0 : even(n - 1) + 5; }', ['u32'], 'u32'),
 ('sum_rec', 'NI u32 sum_rec(const u32 *p, u32 n) { if (n == 0) return 0; return p[n - 1] + 7 * sum_rec(p, n - 1); }', [{'ptr': 'u32', 'len': 1}, 'u32'], 'u32'),
 ('sum_rec_bad', 'NI u32 sum_rec_bad(const u32 *p, u32 n) { if (n == 0) return p[0]; return p[n - 1] + 7 * sum_rec_bad(p, n - 1); }', [{'ptr': 'u32', 'len': 1}, 'u32'], 'u32'),
 ('bin_rec', 'NI i32 bin_rec(const u32 *p, u32 n, u32 x) { if (n == 0) return -1; u32 m = n / 2; if (p[m] == x) return m; if (p[m] < x) { i32 r = bin_rec(p + m + 1, n - m - 1, x); return r < 0 ? r : r + (i32)m + 1; } return bin_rec(p, m, x); }', [{'ptr': 'u32', 'len': 1}, 'u32', 'u32'], 'u32'),
 ('qs', 'NI void qs(u32 *p, i32 lo, i32 hi) { while (lo < hi) { u32 v = p[hi]; i32 i = lo; for (i32 j = lo; j < hi; j++) if (p[j] < v) { u32 t = p[i]; p[i] = p[j]; p[j] = t; i++; } p[hi] = p[i]; p[i] = v; qs(p, lo, i - 1); lo = i + 1; } }', None, None),
 ('div_rec_bad', 'NI u32 div_rec_bad(u32 a, u32 n) { u32 r = a / n; if (n == 0) return r; return r + div_rec_bad(a, n - 1); }', ['u32', 'u32'], 'u32'),
 ('digits', 'NI u32 digits(u32 n) { if (n < 10) return 1; return 1 + digits(n / 10) * 3; }', ['u32'], 'u32'),
 ('acker', 'NI u32 acker(u32 m, u32 n) { if (m == 0) return n + 1; if (n == 0) return acker(m - 1, 1); return acker(m - 1, acker(m, n - 1)); }', ['u32', 'u32'], 'u32'),
 ('cold_err', 'COLD static u32 fail_at(u32 c) { ext_note(c, 1); ext_note(c, 2); return ext_get(c) + c; }\nu32 cold_err(u32 a, u32 b) { u32 r = 0; if (__builtin_expect(a == b, 0)) { ext_note(a, 5); r = fail_at(a); ext_note(r, 7); __builtin_trap(); } for (u32 i = 0; i < a; i++) r = r * 3 + b; return r; }', ['u32', 'u32'], 'u32'),
 ('shared_end', 'u32 shared_end(u32 a, u32 b) { if (a < 4) goto fail; if (b < 9) goto fail; if (a == b) goto fail; a = a * b + 3; b ^= a >> 3; return a + b; fail: a ^= 0x1234567; b = b * 11 + a; b ^= b >> 7; return b * 5 + a; }', ['u32', 'u32'], 'u32'),
 ('two_entry', 'u32 two_entry(u32 a, u32 n) { u32 i = 0, r = 1; if (a & 1) goto mid; top: r = r * 5 + i; mid: r ^= a + i; i++; if (i < (n & 63)) goto top; return r; }', ['u32', 'u32'], 'u32'),
 ('two_entry_cross', 'u32 two_entry_cross(u32 a, u32 n) { u32 i = 0, r = 1, m = n & 63; if (a & 1) goto b; a: r = r * 5 + i; i++; if (i >= m) return r; b: r ^= a + i; i++; if (r & 4) goto c; if (i < m) goto a; return r + 1; c: r += 9; if (i < m) goto b; return r + 2; }', ['u32', 'u32'], 'u32'),
 ('many_exit', 'u32 many_exit(u32 a, u32 n) { u32 r = a; for (u32 i = 0; i < 100; i++) { r = r * 7 + i; if (r == n) return i; if (r > 0xf0000000u) break; if ((r & 15) == 3) return r; r ^= r >> 5; } return a - r; }', ['u32', 'u32'], 'u32'),
 ('nested_exit', 'u32 nested_exit(u32 a, u32 n) { u32 r = a; n &= 31; for (u32 i = 0; i < n; i++) { for (u32 j = i; j < n; j++) { r = r * 7 + j; if ((r & 255) == 3) goto out; } if (r & 1) continue; r += 3; } out: return r; }', ['u32', 'u32'], 'u32'),
 ('duff', 'u32 duff(u32 a, u32 n) { u32 r = a, k = (n & 63) / 8 + 1; switch (n & 7) { case 0: do { r = r * 3 + 1; case 7: r ^= r >> 3; case 6: r += 5; case 5: r ^= r << 2; case 4: r = r * 5; case 3: r -= 7; case 2: r ^= 0x55; case 1: r += a; } while (--k > 0); } return r; }', ['u32', 'u32'], 'u32'),
 ('loop_switch', 'u32 loop_switch(u32 a, u32 n) { u32 s = 0, r = a; for (u32 i = 0; i < (n & 127); i++) { switch (s) { case 0: s = r & 7; r += 3; break; case 1: r ^= i; s = 2; break; case 2: r = r * 5; s = 0; break; case 3: s = 4; r >>= 1; break; case 4: r += a; s = 5; break; case 5: s = r & 3; r ^= 77; break; case 6: return r; case 7: r = r * 9 + 1; s = 1; break; } } return r + s; }', ['u32', 'u32'], 'u32'),
]


def main():
    with open(sys.argv[1], 'w') as f:
        f.write(U + '\n'.join(t for _, t, _, _ in FUNS) + '\n')
    fs = [{'name': n, 'args': a, 'ret': r} for n, _, a, r in FUNS if a is not None]
    with open(sys.argv[1][:-2] + '.json', 'w') as f:
        json.dump({'functions': fs}, f, indent=1)


main()
