#include "common.h"
NI static int run(size_t n, uint32_t *bo) { uint8_t p[16] = { 0 }, q[16] = { 0 }, c[16] = { 0 }; for (size_t i = 0; i < n; i++) p[i] = (uint8_t)i; int sum = 0; uint32_t best = 0; size_t r = n; int odd = 0;
  for (;;) { while (r != 1) { c[r - 1] = (uint8_t)r; r--; } for (size_t i = 0; i < n; i++) q[i] = p[i]; uint32_t flips = 0; size_t k = q[0];
    while (k != 0) { size_t i = 0, j = k; while (i < j) { uint8_t t = q[i]; q[i] = q[j]; q[j] = t; i++; j--; } flips++; k = q[0]; }
    if (flips > best) best = flips; if (odd) sum -= (int)flips; else sum += (int)flips;
    for (;;) { if (r == n) { *bo = best; return sum; } uint8_t first = p[0]; for (size_t i = 0; i < r; i++) p[i] = p[i + 1]; p[r] = first; c[r]--; if (c[r] > 0) break; r++; }
    odd = !odd; } }
int main(int c, char **v) { uint32_t b; int a = run(c > 1 ? 6 : 9, &b); printf("%d %u\n", a, b); return 0; }
