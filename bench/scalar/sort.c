#include "common.h"
static void sift(uint32_t *xs, size_t start, size_t end) { size_t root = start; while (root * 2 + 1 < end) { size_t child = root * 2 + 1; if (child + 1 < end && xs[child] < xs[child + 1]) child++; if (xs[root] >= xs[child]) return; uint32_t t = xs[root]; xs[root] = xs[child]; xs[child] = t; root = child; } }
NI static void heap(uint32_t *xs, size_t n) { size_t i = n / 2; while (i > 0) { i--; sift(xs, i, n); } size_t e = n; while (e > 1) { e--; uint32_t t = xs[0]; xs[0] = xs[e]; xs[e] = t; sift(xs, 0, e); } }
NI static void insertion(uint32_t *xs, size_t n) { for (size_t i = 1; i < n; i++) { uint32_t x = xs[i]; size_t j = i; while (j > 0 && xs[j - 1] > x) { xs[j] = xs[j - 1]; j--; } xs[j] = x; } }
int main(int c, char **v) { static uint32_t a[16384], b[1024]; uint64_t s = 88172645463325252u, h = 0;
  for (uint32_t r = 0; r < (c > 1 ? 1u : 60u); r++) { for (int i = 0; i < 16384; i++) { s = next(s); a[i] = (uint32_t)(s >> 32); } heap(a, 16384); for (int i = 0; i < 1024; i++) { s = next(s); b[i] = (uint32_t)(s >> 32); } insertion(b, 1024); h = h * 31 + a[77] + b[78]; }
  printf("%llu\n", (unsigned long long)h); return 0; }
