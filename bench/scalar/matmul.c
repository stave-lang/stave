#include "common.h"
NI static void mul(double *c, const double *a, const double *b, size_t n) {
  for (size_t i = 0; i < n; i++) for (size_t j = 0; j < n; j++) { double s = 0; for (size_t k = 0; k < n; k++) s = s + a[i * n + k] * b[k * n + j]; c[i * n + j] = s; } }
int main(int c, char **v) {
  static double a[4096], b[4096], d[4096]; double h = 0;
  for (int i = 0; i < 4096; i++) { a[i] = (i * 7) % 13; b[i] = (i * 5) % 11; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 300u); r++) { mul(d, a, b, 64); h = h + d[r & 4095]; }
  printf("%lld\n", (long long)h); return 0;
}
