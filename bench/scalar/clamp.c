#include "common.h"
NI static void run(uint8_t *out, const int32_t *xs, size_t n) {
  for (size_t i = 0; i < n; i++) { int32_t v = (int32_t)((uint32_t)xs[i] + 128u); out[i] = (uint8_t)(v < 0 ? 0 : v > 255 ? 255 : v); }
}
int main(int c, char **v) {
  static int32_t xs[4096]; static uint8_t out[4096]; uint64_t s = 88172645463325252u, h = 0;
  for (int i = 0; i < 4096; i++) { s = next(s); xs[i] = ((int32_t)(s >> 40) & 1023) - 512; }
  for (uint32_t r = 0; r < (c > 1 ? 1u : 6000u); r++) { run(out, xs, 4096); h = h * 31 + out[r & 4095]; }
  printf("%llu\n", (unsigned long long)h); return 0;
}
