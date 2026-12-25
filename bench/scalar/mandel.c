#include "common.h"
NI static uint64_t run(uint32_t w, uint32_t h, uint32_t limit) { uint64_t total = 0; for (uint32_t y = 0; y < h; y++) for (uint32_t x = 0; x < w; x++) { double cr = 2.0 * (double)x / (double)w - 1.5, ci = 2.0 * (double)y / (double)h - 1.0, zr = 0, zi = 0; uint32_t n = 0; while (n < limit && zr * zr + zi * zi <= 4.0) { double t = zr * zr - zi * zi + cr; zi = 2.0 * zr * zi + ci; zr = t; n++; } total += n; } return total; }
int main(int c, char **v) { uint32_t d = c > 1 ? 24 : 500; printf("%llu\n", (unsigned long long)run(d, d, 200)); return 0; }
