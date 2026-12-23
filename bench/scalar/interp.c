#include "common.h"
NI static uint64_t run(const uint8_t *code, uint64_t *regs, uint32_t limit) {
  size_t pc = 0; uint64_t acc = 1; uint32_t steps = 0;
  while (steps < limit) { uint8_t op = code[pc]; size_t r = code[pc + 1] & 7; pc += 2;
    switch (op) { case 0: acc += regs[r]; break; case 1: acc ^= regs[r]; break; case 2: acc *= regs[r] | 1; break; case 3: regs[r] = acc; break;
      case 4: acc = regs[r]; break; case 5: acc >>= 3; break; case 6: acc = acc << 7 | acc >> 57; break; case 7: regs[r] += 1; break; case 8: acc = ~acc; break;
      case 9: acc -= regs[r]; break; case 10: acc |= regs[r]; break; default: pc = 0; }
    steps++; }
  return acc; }
int main(int c, char **v) {
  static uint8_t code[2050]; uint64_t s = 88172645463325252u, h = 0; uint64_t regs[8] = { 3, 5, 7, 11, 13, 17, 19, 23 };
  for (int i = 0; i < 1024; i++) { s = next(s); code[2 * i] = (uint8_t)((s >> 40) % 11); code[2 * i + 1] = (uint8_t)(s >> 20); }
  code[2048] = 11; code[2049] = 0;
  for (uint32_t r = 0; r < (c > 1 ? 1u : 400u); r++) h = h * 31 + run(code, regs, 100000);
  printf("%llu\n", (unsigned long long)h); return 0;
}
