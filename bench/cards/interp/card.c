#include "c_rt.h"

CARD_HOT static uint64_t hot(const uint8_t *code, uint64_t regs[8], uint32_t limit) {
    size_t pc = 0;
    uint64_t acc = 1;
    uint32_t steps = 0;
    while (steps < limit) {
        uint8_t op = code[pc];
        size_t r = (size_t)(code[pc + 1] & 7u);
        pc += 2;
        switch (op) {
            case 0: acc += regs[r]; break;
            case 1: acc ^= regs[r]; break;
            case 2: acc *= (regs[r] | 1ull); break;
            case 3: regs[r] = acc; break;
            case 4: acc = regs[r]; break;
            case 5: acc >>= 3; break;
            case 6: acc = card_rotl64(acc, 7u); break;
            case 7: regs[r] += 1ull; break;
            case 8: acc = ~acc; break;
            case 9: acc -= regs[r]; break;
            case 10: acc |= regs[r]; break;
            default: pc = 0; break;
        }
        steps++;
    }
    return acc;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint8_t code[514];
    uint64_t s = 88172645463325252ull;
    for (size_t i = 0; i < 256; i++) {
        s = card_next(s);
        code[i * 2] = (uint8_t)((s >> 40) % 11u);
        code[i * 2 + 1] = (uint8_t)(s >> 20);
    }
    code[512] = 11u;
    code[513] = 0u;
    uint64_t regs[8] = {3, 5, 7, 11, 13, 17, 19, 23};
    uint32_t limit = card_reps(argc, 2) > 1 ? 3000u : 64u;
    write_u64(hot(code, regs, limit));
    write_char('\n');
    return 0;
}
