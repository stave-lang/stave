#include "c_rt.h"

static uint64_t ray_walk(size_t sq, int32_t dr, int32_t df, uint64_t occ) {
    int32_t r = (int32_t)(sq / 8u) + dr;
    int32_t f = (int32_t)(sq % 8u) + df;
    uint64_t att = 0;
    while (r >= 0 && r < 8 && f >= 0 && f < 8) {
        uint64_t bit = 1ull << (uint32_t)(r * 8 + f);
        att |= bit;
        if ((occ & bit) != 0) break;
        r += dr;
        f += df;
    }
    return att;
}

static uint64_t rook_att(size_t sq, uint64_t occ) {
    return ray_walk(sq, 1, 0, occ)
        | ray_walk(sq, -1, 0, occ)
        | ray_walk(sq, 0, 1, occ)
        | ray_walk(sq, 0, -1, occ);
}

static uint64_t bishop_att(size_t sq, uint64_t occ) {
    return ray_walk(sq, 1, 1, occ)
        | ray_walk(sq, 1, -1, occ)
        | ray_walk(sq, -1, 1, occ)
        | ray_walk(sq, -1, -1, occ);
}

static uint64_t knight_att(size_t sq) {
    uint64_t b = 1ull << (uint32_t)sq;
    uint64_t na = 0xfefefefefefefefeull;
    uint64_t nb = 0xfcfcfcfcfcfcfcfcull;
    uint64_t ng = 0x7f7f7f7f7f7f7f7full;
    uint64_t nh = 0x3f3f3f3f3f3f3f3full;
    return ((b & na) << 15) | ((b & ng) << 17)
        | ((b & nb) << 6) | ((b & nh) << 10)
        | ((b & ng) >> 15) | ((b & na) >> 17)
        | ((b & nh) >> 6) | ((b & nb) >> 10);
}

static uint64_t popcnt64(uint64_t x) {
    x -= (x >> 1) & 0x5555555555555555ull;
    x = (x & 0x3333333333333333ull) + ((x >> 2) & 0x3333333333333333ull);
    x = (x + (x >> 4)) & 0x0f0f0f0f0f0f0f0full;
    return (x * 0x0101010101010101ull) >> 56;
}

CARD_HOT static uint64_t hot(uint64_t occ, uint32_t reps) {
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        uint64_t s = 0;
        for (size_t sq = 0; sq < 64; sq += 3) {
            uint64_t rk = rook_att(sq, occ);
            uint64_t bs = bishop_att(sq, occ);
            uint64_t kn = knight_att(sq);
            s += popcnt64(rk | bs | kn);
        }
        occ = card_rotl64(occ, 7u) ^ (s + 0x9e3779b97f4a7c15ull);
        total = total * 31u + s;
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    uint64_t occ = 0x00ff00001800ff00ull;
    uint32_t reps = (uint32_t)card_reps(argc, 20);
    write_u64(hot(occ, reps));
    write_char('\n');
    return 0;
}
