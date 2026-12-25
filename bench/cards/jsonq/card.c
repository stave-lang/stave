#include "c_rt.h"

static int is_ws(uint8_t b) {
    return b == 32 || b == 9 || b == 10 || b == 13;
}

static int is_digit(uint8_t b) {
    return b >= 48 && b <= 57;
}

CARD_HOT static uint64_t hot(const uint8_t *src, size_t n, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    for (uint32_t r = 0; r < reps; r++) {
        size_t i = 0;
        uint64_t toks = 0;
        int64_t sum = 0;
        while (i < n) {
            while (i < n && is_ws(src[i])) i++;
            if (i >= n) break;
            uint8_t b = src[i];
            if (b == 34) {
                i++;
                uint64_t sh = 0;
                while (i < n && src[i] != 34) {
                    if (src[i] == 92 && i + 1 < n) i++;
                    sh = (sh ^ (uint64_t)src[i]) * 1099511628211ull;
                    i++;
                }
                if (i < n) i++;
                h ^= sh;
                toks++;
            } else if (b == 45 || is_digit(b)) {
                int neg = 0;
                if (b == 45) {
                    neg = 1;
                    i++;
                }
                int64_t v = 0;
                while (i < n && is_digit(src[i])) {
                    v = (int64_t)((uint64_t)v * 10u + (uint64_t)(src[i] - 48));
                    i++;
                }
                if (neg) v = (int64_t)(0u - (uint64_t)v);
                sum = (int64_t)((uint64_t)sum + (uint64_t)v);
                toks++;
            } else if (b >= 97 && b <= 122) {
                uint64_t kh = 0;
                while (i < n && src[i] >= 97 && src[i] <= 122) {
                    kh = kh * 31u + (uint64_t)src[i];
                    i++;
                }
                h += kh;
                toks++;
            } else {
                h = (h ^ (uint64_t)b) * 1099511628211ull;
                i++;
                toks++;
            }
        }
        h = h ^ toks ^ (uint64_t)sum;
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static const char chunk[] = "{\"id\":12345,\"name\":\"alpha\",\"ok\":true,\"vals\":[10,-20,300,4096],\"n\":null},";
    size_t clen = sizeof(chunk) - 1;
    static uint8_t src[600];
    size_t pos = 0;
    src[pos++] = '[';
    for (size_t k = 0; k < 6; k++) {
        for (size_t j = 0; j < clen; j++) src[pos++] = (uint8_t)chunk[j];
    }
    src[pos++] = '0';
    src[pos++] = ']';
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot(src, pos, reps));
    write_char('\n');
    return 0;
}
