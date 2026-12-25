#include "c_rt.h"

#define ST_SPLIT 0u
#define ST_LIT 1u
#define ST_RANGE 2u
#define ST_MATCH 3u

typedef struct {
    uint8_t op;
    uint8_t a;
    uint8_t b;
    uint8_t pad;
    uint32_t out1;
    uint32_t out2;
} Inst;

static uint64_t step_match(const Inst *prog, size_t n, const uint8_t *text, size_t tlen) {
    uint8_t cur[16];
    uint8_t nxt[16];
    uint64_t hits = 0;
    size_t i = 0;
    while (i < tlen) {
        for (size_t s = 0; s < n; s++) cur[s] = 0;
        size_t j = i;
        int matched = 0;
        cur[0] = 1;
        while (j <= tlen) {
            int changed = 1;
            while (changed) {
                changed = 0;
                for (size_t s = 0; s < n; s++) {
                    if (cur[s] && prog[s].op == ST_SPLIT) {
                        size_t o1 = prog[s].out1;
                        size_t o2 = prog[s].out2;
                        if (!cur[o1]) { cur[o1] = 1; changed = 1; }
                        if (!cur[o2]) { cur[o2] = 1; changed = 1; }
                    }
                }
            }
            if (cur[n - 1]) {
                matched = 1;
                break;
            }
            if (j >= tlen) break;
            uint8_t ch = text[j];
            if (ch == 10) break;
            for (size_t s = 0; s < n; s++) nxt[s] = 0;
            int any = 0;
            for (size_t s = 0; s < n; s++) {
                if (cur[s]) {
                    uint8_t op = prog[s].op;
                    if (op == ST_LIT && ch == prog[s].a) {
                        nxt[prog[s].out1] = 1;
                        any = 1;
                    } else if (op == ST_RANGE && ch >= prog[s].a && ch <= prog[s].b) {
                        nxt[prog[s].out1] = 1;
                        any = 1;
                    }
                }
            }
            if (!any) break;
            for (size_t s = 0; s < n; s++) cur[s] = nxt[s];
            j++;
        }
        if (matched) {
            hits = hits * 31u + (uint64_t)i + 1u;
        }
        i++;
    }
    return hits;
}

CARD_HOT static uint64_t hot(const Inst *prog, size_t n, const uint8_t *text, size_t tlen, uint32_t reps) {
    uint64_t h = 0;
    for (uint32_t r = 0; r < reps; r++) {
        h = h * 131u + step_match(prog, n, text, tlen);
    }
    return h;
}

int main(int argc, char **argv) {
    (void)argv;
    static const Inst prog[6] = {
        { ST_SPLIT, 0, 0, 0, 1, 2 },
        { ST_LIT, 102, 0, 0, 3, 0 },
        { ST_LIT, 98, 0, 0, 3, 0 },
        { ST_RANGE, 48, 57, 0, 4, 0 },
        { ST_SPLIT, 0, 0, 0, 3, 5 },
        { ST_MATCH, 0, 0, 0, 0, 0 },
    };
    static const char pat[] = "xx f123 bar b9 z0 a1 f77 b420 q\n";
    size_t plen = sizeof(pat) - 1;
    static uint8_t text[256];
    size_t pos = 0;
    for (size_t k = 0; k < 6; k++) {
        for (size_t j = 0; j < plen; j++) text[pos++] = (uint8_t)pat[j];
    }
    uint32_t reps = (uint32_t)card_reps(argc, 2);
    write_u64(hot(prog, 6, text, pos, reps));
    write_char('\n');
    return 0;
}
