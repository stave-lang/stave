#include "c_rt.h"

typedef struct {
    uint32_t *ptr;
    size_t len;
    size_t cap;
} VecU32;

static void vpush(VecU32 *v, uint32_t x) {
    v->ptr[v->len++] = x;
}

static int vpop(VecU32 *v, uint32_t *out) {
    if (v->len == 0) {
        return 0;
    }
    *out = v->ptr[--v->len];
    return 1;
}

CARD_HOT static uint64_t hot(VecU32 *v, VecU32 *w, uint32_t reps) {
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        v->len = 0;
        w->len = 0;
        for (uint32_t i = 0; i < 512; i++) {
            vpush(v, i * 2654435761u);
            if ((i & 3u) == 3u) {
                uint32_t x = 0;
                if (vpop(v, &x)) {
                    vpush(w, x);
                }
            }
        }
        uint64_t h = 0;
        for (size_t i = 0; i < v->len; i++) {
            h += (uint64_t)v->ptr[i];
        }
        for (size_t i = 0; i < w->len; i++) {
            h ^= (uint64_t)w->ptr[i];
        }
        total = total * 31u + h;
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    static uint32_t vbuf[512];
    static uint32_t wbuf[256];
    VecU32 v = { vbuf, 0, 512 };
    VecU32 w = { wbuf, 0, 256 };
    uint32_t reps = (uint32_t)card_reps(argc, 4);
    write_u64(hot(&v, &w, reps));
    write_char('\n');
    return 0;
}
