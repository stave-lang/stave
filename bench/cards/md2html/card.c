#include "c_rt.h"

typedef struct {
    uint8_t *ptr;
    size_t len;
    size_t cap;
} Buf;

static void push_bytes(Buf *out, const char *s, size_t n) {
    for (size_t i = 0; i < n; i++) {
        out->ptr[out->len++] = (uint8_t)s[i];
    }
}

static void push_escaped(Buf *out, uint8_t b) {
    if (b == 60) push_bytes(out, "&lt;", 4);
    else if (b == 62) push_bytes(out, "&gt;", 4);
    else if (b == 38) push_bytes(out, "&amp;", 5);
    else if (b == 34) push_bytes(out, "&quot;", 6);
    else out->ptr[out->len++] = b;
}

static void render_inline(const uint8_t *ln, size_t n, Buf *out) {
    size_t i = 0;
    int in_em = 0;
    int in_code = 0;
    while (i < n) {
        uint8_t b = ln[i];
        if (b == 96) {
            if (in_code) { push_bytes(out, "</code>", 7); in_code = 0; }
            else { push_bytes(out, "<code>", 6); in_code = 1; }
            i++;
        } else if (!in_code && b == 42) {
            if (in_em) { push_bytes(out, "</em>", 5); in_em = 0; }
            else { push_bytes(out, "<em>", 4); in_em = 1; }
            i++;
        } else {
            push_escaped(out, b);
            i++;
        }
    }
    if (in_code) push_bytes(out, "</code>", 7);
    if (in_em) push_bytes(out, "</em>", 5);
}

CARD_HOT static uint64_t hot(const uint8_t *src, size_t n, Buf *out, uint32_t reps) {
    uint64_t h = 14695981039346656037ull;
    for (uint32_t r = 0; r < reps; r++) {
        out->len = 0;
        size_t i = 0;
        while (i < n) {
            size_t start = i;
            while (i < n && src[i] != 10) i++;
            const uint8_t *ln = src + start;
            size_t llen = i - start;
            if (i < n) i++;
            if (llen == 0) continue;
            if (ln[0] == 35) {
                size_t lvl = 0;
                while (lvl < llen && ln[lvl] == 35) lvl++;
                size_t p = lvl;
                while (p < llen && ln[p] == 32) p++;
                push_bytes(out, "<h1>", 4);
                render_inline(ln + p, llen - p, out);
                push_bytes(out, "</h1>\n", 6);
            } else {
                push_bytes(out, "<p>", 3);
                render_inline(ln, llen, out);
                push_bytes(out, "</p>\n", 5);
            }
        }
        for (size_t k = 0; k < out->len; k++) {
            h = (h ^ (uint64_t)out->ptr[k]) * 1099511628211ull;
        }
    }
    return h ^ (uint64_t)out->len;
}

int main(int argc, char **argv) {
    (void)argv;
    static const char src[] = "# Title *em* `x < y`\nHello & welcome to \"md\" with *fast* `a > b`.\n## Sub\nAnother line <tag> & end.\n";
    static uint8_t obuf[512];
    Buf out = { obuf, 0, 512 };
    uint32_t reps = (uint32_t)card_reps(argc, 6);
    write_u64(hot((const uint8_t *)src, sizeof(src) - 1, &out, reps));
    write_char('\n');
    return 0;
}
