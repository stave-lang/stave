#include "c_rt.h"

static uint8_t ascii_lower(uint8_t b) {
    return (b >= 65 && b <= 90) ? (uint8_t)(b + 32) : b;
}

static int eq_ci(const uint8_t *a, size_t al, const uint8_t *b, size_t bl) {
    if (al != bl) return 0;
    for (size_t i = 0; i < al; i++) {
        if (ascii_lower(a[i]) != ascii_lower(b[i])) return 0;
    }
    return 1;
}

static uint64_t hash_bytes(const uint8_t *b, size_t len, uint64_t h) {
    for (size_t i = 0; i < len; i++) {
        h = (h ^ (uint64_t)b[i]) * 1099511628211ull;
    }
    return h;
}

static uint64_t parse_one(const uint8_t *buf, size_t n) {
    static const uint8_t host_k[] = "host";
    static const uint8_t cl_k[] = "content-length";
    size_t pos = 0;
    uint64_t h = 14695981039346656037ull;
    size_t sp1 = 0;
    while (sp1 < n && buf[sp1] != 32) sp1++;
    h = hash_bytes(buf, sp1, h);
    pos = sp1 + 1;
    size_t sp2 = pos;
    while (sp2 < n && buf[sp2] != 32) sp2++;
    h = hash_bytes(buf + pos, sp2 - pos, h);
    pos = sp2;
    while (pos + 1 < n) {
        if (buf[pos] == 13 && buf[pos + 1] == 10) {
            pos += 2;
            break;
        }
        pos++;
    }
    uint64_t hdrs = 0;
    uint64_t cl = 0;
    while (pos + 1 < n) {
        if (buf[pos] == 13 && buf[pos + 1] == 10) break;
        size_t lstart = pos;
        size_t colon = n;
        size_t lend = pos;
        while (lend + 1 < n) {
            if (buf[lend] == 13 && buf[lend + 1] == 10) break;
            if (colon == n && buf[lend] == 58) colon = lend;
            lend++;
        }
        if (colon < lend) {
            const uint8_t *name = buf + lstart;
            size_t nlen = colon - lstart;
            size_t vstart = colon + 1;
            while (vstart < lend && (buf[vstart] == 32 || buf[vstart] == 9)) vstart++;
            const uint8_t *val = buf + vstart;
            size_t vlen = lend - vstart;
            h = hash_bytes(name, nlen, h);
            h = hash_bytes(val, vlen, h);
            if (eq_ci(name, nlen, host_k, 4)) {
                hdrs += 100u;
            } else if (eq_ci(name, nlen, cl_k, 14)) {
                uint64_t v = 0;
                for (size_t k = 0; k < vlen; k++) {
                    if (val[k] >= 48 && val[k] <= 57) {
                        v = v * 10u + (uint64_t)(val[k] - 48);
                    }
                }
                cl = v;
            }
            hdrs++;
        }
        pos = lend + 2;
    }
    return h ^ hdrs ^ cl;
}

CARD_HOT static uint64_t hot(const uint8_t *buf, size_t n, uint32_t reps) {
    uint64_t total = 0;
    for (uint32_t r = 0; r < reps; r++) {
        total = total * 31u + parse_one(buf, n);
    }
    return total;
}

int main(int argc, char **argv) {
    (void)argv;
    static const char req[] =
        "GET /assets/app.js?v=42 HTTP/1.1\r\nHost: example.local\r\nUser-Agent: bench/1.0\r\nAccept: */*\r\nConnection: keep-alive\r\nContent-Length: 1024\r\n\r\n";
    uint32_t reps = (uint32_t)card_reps(argc, 16);
    write_u64(hot((const uint8_t *)req, sizeof(req) - 1, reps));
    write_char('\n');
    return 0;
}
