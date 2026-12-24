#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "input.h"

#define REPS 8u

static const uint32_t K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static uint32_t load_be32(const unsigned char *b, size_t off) {
    return ((uint32_t)b[off] << 24)
        | ((uint32_t)b[off + 1] << 16)
        | ((uint32_t)b[off + 2] << 8)
        | (uint32_t)b[off + 3];
}

static void sha256_compress(uint32_t state[8], const unsigned char *block) {
    uint32_t w[64];
    for (size_t i = 0; i < 16; i++) {
        w[i] = load_be32(block, i * 4);
    }
    for (size_t i = 16; i < 64; i++) {
        uint32_t x0 = w[i - 15];
        uint32_t s0 = ((x0 >> 7) | (x0 << 25)) ^ ((x0 >> 18) | (x0 << 14)) ^ (x0 >> 3);
        uint32_t x1 = w[i - 2];
        uint32_t s1 = ((x1 >> 17) | (x1 << 15)) ^ ((x1 >> 19) | (x1 << 13)) ^ (x1 >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];
    for (size_t i = 0; i < 64; i++) {
        uint32_t s1 = ((e >> 6) | (e << 26)) ^ ((e >> 11) | (e << 21)) ^ ((e >> 25) | (e << 7));
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + K[i] + w[i];
        uint32_t s0 = ((a >> 2) | (a << 30)) ^ ((a >> 13) | (a << 19)) ^ ((a >> 22) | (a << 10));
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

static uint64_t sha256_run(const unsigned char *data, size_t len, size_t reps) {
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    unsigned char buf[64];
    size_t buf_len = 0;
    uint64_t total_bytes = 0;
    for (size_t r = 0; r < reps; r++) {
        size_t off = 0;
        while (off < len) {
            if (buf_len == 0 && off + 64 <= len) {
                sha256_compress(state, data + off);
                off += 64;
                total_bytes += 64;
            } else {
                buf[buf_len++] = data[off++];
                total_bytes += 1;
                if (buf_len == 64) {
                    sha256_compress(state, buf);
                    buf_len = 0;
                }
            }
        }
    }
    buf[buf_len++] = 0x80u;
    if (buf_len > 56) {
        while (buf_len < 64) {
            buf[buf_len++] = 0;
        }
        sha256_compress(state, buf);
        buf_len = 0;
    }
    while (buf_len < 56) {
        buf[buf_len++] = 0;
    }
    uint64_t bits = total_bytes << 3;
    for (size_t i = 0; i < 8; i++) {
        buf[56 + i] = (unsigned char)(bits >> ((7 - i) * 8));
    }
    sha256_compress(state, buf);
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t i = 0; i < 8; i++) {
        h = (h ^ (uint64_t)state[i]) * UINT64_C(1099511628211);
    }
    return h;
}

int main(void) {
    uint64_t h = sha256_run(INPUT, INPUT_LEN, REPS);
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
