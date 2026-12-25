#ifndef CARD_C_RT_H
#define CARD_C_RT_H

#include <stddef.h>
#include <stdint.h>

#if defined(__clang__)
#define CARD_HOT __attribute__((noinline, used))
#else
#define CARD_HOT __attribute__((noipa, used))
#endif

static inline int64_t card_sys_write(int fd, const void *buf, size_t len) {
#if defined(__aarch64__)
    register int64_t x0 __asm__("x0") = (int64_t)fd;
    register const void *x1 __asm__("x1") = buf;
    register size_t x2 __asm__("x2") = len;
    register int64_t x8 __asm__("x8") = 64;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory", "cc");
    return x0;
#elif defined(__x86_64__)
    int64_t ret;
    __asm__ volatile("syscall"
                     : "=a"(ret)
                     : "a"(1), "D"(fd), "S"(buf), "d"(len)
                     : "rcx", "r11", "memory");
    return ret;
#else
#error unsupported architecture
#endif
}

static inline void card_sys_exit(int code) {
#if defined(__aarch64__)
    register int64_t x0 __asm__("x0") = (int64_t)code;
    register int64_t x8 __asm__("x8") = 94;
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8) : "memory");
#elif defined(__x86_64__)
    __asm__ volatile("syscall" : : "a"(231), "D"(code) : "rcx", "r11", "memory");
#else
#error unsupported architecture
#endif
    __builtin_unreachable();
}

static inline void sys_write(int fd, const void *buf, size_t len) {
    const uint8_t *p = (const uint8_t *)buf;
    while (len > 0) {
        int64_t n = card_sys_write(fd, p, len);
        if (n <= 0) {
            break;
        }
        p += (size_t)n;
        len -= (size_t)n;
    }
}

static inline void sys_exit(int code) {
    card_sys_exit(code);
}

static inline void write_str(const char *s) {
    size_t n = 0;
    while (s[n] != '\0') {
        n++;
    }
    sys_write(1, s, n);
}

static inline void write_char(char c) {
    sys_write(1, &c, 1);
}

static inline void write_u64(uint64_t v) {
    char buf[32];
    size_t i = sizeof(buf);
    if (v == 0) {
        buf[--i] = '0';
    } else {
        while (v > 0) {
            buf[--i] = (char)('0' + (v % 10u));
            v /= 10u;
        }
    }
    sys_write(1, buf + i, sizeof(buf) - i);
}

static inline void write_i64(int64_t v) {
    if (v < 0) {
        write_char('-');
        write_u64((uint64_t)(-(v + 1)) + 1u);
    } else {
        write_u64((uint64_t)v);
    }
}

static inline void write_hex(uint64_t v) {
    static const char d[] = "0123456789abcdef";
    char buf[16];
    size_t i = sizeof(buf);
    if (v == 0) {
        buf[--i] = '0';
    } else {
        while (v > 0) {
            buf[--i] = d[v & 15u];
            v >>= 4;
        }
    }
    sys_write(1, buf + i, sizeof(buf) - i);
}

static inline int card_reps(int argc, int base) {
    volatile int c = argc;
    return c > 1 ? 1 : base;
}

static inline uint64_t card_next(uint64_t x) {
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return x;
}

static inline uint32_t card_rotl32(uint32_t x, unsigned r) {
    r &= 31u;
    return r == 0 ? x : (x << r) | (x >> (32u - r));
}

static inline uint32_t card_rotr32(uint32_t x, unsigned r) {
    r &= 31u;
    return r == 0 ? x : (x >> r) | (x << (32u - r));
}

static inline uint64_t card_rotl64(uint64_t x, unsigned r) {
    r &= 63u;
    return r == 0 ? x : (x << r) | (x >> (64u - r));
}

static inline uint64_t card_rotr64(uint64_t x, unsigned r) {
    r &= 63u;
    return r == 0 ? x : (x >> r) | (x << (64u - r));
}

__attribute__((used))
void *memcpy(void *dst, const void *src, size_t n) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    const volatile uint8_t *s = (const volatile uint8_t *)src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
    }
    return dst;
}

__attribute__((used))
void *memset(void *dst, int c, size_t n) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    uint8_t b = (uint8_t)c;
    for (size_t i = 0; i < n; i++) {
        d[i] = b;
    }
    return dst;
}

__attribute__((used))
void *memmove(void *dst, const void *src, size_t n) {
    volatile uint8_t *d = (volatile uint8_t *)dst;
    const volatile uint8_t *s = (const volatile uint8_t *)src;
    if ((uintptr_t)d < (uintptr_t)s) {
        for (size_t i = 0; i < n; i++) {
            d[i] = s[i];
        }
    } else if ((uintptr_t)d > (uintptr_t)s) {
        for (size_t i = n; i > 0; i--) {
            d[i - 1] = s[i - 1];
        }
    }
    return dst;
}

__attribute__((used))
int memcmp(const void *a, const void *b, size_t n) {
    const volatile uint8_t *pa = (const volatile uint8_t *)a;
    const volatile uint8_t *pb = (const volatile uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) {
            return (int)pa[i] - (int)pb[i];
        }
    }
    return 0;
}

#if defined(__aarch64__)
__asm__(
    ".text\n"
    ".global _start\n"
    ".type _start, %function\n"
    "_start:\n"
    "mov x29, #0\n"
    "mov x30, #0\n"
    "ldr x0, [sp]\n"
    "add x1, sp, #8\n"
    "bl main\n"
    "mov x8, #94\n"
    "svc #0\n"
);
#elif defined(__x86_64__)
__asm__(
    ".text\n"
    ".global _start\n"
    ".type _start, @function\n"
    "_start:\n"
    "xor %rbp, %rbp\n"
    "mov (%rsp), %rdi\n"
    "lea 8(%rsp), %rsi\n"
    "and $-16, %rsp\n"
    "call main\n"
    "mov %eax, %edi\n"
    "mov $231, %eax\n"
    "syscall\n"
);
#endif

#endif
