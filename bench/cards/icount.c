#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#define HT_INIT_BITS 18

typedef struct {
    uint64_t pc;
    uint64_t cnt;
    uint8_t is_ldx;
} Slot;

static Slot *table = NULL;
static size_t table_cap = 0;
static size_t table_used = 0;
static unsigned table_bits = 0;

static void ht_init(unsigned bits) {
    size_t cap = (size_t)1u << bits;
    Slot *t = (Slot *)calloc(cap, sizeof(Slot));
    if (!t) {
        fprintf(stderr, "icount: out of memory\n");
        exit(2);
    }
    table = t;
    table_cap = cap;
    table_used = 0;
    table_bits = bits;
}

static void ht_grow(void) {
    unsigned new_bits = table_bits + 1u;
    if (new_bits >= (unsigned)(sizeof(size_t) * 8u)) {
        fprintf(stderr, "icount: hash table overflow\n");
        exit(2);
    }
    size_t new_cap = (size_t)1u << new_bits;
    size_t new_mask = new_cap - 1u;
    Slot *nt = (Slot *)calloc(new_cap, sizeof(Slot));
    if (!nt) {
        fprintf(stderr, "icount: out of memory\n");
        exit(2);
    }
    for (size_t i = 0; i < table_cap; i++) {
        if (table[i].cnt != 0) {
            uint64_t h = (table[i].pc * 11400714819323198485ull) >> (64u - new_bits);
            for (size_t probes = 0; probes < new_cap; probes++) {
                size_t j = (size_t)(h & new_mask);
                if (nt[j].cnt == 0) {
                    nt[j] = table[i];
                    break;
                }
                h++;
            }
        }
    }
    free(table);
    table = nt;
    table_cap = new_cap;
    table_bits = new_bits;
}

static Slot *ht_inc(uint64_t pc) {
    if (table_used + 1u > table_cap / 2u) {
        ht_grow();
    }
    size_t mask = table_cap - 1u;
    uint64_t h = (pc * 11400714819323198485ull) >> (64u - table_bits);
    for (size_t probes = 0; probes < table_cap; probes++) {
        size_t i = (size_t)(h & mask);
        if (table[i].cnt == 0) {
            table[i].pc = pc;
            table[i].cnt = 1;
            table[i].is_ldx = 0;
            table_used++;
            return &table[i];
        }
        if (table[i].pc == pc) {
            table[i].cnt++;
            return &table[i];
        }
        h++;
    }
    fprintf(stderr, "icount: hash table full\n");
    exit(2);
}

static int get_pc(pid_t pid, uint64_t *out) {
#if defined(__x86_64__)
    struct user_regs_struct r;
    if (ptrace(PTRACE_GETREGS, pid, 0, &r) != 0) {
        return -1;
    }
    *out = (uint64_t)r.rip;
    return 0;
#elif defined(__aarch64__)
    struct user_regs_struct r;
    struct iovec iov;
    iov.iov_base = &r;
    iov.iov_len = sizeof(r);
    if (ptrace(PTRACE_GETREGSET, pid, (void *)(uintptr_t)NT_PRSTATUS, &iov) != 0) {
        return -1;
    }
    *out = (uint64_t)r.pc;
    return 0;
#else
#error unsupported architecture
#endif
}

#if defined(__aarch64__)
static int peek_u32(pid_t pid, uint64_t addr, uint32_t *out) {
    uint64_t aligned = addr & ~7ull;
    errno = 0;
    long word = ptrace(PTRACE_PEEKTEXT, pid, (void *)(uintptr_t)aligned, 0);
    if (word == -1L && errno != 0) {
        return -1;
    }
    unsigned long u = (unsigned long)word;
    *out = (addr & 4ull) ? (uint32_t)(u >> 32) : (uint32_t)(u & 0xffffffffu);
    return 0;
}

static int poke_u32(pid_t pid, uint64_t addr, uint32_t val) {
    uint64_t aligned = addr & ~7ull;
    errno = 0;
    long word = ptrace(PTRACE_PEEKTEXT, pid, (void *)(uintptr_t)aligned, 0);
    if (word == -1L && errno != 0) {
        return -1;
    }
    unsigned long u = (unsigned long)word;
    if (addr & 4ull) {
        u = (u & 0x00000000fffffffful) | ((unsigned long)val << 32);
    } else {
        u = (u & 0xffffffff00000000ul) | (unsigned long)val;
    }
    return ptrace(PTRACE_POKETEXT, pid, (void *)(uintptr_t)aligned, (void *)u) == 0 ? 0 : -1;
}

static int64_t sext(uint64_t v, unsigned bits) {
    uint64_t m = 1ull << (bits - 1u);
    return (int64_t)((v ^ m) - m);
}

static int cond_branch_target(uint64_t pc, uint32_t insn, uint64_t *tgt) {
    if ((insn & 0xff000010u) == 0x54000000u || (insn & 0x7e000000u) == 0x34000000u) {
        *tgt = (uint64_t)((int64_t)pc + (sext((insn >> 5) & 0x7ffffu, 19) << 2));
        return 1;
    }
    if ((insn & 0x7e000000u) == 0x36000000u) {
        *tgt = (uint64_t)((int64_t)pc + (sext((insn >> 5) & 0x3fffu, 14) << 2));
        return 1;
    }
    return 0;
}

static int step_a64_atomic(pid_t pid, uint64_t start_pc, int *st, uint64_t *total) {
    uint32_t first = 0;
    if (peek_u32(pid, start_pc, &first) != 0) {
        return 0;
    }
    if ((first & 0x3fc00000u) != 0x08400000u) {
        return 0;
    }
    uint64_t bps[8];
    uint64_t br_end[8];
    size_t nbps = 0;
    uint64_t stx_pc = 0;
    for (size_t k = 1; k <= 16; k++) {
        uint64_t cur = start_pc + (uint64_t)(k * 4u);
        uint32_t insn = 0;
        if (peek_u32(pid, cur, &insn) != 0) {
            return 0;
        }
        if ((insn & 0x3fc00000u) == 0x08000000u) {
            stx_pc = cur;
            break;
        }
        uint64_t tgt = 0;
        if (cond_branch_target(cur, insn, &tgt)) {
            if (nbps >= 7) {
                return 0;
            }
            bps[nbps] = tgt;
            br_end[nbps] = cur;
            nbps++;
        }
    }
    if (stx_pc == 0) {
        return 0;
    }
    uint64_t br_pc = stx_pc + 4u;
    uint32_t br_insn = 0;
    uint64_t br_tgt = 0;
    if (peek_u32(pid, br_pc, &br_insn) != 0 || !cond_branch_target(br_pc, br_insn, &br_tgt) || br_tgt != start_pc) {
        return 0;
    }
    uint64_t fall_pc = br_pc + 4u;
    uint64_t ubps[8];
    uint32_t usaved[8];
    size_t nubps = 0;
    ubps[nubps++] = fall_pc;
    for (size_t i = 0; i < nbps; i++) {
        if (bps[i] > start_pc && bps[i] <= br_pc) {
            return 0;
        }
        int dup = 0;
        for (size_t j = 0; j < nubps; j++) {
            if (ubps[j] == bps[i]) {
                dup = 1;
                break;
            }
        }
        if (!dup) {
            ubps[nubps++] = bps[i];
        }
    }
    for (size_t i = 0; i < nubps; i++) {
        if (peek_u32(pid, ubps[i], &usaved[i]) != 0) {
            return 0;
        }
    }
    for (size_t i = 0; i < nubps; i++) {
        if (poke_u32(pid, ubps[i], 0xd4200000u) != 0) {
            for (size_t j = 0; j < i; j++) {
                poke_u32(pid, ubps[j], usaved[j]);
            }
            return 0;
        }
    }
    int ok = 0;
    if (ptrace(PTRACE_CONT, pid, 0, 0) == 0 && waitpid(pid, st, 0) >= 0) {
        ok = 1;
    }
    for (size_t i = 0; i < nubps; i++) {
        poke_u32(pid, ubps[i], usaved[i]);
    }
    if (!ok || !WIFSTOPPED(*st) || WSTOPSIG(*st) != SIGTRAP) {
        return -1;
    }
    uint64_t after_pc = 0;
    if (get_pc(pid, &after_pc) != 0) {
        return -1;
    }
    uint64_t last_pc = br_pc;
    if (after_pc != fall_pc) {
        for (size_t i = 0; i < nbps; i++) {
            if (bps[i] == after_pc) {
                last_pc = br_end[i];
                break;
            }
        }
    }
    for (uint64_t p = start_pc + 4u; p <= last_pc; p += 4u) {
        ht_inc(p);
        (*total)++;
    }
    return 1;
}
#endif

int main(int argc, char **argv) {
    const char *out_path = NULL;
    int pin_cpu = -1;
    int ai = 1;
    while (ai + 1 < argc) {
        if (strcmp(argv[ai], "-o") == 0) {
            out_path = argv[ai + 1];
            ai += 2;
        } else if (strcmp(argv[ai], "-c") == 0) {
            pin_cpu = atoi(argv[ai + 1]);
            ai += 2;
        } else {
            break;
        }
    }
    if (ai < argc && strcmp(argv[ai], "--") == 0) {
        ai++;
    }
    if (ai >= argc) {
        fprintf(stderr, "usage: icount [-o FILE] [-c CPU] [--] EXE [ARGS...]\n");
        return 2;
    }
    if (pin_cpu < 0) {
        pin_cpu = sched_getcpu();
    }
    if (pin_cpu >= 0 && pin_cpu < CPU_SETSIZE) {
        cpu_set_t set;
        CPU_ZERO(&set);
        CPU_SET(pin_cpu, &set);
        sched_setaffinity(0, sizeof(set), &set);
    }
    pid_t pid = fork();
    if (pid < 0) {
        perror("fork");
        return 2;
    }
    if (pid == 0) {
        if (ptrace(PTRACE_TRACEME, 0, 0, 0) != 0) {
            _exit(127);
        }
        execv(argv[ai], argv + ai);
        _exit(127);
    }
    int st = 0;
    if (waitpid(pid, &st, 0) < 0) {
        perror("waitpid");
        return 2;
    }
    ht_init(HT_INIT_BITS);
    uint64_t total = 0;
    while (WIFSTOPPED(st)) {
        uint64_t pc = 0;
        if (get_pc(pid, &pc) != 0) {
            break;
        }
        Slot *slot = ht_inc(pc);
        total++;
#if defined(__aarch64__)
        if (slot->is_ldx == 0) {
            uint32_t first = 0;
            if (peek_u32(pid, pc, &first) == 0 && (first & 0x3fc00000u) == 0x08400000u) {
                slot->is_ldx = 2;
            } else {
                slot->is_ldx = 1;
            }
        }
        if (slot->is_ldx == 2) {
            int at = step_a64_atomic(pid, pc, &st, &total);
            if (at < 0) {
                break;
            }
            if (at > 0) {
                continue;
            }
        }
#else
        (void)slot;
#endif
        if (ptrace(PTRACE_SINGLESTEP, pid, 0, 0) != 0) {
            break;
        }
        if (waitpid(pid, &st, 0) < 0) {
            break;
        }
    }
    int exit_code = 0;
    if (WIFEXITED(st)) {
        exit_code = WEXITSTATUS(st);
    } else if (WIFSIGNALED(st)) {
        exit_code = 128 + WTERMSIG(st);
    }
    FILE *fp = out_path ? fopen(out_path, "w") : stderr;
    if (!fp) {
        perror("fopen");
        return 2;
    }
    fprintf(fp, "total %llu\n", (unsigned long long)total);
    for (size_t i = 0; i < table_cap; i++) {
        if (table[i].cnt != 0) {
            fprintf(fp, "%llx %llu\n", (unsigned long long)table[i].pc, (unsigned long long)table[i].cnt);
        }
    }
    if (out_path) {
        fclose(fp);
    }
    free(table);
    return exit_code;
}
