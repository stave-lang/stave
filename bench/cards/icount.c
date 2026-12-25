#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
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

static void ht_inc(uint64_t pc) {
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
            table_used++;
            return;
        }
        if (table[i].pc == pc) {
            table[i].cnt++;
            return;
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
    struct user_pt_regs r;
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

int main(int argc, char **argv) {
    const char *out_path = NULL;
    int ai = 1;
    if (ai + 1 < argc && strcmp(argv[ai], "-o") == 0) {
        out_path = argv[ai + 1];
        ai += 2;
    }
    if (ai < argc && strcmp(argv[ai], "--") == 0) {
        ai++;
    }
    if (ai >= argc) {
        fprintf(stderr, "usage: icount [-o FILE] [--] EXE [ARGS...]\n");
        return 2;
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
        ht_inc(pc);
        total++;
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
