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

#define HT_BITS 18
#define HT_SIZE (1u << HT_BITS)
#define HT_MASK (HT_SIZE - 1u)

typedef struct {
    uint64_t pc;
    uint64_t cnt;
} Slot;

static Slot table[HT_SIZE];

static void ht_inc(uint64_t pc) {
    uint64_t h = (pc * 11400714819323198485ull) >> (64 - HT_BITS);
    while (1) {
        size_t i = (size_t)(h & HT_MASK);
        if (table[i].cnt == 0) {
            table[i].pc = pc;
            table[i].cnt = 1;
            return;
        }
        if (table[i].pc == pc) {
            table[i].cnt++;
            return;
        }
        h++;
    }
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
    for (size_t i = 0; i < HT_SIZE; i++) {
        if (table[i].cnt != 0) {
            fprintf(fp, "%llx %llu\n", (unsigned long long)table[i].pc, (unsigned long long)table[i].cnt);
        }
    }
    if (out_path) {
        fclose(fp);
    }
    return exit_code;
}
