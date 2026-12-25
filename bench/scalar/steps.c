#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>
#if defined(__aarch64__)
#include <elf.h>
#include <sys/uio.h>
#endif

#define BASE 0x400000u
#define SPAN (1u << 23)

static uint32_t at[SPAN];

static int read_pc(pid_t p, uint64_t *pc) {
#if defined(__aarch64__)
  struct user_regs_struct r;
  struct iovec iov = { .iov_base = &r, .iov_len = sizeof(r) };
  if (ptrace(PTRACE_GETREGSET, p, (void *)(uintptr_t)NT_PRSTATUS, &iov)) return -1;
  *pc = r.pc;
  return 0;
#else
  struct user_regs_struct r;
  if (ptrace(PTRACE_GETREGS, p, 0, &r)) return -1;
  *pc = r.rip;
  return 0;
#endif
}

int main(int c, char **v) {
  if (c < 2) {
    fprintf(stderr, "usage: steps PROGRAM [ARG]...\n");
    return 2;
  }
  uint64_t n = 0, outside = 0;
  pid_t p = fork();
  if (p == 0) {
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    execv(v[1], v + 1);
    _exit(127);
  }
  int st;
  waitpid(p, &st, 0);
  uint64_t pc = 0;
  while (!read_pc(p, &pc)) {
    uint64_t o = pc - BASE;
    if (o < SPAN) at[o]++;
    else outside++;
    n++;
    if (ptrace(PTRACE_SINGLESTEP, p, 0, 0)) break;
    waitpid(p, &st, 0);
    if (WIFEXITED(st) || WIFSIGNALED(st)) break;
  }
  printf("steps %llu outside %llu\n", (unsigned long long)n, (unsigned long long)outside);
  for (uint32_t i = 0; i < SPAN; i++)
    if (at[i]) printf("%x %u\n", BASE + i, at[i]);
  return 0;
}
