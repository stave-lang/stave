#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

#define BASE 0x400000u
#define SPAN (1u << 23)

static uint32_t at[SPAN];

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
  struct user_regs_struct r;
  while (!ptrace(PTRACE_GETREGS, p, 0, &r)) {
    uint64_t o = r.rip - BASE;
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
