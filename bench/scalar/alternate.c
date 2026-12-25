#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int c, char **v) {
  if (c < 3) {
    fprintf(stderr, "usage: alternate ROUNDS PROGRAM...\n");
    return 2;
  }
  int rounds = atoi(v[1]), k = c - 2;
  double *best = malloc(sizeof(double) * k);
  for (int i = 0; i < k; i++) best[i] = 1e9;
  for (int r = 0; r < rounds; r++) {
    for (int j = 0; j < k; j++) {
      int i = (r & 1) ? k - 1 - j : j;
      pid_t p = fork();
      if (p == 0) {
        int f = open("/dev/null", O_WRONLY);
        dup2(f, 1);
        execl(v[2 + i], v[2 + i], (char *)0);
        _exit(127);
      }
      int st;
      struct rusage u;
      wait4(p, &st, 0, &u);
      if (!WIFEXITED(st) || WEXITSTATUS(st) != 0) {
        fprintf(stderr, "alternate: %s failed\n", v[2 + i]);
        return 1;
      }
      double t = u.ru_utime.tv_sec * 1e3 + u.ru_utime.tv_usec / 1e3;
      if (t < best[i]) best[i] = t;
    }
  }
  for (int i = 0; i < k; i++) printf("%.1f%s", best[i], i + 1 < k ? " " : "\n");
  return 0;
}
