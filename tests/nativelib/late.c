#include <stdint.h>
#include <stdio.h>

struct { uint32_t size, version; void *ctx, *fns[9]; } hooks = {.size = sizeof hooks, .version = 1};

extern uint32_t stave_set_hooks(const void *);
extern uint32_t lt_one(void);

int main(void) {
  uint32_t one = lt_one();
  uint32_t got = stave_set_hooks(&hooks);
  if (one == 1 && got == 1) return 0;
  printf("late: an export returned %u, hooks after it %u, want 1 and 1\n", one, got);
  return 1;
}
