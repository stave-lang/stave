#include <stdint.h>
#include <stdio.h>
#include <string.h>

typedef struct stave_hooks {
  uint32_t size, version;
  void *ctx;
  void *(*alloc)(void *, size_t, size_t);
  void (*free)(void *, void *, size_t, size_t);
  void *(*realloc)(void *, void *, size_t, size_t, size_t);
  void *(*map)(void *, size_t, size_t);
  void (*unmap)(void *, void *, size_t);
  void (*panic)(void *, const uint8_t *, size_t, uint32_t);
  void (*abort)(void *);
  int32_t (*wait)(void *, uint32_t *, uint32_t, uint64_t);
  void (*wake)(void *, uint32_t *, uint32_t);
} stave_hooks;

extern uint32_t stave_set_hooks(const stave_hooks *);
extern uint64_t nl_misuse(uint32_t);

enum { WANT = 43, PAST_THE_END = 2 };

static char text[256];

static void on_panic(void *ctx, const uint8_t *p, size_t n, uint32_t kind) {
  (void)ctx;
  (void)kind;
  if (n > sizeof text - 1) n = sizeof text - 1;
  memcpy(text, p, n);
  text[n] = 0;
  char *end = strchr(text, '\n');
  if (end) *end = 0;
}

int main(void) {
  stave_hooks h;
  memset(&h, 0, sizeof h);
  h.size = sizeof h;
  h.version = 1;
  h.panic = on_panic;
  if (stave_set_hooks(&h) != 0) return 9;
  uint32_t id = 0;
  int bad = 0;
  for (;; id++) {
    text[0] = 0;
    uint64_t r = nl_misuse(id);
    if (r == PAST_THE_END) break;
    if (r != 0 || strstr(text, "Bounds at src/lib.stv") == NULL) {
      bad++;
      printf("misuse %u: returned %llu, panic `%s`\n", id, (unsigned long long)r, text);
    }
  }
  if (id != WANT) {
    printf("%u misuses, want %d\n", id, WANT);
    return 1;
  }
  return bad != 0;
}
