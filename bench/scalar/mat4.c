#include "common.h"
typedef struct { float m[16]; } M4;
NI static M4 mul(M4 a, M4 b) { M4 r; memset(&r, 0, sizeof r); for (size_t i = 0; i < 4; i++) for (size_t j = 0; j < 4; j++) { float s = 0; for (size_t k = 0; k < 4; k++) s = s + a.m[i * 4 + k] * b.m[k * 4 + j]; r.m[i * 4 + j] = s; } return r; }
int main(int c, char **v) { M4 x = { { 0.5f, 0.1f, 0.2f, 0.0f, 0.0f, 0.6f, 0.1f, 0.1f, 0.2f, 0.0f, 0.7f, 0.0f, 0.1f, 0.1f, 0.0f, 0.5f } }, y = { { 0.4f, 0.2f, 0.1f, 0.3f, 0.3f, 0.5f, 0.1f, 0.1f, 0.2f, 0.2f, 0.4f, 0.2f, 0.1f, 0.1f, 0.4f, 0.4f } };
  for (uint32_t r = 0; r < (c > 1 ? 1u : 300u); r++) for (int i = 0; i < 2000; i++) x = mul(x, y);
  printf("%lld\n", (long long)(x.m[5] * 1000000.0f)); return 0; }
