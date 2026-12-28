#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

#define PAGE 4096
#define PAGES 4
#define FLAG_MASK 0x8d5ull

static const uint64_t page_base[PAGES] = {
    0x20000000ull, 0x510000000ull, 0x510010000ull, 0x510020000ull};
#define CODE_PAGE 1

static const char *const reg_name[16] = {
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8",  "r9",  "r10", "r11", "r12", "r13", "r14", "r15"};

static const int reg_slot[16] = {
    REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI, REG_RDI,
    REG_R8,  REG_R9,  REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15};

static const int flag_bit[6] = {0, 2, 4, 6, 7, 11};

struct state {
  uint64_t gpr[16];
  uint64_t rip;
  uint64_t flags;
  uint64_t xmm[16][2];
  uint64_t fs;
};

static struct state in, out;
static volatile sig_atomic_t active;
static int out_trap;
static greg_t saved_gregs[NGREG];
static unsigned char saved_fp[512];
static int sets_fs;
static uint64_t own_fs;
static unsigned char initial[PAGES][PAGE];
static unsigned char pattern[PAGES][PAGE];

#define ARCH_SET_FS 0x1002
#define ARCH_GET_FS 0x1003
#define NO_CANARY __attribute__((no_stack_protector))

static inline __attribute__((always_inline)) long arch_prctl(long code, uint64_t arg) {
  long r;
  __asm__ volatile("syscall" : "=a"(r) : "0"(158L), "D"(code), "S"(arg) : "rcx", "r11", "memory");
  return r;
}

static uint64_t *xstate_header(ucontext_t *uc) {
  unsigned char *fp = (unsigned char *)uc->uc_mcontext.fpregs;
  uint32_t magic;
  memcpy(&magic, fp + 464, 4);
  if (magic != 0x46505853u) return NULL;
  return (uint64_t *)(fp + 512);
}

NO_CANARY static void on_start(int sig, siginfo_t *info, void *ctx) {
  (void)sig;
  (void)info;
  ucontext_t *uc = ctx;
  greg_t *g = uc->uc_mcontext.gregs;
  unsigned char *fp = (unsigned char *)uc->uc_mcontext.fpregs;
  uint64_t *hdr = xstate_header(uc);
  memcpy(saved_gregs, g, sizeof saved_gregs);
  memcpy(saved_fp, fp, 416);
  for (int i = 0; i < 16; i++) g[reg_slot[i]] = (greg_t)in.gpr[i];
  g[REG_RIP] = (greg_t)in.rip;
  g[REG_EFL] = (greg_t)((in.flags & FLAG_MASK) | 0x302);
  memcpy(fp + 160, in.xmm, sizeof in.xmm);
  if (hdr) hdr[0] |= 3;
  active = 1;
  if (sets_fs) arch_prctl(ARCH_SET_FS, in.fs);
}

NO_CANARY static void on_stop(int sig, siginfo_t *info, void *ctx) {
  if (sets_fs) arch_prctl(ARCH_SET_FS, own_fs);
  (void)sig;
  (void)info;
  ucontext_t *uc = ctx;
  greg_t *g = uc->uc_mcontext.gregs;
  unsigned char *fp = (unsigned char *)uc->uc_mcontext.fpregs;
  uint64_t *hdr = xstate_header(uc);
  if (!active) {
    static const char msg[] = "cpu: signal outside a case\n";
    (void)!write(2, msg, sizeof msg - 1);
    _exit(99);
  }
  active = 0;
  for (int i = 0; i < 16; i++) out.gpr[i] = (uint64_t)g[reg_slot[i]];
  out.rip = (uint64_t)g[REG_RIP];
  out.flags = (uint64_t)g[REG_EFL];
  if (hdr && !(hdr[0] & 2))
    memset(out.xmm, 0, sizeof out.xmm);
  else
    memcpy(out.xmm, fp + 160, sizeof out.xmm);
  out_trap = (int)g[REG_TRAPNO];
  memcpy(g, saved_gregs, sizeof saved_gregs);
  memcpy(fp, saved_fp, 416);
  if (hdr) hdr[0] |= 3;
}

static void die(const char *what, long line) {
  fprintf(stderr, "cpu: line %ld: %s\n", line, what);
  exit(2);
}

static int hex_digit(int c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  return -1;
}

static int parse_hex(const char *s, const char *end, uint64_t *v) {
  if (s == end || end - s > 16) return 0;
  uint64_t r = 0;
  for (; s < end; s++) {
    int d = hex_digit(*s);
    if (d < 0) return 0;
    r = r << 4 | (uint64_t)d;
  }
  *v = r;
  return 1;
}

static unsigned char *mapped(uint64_t addr, uint64_t len) {
  for (int p = 0; p < PAGES; p++)
    if (addr >= page_base[p] && len <= PAGE && addr - page_base[p] <= PAGE - len)
      return initial[p] + (addr - page_base[p]);
  return NULL;
}

static int put_bytes(uint64_t addr, const char *s, const char *end) {
  uint64_t len = (uint64_t)(end - s) / 2;
  unsigned char *p = mapped(addr, len);
  if (!p || (end - s) % 2) return 0;
  for (uint64_t i = 0; i < len; i++) {
    int h = hex_digit(s[2 * i]), l = hex_digit(s[2 * i + 1]);
    if (h < 0 || l < 0) return 0;
    p[i] = (unsigned char)(h << 4 | l);
  }
  return 1;
}

static void defaults(void) {
  for (int i = 0; i < 16; i++) {
    in.gpr[i] = 0x0123456789abcdefull * (uint64_t)(2 * i + 1);
    in.xmm[i][0] = 0x0123456789abcdefull * (uint64_t)(2 * i + 33);
    in.xmm[i][1] = 0x0123456789abcdefull * (uint64_t)(2 * i + 65);
  }
  in.rip = page_base[CODE_PAGE] + 0x100;
  in.flags = 0;
  sets_fs = 0;
  memcpy(initial, pattern, sizeof initial);
}

static void parse_case(char *line, long no) {
  const char *code = NULL, *code_end = NULL;
  int field = 0;
  defaults();
  for (char *tok = strtok(line, " \n"); tok; tok = strtok(NULL, " \n")) {
    char *end = tok + strlen(tok);
    if (field == 0) {
      field = 1;
      continue;
    }
    if (field == 1) {
      code = tok;
      code_end = end;
      field = 2;
      continue;
    }
    char *eq = strchr(tok, '=');
    if (!eq) die("token without =", no);
    *eq = 0;
    char *val = eq + 1;
    if (!strcmp(tok, "u") || !strcmp(tok, "w") || !strcmp(tok, "g")) continue;
    if (!strcmp(tok, "f")) {
      if (end - val != 6) die("bad flags", no);
      for (int i = 0; i < 6; i++)
        if (val[i] == '1') in.flags |= 1ull << flag_bit[i];
      continue;
    }
    if (!strcmp(tok, "m")) {
      uint64_t addr;
      char *colon = strchr(val, ':');
      if (!colon || !parse_hex(val, colon, &addr) || !put_bytes(addr, colon + 1, end))
        die("bad memory", no);
      continue;
    }
    if (!strcmp(tok, "rip")) {
      if (!parse_hex(val, end, &in.rip)) die("bad rip", no);
      continue;
    }
    if (!strcmp(tok, "fs")) {
      if (!parse_hex(val, end, &in.fs) || in.fs >> 47) die("bad fs", no);
      sets_fs = 1;
      continue;
    }
    if (tok[0] == 'x') {
      int n = atoi(tok + 1);
      if (n < 0 || n > 15 || end - val != 32 || !parse_hex(val, val + 16, &in.xmm[n][1]) ||
          !parse_hex(val + 16, end, &in.xmm[n][0]))
        die("bad xmm", no);
      continue;
    }
    int found = 0;
    for (int i = 0; i < 16; i++)
      if (!strcmp(tok, reg_name[i])) {
        if (!parse_hex(val, end, &in.gpr[i])) die("bad register", no);
        found = 1;
      }
    if (!found) die("unknown key", no);
  }
  if (!code || !put_bytes(in.rip, code, code_end)) die("bad code", no);
}

static const char *fault_kind(int trap) {
  switch (trap) {
  case 0: return "divide";
  case 3: return "int3";
  case 6: return "ud2";
  case 12: return "ss";
  case 13: return "gp";
  case 14: return "unmapped";
  default: return "other";
  }
}

static void print_result(void) {
  if (out_trap == 1) {
    printf("next rip=%llx f=", (unsigned long long)out.rip);
    for (int i = 0; i < 6; i++) putchar('0' + (int)(out.flags >> flag_bit[i] & 1));
  } else {
    printf("fault %s", fault_kind(out_trap));
  }
  for (int i = 0; i < 16; i++)
    if (out.gpr[i] != in.gpr[i])
      printf(" %s=%llx", reg_name[i], (unsigned long long)out.gpr[i]);
  for (int i = 0; i < 16; i++)
    if (out.xmm[i][0] != in.xmm[i][0] || out.xmm[i][1] != in.xmm[i][1])
      printf(" x%d=%016llx%016llx", i, (unsigned long long)out.xmm[i][1],
             (unsigned long long)out.xmm[i][0]);
  for (int p = 0; p < PAGES; p++) {
    const unsigned char *now = (const unsigned char *)page_base[p];
    if (!memcmp(now, initial[p], PAGE)) continue;
    for (int i = 0; i < PAGE; i++)
      if (now[i] != initial[p][i])
        printf(" @%llx=%02x", (unsigned long long)page_base[p] + (unsigned)i, now[i]);
  }
  putchar('\n');
}

static void handle(int sig, void (*fn)(int, siginfo_t *, void *)) {
  struct sigaction sa;
  memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = fn;
  sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
  sigfillset(&sa.sa_mask);
  if (sigaction(sig, &sa, NULL)) {
    perror("sigaction");
    exit(2);
  }
}

int main(void) {
  static unsigned char alt[1 << 16];
  if (arch_prctl(ARCH_GET_FS, (uint64_t)&own_fs)) {
    fprintf(stderr, "cpu: arch_prctl\n");
    return 2;
  }
  stack_t ss = {.ss_sp = alt, .ss_size = sizeof alt};
  if (sigaltstack(&ss, NULL)) {
    perror("sigaltstack");
    return 2;
  }
  handle(SIGUSR1, on_start);
  handle(SIGTRAP, on_stop);
  handle(SIGSEGV, on_stop);
  handle(SIGBUS, on_stop);
  handle(SIGILL, on_stop);
  handle(SIGFPE, on_stop);
  for (int p = 0; p < PAGES; p++) {
    int prot = PROT_READ | PROT_WRITE | (p == CODE_PAGE ? PROT_EXEC : 0);
    void *at = mmap((void *)page_base[p], PAGE, prot,
                    MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (at != (void *)page_base[p]) {
      fprintf(stderr, "cpu: mmap: %s\n", strerror(errno));
      return 2;
    }
    for (int i = 0; i < PAGE; i++)
      pattern[p][i] = p == CODE_PAGE
                          ? 0xcc
                          : (unsigned char)((unsigned)i * 0x9d + 0x35 + (page_base[p] >> 16));
  }
  char *line = NULL;
  size_t cap = 0;
  long no = 0;
  while (getline(&line, &cap, stdin) > 0) {
    no++;
    if (line[0] == '\n') continue;
    parse_case(line, no);
    for (int p = 0; p < PAGES; p++) memcpy((void *)page_base[p], initial[p], PAGE);
    raise(SIGUSR1);
    print_result();
  }
  free(line);
  return 0;
}
