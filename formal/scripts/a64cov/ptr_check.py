import collections, json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ptr_make

MAIN = '''
int fork(void); int waitpid(int, int *, int); void _exit(int); unsigned alarm(unsigned); int printf(const char *, ...); int fflush(void *); void *mmap(void *, u64, int, int, int, long);
void *pm_malloc(u64);
u32 ext_get(u32 x) { (void)x; return (u32)pm_scalar(4, 0, 0); }
u32 ext_sum(const u8 *p, u64 n) { u32 s = 0; for (u64 i = 0; i < n; i++) s += p[i]; return s; }
static u64 pm_lend(u64 bytes, int heap, int arg) { (void)arg; return bytes || heap ? (u64)pm_malloc(bytes) : (u64)pm_malloc(16) + 16; }
static int pm_holds(u64 at, u64 bytes, int heap) { (void)at; (void)bytes; (void)heap; return 1; }
static void pm_broken(int arg, int why) { (void)arg; (void)why; }
static void pm_touch(u64 at, u64 bytes, int out) {
  for (u64 i = 0; i < bytes; i++) { volatile u8 *p = (volatile u8 *)at + i; u8 x = *p; if (out) *p = (u8)(x ^ i); }
}
static volatile u64 *pm_no;
int main(void) {
  pm_dict = pm_words;
  pm_ndict = sizeof pm_words / 8;
  pm_no = mmap(0, 4096, 3, 33, -1, 0);
  for (int f = 0; f < (int)(sizeof pm_all / sizeof *pm_all); f++) {
    int bad = 0, late = 0;
    u64 first = 0;
    for (*pm_no = 0; *pm_no < TRIES && bad < 6;) {
      int st, p = fork();
      if (!p) {
        for (; *pm_no < TRIES; ++*pm_no) { alarm(2); pm_begin(pm_all[f].name, *pm_no); pm_all[f].go(); }
        _exit(0);
      }
      waitpid(p, &st, 0);
      if (!st) break;
      if (!bad) first = *pm_no;
      bad++;
      late += (st & 127) == 14;
      ++*pm_no;
    }
    printf("%s\\t%s\\t%d\\t%d\\t%lu\\n", pm_all[f].name, bad ? "bad" : "clean", bad, late, first);
    fflush(0);
  }
  return 0;
}
'''


def driver(source, funs, tries):
    m, rows = ptr_make.Maker(), []
    with open(os.path.join(HERE, 'ptr_make.h')) as f:
        text = [f'#define malloc pm_lib_malloc\n#include "{source}"\n#undef malloc\n', f.read()]
    text.append('void *malloc(u64);\nvoid *pm_malloc(u64 n) { return malloc(n); }\nvoid *pm_lib_malloc(u64 n) { return pm_rnd() % 6 && n < 1ul << 30 ? malloc(n) : 0; }\n')
    for f in funs:
        go = m.function(f)
        kinds = ', '.join(ptr_make.ctype(t) for t in f['args']) or 'void'
        args = ', '.join(f'({t})pm_args[{i}]' if t[0] != 'f' else f'pm_{t}(pm_args[{i}])' for i, t in enumerate(map(ptr_make.ctype, f['args'])))
        m.text.append(f'static void go_{f["name"]}(void) {{ {go}(); ((void (*)({kinds}))(void *){f["name"]})({args}); }}\n')
        rows.append(f'{{"{f["name"]}", go_{f["name"]}}}')
    text.append('static f32 pm_f32(u64 v) { u32 w = (u32)v; f32 f; __builtin_memcpy(&f, &w, 4); return f; }\nstatic f64 pm_f64(u64 v) { f64 f; __builtin_memcpy(&f, &v, 8); return f; }\n')
    text += m.text
    with open(source) as f:
        d = ptr_make.words(f.read())
    text.append('static const u64 pm_words[] = {' + ', '.join(f'{x}ul' for x in d) + '};\n')
    text.append('static const struct { const char *name; void (*go)(void); } pm_all[] = {' + ', '.join(rows) + '};\n')
    text.append(MAIN.replace('TRIES', str(tries)))
    return ''.join(text)


def main():
    out, tries = os.path.abspath(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 300
    with open(os.path.join(out, 'meta.json')) as f:
        meta = json.load(f)
    work = os.path.join(out, 'check')
    os.makedirs(work, exist_ok=True)

    def one(base):
        c, exe = os.path.join(work, base + '.c'), os.path.join(work, base)
        with open(c, 'w') as f:
            f.write(driver(os.path.join(out, 'src', base + '.c'), meta[base]['funs'], tries))
        r = subprocess.run(['gcc', '-std=gnu11', '-g', '-O0', '-w', '-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-o', exe, c], capture_output=True, text=True)
        if r.returncode:
            return base, 'build: ' + r.stderr[:600], ''
        try:
            r = subprocess.run([exe], capture_output=True, text=True, timeout=240, errors='replace', env={'ASAN_OPTIONS': 'detect_leaks=0:symbolize=1:allocator_may_return_null=1:detect_stack_use_after_return=1', 'UBSAN_OPTIONS': 'print_stacktrace=0', 'PATH': os.environ['PATH']})
        except subprocess.TimeoutExpired:
            return base, 'late', ''
        os.remove(exe)
        return base, r.stdout, r.stderr
    rows, trouble = [], []
    with ThreadPoolExecutor(5) as pool:
        for base, text, err in pool.map(one, sorted(meta)):
            got = dict((l.split('\t')[0], l.split('\t')[1:]) for l in text.splitlines() if l.count('\t') == 4)
            why = [l for l in err.splitlines() if 'SUMMARY' in l or 'runtime error' in l]
            if len(got) != len(meta[base]['funs']):
                trouble.append(f'{base}: {len(got)} of {len(meta[base]["funs"])} functions ran: {text[-300:]}')
            for f in meta[base]['funs']:
                g = got.get(f['name'], ['none', '0', '0', '0'])
                rows.append([f['name'], f['twin'], f['role'], f['mistake'], f['where'], f['touch'], *g])
            if any(got.get(f['name'], ['none'])[0] != 'clean' for f in meta[base]['funs'] if f['twin'] == 'ok'):
                trouble.append(f'{base}: {why[:2]}')
    with open(os.path.join(out, 'check.tsv'), 'w') as f:
        f.writelines('\t'.join(map(str, r)) + '\n' for r in rows)
    print('\n'.join(trouble))
    print(collections.Counter((r[1] == 'ok', r[5], r[6]) for r in rows))
    for r in rows:
        if r[1] == 'ok' and r[6] != 'clean' or r[5] == 'own' and r[6] != 'bad':
            print(*r)


main()
