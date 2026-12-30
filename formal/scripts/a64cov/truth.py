#!/usr/bin/env python3
import argparse, collections, csv, fnmatch, hashlib, json, os, re, shutil, struct, subprocess, sys, traceback
from concurrent.futures import ThreadPoolExecutor, ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(HERE, '..', '..', 'A64Stave'))
import dwarf, objects

ABOUT = '''What the machine code of a generated corpus really does. CORPUS holds functions.json (the contract, form of --sigs), manifest.tsv, src/ and obj/.
Each function runs on 64 inputs that its contract allows. The object code runs unchanged under qemu-aarch64; each load, store, division, shift, call through a
register, return and entry jumps to a check first. The same inputs run through the C text, built for this machine with the address and undefined sanitizer.
Results in --out: truth.tsv, one row per function of each object; text.tsv, one row per function of each source; raw/ holds the lines of the runs.
verdict bad = one of the 64 inputs reaches an error in the machine code; clean = none does; unsure = a wrong twin that did not end inside the limit, but the right one did not either, or whose C text
leaves an array on a line where the machine code still reads or writes something else, always the same place; unrun = the code was not reached; fault = the run itself failed.
Error in the machine code: an access outside the memory of the contract, of the globals and of the own frame; an access to freed memory, a second free; a null pointer;
a broken precondition of a library function; a changed return address; running past the end; a trap; a state that comes back (endless); a stack without end;
a result that depends on the garbage in free registers, stack or fresh memory; a returned pointer that breaks the key "ret" of the contract (kind result: null, out of the
argument it has to lie in, too few elements behind it, no zero). These count alone. An index that leaves one array inside the frame or the data
section, a division by 0, MIN / -1 and a shift not below the width count when the C text breaks the rule on the same input; without that they stand in the column machine_only.
A wrong twin without an error gets other inputs, --rounds times in all. These rounds also give
other contents to global variables that other files can write (basis +globals); an error that the right twin has with them too is only noted.
clean is said of 64 inputs for each round, it is no proof.'''

NIN = 64
NAMES = ['ok', 'outside', 'freed', 'freed_twice', 'null', 'readonly', 'contract', 'bad_free', 'return_address', 'end', 'trap', 'signal', 'long', 'endless', 'stack', 'canary', 'jump', 'unwritten', 'ended', 'result']
CODE = {n: k for k, n in enumerate(NAMES)}
SCALAR = {'u8': (1, 0), 'u16': (2, 0), 'u32': (4, 0), 'u64': (8, 0), 'i8': (1, 1), 'i16': (2, 1), 'i32': (4, 1), 'i64': (8, 1), 'bool': (1, 0), 'void': (1, 0), 'char': (1, 0)}
KNOWN = {'memcpy', 'memmove', 'memset', 'memcmp', 'memchr', 'strlen', 'strnlen', 'strcpy', 'strcat', 'strncpy', 'strcmp', 'strncmp', 'strchr', 'strrchr', 'malloc', 'calloc', 'free', 'realloc', 'abort', 'exit', '_exit', 'ext_fail',
         '__assert_fail', '__stack_chk_fail', '__stack_chk_guard', 'ext_get', 'ext_put', 'ext_read', 'ext_sum', 'ext_log', 'printf', 'puts', 'putchar', 'snprintf'}
TEXT_LIBC = {'memcpy', 'memmove', 'memset', 'memcmp', 'memchr', 'strlen', 'strnlen', 'strcpy', 'strcat', 'strncpy', 'strcmp', 'strncmp', 'strchr', 'strrchr'}
FRAME, SECTION = 1000, 10000
AARCH = ['clang', '--target=aarch64-linux-gnu', '-mno-outline-atomics', '-ffreestanding', '-fno-builtin', '-fno-stack-protector', '-fno-omit-frame-pointer', '-fno-pic', '-fno-vectorize', '-fno-slp-vectorize', '-O2', '-w', '-I', HERE]


def sh(cmd, **k):
    r = subprocess.run(cmd, capture_output=True, text=True, errors='replace', **k)
    if r.returncode:
        raise RuntimeError(f'{os.path.basename(cmd[0])} exit {r.returncode}: ' + (r.stderr or r.stdout)[-600:])
    return r.stdout


class Types:
    def __init__(self):
        self.seen, self.text = {}, []

    def ty(self, t, args=()):
        key = json.dumps([t, [a for a in args if isinstance(a, str)] if isinstance(t, dict) else 0], sort_keys=True)
        if key not in self.seen:
            v = self.make(t, args)
            name = f'ty{len(self.seen)}'
            self.seen[key] = name
            self.text.append(f'static const struct ty {name} = {{{v}}};')
        return self.seen[key]

    def make(self, t, args):
        if t == '...':
            return '.kind = VAR'
        if t in ('f32', 'f64'):
            return f'.kind = FLT, .size = {int(t[1:]) // 8}'
        if isinstance(t, str):
            size, sgn = SCALAR[t]
            return f'.kind = INT, .size = {size}, .sgn = {sgn}, .isbool = {int(t == "bool")}'
        if 'fn' in t:
            return '.kind = FN, .size = 8'
        el = t['ptr']
        size = 8 if isinstance(el, dict) else int(el[1:]) // 8 if el in ('f32', 'f64') else SCALAR[el][0]
        f = {'kind': 'PTR', 'size': size, 'null': int(bool(t.get('null'))), 'heap': int(bool(t.get('heap'))), 'a0': -1, 'a1': -1, 'mul': 1}
        f['isbool'] = int(el == 'bool')
        struct_ = 'type' in t or 'fields' in t or 'link' in t
        f['isstruct'] = int(struct_)
        f['el'] = '&' + self.ty(el, args)
        if 'len' in t:
            size_, sgn = SCALAR[args[t['len']]]
            f.update(mode='LEN', a0=t['len'], lsize=size_, lsgn=sgn)
            step = size
        elif 'size' in t:
            a = t['size']['args']
            f.update(mode='SIZE', a0=a[0], a1=a[1] if len(a) > 1 else -1, mul=t['size'].get('mul', 1), add=t['size'].get('add', 0))
            step = f['mul'] * size
        elif 'len_at' in t:
            size_, sgn = SCALAR[t.get('len_type', 'u32')]
            f.update(mode='LENAT', lat=t['len_at'], lsize=size_, lsgn=sgn, mul=t.get('mul', 1))
            step = f['mul'] * size
        elif t.get('zero'):
            f.update(mode='ZERO')
            step = size
        else:
            f.update(mode='COUNT', count=t.get('count', 1))
            step = 0
        f['stride'] = t.get('stride', step if struct_ else 0)
        if t.get('fields'):
            name = f'fl{len(self.text)}_{len(self.seen)}'
            rows = ', '.join(f'{{{x["at"]}, &{self.ty({k: v for k, v in x.items() if k != "at"}, args)}}}' for x in t['fields'])
            self.text.append(f'static const struct fld {name}[] = {{{rows}}};')
            f.update(f=name, nf=len(t['fields']))
        if t.get('link'):
            name = f'lk{len(self.text)}_{len(self.seen)}'
            self.text.append(f'static const int {name}[] = {{{", ".join(map(str, t["link"]))}}};')
            f.update(link=name, nl=len(t['link']))
        return ', '.join(f'.{k} = {v}' for k, v in f.items())


def literals(path):
    with open(path) as f:
        text = f.read()
    out = {int(x, 0) for x in re.findall(r'(?<![\w.])(0[xX][0-9a-fA-F]+|[1-9][0-9]*|0)(?=[uUlL]*\b)(?!\.)', text)}
    out |= {ord(x) for x in re.findall(r"'([^'\\])'", text)}
    return sorted(x for x in out if x < 1 << 64)[:200]


STATE = {'lits': [], 'seed': 0, 'tls': 0, 'leaves': []}


def leaves():
    names = list(dict.fromkeys(l[0] for l in STATE['leaves']))
    text = ''.join(f'extern char glob{k}[] __asm__("{n}");\n' for k, n in enumerate(names))
    rows = ', '.join(f'{{glob{names.index(n)} + {at}, {size}, {int(b)}, {int(f)}}}' for n, at, size, b, f in STATE['leaves'])
    return text + f'const struct leaf leaves[] = {{{rows or "{0}"}}};\nconst int nleaves = {len(STATE["leaves"])};\n'


WHY = ['', 'is null', 'lies in none of the areas that it may point into', 'has too few elements behind it', 'has no zero inside its buffer']


def returns(funs):
    text, names = 'i64 truth_room(u64, int, int);\n', []
    for i, (name, args, ret) in enumerate(funs):
        if not isinstance(ret, dict) or 'ptr' not in ret or not {'in', 'count', 'len', 'size', 'zero', 'heap'} & set(ret):
            names.append('0')
            continue
        unit = 8 if isinstance(ret['ptr'], dict) else {'f32': 4, 'f64': 8}.get(ret['ptr']) or SCALAR[ret['ptr']][0]

        def number(k):
            size, sgn = SCALAR[args[k]]
            v = f'(i64)(x[{k}] << {64 - 8 * size}) >> {64 - 8 * size}' if sgn else f'(i64)(x[{k}] << {64 - 8 * size} >> {64 - 8 * size})'
            return f'({v} < 0 ? 0 : {v})'
        n = str(ret['count']) if 'count' in ret else number(ret['len']) if 'len' in ret else f'{ret["size"].get("mul", 1)} * {" * ".join(map(number, ret["size"]["args"]))} + {ret["size"].get("add", 0)}' if 'size' in ret else '0'
        body = f'  if (!v) return {int(not ret.get("null"))};\n'
        if 'in' in ret:
            body += f'  if (v == x[{ret["in"]}] && {int(n == "0")}) return 0;\n'
        body += f'  i64 n = truth_room(v, {int(bool(ret.get("heap")))}, {ret.get("in", -1)});\n  if (n < 0) return 2;\n  if (n < ({n}) * {unit}) return 3;\n'
        if ret.get('zero'):
            body += f'  for (i64 i = 0; i + {unit} <= n; i += {unit}) if (!*(u{8 * unit} *)(v + i)) return 0;\n  return 4;\n'
        text += f'static int result{i}(u64 v, const u64 *x) {{\n  (void)x;\n{body}  return 0;\n}}\n'
        names.append(f'result{i}')
    return text + f'int truth_ret(int id, u64 v, const u64 *x) {{\n  static int (*const how[])(u64, const u64 *) = {{{", ".join(names) or "0"}}};\n  return how[id] ? how[id](v, x) : 0;\n}}\n'


def open_globals(path):
    o = objects.Object(path)
    v, out = Vars(o.elf), []
    sizes = {n: z for (n, k, sec, _, z), b in zip(o.elf.syms, o.bind) if k == 1 and b and sec and (sec == 0xfff2 or sec < 0xff00 and o.elf.sec[sec][2] & 1)}
    for n, l in getattr(v, 'globals', {}).items():
        if n in sizes and l and max(at + s for at, s, _, _ in l) <= sizes[n]:
            out += [(n, *x) for x in l]
    return sorted(out) if len(out) <= 4096 else []


def table(funs, label):
    lits, seed = STATE['lits'], STATE['seed']
    t, rows, decl = Types(), [], []
    for i, (name, args, ret) in enumerate(funs):
        if any(isinstance(a, dict) and 'fn' not in a and 'ptr' not in a for a in args) or len(args) > 24:
            raise ValueError(f'{name}: a type that the harness does not know')
        l = [t.ty(a, args) for a in args]
        r = 'ret0' if ret == 'void' else '&' + t.ty({'ptr': 'u8'} if isinstance(ret, dict) else ret)
        decl.append(f'extern char fun{i}[] __asm__("{label(name)}");')
        t.text.append(f'static const struct ty *const ar{i}[] = {{{", ".join("&" + x for x in l) or "0"}}};')
        rows.append(f'{{"{name}", fun{i}, {len(args)}, ar{i}, {"0" if r == "ret0" else r}, {i}}}')
    return '#define TRUTH_TYPES\n#include "truth_run.h"\n' + '\n'.join(decl + t.text) + f'\nconst struct fun funs[] = {{{", ".join(rows)}}};\nconst int nfuns = {len(rows)};\nconst u64 lits[] = {{{", ".join(f"{x}ul" for x in lits) or "0"}}};\nconst int nlits = {len(lits)};\nconst u64 seed = {seed};\n' + leaves()


def renames(path, syms):
    with open(path, 'w') as f:
        f.write(''.join(f'{s} t_{s}\n' for s in syms))
    return path


def undefined(o):
    return sorted({s[0] for s in o.syms if s[2] == 0 and s[0]})


def stub(name):
    if m := re.fullmatch(r'__aarch64_(cas|swp|ldadd|ldclr|ldeor|ldset)(\d+)_\w+', name):
        op, n = m[1], int(m[2])
        if n <= 8:
            t = {1: 'u8', 2: 'u16', 4: 'u32', 8: 'u64'}[n]
            body = {'swp': 'v', 'ldadd': 'o + v', 'ldclr': 'o & ~v', 'ldeor': 'o ^ v', 'ldset': 'o | v'}
            if op == 'cas':
                return f'{t} t_{name}({t} e, {t} v, {t} *p) {{ touch_atomic((u64)p, {n}); {t} o = *p; if (o == e) *(volatile {t} *)p = v; return o; }}'
            return f'{t} t_{name}({t} v, {t} *p) {{ touch_atomic((u64)p, {n}); {t} o = *p; *(volatile {t} *)p = {body[op]}; return o; }}'
    if name.startswith('__'):
        raise RuntimeError(f'{name}: a name of the compiler that the harness does not have')
    return f'u64 t_{name}(void) {{ return t_any(); }}'


class Build:
    def __init__(self, out):
        self.work = os.path.join(out, 'work')
        os.makedirs(self.work, exist_ok=True)
        os.makedirs(os.path.join(out, 'raw'), exist_ok=True)
        self.out = out
        self.a64 = os.path.join(self.work, 'truth_a64.o')
        sh([*AARCH, '-mgeneral-regs-only', '-c', os.path.join(HERE, 'truth_a64.c'), '-o', self.a64])
        self.x86 = []
        for k, paint in enumerate(('0', '0xfe')):
            o = os.path.join(self.work, f'truth_x86_{k}.o')
            sh(['gcc', '-O1', '-g', '-w', '-funsigned-char', '-fno-builtin', '-fsanitize=address', f'-DPAINT={paint}', '-I', HERE, '-c', os.path.join(HERE, 'truth_x86.c'), '-o', o])
            self.x86.append(o)


def place_in(text, off, size):
    if m := re.search(r"\[(\d+), (\d+)\) '([^']+)'[^/]*<== Memory access at offset (\d+)", text):
        return m[3], int(m[4]) - int(m[1]), int(m[2]) - int(m[1])
    if m := re.search(r"is located (\d+) bytes (\w+)[^/]* global variable '([^']+)'[^/]* of size (\d+)", text):
        n, z = int(m[1]), int(m[4])
        return m[3], n + z if m[2] in ('after', 'to') else -n if m[2] == 'before' else n, z
    return '', off, size


def text_run(b, src, funs):
    stem = os.path.splitext(os.path.basename(src))[0]
    d = os.path.join(b.work, 'text', stem)
    os.makedirs(d, exist_ok=True)
    outs = []
    with open(os.path.join(d, 'table.c'), 'w') as f:
        f.write(table(funs, lambda n: n))
    for k, how in enumerate(('zero', 'pattern')):
        o = os.path.join(d, f'c{k}.o')
        sh(['gcc', '-std=gnu17', '-O0', '-g', '-w', '-funsigned-char', '-fno-builtin', '-fkeep-static-functions', f'-ftrivial-auto-var-init={how}', '-fsanitize=address,undefined',
            '-fno-sanitize=bool,enum,alignment,signed-integer-overflow,pointer-overflow,nonnull-attribute,returns-nonnull-attribute', '-fno-sanitize-recover=address', '-c', src, '-o', o])
        und = [l.split()[-1] for l in sh(['nm', '-u', o]).splitlines() if l.strip()]
        mine = [u for u in und if u in KNOWN and u not in TEXT_LIBC or not u.startswith('_') and u not in TEXT_LIBC]
        state = [l for l in sh(['nm', o]).splitlines() if re.search(r' [dDbB] (?!__|_ub_san|\.L|_GLOBAL|\*)', l) and not re.search(r'\.(?:LASAN|ASAN)', l)]
        with open(os.path.join(d, 'glob'), 'w') as f:
            f.write(''.join(n + '\n' for n, _, _ in funs))
        sh(['objcopy', f'--redefine-syms={renames(os.path.join(d, "ren"), mine)}', f'--globalize-symbols={d}/glob', o])
        extra = os.path.join(d, 'stubs.c')
        with open(extra, 'w') as f:
            f.write('#define TRUTH_TYPES\n#include "truth_run.h"\nu64 t_any(void);\n' + '\n'.join(stub(u) for u in mine if u not in KNOWN))
        exe = os.path.join(d, f'run{k}')
        sh(['gcc', '-w', '-g', '-fsanitize=address,undefined', '-I', HERE, '-no-pie', '-o', exe, os.path.join(d, 'table.c'), extra, o, b.x86[k]])
        env = dict(os.environ, ASAN_OPTIONS='detect_leaks=0:detect_stack_use_after_return=1:allocator_may_return_null=1:handle_segv=1:symbolize=0:print_summary=0:strict_string_checks=0:quarantine_size_mb=8:malloc_context_size=0', UBSAN_OPTIONS='print_stacktrace=0:symbolize=0')
        r = subprocess.run([exe, *(['each'] if state else [])], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors='replace', env=env, timeout=600)
        pcs = sorted({l.split('\t')[4] for l in r.stdout.splitlines() if l.startswith('A\t')})
        lines = dict(zip(pcs, sh(['addr2line', '-e', exe, *('0x' + p for p in pcs)]).splitlines())) if pcs else {}
        outs.append((r.stdout, {p: re.sub(r' .*', '', l).rsplit('/', 1)[-1] for p, l in lines.items()}))
        if k == 0:
            shown = subprocess.run([exe, 'show'], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, errors='replace', env=env, timeout=60).stdout
    res = {n: [dict(end='none', hash='', errors=[]) for _ in range(NIN)] for n, _, _ in funs}
    for k, (text, lines) in enumerate(outs):
        got = {n: [dict(end='none', hash='', errors=[]) for _ in range(NIN)] for n, _, _ in funs}
        for l in text.splitlines():
            t = l.split('\t')
            if t[0] not in 'UAHLCN' or len(t) < 3:
                continue
            x = got[t[1]][int(t[2])]
            if t[0] == 'U':
                x['errors'].append(dict(kind=t[3], line=int(t[4]), msg=t[6], name='', off=0, size=0))
            elif t[0] == 'A':
                name, off, size = place_in(t[9], int(t[7]), int(t[8]))
                x['errors'].append(dict(kind=t[3], line=int((lines.get(t[4], '?:0').rsplit(':', 1)[1] or '0').replace('?', '0') or 0), dir=int(t[5]), msg=f'{t[3]}, {t[6]} bytes', name=name, off=off, size=size))
                x['end'] = 'error'
            elif t[0] == 'H':
                x['end'], x['hash'] = ('ok' if t[3] == '0' else 'ended'), t[4]
            elif t[0] == 'L':
                x['end'] = 'late'
            elif t[0] == 'C':
                x['end'] = 'crash'
                x['errors'].append(dict(kind='signal', line=0, msg=f'signal {t[3]}', name='', off=0, size=0))
        for n in got:
            for i in range(NIN):
                a, c = res[n][i], got[n][i]
                if k == 0:
                    res[n][i] = c
                elif 'none' not in (a['end'], c['end']) and 'late' not in (a['end'], c['end']) and (a['end'], a['hash']) != (c['end'], c['hash']):
                    a['errors'].append(dict(kind='uninitialized', line=0, msg='the result depends on what a variable or fresh memory held before', name='', off=0, size=0))
    inputs = {}
    for l in shown.splitlines():
        t = l.split('\t')
        if t[0] == 'I' and len(t) > 3:
            inputs[t[1], int(t[2])] = t[3]
    shutil.rmtree(d, ignore_errors=True)
    return res, inputs


class Vars(dwarf.Debug):
    def signature(self, d):
        self.vars = getattr(self, 'vars', [])
        base = d.get(0x40)
        how = None
        if isinstance(base, bytes) and base:
            how = 0 if base[0] == 0x9c else 1 if base[0] in (0x6d, 0x8d) else 2 if base[0] in (0x6f, 0x8f) else None
        where, found = self.far(d[dwarf.LOW], d['u']), []
        if not hasattr(self, 'globals'):
            self.globals = {}
            for x in list(self.dies.values()):
                if x['tag'] == 0x34 and x.get(0x3f) and dwarf.NAME in x:
                    self.globals[self.get(x, dwarf.NAME)] = self.leaves(x.get(dwarf.TYPE), 0, 0)

        def go(x):
            for k in x['kids']:
                k = self.dies[k]
                if k['tag'] in (0x34, dwarf.PARAM):
                    loc = k.get(0x02)
                    at = {b'\x91': how, b'\x8d': 1, b'\x8f': 2}.get(loc[:1]) if isinstance(loc, bytes) else None
                    if at is not None:
                        try:
                            r = dwarf.Reader(loc, 1)
                            off = r.sleb()
                            if r.at == len(loc):
                                found.append((at, off, self.bytes(self.get(k, dwarf.TYPE)), str(self.get(k, dwarf.NAME))))
                        except dwarf.Bad:
                            pass
                if k['tag'] != dwarf.SUBPROGRAM:
                    go(k)
        go(d)
        self.vars.append((where, found))
        return super().signature(d)

    def leaves(self, at, off, deep):
        d = self.dies.get(at)
        if d is None or deep > 12:
            return None
        tag = d['tag']
        if tag in dwarf.SAME:
            return self.leaves(d.get(dwarf.TYPE), off, deep + 1)
        if tag in (dwarf.BASE, dwarf.ENUM):
            size = d.get(dwarf.SIZE)
            return [(off, size, d.get(dwarf.ENCODING) == 2, d.get(dwarf.ENCODING) == 4)] if size in (1, 2, 4, 8) else None
        out = []
        if tag == dwarf.STRUCT:
            for k in d['kids']:
                k = self.dies[k]
                if k['tag'] != 0x0d or 0x0d in k or 0x6b in k:
                    return None
                l = self.leaves(k.get(dwarf.TYPE), off + (k.get(0x38) or 0), deep + 1)
                if l is None:
                    return None
                out += l
            return out
        if tag == dwarf.ARRAY:
            one = self.bytes(d.get(dwarf.TYPE))
            for i in range(self.bytes(at) // max(one, 1)):
                l = self.leaves(d.get(dwarf.TYPE), off + i * one, deep + 1)
                if l is None or len(out) > 4096:
                    return None
                out += l
            return out
        return None

    def bytes(self, at):
        for _ in range(32):
            d = self.dies.get(at)
            if d is None:
                return 8
            if d['tag'] in dwarf.SAME:
                at = d.get(dwarf.TYPE)
                continue
            if d['tag'] == dwarf.ARRAY:
                n = self.bytes(d.get(dwarf.TYPE))
                for k in d['kids']:
                    k = self.dies[k]
                    c = k.get(0x37, k[0x2f] + 1 if isinstance(k.get(0x2f), int) else 1)
                    n *= c if isinstance(c, int) else 1
                return n
            v = d.get(dwarf.SIZE)
            return v if isinstance(v, int) else 8
        return 8


def bits(v, hi, lo):
    return v >> lo & ((1 << (hi - lo + 1)) - 1)


def sx(v, n):
    return v - (1 << n) if v >> (n - 1) & 1 else v


def move(rd, v):
    return [0xd2800000 | bits(v, 15, 0) << 5 | rd, 0xf2a00000 | bits(v, 31, 16) << 5 | rd]


def jump(at, to, link=0):
    return 0x14000000 | link << 31 | ((to - at) >> 2 & 0x3ffffff)


def relocate(w, pc, at):
    if w & 0xffffffe0 == 0xd53bd040:
        return move(w & 31, STATE['tls'])
    if w & 0x9f000000 == 0x90000000:
        return move(w & 31, (pc & ~0xfff) + (sx(bits(w, 23, 5) << 2 | bits(w, 30, 29), 21) << 12))
    if w & 0x9f000000 == 0x10000000:
        return move(w & 31, pc + sx(bits(w, 23, 5) << 2 | bits(w, 30, 29), 21))
    if w & 0x7c000000 == 0x14000000:
        return [jump(at, pc + sx(w & 0x3ffffff, 26) * 4, w >> 31)]
    if w & 0xff000010 == 0x54000000 or w & 0x7e000000 == 0x34000000:
        to = pc + sx(bits(w, 23, 5), 19) * 4
        return [w & ~(0x7ffff << 5) | 2 << 5, 0x14000002, jump(at + 8, to)]
    if w & 0x7e000000 == 0x36000000:
        to = pc + sx(bits(w, 18, 5), 14) * 4
        return [w & ~(0x3fff << 5) | 2 << 5, 0x14000002, jump(at + 8, to)]
    if w & 0x3b000000 == 0x18000000:
        to, rt, v, opc = pc + sx(bits(w, 23, 5), 19) * 4, w & 31, w >> 26 & 1, w >> 30
        if v:
            return [0xf81f0ff0, *move(16, to), {0: 0xbd400200, 1: 0xfd400200, 2: 0x3dc00200}[opc] | rt, 0xf84107f0]
        return [*move(rt, to), {0: 0xb9400000, 1: 0xf9400000, 2: 0xb9800000}[opc] | rt << 5 | rt]
    return [w]


def classes(w):
    c = 0
    if w & 0x0a000000 == 0x08000000 and w & 0x3b000000 != 0x18000000:
        c |= 1
    if w & 0x7fe0f800 == 0x1ac00800:
        c |= 2
    if w & 0x7fe0f000 == 0x1ac02000 and w >> 10 & 3 != 3:
        c |= 4
    if w & 0xfffffc1f == 0xd65f0000 or w & 0xfffffbff == 0xd65f0bff:
        c |= 16
    if w & 0xfffffc1f in (0xd61f0000, 0xd63f0000):
        c |= 64
    return c


STOPS = ((0xfc000000, 0x14000000), (0xfffffc1f, 0xd65f0000), (0xfffffbff, 0xd65f0bff), (0xfffffc1f, 0xd61f0000), (0xffe0001f, 0xd4200000), (0xffff0000, 0))


def a64_run(b, path, funs):
    stem = os.path.splitext(os.path.basename(path))[0]
    d = os.path.join(b.work, 'a64', stem)
    os.makedirs(d, exist_ok=True)
    o = objects.Object(path)
    elf = o.elf
    und = undefined(elf)
    have = {x.name for x in o.defs if x.size}
    funs = [f for f in funs if f[0] in have]
    sizes = {}
    code = [i for i, s in enumerate(elf.sec) if s[2] & 6 == 6 and s[5]]
    words = sum(elf.sec[i][5] for i in code) // 4
    with open(os.path.join(d, 'glob'), 'w') as f:
        f.write(''.join(n + '\n' for n, _, _ in funs))
    obj = os.path.join(d, 'o.o')
    sh(['aarch64-linux-gnu-objcopy', f'--redefine-syms={renames(os.path.join(d, "ren"), und)}', f'--globalize-symbols={d}/glob', '--strip-debug', path, obj])
    nv, ns, nd = 4096, words + 64, 2048
    more = f'''
u64 t_any(void); void touch_atomic(u64, u64);
#define DATA __attribute__((section(".data"), used))
struct site sites[{ns}] DATA; int nsites DATA; u32 site_of[{words + 16 * len(code) + 64}] DATA; u32 fn_of[{words + 16 * len(code) + 64}] DATA; u32 text_lo DATA; u32 text_hi DATA;
struct sect sects[{nd}] DATA; int nsects DATA; struct var vars[{nv}] DATA; int nvars DATA; u32 entries[4096] DATA; __attribute__((aligned(4096))) u8 tls_area[8192] DATA; int nentries DATA;
__attribute__((aligned(16))) u8 hits[{ns} * 8 * 48];
__asm__(".section .text.tramp,\\"ax\\",@progbits\\n.globl tramp\\n.balign 4\\ntramp: .space {(words * 16 + 64) * 4}\\n.previous");
'''
    more += '\n'.join(stub(u) for u in und if u not in KNOWN and u != '_GLOBAL_OFFSET_TABLE_')
    with open(os.path.join(d, 'table.c'), 'w') as f:
        f.write(table(funs, lambda n: n) + returns(funs) + more)
    sh([*AARCH, '-c', os.path.join(d, 'table.c'), '-o', os.path.join(d, 'table.o')])
    exe = os.path.join(d, 'run')
    sh(['ld.lld', '-O0', '-static', '-nostdlib', '--noinhibit-exec', '-z', 'norelro', '-e', '_start', '-Map', os.path.join(d, 'map'), '-o', exe, obj, b.a64, os.path.join(d, 'table.o')])
    place = {}
    with open(os.path.join(d, 'map')) as f:
        for l in f:
            m = re.match(r'\s*([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(\S+):\((.+)\)$', l.rstrip())
            if m and m[3] == obj:
                place.setdefault(m[4], []).append((int(m[1], 16), int(m[2], 16)))
    at = {}
    for i, s in enumerate(elf.sec):
        if s[2] & 2 and s[5]:
            l = place.get(elf.section(i))
            if l:
                at[i] = l.pop(0)[0]
    img = objects.LIFT.Obj(exe)
    where = {s[0]: s[3] for s in img.syms if s[2]}
    data = bytearray(img.b)
    STATE['tls'] = where['tls_area']

    def off(va):
        for s in img.sec:
            if s[2] & 2 and s[1] != 8 and s[3] <= va < s[3] + s[5]:
                return s[4] + va - s[3]
        raise RuntimeError(f'no place in the file for {va:#x}')

    def word(va):
        return struct.unpack_from('<I', data, off(va))[0]
    phoff, phsize, phnum = struct.unpack_from('<Q', data, 32)[0], *struct.unpack_from('<HH', data, 54)
    for k in range(phnum):
        kind, _, foff, va, _, fsize, msize, align = struct.unpack_from('<IIQQQQQQ', data, phoff + k * phsize)
        if kind == 7:
            first = where['tls_area'] + 16 + ((va - 16) & (max(align, 1) - 1))
            if first + msize > where['tls_area'] + 8192:
                raise RuntimeError('the thread variables are too large')
            data[off(first):off(first) + fsize] = data[foff:foff + fsize]
            for i, s in enumerate(elf.sec):
                if s[2] & 0x400 and i in at:
                    at[i] += first - va
    code = [i for i in code if i in at]
    if not code:
        raise RuntimeError('no code')
    lo, hi = min(at[i] for i in code), max(at[i] + elf.sec[i][5] for i in code)
    if (hi - lo) // 4 > words + 16 * len(code) + 60:
        raise RuntimeError('the code sections are not side by side')
    marks = {}
    for name, kind, sec, value, _ in elf.syms:
        if name[:2] in ('$x', '$d'):
            marks.setdefault(sec, []).append((value, name[1] == 'x'))

    def is_code(sec, v):
        r = True
        for m, x in sorted(marks.get(sec, [])):
            if m > v:
                break
            r = x
        return r
    defs, seen = [], set()
    for x in sorted(o.defs, key=lambda x: (x.section, x.value, x.bind == 0)):
        if x.section in at and x.size and (x.section, x.value) not in seen:
            seen.add((x.section, x.value))
            defs.append(x)
    site_of, fn_of, sites, tramp_at, tramp = [0] * ((hi - lo) // 4), [0] * ((hi - lo) // 4), [(0, 0, 0, 0, 0)], where['tramp'], []
    back = {}
    ext = {where['t_' + u] for u in und if 't_' + u in where}

    def emit(pc, w, cls, fn, body):
        k = len(sites)
        rec = where['sites'] + 32 * k
        here = tramp_at + 4 * len(tramp)
        tramp.extend([0xd51bd050, *move(16, rec), jump(here + 12, where['hook_common'])])
        sites.append((pc, w, cls, fn, here + 16))
        tramp.append(0xd53bd050)
        for x in body(here + 20):
            tramp.append(x)
        return k
    for fn, x in enumerate(defs, 1):
        base = at[x.section] + x.value
        end = x.size // 4
        for i in range(end):
            pc = base + 4 * i
            if not is_code(x.section, x.value + 4 * i):
                continue
            w = word(pc)
            fn_of[(pc - lo) // 4] = fn
            cls = classes(w) | (8 if i == 0 else 0)
            fall = i == end - 1 and not any(w & m == v for m, v in STOPS)
            if w & 0xffffffe0 == 0xd53bd040 and not cls:
                v = (where['tls_area'] >> 12) - (pc >> 12)
                struct.pack_into('<I', data, off(pc), 0x90000000 | (v & 3) << 29 | (v >> 2 & 0x7ffff) << 5 | w & 31)
                continue
            if not cls and not fall:
                if w >> 26 == 0x25 and pc + sx(w & 0x3ffffff, 26) * 4 in ext:
                    site_of[(pc - lo) // 4] = len(sites)
                    sites.append((pc, w, 128, fn, 0))
                continue
            start = tramp_at + 4 * len(tramp)
            k = emit(pc, w, cls, fn, lambda a: relocate(w, pc, a))
            site_of[(pc - lo) // 4] = k
            back[start] = pc
            if fall:
                emit(pc, w, 32, fn, lambda a: [])
            else:
                tramp.append(jump(tramp_at + 4 * len(tramp), pc + 4))
            struct.pack_into('<I', data, off(pc), jump(pc, start))
    names, sects = {}, []

    def sect(a, z, writable, name):
        if z > a:
            names[SECTION + len(sects)] = name
            sects.append((a, z, writable, SECTION + len(sects)))
    for i, s in enumerate(elf.sec):
        if i not in at:
            continue
        syms, cur = sorted({(v, z, n) for n, k, sec, v, z in elf.syms if sec == i and k in (1, 6) and z}), 0
        w = s[2] & 1
        if s[2] & 4:
            sect(at[i], at[i] + s[5], 0, 'code')
            continue
        for v, z, n in syms:
            if v < cur:
                continue
            sect(at[i] + cur, at[i] + v, w, '-' + elf.section(i))
            sect(at[i] + v, at[i] + v + z, w, n)
            cur = v + z
        sect(at[i] + cur, at[i] + s[5], w, '-' + elf.section(i))
    for n, k, sec, v, z in elf.syms:
        if sec == 0xfff2 and n in where:
            sect(where[n], where[n] + z, 1, n)
    for i, s in enumerate(img.sec):
        if img.section(i) in ('.got', '.got.plt'):
            sect(s[3], s[3] + s[5], 0, 'got')
    if 't___stack_chk_guard' in where:
        sect(where['t___stack_chk_guard'], where['t___stack_chk_guard'] + 8, 0, 'guard')
    debug, vars_ = Vars(elf), []
    ids = {(x.section, x.value): fn for fn, x in enumerate(defs, 1)}
    for w, l in getattr(debug, 'vars', []):
        for how, o_, size, name in l:
            if w in ids and len(vars_) < nv:
                names[FRAME + len(vars_)] = name
                vars_.append((ids[w], how, o_, size, FRAME + len(vars_)))
    if len(sites) > ns or len(sects) > nd or len(tramp) > words * 16 + 64:
        raise RuntimeError('a table of the harness is too small')

    def lay(name, fmt, rows):
        a = off(where[name])
        for k, r in enumerate(rows):
            struct.pack_into(fmt, data, a + k * struct.calcsize(fmt), *r)
    lay('sites', '<IIIIQQ', [(p, w, c, f, 0, t) for p, w, c, f, t in sites])
    lay('nsites', '<i', [(len(sites) - 1,)])
    lay('site_of', '<I', [(v,) for v in site_of])
    lay('fn_of', '<I', [(v,) for v in fn_of])
    lay('text_lo', '<I', [(lo,)])
    lay('text_hi', '<I', [(hi,)])
    lay('sects', '<QQii', sects)
    lay('nsects', '<i', [(len(sects),)])
    lay('vars', '<iiiii', vars_)
    lay('nvars', '<i', [(len(vars_),)])
    lay('entries', '<I', [(at[x.section] + x.value,) for x in defs])
    lay('nentries', '<i', [(len(defs),)])
    lay('tramp', '<I', [(v,) for v in tramp])
    with open(exe, 'wb') as f:
        f.write(data)
    os.chmod(exe, 0o755)
    r = subprocess.run(['qemu-aarch64', '-cpu', 'max,pauth=off', exe], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, errors='replace', timeout=900)
    if not r.stdout.endswith('E\tend\n'):
        raise RuntimeError(f'the run stopped with {r.returncode}: ' + (r.stdout[-200:] + r.stderr[-200:]))
    with open(os.path.join(b.out, 'raw', stem + (f'.{STATE["seed"]}' if STATE['seed'] else '')), 'w') as f:
        f.write(r.stdout)
    starts = sorted(back)

    def locate(pc):
        if tramp_at <= pc < tramp_at + 4 * len(tramp):
            import bisect
            pc = back[starts[bisect.bisect_right(starts, pc) - 1]]
        if lo <= pc < hi and fn_of[(pc - lo) // 4]:
            x = defs[fn_of[(pc - lo) // 4] - 1]
            v = pc - at[x.section]
            return x.name, v - x.value, o.debug.line(x.section, v), word_of.get(pc, 0)
        return '?', pc, '', 0
    word_of = {s[0]: s[1] for s in sites}
    res = {n: dict(runs=[None] * NIN, sites=[], inputs={}) for n, _, _ in funs}
    for l in r.stdout.splitlines():
        t = l.split('\t')
        if t[0] == 'R':
            if t[3] == 'skipped':
                res[t[1]]['runs'][int(t[2])] = dict(code='skipped')
                continue
            res[t[1]]['runs'][int(t[2])] = dict(code=NAMES[int(t[3])], at=locate(int(t[4], 16)) if t[4] != '0' else None, addr=int(t[5], 16), near=int(t[6]), obj=int(t[7]), size=int(t[8]), dir=int(t[9]), lib='' if t[10] == '-' else t[10],
                                                hash=t[11], unwritten=locate(int(t[12], 16)) if t[12] != '0' else None, same=t[13])
        elif t[0] == 'S':
            res[t[1]]['sites'].append((locate(int(t[2], 16)), int(t[3]), int(t[4], 16), int(t[5]), int(t[6]), int(t[7]), int(t[8])))
        elif t[0] == 'I':
            res[t[1]]['inputs'][int(t[2])] = t[3]
    empty = {x.name for x in o.defs if not x.size}
    shutil.rmtree(d, ignore_errors=True)
    return res, names, [x.name for x in defs], empty, {x.name for x in o.defs if x.bind == 0}


BOUNDS = ('out-of-bounds-index', 'stack-buffer-overflow', 'stack-buffer-underflow', 'global-buffer-overflow', 'dynamic-stack-buffer-overflow', 'unknown-crash')
SILENT = {6: ('div0', ('integer-divide-by-zero', 'float-divide-by-zero')), 7: ('min_div', ('signed-integer-overflow', 'integer-divide-by-zero')), 8: ('shift', ('invalid-shift-base', 'invalid-shift-exponent', 'shift-exponent', 'shift-base'))}


def inputs_of(mask):
    return [i for i in range(NIN) if mask >> i & 1]


def saves(w):
    r = range(8, 16) if w >> 26 & 1 else range(19, 31)
    return w >> 5 & 31 == 31 and w & 31 in r and (w & 0x3a000000 != 0x28000000 or w >> 10 & 31 in r)


def direct(w):
    return w >> 5 & 31 in (29, 31) and not (w & 0x3b200c00 == 0x38200800)


def judge(name, a, text, names, local=False):
    out, only = [], {}
    text = text or [dict(end='none', hash='', errors=[])] * NIN
    good = {i for i in range(NIN) if text[i]['end'] in ('ok', 'ended') and not text[i]['errors']}
    bounds = {i for i in range(NIN) for e in text[i]['errors'] if e['kind'] in BOUNDS}
    for i, r in enumerate(a['runs']):
        if local and r and i in good and (r['code'] not in ('ok', 'ended', 'long', 'skipped', 'stack') or r.get('same') == 'differ'):
            only['own_call_form'] = r.get('at') or (name, 0, '', 0)
            continue
        if r and r['code'] == 'result':
            out.append((9, i, 'result', None, f'the result {WHY[r["near"]]}', 'run'))
        if not r or r['code'] in ('ok', 'ended', 'long', 'skipped', 'stack', 'result'):
            if r and r['code'] in ('ok', 'ended', 'result') and r['same'] == 'differ':
                sure = any(e['kind'] == 'uninitialized' for e in text[i]['errors'])
                out.append((0, i, 'unwritten', r['unwritten'], 'the result depends on garbage' + ('' if sure else ', the C text does not show it'), 'run'))
            continue
        kind, detail = r['code'], ''
        if r['lib'] and kind in ('outside', 'null', 'freed', 'readonly', 'contract'):
            kind, detail = 'contract', f'{r["lib"]}: {r["code"]}'
        if r['size']:
            detail += f' {"write" if r["dir"] & 2 else "read"} of {r["size"]} bytes, {r["near"]:+d}'
        out.append((3 if kind in ('return_address', 'canary', 'jump', 'signal') else 0, i, kind, r['at'], detail.strip(), 'run'))
    legit, touched = {}, collections.defaultdict(dict)
    for at, obj, mask, near, nearobj, dir_, size in a['sites']:
        if obj in SILENT:
            kind, wants = SILENT[obj]
            for i in inputs_of(mask):
                l = [e for e in text[i]['errors'] if e['kind'] in wants or kind == 'min_div' and 'division' in e['msg']]
                if l:
                    out.append((2, i, kind, at, l[0]['msg'], 'run+text'))
                    break
            else:
                only.setdefault(kind, at)
            continue
        if obj == 5:
            only.setdefault('unwritten', at)
            continue
        touched[at][obj] = mask, near, nearobj, dir_, size
    spread = {}
    for at, objs in touched.items():
        legit = {o for o, x in objs.items() if set(inputs_of(x[0])) & good}
        for o, (mask, near, nearobj, dir_, size) in objs.items():
            name_ = names.get(o, {1: 'no variable', 2: 'the frame of a caller', 4: 'no symbol', 100: 'lent memory'}.get(o, '?'))
            hit = [i for i in inputs_of(mask) if i in bounds]
            if o in legit or not hit or o in (1, 2) and saves(at[3]):
                continue
            i = hit[0]
            others = sorted({names.get(x, '-') for x in objs if x != o})
            if legit or len(objs) > 1 and not direct(at[3]):
                out.append((1, i, 'contract' if at[3] >> 26 == 0x25 else 'crosses', at, f'{"write" if dir_ & 2 else "read"} in {name_}, else in {" ".join(others) or "-"}', 'run+text'))
                continue
            lines = {e['line'] for e in text[i]['errors'] if e['kind'] in BOUNDS}
            wanted = {e['name'] for e in text[i]['errors'] if e['kind'] in BOUNDS and e['name']}
            line = int(at[2].rsplit(':', 1)[1]) if ':' in at[2] else -1
            if o in (1, 4) and line in lines and (names.get(nearobj) in wanted or not wanted and 0 <= near < 64):
                (out if not direct(at[3]) else spread.setdefault(line, [])).append((1, i, 'crosses', at, f'{"write" if dir_ & 2 else "read"} in {name_}, {near:+d} from {names.get(nearobj, "-")}', 'run+line'))
    for l in spread.values():
        out += l[:1]
    for at, objs in touched.items():
        line = int(at[2].rsplit(':', 1)[1]) if ':' in at[2] else -1
        for o, (mask, near, nearobj, dir_, size) in objs.items():
            if o in (1, 2) and saves(at[3]):
                continue
            for i in inputs_of(mask):
                l = [e for e in text[i]['errors'] if e['kind'] in BOUNDS and e['line'] == line and e.get('dir', 3) & dir_]
                if l and names.get(o, '') not in {e['name'] for e in l if e['name']}:
                    only.setdefault('neighbour', at)
    out.sort(key=lambda x: (x[0], x[1]))
    return out, only, good, bounds


def text_kind(errors):
    for e in errors:
        k = e['kind']
        return k, e['line'], e['msg']
    return '', 0, ''


def slow(run):
    return run['end'] == 'late' or any(e['kind'] == 'stack-overflow' for e in run['errors'])


def one_source(job):
    b, src, funs, objs, corpus, *more = job
    STATE.update(lits=literals(os.path.join(corpus, 'src', src)), seed=more[0] if more else 0)
    STATE['leaves'] = []
    try:
        STATE['leaves'] = open_globals(objs[0][0]) if STATE['seed'] else []
    except (dwarf.Bad, KeyError, TypeError) as e:
        print(f'{src}: globals not read: {e}', file=sys.stderr)
    rows, texts, raw, note = [], [], {}, ''
    try:
        text, shown = text_run(b, os.path.join(corpus, 'src', src), funs)
    except Exception as e:
        text, shown, note = {}, {}, f'C text: {" ".join(str(e).split())[:300]}'
    for n, _, _ in funs:
        l = text.get(n)
        if not l:
            texts.append([src, n, 'fault', '', '', '', '', note])
            continue
        bad = [i for i in range(NIN) if l[i]['errors']]
        k, line, msg = text_kind(l[bad[0]]['errors']) if bad else ('', 0, '')
        ends = collections.Counter(x['end'] for x in l)
        texts.append([src, n, 'bad' if bad else 'clean', k, line or '', shown.get((n, bad[0]), f'input {bad[0]}') if bad else '', msg, ' '.join(f'{a}:{c}' for a, c in sorted(ends.items()))])
    for o, spec in objs:
        base = os.path.basename(o)
        try:
            res, names, defs, empty, local = a64_run(b, o, spec)
        except Exception as e:
            why = ' '.join(str(e).split())[:300] or type(e).__name__
            if not isinstance(e, RuntimeError):
                traceback.print_exc()
            rows += [[base, n, 'fault', '', '', '', '', '', '', '', why] for n, _, _ in spec]
            continue
        found, reached = {}, collections.Counter()
        for n, a in res.items():
            events, only, good, bounds = judge(n, a, text.get(n), names, n in local)
            for at, *_ in a['sites']:
                reached[at[0]] += 1
            c = collections.Counter(r['code'] for r in a['runs'] if r)
            both = [i for i in good if a['runs'][i] and a['runs'][i]['code'] in ('ok', 'ended')]
            other = sum(text[n][i]['hash'] != a['runs'][i]['hash'] for i in both) if n in text else 0
            tbad = [i for i in range(NIN) if n in text and text[n][i]['errors']]
            tk = text_kind(text[n][tbad[0]]['errors']) if tbad else ('clean' if n in text else 'fault', 0, '')
            notes = [' '.join(f'{k}:{v}' for k, v in sorted(c.items()))]
            late = sum(1 for i in range(NIN - 2) if n in text and slow(text[n][i]) and a['runs'][i] and a['runs'][i]['code'] == 'long')
            if late:
                notes.append(f'late:{late} of them also in the C text')
            if other:
                notes.append(f'other result than the C text on {other} of {len(both)} inputs')
            m_only = ' '.join(f'{k}@{at[0]}+{at[1]:#x}' for k, at in sorted(only.items()))
            if events:
                _, i, kind, at, detail, basis = events[0]
                for e in events:
                    if e[3] and e[3][0] != n:
                        found.setdefault(e[3][0], (n, e))
                where = f'{at[0]}+{at[1]:#x}' if at else ''
                if STATE['leaves'] and i % 4 == 1:
                    basis += '+globals'
                rows.append([base, n, 'bad', kind, where, at[2] if at else '', a['inputs'].get(i) or shown.get((n, i), f'input {i}'), basis, f'{tk[0]}:{tk[1]}', m_only, '; '.join([detail, *notes])])
            else:
                inner = [e for i in tbad for e in text[n][i]['errors'] if e['kind'] == 'out-of-bounds-index' and not any(x['kind'] != 'out-of-bounds-index' for x in text[n][i]['errors'])]
                if inner:
                    notes.insert(0, 'an index leaves an array inside one object')
                unsure = 'neighbour' in only
                if unsure:
                    notes.insert(0, 'the C text leaves its array on this line, the machine code still reaches something else there')
                rows.append([base, n, 'unsure' if unsure else 'clean', '', '', '', '', 'run', f'{tk[0]}:{tk[1]}', m_only, '; '.join(notes)])
        said = {n for n, _, _ in spec}
        for n in defs:
            if n not in said:
                if n in found:
                    who, e = found[n]
                    rows.append([base, n, 'bad', e[2], f'{e[3][0]}+{e[3][1]:#x}', e[3][2], f'called by {who}', e[5], '', '', e[4]])
                else:
                    rows.append([base, n, 'clean' if reached[n] else 'unrun', '', '', '', '', 'run', '', '', f'no signature; reached by {reached[n]} places of other functions' if reached[n] else 'no signature, and no run came here'])
        rows += [[base, n, 'bad', 'end', '', '', '', 'words', '', '', 'the function has no instruction'] for n in empty if n in said]
    return src, rows, texts


HEAD = ['object', 'function', 'verdict', 'kind', 'place', 'source', 'input', 'basis', 'c_text', 'machine_only', 'note']
TEXT_HEAD = ['src', 'function', 'verdict', 'kind', 'line', 'input', 'message', 'runs']


def twins(rows, manifest):
    by = {(r[0], r[1]): r for r in rows}
    for m in manifest:
        r = by.get((m['object'], m['function']))
        right = by.get((m['object'], re.sub(r'_bad\d*$', '_ok', m['function'])))
        if r and right and right is not r and r[2] == 'clean' and right[2] == 'clean' and 'unwritten@' in r[9] and 'unwritten@' not in right[9]:
            r[2:8] = ['bad', 'unwritten', re.search(r'unwritten@(\S+)', r[9])[1], '', '', 'load']
            r[10] = 'loads bytes that nobody wrote, the right twin does not; no result changed; ' + r[10]
    for m in manifest:
        r = by.get((m['object'], m['function']))
        if not r or r[2] != 'clean' or m.get('twin', 'ok') == 'ok' or not ('late:' in r[10] or 'stack:' in r[10]):
            continue
        right = by.get((m['object'], re.sub(r'_bad\d*$', '_ok', m['function'])))
        what = 'endless' if 'late:' in r[10] else 'stack'
        if right and right is not r and not ('late:' in right[10] or 'stack:' in right[10]):
            r[2:8] = ['bad', what, '', '', '', 'limit']
            r[10] = 'no end inside the limit on inputs where the right twin ends; ' + r[10]
        else:
            r[2] = 'unsure'
            r[10] = 'no end inside the limit, for the right twin neither; ' + r[10]


def write(path, head, rows):
    with open(path + '.part', 'w') as f:
        f.write('\t'.join(head) + '\n' + ''.join('\t'.join(str(x).replace('\t', ' ').replace('\n', ' ') for x in r) + '\n' for r in rows))
    os.replace(path + '.part', path)


def load(corpus):
    with open(os.path.join(corpus, 'functions.json')) as f:
        fs = json.load(f)['functions']
    with open(os.path.join(corpus, 'manifest.tsv')) as f:
        manifest = list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))
    return fs, manifest


def work(a, jobs, done, mark):
    with ProcessPoolExecutor(a.jobs) as pool:
        for k, (s, rows, texts) in enumerate(pool.map(one_source, jobs)):
            end = os.path.join(done, s + mark + '.json')
            with open(end + '.part', 'w') as f:
                json.dump([rows, texts], f)
            os.replace(end + '.part', end)
            if k % 20 == 19 or k == len(jobs) - 1:
                print(f'{k + 1} of {len(jobs)} sources', file=sys.stderr, flush=True)


def gather(a, names, done, mark):
    rows, texts = [], []
    for s in names:
        p = os.path.join(done, s + mark + '.json')
        if os.path.exists(p):
            with open(p) as f:
                r, t = json.load(f)
            rows += r
            texts += t
    return rows, texts


def stamp(corpus):
    h = hashlib.sha256(table.__module__.encode())
    for p in [os.path.join(HERE, f) for f in sorted(os.listdir(HERE)) if re.fullmatch(r'(?:truth(?:_a64|_run|_x86)?|ptr_truth|ptr_make)\.(?:py|c|h)', f)] + [os.path.join(corpus, 'functions.json')]:
        with open(p, 'rb') as f:
            h.update(f.read())
    return h.hexdigest()


def fresh(done, now):
    path, old = os.path.join(done, 'STAMP'), ''
    if os.path.exists(path):
        with open(path) as f:
            old = f.read()
    if old != now:
        for f in os.listdir(done):
            if f.endswith('.json'):
                os.remove(os.path.join(done, f))
        with open(path, 'w') as f:
            f.write(now)


def main():
    ap = argparse.ArgumentParser(description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('corpus')
    ap.add_argument('--out', required=True)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--only', help='patterns for the names of the C files, with commas between them')
    ap.add_argument('--objects', help='pattern for the names of the objects')
    ap.add_argument('--rounds', type=int, default=8, help='64 other inputs for wrong twins without an error and their right twins, until one shows it or the rounds are used; from round 2 on a quarter of them with other contents of the global variables')
    ap.add_argument('--again', action='store_true', help='run a source again that has a result; results of another version of these programs or of another contract file are dropped anyway')
    a = ap.parse_args()
    fs, manifest = load(a.corpus)
    src_of = {m['object']: os.path.basename(m.get('src') or m['object'].split('.')[0] + '.c') for m in manifest}
    byobj = {}
    for f in fs:
        byobj.setdefault(os.path.basename(f['object']), []).append((f['name'], f['args'], f['ret']))
    bysrc = {}
    for o, l in byobj.items():
        if a.objects and not fnmatch.fnmatch(o, a.objects):
            continue
        bysrc.setdefault(src_of.get(o) or o.split('.')[0] + '.c', []).append((os.path.join(a.corpus, 'obj', o), l))
    os.makedirs(a.out, exist_ok=True)
    b = Build(a.out)
    done = os.path.join(a.out, 'done')
    os.makedirs(done, exist_ok=True)
    fresh(done, stamp(a.corpus))
    jobs = []
    for s, objs in sorted(bysrc.items()):
        if a.only and not any(fnmatch.fnmatch(s, p) for p in a.only.split(',')):
            continue
        if not a.again and os.path.exists(os.path.join(done, s + '.json')):
            continue
        funs = {}
        for _, l in objs:
            for f in l:
                funs.setdefault(f[0], f)
        jobs.append((b, s, list(funs.values()), objs, a.corpus, 0))
    work(a, jobs, done, '')
    rows, texts = gather(a, sorted(bysrc), done, '')
    kind = {m['function']: m.get('twin', 'ok') for m in manifest}
    for seed in range(1, a.rounds):
        hit = {r[1] for r in rows if r[2] == 'bad' and r[3] != 'result'} | {t[1] for t in texts if t[2] == 'bad'}
        quiet = {n for n, k in kind.items() if k not in ('ok', 'right') and n not in hit}
        more = []
        for s, objs in sorted(bysrc.items()):
            stems = {re.sub(r'_bad\d*$', '', f[0]) for _, l in objs for f in l if f[0] in quiet}
            part = [(o, [f for f in l if re.sub(r'_(ok|bad\d*)$', '', f[0]) in stems]) for o, l in objs]
            part = [(o, l) for o, l in part if l]
            if not part or a.only and not any(fnmatch.fnmatch(s, p) for p in a.only.split(',')) or not a.again and os.path.exists(os.path.join(done, f'{s}.{seed}.json')):
                continue
            more.append((b, s, list({f[0]: f for _, l in part for f in l}.values()), part, a.corpus, seed))
        print(f'round {seed + 1}: {len(quiet)} wrong twins without an error, {len(more)} sources', file=sys.stderr, flush=True)
        work(a, more, done, f'.{seed}')
        again, said = gather(a, sorted(bysrc), done, f'.{seed}')
        twins(again, manifest)
        for old, new, name in ((rows, again, lambda r: (r[0], r[1])), (texts, said, lambda r: (r[0], r[1]))):
            at = {name(r): r for r in old}
            for r in new:
                old = at.get(name(r))
                if old and len(r) == len(HEAD) and (r[2] == 'unsure' and old[2] == 'clean' or r[2] == 'bad' and r[3] != 'result' and old[3] == 'result' and not r[6].startswith('called by ') and not r[7].endswith('+globals')):
                    old[:] = r
                    continue
                if r[2] != 'bad' or r[6].startswith('called by ') or not old or old[2] not in ('clean', 'unrun', 'unsure'):
                    if len(r) == len(HEAD) and name(r) in at and at[name(r)][8].startswith('clean') and r[8]:
                        at[name(r)][8] = r[8]
                    continue
                if len(r) == len(HEAD) and r[7].endswith('+globals'):
                    right = re.sub(r'_bad\d*$', '_ok', r[1])
                    if right == r[1] or any(x[0] == r[0] and x[1] == right and x[2] == 'bad' for x in new):
                        at[name(r)][10] += f'; with other contents of the globals: {r[3]} at {r[4]}'
                        continue
                at[name(r)][:] = r
    twins(rows, manifest)
    write(os.path.join(a.out, 'truth.tsv'), HEAD, rows)
    write(os.path.join(a.out, 'text.tsv'), TEXT_HEAD, texts)
    c = collections.Counter(r[2] for r in rows)
    if not a.only and not a.objects:
        version = ''
        if os.path.exists(os.path.join(a.corpus, 'VERSION')):
            with open(os.path.join(a.corpus, 'VERSION')) as f:
                version = f.read().split('\n')[0]
        with open(os.path.join(a.out, 'VERSION'), 'w') as f:
            f.write(f'corpus version {version}, {len(rows)} functions, {a.rounds} rounds\n')
    print(len(rows), 'functions:', ', '.join(f'{v} {k}' for k, v in c.most_common()))


if __name__ == '__main__':
    main()
