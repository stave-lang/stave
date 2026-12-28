#!/usr/bin/env python3
import argparse, os, random, re, subprocess, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import chain, objects
printer = chain.printer

ABOUT = '''Clean Stave, written by hand, against old AArch64 functions.
Steps: 1 lift the old functions, 2 emit the IR of the clean Stave text, 3 write DIR/NAME_code.lean (old bytes, model, IR) and,
if it is not there yet, DIR/NAME_port.lean (one statement per function with the first tactics), 4 run the model and the compiled
Stave text on --cases inputs, stop at a difference, 5 let Lean check the proofs. Step 4 proves nothing, it finds a wrong text early.
The proofs in NAME_port.lean are yours; a run never overwrites that file. Needs once: cd formal; lake build A64Stave a64refine.'''


READ = {'u32': 'half({})', 'u64': 'word({})', 'usize': 'word({}) as usize', 'i32': 'half({}) as% i32', 'i64': 'word({}) as% i64'}
SHOW = {'u32': '{} as u64', 'u64': '{}', 'usize': '{} as u64', 'i32': '({} as% u32) as u64', 'i64': '{} as% u64'}


CASES = '''import {module}

class Say (α : Type) where
  say : α → String

instance {{n : Nat}} : Say (BitVec n) := ⟨fun v => toString v.toNat⟩
instance {{n : Nat}} : Say (Option (BitVec n)) := ⟨fun v => match v with | some v => toString v.toNat | none => "none"⟩

open Say in
#eval IO.println ("cases " ++ " ".intercalate [{calls}])
'''


def driver(name, text):
    arms = ''
    for k, (f, args, ret) in enumerate(printer.functions(text)):
        bad = sorted({t for t in [*args, ret] if t not in READ})
        if bad:
            raise SystemExit(f'{f}: type {", ".join(bad)}, only u32, u64, usize, i32, i64 are supported')
        call = ', '.join(READ[t].format(f'i + {j}usize') for j, t in enumerate(args))
        arms += f'    if which == {k}u64 {{\n        return {SHOW[ret].format(f"ops.{f}({call})")};\n    }}\n'
    return printer.MAIN.format(name=name, arms=arms)


def lean(a, path, out=None, limit=None):
    env = dict(os.environ, LEAN_NUM_THREADS=str(a.threads), LEAN_PATH=os.pathsep.join([a.out, os.path.join(chain.FORMAL, '.lake', 'build', 'lib', 'lean')]))
    cmd = [a.lean, *(['-o', out] if out else []), path]
    try:
        r = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=limit or a.lean_limit, cwd=a.out)
    except subprocess.TimeoutExpired:
        if limit:
            return None, ''
        raise SystemExit(f'{path}: no answer in {a.lean_limit} s')
    return r.returncode, r.stdout + r.stderr


def pick(rng, bits):
    k = rng.randrange(4)
    if k == 0:
        return rng.choice([0, 1, 2, 7, 8, 2 ** 31, 2 ** 32 - 1, 2 ** (bits - 1), 2 ** (bits - 1) - 1, 2 ** bits - 1]) % 2 ** bits
    return rng.getrandbits(rng.randint(1, bits) if k == 1 else bits)


def program(a, k, rows):
    path = os.path.join(a.out, a.name + '.program')
    words = [str(k), str(len(rows)), str(len(rows[0])), *[str(v) for r in rows for v in r]]
    try:
        if a.vm:
            script = 'f=$(mktemp) && cat > $f && chmod +x $f && timeout $1 $f $2; e=$?; rm -f $f; exit $e'
            cmd = ['limactl', 'shell', '--workdir', '/tmp', a.vm, 'sh', '-c', script, 'sh', str(a.case_limit), ' '.join(words)]
            with open(path, 'rb') as f:
                r = subprocess.run(cmd, stdin=f, capture_output=True, text=True, timeout=a.case_limit + 30)
        else:
            os.chmod(path, 0o755)
            r = subprocess.run([path, *words], capture_output=True, text=True, timeout=a.case_limit)
    except subprocess.TimeoutExpired:
        return None
    return r.stdout.split() if r.returncode in (0, 124) else [*r.stdout.split(), f'stopped with exit {r.returncode}']


def differ(a, sym, name, order, names):
    args, ret = order[sym][1]
    if not args:
        return None
    bits = [32 if t == 'w' else 64 for t in args]
    rng = random.Random(sym)
    rows = [[pick(rng, b) for b in bits] for _ in range(a.cases)]
    old = 'old_' + sym.replace('.', '_')
    calls = ', '.join(f'say ({old} ' + ' '.join(f'{v}#{b}' for v, b in zip(r, bits)) + ')' for r in rows)
    path = os.path.join(a.out, f'{a.name}_cases.lean')
    with open(path, 'w') as f:
        f.write(CASES.format(module=a.name + '_code', calls=calls))
    code, out = lean(a, path, limit=a.case_limit)
    found = re.search(r'^cases (.*)$', out, re.M)
    if code or not found:
        print(f'{sym}: the model gave no answer in {a.case_limit} s, nothing was compared' if code is None else f'{sym}: the model was not run\n{out[-500:]}')
        return None
    got = program(a, names.index(name), rows)
    if got is None:
        print(f'{sym}: the Stave function gave no answer in {a.case_limit} s, nothing was compared')
        return None
    for r, x, y in zip(rows, found[1].split(), [*got, 'nothing']):
        if x != y:
            return f'{sym}({", ".join(map(str, r))}): old {x}, Stave {y}'
    return None


def refine(a, ir, req, want, *mode):
    cmd = [os.path.join(chain.BIN, 'a64refine'), *mode, a.name, ir, req, *want]
    return subprocess.run(cmd, capture_output=True, text=True, timeout=a.tool_limit)


def main():
    ap = argparse.ArgumentParser(description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('object')
    ap.add_argument('symbols', nargs='+', help='SYMBOL, or SYMBOL=NAME when the Stave function has another name')
    ap.add_argument('--ops', required=True, metavar='FILE', help='the clean Stave text')
    ap.add_argument('--sigs', help='functions.json with argument and result types of the old functions')
    ap.add_argument('--args', help='argument types of the symbols, for example u32,u64')
    ap.add_argument('--ret', help='result type of the symbols')
    ap.add_argument('--with', dest='more', nargs='+', action='extend', default=[], help='more object files for callees')
    ap.add_argument('--out', required=True)
    ap.add_argument('--name', default='port')
    chain.machine(ap)
    ap.add_argument('--limit', type=int, default=180)
    ap.add_argument('--tool-limit', type=int, default=300)
    ap.add_argument('--lean-limit', type=int, default=580)
    ap.add_argument('--threads', type=int, default=4)
    ap.add_argument('--no-lean', action='store_true', help='stop after step 3: nothing is proved then')
    ap.add_argument('--cases', type=int, default=100, help='inputs per function in step 4')
    ap.add_argument('--case-limit', type=int, default=20, help='seconds per function in step 4')
    a = ap.parse_args()
    if not re.fullmatch(r'[a-z][a-z0-9_]*', a.name):
        ap.error('--name: a small letter, then small letters, digits, _')
    a.out = os.path.abspath(a.out)
    pkg = os.path.join(a.out, a.name)
    code, port = (os.path.join(a.out, f'{a.name}_{k}.lean') for k in ('code', 'port'))
    os.makedirs(a.out, exist_ok=True)
    pairs = [s.partition('=')[::2] for s in a.symbols]
    symbols = [s for s, _ in pairs]
    want = [f'{s}=ops.{t or s}' for s, t in pairs]
    _, order, refused = printer.collect([a.object, *a.more], symbols, False, a.sigs, a.args, a.ret)
    for s, why in refused.items():
        print(f'{s} refused: {why}', file=sys.stderr)
    real = [n for n, v in order.items() if 'd' in (*v[1][0], v[1][1])]
    if real:
        print(f'{real[0]} refused: f64 arguments and results are for chain.py, a proof against your own Stave text takes integers only', file=sys.stderr)
        raise SystemExit(1)
    req = os.path.join(a.out, a.name + '.requests')
    with open(req, 'w') as f:
        f.write(''.join(l + '\n' for l in objects.request(order)))
    with open(a.ops) as f:
        text = f.read()
    printer.write_package(pkg, text)
    with open(os.path.join(pkg, 'src', 'main.stv'), 'w') as f:
        f.write(driver(a.name, text))
    ir = chain.build_step(a, pkg)
    r = refine(a, ir, req, want)
    sys.stderr.write(r.stderr)
    if not r.stdout:
        raise SystemExit(1)
    with open(code, 'w') as f:
        f.write(r.stdout)
    if not os.path.exists(port):
        with open(port, 'w') as f:
            f.write(refine(a, ir, req, want, '--port', f'{a.name}_code').stdout)
    print(code, port)
    if a.no_lean:
        raise SystemExit(1 if refused or r.returncode else 0)
    bad, out = lean(a, code, code[:-5] + '.olean')
    if bad:
        raise SystemExit(out)
    names = [f for f, _, _ in printer.functions(text)]
    wrong = [d for s, t in pairs if a.cases and s in order for d in [differ(a, s, t or s, order, names)] if d]
    if wrong:
        print('\n'.join(wrong) + '\nThe functions differ, no proof exists: correct the Stave text.')
        raise SystemExit(1)
    if a.cases:
        print(f'no difference in {a.cases} cases for each function that gave an answer')
    bad, out = lean(a, port)
    print(out, end='')
    proved = {}
    for n, l in re.findall(r"'(\w+)\.port_joined' depends on axioms: \[([^\]]*)\]", out):
        proved[n] = set(l.replace(',', ' ').split()) <= chain.AXIOMS
    left = 0
    for s in symbols:
        ok = proved.get('old_' + s.replace('.', '_'), False)
        left += not ok
        print(s, 'proved' if ok else 'not proved', sep='\t')
    raise SystemExit(1 if left or bad else 0)


if __name__ == '__main__':
    chain.guarded(main)
