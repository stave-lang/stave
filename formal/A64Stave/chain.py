#!/usr/bin/env python3
import argparse, io, json, os, re, shutil, subprocess, sys, tarfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.dirname(HERE)
BIN = os.path.join(FORMAL, '.lake', 'build', 'bin')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
SAFETY = ['function', 'address', 'kind', 'verdict', 'theorem', 'detail']
FLOATS = 'under the hypothesis FloatsOk (the float operations of the IR follow the rules of the language) and with FPCR = 0 in the old code'
COLUMNS = ['function', 'lifted', 'printed', 'compiled', 'accepted', 'joined', 'kernel', 'old', 'new', 'reason', 'note']
MARK = '// not proved: '
WHOLE, PART = 500, 250
NOT_LIFTER = ('float operation', 'the result depends on the bits of a NaN', 'division', 'frame', 'shift', 'name', 'offset', 'recursion')
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import objects
printer = __import__('print')

ABOUT = '''From an old AArch64 object file to Stave source, its IR, and one Lean file with the proof that both compute the same.
Steps: 1 lift and print, 2 emit the IR and build the program from the IR text, 3 compare and write the Lean file, 4 let Lean check it,
5 with --safety: search and prove what can stop or hide a trap (needs a64safe).
Needs: python3, Lean of formal/lean-toolchain, a stave compiler with its std folder, and once `cd formal; lake build A64Stave a64print a64join a64safe`.
With --vm NAME step 2 runs in that lima machine, and --stave and --std name files there.
A function that was refused stays in ops.stv, below a line that begins with "// not proved:".
The table of --safety speaks about the machine words, not about the C source. A fault that the compiler folded or removed is not in it:
a / b == 0 becomes a compare, an unused division disappears, x / -1 becomes a negation. "proved" is said of the words alone.
An index past the end of a local array is reported when it leaves the frame area of the function. Inside it the rows "crosses" and "beside" list what
can reach another place that the code uses; padding is not seen.
Functions with f64: the theorem has one hypothesis more, FloatsOk: the float operations of the IR follow the rules of the language. Nobody proves it of the compiler.
A NaN that an operation makes may come back with other bits. The old code runs with FPCR = 0 in the model: a caller in another rounding mode is outside.'''

REMOTE = '''set -e
base="$HOME/{dir}"
mkdir -p "$base"
d=$(mktemp -d "$base/{name}.XXXXXX")
trap 'rm -rf "$d"' EXIT
mkdir "$d/{name}"
tar --warning=no-unknown-keyword -C "$d/{name}" -xf -
cd "$d"
{std}
nice -n 19 timeout {limit} {stave} ir emit {name} --release --target aarch64-linux -o {name}.ir >&2
nice -n 19 timeout {limit} {stave} ir opt {name}.ir > opt.ir
nice -n 19 timeout {limit} {stave} ir build opt.ir -o prog >&2
nice -n 19 timeout {limit} {stave} build {name} --release --target aarch64-linux -o other >&2
cmp prog other >&2 || {{ echo "the program built from the IR text is not the one built from the source" >&2; exit 9; }}
tar -cf - {name}.ir prog
'''


def clean(a, pkg):
    old = re.compile(re.escape(a.name) + r'(_\d+|_one\d+)?\.(lean|log|request|types\.request)|' + re.escape(a.name) + r'\.(ir|program|tsv|requests|safety\.(tsv|lean|log))')
    gone = [os.path.join(a.out, f) for f in os.listdir(a.out) if old.fullmatch(f)]
    gone += [p for p in (os.path.join(pkg, f) for f in ('stave.toml', 'src/ops.stv', 'src/main.stv')) if os.path.exists(p)]
    for f in (a.object, *a.more, a.sigs):
        if f and os.path.realpath(f) in map(os.path.realpath, gone):
            raise SystemExit(f'{f}: this input is a result of an earlier run with --name {a.name}, which is deleted first; take another --out or --name')
    for f in gone:
        os.remove(f)


def print_step(a, pkg):
    wanted, order, refused = printer.collect([a.object, *a.more], a.symbols, a.all, a.sigs, a.args, a.ret)
    r = printer.write_stave(objects.request(order), a.abi, a.tool_limit)
    printed, notes, names, text = [], {}, {}, a.text or r.stdout
    for l in r.stderr.splitlines():
        m = re.match(r'(\S+) (printed |refused: |note: )(.*)', l)
        if m and m[2] == 'printed ':
            printed.append(m[1])
        elif m and m[2] == 'refused: ':
            refused[m[1]] = m[3]
        elif m and m[3].startswith('named '):
            names[m[1]] = m[3][6:]
            if a.abi == 'c':
                notes.setdefault(m[1], []).append(f'the symbol is {m[3][6:]}')
        elif m:
            notes.setdefault(m[1], []).append(m[3])
        else:
            print(l, file=sys.stderr)
    if a.typed:
        for n in printed:
            name, (args, ret) = names.get(n, n.replace('.', '_')), order[n][4]
            more = printer.entry(name, args, ret)
            if more and re.search(rf'\bfn {name}_typed\(', text):
                notes.setdefault(n, []).append(f'no typed entry, the name {name}_typed is taken')
            elif more:
                text += '\n' + more
                a.entries[n] = (name + '_typed', args, ret)
    if printed:
        if not r.stdout:
            raise SystemExit('step 1 failed: the printer gave no text')
        printer.write_package(pkg, text)
    foreign = set(re.findall(r'^pub extern "C" fn (\w+)\(', text, re.M))
    symbols = {}
    for n in printed:
        name = names.get(n, n.replace('.', '_'))
        symbols[n] = name if name in foreign else 'ops.' + name
        if name not in foreign and 'w' in order[n][1][0]:
            notes.setdefault(n, []).append('plain fn: the caller must clear the upper half of a 32-bit argument')
    with open(os.path.join(a.out, a.name + '.requests'), 'w') as f:
        f.write(''.join(l + '\n' for l in objects.request(order)))
    return wanted, order, printed, refused, notes, symbols


def build_step(a, pkg):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w', format=tarfile.USTAR_FORMAT) as t:
        for f in ('stave.toml', 'src/ops.stv', 'src/main.stv'):
            t.add(os.path.join(pkg, f), arcname=f)
    script = REMOTE.format(dir=a.dir, name=a.name, std=f'export STAVE_STD_DIR="{a.std}"' if a.std else '', stave=a.stave, limit=a.limit)
    cmd = ['limactl', 'shell', '--workdir', '/tmp', a.vm, 'sh', '-c', script] if a.vm else ['sh', '-c', script]
    r = subprocess.run(cmd, input=buf.getvalue(), capture_output=True, timeout=4 * a.limit + 60)
    if r.returncode:
        raise SystemExit(f'step 2 failed, exit {r.returncode}:\n' + r.stderr.decode(errors='replace')[-3000:])
    with tarfile.open(fileobj=io.BytesIO(r.stdout)) as t:
        ir = t.extractfile(f'{a.name}.ir').read()
        program = t.extractfile('prog').read()
    path = os.path.join(a.out, a.name + '.ir')
    with open(path, 'wb') as f:
        f.write(b''.join(l for l in ir.splitlines(True) if not re.match(rb'(nodes?|edge|runstack) ', l)))
    with open(os.path.join(a.out, a.name + '.program'), 'wb') as f:
        f.write(program)
    return path


def needs(order, names):
    out = []

    def add(n):
        if n not in out:
            for c in order[n][3]:
                add(c)
            out.append(n)
    for n in names:
        add(n)
    return out


def split(order, names, size):
    groups, cur = [], []
    for n in names:
        cur = needs(order, [*cur, n])
        if size and len(cur) >= size:
            groups.append(cur)
            cur = []
    return groups + ([cur] if cur else [])


def join_step(a, ir, order, names, tag):
    req = os.path.join(a.out, a.name + tag + '.request')
    with open(req, 'w') as f:
        f.write(''.join(l + '\n' for l in objects.request({n: order[n] for n in names})))
    types = os.path.join(a.out, a.name + tag + '.types.request')
    with open(types, 'w') as f:
        f.write(''.join(' '.join([n, name, ret, *args]) + '\n' for n, (name, args, ret) in a.entries.items() if n in names))
    try:
        r = subprocess.run([os.path.join(BIN, 'a64join'), a.name, ir, req, types], capture_output=True, text=True, timeout=a.tool_limit)
    except subprocess.TimeoutExpired:
        return None, {}, {n: f'a64join: no answer in {a.tool_limit} s' for n in names}
    os.remove(req)
    os.remove(types)
    accepted, refused = {}, {}
    for l in r.stderr.splitlines():
        n, _, rest = l.partition(' ')
        if n in names and rest.startswith('accepted '):
            accepted[n] = rest.split()[1]
        elif n in names and rest.startswith('typed '):
            a.typed_ok[n] = f'typed entry {rest.split()[1]}'
        elif n in names and rest.startswith('untyped '):
            a.typed_no[n] = 'no typed entry: ' + rest.removeprefix('untyped ')
        elif n in names:
            refused[n] = re.sub('^refused ', '', rest)
        else:
            print(l, file=sys.stderr)
    if r.returncode not in (0, 1):
        why = (r.stderr.strip().splitlines() or [''])[-1]
        print(f'step 3 failed for {len(names)} functions, exit {r.returncode}: {why}', file=sys.stderr)
        return None, {}, {n: f'a64join, exit {r.returncode}: {why}' for n in names}
    if not accepted:
        return None, accepted, refused
    path = os.path.join(a.out, a.name + tag + '.lean')
    with open(path, 'w') as f:
        f.write(r.stdout)
    a.floats |= set(re.findall(r'(?m)^theorem (old_\w+)\.joined [^\n]*A64Stave\.FloatsOk', r.stdout))
    return path, accepted, refused


def lean_step(a, path, accepted):
    with open(path) as f:
        src = f.read().splitlines()
    now, where = None, []
    for l in src:
        m = re.fullmatch(r'section (old_\w+)', l)
        if m:
            now = m[1]
        elif l.startswith('end old_'):
            now = None
        where.append(now)
    env = dict(os.environ, LEAN_NUM_THREADS=str(a.threads), LEAN_PATH=os.path.join(FORMAL, '.lake', 'build', 'lib', 'lean'))
    t = time.time()
    try:
        r = subprocess.run([a.lean, '--json', '-Dprofiler=true', '-Dprofiler.threshold=1', path], env=env, capture_output=True, text=True, timeout=a.lean_limit, cwd=FORMAL)
        out, code = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        out, code = (e.stdout or b'').decode(errors='replace'), None
    took = time.time() - t
    seconds, errors, axioms, warned = {}, {}, {}, {}
    for l in out.splitlines():
        if not (l.startswith('{') and l.endswith('}')):
            continue
        d = json.loads(l)
        at, text = where[min(d['pos']['line'], len(where)) - 1], d['data']
        if d['severity'] == 'error':
            errors.setdefault(at, text.split('\n')[0])
        elif d['severity'] == 'warning':
            print('warning:', text, file=sys.stderr)
            if at:
                warned.setdefault(at, []).append(' '.join(text.removeprefix(at + ': ').split()))
        for v, u in re.findall(r'type checking took ([\d.]+)(ms|s)\b', text):
            seconds[at] = seconds.get(at, 0) + float(v) / (1000 if u == 'ms' else 1)
        m = re.fullmatch(r"'(old_\w+)\.(\w+)' depends on axioms: \[([^\]]*)\]", text.strip())
        if m:
            axioms.setdefault(m[1], {})[m[2]] = set(m[3].replace(',', ' ').split())
        m = re.fullmatch(r"'(old_\w+)\.(\w+)' does not depend on any axioms", text.strip())
        if m:
            axioms.setdefault(m[1], {})[m[2]] = set()
    if a.keep_log or errors:
        with open(path[:-5] + '.log', 'w') as f:
            f.write(out)
    joined, why = {}, {}
    for n, o in accepted.items():
        ax = axioms.get(o, {})
        if o in errors:
            why[n] = 'Lean: ' + errors[o]
        elif None in errors:
            why[n] = 'Lean: ' + errors[None]
        elif 'joined' not in ax:
            why[n] = f'Lean: no answer in {a.lean_limit} s' if code is None else 'Lean: no theorem'
        elif n in a.typed_ok and 'typed' not in ax:
            why[n] = 'Lean: no theorem for the typed entry'
        elif not all(x <= AXIOMS for x in ax.values()):
            why[n] = 'Lean: axioms ' + ' '.join(sorted(set().union(*ax.values()) - AXIOMS))
        else:
            joined[n] = 'both' if 'bytes_ir' in ax else 'model named'
    print(f'{path}: Lean {took:.0f} s, exit {code}, joined {len(joined)} of {len(accepted)}', file=sys.stderr)
    return joined, {n: seconds.get(o, 0.0) for n, o in accepted.items()}, why, {n: warned.get(o, []) for n, o in accepted.items()}, code is None


def prove(a, ir, order, names, tag, row, files, notes):
    path, accepted, bad = join_step(a, ir, order, names, tag)
    for n in accepted:
        row[n]['accepted'] = 'yes'
    for n, w in bad.items():
        row[n].update(accepted='no', reason=w)
    if path is None:
        return []
    files.append(path)
    if a.no_lean:
        return []
    joined, seconds, why, warned, late = lean_step(a, path, accepted)
    for n in accepted:
        if row[n]['joined'] in ('both', 'model named'):
            continue
        row[n].update(joined=joined.get(n, 'no'), kernel=f'{seconds[n]:.2f}', reason=why.get(n, ''), note='; '.join([*notes.get(n, []), *([FLOATS] if n in joined and accepted[n] in a.floats else []), *(d[n] for d in (a.typed_ok, a.typed_no) if n in d), *warned[n]]))
    return [n for n in accepted if late and n not in joined] if len(names) > 1 else []


def mark(pkg, row, symbols, entries, typed):
    path = os.path.join(pkg, 'src', 'ops.stv')
    left = {}
    for n, s in symbols.items():
        why = '' if row[n]['joined'] in ('both', 'model named') else row[n]['reason'] or 'Lean did not run'
        if why:
            left[s.removeprefix('ops.')] = why
        if n in entries and (why or n not in typed):
            left[entries[n][0]] = why or 'the entry with the C types was refused'
    out = []
    with open(path) as f:
        for l in f:
            m = re.match(r'pub (?:extern "C" )?fn (\w+)\(', l)
            if m and m[1] in left:
                out.append(MARK + ' '.join(left[m[1]].split()) + '\n')
            if not l.startswith(MARK):
                out.append(l)
    with open(path, 'w') as f:
        f.write(''.join(out))


def run_lean(a, path):
    env = dict(os.environ, LEAN_NUM_THREADS=str(a.threads), LEAN_PATH=os.path.join(FORMAL, '.lake', 'build', 'lib', 'lean'))
    with open(path) as f:
        src = f.read().splitlines()
    now, where = '', []
    for l in src:
        m = re.match(r'(?:theorem|def|section|lift_check) (?:safe_)?(old_\w+)', l)
        if m:
            now = m[1]
        where.append(now)
    try:
        r = subprocess.run([a.lean, '--json', path], env=env, capture_output=True, text=True, timeout=a.lean_limit, cwd=FORMAL)
        out, code = r.stdout + r.stderr, r.returncode
    except subprocess.TimeoutExpired as e:
        out, code = (e.stdout or b'').decode(errors='replace'), None
    good, errors = set(), {}
    for l in out.splitlines():
        if not (l.startswith('{') and l.endswith('}')):
            continue
        d = json.loads(l)
        if d['severity'] == 'error':
            errors.setdefault(where[min(d['pos']['line'], len(where)) - 1], d['data'].split('\n')[0])
        m = re.fullmatch(r"'(old_\w+\.\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", d['data'].strip())
        if m and set((m[2] or '').replace(',', ' ').split()) <= AXIOMS:
            good.add(m[1])
    if a.keep_log or errors or code != 0:
        with open(path[:-5] + '.log', 'w') as f:
            f.write(out)
    return good, errors, code


def safety_step(a, refused):
    base = os.path.join(a.out, a.name)
    rows, lean = base + '.safety.tsv', base + '.safety.lean'
    try:
        r = subprocess.run([os.path.join(BIN, 'a64safe'), base + '.requests', rows, lean, str(a.tries)], capture_output=True, text=True, timeout=a.tool_limit)
        failed = r.returncode and f'exit {r.returncode} {r.stderr.strip()}'
    except subprocess.TimeoutExpired:
        failed = f'no answer in {a.tool_limit} s'
    if failed:
        raise SystemExit(f'step 5 failed: a64safe: {failed}; the other results are written, a larger --tool-limit or fewer --tries may help')
    with open(rows) as f:
        table = [l.rstrip('\n').split('\t') for l in f.read().splitlines()[1:]]
    good, errors, code = (set(), {}, 0) if a.no_lean else run_lean(a, lean)
    for t in table:
        old = 'old_' + t[0].replace('.', '_')
        if t[4] and f'{old}.{t[4]}' in good and old not in errors and '' not in errors:
            continue
        if t[3] == 'proved':
            t[3] = 'unknown'
            t[5] = 'not checked by Lean' if a.no_lean else f'Lean: {errors.get(old) or errors.get("") or "no theorem"}' + ('' if code is not None else f', no answer in {a.lean_limit} s')
        t[4] = ''
    seen = {t[0] for t in table}
    table += [[n, '', 'model', 'unknown', '', w] for n, w in refused.items() if n not in seen]
    with open(rows, 'w') as f:
        f.write(''.join('\t'.join(t) + '\n' for t in [SAFETY, *table]))
    count = {}
    for t in table:
        count[t[3]] = count.get(t[3], 0) + 1
    print('safety', rows, ', '.join(f'{v} {k}' for k, v in sorted(count.items())), file=sys.stderr)


def machine(ap):
    ap.add_argument('--stave', default=os.environ.get('STAVE', 'stave'), help='compiler, as the shell of step 2 finds it; default: $STAVE, or stave')
    ap.add_argument('--std', default=os.environ.get('STAVE_STD_DIR', ''), help='STAVE_STD_DIR of the compiler; default: the one that is set here')
    ap.add_argument('--vm', default='', metavar='NAME', help='run the compiler in this lima machine')
    ap.add_argument('--dir', default='.cache/stave/lift', help='the compiler gets a new folder for each run in this one, below the home folder')
    ap.add_argument('--lean', default=shutil.which('lean') or 'lean', help='Lean of formal/lean-toolchain; default: lean in PATH')


def main():
    ap = argparse.ArgumentParser(description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('object')
    ap.add_argument('symbols', nargs='*')
    ap.add_argument('--all', action='store_true', help='every function of the object file; one with a type that is not lifted gets a row that says so')
    ap.add_argument('--sigs', help='functions.json with argument and result types; "object" in an entry tells functions of one name apart')
    ap.add_argument('--args', help='argument types of the symbols, for example u32,u64')
    ap.add_argument('--ret', help='result type of the symbols')
    ap.add_argument('--with', dest='more', nargs='+', action='extend', default=[], help='more object files for callees')
    ap.add_argument('--abi', choices=['c', 'stave'], default='c',
                    help='c: the text is extern "C", its machine code can take the place of the old function; stave: plain fn, for callers in Stave only, a 32-bit argument must come with a clean upper half')
    ap.add_argument('--typed', action='store_true', help='add a function NAME_typed with the signed and narrow types of the C signature, which calls the function on register words, and prove it too')
    ap.add_argument('--out', required=True, help='folder for the results; files of an earlier run with the same --name are deleted')
    ap.add_argument('--name', default='port', help='name of the Stave package and of the Lean module of its IR')
    ap.add_argument('--ops', metavar='FILE', help='use this Stave text in place of the printed one')
    ap.add_argument('--split', type=int, default=0, metavar='N', help=f'a new Lean file after N functions; more than {WHOLE} functions are split after {PART} without it')
    machine(ap)
    ap.add_argument('--limit', type=int, default=180, help='seconds for each compiler run')
    ap.add_argument('--tool-limit', type=int, default=300, help='seconds for a64print and for each run of a64join')
    ap.add_argument('--lean-limit', type=int, default=580, help='seconds for each Lean file; what is left of a late file is tried again, one function at a time')
    ap.add_argument('--threads', type=int, default=4)
    ap.add_argument('--no-lean', action='store_true', help='stop before step 4: nothing is proved then')
    ap.add_argument('--safety', action='store_true',
                    help='also write NAME.safety.tsv: for each instruction that can stop the model or hides what Stave traps, a proof for all inputs, an input that shows it, or unknown; it speaks about the machine words, not the C source')
    ap.add_argument('--tries', type=int, default=3000, help='random inputs for each function of --safety, beside the pairs of edge values')
    ap.add_argument('--keep-log', action='store_true', help='keep the output of Lean')
    a = ap.parse_args()
    if not re.fullmatch(r'[a-z][a-z0-9_]*', a.name):
        ap.error('--name: a small letter, then small letters, digits, _')
    a.out, a.text = os.path.abspath(a.out), None
    a.entries, a.typed_ok, a.typed_no, a.floats = {}, {}, {}, set()
    if a.ops:
        with open(a.ops) as f:
            a.text = f.read()
    pkg = os.path.join(a.out, a.name)
    os.makedirs(a.out, exist_ok=True)
    clean(a, pkg)
    wanted, order, printed, refused, notes, symbols = print_step(a, pkg)
    row = {n: dict.fromkeys(COLUMNS[1:], '-') | dict(lifted='yes', printed='yes', reason='', note='; '.join(notes.get(n, []))) for n in dict.fromkeys([*wanted, *printed, *refused])}
    for n in row:
        if n not in printed:
            why = refused.get(n, 'not found')
            deep = why
            while m := re.match(r'callee \S+ is refused: ', deep):
                deep = deep[m.end():]
            by_lifter = not deep.startswith(NOT_LIFTER)
            row[n].update(lifted='no' if by_lifter else 'yes', printed='-' if by_lifter else 'no', reason=why)
    if printed:
        ir = build_step(a, pkg)
        new = {d.name: d for d in objects.Object(os.path.join(a.out, a.name + '.program')).defs}
        for n in printed:
            row[n].update(compiled='yes', old=order[n][0].size // 4)
        if not a.split and len(printed) > WHOLE:
            a.split = PART
            print(f'{len(printed)} functions: a new Lean file after each {PART}', file=sys.stderr)
        files, left = [], []
        for k, names in enumerate(split(order, printed, a.split)):
            left += prove(a, ir, order, names, f'_{k}' if a.split else '', row, files, notes)
        for k, n in enumerate(dict.fromkeys(left)):
            if row[n]['joined'] == 'no':
                prove(a, ir, order, needs(order, [n]), f'_one{k}', row, files, notes)
        for n in printed:
            if row[n]['accepted'] == 'yes' and symbols[n] in new:
                row[n]['new'] = new[symbols[n]].size // 4
        mark(pkg, row, symbols, a.entries, a.typed_ok)
        print('Stave', os.path.join(pkg, 'src', 'ops.stv'), file=sys.stderr)
        print('IR', ir, file=sys.stderr)
        print('Lean', *files, file=sys.stderr)
    for n, l in notes.items():
        print(f'note: {n}: {"; ".join(l)}', file=sys.stderr)
    text = '\n'.join('\t'.join([n, *(str(row[n][h]) for h in COLUMNS[1:])]) for n in row)
    with open(os.path.join(a.out, a.name + '.tsv'), 'w') as f:
        f.write('\t'.join(COLUMNS) + '\n' + text + '\n')
    print('\t'.join(COLUMNS) + '\n' + text)
    if a.safety:
        safety_step(a, refused)
    good = 'accepted' if a.no_lean else 'joined'
    raise SystemExit(0 if wanted and all(row[n][good] not in ('-', 'no') for n in wanted) else 1)


if __name__ == '__main__':
    main()
