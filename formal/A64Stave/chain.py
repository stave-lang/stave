#!/usr/bin/env python3
import argparse, copy, io, json, os, re, shutil, subprocess, sys, tarfile, time, traceback
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.dirname(HERE)
BIN = os.path.join(FORMAL, '.lake', 'build', 'bin')
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
FLOATS = 'under the hypothesis FloatsOk (the float operations of the IR follow the rules of the language) and with FPCR = 0 in the old code'
COLUMNS = ['function', 'lifted', 'printed', 'compiled', 'accepted', 'joined', 'kernel', 'old', 'new', 'reason', 'note', 'source']
MARK = '// not proved: '
GOOD = ('both', 'model named')
WHOLE, PART, BLOCK = 500, 250, 60
NOT_LIFTER = ('float operation', 'the result depends on the bits of a NaN', 'division', 'frame', 'shift', 'name', 'offset', 'recursion')
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import border, extra, fresh, known, objects, outside, own, safety, verdict
printer = __import__('print')

ABOUT = '''From an old AArch64 object file to Stave source, its IR, and one Lean file with the proof that both compute the same.
Steps: 1 lift and print, 2 emit the IR and build the program from the IR text, 3 compare and write the Lean file, 4 let Lean check it,
5 with --safety: search and prove what can stop or hide a trap (needs a64safe; for functions with pointers or calls of unknown code also a64outside, a64var, a64need and a64pass, for functions that ask the heap for memory also a64ub).
Needs: python3, Lean of formal/lean-toolchain, a stave compiler with its std folder, and once `cd formal; lake build A64Stave A64Safe a64print a64join a64safe a64outside a64var a64need a64pass a64ub`.
With --vm NAME step 2 runs in that lima machine, and --stave and --std name files there.
A function that was refused stays in ops.stv, below a line that begins with "// not proved:".
A folder in place of the object file means every .o file in it. More than %d functions are worked on in blocks (--block), each in a folder of its own,
--jobs of them side by side. A run that was stopped goes on where it was when it is started again with the same --out and --name: a result counts as
long as the machine words, the callees, the tools and the options that it depends on are the same. A block that fails or runs out of time does not
stop the others. NAME.summary.tsv counts the functions and the reasons.
Exit code: 0 everything is proved, 1 not everything is proved (always with --no-lean), 2 a step failed.
Types: --sigs or --args and --ret; without them the debug information of the object. A type without a rule is named as the reason. The column "source"
comes from the debug information too. No theorem depends on it, and it is empty in a stripped file.
With --safety "everything is proved" means that each row of each function, callees too, has the verdict "proved"; rows "hint" are no verdict. With --typed a missing entry with the C types counts as not proved.
The table of --safety speaks about the machine words, not about the C source. A fault that the compiler folded or removed is not in it:
a / b == 0 becomes a compare, an unused division disappears, x / -1 becomes a negation. "proved" is said of the words alone.
The other way round a row can be no fault of the C code: a << (n & 31) becomes one shift without the mask, because the machine cuts the amount itself,
and gets a row "shift" with an input. The number of functions with an input is not a number of bugs.
An index past the end of a local array is reported when it leaves the frame area of the function. Inside it the rows "crosses" and "beside" list what
can reach another place that the code uses; padding is not seen. The borders between arrays are not in the binary: "crosses" rests on a guessed one, so it
is "proved" or "unknown", never "input", and its text names the border.
Functions with f64: the theorem has one hypothesis more, FloatsOk: the float operations of the IR follow the rules of the language. Nobody proves it of the compiler.
A NaN that an operation makes may come back with other bits. The old code runs with FPCR = 0 in the model: a caller in another rounding mode is outside.''' % WHOLE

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


FRAME = re.compile(r'(?m)^(?:noncomputable )?(?:def|abbrev) (old_\w+)\.(?:unit|fn) :(?:(?!\n\S)[\s\S])*?\bsig := ⟨\[[^\]]*\], [^,⟩]+, (\d+)')


def clean(a, pkg):
    old = re.compile(re.escape(a.name) + r'(_\d+|_one\d+)?\.(lean|log|request|types\.request)|' + re.escape(a.name) + r'\.(ir|program|tsv|requests|sigs\.json|summary\.tsv|cover\.tsv|safety(_\d+|_one\d+)?\.(tsv|lean|log))')
    gone = [os.path.join(a.out, f) for f in os.listdir(a.out) if old.fullmatch(f)]
    gone += [p for p in (os.path.join(pkg, f) for f in ('stave.toml', 'src/ops.stv', 'src/main.stv')) if os.path.exists(p)]
    for f in (*objects.files(a.object), *a.more, a.sigs):
        if f and os.path.realpath(f) in map(os.path.realpath, gone):
            raise SystemExit(f'{f}: this input is a result of an earlier run with --name {a.name}, which is deleted first; take another --out or --name')
    for f in gone:
        os.remove(f)


def print_step(a, pkg, order, refused):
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
                a.typed_no[n] = f'no typed entry, the name {name}_typed is taken'
                notes.setdefault(n, []).append(a.typed_no[n])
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
    return printed, notes, symbols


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
        a.failed.append(f'step 3, {len(names)} functions: a64join, exit {r.returncode}: {why}')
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
    if code not in (0, 1, None) or None in errors:
        a.failed.append(f'{path}: Lean, ' + (errors.get(None) or f'exit {code}'))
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
        if row[n]['joined'] in GOOD:
            continue
        row[n].update(joined=joined.get(n, 'no'), kernel=f'{seconds[n]:.2f}', reason=why.get(n, ''), note='; '.join(dict.fromkeys([*notes.get(n, []), *([FLOATS] if n in joined and accepted[n] in a.floats else []), *(d[n] for d in (a.typed_ok, a.typed_no) if n in d), *warned[n]])))
    return [n for n in accepted if late and n not in joined] if len(names) > 1 else []


def mark(pkg, row, symbols, entries, typed):
    path = os.path.join(pkg, 'src', 'ops.stv')
    left = {}
    for n, s in symbols.items():
        why = '' if row[n]['joined'] in GOOD else row[n]['reason'] or 'Lean did not run'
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


def sound(text):
    m = re.fullmatch(r"'((?:old|F)_\w+(?:\.\w+)+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text.strip())
    return {m[1]} if m and set((m[2] or '').replace(',', ' ').split()) <= AXIOMS else set()


def full(out, code):
    return code < 0 or code != 0 and bool(re.search(r'out of memory|excessive memory|bad_alloc', out))


def run_lean(a, path, more='', olean=None):
    env = dict(os.environ, LEAN_NUM_THREADS=str(a.threads), LEAN_PATH=os.pathsep.join([os.path.join(FORMAL, '.lake', 'build', 'lib', 'lean'), *([more] if more else [])]))
    with open(path) as f:
        src = f.read().splitlines()
    now, where = '', []
    for l in src:
        m = re.match(r'(?:theorem|def|section|lift_check) (?:safe_)?(old_\w+)', l)
        if m:
            now = m[1]
        where.append(now)
    try:
        r = subprocess.run([a.lean, '--json', *(['-M', str(a.lean_memory)] if a.lean_memory else []), *(['-R', os.path.dirname(path), '-o', olean] if olean else []), path], env=env, capture_output=True, text=True, timeout=a.lean_limit, cwd=FORMAL)
        out, code = r.stdout + r.stderr, r.returncode
        if full(out, code):
            print(f'{path}: Lean stopped with exit {code}, probably over the limit of {a.lean_memory} MB; taken as late', file=sys.stderr)
            code = None
    except subprocess.TimeoutExpired as e:
        out, code = (e.stdout or b'').decode(errors='replace'), None
    good, errors = set(), {}
    for l in out.splitlines():
        if not (l.startswith('{') and l.endswith('}')):
            continue
        d = json.loads(l)
        if d['severity'] == 'error':
            errors.setdefault(where[min(d['pos']['line'], len(where)) - 1], d['data'].split('\n')[0])
        good |= sound(d['data'])
    if a.keep_log or errors or code != 0:
        with open(path[:-5] + '.log', 'w') as f:
            f.write(out)
    return good, errors, code


def library():
    root = os.path.join(FORMAL, '.lake', 'build', 'lib', 'lean')
    parts = []
    for top in ('A64', 'A64Run', 'A64Stave', 'A64Safe', 'Arm64', 'Ir', 'IrCode'):
        for where, _, names in sorted(os.walk(os.path.join(root, top))):
            parts += [os.path.join(where, n) for n in sorted(names) if n.endswith('.olean.hash')]
        parts += [p for p in [os.path.join(root, top + '.olean.hash')] if os.path.exists(p)]
    out = []
    for p in [*parts, os.path.join(FORMAL, 'lean-toolchain')]:
        with open(p) as f:
            out += [os.path.relpath(p, FORMAL), f.read()]
    return safety.digest(*out)


def weak_text(names):
    return f'rests on the body of {", ".join(names)} in the given objects; another object can replace it: the symbol is weak, or the call goes through the address table of a shared library'


def depths(a):
    out = {}
    for top in os.listdir(a.out):
        if not top.startswith(a.name + '.'):
            continue
        top = os.path.join(a.out, top)
        for p in [top] if os.path.isfile(top) else (os.path.join(d, f) for d, _, l in os.walk(top) for f in l):
            if p.endswith('.lean'):
                with open(p, errors='replace') as f:
                    for m in FRAME.finditer(f.read()):
                        out[m[1]] = max(out.get(m[1], 0), int(m[2]))
    return out


def rooms(a, table):
    deep = None
    for t in table:
        if t[3] in ('proved', safety.ONE_ARRAY) and t[4] and t[2] != verdict.PART and not any(x.startswith('stack:') for x in verdict.names_of(t[5])):
            deep = depths(a) if deep is None else deep
            size = deep.get(safety.old_name(t[0]), '?')
            if size:
                t[5] += f'; {size} bytes of stack below the entry are mapped [assume stack:{size}]'


def safety_step(a, order, refused, where, more, loose={}, second=lambda table: ([], []), third=lambda table: (table, []), heap=lambda table: [], starts=(), under=lambda n: ()):
    job = safety.Safety(a, order, os.path.join(BIN, 'a64safe'), library(), run_lean)
    job.search()
    keys = None if a.no_lean else job.check()
    table = job.table(keys)
    table += [[n, '', 'model', 'unknown', '', w] for n, w in refused.items() if n not in order]
    failed_safe = {t[0]: t[5] for t in table if t[2] == 'model'}
    rows, bad = more(failed_safe)
    table = safety.merge_outside(table, rows)
    closed = verdict.closed(table)
    settled, late = second([t for t in table if t[0] not in closed])
    done = {t[0] for t in settled if t[2] == 'all' and t[3] == 'proved'}
    table, slow = third(verdict.without(table, closed | done) + settled)
    rooms(a, table)
    lost = heap(table)
    table += [[n, '', 'weak', 'hint', '', f'{weak_text(l)} [assume {" ".join("weak:" + x for x in l)}]'] for n, l in loose.items()]
    table += [[n, '', 'border', 'hint', '', text] for n, text in starts]
    verdict.through(table, under)
    for t in table:
        t[5] += known.files.tell(verdict.names_of(t[5]))
        t.append(where(t[0], int(t[1].removeprefix('+'), 16) if t[1] else 0))
    rows = os.path.join(a.out, a.name + '.safety.tsv')
    with open(rows, 'w') as f:
        f.write(''.join('\t'.join(t) + '\n' for t in [safety.HEAD, *table]))
    print('safety', rows, file=sys.stderr)
    return table, list(dict.fromkeys([*job.broken, *late, *bad, *slow, *lost]))


def cover_table(a, program, wanted, table, where, loose):
    rows = {}
    for t in table:
        rows.setdefault(t[0], []).append(t)
    out = verdict.table(program, objects.files(a.object) if a.all else None, wanted, rows, where, loose)
    path = os.path.join(a.out, a.name + '.cover.tsv')
    verdict.write(path, out)
    print('cover', path, file=sys.stderr)
    return out


def machine(ap):
    ap.add_argument('--stave', default=os.environ.get('STAVE', 'stave'), help='compiler, as the shell of step 2 finds it; default: $STAVE, or stave')
    ap.add_argument('--std', default=os.environ.get('STAVE_STD_DIR', ''), help='STAVE_STD_DIR of the compiler; default: the one that is set here')
    ap.add_argument('--vm', default='', metavar='NAME', help='run the compiler in this lima machine')
    ap.add_argument('--dir', default='.cache/stave/lift', help='the compiler gets a new folder for each run in this one, below the home folder')
    ap.add_argument('--lean', default=shutil.which('lean') or 'lean', help='Lean of formal/lean-toolchain; default: lean in PATH')


def steps(a, order, refused):
    pkg = os.path.join(a.out, a.name)
    refused = dict(refused)
    printed, notes, symbols = print_step(a, pkg, order, refused)
    row = {n: dict.fromkeys(COLUMNS[1:], '-') | dict(lifted='yes', printed='yes', reason='', note='; '.join(notes.get(n, [])), source='') for n in dict.fromkeys([*order, *refused])}
    for n in row:
        if n not in printed:
            why = refused.get(n, 'not found')
            deep = why
            while m := re.match(r'callee \S+ is refused: ', deep):
                deep = deep[m.end():]
            by_lifter = n not in order or not deep.startswith(NOT_LIFTER)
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
        for n in a.typed_no:
            row[n]['typed'] = 'no'
        for n in printed:
            if row[n]['accepted'] == 'yes' and symbols[n] in new:
                row[n]['new'] = new[symbols[n]].size // 4
        mark(pkg, row, symbols, a.entries, a.typed_ok)
        print('Stave', os.path.join(pkg, 'src', 'ops.stv'), file=sys.stderr)
        print('IR', ir, file=sys.stderr)
        print('Lean', *files, file=sys.stderr)
    for n, l in notes.items():
        print(f'note: {n}: {"; ".join(l)}', file=sys.stderr)
    return row


def pack(order, size):
    blocks, cur, seen = [], [], set()
    for n in reversed(order):
        if n not in seen:
            cur = needs(order, [*cur, n])
            seen |= set(cur)
            if len(cur) >= size:
                blocks.append(cur)
                cur = []
    return blocks + ([cur] if cur else [])


def file_digest(path):
    if path and os.path.isfile(path):
        with open(path, 'rb') as f:
            return safety.digest(f.read())
    return ''


def attempt(a, order, refused):
    try:
        return steps(a, order, refused)
    except (SystemExit, Exception) as e:
        why = str(e) or type(e).__name__
        a.failed.append(f'{a.out}: {why}')
        short = ' '.join(why.split())[:300]
        return {n: dict.fromkeys(COLUMNS[1:], '-') | dict(reason=f'step failed: {short}', note='', source='') for n in order}


def in_blocks(a, order):
    home = os.path.join(a.out, a.name + '.blocks')
    os.makedirs(home, exist_ok=True)
    same = [library(), safety.scripts(), *(file_digest(os.path.join(BIN, t)) for t in ('a64print', 'a64join')), a.stave, a.std, a.vm, '' if a.vm else file_digest(shutil.which(a.stave)), a.name, a.abi, a.typed, a.no_lean, a.split]
    blocks, row, broken = pack(order, a.block), {}, []

    def one(names):
        part = {n: order[n] for n in names}
        types = [f'{n} {order[n][4]}' for n in names]
        out = os.path.join(home, safety.digest(*same, *objects.request(part), *types)[:16])
        end = os.path.join(out, 'done.json')
        if os.path.exists(end):
            with open(end) as f:
                old = json.load(f)
            if old['limits'] >= [a.limit, a.tool_limit, a.lean_limit] or not old['late']:
                return old['row'], []
        os.makedirs(out, exist_ok=True)
        b = copy.copy(a)
        b.out, b.entries, b.typed_ok, b.typed_no, b.floats, b.failed = out, {}, {}, {}, set(), []
        clean(b, os.path.join(out, a.name))
        got = attempt(b, part, {})
        if not b.failed:
            late = any('no answer in' in r['reason'] for r in got.values())
            with open(end + '.part', 'w') as f:
                json.dump(dict(limits=[a.limit, a.tool_limit, a.lean_limit], late=late, row=got), f)
            os.replace(end + '.part', end)
        return got, b.failed
    with ThreadPoolExecutor(a.jobs) as pool:
        for k, (got, bad) in enumerate(pool.map(one, blocks)):
            for n, x in got.items():
                if n not in row or row[n]['joined'] in ('-', 'no') and x['joined'] not in ('-', 'no'):
                    row[n] = x
            broken += bad
            print(f'block {k + 1} of {len(blocks)}: {sum(x["joined"] in GOOD for x in row.values())} of {len(row)} functions joined', file=sys.stderr)
    return row, broken


def unjoined(row):
    return row['joined'] not in GOOD or row.get('typed') == 'no'


def joined_summary(row, names, sizes):
    known = set(row)
    good = [n for n in names if row[n]['joined'] in GOOD]
    lines = [['joined', len(good), '', '', '', '']]
    why = {}
    for n in names:
        if n not in good:
            why.setdefault(safety.plain(row[n]['reason'] or 'not checked by Lean', known), []).append(n)
    lines.append(['not joined', len(names) - len(good), '', '', '', ''])
    if bare := [n for n in names if row[n].get('typed') == 'no']:
        lines.append(['no typed entry', len(bare), '', '', 'the notes say why', min(bare, key=lambda n: (sizes.get(n, 1 << 30), n))])
    return lines + [['why not joined', len(l), '', '', w, min(l, key=lambda n: (sizes.get(n, 1 << 30), n))] for w, l in sorted(why.items(), key=lambda x: (-len(x[1]), x[0]))]


def main():
    ap = argparse.ArgumentParser(description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('object', help='an object file, or a folder: every .o file in it')
    ap.add_argument('symbols', nargs='*')
    ap.add_argument('--all', action='store_true', help='every function of the object file or the folder; one with a type that is not lifted gets a row that says so')
    ap.add_argument('--sigs', help='functions.json with argument and result types; "object" in an entry tells functions of one name apart; it wins over the debug information')
    ap.add_argument('--source-root', metavar='DIR', help='folder with the C text, in place of the folder that the object records when the text is not there; for an object without a digest of the text it is an assumption that this is the text '
                    'of the object, and rows name it source:given')
    ap.add_argument('--given', nargs='+', action='extend', metavar='FILE', help='JSON with the types and the contract of functions that no object holds, by name; "*" holds a list for function pointers by their type, and an entry with '
                    '"holds" says what the words of a global are. Such a contract is an assumption of the theorem, given:NAME or pointer:NAME, and its text stands in the row. The table of covered functions shows how many rest on given:NAME; a proof that rests on pointer:NAME is a class of its own and not covered')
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
    ap.add_argument('--lean-memory', type=int, default=8000, metavar='MB', help='memory of each Lean of --safety, 0 for no limit; a file that needs more is taken as late')
    ap.add_argument('--threads', type=int, default=4)
    ap.add_argument('--no-lean', action='store_true', help='stop before step 4: nothing is proved then')
    ap.add_argument('--safety', action='store_true',
                    help='also write NAME.safety.tsv: for each instruction that can stop the model or hides what Stave traps, a proof for all inputs, an input that shows it, or unknown; it speaks about the machine words, not the C source')
    ap.add_argument('--only-safety', action='store_true', help='the table of --safety alone, without steps 1 to 4: no compiler is needed')
    ap.add_argument('--jobs', type=int, default=1, help='blocks side by side; each runs one tool or one Lean at a time')
    ap.add_argument('--block', type=int, metavar='N', help='functions in a block, callees counted, default %d; without it steps 1 to 4 work in blocks above %d functions only' % (BLOCK, WHOLE))
    ap.add_argument('--block-limit', type=int, default=300, metavar='SECONDS', help='for each block of the search of --safety; the function that is late gets a row "no answer", the others go on')
    ap.add_argument('--tries', type=int, default=3000, help='random inputs for each function of --safety, beside the pairs of edge values')
    ap.add_argument('--keep-log', action='store_true', help='keep the output of Lean')
    a = ap.parse_args()
    if not re.fullmatch(r'[a-z][a-z0-9_]*', a.name):
        ap.error('--name: a small letter, then small letters, digits, _')
    if not a.all and not a.symbols:
        ap.error('name the functions, or take --all')
    apart, a.block = a.block or WHOLE, BLOCK if a.block is None else a.block
    if min(a.jobs, a.block, a.block_limit) < 1:
        ap.error('--jobs, --block, --block-limit: at least 1')
    a.out, a.text = os.path.abspath(a.out), None
    a.entries, a.typed_ok, a.typed_no, a.floats, a.failed = {}, {}, {}, set(), []
    if a.ops:
        with open(a.ops) as f:
            a.text = f.read()
    pkg = os.path.join(a.out, a.name)
    os.makedirs(a.out, exist_ok=True)
    clean(a, pkg)
    program, wanted, order, refused = objects.collect(objects.files(a.object), a.more, a.symbols, a.all, a.sigs, a.args, a.ret, a.source_root and os.path.abspath(a.source_root))
    with open(os.path.join(a.out, a.name + '.requests'), 'w') as f:
        f.write(''.join(l + '\n' for l in objects.request(order)))
    with open(os.path.join(a.out, a.name + '.sigs.json'), 'w') as f:
        json.dump({'functions': [{'name': d.name, 'object': os.path.basename(d.path), 'args': list(args), 'ret': ret} for d, args, ret in program.said.values()]}, f, indent=1)
    who = {**{n: order[n][0] for n in order}, **wanted}
    whole, above = verdict.graph(program, who)
    under = verdict.beneath(above)
    every, loose = list(dict.fromkeys([*wanted, *order, *refused])), {n: l for n, l in program.loose(whole, under).items() if n in who}
    sizes = {n: order[n][0].size for n in order}
    lines, broken, left = [], [], False

    def where(n, at=0):
        d = order[n][0] if n in order else wanted.get(n)
        return program.line(d, at) if d else ''
    if not a.only_safety:
        if a.ops or len(order) <= apart:
            row = attempt(a, order, refused)
            broken += a.failed
        else:
            row, broken = in_blocks(a, order)
        for n in every:
            x = row.setdefault(n, dict.fromkeys(COLUMNS[1:], '-') | dict(lifted='no', reason=refused.get(n, 'not found'), note=''))
            x['note'] = '; '.join(w for w in (program.notes.get(n, ''), x['note'], weak_text(loose[n]) if n in loose else '') if w)
            x['source'] = where(n)
        text = '\n'.join('\t'.join([n, *(str(row[n][h]) for h in COLUMNS[1:])]) for n in every)
        with open(os.path.join(a.out, a.name + '.tsv'), 'w') as f:
            f.write('\t'.join(COLUMNS) + '\n' + text + '\n')
        print('\t'.join(COLUMNS) + '\n' + text)
        left = any(unjoined(row[n]) for n in wanted)
        lines += joined_summary(row, every, sizes)
    if a.safety or a.only_safety:
        table, bad = safety_step(a, order, refused, where, lambda failed: outside.run(a, program, who, failed, os.path.join(BIN, 'a64outside'), library, run_lean), loose,
                                 lambda table: extra.settle(a, program, who, table, os.path.join(BIN, 'a64outside'), library(), run_lean),
                                 lambda table: own.settle(a, program, who, table, os.path.join(BIN, 'a64pass'), library(), run_lean),
                                 lambda table: fresh.settle(a, program, who, table, os.path.join(BIN, 'a64ub'), run_lean),
                                 ((n, text) for n, d in who.items() if d and (text := border.told(program.objects[d.path].debug, d.section, d.value))), under)
        broken += bad
        more, groups = safety.summary(table, every, sizes)
        cover = cover_table(a, program, wanted, table, where, loose)
        left |= any(r[4] != 'proved' or r[3] != 'yes' for r in cover)
        lines += more + verdict.summary(cover)
    if lines and lines[0][0] != 'what':
        lines = [['what', 'functions', 'rows', 'kind', 'reason', 'smallest'], *(l for l in lines if l[0] != 'what')]
    with open(os.path.join(a.out, a.name + '.summary.tsv'), 'w') as f:
        f.write(''.join('\t'.join(map(str, l)) + '\n' for l in lines))
    for l in lines[1:]:
        if not l[0].startswith('why'):
            print('summary:', l[0], l[1], *(['(' + l[4] + ')'] if l[4] else []), file=sys.stderr)
    for w in broken:
        print('step failed:', w, file=sys.stderr)
    raise SystemExit(2 if broken else 1 if left or not wanted else 0)


def guarded(run):
    try:
        run()
    except SystemExit as e:
        if isinstance(e.code, str):
            print(e.code, file=sys.stderr)
            raise SystemExit(2)
        raise
    except Exception:
        traceback.print_exc()
        raise SystemExit(2)


if __name__ == '__main__':
    guarded(main)
