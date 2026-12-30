import argparse, collections, csv, os, re, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import truth, ptr_make

ABOUT = '''The truth of the corpus part ptr: truth.py with the input maker of ptr_make.py, which knows the keys of the pointer contracts, and with one more check:
each call of an own function that keeps its entry in the binary is compared with the contract of the callee. Kind "call" = the caller breaks the contract and the C text goes wrong on the same input.
OUT/truth.tsv has the columns of truth.py and behind them "owner", the function that the error belongs to: own = the function itself breaks a rule on an input that its contract allows;
below:F = only F, which it calls and which is wrong for itself, does; caller:F = a clone without a signature that went wrong when F called it. An error in a callee that is right for itself belongs to the caller.'''
CALL = 1000000
WHY = ['is too small, has ended or lies below the stack', 'is null', 'has no zero inside its buffer', 'has no such number of elements']
state = {'defs': [], 'lines': None}
plain_table, plain_run, plain_judge = truth.table, truth.a64_run, truth.judge


def simple(t):
    if isinstance(t, str) or 'fn' in t:
        return t
    p = t['ptr']
    return {'ptr': 'u64' if isinstance(p, dict) else 'u8' if p == 'void' else p, 'count': 1}


def table(funs, label):
    text = plain_table([(n, [simple(x) for x in args], ret) for n, args, ret in funs], label)
    words, seed = truth.STATE['lits'] or [0], truth.STATE['seed']
    m, names, calls = ptr_make.Maker(), [], []
    for name, args, ret in funs:
        go = m.function({'args': args})
        m.text.append(f'static void {go}_go(int no) {{\n  pm_begin("{name}", (u64)no + {64 * seed});\n  {go}();\n' + ''.join(f'  truth_arg({i}, pm_args[{i}]);\n' for i in range(len(args))) + '}\n')
        names.append(go + '_go')
    needs, checks = ptr_make.Needs(), []
    needs.n = m.n
    for i, (name, args, ret) in enumerate(funs):
        go = needs.function({'args': args})
        if go != '0':
            checks.append(f'  if (at == (u64)fun{i}) {go}(x);\n')
    calls = re.findall(r'^static (?:void|u64) (pm_call\d+)\(', ''.join(m.text), re.M)
    with open(os.path.join(HERE, 'ptr_make.h')) as f:
        lib = f.read()
    more = 'u64 truth_lend(u64, int, int);\nvoid truth_arg(int, u64);\nvoid truth_touch(u64, u64, int);\nint truth_holds(u64, u64, int);\nvoid truth_broken(int, int);\n' + lib
    more += 'static u64 pm_lend(u64 bytes, int heap, int arg) { return truth_lend(bytes, heap, arg); }\nstatic void pm_touch(u64 at, u64 bytes, int out) { truth_touch(at, bytes, out ? 3 : 1); }\n'
    more += 'static int pm_holds(u64 at, u64 bytes, int heap) { return truth_holds(at, bytes, heap); }\nstatic void pm_broken(int arg, int why) { truth_broken(arg, why); }\n'
    more += f'static const u64 pm_words[] = {{{", ".join(f"{x}ul" for x in words)}}};\n' + ''.join(m.text + needs.text)
    more += 'int truth_call(u64 to) { return 0' + ''.join(f' || to == (u64){c}' for c in calls) + '; }\n'
    more += f'void truth_go(const struct fun *f, int no) {{\n  static void (*const go[])(int) = {{{", ".join(names)}}};\n  pm_dict = pm_words;\n  pm_ndict = {len(words)};\n  go[f->id](no);\n}}\n'
    more += 'void truth_need(u64 at, u64 *x) {\n  u64 keep = pm_state;\n  pm_state = at | 1;\n' + ''.join(checks) + '  pm_state = keep;\n}\n'
    return text + more


def a64_run(b, path, funs):
    o = truth.objects.Object(path)
    res = plain_run(b, path, funs)
    where = {x.name: x for x in o.defs if x.size}
    state['defs'] = res[2]
    state['lines'] = lambda n, off: o.debug.line(where[n].section, where[n].value + off) if n in where else ''
    return res


def judge(name, a, text, names, *more):
    calls = [s for s in a['sites'] if s[1] >= CALL]
    out, only, good, bounds = plain_judge(name, dict(a, sites=[s for s in a['sites'] if s[1] < CALL]), text, names, *more)
    wrong = {i for i in range(truth.NIN) if text and (text[i]['errors'] or text[i]['end'] not in ('ok', 'ended'))}
    for callee, obj, mask, near, caller, *_ in calls:
        who = state['defs'][caller - 1] if 0 < caller <= len(state['defs']) else '?'
        hit = truth.inputs_of(mask)
        both = [i for i in hit if i in wrong]
        arg, why = (obj - CALL) // 8, (obj - CALL) % 8
        said = f'argument {arg} of {callee[0]} {WHY[why]}'
        if both:
            out.append((1, both[0], 'call', (who, near, state['lines'](who, near), 0), said, 'call+text'))
        else:
            only['call'] = (who, near)
    seen = {e['kind'] for x in text or [] for e in x['errors']}
    wrong_result, out = [e for e in out if e[2] == 'result'], [e for e in out if e[2] != 'result']
    if not out and 'unwritten' in only and 'uninitialized' in seen:
        at = only['unwritten']
        i = next(i for i in range(truth.NIN) if any(e['kind'] == 'uninitialized' for e in text[i]['errors']))
        out.append((2, i, 'unwritten', at, 'reads what nobody wrote', 'run+text'))
    if not out:
        for i in range(truth.NIN):
            for e in text[i]['errors'] if text else []:
                if not e['kind'].startswith('stack-buffer') or not e['line'] or e.get('name') is None:
                    continue
                for at, obj, mask, near, nearobj, dir_, size in a['sites']:
                    if obj < CALL and obj not in (5, 6, 7, 8, 100) and mask >> i & 1 and at[2].endswith(f':{e["line"]}') and dir_ & e.get('dir', 3) and not truth.direct(at[3]) and names.get(obj) != e['name'] and not out:
                        out.append((1, i, 'crosses', at, f'{"write" if dir_ & 2 else "read"} in {names.get(obj, "no variable")}, the C text leaves {e["name"] or "its array"} on this line', 'run+line'))
    out += wrong_result
    out.sort(key=lambda x: (x[0], x[1]))
    return out, only, good, bounds


def owners(rows, manifest):
    out = {(r[0], r[1]): r for r in rows}
    calls = {(m['object'], m['function']): [x for x in m.get('calls', '').split(',') if x] for m in manifest}

    role = {(m['object'], m['function']): m for m in manifest}
    for k, r in out.items():
        m = role.get(k, {})
        if r[2] == 'clean' and 'unwritten@' in r[9] and m.get('touch') == 'own' and m.get('mistake') in ('uninit', 'unterminated'):
            at = next(x for x in r[9].split() if x.startswith('unwritten@')).split('@')[1]
            r[2:8] = ['bad', 'unwritten', at, '', '', 'run+plan']
        right = out.get((k[0], re.sub(r'_bad\d*$', '_ok', k[1])))
        if r[2] == 'clean' and right is not r and 'long:' in r[10] and r[8].startswith('stack-overflow') and right and 'long:' not in right[10]:
            r[2:8] = ['bad', 'endless', '', '', '', 'limit+text']

    def owner(o, n):
        r = out[o, n]
        if r[2] != 'bad':
            return ''
        if r[6].startswith('called by '):
            return 'caller:' + r[6][10:]
        seen, todo = set(), list(calls.get((o, n), []))
        while todo:
            c = todo.pop()
            if c in seen or c == n:
                continue
            seen.add(c)
            if out.get((o, c), ['', '', ''])[2] == 'bad' and not out[o, c][6].startswith('called by'):
                return 'below:' + c if r[4].split('+')[0] != n else 'own'
            todo += calls.get((o, c), [])
        return 'own'
    return [[*r, owner(*k)] for k, r in out.items()]


def main():
    ap = argparse.ArgumentParser(description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('corpus')
    ap.add_argument('--out', required=True)
    ap.add_argument('--rounds', type=int, default=4)
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--only')
    ap.add_argument('--objects')
    a = ap.parse_args()
    truth.table, truth.a64_run, truth.judge = table, a64_run, judge
    sys.argv = ['truth.py', a.corpus, '--out', a.out, '--jobs', str(a.jobs), '--rounds', str(a.rounds)] + (['--only', a.only] if a.only else []) + (['--objects', a.objects] if a.objects else [])
    truth.main()
    with open(os.path.join(a.out, 'truth.tsv')) as f:
        rows = [l.rstrip('\n').split('\t') for l in f][1:]
    with open(os.path.join(a.corpus, 'manifest.tsv')) as f:
        manifest = list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))
    rows = owners([r[:len(truth.HEAD)] for r in rows], manifest)
    truth.write(os.path.join(a.out, 'truth.tsv'), [*truth.HEAD, 'owner'], rows)
    by = {(m['object'], m['function']): m for m in manifest}
    count = collections.Counter((by[r[0], r[1]]['twin'] == 'ok', by[r[0], r[1]].get('touch', ''), r[2], r[11].split(':')[0]) for r in rows if (r[0], r[1]) in by)
    for (right, touch, verdict, who), n in sorted(count.items(), key=str):
        print('right' if right else 'wrong', touch or '-', verdict, who or '-', n, sep='\t')


if __name__ == '__main__':
    main()
