#!/usr/bin/env python3
import argparse, collections, csv, glob, hashlib, json, os, re, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.abspath(os.path.join(HERE, '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import cover_rules as rules

ABOUT = '''Proof coverage of the bug search on a generated corpus: one command from objects to the table.
CORPUS holds functions.json, manifest.tsv and obj/. Each object goes alone through chain.py --only-safety, its rows become one verdict per function, the verdicts are
joined with the truth (truth.py), and --out gets cover.tsv (one row per function), wrong.tsv (one row per wrong function without an accepted input), table.txt and one folder per object. A run that was stopped goes on where it was.
Two numbers decide. Correct functions proved: the truth calls the function clean, every place in it is proved, Lean accepted the theorem, and the row rests only on names of the closed table in cover_rules.py.
Wrong functions proved safe: the truth calls it bad and the row says proved; must be none, they are listed by name. Beside them: wrong functions with an accepted input of the kind that the truth saw, and the other wrong ones with the place where the proof failed.
Nothing else enters a numerator: no row that rests on another name, no input of another kind, no input that breaks the signature or that cannot be compared with it, no false alarm.
Correct are three groups, each with a number of its own: right twins; functions of a wrong twin whose text, with all that it calls, is that of the right one; wrong twins whose C text goes wrong and whose machine code does not, because the compiler removed the error (listed by name).
A function whose truth is not known (no row, no run, no end for either twin, a planted error that no run showed in this function, or that shows only in another function of the object) is in no numerator and in no denominator and is listed by name.
"Proved, no part of proved": the truth calls the function bad, and "proved" does not speak about this kind of error, for example a returned pointer that breaks the contract, or a misaligned access. Such a function is not correct; it has a number of its own.
A table NAME.cover.tsv that chain.py writes is taken as it is; when there is none the verdict is made from NAME.safety.tsv by the same rule, and a function for which
only "outside" is proved is not covered, because that row says nothing about divisions, shifts and the end.
false alarm = input on a function that the truth calls clean and that is a right twin. An input on a wrong twin that the truth calls clean is listed apart: the inputs of
the truth may have missed it. shift cut = the only finding is a shift whose amount the machine cuts itself. machine only = the machine code does it and the C text is right (a word read before a bit field is stored).
The verdict speaks about errors that every binary shows. For the part about kinds of undefined behaviour only ub_table.py counts.
--no-lean: nothing is proved; answers that wait for Lean are called waiting. --join: one table over the --out folders of several parts; a part that is not whole (--only, --sample, --no-lean, an object without an answer) is named, and no function may come twice.
Exit 1 when a wrong function was proved safe or a right function got an input, also when only a run of the model shows it.'''

HEAD = ['part', 'object', 'function', 'family', 'twin', 'role', 'compiler', 'level', 'flag', 'counted', 'covered', 'verdict', 'basis', 'class', 'kind', 'address', 'theorem', 'assumes', 'cause', 'failed', 'half', 'system', 'side', 'truth', 'truth_kind', 'truth_place', 'truth_basis', 'c_text', 'result', 'place', 'arguments', 'seconds', 'detail']
WRONG = ['part', 'object', 'function', 'compiler', 'level', 'flag', 'result', 'truth_kind', 'truth_place', 'failed', 'half', 'assumes', 'cause']
FORM = 'rows 3'
WAITS = 'not checked by Lean'
BESIDE = 'proved, no part of proved'
LOOK = ['proved absent', BESIDE, 'false alarm', 'false alarm in a run', 'input, truth clean', 'found, other kind', 'found, input against the signature', 'found, input not compared', 'proved, not counted', 'proved, error of the caller', 'only the checks are proved']
SURE = {'proved', 'hint', 'absent'}
CLASS = {'div0': 'hides', 'min_div': 'hides', 'shift': 'hides', 'unwritten': 'unwritten', 'end': 'endless', 'contract': 'contract', 'freed': 'heap', 'freed_twice': 'heap'}


def read(path):
    with open(path, newline='', errors='replace') as f:
        return list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))


def plain(text):
    text = text.split('; arguments ')[0].split('; the index at ')[0].split('; [assume')[0]
    while m := re.match(r'(?:callee )?\S+ (?:is refused|is not lifted|has no answer)[^:]*: (.*)', text):
        text = m[1]
    text = re.sub(r'^[\w.$@]+: ', '', text)
    text = re.sub(r'\b[xwqdshbv]\d+\b', 'R', text)
    text = re.sub(r'0x[0-9a-f]+|[-+]?\b\d+\b', 'N', text)
    return text[:160]


def verdict(rows):
    l = [r for r in rows if r['verdict'] != 'hint']
    out = dict(covered='no', verdict='unknown', basis='none', kind='', address='', theorem='', assumes='', cause='no row', detail='')
    out['class'] = ''
    if not l:
        return out

    def take(r, **k):
        out.update(kind=r['kind'], address=r['address'], theorem=r['theorem'], detail=r['detail'], **k)
        return out
    shown = [r for r in l if r['verdict'] == 'input']
    shown.sort(key=lambda r: (not r['theorem'], CLASS.get(r['kind']) == 'hides'))
    if shown:
        r = shown[0]
        out['class'] = CLASS.get(r['kind'], 'stops')
        if r['theorem']:
            return take(r, covered='yes', verdict='input', basis='theorem', cause='')
        return take(r, verdict='input', basis='run', cause='input seen in a run only: ' + r['kind'])
    model = [r for r in l if r['kind'] == 'model']
    if model:
        beside = [r for r in l if r['kind'] in ('outside', 'access') and r['verdict'] == 'proved']
        if beside:
            return take(beside[0], cause='only outside is proved, divisions, shifts, own frame and end are open')
        other = [r for r in l if r['kind'] != 'model' and r['verdict'] not in SURE]
        r = other[0] if other else model[0]
        return take(r, verdict='unknown' if other else 'refused', cause=f'{r["kind"]}: {plain(r["detail"])}')
    bad = [r for r in l if r['verdict'] not in SURE]
    if not bad:
        only = {r['kind'] for r in l}
        if only <= {'outside', 'access'}:
            return take(l[0], cause='only outside is proved, divisions, shifts, own frame and end are open')
        return take(l[0], covered='yes', verdict='proved', basis='theorem', cause='')
    r = next((x for x in bad if x['verdict'] == 'unknown'), bad[0])
    return take(r, verdict=r['verdict'], cause=f'{r["kind"]}: {plain(r["detail"])}')


def text_of(obj):
    top = os.path.dirname(os.path.dirname(os.path.realpath(obj)))
    path = os.path.join(top, 'src', os.path.basename(obj).split('.')[0] + '.c')
    return (['--source-root', top], path) if os.path.exists(path) else ([], None)


def flat(name):
    s = 'old_' + re.sub(r'\W', '_', name)
    raw = s.encode('utf-8', errors='surrogateescape')
    if len(raw) <= 160:
        return s
    return raw[:143].decode('utf-8', errors='ignore') + '_' + hashlib.sha256(name.encode() + b'\0').hexdigest()[:16]


def waiting(out):
    found = []
    for p in sorted(glob.glob(os.path.join(out, 'c.outside', '*', 'rows.tsv'))):
        with open(p) as f:
            found += [l.rstrip('\n').split('\t')[:5] for l in f]
    p = os.path.join(out, 'c.safety.d', 'search')
    if os.path.exists(p):
        with open(p) as f:
            for l in f:
                j = json.loads(l)
                found += [[flat(j['name']), *r[1:5]] for r in j['rows']]
    return [list(k) for k in sorted({(r[0], r[2], r[1].split(',')[0]) for r in found if len(r) > 4 and r[3] == 'input' and r[4]})]


def library(formal):
    root = os.path.join(formal, '.lake', 'build', 'lib', 'lean')
    parts = sorted(os.path.join(d, f) for d, _, l in os.walk(root) for f in l if f.endswith('.olean.hash'))
    if not parts:
        raise SystemExit(f'{root}: no built library, first: cd formal; lake build A64Safe A64Stave')
    h = hashlib.sha256()
    for p in [*parts, *(q for q in [os.path.join(formal, 'lean-toolchain')] if os.path.exists(q))]:
        with open(p, 'rb') as f:
            h.update(os.path.relpath(p, formal).encode() + b'\0' + f.read() + b'\0')
    return h.digest()


class Tool:
    def __init__(self, a):
        self.a, FORMAL = a, a.formal
        h = hashlib.sha256()
        for d in ('A64Stave', 'A64Run'):
            for f in sorted(os.listdir(os.path.join(FORMAL, d))):
                if f.endswith('.py'):
                    with open(os.path.join(FORMAL, d, f), 'rb') as x:
                        h.update(x.read())
        for t in ('a64safe', 'a64outside', 'a64var', 'a64lift', 'a64need', 'a64pass', 'a64ub'):
            p = os.path.join(FORMAL, '.lake', 'build', 'bin', t)
            if not os.path.exists(p):
                raise SystemExit(f'{p}: not built, first: cd formal; lake build a64lift a64safe a64outside a64var a64need a64pass a64ub A64Safe A64Stave')
            with open(p, 'rb') as x:
                h.update(hashlib.sha256(x.read()).digest())
        h.update(library(FORMAL))
        h.update(repr((FORM, a.no_lean, a.tries, a.block_limit, a.lean_limit)).encode())
        for p in a.given:
            with open(p, 'rb') as x:
                h.update(hashlib.sha256(x.read()).digest())
        self.stamp = h

    def one(self, job):
        obj, sigs, names, whole = job
        base = os.path.basename(obj)
        out = os.path.join(self.a.out, 'objects', base[:-2])
        with open(obj, 'rb') as f:
            data = f.read()
        h = self.stamp.copy()
        h.update(data + json.dumps([sigs, names, whole], sort_keys=True).encode())
        root, text = text_of(obj)
        if text:
            with open(text, 'rb') as f:
                h.update(f.read())
        key, end = h.hexdigest(), os.path.join(out, 'done.json')
        if os.path.exists(end):
            with open(end) as f:
                old = json.load(f)
            if old['key'] == key and all(os.path.exists(os.path.join(out, f'c.{k}.tsv')) for k in old['rows']):
                return base, old, True
        os.makedirs(out, exist_ok=True)
        with open(os.path.join(out, 'sigs.json'), 'w') as f:
            json.dump({'functions': sigs}, f)
        cmd = [sys.executable, os.path.join(self.a.formal, 'A64Stave', 'chain.py'), obj, *(['--all'] if whole else names), '--sigs', os.path.join(out, 'sigs.json'), '--only-safety', '--out', out, '--name', 'c',
               '--jobs', '1', '--threads', '1', '--block-limit', str(self.a.block_limit), '--lean-limit', str(self.a.lean_limit), '--tries', str(self.a.tries)] + (['--no-lean'] if self.a.no_lean else []) + root + (['--given', *self.a.given] if self.a.given else [])
        for f in ('done.json', 'c.cover.tsv', 'c.safety.tsv'):
            if os.path.exists(os.path.join(out, f)):
                os.remove(os.path.join(out, f))
        t, why = time.time(), ''
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, errors='replace', start_new_session=True)
        try:
            err = p.communicate(timeout=self.a.object_limit)[1]
            if p.returncode not in (0, 1):
                why = f'chain.py stopped with exit {p.returncode}: ' + ' '.join((err.strip().splitlines() or [''])[-1].split())[:200]
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            p.communicate()
            why = f'no answer in {self.a.object_limit} s for the object'
        rows = {}
        for f, k in (('c.cover.tsv', 'cover'), ('c.safety.tsv', 'safety')):
            path = os.path.join(out, f)
            if os.path.exists(path) and os.path.getmtime(path) >= t - 1:
                rows[k] = read(path)
        got = dict(key=key, rows=rows, why=why, seconds=round(time.time() - t, 1), waits=waiting(out) if self.a.no_lean else [])
        with open(end + '.part', 'w') as f:
            json.dump(got, f)
        os.replace(end + '.part', end)
        return base, got, False


def spread(manifest, n):
    groups = collections.defaultdict(list)
    for m in manifest:
        groups[m['object']].append(m)
    fam = collections.defaultdict(list)
    for o, l in sorted(groups.items()):
        fam[l[0].get('family', '')].append((o, l))
    seen, out, count, turn = collections.Counter(), set(), 0, 0
    order = sorted(fam)
    while count < n and any(fam.values()):
        for f in order:
            if not fam[f] or count >= n:
                continue
            k = min(range(len(fam[f])), key=lambda i: (seen[fam[f][i][1][0].get('compiler'), fam[f][i][1][0].get('level')], seen[fam[f][i][1][0].get('flag')], hashlib.sha256(fam[f][i][0].encode()).digest()))
            o, l = fam[f].pop(k)
            out.add(o)
            count += len(l)
            seen[l[0].get('compiler'), l[0].get('level')] += 1
            seen[l[0].get('flag')] += 1
        turn += 1
    return out


def unknown(m, t):
    if not t:
        return 'no row in the truth'
    if t['verdict'] not in ('clean', 'bad'):
        return t['verdict'] + (': ' + t['note'].split(';')[0] if t.get('note') else '')
    return m['lost'] if t['verdict'] == 'clean' else ''


def show(manifest, truth, alike=lambda m: False):
    bad = collections.defaultdict(set)
    for m in manifest:
        if truth.get((m['object'], m['function']), {}).get('verdict') == 'bad':
            bad[m['object'], m['inst'], m['twin']].add(m['function'])
    seen = rules.went_wrong(t for t in truth.values() if t)
    for m in manifest:
        t = truth.get((m['object'], m['function'])) or {}
        text = t.get('c_text', '').split(':')[0]
        leads = m['role'] != 'clone' and (m['touch'] == 'below' if m.get('touch') else m['role'] == 'main')
        removed = rules.gone(m, seen) if m.get('group') else text not in ('clean', 'fault', '')
        m['side'], m['lost'] = rules.side(m['twin'], alike(m), leads, removed, bool(bad[m['object'], m['inst'], m['twin']] - {m['function']}))


def texts(corpus):
    kept = {}

    def alike(m):
        path = os.path.join(corpus, 'src', os.path.basename(m.get('src') or m['object'].split('.')[0] + '.c'))
        if path not in kept:
            kept[path] = set()
            if os.path.exists(path):
                with open(path) as f:
                    kept[path] = rules.alike(f.read())
        return m['function'].split('.')[0] in kept[path]
    return alike


def kinds_of(m, t):
    said = [t['kind'], *(re.split(r'[,:]', t['note']) if 'group' in m else []), *re.findall(r'with other contents of the globals: (\w+)', t.get('note') or '')]
    return {k if 'kind' in m else rules.TRUTH.get(k, k) for k in said if k}


def cut(x, t):
    return x['kind'] in {w.split('@')[0] for w in re.split(r'[\s,]+', t['machine_only'])} and (x['class'] == 'hides' or x['kind'] == 'unwritten')


def judge(x, m, t):
    if unknown(m, t):
        return 'no truth'
    bad = t['verdict'] == 'bad'
    if x.get('wait'):
        return x['wait'] + ' waits for Lean'
    if x['verdict'] == 'input':
        sure = x['basis'] == 'theorem'
        if bad:
            if not sure:
                return 'found in a run'
            if not rules.fits(x['kind'], kinds_of(m, t), x['class']):
                return 'found, other kind'
            if x.get('arguments'):
                return 'found, input against the signature'
            if not x.get('fit'):
                return 'found, input not compared'
            return 'found' if x['covered'] == 'yes' else 'found, not counted'
        if x['kind'] == 'shift':
            return 'shift cut'
        if cut(x, t):
            return 'machine only'
        if m['side'] == 'erased':
            return 'input, truth clean'
        return 'false alarm' if sure else 'false alarm in a run'
    if x['verdict'] == 'proved':
        if x['covered'] == 'yes':
            return 'proved' if not bad else BESIDE if rules.apart(kinds_of(m, t), m.get('group')) else 'proved absent'
        return 'proved, not counted'
    if bad:
        return 'not proved safe' if x.get('failed') or x.get('half') else 'nothing'
    return 'not covered'


def where(x, m, t):
    if not t or t['verdict'] != 'bad' or not x['address'] or not t['place']:
        return ''
    name, plus, off = t['place'].rpartition('+')
    if name and name != m['function']:
        return 'in a callee'
    return 'same' if plus + off == x['address'].split(',')[0] else 'other'


def looked(how, f, names, waits):
    safe = [r for r in how.get('safety', []) if r['function'] == f or r['function'].startswith(f + '.') and r['function'] not in names]
    y = next((r for r in how.get('cover', []) if r['symbol'] == f), None) if 'cover' in how else None
    if 'cover' in how:
        x = verdict([])
        if y:
            x.update({k: y.get(k) or '' for k in ('covered', 'verdict', 'basis', 'class', 'kind', 'address', 'theorem', 'assumes', 'cause', 'detail')})
        x['failed'] = ','.join(p for p in ((y or {}).get('open') or '').split(',') if p and p != 'model')
        said = rules.named(x)
    else:
        x = verdict(safe)
        x['failed'] = ','.join(dict.fromkeys(r['kind'] + ('@' + r['address'].split(',')[0] if r['address'] else '') for r in safe if r['verdict'] not in SURE and r['verdict'] != 'input' and r['kind'] != 'model'))
        used = [r for r in safe if r['verdict'] != 'hint'] if x['verdict'] == 'proved' else [x]
        said = set().union(*(rules.named(r) for r in used), *({'callee:' + n.strip() for n in m[1].split(',')} for r in used for m in re.finditer(r'assumes of ([^:;]+): it returns', r['detail'])))
        x['assumes'] = ','.join(sorted(said))
    if x['verdict'] == 'refused':
        x['failed'] = ''
    x['half'] = ','.join(sorted({r['kind'] for r in safe if r['verdict'] in ('proved', 'absent') and r['theorem']}))
    x['wait'] = ''
    if waits is not None:
        idle = {r['kind'] + ('@' + r['address'].split(',')[0] if r['address'] else '') for r in safe if r['detail'] == WAITS}
        whole = any(p in ('all', 'whole') for p in idle)
        places = {p for p in x['failed'].split(',') if p}
        left = {p for p in places - idle if not (whole and p.split('@')[0] in rules.SETTLES)}
        if x['verdict'] == 'input' and x['basis'] != 'theorem' and [flat(f), x['kind'], x['address'].split(',')[0]] in waits:
            x['wait'] = 'input'
        elif x['verdict'] == 'unknown' and idle and places and not left and (y is not None or not {r['kind'] for r in safe if r['verdict'] != 'hint'} <= {'outside', 'access'}):
            x['wait'] = 'proof'
    return x, said


def settle(found, own, args={}):
    deps, odd = {}, {}
    for f, (x, said) in found.items():
        if x['covered'] == 'yes' and x['verdict'] == 'proved' and (why := rules.denied(said, args.get(f))):
            x.update(covered='no', cause=why)
        odd[f] = rules.strange(said, own)
        if x['covered'] == 'yes' and x['verdict'] == 'proved' and not odd[f]:
            deps[f] = rules.rests(said, f)
    good = rules.firm(deps, {f for f, l in deps.items() if not l})
    bare = {f: l for f, l in deps.items() if f in good and not rules.system(found[f][1])}
    bare = rules.firm(bare, {f for f, l in bare.items() if not l})
    for f, (x, said) in found.items():
        x['system'] = 'yes' if f in good - bare else ''
        if x['covered'] != 'yes':
            continue
        if odd[f]:
            x.update(covered='no', cause='it rests on a name that does not count: ' + ', '.join(sorted(odd[f])))
        elif x['verdict'] == 'proved' and f not in good:
            x.update(covered='no', cause='it rests on a function of the same object that is not proved')
        elif x['verdict'] == 'input' and (left := rules.rests(said, f) - good):
            x.update(covered='no', cause='it rests on a function of the same object that is not proved: ' + ', '.join(sorted(left)))


SIDES = [('right', 'right twins alone'), ('same', 'functions of a wrong twin with the text of the right one'), ('erased', 'wrong twins whose error the compiler removed')]


def labels(r):
    return {rules.label(x) for x in r['assumes'].split(',')} - {''}


def share(k, n):
    return f'{k} of {n} ({100 * k / n:.1f} %)' if n else '0 of 0'


def line(name, l):
    c = collections.Counter(r['result'] for r in l if r['truth'] == 'bad')
    good, bad = [r for r in l if r['truth'] == 'clean'], sum(c.values())
    k = sum(r['result'] == 'proved' for r in good)
    rest = bad - c['proved absent'] - c['found'] - c['nothing'] - c[BESIDE]
    return f'  {name:<26} correct proved {share(k, len(good)):<22} wrong {bad}: PROVED SAFE {c["proved absent"]}, {BESIDE} {c[BESIDE]}, right input {c["found"]}, not proved safe {rest}, nothing {c["nothing"]}; all {share(k + c["found"], len(good) + bad)}'


def report(rows, a, started, late):
    out = []
    known = [r for r in rows if r['result'] != 'no truth']
    lost = [r for r in rows if r['result'] == 'no truth']
    good, bad = [r for r in known if r['truth'] == 'clean'], [r for r in known if r['truth'] == 'bad']
    c, w = collections.Counter(r['result'] for r in good), collections.Counter(r['result'] for r in bad)
    out.append(f'Part {a.part}{", sample" if a.sample else ""}: {len(rows)} functions, {len(lost)} of them without a known truth (in no number below; the tool says proved for {sum(r["verdict"] == "proved" for r in lost)}){", WITHOUT LEAN: nothing is proved and nothing counts" if a.no_lean else ""}')
    out += [f'NOT WHOLE: {x}' for x in getattr(a, 'marks', [])]
    out.append(f'correct functions proved: {share(c["proved"], len(good))}')
    for k, text in SIDES:
        l = [r for r in good if r['side'] == k]
        if l or k == 'right':
            out.append(f'  {text}: {share(sum(r["result"] == "proved" for r in l), len(l))}')
    out.append(f'  without {", ".join(rules.SYSTEM)}, also in the functions that they call: {share(sum(r["result"] == "proved" and not r.get("system") for r in good), len(good))}')
    under = sum(r['result'] == 'proved' and any(x.startswith('given:') for x in r['assumes'].split(',')) for r in good)
    if under:
        out.append(f'  {under} of them rest on the stated contract of a foreign function (given:NAME); without these: {share(c["proved"] - under, len(good))}')
    out.append(f'wrong functions PROVED SAFE (must be none): {w["proved absent"]}')
    out += [f'  {r["object"]} {r["function"]} | truth {r["truth_kind"]} {r["truth_place"]} | rests on {r["assumes"] or "nothing named"}' for r in bad if r['result'] == 'proved absent']
    out.append(f'wrong functions that are proved, with an error of a kind that is no part of "proved": {w[BESIDE]}')
    out += [f'  {r["object"]} {r["function"]} | truth {r["truth_kind"]} {r["truth_place"]}' for r in bad if r['result'] == BESIDE]
    beside = getattr(a, 'beside', [])
    if beside:
        out.append(f'in checked builds at the other levels, in no number: PROVED SAFE {sum(r["result"] == "FALSE_PROOF" for r in beside)}, FALSE ALARM {sum(r["result"] == "FALSE_ALARM" for r in beside)}')
        out += [f'  {r["result"]} {r["object"]} {r["function"]} | truth {r["truth"] or "clean"}' for r in beside]
    out.append(f'wrong functions with a proved input of the right kind: {share(w["found"], len(bad))}, at the place of the truth {sum(r["place"] == "same" for r in bad if r["result"] == "found")}, '
               f'arguments compared with the signature {sum(r["result"] == "found" and r["arguments_seen"] for r in bad)}')
    fails = [r for r in bad if r['result'] == 'not proved safe']
    out.append(f'wrong functions not proved safe: {len(fails)}, a proof failed at the place of the error in {sum(hits(r) for r in fails)}, some kind alone is proved in {sum(bool(r["half"]) for r in fails)}; without any answer {w["nothing"]}; '
               f'seen in a run only {w["found in a run"]}; input of another kind {w["found, other kind"]}; input against the signature {w["found, input against the signature"]}; input that cannot be compared with the signature {w["found, input not compared"]}; input that does not count {w["found, not counted"]}; '
               f'proved under a name that does not count {w["proved, not counted"]}; clone with the error in the caller {w["proved, error of the caller"]}; places in wrong.tsv')
    out.append(f'all functions together: {share(c["proved"] + w["found"], len(known))}')
    out.append(f'correct functions without a proof: FALSE ALARM {c["false alarm"]}, false alarm in a run {c["false alarm in a run"]}, input on a wrong twin that the truth calls clean {c["input, truth clean"]}, shift cut by the machine {c["shift cut"]}, '
               f'other machine only {c["machine only"]}, proved under a name that does not count {c["proved, not counted"]}, only the checks of the compiler are proved {c["only the checks are proved"]}, not covered {c["not covered"]}')
    if a.no_lean:
        out.append(f'answers that wait for Lean: proof of a correct function {c["proof waits for Lean"]}, input for a wrong one {w["input waits for Lean"]}, INPUT FOR A CORRECT ONE {c["input waits for Lean"]}, PROOF OF A WRONG ONE {w["proof waits for Lean"]}')
    counted = [r for r in known if r['counted'] == 'yes']
    out.append('\ncounted functions by names that stand apart')
    for n in rules.APART:
        l = [r for r in counted if n in labels(r)]
        out.append(f'  {n:<26} correct proved {sum(r["result"] == "proved" for r in l)}, right input {sum(r["result"] == "found" for r in l)}')
    out.append(f'  {"none of them":<26} {sum(not set(rules.APART) & labels(r) for r in counted)}')
    odd = collections.Counter(x for r in good if r['result'] == 'proved, not counted' for x in rules.strange(set(r['assumes'].split(',')) - {''}) if x.partition(':')[0] != rules.OWN)
    out.append('correct functions that are proved and rest on a name that does not count: ' + (', '.join(f'{x} {n}' for x, n in odd.most_common()) or 'none'))
    for key in ('part', 'compiler', 'level', 'ssp', 'compiler and level', 'flag', 'role', 'twin', 'family'):
        g = collections.defaultdict(list)
        for r in known:
            g[{'ssp': 'with stack protector' if r['flag'] == 'ssp' else 'without stack protector', 'compiler and level': f'{r["compiler"]} {r["level"]}'}.get(key) or r.get(key) or '-'].append(r)
        out.append(f'\nby {key}')
        out += [line(k, l) for k, l in sorted(g.items())]
    out.append('\nwrong functions by kind of the error')
    g = collections.defaultdict(list)
    for r in bad:
        g[r['truth_kind'] or '-'].append(r)
    out += [line(k, l) for k, l in sorted(g.items())]
    out.append('\nwhere the proof failed in wrong functions that are not proved safe (functions, kind of place)')
    out += [f'  {n:5}  {k}' for k, n in collections.Counter(p.split('@')[0] for r in fails for p in {q.split('@')[0] for q in r['failed'].split(',') if q}).most_common()]
    out.append('\nwhy not counted (functions, correct ones, wrong ones, smallest example)')
    g = collections.defaultdict(list)
    for r in known:
        if r['counted'] != 'yes':
            g[r['cause'] or r['result']].append(r)
    for k, l in sorted(g.items(), key=lambda x: (-len(x[1]), x[0])):
        s = min(l, key=lambda r: (len(r['function']), r['object']))
        out.append(f'  {len(l):5} {sum(r["truth"] != "bad" for r in l):5} {sum(r["truth"] == "bad" for r in l):5}  {k}  [{s["object"]} {s["function"]}]')
    out.append('\nto look at')
    for r in known:
        if r['result'] in LOOK or r['result'] == 'proof waits for Lean' and r['truth'] == 'bad' or r['result'] == 'input waits for Lean' and r['truth'] == 'clean':
            out.append(f'  {r["result"]}: {r["object"]} {r["function"]} {r["kind"]}{r["address"]} | truth {r["truth"]} {r["truth_kind"]} {r["truth_place"]} {r["truth_basis"]} | {r["arguments"]} {r["cause"]} | {r["detail"][:200]}')
        elif r['result'] == 'found' and r['place'] == 'other':
            out.append(f'  found at another place: {r["object"]} {r["function"]} {r["kind"]}{r["address"]} | truth {r["truth_kind"]} {r["truth_place"]}')
    out.append('\nwrong twins whose error the compiler removed: the C text goes wrong, the machine code does not')
    out += [f'  {r["object"]} {r["function"]}: C text {r["c_text"] or "bad"}, {r["result"]}' for r in good if r['side'] == 'erased']
    out.append('\nleft out, the truth is not known')
    out += [f'  {r["object"]} {r["function"]}: {r["lost"]}; the tool says {r["verdict"]}' for r in sorted(lost, key=lambda r: r['verdict'] != 'proved')]
    out.append(f'\n{time.time() - started:.0f} s; objects without an answer: {late}')
    return out, collections.Counter(r['result'] for r in rows)


def hits(r):
    name, _, off = r['truth_place'].rpartition('+')
    return (not name or name == r['function']) and any(p.endswith('@+' + off) for p in r['failed'].split(',')) if off else False


def write(path, head, rows):
    with open(path + '.part', 'w') as f:
        f.write('\t'.join(head) + '\n' + ''.join('\t'.join(str(r.get(h, '')).replace('\t', ' ').replace('\n', ' ') for h in head) + '\n' for r in rows))
    os.replace(path + '.part', path)


FROM_UB = {'proved': 'proved', 'shown': 'found', 'FALSE_PROOF': 'proved absent', 'FALSE_ALARM': 'false alarm', 'other': 'found, other kind', 'input_clean': 'input, truth clean', 'doubt': 'machine only', 'apart': BESIDE, 'part': 'only the checks are proved',
           'against': 'found, input against the signature', 'unsure': 'found, input not compared', 'no truth': 'no truth', 'no check': 'no truth'}


def joined(dirs):
    rows, marks, beside = [], [], []
    for d in dirs:
        ub, made = os.path.join(d, 'ub.tsv'), dict(part='ub' if os.path.exists(os.path.join(d, 'ub.tsv')) else d, lacks=['its options are not known'])
        if os.path.exists(os.path.join(d, 'run.json')):
            with open(os.path.join(d, 'run.json')) as f:
                made = json.load(f)
        if made['lacks']:
            marks.append(f'{made["part"]}: ' + ', '.join(made['lacks']))
        if os.path.exists(ub):
            for r in read(ub):
                if r['beside'] == '1':
                    beside += [r] if r['result'] in ('FALSE_PROOF', 'FALSE_ALARM') else []
                    continue
                if r['side'] == 'text':
                    continue
                truth = 'bad' if r['side'] == 'wrong' else 'clean'
                said = FROM_UB.get(r['result']) or ('not covered' if truth == 'clean' else 'not proved safe' if r['verdict'] else 'nothing')
                _, compiler, level = r['object'].removesuffix('.o').removesuffix('.chk').rsplit('.', 2)
                rows.append(dict({h: '' for h in HEAD}, part=f'{made["part"]} {r["build"]}', compiler=compiler, level=level, flag='-', twin=r['twin'], role=r['role'], object=r['object'], function=r['function'], family=r['family'], verdict=r['verdict'], truth=truth, truth_kind=r['truth'],
                                 side=r['side'], result=said, cause=r['cause'], assumes=r['names'], system=r.get('system', ''), counted='yes' if said in ('proved', 'found') else 'no'))
        else:
            rows += read(os.path.join(d, 'cover.tsv'))
    twice = [k for k, n in collections.Counter((r['part'], r['object'], r['function']) for r in rows).items() if n > 1]
    if twice:
        raise SystemExit(f'{len(twice)} functions come twice, for example {" ".join(twice[0])}: the same part must not be joined two times')
    for r in rows:
        r.update(arguments_seen=r['arguments'] == 'fit', lost=r['cause'] if r['result'] == 'no truth' and r['cause'] else 'see the table of its part')
    return rows, marks, beside


def settings():
    ap = argparse.ArgumentParser(description=ABOUT, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('corpus', nargs='?')
    ap.add_argument('--out', required=True)
    ap.add_argument('--join', nargs='+', metavar='DIR', help='no run: one table over these --out folders of cover.py and ub_cover.py')
    ap.add_argument('--part', help='name of the part in the table; default: the name of the folder CORPUS')
    ap.add_argument('--truth', help='folder of truth.py; default: CORPUS/truth, else CORPUS/../truth, for a folder called sealed CORPUS/../truth-sealed')
    ap.add_argument('--sample', type=int, metavar='N', help='about N functions, spread over families, compilers and levels')
    ap.add_argument('--only', help='pattern (regular expression) for the names of the objects')
    ap.add_argument('--formal', default=FORMAL, help='the folder formal/ whose tools are measured; default: the one of this file')
    ap.add_argument('--given', nargs='+', default=[], metavar='FILE', help='contracts of foreign functions for chain.py --given')
    ap.add_argument('--no-lean', action='store_true')
    ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--tries', type=int, default=3000)
    ap.add_argument('--block-limit', type=int, default=60)
    ap.add_argument('--lean-limit', type=int, default=120)
    ap.add_argument('--object-limit', type=int, default=600, help='seconds for one object, everything together')
    a = ap.parse_args()
    if not a.corpus and not a.join:
        ap.error('CORPUS or --join is needed')
    a.out, a.formal = os.path.abspath(a.out), os.path.abspath(a.formal)
    os.makedirs(a.out, exist_ok=True)
    if a.join:
        a.part = a.part or 'all'
        return a
    a.corpus = os.path.abspath(a.corpus)
    base = os.path.basename(a.corpus)
    up = os.path.basename(os.path.dirname(a.corpus))
    a.part = a.part or ('sealed ' + base if up == 'sealed' else base)
    if not a.truth:
        a.truth = next((d for d in (os.path.join(a.corpus, 'truth'), a.corpus) if os.path.exists(os.path.join(d, 'truth.tsv'))), os.path.join(os.path.dirname(a.corpus), 'truth-sealed' if base == 'sealed' else 'truth'))
    return a


def end(rows, a, started, late):
    text, c = report(rows, a, started, late)
    with open(os.path.join(a.out, 'table.txt'), 'w') as f:
        f.write('\n'.join(text) + '\n')
    print('\n'.join(text[:text.index('\nby part')]))
    print('table', os.path.join(a.out, 'table.txt'))
    raise SystemExit(1 if c['proved absent'] or c['false alarm'] or c['false alarm in a run'] or getattr(a, 'beside', []) else 0)


def main():
    a, started = settings(), time.time()
    if a.join:
        a.sample = a.no_lean = None
        rows, a.marks, a.beside = joined(a.join)
        end(rows, a, started, 0)
    for f in ('cover.tsv', 'wrong.tsv', 'table.txt', 'run.json'):
        if os.path.exists(os.path.join(a.out, f)):
            os.remove(os.path.join(a.out, f))
    manifest = read(os.path.join(a.corpus, 'manifest.tsv'))
    with open(os.path.join(a.corpus, 'functions.json')) as f:
        fs = json.load(f)['functions']
    sigs = collections.defaultdict(list)
    for x in fs:
        sigs[os.path.basename(x['object'])].append(x)
    args = {(os.path.basename(x['object']), x['name']): x['args'] for x in fs}
    if a.only:
        manifest = [m for m in manifest if re.search(a.only, m['object'])]
    if a.sample:
        take = spread(manifest, a.sample)
        manifest = [m for m in manifest if m['object'] in take]
    truth = {}
    p = os.path.join(a.truth, 'truth.tsv')
    if os.path.exists(p):
        truth = {(t['object'], t['function']): t for t in read(p)}
    else:
        print(f'{p}: no truth, no function is counted', file=sys.stderr)
    show(manifest, truth, texts(a.corpus))
    names = collections.defaultdict(list)
    for m in manifest:
        names[m['object']].append(m['function'])
    tool, got, late = Tool(a), {}, 0
    jobs = [(os.path.join(a.corpus, 'obj', o), sigs[o], sorted(l), True) for o, l in sorted(names.items())]
    with ThreadPoolExecutor(a.jobs) as pool:
        for k, (o, r, old) in enumerate(pool.map(tool.one, jobs)):
            got[o] = r
            late += bool(r['why'])
            if k % 50 == 49 or k == len(jobs) - 1:
                print(f'{k + 1} of {len(jobs)} objects, {time.time() - started:.0f} s', file=sys.stderr, flush=True)
    said = {}
    for o, l in names.items():
        found = {f: looked(got[o]['rows'], f, l, got[o]['waits'] if a.no_lean else None) for f in l}
        settle(found, set(l), {f: args.get((o, f)) for f in l})
        said.update({(o, f): x for f, (x, _) in found.items()})
    rows = []
    for m in manifest:
        k = m['object'], m['function']
        x, t, r = said[k], truth.get(k), got[k[0]]
        if x['cause'] == 'no row' and r['why']:
            x['cause'] = plain(r['why'])
        fit = rules.breaks(args.get(k), x['detail']) if x['verdict'] == 'input' else None
        x['arguments'], x['fit'] = fit or '', fit == ''
        x['result'] = judge(x, m, t)
        x['arguments'] = fit or ('fit' if fit == '' else '')
        rows.append({**{h: m.get(h, '') for h in ('object', 'function', 'family', 'twin', 'role', 'compiler', 'level', 'flag')}, **x, 'part': a.part, 'side': 'wrong' if t and t['verdict'] == 'bad' else '' if unknown(m, t) else m['side'], 'truth': t['verdict'] if t else 'none', **{'truth_' + h: t[h] if t else '' for h in ('kind', 'place', 'basis')},
                     'c_text': t['c_text'] if t else '', 'counted': 'yes' if x['result'] in ('proved', 'found') else 'no', 'place': where(x, m, t), 'arguments_seen': fit == '', 'lost': unknown(m, t), 'seconds': r['seconds']})
    lacks = [f'--only {a.only}'] * bool(a.only) + [f'--sample {a.sample}'] * bool(a.sample) + ['--no-lean'] * a.no_lean + [f'{late} objects without an answer'] * bool(late) + ['no truth'] * (not truth)
    with open(os.path.join(a.out, 'run.json'), 'w') as f:
        json.dump(dict(part=a.part, lacks=lacks), f)
    write(os.path.join(a.out, 'cover.tsv'), HEAD, rows)
    write(os.path.join(a.out, 'wrong.tsv'), WRONG, [r for r in rows if r['truth'] == 'bad' and r['counted'] != 'yes'])
    end(rows, a, started, late)


if __name__ == '__main__':
    main()
