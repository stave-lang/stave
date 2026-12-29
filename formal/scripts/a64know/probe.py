import csv, fnmatch, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
formal = os.path.dirname(os.path.dirname(here))
sys.path.insert(0, os.path.join(formal, 'A64Stave'))
import known, objects, outside, safety

folder, out, *want = sys.argv[1:]
lean = 0 if 'nolean' in want else 60
want = [w for w in want if w != 'nolean' and not w.startswith('given=')]
for w in [w for w in want if w.startswith('@')]:
    with open(w[1:]) as f:
        want += [l.strip() for l in f]
sigs = os.path.join(folder, 'functions.json')
known.load([w[6:] for w in sys.argv[3:] if w.startswith('given=')])
types = objects.Types(sigs)
os.makedirs(out, exist_ok=True)


def one(row):
    name, path = row['function'], os.path.join(folder, 'obj', row['object'])
    tag = f"{name}.{row['object'].split('.', 1)[1][:-2]}"
    try:
        program = objects.Program([path], types)
        d = program.pick(name, path)
        try:
            program.typed(d)
        except objects.Refused:
            pass
        line = outside.request(program, d)
    except Exception as e:
        return tag, f'refused: {type(e).__name__} {e}'
    if line is None:
        return tag, 'no request'
    to = os.path.join(out, tag)
    os.makedirs(to, exist_ok=True)
    with open(os.path.join(to, 'request'), 'w') as f:
        f.write(line + '\n')
    try:
        r = subprocess.run([os.path.join(formal, '.lake/build/bin/a64outside'), to], input=line + '\n', capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return tag, 'late'
    rows = [l.split('\t') for l in r.stdout.split('\n') if l.count('\t') > 4]
    last = [t for t in rows if t[2] in ('outside', 'contract', 'unwritten')]
    if not last:
        return tag, 'stopped: ' + (r.stderr or r.stdout)[:200]
    t = last[-1]
    if t[3] not in ('open', 'part'):
        return tag, f'{t[2]} {t[3]} {t[1]}: {t[5][:230]}'
    old = safety.old_name(name)
    verdict = t[3]
    if lean:
        for end in ('.lean', '.more'):
            p = os.path.join(to, old + end)
            if not os.path.exists(p):
                continue
            q = os.path.join(to, old + end.replace('.', '_') + '.lean')
            os.replace(p, q)
            try:
                c = subprocess.run(['lake', 'env', 'lean', q], cwd=formal, capture_output=True, text=True, timeout=lean)
            except subprocess.TimeoutExpired:
                verdict = t[3] + ' LATE'
                continue
            if c.returncode == 0 and f"{t[4]}' depends on axioms: [propext" in c.stdout and 'sorry' not in c.stdout:
                return tag, f'PROVED {t[3]}: {t[5][-150:]}'
            verdict = t[3] + ' REFUSED ' + next((l.split('error: ')[-1] for l in c.stdout.split('\n') if 'error' in l), '')[:120]
    return tag, f'{verdict}: {t[5][-150:]}'


with open(os.path.join(folder, 'manifest.tsv')) as f:
    rows = [r for r in csv.DictReader(f, delimiter='\t') if ('calls' not in want or r['ca'] != 'none') and any(fnmatch.fnmatch(f"{r['function']}.{r['object'].split('.', 1)[1][:-2]}", w) for w in want)]
with ThreadPoolExecutor(4) as pool:
    for tag, said in pool.map(one, rows):
        print(f'{tag}\t{said}', flush=True)
