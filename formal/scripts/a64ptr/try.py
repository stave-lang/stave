import collections, glob, json, os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
stave = os.path.join(here, '..', '..', 'A64Stave')
sys.path.insert(0, stave)
import shapes

corpus, out, many, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
only = sys.argv[5].split(',') if len(sys.argv) > 5 else None
random.seed(seed)
sigs = os.path.join(corpus, 'functions.json')
know = {}
for f in json.load(open(sigs))['functions']:
    know[f['object'], f['name']] = f
rows = [dict(zip(('object', 'function', 'family', 'inst', 'twin'), l.split('\t'))) for l in open(os.path.join(corpus, 'manifest.tsv')).read().splitlines()[1:]]


def mine(r):
    f = know.get((r['object'], r['function'])) or know.get((r['object'].rsplit('.', 1)[0], r['function']))
    a = f and f.get('args')
    return bool(a) and shapes.new(a) and shapes.tokens(a) is not None


pool = [r for r in rows if mine(r)]
if only:
    pool = [r for r in pool if any(r['function'].startswith(o) or r['object'] == o for o in only)]
if os.environ.get('TWIN'):
    pool = [r for r in pool if (r['twin'] == 'ok') == (os.environ['TWIN'] == 'ok')]
random.shuffle(pool)
pool = pool[:many]
by = collections.defaultdict(list)
for r in pool:
    by[r['object']].append(r)


def run(o):
    to = os.path.join(out, o)
    names = [r['function'] for r in by[o]]
    try:
        subprocess.run([sys.executable, '-B', os.path.join(stave, 'chain.py'), os.path.join(corpus, 'obj', o), *names, '--sigs', sigs, '--only-safety', '--out', to, '--threads', '1', '--jobs', '1',
                        '--lean-limit', os.environ.get('LEAN', '90'), '--block-limit', '60'], stdout=subprocess.DEVNULL, stderr=open(to + '.err', 'w'), timeout=400)
    except subprocess.TimeoutExpired:
        pass
    got = collections.defaultdict(list)
    for p in glob.glob(os.path.join(to, '**', '*.safety.tsv'), recursive=True):
        for l in open(p):
            t = l.rstrip('\n').split('\t')
            if len(t) > 3 and t[2] not in ('access',):
                got[t[0]].append(t)
    return [(r, got.get(r['function'], [])) for r in by[o]]


os.makedirs(out, exist_ok=True)
count = collections.Counter()
with ThreadPoolExecutor(4) as ex:
    for l in ex.map(run, by):
        for r, got in l:
            kinds = {t[2]: t[3] for t in got}
            ok = r['twin'] == 'ok'
            full = kinds.get('outside') == kinds.get('whole') == 'proved'
            v = 'input' if 'input' in kinds.values() else 'proved' if full else 'outside' if kinds.get('outside') == 'proved' else 'open'
            if v == 'open' and 'outside' not in kinds and not any(k in kinds for k in ('whole', 'end')):
                v = 'refused'
            count[('ok ' if ok else 'bad ') + v] += 1
            if v == 'refused' and os.environ.get('QUIET'):
                continue
            if v != 'proved' if ok else v != 'input':
                print(f"{'ok' if ok else 'BAD'} {v:8}{r['object']} {r['function']} " + ' | '.join(f'{t[2]}={t[3]} {t[1]} {t[-1][:0]}{t[5][:170]}' for t in got if t[3] != 'proved'))
print(dict(count))
