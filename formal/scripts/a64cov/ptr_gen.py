import argparse, json, os, random, re, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ptr_lib as lib

LEVELS = ['O0', 'O1', 'O2', 'O3', 'Os']
FLAGS = ['ssp', 'bti', 'pic', 'noat', 'v82']


def batch(f):
    return max('d', re.search(r'_([a-z])\.fam', f.where)[1])


def configs(nr, inst, builds):
    every = [(c, l) for l in LEVELS for c in ('gcc', 'clang')]
    at = nr * 3 + inst * 5
    out = [every[(at + k * 3 + (k * inst)) % 10] for k in range(min(builds, 10))]
    out = list(dict.fromkeys(out)) if builds < 10 else every
    return [(*c, FLAGS[(nr // 2 + inst) % 5] if k == 0 and (nr + inst) % 2 else '-') for k, c in enumerate(out)]


def seal(folder, out, seed, only):
    fams = [f for f in lib.families(folder) if not only or re.fullmatch(only, batch(f) + '/' + f.name)]
    names = sorted(f.name for f in fams)
    hidden = set(random.Random(f'{seed}/seal').sample(names, (len(names) + 3) // 4))
    os.makedirs(out, exist_ok=True)
    for f in sorted(os.listdir(folder)):
        if f.startswith('ptr_') and f.endswith('.fam'):
            with open(os.path.join(folder, f)) as g:
                parts = ['family ' + x for x in ('\n' + g.read()).split('\nfamily ')[1:]]
            keep = [x.rstrip('\n') + '\n' for x in parts if x.split()[1] not in hidden]
            away = [x.rstrip('\n') + '\n' for x in parts if x.split()[1] in hidden]
            with open(os.path.join(folder, f), 'w') as g:
                g.write('\n'.join(keep))
            if away:
                with open(os.path.join(out, f.replace('ptr_', 'ptr_sealed_')), 'w') as g:
                    g.write('\n'.join(away))
    print(len(names) - len(hidden), 'families stay,', len(hidden), 'are sealed')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out')
    ap.add_argument('--families', nargs='+', default=[HERE], help='folders with ptr_*.fam')
    ap.add_argument('--seed', default='20261229')
    ap.add_argument('--first', type=int, default=0)
    ap.add_argument('--variants', type=int, default=2)
    ap.add_argument('--builds', type=int, default=3, help='objects of each variant; 10 is every level of both compilers')
    ap.add_argument('--only', default='', help='pattern (regular expression) for BATCH/FAMILY; the files a to d are batch d, each later file is one of its own')
    ap.add_argument('--seal', help='move a quarter of the families (of --only) into this folder and stop')
    a = ap.parse_args()
    if a.seal:
        return seal(a.families[0], a.seal, a.seed, a.only)
    os.makedirs(os.path.join(a.out, 'src'), exist_ok=True)
    fams = sorted((f for d in a.families for f in lib.families(d)), key=lambda f: (batch(f), f.name))
    if len({f.name for f in fams}) != len(fams):
        raise SystemExit('a family name occurs twice in the folders')
    plan, meta, count = [], {}, 0
    for nr, f in enumerate(fams):
        if a.only and not re.fullmatch(a.only, batch(f) + '/' + f.name):
            continue
        for i in range(a.first, a.first + a.variants):
            x = lib.Instance(f, i, a.seed)
            with open(os.path.join(a.out, 'src', x.base + '.c'), 'w') as g:
                g.write(x.text)
            meta[x.base] = {'family': f.name, 'axes': x.axes, 'funs': x.funs}
            cs = configs(nr, i - a.first, a.builds)
            plan += [(x.base, *c) for c in cs]
            count += len(cs) * len(x.funs)
    with open(os.path.join(a.out, 'plan.tsv'), 'w') as g:
        g.writelines('\t'.join(p) + '\n' for p in plan)
    with open(os.path.join(a.out, 'meta.json'), 'w') as g:
        json.dump(meta, g, indent=0, sort_keys=True)
    print(f'{len(meta)} sources, {len(plan)} objects, {len({m["family"] for m in meta.values()})} families, {count} functions')


main()
