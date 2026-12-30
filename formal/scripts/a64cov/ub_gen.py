import argparse
import importlib.util
import json
import os
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ub_core as core

LEVELS = ['O0', 'O1', 'O2', 'O3', 'Os']
COMPILERS = ['gcc', 'clang']
CONF = [(c, l) for l in LEVELS for c in COMPILERS]


def load(paths):
    for p in paths:
        spec = importlib.util.spec_from_file_location(os.path.basename(p)[:-3], p)
        spec.loader.exec_module(importlib.util.module_from_spec(spec))


def core_confs(kind, index, nr):
    ks = list(core.GROUP)
    a = (index * 2 + ks.index(kind) + nr) % 5
    return {('gcc', LEVELS[a]), ('clang', LEVELS[(a + 1 + index) % 5])}


def main():
    p = argparse.ArgumentParser()
    p.add_argument('out')
    p.add_argument('--seed', default='1')
    p.add_argument('--nr', type=int, nargs='+', default=[1])
    p.add_argument('--only', default='')
    p.add_argument('--families', nargs='+', default=[os.path.join(here, f'ub_fam_{x}.py') for x in 'abc'])
    p.add_argument('--again', nargs='*', default=[])
    p.add_argument('--again-nr', type=int, default=9)
    a = p.parse_args()
    load(a.families)
    first = set(core.FAMS)
    load(a.again)
    os.makedirs(a.out + '/src', exist_ok=True)
    order = {}
    index = []
    for name, f in core.FAMS.items():
        i = order[f.kind] = order.get(f.kind, -1) + 1
        if a.only and name not in a.only.split(','):
            continue
        for nr in a.nr if name in first else [a.again_nr]:
            o = core.make(name, nr, a.seed)
            open(f'{a.out}/src/{o.prefix}.c', 'w').write(o.text)
            index.append(dict(prefix=o.prefix, family=name, nr=nr, kind=o.kind, group=o.group, cxx=o.cxx, trigger=o.trigger, basis=o.basis, limit=o.limit, funcs=o.funcs, tries=o.tries,
                              core=sorted(f'{c}.{l}' for c, l in core_confs(o.kind, i, nr))[(i + nr) % 2 if name not in first else 0:][:1 if name not in first else 2]))
    json.dump(index, open(a.out + '/index.json', 'w'), indent=0)
    json.dump({k: core.CONTRACT[k] for k in core.PROTO}, open(a.out + '/externs.json', 'w'), indent=1)
    n = {}
    for x in index:
        n[x['kind']] = n.get(x['kind'], 0) + 1
    print(len(index), 'sources,', sum(len(x['funcs']) for x in index), 'functions,', len(n), 'kinds, fewest per kind', min(n.values()))


main()
