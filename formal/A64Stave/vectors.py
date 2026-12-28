#!/usr/bin/env python3
import json, re, subprocess, sys

KIND = {s + str(n): n for s in 'ui' for n in (8, 16, 32, 64)} | {'f64': 64}


def main():
    if len(sys.argv) != 3:
        sys.exit('usage: vectors.py PROGRAM OPS.stv < cases.json')
    with open(sys.argv[2]) as f:
        fns = {m[0]: (k, len([a for a in m[1].split(', ') if a]))
               for k, m in enumerate(re.findall(r'^pub (?:extern "C" )?fn (\w+)\((.*?)\) -> \w+ \{$', f.read(), re.M))}
    cases, groups = json.load(sys.stdin)['cases'], {}
    for i, c in enumerate(cases):
        groups.setdefault(c['fn'].split('::')[-1], []).append(i)
    out = [None] * len(cases)
    for name, ids in groups.items():
        if name not in fns:
            sys.exit(f'{name}: not in the package')
        k, n = fns[name]
        for at in range(0, len(ids), 2000):
            part = ids[at:at + 2000]
            words = [str(int(a['value']) % 2 ** KIND[a['type']]) for i in part for a in cases[i]['args']]
            if len(words) != n * len(part):
                sys.exit(f'{name}: wrong number of arguments')
            r = subprocess.run([sys.argv[1], str(k), str(len(part)), str(n), *words], capture_output=True, text=True, timeout=300)
            got = r.stdout.split()
            if r.returncode or len(got) != len(part):
                sys.exit(f'{name}: exit {r.returncode} after {len(got)} cases: {r.stderr[-300:]}')
            for i, v in zip(part, got):
                out[i] = {'id': cases[i]['id'], 'value': int(v)}
    json.dump({'results': out}, sys.stdout)
    print()


main()
