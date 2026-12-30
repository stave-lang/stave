import ast
import random
import re
import sys


def parts(path):
    text = open(path).read()
    lines = text.split('\n')
    out = []
    for f in ast.parse(text).body:
        if isinstance(f, ast.FunctionDef) and f.decorator_list:
            a = f.decorator_list[0].lineno - 1
            out.append((f.name, f.decorator_list[0].args[0].value, a, f.end_lineno, '\n'.join(lines[a:f.end_lineno])))
    return lines, out


def main():
    seed, sealed, extra, *files = sys.argv[1:]
    r = random.Random(seed)
    kinds, got = {}, {}
    for p in files:
        got[p] = parts(p)
        for name, kind, *_ in got[p][1]:
            kinds.setdefault(kind, []).append(name)
    pick = {r.choice(v) for v in kinds.values()}
    moved = []
    for p, (lines, fs) in got.items():
        drop = set()
        for name, _, a, b, text in fs:
            if name in pick:
                moved.append(text)
                drop |= set(range(a, b))
        rest = '\n'.join(l for i, l in enumerate(lines) if i not in drop)
        open(p, 'w').write(re.sub(r'\n{4,}', '\n\n\n', rest).rstrip('\n') + '\n')
    moved += [t for *_, t in parts(extra)[1]]
    open(sealed, 'w').write('from ub_core import BIG, LOW, fam, table, word\n\n\n' + '\n\n\n'.join(moved) + '\n')
    print(sum(len(v) for v in kinds.values()) - len(pick), 'open,', len(moved), 'sealed, fewest open families of a kind:', min(len(v) - 1 for v in kinds.values()))


main()
