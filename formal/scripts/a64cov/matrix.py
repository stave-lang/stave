import argparse, itertools, os, re, struct, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import build, gen


def rows(d):
    with open(os.path.join(d, 'manifest.tsv')) as f:
        head, *rest = [l.rstrip('\n').split('\t') for l in f]
    return [dict(zip(head, r)) for r in rest]


def pairs(a):
    got, one, main = Counter(), Counter(), [r for r in rows(a.dir) if r['role'] == 'main']
    names = list(gen.AXES)
    for r in main:
        has = {k: r[k].split('+') for k in names}
        for k in names:
            one.update((k, v) for v in has[k])
        for x, y in itertools.combinations(names, 2):
            got.update((x, v, y, w) for v in has[x] for w in has[y])
    every = [(x, v, y, w) for x, y in itertools.combinations(names, 2) for v in gen.AXES[x] for w in gen.AXES[y]]
    lost = [p for p in every if not got[p]]
    print(f'{len(main)} main functions, {len(every) - len(lost)} of {len(every)} pairs, smallest count {min(got[p] for p in every)}')
    for p in lost:
        print('no function:', *p)
    for k in names:
        print(k, ' '.join(f'{v}:{one[k, v]}' for v in gen.AXES[k]))
    for k in ('role', 'twin', 'mistake', 'compiler', 'level', 'flag'):
        print(k, ' '.join(f'{v}:{n}' for v, n in sorted(Counter(r[k] for r in rows(a.dir)).items())))


def words(a):
    count, first = Counter(), {}
    for o in sorted(os.listdir(os.path.join(a.dir, 'obj'))):
        path = os.path.join(a.dir, 'obj', o)
        with open(path, 'rb') as f:
            b = f.read()
        shoff, = struct.unpack_from('<Q', b, 40)
        size, n = struct.unpack_from('<HH', b, 58)
        heads = [struct.unpack_from('<IIQQQQIIQQ', b, shoff + i * size) for i in range(n)]
        syms = build.symbols(path)
        marks = {}
        for name, _, _, sec, v, _ in syms:
            if name[:2] in ('$x', '$d') and sec < n:
                marks.setdefault(sec, []).append((v, name[1]))
        for name, kind, _, sec, v, s in syms:
            if kind != 2 or not sec or sec >= n:
                continue
            code = sorted(marks.get(sec, []))
            for at in range(v, v + s, 4):
                here = [m for m in code if m[0] <= at]
                if here and here[-1][1] == 'd':
                    continue
                w, = struct.unpack_from('<I', b, heads[sec][4] + at)
                count[w] += 1
                first.setdefault(w, f'{o}:{name}+{at - v:#x}')
    with open(a.words, 'w') as f:
        f.writelines(f'{w} {c} {first[w]}\n' for w, c in sorted(count.items()))
    print(f'{sum(count.values())} instructions, {len(count)} different words')


def classes(a):
    with open(os.path.join(HERE, '..', '..', 'Arm64', 'Decode.lean')) as f:
        known = re.findall(r'^\s*\| \.\w+.*=> "(\w+)"', f.read(), flags=re.M)
    with open(a.names) as f:
        seen = dict(l.split()[:2] for l in f if not l.startswith('none'))
    seen = {k.split(':')[-1]: int(v) for k, v in seen.items()}
    never = [k for k in dict.fromkeys(known) if k not in seen]
    print(f'{len(seen)} of {len(dict.fromkeys(known))} classes occur')
    print('never:', ' '.join(never))
    print('rare:', ' '.join(f'{k}:{v}' for k, v in sorted(seen.items(), key=lambda x: x[1]) if v < 20))
    with open(a.names) as f:
        print('not decoded:', *[l.rstrip('\n') for l in f if l.startswith('none')][:60], sep='\n')


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('step', choices=['pairs', 'words', 'classes'])
    ap.add_argument('dir')
    ap.add_argument('--words', default='words.txt', help='words: file to write, one line with word, count and first place')
    ap.add_argument('--names', default='names.txt', help='classes: output of matrix.lean over that file')
    a = ap.parse_args()
    {'pairs': pairs, 'words': words, 'classes': classes}[a.step](a)


if __name__ == '__main__':
    main()
