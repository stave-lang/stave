#!/usr/bin/env python3
import csv, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
A = {'ptr': 'u32', 'len': 1}
NODE = {'ptr': 'u64', 'count': 2, 'type': 'struct node', 'link': [8], 'null': True}
BUF = {'ptr': 'u64', 'count': 2, 'type': 'struct buf', 'fields': [{'at': 0, 'ptr': 'u8', 'len_at': 8, 'len_type': 'u32', 'mul': 1}]}
GRID = {'ptr': 'f32', 'size': {'args': [1, 2], 'mul': 1, 'add': 0}}
SIG = {'sum': [A, 'u32'], 'list': [NODE], 'free_list': [NODE | {'heap': True}], 'word': [{'ptr': 'u8', 'zero': True}], 'copy': [{'ptr': 'u8', 'zero': True}], 'buf': [BUF], 'div': ['u32', 'u32'], 'shift': ['u32', 'u32'],
       'call': [{'fn': ['u32'], 'ret': 'u32'}, 'u32'], 'read_ok': [], 'many': ['u32', '...'], 'text': [{'ptr': 'u8', 'len': 1}, 'u32', 'i32'], 'mean': [{'ptr': 'f64', 'len': 1}, 'u32'], 'grid': [GRID, 'u32', 'u32'], 'loop_endless': [{'ptr': 'u8', 'len': 1}, 'u32'], 'row': [{'ptr': 'u32', 'count': 16}, 'u32'], 'found': [A, 'u32', 'u32']}
RET = {'free_list': 'void', 'text': 'i32', 'mean': 'f64', 'grid': 'f32', 'row': {'ptr': 'u32', 'in': 0, 'count': 4}, 'found': {'ptr': 'u32', 'in': 0}}
KINDS = ['freed_twice', 'outside', 'null', 'freed', 'div0', 'shift', 'contract', 'unwritten', 'endless', 'crosses', 'stack', 'result', 'unsure']


def main():
    out = os.path.abspath(sys.argv[1])
    c = os.path.join(out, 'corpus')
    for d in ('src', 'obj'):
        os.makedirs(os.path.join(c, d), exist_ok=True)
    with open(os.path.join(HERE, 'truth_try.c')) as f:
        text = f.read()
    with open(os.path.join(c, 'src', 'try.c'), 'w') as f:
        f.write(text)
    fs, rows = [], []
    for n in dict.fromkeys(re.findall(r'^(?:u32|i32|void|double|float) \*?(\w+)\([^;]*\{', text, re.M)):
        kind = next((k for k in KINDS if n.endswith('_' + k)), 'ok')
        stem = n[:-len(kind) - 1]
        for level in ('O0', 'O2', 'Os'):
            fs.append({'name': n, 'object': f'try.clang.{level}.o', 'args': SIG.get(n, SIG.get(stem, ['u32'])), 'ret': RET.get(stem, 'u32')})
            rows.append((f'try.clang.{level}.o', n, 'ok' if kind == 'ok' else 'bad', kind))
    for level in ('O0', 'O2', 'Os'):
        subprocess.run(['clang', '--target=aarch64-linux-gnu', f'-{level}', '-g', '-w', '-c', os.path.join(c, 'src', 'try.c'), '-o', os.path.join(c, 'obj', f'try.clang.{level}.o')], check=True)
    with open(os.path.join(c, 'functions.json'), 'w') as f:
        json.dump({'functions': fs}, f)
    with open(os.path.join(c, 'manifest.tsv'), 'w') as f:
        f.write('object\tfunction\ttwin\tsrc\n' + ''.join(f'{o}\t{n}\t{t}\ttry.c\n' for o, n, t, _ in rows))
    subprocess.run([sys.executable, os.path.join(HERE, 'truth.py'), c, '--out', os.path.join(out, 'truth'), '--again', '--jobs', '1'], check=True)
    with open(os.path.join(out, 'truth', 'truth.tsv')) as f:
        got = {(r['object'], r['function']): r for r in csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE)}
    wrong = 0
    for o, n, _, kind in rows:
        r = got[o, n]
        have = r['kind'] or ('stack' if 'stack:' in r['note'] else r['verdict'])
        if have != ('clean' if kind == 'ok' else kind) and not (kind == 'crosses' and have == 'outside') and not (n == 'heap_freed_twice' and '.O0' not in o and have == 'clean') and not (kind == 'unsure' and '.O0' not in o and have == 'clean'):
            wrong += 1
            print('wanted', kind, 'got', *(r[k] for k in ('object', 'function', 'verdict', 'kind', 'place', 'input', 'c_text', 'machine_only', 'note')), sep=' | ')
    print(f'{len(rows)} functions, {wrong} not as wanted')
    raise SystemExit(wrong != 0)


main()
