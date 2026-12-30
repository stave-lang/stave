import argparse
import concurrent.futures
import json
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ub_core as core

LEVELS = ['O0', 'O1', 'O2', 'O3', 'Os']
SAN = {'gcc': ['-fsanitize=undefined,float-cast-overflow', '-fsanitize-trap=all'], 'clang': ['-fsanitize=undefined,float-cast-overflow,local-bounds', '-fsanitize-trap=all']}
WARN = ['-Wall', '-Wextra', '-Wno-unused-parameter', '-Wno-missing-field-initializers']


def words(tool, args, a):
    return (a.gcc if tool == 'gcc' else a.clang).split() + args


def compile_one(job):
    a, x, tool, level, chk, has_cxx = job
    src, name = f'src/{x["prefix"]}.c', f'{x["prefix"]}.{tool}.{level}'
    cxx = chk and x['cxx'] and has_cxx
    lang = ['-x', 'c++'] if cxx else []
    out = f'obj/{name}.chk.o' if chk else f'obj/{name}.o'
    ir = f'obj/{name}.ll'
    if not chk:
        steps = [words(tool, lang + ['-' + level, '-g', *WARN, '-c', src, '-o', out], a)]
    elif tool == 'gcc' or level == 'O0':
        steps = [words(tool, lang + ['-' + level, '-g', '-w', *SAN[tool], '-c', src, '-o', out], a)]
    else:
        steps = [words(tool, lang + ['-O1', '-Xclang', '-disable-llvm-passes', '-g', '-w', *SAN[tool], '-S', '-emit-llvm', src, '-o', ir], a),
                 words(tool, ['-' + level, '-g', '-w', '-fsanitize=local-bounds', '-fsanitize-trap=all', '-x', 'ir', '-c', ir, '-o', out], a)]
    err = ''
    for s in steps:
        r = subprocess.run(s, cwd=a.out, capture_output=True, text=True)
        err += r.stderr
        if r.returncode:
            return dict(prefix=x['prefix'], tool=tool, level=level, chk=chk, cxx=cxx, out=out, steps=steps, err=err, ok=False)
        if s is steps[0] and len(steps) == 2:
            text = open(f'{a.out}/{ir}').read()
            open(f'{a.out}/{ir}', 'w').write(re.sub(r'(call void @llvm\.ubsantrap\(i8 \d+\))', r'\1 nomerge', text))
    if len(steps) == 2:
        os.remove(f'{a.out}/{ir}')
    return dict(prefix=x['prefix'], tool=tool, level=level, chk=chk, cxx=cxx, out=out, steps=steps, err=err, ok=True)


def version(tool, a):
    return subprocess.run(words(tool, ['--version'], a), capture_output=True, text=True).stdout.split('\n')[0]


def compile_all(a, index, tool):
    os.makedirs(f'{a.out}/obj', exist_ok=True)
    for f in os.listdir(f'{a.out}/obj'):
        if f'.{tool}.' in f:
            os.remove(f'{a.out}/obj/{f}')
    r = subprocess.run(words(tool, ['-x', 'c++', '-c', '-', '-o', '/dev/null'], a), input='int a;', capture_output=True, text=True)
    jobs = [(a, x, tool, l, c, r.returncode == 0) for x in index for l in a.levels.split(',') for c in (False, True)]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        done = list(ex.map(compile_one, jobs))
    json.dump(dict(version=version(tool, a), cxx=r.returncode == 0, done=done), open(f'{a.out}/built.{tool}.json', 'w'), indent=0)
    print(tool, version(tool, a), 'C++' if r.returncode == 0 else 'no C++', len(done), 'objects')


def main():
    p = argparse.ArgumentParser()
    p.add_argument('out')
    p.add_argument('--gcc', default='gcc')
    p.add_argument('--clang', default='clang --target=aarch64-linux-gnu')
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--levels', default=','.join(LEVELS))
    p.add_argument('--tools', default='gcc,clang')
    p.add_argument('--no-tables', action='store_true')
    a = p.parse_args()
    index = json.load(open(a.out + '/index.json'))
    for t in filter(None, a.tools.split(',')):
        compile_all(a, index, t)
    if a.no_tables:
        return
    built = {t: json.load(open(f'{a.out}/built.{t}.json')) for t in ('gcc', 'clang')}
    by = {x['prefix']: x for x in index}
    done = sorted((d for b in built.values() for d in b['done']), key=lambda d: (d['prefix'], d['tool'], d['level'], d['chk']))
    rows, funcs, warns, cmds, bad = [], [], [], {}, 0
    for d in done:
        x, tool, level, chk, out, steps, err = by[d['prefix']], d['tool'], d['level'], d['chk'], d['out'], d['steps'], d['err']
        base = os.path.basename(out)
        if not d['ok']:
            bad += 1
            print('REFUSED', out, err[:400])
            continue
        if not chk:
            for m in re.finditer(r'^[^\s:]+:(\d+):\d+: warning: (.*?)(?: \[(-W[^\]]+)\])?$', err, re.M):
                warns.append((base, m[1], m[3] or '', m[2].replace('\t', ' ')))
            cmds[x['prefix'], tool, level] = {'directory': '.', 'file': steps[0][-3], 'arguments': steps[0], 'output': out}
        elif (x['prefix'], tool, level) in cmds:
            cmds[x['prefix'], tool, level].update(checked=steps, checked_output=out)
        syms = {s[0]: s for s in core.symbols(f'{a.out}/{out}') if s[1] == 2 and s[3] and s[5]}
        known = {q['name']: q for q in x['funcs']}
        main_run = int(f'{tool}.{level}' in x['core'])
        for n in sorted(syms, key=lambda n: (syms[n][3], syms[n][4])):
            q = known.get(n)
            flag = ('chk+c++' if d['cxx'] else 'chk') if chk else ''
            if q:
                funcs.append(core.sig(q, base))
            twin = q['twin'] if q else 'bad' if '_bad' in n else 'ok'
            rows.append([base, 'checked' if chk else 'plain', n, x['family'], x['nr'], twin, q['role'] if q else 'clone', x['kind'] if twin == 'bad' else '', x['group'], x['kind'], tool, level, flag, main_run, x['trigger'], f'src/{x["prefix"]}.c', q['line'] if q else 0])
    head = 'object build function family inst twin role mistake group kind compiler level flag core trigger src line'.split()
    with open(a.out + '/manifest.tsv', 'w') as f:
        f.write('\t'.join(head) + '\n' + ''.join('\t'.join(map(str, r)) + '\n' for r in rows))
    with open(a.out + '/functions.json', 'w') as f:
        f.write('{"functions": [\n' + ',\n'.join(core.dump(q) for q in funcs) + '\n]}\n')
    with open(a.out + '/warnings.tsv', 'w') as f:
        f.write('object\tline\tflag\ttext\n' + ''.join('\t'.join(w) + '\n' for w in warns))
    json.dump(list(cmds.values()), open(a.out + '/compile_commands.json', 'w'), indent=0)
    view = a.out + '/core'
    os.makedirs(view, exist_ok=True)
    for d in ('obj', 'src'):
        if not os.path.islink(f'{view}/{d}'):
            os.symlink('../' + d, f'{view}/{d}')
    keep = [r for r in rows if r[13]]
    part = {r[0] for r in keep}
    with open(view + '/manifest.tsv', 'w') as f:
        f.write('\t'.join(head) + '\n' + ''.join('\t'.join(map(str, r)) + '\n' for r in keep))
    with open(view + '/functions.json', 'w') as f:
        f.write('{"functions": [\n' + ',\n'.join(core.dump(q) for q in funcs if q['object'] in part) + '\n]}\n')
    if not os.path.islink(view + '/externs.json'):
        os.symlink('../externs.json', view + '/externs.json')
    for d in (a.out, view):
        with open(d + '/VERSION', 'w') as f:
            f.write(f'{core.VERSION}\n')
    json.dump({t: b['version'] for t, b in built.items()}, open(a.out + '/compilers.json', 'w'))
    print(len(done) - bad, 'objects,', len(rows), 'functions,', sum(r[13] for r in rows), 'in the main run,', len(warns), 'warnings,', bad, 'refused')


main()
