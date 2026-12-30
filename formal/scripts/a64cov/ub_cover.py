import argparse
import csv
import json
import os
import re
import subprocess
import sys

sys.dont_write_bytecode = True
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ub_core as core


def drop(folder, top):
    for d, dirs, l in os.walk(folder):
        for f in l:
            if f.endswith('.tsv'):
                os.remove(os.path.join(d, f))
        if top:
            dirs.clear()


def main():
    p = argparse.ArgumentParser(description='Runs the bug search, the checks of group B and the checks of the checked build on the main run of the part ub and prints the table by kind. The rows of an earlier run are removed first. A program that is missing or stops is named, its rows are left out, and the exit code is 1; it is 1 too when a wrong function was proved safe or a right one got an input.')
    p.add_argument('corpus')
    p.add_argument('--out', required=True)
    p.add_argument('--formal', default=os.path.abspath(os.path.join(here, '..', '..')))
    p.add_argument('--silent', help='formal folder with A64Stave/silent.py, default --formal')
    p.add_argument('--checked', help='formal folder with A64Stave/checked.py, default --formal')
    p.add_argument('--cover', default=os.path.join(here, 'cover.py'))
    p.add_argument('--view', help='folder with manifest.tsv, functions.json and obj, default: CORPUS, of it the main run and the checked O0 objects of the kinds that only a checked build shows')
    p.add_argument('--given', nargs='+', default=[], metavar='FILE', help='contracts of foreign functions for chain.py --given')
    p.add_argument('--only', default='', help='regular expression for the names of the objects')
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--no-lean', action='store_true')
    p.add_argument('--table-only', action='store_true')
    a = p.parse_args()
    a.corpus, a.out = os.path.abspath(a.corpus), os.path.abspath(a.out)
    view = os.path.abspath(a.view) if a.view else a.corpus
    os.makedirs(a.out, exist_ok=True)
    with open(view + '/manifest.tsv') as f:
        head, *lines = f.read().splitlines()
    lines = [l for l in lines if re.search(a.only, l.split('\t')[0])]
    if not a.view:
        main = [core.counts(m) or core.beside(m) for m in csv.DictReader([head, *lines], delimiter='\t', quoting=csv.QUOTE_NONE)]
        lines = [l for l, x in zip(lines, main) if x]
    objs = sorted({m['object'] for m in csv.DictReader([head, *lines], delimiter='\t', quoting=csv.QUOTE_NONE) if m['build'] == 'checked'})
    view, full = a.out + '/view', view
    if not a.table_only:
        os.makedirs(view + '/obj', exist_ok=True)
        for f in os.listdir(view + '/obj'):
            os.unlink(f'{view}/obj/{f}')
        for o in {l.split('\t')[0] for l in lines}:
            os.symlink(f'{a.corpus}/obj/{o}', f'{view}/obj/{o}')
        with open(view + '/manifest.tsv', 'w') as f:
            f.write('\n'.join([head, *lines]) + '\n')
        for n in ('functions.json', 'externs.json', 'VERSION', 'src'):
            for d in (full, a.corpus):
                if os.path.exists(f'{d}/{n}') and not os.path.lexists(f'{view}/{n}'):
                    os.symlink(f'{d}/{n}', f'{view}/{n}')
    quick = ['--no-lean'] if a.no_lean else []
    silent, checked = ((x or a.formal) + '/A64Stave/' + n for x, n in ((a.silent, 'silent.py'), (a.checked, 'checked.py')))
    given = ['--given', *map(os.path.abspath, a.given)] if a.given else []
    takes = False
    if os.path.exists(silent):
        with open(silent) as f:
            takes = "'--given'" in f.read()
    steps = [('chain', a.cover, [view, '--truth', a.corpus, '--part', 'ub', '--formal', os.path.abspath(a.formal), '--out', a.out + '/chain', '--jobs', str(a.jobs), *quick, *given], 'cover.tsv'),
             ('silent', silent, [view, '--out', a.out + '/silent', '--jobs', str(a.jobs), *quick, *(given if takes else [])], 'rows.tsv'),
             ('checked', checked, ['--objects', *(f'{a.corpus}/obj/{o}' for o in objs), '--sigs', a.corpus + '/functions.json', '--out', a.out + '/checked', '--jobs', str(a.jobs), *quick], 'checked.tsv')]
    state, lacks = a.out + '/run.json', []
    if a.table_only:
        if os.path.exists(state):
            with open(state) as f:
                lacks = json.load(f)['lacks']
        else:
            lacks = ['no whole run stands in this folder']
        steps = []
    else:
        base = os.path.basename(a.corpus)
        part = 'sealed ' + base if os.path.basename(os.path.dirname(a.corpus)) == 'sealed' else base
        lacks = [f'--only {a.only}'] * bool(a.only) + ['--no-lean'] * a.no_lean + [f'--view {a.view}'] * bool(a.view)
        for n in ('ub.tsv', 'table.md', 'run.json'):
            if os.path.exists(f'{a.out}/{n}'):
                os.remove(f'{a.out}/{n}')
        for name, *_ in steps:
            drop(f'{a.out}/{name}', name == 'chain')
        if given and not takes:
            print('silent: takes no --given, its rows keep callee:F for foreign functions')
    for name, script, args, made in steps:
        if name == 'checked' and not objs:
            print('checked: no object was built with checks')
            continue
        if not os.path.exists(script):
            print(f'{name}: {script} is missing, its rows are left out')
            lacks.append(f'step {name} is missing')
            continue
        r = subprocess.run([sys.executable, script, *args], capture_output=True, text=True)
        with open(f'{a.out}/{name}.log', 'w') as f:
            f.write(r.stdout + r.stderr)
        print(f'{name}: exit {r.returncode},', (r.stdout.strip().splitlines() or r.stderr.strip().splitlines() or [''])[-1][:200], flush=True)
        if r.returncode not in ((0, 1) if name == 'chain' else (0,)) or not os.path.exists(f'{a.out}/{name}/{made}'):
            lacks.append(f'step {name} stopped')
            drop(f'{a.out}/{name}', name == 'chain')
    if not a.table_only:
        with open(state, 'w') as f:
            json.dump(dict(part=part, lacks=lacks), f)
    find = [(o, [os.path.join(d, f) for d, _, l in os.walk(a.out + '/' + n) for f in l if f.endswith(e)]) for o, n, e in (('--rows', 'silent', ('rows.tsv',)), ('--checked', 'checked', ('.checked.tsv', 'checked.tsv')))]
    cmd = [sys.executable, here + '/ub_table.py', '--corpus', a.corpus, '--manifest', view + '/manifest.tsv', '--out', a.out + '/ub.tsv'] + (['--run', a.out + '/chain'] if os.path.exists(a.out + '/chain/cover.tsv') else [])
    for o, l in find:
        cmd += [o, *l] if l else []
    r = subprocess.run(cmd, capture_output=True, text=True)
    broken = [x for x in lacks if x.startswith(('step ', 'no whole run'))]
    said = ''.join(f'NOT WHOLE: {x}\n' for x in lacks) + r.stdout
    with open(a.out + '/table.md', 'w') as f:
        f.write(said)
    print(said + r.stderr)
    sys.exit(1 if broken or r.returncode or 'FALSE_PROOF ' in r.stdout or 'FALSE_ALARM ' in r.stdout else 0)


main()
