import glob, os, sys

folder, level = sys.argv[1:3]
rows = {}
seen = set()
for path in glob.glob(os.path.join(folder, '**', '*.safety.tsv'), recursive=True):
    for line in open(path):
        t = line.rstrip('\n').split('\t')
        seen.add(t[0])
        if len(t) > 3 and t[0] != 'function' and t[2] != 'model':
            rows.setdefault(t[0], []).append(t)
good = wrong = 0
for name in sorted(rows):
    kinds = {t[2]: t[3] for t in rows[name]}
    text = ' '.join(f'{k}={v}' for k, v in kinds.items())
    done = 'input' in kinds.values() if name.endswith('_bad') else kinds.get('outside') == kinds.get('whole') == 'proved'
    wrong += name.endswith('_ok') and 'input' in kinds.values() or name.endswith('_bad') and set(kinds.values()) == {'proved'}
    good += done
    print(f'O{level} {"+" if done else "-"} {name}: {text}' + ('' if done else ' | ' + ' | '.join(f'{t[1]} {t[-1][:160]}' for t in rows[name] if t[3] != 'proved')))
for name in sorted(seen - set(rows) - {'function'}):
    print(f'O{level} - {name}: no row')
print(f'O{level}: {good} of {len(seen - {"function"})} settled, {wrong} wrong')
