import collections, json, os, re, subprocess, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import shapes

corpus = sys.argv[1]
know = {(f['object'], f['name']): f for f in json.load(open(os.path.join(corpus, 'functions.json')))['functions']}
rows = [l.split('\t') for l in open(os.path.join(corpus, 'manifest.tsv')).read().splitlines()[1:]]
by = collections.defaultdict(list)
for r in rows:
    f = know.get((r[0], r[1])) or know.get((r[0].rsplit('.', 1)[0], r[1]))
    a = f and f.get('args')
    if a and any(isinstance(t, dict) for t in a):
        by[r[0]].append((r[1], a, r[4]))
who, heap, groups = collections.Counter(), collections.Counter(), collections.Counter()
for o, fs in by.items():
    text = subprocess.run(['aarch64-linux-gnu-objdump', '-dr', '--no-show-raw-insn', os.path.join(corpus, 'obj', o)], capture_output=True, text=True).stdout
    body = {}
    for part in re.split(r'\n(?=[0-9a-f]+ <)', text):
        m = re.match(r'[0-9a-f]+ <([^>+]+)>:', part)
        if m:
            body[m[1]] = part
    for name, a, twin in fs:
        b = body.get(name, '')
        c = {re.split(r'[-+]0x', x)[0] for x in re.findall(r'R_AARCH64_(?:CALL26|JUMP26)\s+(\S+)', b)}
        c |= {'self' if x == name else 'own' for x in re.findall(r'\bbl\s+[0-9a-f]+ <([^>+]+)', b) if '.text' not in x}
        if 'blr' in b:
            c.add('blr')
        kind = 'shape' if shapes.new(a) else 'plain'
        vec = bool(re.search(r'\b[qvds]\d+\b', b))
        groups[kind, 'vec' if vec else 'int', 'calls' if c else 'leaf'] += 1
        if kind == 'shape':
            for x in c:
                who[x] += 1
            if '"heap"' in json.dumps(a):
                heap[tuple(sorted(c))] += 1
print(sorted(groups.items(), key=lambda x: -x[1]))
print('callees of shape functions', who.most_common(40))
print('with heap', heap.most_common(20))
