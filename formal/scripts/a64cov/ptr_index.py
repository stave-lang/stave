import json, os, sys


def main(d):
    with open(os.path.join(d, 'meta.json')) as f:
        funs = {f['name']: f for m in json.load(f).values() for f in m['funs']}
    with open(os.path.join(d, 'manifest.tsv')) as f:
        head, *rows = [l.rstrip('\n').split('\t') for l in f]
    head = [h for h in head if h not in ('where', 'touch', 'calls', 'root')]
    at = head.index('function')
    there = {(r[0], r[at]) for r in rows}
    with open(os.path.join(d, 'manifest.tsv'), 'w') as f:
        f.write('\t'.join([*head, 'where', 'touch', 'calls', 'root']) + '\n')
        for r in rows:
            x = funs.get(r[at]) or funs[r[at].split('.')[0]]
            calls = [c for c in x['calls'] if (r[0], c) in there]
            f.write('\t'.join([*r[:len(head)], x['where'], x['touch'], ','.join(calls), str(int(x['root'] and r[at] in funs))]) + '\n')
    with open(os.path.join(d, 'functions.json')) as f:
        l = json.load(f)['functions']
    for x in l:
        x['root'] = funs[x['name']]['root']
    for name, keep in (('functions.json', l), ('roots.json', [x for x in l if x['root']])):
        with open(os.path.join(d, name), 'w') as f:
            f.write('{"functions": [\n' + ',\n'.join(json.dumps(x) for x in keep) + '\n]}\n')
    print(f'{len(l)} functions, {sum(x["root"] for x in l)} roots, {sum(r[5] == "clone" for r in rows)} clones')


main(sys.argv[1])
