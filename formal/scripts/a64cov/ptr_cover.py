import collections, csv, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cover

ABOUT = '''cover.py for the corpus part ptr, same arguments (--truth is needed: the folder of ptr_truth.py). One result is added, because a function is judged with its callers:
"proved, error of the caller": a clone without a signature that goes wrong only when one caller gives it wrong arguments; in no numerator, listed by name. A clone that holds the planted mistake itself does not get this result.
A function that is proved and whose run goes wrong inside a function that it calls is proved safe although it is not: its row had to rest on that callee.
The table by place of the mistake follows at the end of table.txt.'''
plain = cover.judge


def judge(x, m, t):
    said = plain(x, m, t)
    who = (t or {}).get('owner') or ''
    if said == 'proved absent' and who.startswith('caller:') and m.get('touch') != 'own':
        return 'proved, error of the caller'
    return said


def places(out, corpus, truth):
    man = {(m['object'], m['function']): m for m in cover.read(os.path.join(corpus, 'manifest.tsv'))}
    own = {(t['object'], t['function']): t for t in cover.read(os.path.join(truth, 'truth.tsv'))}
    groups = collections.defaultdict(list)
    for r in cover.read(os.path.join(out, 'cover.tsv')):
        k = r['object'], r['function']
        m, t = man[k], own.get(k, {})
        who = (t.get('owner') or 'no error').split(':')[0]
        groups['root' if m['root'] == '1' else 'called', 'right' if not m['touch'] else f'mistake in the {m["where"]}, {"here" if m["touch"] == "own" else "below"}', who].append(r)
    text = ['', 'by place of the mistake (role; planted; owner of the error in the binary)']
    for k, l in sorted(groups.items()):
        yes, c = sum(r['counted'] == 'yes' for r in l), collections.Counter(r['result'] for r in l)
        text.append(f'  {"; ".join(k):<58} {yes} of {len(l)} ({100 * yes / len(l):.1f} %)  ' + ', '.join(f'{a} {b}' for a, b in c.most_common()))
    with open(os.path.join(out, 'table.txt'), 'a') as f:
        f.write('\n'.join(text) + '\n')
    print('\n'.join(text))


def main():
    if '--help' in sys.argv or '-h' in sys.argv:
        print(ABOUT + '\n')
    given = dict(zip(sys.argv, sys.argv[1:]))
    cover.judge = judge
    code = 0
    try:
        cover.main()
    except SystemExit as e:
        code = e.code
        if code not in (0, 1):
            raise
    places(given['--out'], sys.argv[1], given['--truth'])
    raise SystemExit(code)


if __name__ == '__main__':
    main()
