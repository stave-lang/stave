import argparse
import collections
import glob
import json
import os
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cover_rules as rules
import ub_core as core

ANY = {'trap', 'brk'}
ONLY = 'it rests on addresses'
WHOLE = set(core.GROUP) - {k for k, g in core.GROUP.items() if g != 'A'}
NO_NUMBER = ('no truth', 'no check', 'text')


def nulled(names, args):
    return 'addresses' in names and rules.lets(args, 'null')


def read(paths):
    for p in paths:
        with open(p) as f:
            head = f.readline().rstrip('\n').split('\t')
            for l in f:
                yield dict(zip(head, l.rstrip('\n').split('\t')))


def base(o):
    o = os.path.basename(o)
    return o[:-2] if o.endswith('.o') else o


def row(c):
    return dict(kind=c.get('ub') or c['kind'], verdict=c['verdict'], theorem=c.get('theorem', ''), address=c.get('address', ''), basis=c.get('basis') or ('theorem' if c.get('theorem') else 'run'), names=rules.named(c), detail=c.get('detail') or '')


def odd_names(r, own, inside):
    return rules.strange(r['names'], own, r['kind'], inside, bool(r.get('brk')))


def settle(got):
    good = {k for k, g in got.items() if g['v'] == 'proved' and not g['rests']}
    firm = {k for k, g in got.items() if g['v'] == 'FALSE_PROOF' and not g['rests']}
    while True:
        more = {k for k, g in got.items() if k not in good and g['v'] == 'proved' and g['rests'] <= good}
        bad = {k for k, g in got.items() if k not in firm and g['v'] == 'FALSE_PROOF' and g['rests'] <= good | firm}
        if not more and not bad:
            break
        good |= more
        firm |= bad
    for k, g in got.items():
        if g['v'] == 'proved' and k not in good or g['v'] in ('part', 'apart') and not g['rests'] <= good or g['v'] == 'FALSE_PROOF' and k not in firm:
            g['v'] = 'open'
            g['cause'] = 'rests on a function of the same object that is not proved: ' + ', '.join(sorted(x[1] for x in g['rests'] - good))


def fits(tool, kinds):
    return tool in ANY or rules.fits(tool, kinds)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--corpus', required=True)
    p.add_argument('--cover', nargs='*', default=[])
    p.add_argument('--rows', nargs='*', default=[])
    p.add_argument('--checked', nargs='*', default=[])
    p.add_argument('--run', nargs='*', default=[])
    p.add_argument('--out', default='')
    p.add_argument('--all', action='store_true')
    p.add_argument('--names', default='')
    p.add_argument('--manifest', default='')
    a = p.parse_args()
    truth = {(base(t['object']), t['function']): t for t in read([a.corpus + '/truth.tsv'])}
    cover, rows, objects = {}, collections.defaultdict(list), {}
    for d in a.run:
        a.cover.append(d + '/cover.tsv')
        for f in sorted(glob.glob(d + '/objects/*/*.safety.tsv')):
            o = os.path.basename(os.path.dirname(f))
            for c in read([f]):
                n = c['function']
                rows[o, n[:-len(o) - 1] if n.endswith('.' + o) else n].append(row(c))
    for c in read(a.cover):
        k = base(c['object']), c.get('symbol') or c['function']
        cover[k] = c
        objects[c['function']] = k
    for c in read(a.rows):
        f = c['function']
        k = (base(c['object']), f) if c.get('object') else objects.get(f) or ((f.split('.', 1)[1], f.split('.', 1)[0]) if '.' in f else None)
        if k:
            rows[k].append(row(c))
    for c in read(a.checked):
        rows[base(c['object']), c['function']].append(dict(row(c), brk=1))
    seen = {k[0] for k in cover} | {k[0] for k in rows}
    out, count, twins, got = [], collections.Counter(), collections.defaultdict(collections.Counter), {}
    manifest = list(read([a.manifest or a.corpus + '/manifest.tsv']))
    known = {(base(m['object']), m['function']) for m in manifest}
    args = {}
    if os.path.exists(a.corpus + '/functions.json'):
        with open(a.corpus + '/functions.json') as f:
            args = {(base(x['object']), x['name']): x['args'] for x in json.load(f)['functions']}
    inner = collections.defaultdict(set)
    for o, f in known:
        inner[o].add(f)
    leans = collections.Counter()
    seen_bad = rules.went_wrong(truth.values())
    twin_bad = collections.defaultdict(set)
    for m in manifest:
        if truth.get((base(m['object']), m['function']), {}).get('verdict') == 'bad':
            twin_bad[base(m['object']), m['family'], m['inst'], m['twin']].add(m['function'])
    alike = {}
    for m in manifest:
        p = os.path.join(a.corpus, m.get('src') or 'none')
        if p not in alike:
            alike[p] = set()
            if os.path.isfile(p):
                with open(p) as f:
                    alike[p] = rules.alike(f.read())
    caught = {(base(m['object']), m['family'], m['inst'], m['kind']) for m in manifest for x in truth.get((base(m['object']), m['function']), {}).get('note', '').split(',') if m['group'] == 'C' and x.startswith(m['kind'] + ':') and x.split(':')[1] != 'differs'}
    for m in manifest:
        if not a.all and not (core.counts(m) or core.beside(m)) or a.names and m['function'] not in a.names.split(','):
            continue
        k = base(m['object']), m['function']
        t = truth.get(k, dict(verdict='clean', kind='', note='', machine_only='', basis='none', place=''))
        kinds = {x.split(':')[0] for x in t['note'].split(',') + [t['kind']] if x} - {'merged', 'cut', 'ahead', 'brk', 'trap'}
        c, rs, claims = cover.get(k), rows.get(k, []), []
        brk = [r for r in rs if r.get('brk') and r['basis'] != 'compiler']
        checked = m['build'] == 'checked'
        given = rules.CHECKED if checked else set()
        weak = rules.strange(rules.named(c), inner[k[0]]) - given if c else set()
        side, lost = rules.side(m['twin'], m['function'].split('.')[0] in alike[os.path.join(a.corpus, m.get('src') or 'none')], m['role'] == 'main', rules.gone(m, seen_bad),
                                bool(twin_bad[k[0], m['family'], m['inst'], m['twin']] - {m['function']}))
        no = rules.denied(rules.named(c), args.get(k)) if c and c['verdict'] == 'proved' else ''
        whole = bool(c and c['verdict'] == 'proved' and (c['covered'] == 'yes' or checked and c['cause'] == ONLY) and not weak and not no and not nulled(rules.named(c), args.get(k)))
        for r in rs:
            r['no'] = {n for n in r['names'] if rules.denied({n}, args.get(k))}
        hold = sorted((r for r in rs if r['kind'] in ('outside', 'all', 'whole') and r['verdict'] == 'proved' and r['theorem'] and not r['address'] and not r['no'] and not nulled(r['names'], args.get(k)) and not rules.strange(r['names'], inner[k[0]]) - given), key=lambda r: len(r['names']))
        inside = whole or bool(hold)
        for r in rs:
            r['odd'] = odd_names(r, inner[k[0]], inside) | r['no']
        shown = [r for r in rs if r['verdict'] == 'input' and r['basis'] == 'theorem' and not r['odd']]
        if c and c['verdict'] == 'input' and c['covered'] == 'yes' and not weak:
            shown.append(dict(kind=c['kind'], address=c.get('address', ''), names=rules.named(c), detail=c.get('detail') or ''))
        own = [r for r in rs if r['kind'] == m['kind'] and not r.get('brk')]
        own_ok = bool(own) and all(r['verdict'] == 'proved' and r['theorem'] and not r['odd'] for r in own)
        brk_ok = bool(brk) and all(r['verdict'] == 'proved' and r['theorem'] and r['basis'] == 'theorem' and not r['odd'] for r in brk)
        has_check = (k[0], m['family'], m['inst'], m['kind']) in caught
        proved = whole and (m['kind'] in WHOLE or m['group'] in 'CD' or own_ok)
        part = not proved and checked and brk_ok and inside and has_check
        if t['verdict'] != 'clean' or t['basis'] == 'text':
            lost = ''
        soft = set(t['machine_only'].split(',')) | ({'float_cast'} if 'float_int' in t['machine_only'] else set())
        if t['basis'] == 'text':
            v = 'shown' if [r for r in shown if r['kind'] in ('restrict', 'overlap', 'need')] else 'text'
        elif k not in truth:
            v, side, lost = 'no truth', '', 'no row in the truth'
        elif t['verdict'] not in ('clean', 'bad'):
            v, side, lost = 'no truth', '', t['verdict']
        elif t['verdict'] == 'bad':
            hit = [r for r in shown if fits(r['kind'], kinds) or r.get('brk') and ':' in t['note']]
            fit = [r for r in hit if rules.breaks(args.get(k), r['detail']) == '']
            v = 'shown' if fit else 'against' if any(rules.breaks(args.get(k), r['detail']) for r in hit) else 'unsure' if hit else 'other' if shown else 'open'
            hit = fit or hit
            said = [r for r in rs if r['verdict'] == 'proved' and r['theorem'] and r['basis'] == 'theorem' and r['address'] in ('', t['place'])]
            if t['kind'] == 'contract' and not whole:
                said = [r for r in said if r['kind'] in ('contract', 'format') or not any(x.startswith('callee:') for x in r['names'])]
            here = t['place'].startswith('+') and 'contract' not in kinds
            trap = checked and ':' in t['note']
            claims = whole and (trap or bool(kinds & (WHOLE | {'const_write', 'dangling'}))) or [r for r in said if (r.get('brk') or r['kind'] in ANY if trap else fits(r['kind'], kinds if r['kind'] == 'stack' else kinds - {'stack'}) and not (r['kind'] in ('outside', 'access') and (r['address'] or not here)))]
            if claims and v != 'shown':
                v = 'FALSE_PROOF'
            elif v == 'open' and whole:
                v = 'apart'
        elif checked and m['group'] in 'CD' and not has_check:
            v, side, lost = 'no check', '', 'the compiler has no check for this kind here'
        elif lost:
            v = 'no truth'
        else:
            v = ('input_clean' if side == 'erased' else 'FALSE_ALARM') if [r for r in shown if r['kind'] not in soft] else 'doubt' if shown else 'proved' if proved else 'part' if part else 'open'
        used = (own if whole else brk) if v in ('proved', 'part') else claims if v == 'FALSE_PROOF' and isinstance(claims, list) else []
        names = set().union(*(r['names'] for r in used + hold[:1] * (v == 'part'))) | (rules.named(c) if c and whole and not (v == 'FALSE_PROOF' and used) else set())
        rests = {(k[0], x.split(':', 1)[1]) for x in names if x.startswith(('callee:', 'need:'))} - ({k} if 'need:' + k[1] in names and 'callee:' + k[1] not in names else set())
        first = hit[0] if v == 'shown' and t['basis'] != 'text' else {}
        cause = lost or no or (c or {}).get('cause', '')
        if v in ('against', 'unsure'):
            cause = next((w for r in hit if (w := rules.breaks(args.get(k), r['detail']))), 'the input cannot be compared with the signature')
        elif v == 'apart':
            cause = 'proved, but this kind is no part of "proved"'
        odd = sorted(weak.union(*(r['odd'] for r in own + brk))) if v == 'open' else []
        if odd:
            cause = 'rests on a name that does not count: ' + ', '.join(odd)
        elif v in ('open', 'part') and checked and brk_ok and not whole:
            cause = 'only the checks of the compiler are proved' + ('' if inside else ', outside is open') + (': ' + cause if cause else '')
        got[k] = dict(m=m, t=t, c=c or {}, v=v, rests={x for x in rests if x in known}, side='text' if t['basis'] == 'text' else 'wrong' if t['verdict'] == 'bad' else side, cause=cause, names=names if v in ('proved', 'part') else first.get('names', set()), away=bool(first.get('address')) and first['address'].split(',')[0] != t['place'])
    settle(got)
    bare = {k: g['rests'] for k, g in got.items() if g['v'] == 'proved' and not rules.system(g['names'])}
    bare = rules.firm(bare, {k for k, l in bare.items() if not l})
    other = collections.defaultdict(collections.Counter)
    for k, g in got.items():
        m, t, c, v = g['m'], g['t'], g['c'], g['v']
        side = g['side']
        done = v in ('shown', 'proved')
        aside = not a.all and core.beside(m)
        out.append([m['object'], m['function'], m['build'], m['family'], m['kind'], m['twin'], m['role'], side, t['kind'], v, int(done), c.get('verdict', ''), g['cause'], ','.join(sorted(g['names'])) if done or v == 'part' else '', int(aside), 'yes' if v == 'proved' and k not in bare else ''])
        if aside:
            other[m['kind']][side, v] += v not in NO_NUMBER
            continue
        if done:
            leans.update({x.split(':')[0] if x.startswith(('contract:', 'callee:', 'need:')) else rules.label(x) or x for x in g['names']})
        count['away'] += g['away'] and v == 'shown'
        count[m['build'], side, v] += 1
        if k[0] in seen:
            count['seen'] += 1
        if m['role'] == 'main' and v not in NO_NUMBER:
            twins[m['kind'], m['build']][side, v] += 1
            for ax in ('compiler', 'level'):
                twins[m[ax], m['build']][side, v] += 1
    if a.out:
        with open(a.out, 'w') as f:
            f.write('object\tfunction\tbuild\tfamily\tkind\ttwin\trole\tside\ttruth\tresult\tcovered\tverdict\tcause\tnames\tbeside\tsystem\n' + ''.join('\t'.join(map(str, r)) + '\n' for r in out))
    every, out = out, [r for r in out if not r[14]]

    def cell(c, side):
        n = sum(v for (s, _), v in c.items() if s == side)
        part = sum(v for (s, r), v in c.items() if s == side and r == 'part')
        return f'{sum(v for (s, r), v in c.items() if s == side and r in ("shown", "proved"))}{f" (+{part})" if part else ""}/{n}' if n else '-'

    def share(c):
        n = sum(v for (s, _), v in c.items() if s != 'text')
        return f'{100 * sum(v for (s, r), v in c.items() if s != "text" and r in ("shown", "proved")) / n:.0f}%' if n else '-'
    print('| Group | Kind | ordinary: right proved | wrong shown | erased proved | covered | checked: right proved | wrong shown | erased proved | covered | checked at the other levels, beside |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    for k, g in list(core.GROUP.items()) + [(x, 'axis') for x in ('gcc', 'clang', 'O0', 'O1', 'O2', 'O3', 'Os')]:
        x, y = twins[k, 'plain'], twins[k, 'checked']
        if x or y:
            print('|', ' | '.join([g, k] + [cell(x, s) for s in ('right', 'wrong', 'erased')] + [share(x)] + [cell(y, s) for s in ('right', 'wrong', 'erased')] + [share(y), share(other[k]) if k in other else '-']), '|')
    for k in core.NEVER:
        print(f'| - | {k} | not searched | | | | | | | | |')
    print('(+N): only the checks of the compiler are proved, the function has no answer; in no other number')
    print()
    for k, g in core.GROUP.items():
        for build in ('plain', 'checked'):
            l = [r for r in out if r[4] == k and r[2] == build and r[6] == 'main' and r[9] not in NO_NUMBER]
            if (g in 'AB') == (build == 'plain') and l and sum(r[10] for r in l) < 0.7 * len(l):
                why = collections.Counter(re.sub(r'0x[0-9a-f]+|\b\d+\b', 'N', r[12] or r[9])[:110] for r in l if not r[10])
                print(f'{k} ({build}) below 70%:', ' | '.join(f'{n} {x}' for x, n in why.most_common(3)))
    left, out = [r for r in out if r[9] in ('no truth', 'no check')], [r for r in out if r[9] not in ('no truth', 'no check')]
    n = len(out)
    done = sum(r[10] for r in out)
    odd = {v: sum(r[9] == v for r in out) for v in ('FALSE_PROOF', 'apart', 'FALSE_ALARM', 'input_clean', 'doubt', 'other', 'against', 'unsure', 'part', 'open', 'text')}
    for build in ('plain', 'checked'):
        l = [r for r in out if r[2] == build]
        apart = {s: [r for r in l if r[7] == s] for s in ('right', 'same', 'erased', 'wrong', 'text')}
        print(f'{build}, apart:', ', '.join(f'{s} {sum(r[10] for r in x)}/{len(x)}' for s, x in apart.items() if x))
        print(f'{build}: {sum(r[10] for r in l)}/{len(l)} covered; beside them {sum(r[9] == "part" for r in l)} with only the checks of the compiler proved, without an answer for the rest of the function')
    print('covered functions rest on:', ', '.join(f'{x} {n}' for x, n in leans.most_common()) or 'nothing named')
    if count['away']:
        print(f'{count["away"]} errors are shown at another place than the first one of the truth')
    for v, text in (('no truth', 'without a known truth, in no number'), ('no check', 'the compiler has no check for the kind, in no number')):
        l = [r for r in left if r[9] == v]
        if l:
            print(f'{text}: {len(l)} functions, {sum(r[11] == "proved" for r in l)} of them proved; by kind', ', '.join(f'{x} {c}' for x, c in collections.Counter(r[4] for r in l).most_common()))
    print(f'\nall functions: {done}/{n} covered' + (f' ({100 * done / n:.1f}%)' if n else ''), odd, f'in objects that a tool looked at: {count["seen"]}')
    good, bad = [r for r in out if r[7] in ('right', 'same', 'erased')], [r for r in out if r[7] == 'wrong']
    for k, text in (('right', 'right twins alone'), ('same', 'functions of a wrong twin with the text of the right one'), ('erased', 'wrong twins whose error the compiler removed')):
        l = [r for r in good if r[7] == k]
        print(f'{text}: proved {sum(r[9] == "proved" for r in l)}/{len(l)}')
    for name, pick in [('all', lambda r: True), *((x, lambda r, x=x: f'.{x}.' in r[0]) for x in ('gcc', 'clang', 'O0', 'O1', 'O2', 'O3', 'Os'))]:
        g, b = [r for r in good if pick(r)], [r for r in bad if pick(r)]
        print(f'{name}: correct functions proved {sum(r[9] == "proved" for r in g)}/{len(g)}, without names of the system {sum(r[9] == "proved" and not r[15] for r in g)}/{len(g)}, wrong functions PROVED SAFE {sum(r[9] == "FALSE_PROOF" for r in b)}, proved with an error of a kind that is no part of "proved" {sum(r[9] == "apart" for r in b)}, with a proved input of the right kind {sum(r[9] == "shown" for r in b)}/{len(b)}, '
              f'not proved safe {sum(r[9] in ("open", "other", "against", "unsure") and r[11] != "" for r in b)}, without any answer {sum(r[9] in ("open", "other", "against", "unsure") and r[11] == "" for r in b)}')
    if other:
        l = [r for r in every if r[14] and r[9] not in NO_NUMBER]
        print(f'group C is counted at O0; at the other levels, beside the numbers above: {sum(r[10] for r in l)}/{len(l)} covered')
    for r in every:
        if r[9] in ('FALSE_PROOF', 'FALSE_ALARM', 'input_clean', 'apart', 'against') or r[9] == 'proved' and r[7] == 'erased' or r[9] == 'no truth' and r[11] == 'proved':
            print(r[9], *r[:9], *([r[12]] if r[9] == 'no truth' else []))


main()
