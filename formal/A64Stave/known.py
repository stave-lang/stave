import re

import formats, given, objects

WIDE = {1: 'w', 2: 'w', 4: 'w', 8: 'x'}
ATOMIC = re.compile(r'__aarch64_(cas|swp|ldadd|ldclr|ldeor|ldset)([1248])_(relax|acq|rel|acq_rel|sync)')
PRINTS = {'snprintf': 3}
files = given.Given()


def load(paths):
    files.read(paths or [])
    objects.LIFT.Lent.said = list(files.holds.items())


def printer(name, seen, first, back):
    more = formats.spans(seen, first)
    apart = ','.join(f'0-{i + 1}' for i in range(1 + len(more)))
    return ';'.join([f'{name}|a=xxx{seen[0].words}', f'w0:a1:f{formats.fill(seen, first, "a1")}', 'r2:t2:z', *more, f'apart={apart}', *back, 'tidy'])


def printers(name, words, call, jumps):
    c = files.names.get(name)
    at, first = c.slots if c else (PRINTS[name] - 1, PRINTS[name])
    sites = {i: formats.asked(l, first) for i, l in formats.texts(words, call, at, jumps).items()}
    if None in sites.values():
        return {}
    if c:
        return {i: f'{given.MARK}{name}|' + c.form.format(l[0].words, ''.join(f';{s}' for s in formats.spans(l, first))) for i, l in sites.items()}
    back = formats.answer(sites.values(), first) if sites and formats.alone(words, call, jumps) else []
    return {i: printer(name, l, first, back) for i, l in sites.items()}


def said(name):
    m = ATOMIC.fullmatch(name)
    if m:
        v, n = WIDE[int(m[2])], m[2]
        return f'{name}|a={v}{v}x;w2:{n};tidy' if m[1] == 'cas' else f'{name}|a={v}x;w1:{n};tidy'
    c = files.names.get(name)
    return f'{given.MARK}{name}|{c.form}' if c and c.slots is None else name


def told(calls, words, jumps):
    out, more, words = [], [], list(words)
    for k, (name, own) in enumerate(calls):
        sites = printers(name, words, k, jumps) if not own and (name in PRINTS or name in files.names and files.names[name].slots) else {}
        specs = sorted(set(sites.values())) or [name if own else said(name)]
        out.append(specs[0])
        for spec in specs[1:]:
            for i in (i for i, s in sites.items() if s == spec):
                words[i] = words[i].replace(str(k), str(len(calls) + len(more)))
            more.append(spec)
    return out + more, words


def pointers(args):
    return [f'&a{i}|{t}' for i, t in ((i, files.pointer(a)) for i, a in enumerate(args)) if t]
