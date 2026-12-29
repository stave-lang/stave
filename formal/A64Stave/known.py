import re

import given, objects

WIDE = {1: 'w', 2: 'w', 4: 'w', 8: 'x'}
ATOMIC = re.compile(r'__aarch64_(cas|swp|ldadd|ldclr|ldeor|ldset)([1248])_(relax|acq|rel|acq_rel|sync)')
SLOT = re.compile(r'%[-+ #0]*(\*|\d+)?(\.(\*|\d+))?(hh|h|ll|l|z|j|t)?([a-zA-Z%])')
FORMATS = {'snprintf': (2, 'a=xxx{};w0:a1:f0;r2:t2:z{};apart=0-1;tidy')}
files = given.Given()


def load(paths):
    files.read(paths or [])
    objects.LIFT.Lent.said = list(files.holds.items())


def texts(words):
    blobs = [bytes.fromhex(w[1:]) for w in words if w.startswith('*')]
    for w in words:
        if w.startswith('@') and ':' in w:
            _, b, off = (int(x) for x in w[1:].split(':'))
            if b < len(blobs) and 0 in blobs[b][off:]:
                yield blobs[b][off:].split(b'\0')[0].decode('latin-1')


def pointed(text, first):
    out, at = [], first
    for m in SLOT.finditer(text):
        kind = m[5]
        if kind == '%':
            continue
        if '*' in (m[1], m[3]) or kind not in 'diuoxXcspfFeEgGaA':
            return None
        if kind in 'fFeEgGaA':
            continue
        if kind == 's':
            out.append(at)
        at += 1
    return tuple(out) if at <= 8 else None


def filled(name, k, spec, words):
    seen = list(texts(words))
    found = {pointed(t, k + 1) for t in seen if '%' in t} or {()}
    if not seen or None in found or len(found) > 1:
        return ''
    at, = found
    last = max(at, default=k)
    return f'{name}|' + spec.format('x' * (last - k), ''.join(f';r{i}:t{i}:z' for i in at))


def said(name, words):
    if name in FORMATS:
        return filled(name, *FORMATS[name], words) or name
    m = ATOMIC.fullmatch(name)
    if m:
        v, n = WIDE[int(m[2])], m[2]
        return f'{name}|a={v}{v}x;w2:{n};tidy' if m[1] == 'cas' else f'{name}|a={v}x;w1:{n};tidy'
    c = files.names.get(name)
    if c is None:
        return name
    if c.slots is None:
        return f'{given.MARK}{name}|{c.form}'
    return filled(given.MARK + name, c.slots[1] - 1, c.form, words) or name


def pointers(args):
    return [f'&a{i}|{t}' for i, t in ((i, files.pointer(a)) for i, a in enumerate(args)) if t]
