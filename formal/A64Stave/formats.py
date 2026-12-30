import re

from border import goes, writes

SPEC = re.compile(r'%([-+ #0]*)(\*|\d+)?(?:\.(\*|\d*))?(hh|h|ll|l|j|z|t|L)?([A-Za-z%])')
CODE = re.compile(r'[0-9a-f]+|[%!].*|@\d+')
BITS = {'hh': 8, 'h': 16, None: 32, 'l': 64, 'll': 64, 'j': 64, 'z': 64, 't': 64}
REGISTERS, WIDEST, CHOICES, INT, OPEN = 8, 4095, 8, (1 << 31) - 1, 1 << 16


class Text:
    def __init__(self):
        self.words, self.floats, self.texts, self.least, self.most, self.sure = '', 0, [], 0, 0, True

    def add(self, least, most):
        self.least, self.most = self.least + least, None if None in (most, self.most) else self.most + most


def digits(conv, bits):
    return len(str(1 << bits - 1)) if conv in 'di' else len(format((1 << bits) - 1, 'd' if conv == 'u' else conv))


def place(out, flags, width, exact, size, conv, whole):
    if conv == '%':
        out.add(1, 1)
        return whole == '%%'
    if exact == '*' and conv == 's':
        return False
    if '*' in (width, exact):
        out.words += 'w' * ((width == '*') + (exact == '*'))
        out.sure, width = False, None if width == '*' else width
    wide, exact = int(width or 0), None if exact in (None, '*') else int(exact or 0)
    out.sure &= max(wide, exact or 0) <= WIDEST
    if conv in 'diouxX':
        if size not in BITS or '#' in flags and conv in 'diu':
            return False
        out.words += 'w' if BITS[size] <= 32 else 'x'
        out.add(max(wide, 1 if exact is None else exact), max(wide, max(digits(conv, BITS[size]), exact or 0) + (conv in 'di' or ('#' in flags) * (1 + (conv in 'xX')))))
        return True
    if conv in 'cps':
        if size or set(flags) - {'-'} or conv != 's' and '.' in whole:
            return False
        if conv == 's':
            out.texts.append((len(out.words), exact))
        out.words += 'w' if conv == 'c' else 'x'
        out.add(max(wide, conv == 'c'), {'c': max(wide, 1), 'p': None, 's': wide + (exact or 0)}[conv])
        return True
    if conv in 'fFeEgGaA' and size in (None, 'l', 'L'):
        out.floats += 1
        out.add(max(wide, 1), None)
        return True
    return False


def read(text):
    out, at = Text(), 0
    while at < len(text):
        if text[at] != '%':
            out.sure &= ' ' <= text[at] <= '~' or text[at] in '\t\n\r'
            out.add(1, 1)
            at += 1
            continue
        m = SPEC.match(text, at)
        if not m or not place(out, *m.groups(), m[0]):
            return None
        at = m.end()
    return out if out.floats <= REGISTERS else None


def asked(texts, first):
    out = [read(t) for t in texts]
    if not out or None in out or any(first + len(t.words) > REGISTERS for t in out) or len({(t.words, *t.texts) for t in out}) > 1:
        return None
    return out


def spans(seen, first):
    return [f'r{first + i}:t{first + i}:z' if n is None else f'r{first + i}:{n}:u' for i, n in seen[0].texts]


def ends(seen, first):
    most = None if any(t.most is None for t in seen) else max(t.most for t in seen)
    long = ''.join(f'add.t{first + i}.' for i, n in seen[0].texts if n is None)
    return min(t.least for t in seen), INT if long or most is None else most, f'min.1.sub.{long}{OPEN if most is None else most}.{INT}' if long else ''


def fill(seen, first, room):
    if not all(t.sure for t in seen):
        return '0'
    least, most, over = ends(seen, first)
    out = f'min.{room}.' + (f'{1 + least}' if least == most else f'add.{1 + least}.sub.mul.ret.sub.1.min.1.sub.ret.{most}.{least}')
    return f'mul.sub.1.{over}.{out}' if over else out


def answer(sites, first):
    seen = [t for l in sites for t in l]
    if not all(t.sure for t in seen) or len({tuple(i for i, n in t.texts if n is None) for t in seen}) > 1:
        return []
    least, most, over = ends(seen, first)
    if least == most and not over:
        return [f'ret=is.w.{most}']
    return [(f'ret=between.w.{least}.' if least else 'ret=upto.w.') + (f'add.{INT}.mul.{1 + INT}.{over}' if over else f'{most}')]


def both(a, b):
    return a if a == b else a | b if isinstance(a, frozenset) and isinstance(b, frozenset) and len(a | b) <= CHOICES else None


def meet(a, b):
    return {r: v for r in a.keys() & b.keys() if (v := both(a[r], b[r])) is not None}


def moved(at, by):
    return frozenset((b, off + by) for b, off in at) if isinstance(at, frozenset) else None


def step(st, s, refs):
    if s[0] == '!':
        return {}
    if s[0] == '@' or s.startswith('%tail:'):
        gone, new = writes(0b100101 << 26), {}
    elif s[0] == '%':
        kind, *at = s.split(':')
        rd, gone, new = int(at[0]) if at[0].isdigit() else 31, 0, {}
        if kind == '%page':
            new[rd] = 'page', at[1]
        elif kind == '%addlo':
            new[rd] = refs.get(at[2]) if st.get(int(at[1])) == ('page', at[2]) else None
        elif kind == '%adr':
            new[rd] = refs.get(at[1])
        elif kind == '%gotlo':
            new[rd] = refs.get(at[3]) if st.get(int(at[1])) == ('page', at[2]) else None
        else:
            gone = sum(1 << r for r in {int(x) for x in at[:3] if x.isdigit() and int(x) < 32})
    else:
        w = int(s, 16)
        rd, rn, rm, gone, new = w & 31, w >> 5 & 31, w >> 16 & 31, writes(w), {}
        if w & 0xffe0ffe0 == 0xaa0003e0:
            new[rd] = st.get(rm)
        elif w & 0xbf800000 == 0x91000000:
            new[rd] = moved(st.get(rn), (-1 if w >> 30 & 1 else 1) * ((w >> 10 & 0xfff) << (12 if w >> 22 & 1 else 0)))
        elif w & 0xffe00c00 == 0x9a800000:
            a, b = st.get(rn), st.get(rm)
            new[rd] = both(a, b) if a and b else None
    out = {r: v for r, v in st.items() if not gone >> r & 1 and r not in new}
    out.update((r, v) for r, v in new.items() if v is not None and r < 31)
    return out


def flow(words, jumps):
    code = []
    for s in words:
        if not CODE.fullmatch(s):
            break
        code.append(s)
    refs = {k: frozenset({(int(b), int(off))}) for k, b, off in (s[1:].split(':') for s in words[len(code):] if s[0] == '@')}
    before, todo = {}, [(0, {})]
    while todo:
        i, st = todo.pop()
        while 0 <= i < len(code):
            old = before.get(i)
            st = st if old is None else meet(old, st)
            if st == old:
                break
            before[i] = st
            g = None if code[i][0] in '%!@' else goes(int(code[i], 16), i)
            if g:
                todo += [(t, st) for t in (*g[0], *jumps.get(i, ()))]
                if not g[1]:
                    break
            elif code[i].startswith('%tail:'):
                break
            else:
                st = step(st, code[i], refs)
            i += 1
    return code, before


def alone(words, call, jumps):
    return not any(s.startswith('%tail:') and s != f'%tail:{call}' or re.fullmatch('d61f[0-9a-f]{4}', s) and i not in jumps for i, s in enumerate(words))


def texts(words, call, reg, jumps):
    code, before = flow(words, jumps)
    blobs, out = [bytes.fromhex(w[1:]) for w in words if w[0] == '*'], {}
    for i, s in enumerate(code):
        if s not in (f'@{call}', f'%tail:{call}'):
            continue
        at = before.get(i, {}).get(reg)
        if not isinstance(at, frozenset) or any(not 0 <= off < len(blobs[b]) or 0 not in blobs[b][off:] for b, off in at):
            return {}
        out[i] = [blobs[b][off:].split(b'\0')[0].decode('latin-1') for b, off in sorted(at)]
    return out
