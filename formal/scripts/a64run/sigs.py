#!/usr/bin/env python3
import os, struct, sys
from types import SimpleNamespace

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import needsig, objects, outside, shapes

NODE = {'ptr': 'u64', 'count': 2, 'type': 'struct node', 'link': [8], 'null': True}
PAIR = {'ptr': 'u8', 'count': 16, 'fields': [{'at': 0, 'ptr': 'u32', 'count': 4, 'null': True}]}


def pair(**more):
    return dict(PAIR, fields=[dict(PAIR['fields'][0], **more)])


SHAPED = [
    (PAIR, ''),
    (NODE, ''),
    (dict(NODE, acyclic=True), ''),
    (dict(PAIR, fields=[{'at': 0, 'ptr': 'u32', 'null': True}]), 'signature with a pointer without a length'),
    (pair(end=1), 'signature says end'),
    (pair(align=16), ''),
    (pair(overlap=[1]), 'signature says overlap'),
    (pair(zero=True), 'signature says zero'),
    (pair(mul=2), 'signature says mul without len_at'),
    (pair(len=1), 'signature says count and len for one pointer'),
    (pair(at=12), 'signature with a field outside its object'),
    (dict(NODE, acyclic=False), 'signature says acyclic: false, so following the links may come back to a node'),
    (dict(NODE, end=1), 'signature says end'),
    (dict(NODE, link=[8, 8]), 'signature with two fields at one place'),
    (dict(NODE, fields=[{'at': 4, 'ptr': 'u32', 'count': 1}]), 'signature with two fields at one place'),
]
PLAIN = [({'ptr': 'u32', 'len': 1}, 'p4@1'), ({'ptr': 'u32', 'count': 3}, 'p4*3'), ({'ptr': 'u32', 'len': 1, 'count': 3}, None), ({'ptr': 'u32', 'len': 1, 'end': 2}, None),
         ({'ptr': 'u8', 'count': 16, 'fields': [{'at': 0, 'ptr': 'u32', 'null': True}]}, None)]
P = {'ptr': 'u32'}
LENGTHS = [
    ([P, 'u32'], 'f 0=*,l4,a1'),
    ([P, 'i32'], 'f 0=*,l4,s1'),
    ([P, P, 'u64'], 'f 0=*,l4,a2 1=*,l4,a2'),
    ([P, 'u32', P, 'u32'], 'f 0=*,l4,a1 2=*,l4,a3'),
    ([P, 'u32', 'u32'], 'f'),
    ([P, 'f64', 'u32', 'u32'], 'f'),
    ([P, P, 'u32', 'u32'], 'f'),
    ([P], 'f 0=l4'),
    ([dict(P, len=1), 'u32', 'u32'], 'f 0=*,l4,a1'),
    ([dict(P, len=1, mul=2), 'u32'], 'f'),
    ([dict(P, len=1, count=2), 'u32'], 'f'),
]


def program():
    code = struct.pack('<10I', 0xd65f03c0, 0xd503201f, 0x94000000, 0xd65f03c0, 0x97fffffe, 0xd65f03c0, 0x10ffffc0, 0xd65f03c0, 0x94000000, 0xd65f03c0)
    names = ['f', 'g', 'h', 'k', 'r', 't']
    defs = [objects.Def('a.o', n, 1, 8 * i, 8, 1) for i, n in enumerate(names[:5])]
    elf = SimpleNamespace(kind=1, sec=[(0,) * 10, (0, 1, 6, 0, 0, len(code), 0, 0, 4, 0), (0, 1, 3, 0, 0, 8, 0, 0, 8, 0), (0, 1, 2, 0, 0, 8, 0, 0, 8, 0)],
                          sec_names={0: '', 1: '.text', 2: '.data', 3: '.eh_frame'}, syms=[('', 0, 0, 0, 0)] + [(d.name, 2, 1, d.value, 8) for d in defs],
                          relocs={1: {8: (283, 1, 0), 32: (283, 5, 0)}, 2: {0: (257, 4, 0)}, 3: {0: (261, 1, 0), 4: (261, 5, 0)}}, data=lambda k, at, n: code[at:at + n])
    o = SimpleNamespace(path='a.o', elf=elf, defs=defs, at={(1, d.value): [d] for d in defs})
    o.local_at = lambda section, value: o.at[section, value][0]
    far = objects.Def('b.o', 'f', 1, 0, 8, 1)
    other = SimpleNamespace(path='b.o', elf=SimpleNamespace(kind=2), defs=[far], at={(1, 0): [far]}, local_at=lambda section, value: far)
    return SimpleNamespace(objects={'a.o': o, 'b.o': other}, named={d.name: {objects.place(d): d} for d in defs}, key=lambda d: d.name,
                           said={objects.place(d): (d, a, 'u32') for d, a in zip(defs, ([P, 'u32'], [P], [P], None, ['u32']))}), defs, far


class Asked:
    def __init__(self, d, args, calls=()):
        self.said, self.calls = {objects.place(d): (d, args, 'u32')}, list(calls)
        self.objects = {d.path: SimpleNamespace(elf=SimpleNamespace(jumps={}))}

    def linked(self, name):
        raise objects.Refused(name)

    def slots(self, d, allow_writable=False):
        return ['d65f03c0'], self.calls

    def key(self, d):
        return d.name


def main():
    wrong = 0

    def same(what, got, want):
        nonlocal wrong
        if got != want:
            wrong += 1
            print(f'{what}: wanted {want}, got {got}')
    for t, why in SHAPED:
        same(f'why {t}', shapes.odd([t, 'u32']), why)
        same(f'tokens {t}', shapes.tokens([t, 'u32']) is None, bool(why))
    same('acyclic said', shapes.tokens([dict(NODE, acyclic=True)]), shapes.tokens([NODE]))
    for t, want in PLAIN:
        same(f'argument {t}', outside.argument(t), want)
    for args, want in LENGTHS:
        same(f'length {args}', needsig.line('f', args), want)
    same('callers in the line', [needsig.line('f', [P], w) for w in (None, set(), {'b', 'a'})], ['f 0=l4', 'f @ 0=l4', 'f @a,b 0=l4'])
    many, defs, far = program()
    found = needsig.callers(many)
    same('callers', {d.name: found.get(objects.place(d)) for d in defs}, {'f': {'g'}, 'g': {'h'}, 'h': {'*'}, 'k': {'*'}, 'r': set()})
    same('callers in a linked file', found.get(objects.place(far)), None)
    same('file', needsig.table(many, {**{d.name: d for d in defs}, 'f.b': far}), 'old_f @g 0=*,l4,a1\nold_g @h 0=l4\nold_h @* 0=l4\nold_r @\n')
    d = defs[0]
    for args, calls, line, why in (([{'ptr': 'u32', 'len': 1}, 'u32'], (), 'fn old_f w 2 p4@1 w 0 d65f03c0', ''), ([pair(end=1)], (), None, 'signature says end'), ([{'ptr': 'u32', 'end': 1}, P], (), None, 'signature says end'),
                                   (['u32', {'ptr': 'u8', 'any': True}], [objects.Def('', 'free', 0, 0, 0, 0)], None, 'signature says any')):
        same(f'request {args}', (outside.request(Asked(d, args, calls), d), outside.odd(Asked(d, args, calls), d)), (line, why))
    print(f'sigs: {wrong} wrong')
    raise SystemExit(1 if wrong else 0)


if __name__ == '__main__':
    main()
