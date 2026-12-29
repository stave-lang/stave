import os, sys, types

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'A64Stave'))
import objects, variadic, verdict

SAVE, REST, RET = 0xa9bf7bfd, 0xa8c17bfd, 0xd65f03c0
TWO, THREE, FIRST, NEXT, SEVEN, THIRD, CALL = 0x52800040, 0x52800060, 0x2a1303e1, 0x91000420, 0x528000e2, 0x2a0303e0, 0x94000005


def lacks(args, most, *code):
    code = [SAVE, *code, REST, RET]
    return variadic.lacks(code, args, [k for k, w in enumerate(code) if w == CALL], most)


same = 0x2a0003e1
assert lacks(['u32'], None, same, SEVEN, TWO, CALL) == ''
assert 'nothing sets word 3' in lacks(['u32'], None, same, SEVEN, THREE, CALL)
assert lacks(['u32'], 2, same, SEVEN, CALL) == ''
assert 'nothing sets word 3' in lacks(['u32'], 3, same, SEVEN, CALL)
assert 'nothing sets word 1' in lacks(['u32'], None, FIRST, SEVEN, TWO, CALL)
assert 'nothing sets word 1' in lacks(['u32'], None, same, SEVEN, TWO, CALL, TWO, CALL)
assert 'not a constant' in lacks(['u32', 'u32', 'u32', 'u32'], None, THIRD, CALL)
assert 'more than seven' in lacks(['u32'], None, same, 0x52800100, CALL)
assert 'nothing sets word 1' in lacks(['u32', 'f32'], None, SEVEN, TWO, CALL)
assert 'not a constant' in lacks(['u32', 'u32', 'u32'], None, TWO, 0x34000041, THREE, CALL)

GIVEN, TWICE = 'what the caller itself was given', 'for something else than the call'
assert GIVEN in lacks(['u32', 'f32', 'u32'], None, SEVEN, TWO, CALL)
assert GIVEN in lacks(['u32'] * 4, None, same, SEVEN, THREE, CALL)
assert lacks(['u32'] * 4, None, same, SEVEN, 0x2a0303e3, THREE, CALL) == ''

STORE, STORED, SUM, FLAGS, SKIP, TO_FLOAT, AFTER, RELOAD = 0xb9000262, 0xb90023e2, 0x0b020048, 0x71000442, 0x34000068, 0x1e220040, 0x0b020000, 0xb94023e2
for w in (STORE, STORED, SUM, TO_FLOAT, 0xf8226a68, 0x9b020d09, 0xb8627928, 0x34000022, 0x37000022):
    assert TWICE in lacks(['u32'], None, same, SEVEN, w, TWO, CALL), hex(w)
assert TWICE in lacks(['u32'], None, same, FLAGS, TWO, CALL)
assert TWICE in lacks(['u32'], None, same, SEVEN, TWO, CALL, AFTER)
assert TWICE in lacks(['u32'], None, same, SEVEN, TWO, SKIP, CALL, SKIP, SUM)
assert TWICE in lacks(['u32'], None, same, SEVEN, TWO, SKIP, CALL, 0xd503201f, 0xd63f0100)
assert lacks(['u32'], None, same, SEVEN, STORED, RELOAD, TWO, CALL) == ''
assert lacks(['u32'], None, same, SEVEN, TWO, CALL, RELOAD, AFTER) == ''

few_arg = [0xa9be7bfd, 0xa9014ff4, 0x910003fd, 0x2a0103e8, 0x2a0203f4, 0x11000401, 0x11000902, 0x52800060, 0x2a0303f3, 0x97ffffcb, 0x0b140268, 0x0b000100, 0xa9414ff4, 0xa8c27bfd, 0xd65f03c0]
few_tmp = [0xaa0003e4, 0x52800060, 0x29400883, 0x4a020022, 0x0b030463, 0x0b020061, 0x4b020065, 0x29011481, 0x2a0303e1, 0x17ffffaf]
right = [0xa9bf7bfd, 0x0b000c23, 0x4b000063, 0x910003fd, 0x528000a2, 0x4a020022, 0x52800040, 0x2a0303e1, 0x97ffffc8, 0xa8c17bfd, 0x0b030000, 0xd65f03c0]
assert 'word 3 of the 3 that are read is what the caller itself was given' in variadic.lacks(few_arg, ['u32'] * 4, [9], None)
assert 'word 2 of the 3 that are read is set at +0xc for something else' in variadic.lacks(few_tmp, [{'ptr': 'u32'}, 'u32'], [9], None)
assert variadic.lacks(right, ['u32'] * 2, [8], None) == ''


class Program:
    def __init__(self, codes):
        self.said, self.names, self.at, self.words, self.objects = {}, {}, {}, {}, {'/x.o': self}
        self.types, self.elf, self.relocs, self.syms, at = types.SimpleNamespace(rows={n: 1 for n in codes}, given=set()), self, {}, [], 0
        for n, (args, code) in codes.items():
            d = self.names[n] = objects.Def('/x.o', n, 1, at, 4 * len(code), 1)
            self.said[objects.place(d)], self.words[at], at = (d, args, 'u32'), code, at + 4 * len(code)

    def data(self, section, value, size):
        return b''.join(w.to_bytes(4, 'little') for w in self.words[value])

    def key(self, d):
        return d.name


def told(*code):
    code = [SAVE, *code, REST, RET]
    call = [k for k, w in enumerate(code) if w == CALL]
    code = [0x94000000 | len(code) - k if k in call else w for k, w in enumerate(code)]
    row = lambda n, kind, text: [n, '', kind, 'proved', 'safe', text, '']
    rows = {'user': [row('user', 'all', 'every run ends; assumes of list: it returns')], 'list': [row('list', k, 'reads the words; [assume buffers stack:64]') for k in ('outside', 'whole')]}
    program = Program({'user': (['u32'] * 4, code), 'list': (['u32', '...'], [RET])})
    return next(r for r in verdict.table(program, None, program.names, rows, lambda n: '', {}) if r[0] == 'user')


fine, few = told(same, SEVEN, TWO, CALL), told(same, SEVEN, THREE, CALL)
assert (fine[3], fine[4]) == ('yes', 'proved') and 'words:list' in fine[10].split(',')
assert (few[3], few[4]) == ('no', 'unknown') and 'words:list' in few[10].split(',') and 'what the caller itself was given' in few[12]
assert verdict.named('words:list') and not verdict.named('words:') and not verdict.named('words')
print('variadic: the calls that pass too few words, or pass one by chance, are refused')
