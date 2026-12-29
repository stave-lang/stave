#!/usr/bin/env python3
import json, os, re, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.dirname(os.path.dirname(HERE))
sys.dont_write_bytecode = True
sys.path[:0] = [os.path.join(FORMAL, 'A64Stave'), HERE]
import cover, known, objects, verdict

ANY = 'any value; touches nothing the caller can see'
FILLS = 'result r in -1 .. n; for r > 0 the first r bytes are written, nothing else'
BYTES = {'ptr': 'u8', 'len': 1}


def says(args, ret, words, **more):
    return {'args': args, 'ret': ret, 'contract': words, **more}


READ = {
    'get': (says(['u32'], 'u32', ANY), 'given:get|a=w;tidy'),
    'put': (says(['u64', 'u8'], 'void', 'touches nothing the caller can see'), 'given:put|a=xw;tidy'),
    'fail': (says([], 'void', 'never returns'), 'given:fail|gone'),
    'sum': (says([BYTES, 'u64'], 'u32', 'reads n bytes; any value'), 'given:sum|a=xx;r0:a1;tidy'),
    'wide': (says(['f64', 'i32', {'ptr': 'u32', 'len': 1}], 'u32', 'reads n bytes; any value'), 'given:wide|a=wx;r1:mul.4.s0;tidy'),
    'ten': (says([{'ptr': 'u16', 'count': 5, 'null': True}], 'u32', 'reads n bytes'), 'given:ten|a=x;r0:10:n;tidy'),
    'read': (says([BYTES, 'u64'], 'i64', FILLS), 'given:read|a=xx;w0:a1:fmul.ret.sub.1.min.1.sub.ret.a1;ret=signed.x.a1;tidy'),
    'die': (says([{'ptr': 'u8', 'zero': True}], 'void', 'reads the text; never returns'), 'given:die|a=x;r0:t0:z;gone'),
    'form': (says(['u32'], 'u32', 'below 9', form='a=w;ret=upto.w.8;tidy'), 'given:form|a=w;ret=upto.w.8;tidy'),
}
LOST = {
    'no_types': 'any value',
    'mute': says(['u32'], 'u32', 'any value'),
    'loose': says([BYTES, 'u64'], 'u32', 'any value'),
    'idle': says([BYTES, 'u64'], 'u32', ANY),
    'free_text': says(['u32'], 'u32', ANY + '; mostly harmless'),
    'twice': says(['u32'], 'u32', 'any value; any value; touches nothing'),
    'both': says([BYTES, 'u64'], 'i64', 'reads n bytes; ' + FILLS),
    'no_bound': says([BYTES, 'u64'], 'i64', 'for r > 0 the first r bytes are written, nothing else'),
    'no_length': says([{'ptr': 'u8'}], 'u32', 'reads n bytes'),
    'far_length': says([{'ptr': 'u8', 'len': 4}, 'u64'], 'u32', 'reads n bytes'),
    'own_length': says([{'ptr': 'u8', 'len': 0}, 'u64'], 'u32', 'reads n bytes'),
    'no_zero': says([BYTES, 'u64'], 'u32', 'reads the text'),
    'any_number': says(['u32', '...'], 'u32', ANY),
    'nine': says(['u32'] * 9, 'u32', ANY),
    'shape': says([{'ptr': 'u64', 'count': 2, 'fields': []}], 'u32', 'reads n bytes'),
    'odd_form': says(['u32'], 'u32', 'x', form='a=w tidy !free'),
    'gives_word': says([BYTES, 'u64'], 'u8', FILLS),
}
FN = {'fn': ['u32'], 'ret': 'u32'}
HOOK = 'pointer:(u32)->u32'
ROWS = {
    'whole': ('[assume given:get]', 'yes', 'given', 'given:get'),
    'strict': ('[assume given:get callee:foreign]', 'no', '', 'callee:foreign given:get'),
    'gap': ('[assume given:get given:put contract:memcpy]', 'yes', 'given', 'contract:memcpy given:get given:put'),
    'bad': ('[assume contract:memcpy]', 'yes', '', 'contract:memcpy'),
    'run': ('[assume callee:gap]', 'yes', 'given', 'callee:gap given:get given:put'),
    'far': ('[assume callee:run given:sum]', 'yes', 'given', 'callee:run given:get given:put given:sum'),
    'cut': ('[assume callee:strict]', 'no', '', 'callee:strict given:get'),
    'refused': ('[assume given:fail stops:fail]', 'no', '', 'given:fail stops:fail'),
    'array': (f'[assume {HOOK} given:get]', 'no', 'pointer', f'given:get {HOOK}'),
    'split': ('[assume callee:array]', 'no', 'pointer', f'callee:array given:get {HOOK}'),
    'part': (f'[assume {HOOK} callee:strict]', 'no', '', f'callee:strict given:get {HOOK}'),
}


def text(*l):
    return [*('*' + b.encode().hex() + '00' for b in l), *(f'@{4 * k}:{k}:0' for k in range(len(l)))]


def main():
    wrong = 0

    def same(what, got, want):
        nonlocal wrong
        if got != want:
            wrong += 1
            print(f'{what}: wanted {want}, got {got}')
    log = says([{'ptr': 'u8', 'zero': True}, 'u32', '...'], 'void', 'reads the text, and one text for each %s')
    own = {'memcpy': says(['u32'], 'u32', ANY), '__aarch64_ldadd4_acq_rel': says(['u32'], 'u32', ANY)}
    more = {'*': [says(['u32'], 'u32', ANY), says(['u64'], 'u32', 'any value')], 'hook*': {'holds': says(['u32'], 'u32', ANY)}, 'cell': {'holds': says(['u32'], 'u32', 'any value')}}
    with tempfile.TemporaryDirectory() as top:
        path = os.path.join(top, 'given.json')
        with open(path, 'w') as f:
            json.dump({**{n: e for n, (e, _) in READ.items()}, **LOST, **own, 'log': log, **more}, f)
        known.load([path])
    files = known.files
    for n, (_, want) in READ.items():
        same(n, known.said(n, []), want)
    same('without a contract', {n: known.said(n, []) for n in LOST}, {n: n for n in LOST})
    same('refused by name', set(files.refused), {*LOST, '*', 'cell'})
    same('the table of the tool stays', known.said('memcpy', []), 'memcpy')
    same('an atomic stays', known.said('__aarch64_ldadd4_acq_rel', []), '__aarch64_ldadd4_acq_rel|a=wx;w1:4;tidy')
    same('a text for each place of a text', known.said('log', text('%u %s %s')), 'given:log|a=xwxxx;r0:t0:z;r3:t3:z;r4:t4:z;tidy')
    same('no place in the text', known.said('log', text('plain')), 'given:log|a=xw;r0:t0:z;tidy')
    same('a text that is not seen', known.said('log', []), 'log')
    same('two texts that ask for different things', known.said('log', text('%s', '%u')), 'log')
    same('pointers by type', known.pointers([FN, 'u32', {**FN, 'null': True}, {'fn': ['u64'], 'ret': 'u32'}, {'fn': ['u32'], 'ret': 'u64'}, BYTES]), ['&a0|pointer:(u32)->u32|a=w;tidy', '&a2|pointer:(u32)->u32|a=w;tidy'])
    lent = objects.LIFT.Lent(types.SimpleNamespace(sec_syms={4: [(0, 64, 1, 'hook_a'), (64, 32, 1, 'hook_b'), (96, 4, 1, 'hook_c'), (128, 64, 1, 'other')]}))
    lent.globs = dict.fromkeys([(4, 128, 192), (4, 0, 64), (4, 64, 80), (4, 96, 100), (4, 0, 192)], '')
    same('globals by name, only whole objects of words', lent.named(), ['&g1|pointer:hook*|a=w;tidy'])
    same('the text of a row', files.tell(['given:get', 'contract:memcpy']), f'; stated in a file and not proved: get says: (u32) -> u32: {ANY.replace(";", ",")}')
    same('a row without such a name', files.tell(['contract:memcpy']), '')
    known.load(None)
    same('without a file nothing is stated', (known.said('get', []), known.pointers([FN]), objects.LIFT.Lent.said), ('get', [], []))
    with open(os.path.join(FORMAL, 'A64Run', 'KnowTable.lean')) as f:
        same('names of the table', known.given.TABLE - {'snprintf'}, set(re.findall(r'(?m)^  name := "(\w+)"', f.read())))
    known.load([os.path.join(FORMAL, 'scripts', 'a64cov', 'given.json')])
    same('the file of the corpus', known.files.refused, {})
    program = cover.Program({n: (['u32'], [cover.RET]) for n in ROWS})
    rows = {n: [list(cover.ALL(n, 'every run ends; ' + d))] for n, (d, *_) in ROWS.items()}
    verdict.through([t for l in rows.values() for t in l])
    out = verdict.table(program, None, program.names, rows, lambda n: '', {})
    same('verdicts', {r[0]: (r[4], r[3], r[6], ' '.join(x for x in r[10].split(',') if not x.startswith('types:'))) for r in out}, {n: ('proved', *w) for n, (_, *w) in ROWS.items()})
    lines = {l[0]: l[1] for l in verdict.summary(out)}
    same('summary', [lines[k] for k in ('covered', verdict.STATED, 'covered without such a contract', verdict.POINTED, 'proved, but it rests on a name that does not count')], [5, 4, 1, 2, 4])
    print(f'given: {wrong} wrong')
    raise SystemExit(1 if wrong else 0)


if __name__ == '__main__':
    main()
