#!/usr/bin/env python3
import json, os, re, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
FORMAL = os.path.dirname(os.path.dirname(HERE))
sys.dont_write_bytecode = True
sys.path[:0] = [os.path.join(FORMAL, 'A64Stave'), HERE]
import checked, cover, known, objects, silent, verdict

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
    'wide_form': says(['u32'], 'u32', 'x', form='a=x;tidy'),
    'any_form': says(['u32', '...'], 'u32', 'x', form='a=w;tidy'),
    'gives_word': says([BYTES, 'u64'], 'u8', FILLS),
}
FN = {'fn': ['u32'], 'ret': 'u32'}
HOOK = 'pointer:(u32)->u32'
ROWS = {
    'whole': ('[assume given:get]', 'yes', 'given', 'given:get'),
    'strict': ('[assume given:get callee:foreign]', 'no', '', 'callee:foreign given:get'),
    'gap': ('[assume given:get given:put contract:memcpy]', 'yes', 'given', 'contract:memcpy given:get given:put'),
    'bad': ('[assume contract:memcpy]', 'yes', '', 'contract:memcpy'),
    'run': ('[assume callee:gap]', 'yes', 'given', 'callee:gap contract:memcpy given:get given:put'),
    'far': ('[assume callee:run given:sum]', 'yes', 'given', 'callee:gap callee:run contract:memcpy given:get given:put given:sum'),
    'cut': ('[assume callee:strict]', 'no', '', 'callee:foreign callee:strict given:get'),
    'refused': ('[assume given:fail stops:fail]', 'no', '', 'given:fail stops:fail'),
    'array': (f'[assume {HOOK} given:get]', 'no', 'pointer', f'given:get {HOOK}'),
    'split': ('[assume callee:array]', 'no', 'pointer', f'callee:array given:get {HOOK}'),
    'part': (f'[assume {HOOK} callee:strict]', 'no', '', f'callee:foreign callee:strict given:get {HOOK}'),
}


PAGE, CALL = '%page:{0}:{1} %addlo:{0}:{0}:{1}', '@0'
ENDS = 'w0:a1:fmin.a1.add.2.sub.mul.ret.sub.1.min.1.sub.ret.{0}.1;r2:t2:z;apart=0-1;ret=between.w.1.{0};tidy'
SURE = 'snprintf|a=xxxw;' + ENDS.format(10)
LONG = 'min.1.sub.add.t{0}.{1}.2147483647'
OVER = ('snprintf|a={0};w0:a1:fmul.sub.1.' + LONG + '.min.a1.add.{3}.sub.mul.ret.sub.1.min.1.sub.ret.2147483647.{2};r2:t2:z;r{1}:t{1}:z;apart=0-1,0-2;ret=between.w.{2}.add.2147483647.mul.2147483648.' + LONG + ';tidy').replace('{1}.2147483647', '{4}.2147483647').replace('.t{0}.', '.t{1}.')
PRINTS = {
    '%u': SURE,
    'abc%%': 'snprintf|a=xxx;w0:a1:fmin.a1.5;r2:t2:z;apart=0-1;ret=is.w.4;tidy',
    '%s%u': OVER.format('xxxxw', 3, 1, 2, 10),
    '%hhd:%s': OVER.format('xxxwx', 4, 2, 3, 5),
    '%.4s': 'snprintf|a=xxxx;w0:a1:fmin.a1.add.1.sub.mul.ret.sub.1.min.1.sub.ret.4.0;r2:t2:z;r3:4:u;apart=0-1,0-2;ret=upto.w.4;tidy',
    '%.0u': 'snprintf|a=xxxw;w0:a1:fmin.a1.add.1.sub.mul.ret.sub.1.min.1.sub.ret.10.0;r2:t2:z;apart=0-1;ret=upto.w.10;tidy',
    '%f': 'snprintf|a=xxx;' + ENDS.format(2147483647),
    '%5000u': 'snprintf|a=xxxw;w0:a1:f0;r2:t2:z;apart=0-1;tidy',
    '%*u': 'snprintf|a=xxxww;w0:a1:f0;r2:t2:z;apart=0-1;tidy',
    '%-*.*f%s': 'snprintf|a=xxxwwx;w0:a1:f0;r2:t2:z;r5:t5:z;apart=0-1,0-2;tidy',
    '\u00e9': 'snprintf|a=xxx;w0:a1:f0;r2:t2:z;apart=0-1;tidy',
}
NO_PRINT = ['%1$s', '%1$u', "%'u%s", '%ls', '%lc', '%hs', '%n', '%*n', '%.*s', '%.*c', '%*%', '%5%', '%#d', '%05s', '%.2c', '%Lu', '%q', '%', '%u%', '%u%u%u%u%u%u', '%f' * 9]


def held(*l):
    return [*('*' + b.encode('latin-1').hex() + '00' for b in l), *(f'@{k}:{k}:0' for k in range(len(l)))]


def text(*l, reg=0):
    return [w for k in range(len(l)) for w in (PAGE.format(reg, k) + ' ' + CALL).split()] + held(*l)


def made(name, words, jumps={}):
    names, words = known.told([(name, False), ('other', False)], words, jumps)
    return ' '.join([names[0], *names[2:]]) + ''.join(f' {i}:{w}' for i, w in enumerate(words) if len(names) > 2 and re.fullmatch('@[0-9]+', w))


def flows():
    a, b = PAGE.format(2, 0), PAGE.format(3, 1)
    two = held('%u', '%x')
    return {
        'from an argument at one of two calls': (f'{a} @0 aa0103e2 @0', two, 'snprintf'),
        'an entry of a table': (f'{a} 8b214842 @0', held('%u'), 'snprintf'),
        'changed after it was made': (f'{a} f8408c41 @0', held('%u'), 'snprintf'),
        'lost in a call': (f'{a} @1 @0', held('%u'), 'snprintf'),
        'made on one of two ways': (f'34000060 {a} @0', held('%u'), 'snprintf'),
        'made on both ways': (f'34000080 {a} 14000003 {PAGE.format(2, 1)} @0', two, SURE),
        'one of two that ask for the same': (f'{a} {b} 9a830042 @0', two, SURE),
        'one of two that ask for different things': (f'{a} {b} 9a830042 @0', held('%u', '%s'), 'snprintf'),
        'one of two, one of them not known': (f'{a} 9a830042 @0', held('%u'), 'snprintf'),
        'kept in a saved register over calls': (f'{PAGE.format(19, 0)} aa1303e2 @1 aa1303e2 @0 34ffffc0', held('%u'), SURE),
        'the end of a text': (f'{a} 91000442 @0', held('%%s'), OVER.format('xxxx', 3, 0, 1, 0).replace('between.w.0.', 'upto.w.')),
        'the middle of a text': (f'{a} 91000842 @0', held('%s%u'), SURE),
        'behind the text': (f'{a} 91001442 @0', held('%u'), 'snprintf'),
        'no page for it': ('%addlo:2:2:0 @0', held('%u'), 'snprintf'),
        'no call that is reached': (f'd65f03c0 {a} @0', held('%u'), 'snprintf'),
        'another function gets the rest': (f'{a} @0 %tail:1', held('%u'), SURE.replace('ret=between.w.1.10;', '')),
        'of its own at each call, one bound for all': (f'{a} @0 {PAGE.format(2, 1)} @0', held('%u', '%x-'), f'{SURE} {SURE.replace("add.2", "add.3").replace("ret.10.1", "ret.9.2")} 2:@0 5:@2'),
        'the last call': (f'{a} %tail:0', held('%u'), SURE),
    }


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
        same(n, known.said(n), want)
    same('without a contract', {n: known.said(n) for n in LOST}, {n: n for n in LOST})
    same('refused by name', set(files.refused), {*LOST, '*', 'cell'})
    same('the table of the tool stays', known.said('memcpy'), 'memcpy')
    same('an atomic stays', known.said('__aarch64_ldadd4_acq_rel'), '__aarch64_ldadd4_acq_rel|a=wx;w1:4;tidy')
    same('a text for each place of a text', made('log', text('%u %s %s')), 'given:log|a=xwwxx;r0:t0:z;r3:t3:z;r4:t4:z;tidy')
    same('no place in the text', made('log', text('plain')), 'given:log|a=xw;r0:t0:z;tidy')
    same('a text that is not seen', made('log', []), 'log')
    same('two texts that ask for different things', made('log', text('%s', '%u')), 'given:log|a=xww;r0:t0:z;tidy given:log|a=xwx;r0:t0:z;r2:t2:z;tidy 2:@2 5:@0')
    for t, want in {**PRINTS, **dict.fromkeys(NO_PRINT, 'snprintf')}.items():
        same(f'the text {t}', made('snprintf', text(t, reg=2)), want)
    for what, (code, rest, want) in flows().items():
        same(f'a text {what}', made('snprintf', code.split() + rest), want)
    same('a text in a branch of a table', made('snprintf', f'd61f0040 {PAGE.format(2, 0)} @0 d65f03c0 {PAGE.format(2, 1)} @0'.split() + held('%u', '%u'), {0: [1, 5]}), SURE)
    same('a text that the other branch of a table does not make', made('snprintf', f'd61f0040 {PAGE.format(2, 0)} @0 d65f03c0'.split() + held('%u'), {0: [1, 3]}), 'snprintf')
    same('pointers by type', known.pointers([FN, 'u32', {**FN, 'null': True}, {'fn': ['u64'], 'ret': 'u32'}, {'fn': ['u32'], 'ret': 'u64'}, BYTES]), ['&a0|pointer:(u32)->u32|a=w;tidy', '&a2|pointer:(u32)->u32|a=w;tidy'])
    obj = types.SimpleNamespace(sec_syms={4: [(0, 64, 1, 'hook_a'), (64, 32, 1, 'hook_b'), (96, 4, 1, 'hook_c'), (128, 64, 1, 'other')]})
    lent = objects.LIFT.Lent(obj, objects.LIFT.Told(obj, None))
    lent.globs = dict.fromkeys([(4, 128, 192), (4, 0, 64), (4, 64, 80), (4, 96, 100), (4, 0, 192)], '')
    same('globals by name, only whole objects of words', lent.named(), ['&g1|pointer:hook*|a=w;tidy'])
    same('the text of a row', files.tell(['given:get', 'contract:memcpy']), f'; stated in a file and not proved: get says: (u32) -> u32: {ANY.replace(";", ",")}')
    same('the form stands in the row', files.tell(['given:form']), '; stated in a file and not proved: form says: (u32) -> u32: below 9, taken as a=w,ret=upto.w.8,tidy')
    same('a row without such a name', files.tell(['contract:memcpy']), '')
    known.load(None)
    same('without a file nothing is stated', (known.said('get'), known.pointers([FN]), objects.LIFT.Lent.said), ('get', [], []))
    with open(os.path.join(FORMAL, 'A64Run', 'KnowTable.lean')) as f:
        same('names of the table', known.given.TABLE - {'snprintf'}, set(re.findall(r'(?m)^  name := "(\w+)"', f.read())))
    known.load([os.path.join(FORMAL, 'scripts', 'a64cov', 'given.json')])
    same('the file of the corpus', known.files.refused, {})
    got = [['f', '', 'align', 'proved', 'f.align', 'every address fits; [assume callee:ext_get callee:own callee:mute]'], ['f', '', 'stack', 'proved', 'f.stack', 'own frame; [assume callee:ext_get]'], ['f', '', 'falls', 'unknown', '', '[assume callee:ext_get]']]
    stated = known.given.Given()
    same('a silent row without a file', silent.lent(got, {'own'}, stated), got)
    stated.read([os.path.join(FORMAL, 'scripts', 'a64cov', 'given.json')])
    same('a silent row names the stated contract', [re.findall(r'\[assume ([^\]]*)\]', r[5]) for r in silent.lent(got, {'own'}, stated)], [['given:ext_get callee:own callee:mute'], ['callee:ext_get'], ['callee:ext_get']])
    same('a function of the object is never taken from the file', silent.lent(got[:1], {'own', 'ext_get'}, stated), got[:1])
    same('the text of the contract stands in the row', 'ext_get says: (u32) -> u32' in silent.lent(got, {'own'}, stated)[0][5], True)
    data = silent.Data(types.SimpleNamespace(elf=types.SimpleNamespace(syms=[('ext_msg', 0x11, 0, 0, 0), ('shared', 0x11, 0xfff2, 8, 8)])))
    same('a variable of another object may be a constant', [data.out[data.key(s, 0)] for s in (0, 1)], ['&0:r:1:1:0:-', '&2:w:1:1:0:-'])
    notes = {'f': ({'table:fixed:.rodata'}, {'ext_msg'})}
    same('what a silent row rests on', [r[5] for r in silent.noted([['f', '', 'format', 'proved', 'f.format', 'said'], ['f', '', 'const_write', 'unknown', '', 'lost'], ['g', '', 'format', 'proved', '', 'said']], notes)],
         ['said; the text is read from a section that nobody writes [assume table:fixed:.rodata]', 'lost; this object does not say whether ext_msg of another object may be written', 'said'])
    d = types.SimpleNamespace(path='', section=1, value=0)
    pair = types.SimpleNamespace(said={objects.place(d): (d, [{'ptr': 'struct node', 'fields': [{'at': 8, 'ptr': 'u32'}]}, {'ptr': 'i64'}], 'i64')}, named={})
    line = 'fn old_f x 2 O:0:0 p8 0 f9400420 d4207d00 d65f03c0 ~16:8.V.8.0:0.0.16.-.-'
    same('a value read at the place of a field may be anything', checked.wants(pair, d, line)[0], f' a:0:1:{checked.TOP}')
    same('a check without an answer stays open', checked.brks(line), [('+0x4', 'brk:1000')])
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
