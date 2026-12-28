#!/usr/bin/env python3
import argparse, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import objects

MAIN = '''import std.env;
import std.io;
import std.mem;
import std.num;
import {name}.ops;

fn word(i: usize) -> u64 {{
    let Option.Some(text) = env.arg(i) else {{
        return 0u64;
    }};
    let Option.Some(value) = num.parse_u64(text.as_str()) else {{
        return 0u64;
    }};
    return value;
}}

fn half(i: usize) -> u32 {{
    return word(i) as% u32;
}}

fn real(i: usize) -> f64 {{
    return mem.f64_from_bits(word(i));
}}

fn run(which: u64, i: usize) -> u64 {{
{arms}    return 0u64;
}}

fn main() -> i32 {{
    let which = word(1usize);
    let cases = word(2usize) as usize;
    let width = word(3usize) as usize;
    let mut k = 0usize;
    while k < cases {{
        let value = run(which, 4usize + k * width);
        io.print(f"{{value}}\\n");
        k = k + 1usize;
    }}
    return 0i32;
}}
'''


def functions(text):
    out = []
    for name, args, ret in re.findall(r'^pub (?:extern "C" )?fn (\w+)\((.*?)\) -> (\w+) \{$', text, re.M):
        out.append((name, [a.split(': ')[1] for a in args.split(', ') if a], ret))
    return out


def entry(name, args, ret):
    same = ('u32', 'u64', 'f64')
    if {*args, ret} <= {*same}:
        return ''
    word = {'w': 'u32', 'x': 'u64'}
    call = ', '.join(f'p{i}' if t in same else f'(p{i} as% {word[objects.KIND[t]]})' for i, t in enumerate(args))
    value = f'{name}({call})' + ('' if ret in same else f' as% {ret}')
    return f'pub fn {name}_typed({", ".join(f"p{i}: {t}" for i, t in enumerate(args))}) -> {ret} {{\n    return {value};\n}}\n'


def driver(name, text):
    arms = ''
    for k, (f, args, ret) in enumerate(functions(text)):
        read = {'u64': 'word', 'u32': 'half', 'f64': 'real'}
        call = ', '.join(read.get(t, '(word') + f'(i + {j}usize)' + ('' if t in read else f' as% {t})') for j, t in enumerate(args))
        value = f'mem.f64_bits(ops.{f}({call}))' if ret == 'f64' else f'ops.{f}({call})' + {'u64': '', 'u32': ' as u64'}.get(ret, ' as% u64')
        arms += f'    if which == {k}u64 {{\n        return {value};\n    }}\n'
    return MAIN.format(name=name, arms=arms)


def write_package(path, text):
    name = os.path.basename(os.path.normpath(path))
    if not re.fullmatch(r'[a-z][a-z0-9_]*', name):
        raise SystemExit(f'{name}: not a package name')
    os.makedirs(os.path.join(path, 'src'), exist_ok=True)
    for file, s in (('stave.toml', f'name = "{name}"\n'), ('src/ops.stv', text), ('src/main.stv', driver(name, text))):
        with open(os.path.join(path, file), 'w') as f:
            f.write(s)


def collect(paths, symbols, every, sigs, args, ret):
    types = objects.Types(sigs)
    program = objects.Program(paths, types)
    if every:
        symbols = [*symbols, *dict.fromkeys(d.name for d in program.objects[os.path.realpath(paths[0])].defs)]
    symbols, order, refused = list(dict.fromkeys(symbols)), {}, {}
    for s in symbols:
        try:
            d = program.pick(s, paths[0])
            if ret is not None:
                types.give(d, [t for t in (args or '').split(',') if t], ret)
            order = program.closure(d, order)
        except objects.Refused as e:
            refused[s] = str(e)
    return symbols, order, refused


def write_stave(lines, abi, limit, keep_going=True):
    tool = os.environ.get('A64PRINT', os.path.join(HERE, '..', '.lake', 'build', 'bin', 'a64print'))
    cmd = [tool, *(['--keep-going'] if keep_going else []), *(['--extern-c'] if abi == 'c' else [])]
    try:
        return subprocess.run(cmd, input='\n'.join(lines) + '\n', capture_output=True, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        raise SystemExit(f'a64print: no answer in {limit} s')


def main():
    ap = argparse.ArgumentParser(description='print functions of an AArch64 object file, and their callees, as Stave source')
    ap.add_argument('object')
    ap.add_argument('symbols', nargs='*')
    ap.add_argument('--all', action='store_true', help='every function of the object file')
    ap.add_argument('--sigs', help='functions.json with argument and result types')
    ap.add_argument('--args', help='argument types of the symbols, for example u32,u64')
    ap.add_argument('--ret', help='result type of the symbols')
    ap.add_argument('--with', dest='more', nargs='+', action='extend', default=[], help='more object files for callees')
    ap.add_argument('--abi', choices=['c', 'stave'], default='c', help='c: extern "C" functions, for callers that follow the ARM C rules; stave: only for callers in Stave')
    ap.add_argument('--keep-going', action='store_true', help='leave refused functions out')
    ap.add_argument('--package', metavar='DIR', help='write a package with a test driver; without it the text goes to stdout')
    ap.add_argument('--requests', metavar='FILE', help='also write the request lines, the input of a64lift and a64check')
    ap.add_argument('--limit', type=int, default=300, help='seconds for the printer')
    a = ap.parse_args()
    symbols, order, refused = collect([a.object, *a.more], a.symbols, a.all, a.sigs, a.args, a.ret)
    if not symbols:
        ap.error('no symbol')
    for s, why in refused.items():
        print(f'{s} refused: {why}', file=sys.stderr)
    if refused and not a.keep_going:
        raise SystemExit(1)
    lines = objects.request(order)
    if a.requests:
        with open(a.requests, 'w') as f:
            f.write(''.join(l + '\n' for l in lines))
    r = write_stave(lines, a.abi, a.limit, a.keep_going)
    sys.stderr.write(r.stderr)
    if not r.stdout:
        raise SystemExit(r.returncode or 1)
    if a.package:
        write_package(a.package, r.stdout)
    else:
        sys.stdout.write(r.stdout)
    raise SystemExit(1 if refused else r.returncode)


if __name__ == '__main__':
    main()
