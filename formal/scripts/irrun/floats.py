#!/usr/bin/env python3
import argparse

EDGES = {
    32: [0, 1, 2, 0x7FFFFF, 0x800000, 0x800001, 0x3F800000, 0x3F800001, 0x3F7FFFFF, 0x3F000000, 0x3EFFFFFF, 0x3F000001, 0x40000000,
         0x4B800000, 0x4B800001, 0x4B000001, 0x4EFFFFFF, 0x4F000000, 0x4F800000, 0x5EFFFFFF, 0x5F000000, 0x5F800000, 0x7F7FFFFF,
         0x7F800000, 0x7F800001, 0x7FC00000, 0x7FFFFFFF, 0x42FE0000, 0x43000000, 0x437F0000, 0x43800000, 0x46FFFE00, 0x47000000,
         0x477FFF00, 0x3EAAAAAB, 0x1F800000],
    64: [0, 1, 2, 0xFFFFFFFFFFFFF, 0x10000000000000, 0x3FF0000000000000, 0x3FF0000000000001, 0x3FEFFFFFFFFFFFFF, 0x3FE0000000000000,
         0x3FDFFFFFFFFFFFFF, 0x4330000000000001, 0x4340000000000000, 0x4340000000000001, 0x41DFFFFFFFC00000, 0x41E0000000000000,
         0x41EFFFFFFFE00000, 0x41F0000000000000, 0x43DFFFFFFFFFFFFF, 0x43E0000000000000, 0x43EFFFFFFFFFFFFF, 0x43F0000000000000,
         0x7FEFFFFFFFFFFFFF, 0x7FF0000000000000, 0x7FF0000000000001, 0x7FF8000000000000, 0x405FC00000000000, 0x4060000000000000,
         0x47EFFFFFE0000000, 0x47EFFFFFEFFFFFFF, 0x47EFFFFFF0000000, 0x36A0000000000000, 0x3690000000000000, 0x3690000000000001,
         0x380FFFFFE0000000, 0x380FFFFFFFFFFFFF, 0x3FD5555555555555],
}
INTS = [0, 1, 2, 127, 128, 255, 256, 32767, 65535, 2**24, 2**24 + 1, 2**24 + 2, 2**24 + 3, 2**31 - 1, 2**31, 2**32 - 1, 2**53, 2**53 + 1,
        2**53 + 3, 2**63 - 1, 2**63, 2**64 - 1, 2**60 + 2**36, 2**60 + 2**36 + 1, 2**60 + 3 * 2**36, 2**63 + 2**39, 2**63 + 2**39 + 1,
        2**63 + 2**10, 2**63 + 2**10 + 1, 2**64 - 2**10, 2**64 - 2**39, 33554434, 33554433, 0x7FFFFF80, 0x7FFFFFBF, 0x7FFFFFC0,
        2**64 - 2**24 - 1, 2**64 - 2**53 - 1]
TWO = [("add", "a + b"), ("sub", "a - b"), ("mul", "a * b"), ("div", "a / b"), ("min", "a.min(b)"), ("max", "a.max(b)")]
ORDER = [("eq", "a == b"), ("ne", "a != b"), ("lt", "a < b"), ("le", "a <= b"), ("gt", "a > b"), ("ge", "a >= b")]
TYPES = ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"]
HEAD = """import std.io;
import std.mem;

fn k32(x: f32) -> u64 { if x != x { return 77; } return mem.f32_bits(x) as u64; }
fn k64(x: f64) -> u64 { if x != x { return 77; } return mem.f64_bits(x); }
fn kb(x: bool) -> u64 { return if x then 1 else 0; }
fn mix(h: u64, x: u64) -> u64 { return ((h ^ x) *% 0x9e3779b97f4a7c15).rotl(23); }
fn show(n: &str, v: u64) { io.print(f"{n} {v}\\n"); }
fn next(z: u64) -> u64 { let mut x = z; x = x ^ (x <<% 13); x = x ^ (x >> 7); x = x ^ (x <<% 17); return x; }
"""
RANDOM = {
    32: "z = next(z); let x = z as% u32; z = next(z); let mut y = z as% u32; "
        "if i % 2 == 0 { y = (y & 0x807fffff) | ((x & 0x7f800000) ^ ((y >> 3) & 0x800000)); } "
        "pair32(&mut r32, x, y); one32(&mut s32, x); one32(&mut s32, (x & 0x83ffffff) | 0x40000000 | ((y & 7) <<% 26));",
    64: "z = next(z); let x = z; z = next(z); let mut y = z; "
        "if i % 2 == 0 { y = (y & 0x800fffffffffffff) | ((x & 0x7ff0000000000000) ^ ((y >> 3) & 0x10000000000000)); } "
        "pair64(&mut r64, x, y); one64(&mut s64, x); one64(&mut s64, (x & 0x801fffffffffffff) | 0x3fe0000000000000 | ((y & 63) <<% 52)); "
        "one64(&mut s64, (y & 0x800fffffffffffff) | ((0x380 + (x & 255)) <<% 52));",
}


def exact(kind, width):
    return kind in ("i8", "i16", "u8", "u16") or width == 64 and kind in ("i32", "u32")


def array(name, kind, values):
    return f"    let {name}: [{kind}; {len(values)}] = [{', '.join(map(str, values))}];\n"


def program(count):
    out = HEAD
    for w in (32, 64):
        out += f"fn pair{w}(h: &mut [u64; 14], x: u{w}, y: u{w}) {{\n    let a = mem.f{w}_from_bits(x); let b = mem.f{w}_from_bits(y);\n"
        steps = [f"k{w}({e})" for _, e in TWO] + [f"kb({e})" for _, e in ORDER] + [f"k{w}(-a)", f"k{w}(a.abs())"]
        out += "".join(f"    h[{i}] = mix(h[{i}], {e});\n" for i, e in enumerate(steps)) + "}\n"
        steps = [f"(a as| {t}) as% u64" for t in TYPES] + ["k64(a as f64)" if w == 32 else "k32(a as~ f32)"]
        out += f"fn one{w}(h: &mut [u64; 9], x: u{w}) {{\n    let a = mem.f{w}_from_bits(x);\n"
        out += "".join(f"    h[{i}] = mix(h[{i}], {e});\n" for i, e in enumerate(steps)) + "}\n"
    casts = [(t, w) for t in TYPES for w in (32, 64)]
    out += "fn ints(h: &mut [u64; 16], z: u64) {\n"
    out += "".join(f"    h[{i}] = mix(h[{i}], k{w}((z as% {t}) as{'' if exact(t, w) else '~'} f{w}));\n" for i, (t, w) in enumerate(casts)) + "}\n"
    out += "fn main() {\n    let mut z: u64 = 0x1234567890abcdef;\n" + array("n", "u64", INTS)
    for w in (32, 64):
        out += array(f"a{w}", f"u{w}", EDGES[w] + [x | 1 << w - 1 for x in EDGES[w]])
        out += "".join(f"    let mut {n}{w}: [u64; {k}] = [1; {k}];\n" for n, k in (("p", 14), ("q", 9), ("r", 14), ("s", 9)))
        out += f"    for i in 0..a{w}.len() {{ one{w}(&mut q{w}, a{w}[i]); for j in 0..a{w}.len() {{ pair{w}(&mut p{w}, a{w}[i], a{w}[j]); }} }}\n"
        out += f"    for i in 0u32..{count} {{ {RANDOM[w]} }}\n"
    out += "    let mut c: [u64; 16] = [1; 16]; for i in 0..n.len() { ints(&mut c, n[i]); ints(&mut c, 0 -% n[i]); }\n"
    out += f"    for i in 0u32..{count} {{ z = next(z); ints(&mut c, z); ints(&mut c, z >> ((i % 60) as u64)); }}\n"
    for w in (32, 64):
        pairs, ones = [a for a, _ in TWO + ORDER] + ["neg", "abs"], ["to " + t for t in TYPES + ["float"]]
        for name, tab, words in (("edge", "p", pairs), ("random", "r", pairs), ("edge", "q", ones), ("random", "s", ones)):
            out += "".join(f"    show(\"f{w} {name} {a}\", {tab}{w}[{i}]);\n" for i, a in enumerate(words))
    out += "".join(f"    show(\"{t} to f{w}\", c[{i}]);\n" for i, (t, w) in enumerate(casts))
    return out + "}\n"


def main():
    parser = argparse.ArgumentParser(description="write a program that runs every float operation that a step may fold, on edge values and random pairs")
    parser.add_argument("--n", type=int, default=1000, help="random pairs for each width")
    parser.add_argument("--out", required=True)
    options = parser.parse_args()
    with open(options.out, "w", encoding="utf-8") as f:
        f.write(program(options.n))


if __name__ == "__main__":
    main()
