#!/usr/bin/env python3
import argparse
import os
import random

HEAD = """import std.cell;
import std.io;

struct In { a: u32, b: u64, c: cell.Cell<u32> }
struct Out { n: usize, x: u32, i: In, xs: [u32; 4] }

impl In {
    pub fn both(&self) -> u64 { return self.b +% (self.a as u64); }
    pub fn bump(&self) { self.c.set(self.c.get() +% 1); }
}

impl Out {
    pub fn get_n(&self) -> usize { return self.n; }
    pub fn add(&mut self, k: u32) { self.x = self.x +% k; self.i.a = self.i.a ^ k; self.n = (self.n +% 1) % 4; }
}
"""


class Program:
    def __init__(self, seed, wasm=False):
        self.wasm = wasm
        self.r = random.Random(seed)

    def read(self, kind):
        outer = ["s.x as u64", "s.n as u64", "s.get_n() as u64", "s.i.a as u64", "s.i.b", "s.i.both()", "s.xs[s.n % 4] as u64",
                 "s.i.c.get() as u64", "s.xs[k as% usize % 4] as u64"]
        inner = ["s.a as u64", "s.b", "s.both()", "s.c.get() as u64"]
        return self.r.choice(outer if kind == "Out" else inner)

    def between(self, kind, level):
        cell = "s.i.bump();" if kind == "Out" else "s.bump();"
        plain = [cell, "t.x = t.x +% 3;", "t.add(k as% u32);", "acc = acc *% 31;", "xs[k as% usize % 8] = acc as% u32;"]
        near = [k for k in range(level) if self.kinds[k] in (kind, "In")]
        if near:
            to = self.r.choice(near)
            arg = "s" if self.kinds[to] == kind else self.r.choice(["&s.i", "&held"])
            before = "let held = In.{ a: k as% u32, b: acc, c: cell.Cell::<u32>.new(1) }; " if arg == "&held" else ""
            plain.append(f"{before}acc = acc +% f{to}({arg}, t, xs, k +% 1);")
            plain.append(f"{before}acc = acc ^ f{to}({arg}, t, xs, k ^ 5);")
        return self.r.choice(plain)

    def body(self, kind, level):
        lines = []
        for _ in range(self.r.randrange(2, 6)):
            how = self.r.random()
            one, two = self.read(kind), self.read(kind)
            step = "{ " + self.between(kind, level) + " }"
            if how < 0.35:
                lines.append(f"acc = acc +% ({one});\n    {step}\n    acc = acc ^ ({one});")
            elif how < 0.65:
                lines.append(f"if ({one}) % 7 < ({two}) % 5 {step}\n    acc = acc *% 3 +% ({one});")
            else:
                lines.append(f"for j in 0..{self.r.randrange(2, 5)}usize {{ acc = acc +% ({one}) +% (j as u64); {step} acc = acc ^ ({two}); }}")
        return "\n    ".join(lines)

    def text(self):
        count = self.r.randrange(2, 5)
        self.kinds = [self.r.choice(["Out", "In"]) for _ in range(count - 1)] + ["Out"]
        out = [HEAD]
        for level, kind in enumerate(self.kinds):
            out.append(f"fn f{level}(s: &{kind}, t: &mut Out, xs: &mut [u32], k: u64) -> u64 {{\n    let mut acc: u64 = k;\n    {self.body(kind, level)}\n    return acc;\n}}\n")
        make = lambda: f"Out.{{ n: {self.r.randrange(4)}, x: {self.r.randrange(99)}, i: In.{{ a: {self.r.randrange(99)}, b: {self.r.randrange(9999)}, c: cell.Cell::<u32>.new({self.r.randrange(9)}) }}, xs: [{', '.join(str(self.r.randrange(99)) for _ in range(4))}] }}"
        out.append(f"fn main() -> i32 {{\n    let mut a = {make()};\n    let mut b = {make()};\n    let mut xs = [0u32; 8];\n    let mut sum: u64 = 0;\n"
                   f"    for k in 0..{self.r.randrange(2, 6)}u64 {{\n        sum = sum *% 7 +% f{count - 1}(&a, &mut b, &mut xs, k);\n        a.add(k as% u32);\n        sum = sum *% 7 +% f{count - 1}(&b, &mut a, &mut xs, k);\n    }}\n"
                   f"    io.print(f\"{{sum}}\\n\");\n    return 0;\n}}\n")
        text = "\n".join(out)
        if self.wasm:
            text = text.replace("import std.io;", "import std.debug;")
            text = text.replace('    io.print(f"{sum}\\n");\n', '    let m = f"{sum}";\n    debug.assert(false, m.as_str());\n')
        return text


def main():
    parser = argparse.ArgumentParser(description="write random programs that read integers behind shared references again and again")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--n", type=int, default=1)
    parser.add_argument("--out", required=True)
    parser.add_argument("--wasm", action="store_true", help="tell the result by a trap, for targets without output")
    options = parser.parse_args()
    os.makedirs(options.out, exist_ok=True)
    for i in range(options.n):
        with open(os.path.join(options.out, f"s{options.seed}_{i:05}.stv"), "w", encoding="utf-8") as f:
            f.write(Program(options.seed * 1000003 + i, options.wasm).text())


if __name__ == "__main__":
    main()
