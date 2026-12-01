//! Golden cases of the EVEX and mask-register encoder (`enc/evex.rs`) for the stage1 port
//! (`stage1/x64/src/evex.stv`), which reads the same file, encodes each case, and compares
//! (`tools/ci-step/be-gate/x64evex.sh`). Ignored: the gate runs it.
//!
//! `STAVE_X64EVEX_GOLD`: the output file, in the format of `enc_gold.rs` (one line per case,
//! `STEPS => RESULT`; memory operands, labels, symbols, `labels N`, `bind L`, `nops N`,
//! `line FILE LINE COLUMN` as there).
//! The other words:
//! - `evex OP VL REG VVVV RM K Z IMM`: `Asm::evex` of `Ev::new(OP, VL, REG, VVVV, RM).mask(K, Z)`,
//!   with `.imm(IMM)` unless IMM is `-`. OP is an `EOp` by its variant name, VL `128 256 512`,
//!   REG and VVVV register numbers, RM a register number or memory, K `k0`..`k7`, Z `z`
//!   (zeroing) or `m` (merging), IMM a byte.
//! - `evex_shift_i OP VL DST SRC IMM K Z` (OP an `EShiftI`), `evex_vsib OP VL DATA BASE INDEX
//!   SCALE DISP K` (OP an `EVsib`, DATA and INDEX `x0`..`x15`).
//! - `kmov_kk S D A`, `kmov_km S K MEM`, `kmov_mk S MEM K`, `kmov_kg S K GPR`, `kmov_gk S GPR K`,
//!   `kbin OP S D A B` (OP `and andn or xnor xor`), `knot S D A`, `kortest S A B`,
//!   `kshift l|r S D A IMM`; S is `b w d q`.
//! - `of_size N`, `of_lanes N`, `kreg_new N`: one raw byte, the `L'L` of `EVL::of_size(N)`, the
//!   position of `KSize::of_lanes(N)` in `KSize::ALL`, the number of `KReg::new(N)` (0xff: none).
//! - `try STEP`: STEP, and the case goes on after its error, so the result shows what a rejected
//!   instruction left behind.

use std::fmt::Write as _;

use stave_codegen_x64::enc::{
    Asm, EOp, ERm, EShiftI, EVL, EVsib, EncError, Ev, Gpr, KBin, KReg, KSize, Label, Mem, Scale, Xmm,
};
use stave_obj::{FileId, RelocKind, SymbolId};

const REGS: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
    "r15",
];
const VLS: [EVL; 3] = [EVL::L128, EVL::L256, EVL::L512];
/// Byte immediates at their edges.
const IMMS: [u8; 13] = [0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 127, 128, 255];

// ---- the case interpreter ----

fn name<T: std::fmt::Debug>(x: T) -> String {
    format!("{x:?}")
}

fn find<T: Copy + std::fmt::Debug>(all: &[T], t: &str, lower: bool) -> T {
    *all.iter()
        .find(|x| {
            let n = name(**x);
            if lower { n.to_lowercase() == t } else { n == t }
        })
        .unwrap_or_else(|| panic!("operation {t}"))
}

fn vl_text(vl: EVL) -> u32 {
    vl.bytes() * 8
}

fn vl(t: &str) -> EVL {
    let bits: u32 = int(t);
    *VLS.iter().find(|v| vl_text(**v) == bits).unwrap_or_else(|| panic!("length {t}"))
}

fn gpr(t: &str) -> Gpr {
    Gpr::new(REGS.iter().position(|r| *r == t).unwrap_or_else(|| panic!("register {t}")) as u8).unwrap()
}

fn xmm(t: &str) -> Xmm {
    Xmm::new(t.strip_prefix('x').and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("xmm {t}"))).unwrap()
}

fn kreg(t: &str) -> KReg {
    KReg::new(t.strip_prefix('k').and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("k {t}")))
        .unwrap_or_else(|| panic!("k {t}"))
}

fn ksize(t: &str) -> KSize {
    find(&KSize::ALL, t, true)
}

fn zero(t: &str) -> bool {
    match t {
        "z" => true,
        "m" => false,
        _ => panic!("zeroing {t}"),
    }
}

fn scale(t: &str) -> Scale {
    match t {
        "1" => Scale::S1,
        "2" => Scale::S2,
        "4" => Scale::S4,
        "8" => Scale::S8,
        s => panic!("scale {s}"),
    }
}

fn int<T: std::str::FromStr>(t: &str) -> T {
    t.parse().unwrap_or_else(|_| panic!("number {t}"))
}

struct Run {
    a: Asm,
    labels: Vec<Label>,
    /// Labels of another buffer: `L<n>` past the made ones.
    foreign: Vec<Label>,
}

impl Run {
    fn label(&self, t: &str) -> Label {
        let n: usize = int(t.strip_prefix('L').unwrap_or_else(|| panic!("label {t}")));
        if n < self.labels.len() { self.labels[n] } else { self.foreign[n] }
    }

    fn mem(&self, t: &str) -> Mem {
        let p: Vec<&str> = t.split(':').collect();
        match p[0] {
            "m" => {
                let base = (p[1] != "-").then(|| gpr(p[1]));
                let index = (p[2] != "-").then(|| (gpr(p[2]), scale(p[3])));
                let disp = int(p[4]);
                match (base, index) {
                    (Some(b), None) => Mem::base(b, disp),
                    (Some(b), Some((i, s))) => Mem::index(b, i, s, disp),
                    _ => Mem::Sib { base, index, disp },
                }
            }
            "rl" => Mem::rip_label(self.label(&format!("L{}", p[1])), int(p[2])),
            "rs" => Mem::rip_sym(SymbolId(int(p[1])), int(p[2])),
            _ => panic!("memory {t}"),
        }
    }

    fn erm(&self, t: &str) -> ERm {
        if t.contains(':') { ERm::M(self.mem(t)) } else { ERm::R(int(t)) }
    }

    fn step(&mut self, s: &str) -> Result<(), EncError> {
        let t: Vec<&str> = s.split(' ').collect();
        match t[0] {
            "labels" => {
                for _ in 0..int::<usize>(t[1]) {
                    self.labels.push(self.a.new_label());
                }
                Ok(())
            }
            "bind" => {
                let l = self.label(t[1]);
                self.a.bind(l)
            }
            "nops" => {
                for _ in 0..int::<usize>(t[1]) {
                    self.a.nop();
                }
                Ok(())
            }
            "try" => {
                let _ = self.step(&s[4..]);
                Ok(())
            }
            _ => {
                let mut a = std::mem::take(&mut self.a);
                let r = self.inst(&mut a, &t);
                self.a = a;
                r
            }
        }
    }

    fn inst(&self, a: &mut Asm, t: &[&str]) -> Result<(), EncError> {
        let arity = |n: usize| assert_eq!(t.len(), n, "operands of {}", t.join(" "));
        match t[0] {
            "evex" => {
                arity(9);
                let op = find(EOp::ALL, t[1], false);
                let mut e =
                    Ev::new(op, vl(t[2]), int(t[3]), int(t[4]), self.erm(t[5])).mask(kreg(t[6]), zero(t[7]));
                if t[8] != "-" {
                    e = e.imm(int(t[8]));
                }
                a.evex(e)
            }
            "evex_shift_i" => {
                arity(8);
                let op = find(EShiftI::ALL, t[1], false);
                a.evex_shift_i(op, vl(t[2]), int(t[3]), self.erm(t[4]), int(t[5]), kreg(t[6]), zero(t[7]))
            }
            "evex_vsib" => {
                arity(9);
                let op = find(&EVsib::ALL, t[1], false);
                let (d, b, i, s) = (xmm(t[3]), gpr(t[4]), xmm(t[5]), scale(t[6]));
                a.evex_vsib(op, vl(t[2]), d, b, i, s, int(t[7]), kreg(t[8]))
            }
            "kmov_km" => {
                arity(4);
                a.kmov_km(ksize(t[1]), kreg(t[2]), self.mem(t[3]))
            }
            "kmov_mk" => {
                arity(4);
                a.kmov_mk(ksize(t[1]), self.mem(t[2]), kreg(t[3]))
            }
            "kmov_kk" => {
                arity(4);
                a.kmov_kk(ksize(t[1]), kreg(t[2]), kreg(t[3]));
                Ok(())
            }
            "kmov_kg" => {
                arity(4);
                a.kmov_kg(ksize(t[1]), kreg(t[2]), gpr(t[3]));
                Ok(())
            }
            "kmov_gk" => {
                arity(4);
                a.kmov_gk(ksize(t[1]), gpr(t[2]), kreg(t[3]));
                Ok(())
            }
            "kbin" => {
                arity(6);
                a.kbin(find(&KBin::ALL, t[1], true), ksize(t[2]), kreg(t[3]), kreg(t[4]), kreg(t[5]));
                Ok(())
            }
            "knot" => {
                arity(4);
                a.knot(ksize(t[1]), kreg(t[2]), kreg(t[3]));
                Ok(())
            }
            "kortest" => {
                arity(4);
                a.kortest(ksize(t[1]), kreg(t[2]), kreg(t[3]));
                Ok(())
            }
            "kshift" => {
                arity(6);
                let left = match t[1] {
                    "l" => true,
                    "r" => false,
                    d => panic!("direction {d}"),
                };
                a.kshift(left, ksize(t[2]), kreg(t[3]), kreg(t[4]), int(t[5]));
                Ok(())
            }
            // the helpers, as one raw byte: the length's `L'L`, the width's position in
            // `KSize::ALL`, the register number or 0xff for none
            "of_size" => {
                arity(2);
                a.raw(&[EVL::of_size(int(t[1])) as u8]);
                Ok(())
            }
            "of_lanes" => {
                arity(2);
                let k = KSize::of_lanes(int(t[1]));
                a.raw(&[KSize::ALL.iter().position(|x| *x == k).unwrap() as u8]);
                Ok(())
            }
            "kreg_new" => {
                arity(2);
                a.raw(&[KReg::new(int(t[1])).map_or(0xff, |k| k.num())]);
                Ok(())
            }
            "line" => {
                arity(4);
                a.line(FileId(int(t[1])), int(t[2]), int(t[3]));
                Ok(())
            }
            w => panic!("step {w}"),
        }
    }
}

/// The result text of one case (the writer of `enc_gold.rs`).
fn run(case: &str) -> String {
    let mut other = Asm::new();
    let foreign = (0..64).map(|_| other.new_label()).collect();
    let mut st = Run { a: Asm::new(), labels: Vec::new(), foreign };
    for s in case.split(" ; ") {
        if let Err(e) = st.step(s) {
            return format!("!{e}");
        }
    }
    let feats = st.a.features().bits();
    let fc = match st.a.finish() {
        Ok(fc) => fc,
        Err(e) => return format!("!{e}"),
    };
    let mut o = String::new();
    if fc.code.is_empty() {
        o.push('-');
    }
    for b in &fc.code {
        write!(o, "{b:02x}").unwrap();
    }
    for r in &fc.relocs {
        let k = match r.kind {
            RelocKind::X86Pc32 => "pc32",
            RelocKind::Abs64 => "abs64",
            k => panic!("reloc kind {k:?}"),
        };
        write!(o, " r:{}:{k}:{}:{}", r.offset, r.sym.0, r.addend).unwrap();
    }
    for l in &fc.lines {
        write!(o, " l:{}:{}:{}:{}", l.offset, l.file.0, l.line, l.column).unwrap();
    }
    if feats != 0 {
        write!(o, " f:{feats:x}").unwrap();
    }
    o
}

// ---- the case list ----

/// The unit `N` of the compressed displacement of an encoding of `[rax + disp]`: the smallest
/// power of two whose displacement takes one byte more than none.
fn unit(enc: impl Fn(&mut Asm, i32) -> Result<(), EncError>) -> i64 {
    let len = |d: i32| {
        let mut a = Asm::new();
        enc(&mut a, d).unwrap();
        a.offset()
    };
    let bare = len(0);
    for n in [1, 2, 4, 8, 16, 32, 64] {
        if len(n) == bare + 1 {
            return i64::from(n);
        }
    }
    panic!("no disp8 unit")
}

/// Displacements around the edges of `disp8 * n`: multiples of `n` in and out of the one-byte
/// range, neighbours that are not multiples, the plain disp8 edges, and the i32 extremes.
fn disps(n: i64) -> Vec<i64> {
    let mut v = Vec::new();
    for d in [
        0,
        1,
        -1,
        n / 2,
        n - 1,
        n,
        n + 1,
        -n,
        2 * n,
        3 * n,
        127 * n - 1,
        127 * n,
        127 * n + 1,
        128 * n,
        -128 * n + 1,
        -128 * n,
        -128 * n - 1,
        -129 * n,
        127,
        128,
        -128,
        -129,
        i64::from(i32::MAX),
        i64::from(i32::MIN),
    ] {
        if !v.contains(&d) {
            v.push(d);
        }
    }
    v
}

/// Memory operands of every addressing class for an instruction of unit `n`: each base without
/// displacement (RSP / R12 need a SIB byte, RBP / R13 a displacement), the `disp8 * n` edges on
/// eight bases, every index register (RSP is rejected) and scale, the bases that need a SIB or a
/// displacement with an index, index without base, absolute, and RIP-relative to a label (bound,
/// and of another buffer: `L9`) or a symbol.
fn mems_full(n: i64) -> Vec<String> {
    let mut v = Vec::new();
    for b in REGS {
        v.push(format!("m:{b}:-:1:0"));
    }
    for b in ["rax", "rsp", "rbp", "r12", "r13", "r15", "r8", "rdi"] {
        for d in disps(n) {
            v.push(format!("m:{b}:-:1:{d}"));
        }
    }
    for i in REGS {
        v.push(format!("m:rax:{i}:1:{n}"));
    }
    for sc in [1, 2, 4, 8] {
        v.push(format!("m:rbx:rsi:{sc}:{n}"));
    }
    for b in ["rbp", "r13", "rsp", "r12"] {
        for d in [0, n, 128 * n, -n - 1] {
            v.push(format!("m:{b}:rcx:2:{d}"));
        }
    }
    for d in [0, n, 1, -128 * n] {
        v.push(format!("m:-:r9:8:{d}"));
    }
    v.push("m:-:rsp:2:0".into());
    for d in [0, n, -1, i64::from(i32::MIN)] {
        v.push(format!("m:-:-:1:{d}"));
    }
    for m in ["rl:0:0", "rl:0:-5", "rl:9:0", "rs:3:0", "rs:7:-12", "rs:4294967295:-2147483648"] {
        v.push(m.into());
    }
    v.push(format!("rl:1:{n}"));
    v
}

/// A few memory operands of each form for an instruction of unit `n`.
fn mems_small(n: i64) -> Vec<String> {
    vec![
        "m:r13:-:1:0".to_string(),
        format!("m:rbp:-:1:{n}"),
        "m:rsp:-:1:0".into(),
        format!("m:r12:-:1:{}", -n),
        format!("m:rsp:r10:4:{}", 3 * n),
        format!("m:r8:r15:8:{}", 128 * n),
        format!("m:-:r9:8:{n}"),
        format!("m:-:-:1:{n}"),
        "m:rax:rsp:1:0".into(),
        "rl:0:0".into(),
        format!("rl:1:{n}"),
        "rl:9:0".into(),
        "rs:3:-12".into(),
        format!("rs:7:{n}"),
    ]
}

/// Memory operands of the mask-register moves (VEX: no compressed displacement).
const MEMS_K: [&str; 5] = ["m:rax:-:1:0", "m:r13:-:1:0", "m:rsp:r10:4:-128", "m:-:-:1:305419896", "rl:0:0"];

struct Cases {
    lines: Vec<String>,
}

impl Cases {
    /// Adds one case; a case with a RIP-relative label operand that makes no labels itself gets
    /// two around it, `L0` bound before it and `L1` after it.
    fn add(&mut self, steps: String) {
        let steps = if steps.contains("rl:") && !steps.starts_with("labels") {
            format!("labels 2 ; bind L0 ; {steps} ; nops 2 ; bind L1")
        } else {
            steps
        };
        self.lines.push(steps);
    }
}

fn evex_cases(c: &mut Cases) {
    for &op in EOp::ALL {
        let o = name(op);
        for vl in VLS {
            let h = format!("evex {o} {}", vl_text(vl));
            let n = unit(|a, d| a.evex(Ev::new(op, vl, 0, 0, ERm::M(Mem::base(Gpr::RAX, d)))));
            // every register in each field
            for r in 0..16 {
                c.add(format!("{h} {r} 5 10 k0 m -"));
                c.add(format!("{h} 3 {r} 12 k0 m -"));
                c.add(format!("{h} 9 6 {r} k0 m -"));
            }
            // every write mask, merging and zeroing (`k0` with zeroing is rejected)
            for k in 0..8 {
                for z in ["m", "z"] {
                    c.add(format!("{h} 1 2 3 k{k} {z} -"));
                }
            }
            for i in [0, 1, 127, 128, 255] {
                c.add(format!("{h} 4 7 13 k0 m {i}"));
            }
            c.add(format!("{h} 8 8 8 k7 z 200"));
            for d in disps(n) {
                c.add(format!("{h} 1 9 m:rax:-:1:{d} k0 m -"));
            }
            for m in mems_small(n) {
                c.add(format!("{h} 14 2 {m} k3 z -"));
            }
            // the immediate follows a RIP-relative displacement
            c.add(format!("{h} 7 15 rl:0:{n} k0 m 90"));
            c.add(format!("{h} 7 15 rl:1:0 k0 m 90"));
            c.add(format!("{h} 0 0 rs:3:{} k1 m 255", -n));
            // registers above 15, and two faults in one step: the first check wins
            for r in [16, 31, 255] {
                c.add(format!("{h} {r} 2 3 k0 m -"));
                c.add(format!("{h} 1 {r} 3 k0 m -"));
                c.add(format!("{h} 1 2 {r} k0 m -"));
            }
            c.add(format!("{h} 16 2 3 k0 z -"));
            c.add(format!("{h} 1 16 3 k0 z -"));
            c.add(format!("{h} 1 2 16 k0 z -"));
            c.add(format!("{h} 1 16 m:rax:rsp:1:0 k0 m -"));
            c.add(format!("{h} 1 2 m:rax:rsp:1:0 k0 z -"));
            c.add(format!("{h} 1 2 rl:9:0 k0 z -"));
            c.add(format!("{h} 1 2 m:rax:rsp:1:0 k0 m 5"));
        }
    }
    // every memory form for one instruction of each unit
    let reps = [
        EOp::Paddd,
        EOp::Movdqu8St,
        EOp::Pmovsxbw,
        EOp::Pmovsxbd,
        EOp::Pmovsxbq,
        EOp::Pbroadcastb,
        EOp::Pbroadcastw,
        EOp::Pcompressd,
        EOp::Pcompressq,
        EOp::PsllqX,
        EOp::Extracti64x4,
    ];
    for op in reps {
        for vl in VLS {
            let n = unit(|a, d| a.evex(Ev::new(op, vl, 0, 0, ERm::M(Mem::base(Gpr::RAX, d)))));
            let h = format!("evex {} {}", name(op), vl_text(vl));
            for m in mems_full(n) {
                c.add(format!("{h} 10 0 {m} k0 m -"));
            }
            c.add(format!("{h} 10 0 rl:1:{n} k5 m 1"));
            c.add(format!("{h} 10 0 rs:2:{n} k5 m 1"));
        }
    }
    // a unit's edges on instructions of other units
    for (op, vl) in [
        (EOp::Paddd, EVL::L512),
        (EOp::Pmovsxbq, EVL::L128),
        (EOp::Pbroadcastb, EVL::L128),
        (EOp::Extracti64x4, EVL::L512),
        (EOp::PsrlwX, EVL::L256),
    ] {
        for n in [1, 2, 4, 8, 16, 32, 64] {
            for d in disps(n) {
                c.add(format!("evex {} {} 2 3 m:rcx:-:1:{d} k0 m -", name(op), vl_text(vl)));
            }
        }
    }
    // registers 16..31 in each field
    for r in 16..32 {
        c.add(format!("evex Paddd 512 {r} 1 2 k0 m -"));
        c.add(format!("evex Paddd 512 1 {r} 2 k0 m -"));
        c.add(format!("evex Paddd 512 1 2 {r} k0 m -"));
    }
}

fn shift_cases(c: &mut Cases) {
    for &op in EShiftI::ALL {
        for vl in VLS {
            let h = format!("evex_shift_i {} {}", name(op), vl_text(vl));
            let n = unit(|a, d| {
                a.evex_shift_i(op, vl, 0, ERm::M(Mem::base(Gpr::RAX, d)), 0, KReg::masked(0), false)
            });
            for r in 0..16 {
                c.add(format!("{h} {r} 1 7 k0 m"));
                c.add(format!("{h} 5 {r} 7 k0 m"));
            }
            for i in IMMS {
                c.add(format!("{h} 3 12 {i} k0 m"));
            }
            // zeroing without a write mask is not checked here
            for k in 0..8 {
                for z in ["m", "z"] {
                    c.add(format!("{h} 9 2 1 k{k} {z}"));
                }
            }
            for d in disps(n) {
                c.add(format!("{h} 5 m:rax:-:1:{d} 3 k0 m"));
            }
            for m in mems_small(n) {
                c.add(format!("{h} 6 {m} 3 k2 z"));
            }
            for r in [16, 31, 255] {
                c.add(format!("{h} {r} 1 7 k0 m"));
                c.add(format!("{h} 5 {r} 7 k0 m"));
            }
            c.add(format!("{h} 16 16 7 k0 m"));
            c.add(format!("{h} 16 m:rax:rsp:1:0 7 k0 m"));
            c.add(format!("{h} 3 m:rax:rsp:1:0 7 k0 z"));
            c.add(format!("{h} 3 31 7 k0 z"));
        }
    }
}

fn vsib_cases(c: &mut Cases) {
    for op in EVsib::ALL {
        for vl in VLS {
            let h = format!("evex_vsib {} {}", name(op), vl_text(vl));
            let k1 = KReg::masked(1);
            let n =
                unit(|a, d| a.evex_vsib(op, vl, Xmm::masked(1), Gpr::RAX, Xmm::masked(2), Scale::S1, d, k1));
            // every data and index register (a gather's must differ)
            for d in 0..16 {
                for i in 0..16 {
                    c.add(format!("{h} x{d} rax x{i} 4 64 k1"));
                }
            }
            for b in REGS {
                c.add(format!("{h} x1 {b} x2 8 0 k2"));
            }
            for b in ["rax", "rsp", "rbp", "r12", "r13", "r15"] {
                for d in disps(n) {
                    c.add(format!("{h} x3 {b} x4 2 {d} k3"));
                }
            }
            for sc in [1, 2, 4, 8] {
                for k in 0..8 {
                    c.add(format!("{h} x5 rdi x6 {sc} 8 k{k}"));
                }
            }
            // two faults: `k0` is checked first
            c.add(format!("{h} x7 r9 x7 1 0 k0"));
            c.add(format!("{h} x15 r9 x15 1 -1 k7"));
        }
    }
}

fn k_cases(c: &mut Cases) {
    let ks: Vec<String> = KSize::ALL.iter().map(|s| name(*s).to_lowercase()).collect();
    for s in &ks {
        for d in 0..8 {
            for a in 0..8 {
                c.add(format!("kmov_kk {s} k{d} k{a}"));
                c.add(format!("knot {s} k{d} k{a}"));
                c.add(format!("kortest {s} k{d} k{a}"));
                c.add(format!("kshift l {s} k{d} k{a} 5"));
                c.add(format!("kshift r {s} k{d} k{a} 5"));
                for b in 0..8 {
                    for op in KBin::ALL {
                        c.add(format!("kbin {} {s} k{d} k{a} k{b}", name(op).to_lowercase()));
                    }
                }
            }
            for g in REGS {
                c.add(format!("kmov_kg {s} k{d} {g}"));
                c.add(format!("kmov_gk {s} {g} k{d}"));
            }
            for m in MEMS_K {
                c.add(format!("kmov_km {s} k{d} {m}"));
                c.add(format!("kmov_mk {s} {m} k{d}"));
            }
        }
        for i in IMMS {
            c.add(format!("kshift l {s} k1 k2 {i}"));
            c.add(format!("kshift r {s} k1 k2 {i}"));
        }
        for m in mems_full(1) {
            c.add(format!("kmov_km {s} k2 {m}"));
            c.add(format!("kmov_mk {s} {m} k5"));
        }
    }
}

/// The helpers around their edges.
fn helper_cases(c: &mut Cases) {
    for n in [0, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 4096, u32::MAX] {
        c.add(format!("of_size {n}"));
        c.add(format!("of_lanes {n}"));
    }
    for n in [0, 1, 6, 7, 8, 9, 15, 16, 255] {
        c.add(format!("kreg_new {n}"));
    }
    c.add("of_size 16 ; of_size 17 ; of_lanes 9 ; kreg_new 3 ; kreg_new 8".into());
}

/// Sequences: features of several instructions, and what a rejected one leaves behind.
fn seq_cases(c: &mut Cases) {
    c.add("evex Paddd 512 1 2 3 k0 m - ; evex Paddb 256 1 2 3 k0 m - ; kmov_kk b k1 k2".into());
    c.add("evex Plzcntq 512 1 2 3 k0 m - ; evex Andps 128 4 5 6 k1 z -".into());
    c.add("kmov_kk w k1 k2 ; kmov_kk d k1 k2 ; kmov_kk q k1 k2".into());
    // line rows around the steps (a second row at one offset replaces the first), and labels
    // never bound: the error of `finish`
    c.add("line 1 2 3 ; evex Paddd 512 1 2 3 k0 m - ; line 1 4 5 ; kmov_kk b k1 k2 ; line 2 6 7".into());
    c.add("line 1 2 3 ; line 1 9 9 ; evex_vsib Pgatherdd 512 x1 rax x2 4 0 k1 ; line 3 1 1".into());
    c.add("labels 1 ; evex Paddd 512 1 2 rl:0:0 k0 m -".into());
    c.add("labels 2 ; kmov_km w k1 rl:1:0 ; bind L0 ; evex_shift_i Psllq 256 1 rl:0:0 7 k0 m".into());
    c.add("labels 1 ; line 1 2 3 ; try evex Paddd 512 1 2 rl:9:0 k0 m - ; kmov_mk q rl:0:0 k3".into());
    c.add("evex_vsib Pscatterqq 256 x1 rax x1 8 0 k1 ; evex_shift_i Psraw 512 1 2 3 k0 m".into());
    for (op, vl) in [("Paddd", "512"), ("Pmovsxbq", "128"), ("Pcompressq", "256"), ("Pabsb", "128")] {
        let ok = format!("evex {op} {vl} 1 2 3 k0 m -");
        for bad in [
            format!("evex {op} {vl} 16 2 3 k0 m -"),
            format!("evex {op} {vl} 1 2 3 k0 z -"),
            format!("evex {op} {vl} 1 2 31 k0 m -"),
            format!("evex {op} {vl} 1 2 m:rax:rsp:8:64 k1 m 9"),
            format!("evex {op} {vl} 1 2 rl:9:0 k1 m -"),
        ] {
            c.add(format!("labels 1 ; try {bad} ; {ok}"));
            c.add(format!("labels 1 ; {ok} ; try {bad}"));
            c.add(format!("labels 1 ; try {bad}"));
        }
    }
    for bad in [
        "evex_shift_i Psllq 512 16 1 7 k0 m",
        "evex_shift_i Psllq 128 1 m:rax:rsp:1:0 7 k0 m",
        "evex_shift_i Pslldq 256 1 rl:9:0 7 k0 m",
        "evex_vsib Pgatherdd 512 x1 rax x2 4 0 k0",
        "evex_vsib Pgatherqd 128 x3 rax x3 4 0 k2",
    ] {
        c.add(format!("labels 1 ; try {bad} ; evex_shift_i Psrlw 256 1 2 3 k0 m"));
        c.add(format!("labels 1 ; try {bad}"));
    }
    // the mask-register moves record their feature before the memory operand is checked
    for s in ["b", "w", "d", "q"] {
        for m in ["m:rax:rsp:1:0", "rl:9:0"] {
            c.add(format!("labels 1 ; try kmov_km {s} k1 {m}"));
            c.add(format!("labels 1 ; try kmov_mk {s} {m} k6"));
            c.add(format!("labels 1 ; try kmov_mk {s} {m} k6 ; evex Paddd 512 1 2 3 k0 m -"));
        }
    }
}

fn cases() -> Vec<String> {
    let mut c = Cases { lines: Vec::new() };
    evex_cases(&mut c);
    shift_cases(&mut c);
    vsib_cases(&mut c);
    k_cases(&mut c);
    seq_cases(&mut c);
    helper_cases(&mut c);
    c.lines
}

#[test]
#[ignore]
fn write_evex_goldens() {
    let Ok(out) = std::env::var("STAVE_X64EVEX_GOLD") else {
        panic!("set STAVE_X64EVEX_GOLD");
    };
    let cases = cases();
    // a case listed twice (two lists overlap) is written once
    let mut seen = std::collections::HashSet::new();
    let mut text = String::new();
    for k in &cases {
        if !seen.insert(k.as_str()) {
            continue;
        }
        writeln!(text, "{k} => {}", run(k)).unwrap();
    }
    std::fs::write(&out, text).unwrap_or_else(|e| panic!("{out}: {e}"));
}
