//! Golden cases of the scalar x86-64 encoder (`enc/mod.rs`, `enc/inst.rs`) for the stage1 port
//! (`stage1/x64`), which reads the same file, encodes each case, and compares
//! (`tools/ci-step/be-gate/x64enc.sh`). Ignored: the gate runs it.
//!
//! `STAVE_X64ENC_GOLD`: the output file. One line per case, `STEPS => RESULT`:
//! - STEPS: steps separated by ` ; `, each a word and its operands separated by one space. The
//!   words are the encoder's method names, plus `labels N` (make N labels), `vexs` (VEX scalars
//!   on), `nops N` (N times `nop`). The steps are the case's stable name.
//! - Operands: sizes `b w d q`; registers by their 64-bit names; `x0`..`x15`; condition codes and
//!   operations by their lower-case names; `f32 f64`; decimal integers; labels `L<n>` (a label not
//!   made by `labels` is one of another buffer); symbols `s<n>`; memory `m:BASE:INDEX:SCALE:DISP`
//!   (`-` for an absent register), `rl:LABEL:DISP` and `rs:SYMBOL:DISP` (RIP-relative).
//! - RESULT: `!` and the error's text when a step or `finish` fails; else the code in lower-case
//!   hex (`-` when empty), then ` r:OFFSET:pc32|abs64:SYMBOL:ADDEND` per relocation,
//!   ` l:OFFSET:FILE:LINE:COLUMN` per line row, and ` f:BITS` (hex) when a feature was used.

use std::fmt::Write as _;

use stave_codegen_x64::enc::{
    AluOp, Asm, Cond, EncError, Gpr, Label, Mem, PLogic, Prec, Rm, Scale, ShiftOp, Size, SseOp, UnaryOp, XRm,
    Xmm,
};
use stave_obj::{FileId, RelocKind, SymbolId};

pub const REGS: [&str; 16] = [
    "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14",
    "r15",
];
const CONDS: [&str; 16] =
    ["o", "no", "b", "ae", "e", "ne", "be", "a", "s", "ns", "p", "np", "l", "ge", "le", "g"];
const SIZES: [&str; 4] = ["b", "w", "d", "q"];
const ALU: [&str; 8] = ["add", "or", "adc", "sbb", "and", "sub", "xor", "cmp"];
const UNARY: [&str; 6] = ["not", "neg", "mul", "imul", "div", "idiv"];
const SHIFT: [&str; 5] = ["rol", "ror", "shl", "shr", "sar"];
const SSE: [&str; 7] = ["sqrt", "add", "mul", "sub", "min", "div", "max"];
const PLOG: [&str; 4] = ["and", "andn", "or", "xor"];
const PRECS: [&str; 2] = ["f32", "f64"];
/// Immediates at the 8-, 16-, 32-, and 64-bit signed and unsigned edges.
const IMMS: [i64; 25] = [
    0,
    1,
    -1,
    127,
    128,
    -128,
    -129,
    255,
    256,
    32767,
    32768,
    -32768,
    -32769,
    65535,
    65536,
    2147483647,
    2147483648,
    -2147483648,
    -2147483649,
    4294967295,
    4294967296,
    -4294967296,
    i64::MAX,
    i64::MIN,
    0x1234_5678_9abc_def0,
];

// ---- the case interpreter ----

pub fn gpr(t: &str) -> Gpr {
    Gpr::new(REGS.iter().position(|r| *r == t).unwrap_or_else(|| panic!("register {t}")) as u8).unwrap()
}

pub fn xmm(t: &str) -> Xmm {
    Xmm::new(t.strip_prefix('x').and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("xmm {t}"))).unwrap()
}

pub fn size(t: &str) -> Size {
    match t {
        "b" => Size::B,
        "w" => Size::W,
        "d" => Size::D,
        "q" => Size::Q,
        _ => panic!("size {t}"),
    }
}

fn prec(t: &str) -> Prec {
    match t {
        "f32" => Prec::F32,
        "f64" => Prec::F64,
        _ => panic!("prec {t}"),
    }
}

fn cond(t: &str) -> Cond {
    const ALL: [Cond; 16] = [
        Cond::O,
        Cond::No,
        Cond::B,
        Cond::Ae,
        Cond::E,
        Cond::Ne,
        Cond::Be,
        Cond::A,
        Cond::S,
        Cond::Ns,
        Cond::P,
        Cond::Np,
        Cond::L,
        Cond::Ge,
        Cond::Le,
        Cond::G,
    ];
    ALL[CONDS.iter().position(|c| *c == t).unwrap_or_else(|| panic!("cond {t}"))]
}

fn alu(t: &str) -> AluOp {
    const ALL: [AluOp; 8] =
        [AluOp::Add, AluOp::Or, AluOp::Adc, AluOp::Sbb, AluOp::And, AluOp::Sub, AluOp::Xor, AluOp::Cmp];
    ALL[ALU.iter().position(|c| *c == t).unwrap_or_else(|| panic!("alu {t}"))]
}

fn unary(t: &str) -> UnaryOp {
    const ALL: [UnaryOp; 6] =
        [UnaryOp::Not, UnaryOp::Neg, UnaryOp::Mul, UnaryOp::Imul, UnaryOp::Div, UnaryOp::Idiv];
    ALL[UNARY.iter().position(|c| *c == t).unwrap_or_else(|| panic!("unary {t}"))]
}

fn shift(t: &str) -> ShiftOp {
    const ALL: [ShiftOp; 5] = [ShiftOp::Rol, ShiftOp::Ror, ShiftOp::Shl, ShiftOp::Shr, ShiftOp::Sar];
    ALL[SHIFT.iter().position(|c| *c == t).unwrap_or_else(|| panic!("shift {t}"))]
}

fn sse_op(t: &str) -> SseOp {
    const ALL: [SseOp; 7] =
        [SseOp::Sqrt, SseOp::Add, SseOp::Mul, SseOp::Sub, SseOp::Min, SseOp::Div, SseOp::Max];
    ALL[SSE.iter().position(|c| *c == t).unwrap_or_else(|| panic!("sse {t}"))]
}

fn plogic(t: &str) -> PLogic {
    const ALL: [PLogic; 4] = [PLogic::And, PLogic::Andn, PLogic::Or, PLogic::Xor];
    ALL[PLOG.iter().position(|c| *c == t).unwrap_or_else(|| panic!("plogic {t}"))]
}

pub fn int<T: std::str::FromStr>(t: &str) -> T {
    t.parse().unwrap_or_else(|_| panic!("number {t}"))
}

fn sym(t: &str) -> SymbolId {
    SymbolId(int(t.strip_prefix('s').unwrap_or_else(|| panic!("symbol {t}"))))
}

/// The steps another unit's generator adds to the scalar ones: `None` for a step that is none of
/// them.
pub type Ext = fn(&Run, &mut Asm, &[&str]) -> Option<Result<(), EncError>>;

pub struct Run {
    a: Asm,
    labels: Vec<Label>,
    /// Labels of another buffer: `L<n>` past the made ones.
    foreign: Vec<Label>,
    ext: Ext,
}

impl Run {
    pub fn label(&self, t: &str) -> Label {
        let n: usize = int(t.strip_prefix('L').unwrap_or_else(|| panic!("label {t}")));
        if n < self.labels.len() { self.labels[n] } else { self.foreign[n] }
    }

    pub fn mem(&self, t: &str) -> Mem {
        let p: Vec<&str> = t.split(':').collect();
        match p[0] {
            "m" => {
                let base = (p[1] != "-").then(|| gpr(p[1]));
                let scale = match p[3] {
                    "1" => Scale::S1,
                    "2" => Scale::S2,
                    "4" => Scale::S4,
                    "8" => Scale::S8,
                    s => panic!("scale {s}"),
                };
                let index = (p[2] != "-").then(|| (gpr(p[2]), scale));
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

    pub fn rm(&self, t: &str) -> Rm {
        if t.contains(':') { Rm::M(self.mem(t)) } else { Rm::R(gpr(t)) }
    }

    pub fn xrm(&self, t: &str) -> XRm {
        if t.contains(':') { XRm::M(self.mem(t)) } else { XRm::X(xmm(t)) }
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
            _ => {
                let mut a = std::mem::take(&mut self.a);
                let r = self.inst(&mut a, &t);
                self.a = a;
                r
            }
        }
    }

    fn inst(&self, a: &mut Asm, t: &[&str]) -> Result<(), EncError> {
        let r = |i: usize| gpr(t[i]);
        let x = |i: usize| xmm(t[i]);
        let s = |i: usize| size(t[i]);
        let p = |i: usize| prec(t[i]);
        let rm = |i: usize| self.rm(t[i]);
        let xrm = |i: usize| self.xrm(t[i]);
        let mem = |i: usize| self.mem(t[i]);
        let lab = |i: usize| self.label(t[i]);
        let n = |i: usize| int::<usize>(t[i]);
        match t[0] {
            "vexs" => a.set_vex_scalars(true),
            "nops" => {
                for _ in 0..n(1) {
                    a.nop();
                }
            }
            "align" => return a.align(int(t[1])),
            "raw" => {
                let h = t[1];
                let b: Vec<u8> =
                    (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect();
                a.raw(&b);
            }
            "line" => a.line(FileId(int(t[1])), int(t[2]), int(t[3])),
            "mov_rr" => a.mov_rr(s(1), r(2), r(3)),
            "mov_rm" => return a.mov_rm(s(1), r(2), mem(3)),
            "mov_mr" => return a.mov_mr(s(1), mem(2), r(3)),
            "mov_ri" => return a.mov_ri(s(1), r(2), int(t[3])),
            "mov_mi" => return a.mov_mi(s(1), mem(2), int(t[3])),
            "mov_r_sym" => a.mov_r_sym(r(1), sym(t[2]), int(t[3])),
            "lea" => return a.lea(s(1), r(2), mem(3)),
            "movzx" => return a.movzx(s(1), r(2), s(3), rm(4)),
            "movsx" => return a.movsx(s(1), r(2), s(3), rm(4)),
            "cmov" => return a.cmov(cond(t[1]), s(2), r(3), rm(4)),
            "alu_rr" => a.alu_rr(alu(t[1]), s(2), r(3), r(4)),
            "alu_rm" => return a.alu_rm(alu(t[1]), s(2), r(3), mem(4)),
            "alu_mr" => return a.alu_mr(alu(t[1]), s(2), mem(3), r(4)),
            "alu_ri" => return a.alu_ri(alu(t[1]), s(2), r(3), int(t[4])),
            "alu_mi" => return a.alu_mi(alu(t[1]), s(2), mem(3), int(t[4])),
            "test_rr" => a.test_rr(s(1), r(2), r(3)),
            "test_mr" => return a.test_mr(s(1), mem(2), r(3)),
            "test_ri" => return a.test_ri(s(1), rm(2), int(t[3])),
            "imul_rr" => return a.imul_rr(s(1), r(2), rm(3)),
            "imul_rri" => return a.imul_rri(s(1), r(2), rm(3), int(t[4])),
            "unary" => return a.unary(unary(t[1]), s(2), rm(3)),
            "shift_ri" => return a.shift_ri(shift(t[1]), s(2), rm(3), int(t[4])),
            "shift_cl" => return a.shift_cl(shift(t[1]), s(2), rm(3)),
            "setcc" => a.setcc(cond(t[1]), r(2)),
            "cqo" => a.cqo(),
            "cdq" => a.cdq(),
            "jcc" => return a.jcc(cond(t[1]), lab(2)),
            "jmp" => return a.jmp(lab(1)),
            "jmp_sym" => a.jmp_sym(sym(t[1])),
            "jmp_rm" => return a.jmp_rm(rm(1)),
            "call" => return a.call(lab(1)),
            "call_sym" => a.call_sym(sym(t[1])),
            "call_rm" => return a.call_rm(rm(1)),
            "push" => a.push(r(1)),
            "pop" => a.pop(r(1)),
            "push_i" => a.push_i(int(t[1])),
            "ret" => a.ret(),
            "leave" => a.leave(),
            "syscall" => a.syscall(),
            "ud2" => a.ud2(),
            "int3" => a.int3(),
            "nop" => a.nop(),
            "cpuid" => a.cpuid(),
            "xgetbv" => a.xgetbv(),
            "sse" => return a.sse(sse_op(t[1]), p(2), x(3), xrm(4)),
            "movs" => return a.movs(p(1), x(2), xrm(3)),
            "movs_store" => return a.movs_store(p(1), mem(2), x(3)),
            "ucomis" => return a.ucomis(p(1), x(2), xrm(3)),
            "comis" => return a.comis(p(1), x(2), xrm(3)),
            "cvtsi2s" => return a.cvtsi2s(p(1), x(2), s(3), rm(4)),
            "cvtts2si" => return a.cvtts2si(p(1), s(2), r(3), xrm(4)),
            "cvts2si" => return a.cvts2si(p(1), s(2), r(3), xrm(4)),
            "cvts2s" => return a.cvts2s(p(1), x(2), xrm(3)),
            "mov_xg" => return a.mov_xg(s(1), x(2), r(3)),
            "mov_gx" => return a.mov_gx(s(1), r(2), x(3)),
            "logic_p" => return a.logic_p(plogic(t[1]), p(2), x(3), xrm(4)),
            "bsr" => return a.bsr(s(1), r(2), rm(3)),
            "bsf" => return a.bsf(s(1), r(2), rm(3)),
            "fld" => return a.fld(p(1), mem(2)),
            "fstp" => return a.fstp(p(1), mem(2)),
            "fprem" => a.fprem(),
            "fnstsw_ax" => a.fnstsw_ax(),
            "fstp_st0" => a.fstp_st0(),
            "movaps" => a.movaps(x(1), x(2)),
            w => return (self.ext)(self, a, t).unwrap_or_else(|| panic!("step {w}")),
        }
        Ok(())
    }
}

/// The result text of one case.
fn run(case: &str) -> String {
    run_with(case, |_, _, _| None)
}

/// The result text of one case whose steps may also be those of `ext`.
pub fn run_with(case: &str, ext: Ext) -> String {
    let mut other = Asm::new();
    let foreign = (0..64).map(|_| other.new_label()).collect();
    let mut st = Run { a: Asm::new(), labels: Vec::new(), foreign, ext };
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

/// Memory operands of every addressing class: each base without displacement (RSP / R12 need a
/// SIB byte, RBP / R13 a displacement), displacements at the disp8 / disp32 edges, every index
/// register (RSP is rejected) and scale, index without base, absolute, and RIP-relative to a
/// label (bound, and unknown: `L9`) or a symbol.
pub fn mems_full() -> Vec<String> {
    let mut v = Vec::new();
    for b in REGS {
        v.push(format!("m:{b}:-:1:0"));
    }
    for b in ["rax", "rsp", "rbp", "r12", "r13", "r15"] {
        for d in [1, -1, 127, -128, 128, -129, i32::MAX, i32::MIN] {
            v.push(format!("m:{b}:-:1:{d}"));
        }
    }
    for i in REGS {
        v.push(format!("m:rax:{i}:1:0"));
    }
    for sc in [1, 2, 4, 8] {
        v.push(format!("m:rbx:rsi:{sc}:0"));
    }
    v.push("m:r9:r14:8:-8".into());
    for b in ["rbp", "r13", "rsp", "r12"] {
        for d in [0, 127, 128] {
            v.push(format!("m:{b}:rcx:2:{d}"));
        }
    }
    for d in [0, 4096, -1, i32::MIN] {
        v.push(format!("m:-:-:1:{d}"));
    }
    for m in ["m:-:r9:8:16", "m:-:rax:1:0", "m:-:rbp:4:-4", "m:-:r12:1:-128", "m:-:rsp:2:0"] {
        v.push(m.into());
    }
    for m in ["rl:0:0", "rl:0:-5", "rl:1:100", "rl:9:0", "rs:3:0", "rs:7:-12"] {
        v.push(m.into());
    }
    v
}

/// One memory operand per REX bit pattern and ModRM form, crossed with every register.
pub const MEMS_SMALL: [&str; 5] =
    ["m:rax:-:1:0", "m:r13:-:1:0", "m:rsp:r10:4:-128", "m:-:-:1:305419896", "rl:0:0"];

struct Cases {
    lines: Vec<String>,
}

impl Cases {
    /// Adds one case; a single instruction with a RIP-relative label operand gets two labels around it, `L0`
    /// bound before it and `L1` after it.
    fn add(&mut self, steps: String) {
        let steps = if steps.contains("rl:") && !steps.starts_with("labels") {
            format!("labels 2 ; bind L0 ; {steps} ; nops 2 ; bind L1")
        } else {
            steps
        };
        self.lines.push(steps);
    }

    /// `head REG MEM tail` over every register with the small memory set and two registers with
    /// the full one; `swap` puts the memory operand first.
    fn reg_mem(&mut self, head: &str, tail: &str, swap: bool, mems: &[String]) {
        let mut pairs: Vec<(String, String)> = Vec::new();
        for r in REGS {
            for m in MEMS_SMALL {
                pairs.push((r.into(), m.into()));
            }
        }
        for (k, m) in mems.iter().enumerate() {
            pairs.push(([("rcx"), ("r10")][k % 2].into(), m.clone()));
        }
        for (r, m) in pairs {
            let ops = if swap { format!("{m} {r}") } else { format!("{r} {m}") };
            self.add(format!("{head} {ops}{tail}").trim_end().to_string());
        }
    }

    /// `head RM tail` over every register and every memory operand.
    fn rm(&mut self, head: &str, tail: &str, mems: &[String]) {
        for r in REGS {
            self.add(format!("{head} {r}{tail}"));
        }
        for m in mems {
            self.add(format!("{head} {m}{tail}"));
        }
    }
}

fn cases() -> Vec<String> {
    let mf = mems_full();
    let ms: Vec<String> = MEMS_SMALL.iter().map(|s| s.to_string()).collect();
    let mut c = Cases { lines: Vec::new() };
    let small_pairs = [("rax", "rcx"), ("r9", "rsp"), ("rsi", "r15"), ("rbp", "rdi"), ("r12", "r13")];

    // moves
    for s in SIZES {
        for d in REGS {
            for r in REGS {
                c.add(format!("mov_rr {s} {d} {r}"));
            }
        }
        c.reg_mem(&format!("mov_rm {s}"), "", false, &mf);
        c.reg_mem(&format!("mov_mr {s}"), "", true, &mf);
        for r in ["rax", "rsp", "rdi", "r8", "r15"] {
            for i in IMMS {
                c.add(format!("mov_ri {s} {r} {i}"));
            }
        }
        for r in REGS {
            c.add(format!("mov_ri {s} {r} 100"));
            c.add(format!("mov_ri {s} {r} -2"));
        }
        for i in IMMS {
            for m in MEMS_SMALL {
                c.add(format!("mov_mi {s} {m} {i}"));
            }
        }
        for m in &mf {
            c.add(format!("mov_mi {s} {m} 7"));
        }
        c.reg_mem(&format!("lea {s}"), "", false, if s == "b" || s == "w" { &ms } else { &mf });
    }
    for r in REGS {
        for (sy, ad) in [(0, 0), (5, -8), (9, i64::MAX), (1, i64::MIN)] {
            c.add(format!("mov_r_sym {r} s{sy} {ad}"));
        }
    }
    for w in ["movzx", "movsx"] {
        for ds in SIZES {
            for fs in SIZES {
                for (d, src) in small_pairs {
                    c.add(format!("{w} {ds} {d} {fs} {src}"));
                }
                for d in ["rax", "r11"] {
                    for m in MEMS_SMALL {
                        c.add(format!("{w} {ds} {d} {fs} {m}"));
                    }
                }
                // byte sources that need a REX prefix, with and without other REX bits
                for src in ["rsp", "rbp", "rsi", "rdi", "rbx"] {
                    c.add(format!("{w} {ds} rax {fs} {src}"));
                    c.add(format!("{w} {ds} r8 {fs} {src}"));
                }
            }
        }
        for (ds, fs) in [("w", "b"), ("d", "b"), ("q", "b"), ("d", "w"), ("q", "w"), ("q", "d")] {
            for d in REGS {
                c.add(format!("{w} {ds} {d} {fs} rcx"));
                c.add(format!("{w} {ds} {d} {fs} r14"));
            }
            for (k, m) in mf.iter().enumerate() {
                let d = ["rdx", "r9"][k % 2];
                c.add(format!("{w} {ds} {d} {fs} {m}"));
            }
        }
    }
    for cc in CONDS {
        for s in SIZES {
            for (d, r) in small_pairs {
                c.add(format!("cmov {cc} {s} {d} {r}"));
            }
            c.add(format!("cmov {cc} {s} rdx m:r13:-:1:8"));
        }
    }
    for s in ["w", "d", "q"] {
        c.reg_mem(&format!("cmov l {s}"), "", false, &mf);
        for d in REGS {
            for r in REGS {
                c.add(format!("cmov g {s} {d} {r}"));
            }
        }
    }

    // integer ALU
    for s in SIZES {
        for d in REGS {
            for r in REGS {
                c.add(format!("alu_rr add {s} {d} {r}"));
                c.add(format!("test_rr {s} {d} {r}"));
            }
        }
        for op in ALU {
            for (d, r) in small_pairs {
                c.add(format!("alu_rr {op} {s} {d} {r}"));
            }
            for m in MEMS_SMALL {
                c.add(format!("alu_rm {op} {s} r9 {m}"));
                c.add(format!("alu_mr {op} {s} {m} rsi"));
            }
            for i in IMMS {
                c.add(format!("alu_ri {op} {s} rax {i}"));
            }
            for i in [1, 300, -1] {
                c.add(format!("alu_mi {op} {s} m:rbx:-:1:8 {i}"));
            }
        }
        c.reg_mem(&format!("alu_rm sub {s}"), "", false, &mf);
        c.reg_mem(&format!("alu_mr xor {s}"), "", true, &mf);
        for r in REGS {
            for i in [5, 1000, -200] {
                c.add(format!("alu_ri cmp {s} {r} {i}"));
            }
        }
        for i in IMMS {
            for m in MEMS_SMALL {
                c.add(format!("alu_mi and {s} {m} {i}"));
            }
            for r in ["rcx", "r12", "rdi"] {
                c.add(format!("test_ri {s} {r} {i}"));
            }
            c.add(format!("test_ri {s} m:r12:-:1:0 {i}"));
            c.add(format!("test_ri {s} rl:0:0 {i}"));
        }
        for i in [9, 1000] {
            for m in &mf {
                c.add(format!("alu_mi add {s} {m} {i}"));
            }
        }
        c.rm(&format!("test_ri {s}"), " 3", &mf);
        c.reg_mem(&format!("test_mr {s}"), "", true, &mf);
        for (d, r) in small_pairs {
            c.add(format!("imul_rr {s} {d} {r}"));
            for i in IMMS {
                c.add(format!("imul_rri {s} {d} {r} {i}"));
            }
        }
        c.reg_mem(&format!("imul_rr {s}"), "", false, &mf);
        for i in [3, 1000] {
            c.reg_mem(&format!("imul_rri {s}"), &format!(" {i}"), false, &ms);
        }
        for m in &mf {
            c.add(format!("imul_rri {s} r8 {m} -7"));
            c.add(format!("imul_rri {s} rbx {m} 70000"));
        }
        for op in UNARY {
            c.rm(&format!("unary {op} {s}"), "", &ms);
        }
        c.rm(&format!("unary idiv {s}"), "", &mf);
        for op in SHIFT {
            for i in [0u32, 1, 7, 8, 15, 16, 31, 32, 63, 64, 255] {
                c.add(format!("shift_ri {op} {s} rdx {i}"));
            }
            c.rm(&format!("shift_ri {op} {s}"), " 3", &ms);
            c.rm(&format!("shift_cl {op} {s}"), "", &ms);
        }
        c.rm(&format!("shift_ri sar {s}"), " 5", &mf);
        c.rm(&format!("shift_cl shl {s}"), "", &mf);
        for w in ["bsr", "bsf"] {
            for (d, r) in small_pairs {
                c.add(format!("{w} {s} {d} {r}"));
            }
            c.reg_mem(&format!("{w} {s}"), "", false, &mf);
        }
    }
    for cc in CONDS {
        for r in REGS {
            c.add(format!("setcc {cc} {r}"));
        }
    }
    for w in [
        "cqo",
        "cdq",
        "ret",
        "leave",
        "syscall",
        "ud2",
        "int3",
        "nop",
        "cpuid",
        "xgetbv",
        "fprem",
        "fnstsw_ax",
        "fstp_st0",
    ] {
        c.add(w.into());
    }

    // control flow
    for r in REGS {
        c.add(format!("push {r}"));
        c.add(format!("pop {r}"));
    }
    for i in [0i64, 1, -1, 127, 128, -128, -129, 32767, i32::MAX as i64, i32::MIN as i64] {
        c.add(format!("push_i {i}"));
    }
    for w in ["jmp_rm", "call_rm"] {
        c.rm(w, "", &mf);
    }
    for sy in [0, 4, 1_000_000] {
        c.add(format!("jmp_sym s{sy}"));
        c.add(format!("call_sym s{sy}"));
    }
    for cc in CONDS {
        c.add(format!("labels 1 ; jcc {cc} L0 ; bind L0"));
        c.add(format!("labels 1 ; bind L0 ; nops 3 ; jcc {cc} L0"));
    }
    for w in ["jmp", "call"] {
        c.add(format!("labels 1 ; {w} L0 ; bind L0"));
        c.add(format!("labels 1 ; bind L0 ; {w} L0"));
        c.add(format!("labels 1 ; {w} L1"));
        c.add(format!("labels 2 ; {w} L1 ; bind L0"));
    }
    c.add("labels 1 ; jcc e L5".into());
    // branches across the short-range edge: the field stays rel32 at every distance
    for n in [124, 125, 126, 127, 128, 129, 130] {
        c.add(format!("labels 1 ; jmp L0 ; nops {n} ; bind L0"));
        c.add(format!("labels 1 ; jcc ne L0 ; nops {n} ; bind L0"));
        c.add(format!("labels 1 ; bind L0 ; nops {n} ; jmp L0"));
        c.add(format!("labels 1 ; bind L0 ; nops {n} ; jcc b L0"));
        c.add(format!("labels 1 ; call L0 ; nops {n} ; bind L0"));
    }
    // chains whose distances depend on each other
    c.add(
        "labels 3 ; jmp L2 ; jcc e L1 ; nops 120 ; bind L1 ; jmp L0 ; nops 5 ; bind L2 ; jcc ne L1 ; bind L0"
            .into(),
    );
    c.add("labels 4 ; bind L0 ; jcc l L3 ; jmp L2 ; nops 127 ; bind L1 ; jcc g L0 ; nops 1 ; bind L2 ; jmp L1 ; bind L3 ; jmp L0".into());
    c.add(
        "labels 2 ; jmp L1 ; jmp L1 ; jmp L1 ; nops 126 ; bind L1 ; jmp L0 ; jmp L0 ; nops 128 ; bind L0"
            .into(),
    );
    c.add("labels 2 ; lea q rax rl:1:0 ; mov_rm d rcx rl:0:8 ; alu_mi cmp q rl:1:-3 1000 ; test_ri b rl:0:0 1 ; mov_mi w rl:1:0 -1 ; bind L0 ; nops 130 ; bind L1".into());
    // label errors
    c.add("labels 1 ; bind L0 ; bind L0".into());
    c.add("labels 1 ; bind L3".into());
    c.add("labels 2 ; jmp L0 ; bind L1".into());
    c.add("labels 2 ; bind L1 ; lea q rax rl:0:0".into());
    c.add("labels 2 ; bind L0 ; mov_rm q rax rl:5:0".into());
    c.add("labels 1".into());
    c.add("labels 0".into());
    // several labels never bound: `finish` names the one of the first fixup
    c.add("labels 3 ; jmp L1 ; call L0 ; jcc e L2 ; bind L2".into());
    c.add("labels 3 ; lea q rax rl:2:0 ; jmp L0 ; bind L1".into());
    // one step with two faults (a bad memory operand and a bad size or immediate): the first check wins
    for m in ["m:rax:rsp:1:0", "rl:9:0"] {
        for st in [
            "mov_mi q M 4294967296",
            "mov_mi b M 256",
            "alu_mi add w M 65536",
            "test_ri d M 4294967296",
            "imul_rri b rax M 1",
            "imul_rri w rax M 65536",
            "shift_ri shl d M 32",
            "lea w rax M",
            "cmov e b rax M",
            "movzx b rax b M",
            "movsx d rax q M",
            "imul_rr b rax M",
            "bsr b rax M",
            "bsf b rax M",
            "cvtsi2s f64 x0 w M",
            "cvtts2si f32 b rax M",
            "vexs ; cvts2si f64 w rax M",
        ] {
            c.add(st.replace('M', m));
        }
    }
    // alignment, raw bytes, line rows
    for al in [0u32, 1, 2, 3, 4, 8, 16, 32, 64, 4096, 8192, 12] {
        c.add(format!("align {al}"));
        c.add(format!("nops 5 ; align {al}"));
        c.add(format!("nops 16 ; align {al}"));
    }
    c.add("labels 1 ; jmp L0 ; align 16 ; bind L0 ; ret".into());
    c.add("raw 0f1f440000 ; ret ; raw 66".into());
    c.add("line 0 1 1 ; nop ; line 0 2 5 ; line 1 3 7 ; cqo ; line 2 9 0".into());
    c.add("line 0 1 1".into());
    c.add("nop ; line 0 4 2 ; ret ; line 0 4 3".into());

    // SSE2 scalar, legacy and VEX
    for vx in ["", "vexs ; "] {
        for op in SSE {
            for pr in PRECS {
                for (d, sx) in [("x0", "x1"), ("x9", "x2"), ("x3", "x12"), ("x15", "x8")] {
                    c.add(format!("{vx}sse {op} {pr} {d} {sx}"));
                }
                c.add(format!("{vx}sse {op} {pr} x4 m:rbp:-:1:-8"));
            }
        }
        for pr in PRECS {
            for d in 0..16 {
                for sx in [0, 7, 8, 15] {
                    c.add(format!("{vx}sse add {pr} x{d} x{sx}"));
                    c.add(format!("{vx}movs {pr} x{d} x{sx}"));
                    c.add(format!("{vx}ucomis {pr} x{d} x{sx}"));
                    c.add(format!("{vx}comis {pr} x{d} x{sx}"));
                    c.add(format!("{vx}cvts2s {pr} x{d} x{sx}"));
                    c.add(format!("{vx}movaps x{d} x{sx}"));
                }
            }
            for (k, m) in mf.iter().enumerate() {
                let d = ["x2", "x10"][k % 2];
                c.add(format!("{vx}sse mul {pr} {d} {m}"));
                c.add(format!("{vx}movs {pr} {d} {m}"));
                c.add(format!("{vx}movs_store {pr} {m} {d}"));
            }
            for m in MEMS_SMALL {
                for d in ["x1", "x14"] {
                    c.add(format!("{vx}ucomis {pr} {d} {m}"));
                    c.add(format!("{vx}comis {pr} {d} {m}"));
                    c.add(format!("{vx}cvts2s {pr} {d} {m}"));
                    c.add(format!("{vx}movs_store {pr} {m} {d}"));
                }
            }
            for s in SIZES {
                for (d, r) in [("x0", "rax"), ("x9", "rcx"), ("x3", "r11"), ("x12", "r14"), ("x6", "rsp")] {
                    c.add(format!("{vx}cvtsi2s {pr} {d} {s} {r}"));
                    c.add(format!("{vx}cvtts2si {pr} {s} {r} {d}"));
                    c.add(format!("{vx}cvts2si {pr} {s} {r} {d}"));
                }
                for m in MEMS_SMALL {
                    c.add(format!("{vx}cvtsi2s {pr} x5 {s} {m}"));
                    c.add(format!("{vx}cvtts2si {pr} {s} r13 {m}"));
                    c.add(format!("{vx}cvts2si {pr} {s} rdx {m}"));
                }
            }
            for op in PLOG {
                for (d, sx) in [("x0", "x1"), ("x9", "x2"), ("x3", "x12"), ("x15", "x8")] {
                    c.add(format!("{vx}logic_p {op} {pr} {d} {sx}"));
                }
                for m in MEMS_SMALL {
                    c.add(format!("{vx}logic_p {op} {pr} x7 {m}"));
                }
            }
        }
        for s in SIZES {
            for d in 0..16 {
                for r in ["rax", "rdi", "r8", "r15"] {
                    c.add(format!("{vx}mov_xg {s} x{d} {r}"));
                    c.add(format!("{vx}mov_gx {s} {r} x{d}"));
                }
            }
        }
        c.add(format!("{vx}movs f64 x1 x2 ; movs f32 x3 m:rax:-:1:0 ; sse sqrt f64 x4 x4"));
    }
    for pr in PRECS {
        for m in &mf {
            c.add(format!("fld {pr} {m}"));
            c.add(format!("fstp {pr} {m}"));
        }
    }
    c.lines
}

#[test]
#[ignore]
fn write_scalar_goldens() {
    let Ok(out) = std::env::var("STAVE_X64ENC_GOLD") else {
        panic!("set STAVE_X64ENC_GOLD");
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
