//! Golden cases of the scalar and scalar-FP A64 encoder (`enc/mod.rs`, `enc/imm.rs`,
//! `enc/inst.rs`) for the stage1 port (`stage1/a64`), which reads the same file, encodes each
//! case, and compares. Ignored: the gate runs it.
//!
//! `STAVE_A64ENC_GOLD`: the output file. One line per case, `STEPS => RESULT`:
//! - STEPS: steps separated by ` ; `, each a word and its operands separated by one space:
//!   - control/helpers: `labels N`, `bind L<n>`, `long_branches 0|1`, `nops N`, `word HEX8`,
//!     `line FILE LINE COLUMN`, `try STEP...`, `enc_logical IMM64 WIDTH`,
//!     `dec_logical N IMMR IMMS WIDTH`, `enc_fp8 BITS64`;
//!   - instructions: the `Asm` method names in `enc/inst.rs`.
//! - Operands: registers `x0`..`x30`, `sp`, `xzr`; SIMD/FP registers `v0`..`v31`; widths `w x`;
//!   scalar FP precisions `s d`; vector sizes `s d q`; memory sizes `b h w x`; extensions `b h w`;
//!   index extensions `lsl uxtw sxtw sxtx`; conditions `eq ne hs lo mi pl vs vc hi ls ge lt gt le
//!   al nv`; enum operations by lower-case variant name; unsigned `u64` / signed `i64` decimal
//!   integers (`f64` operands passed as `u64` IEEE-754 bit patterns); labels `L<n>` (a label not
//!   made by `labels` is one of another buffer); symbols `s<n>`; addresses `off:BASE:OFF`,
//!   `pre:BASE:OFF`, `post:BASE:OFF`, `idx:BASE:INDEX:EXT:0|1`.
//! - RESULT: `!` and the error's text when a step or `finish` fails; else the code in lower-case
//!   hex (`-` when empty), then ` r:OFFSET:KIND:SYMBOL:ADDEND` per relocation, and
//!   ` l:OFFSET:FILE:LINE:COLUMN` per line row.

use std::collections::HashSet;
use std::fmt::{Debug, Write as _};

use stave_codegen_a64::enc::{
    AddSub, Addr, Asm, Cond, EncError, Ext, FcvtRound, Fp, FpBin, FpFma, FpUn, IdxExt, Label, Logic,
    MemSize, Reg, Shift, VReg, VecSize, Width, decode_logical, encode_fp8, encode_logical,
};
use stave_obj::{FileId, RelocKind, SymbolId};

pub const REGS: [&str; 33] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15",
    "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27", "x28", "x29", "x30",
    "sp", "xzr",
];
const REGS_SAMPLE: [&str; 11] = ["x0", "x1", "x7", "x8", "x15", "x16", "x17", "x29", "x30", "sp", "xzr"];
const VREGS_SAMPLE: [&str; 8] = ["v0", "v1", "v7", "v8", "v15", "v16", "v30", "v31"];
const WIDTHS: [&str; 2] = ["w", "x"];
const FPS: [&str; 2] = ["s", "d"];
const VECSIZES: [&str; 3] = ["s", "d", "q"];
const MEMSIZES: [&str; 4] = ["b", "h", "w", "x"];
const EXTS: [&str; 3] = ["b", "h", "w"];
const IDXEXTS: [&str; 4] = ["lsl", "uxtw", "sxtw", "sxtx"];
const CONDS: [Cond; 16] = Cond::ALL;
const ADDSUBS: [AddSub; 4] = [AddSub::Add, AddSub::Adds, AddSub::Sub, AddSub::Subs];
const LOGICS: [Logic; 8] =
    [Logic::And, Logic::Orr, Logic::Eor, Logic::Ands, Logic::Bic, Logic::Orn, Logic::Eon, Logic::Bics];
const SHIFTS: [Shift; 4] = [Shift::Lsl, Shift::Lsr, Shift::Asr, Shift::Ror];
const FP_BINS: [FpBin; 9] = [
    FpBin::Mul,
    FpBin::Div,
    FpBin::Add,
    FpBin::Sub,
    FpBin::Max,
    FpBin::Min,
    FpBin::MaxNm,
    FpBin::MinNm,
    FpBin::Nmul,
];
const FP_UNS: [FpUn; 10] = [
    FpUn::Abs,
    FpUn::Neg,
    FpUn::Sqrt,
    FpUn::RintN,
    FpUn::RintP,
    FpUn::RintM,
    FpUn::RintZ,
    FpUn::RintA,
    FpUn::RintX,
    FpUn::RintI,
];
const FP_FMAS: [FpFma; 4] = [FpFma::Madd, FpFma::Msub, FpFma::Nmadd, FpFma::Nmsub];
const FCVT_RNDS: [FcvtRound; 10] = [
    FcvtRound::Ns,
    FcvtRound::Nu,
    FcvtRound::As,
    FcvtRound::Au,
    FcvtRound::Ps,
    FcvtRound::Pu,
    FcvtRound::Ms,
    FcvtRound::Mu,
    FcvtRound::Zs,
    FcvtRound::Zu,
];

pub fn name<T: Debug>(o: T) -> String {
    format!("{o:?}").to_lowercase()
}

pub fn find_op<T: Copy + Debug>(all: &[T], t: &str) -> T {
    *all.iter().find(|o| name(**o) == t).unwrap_or_else(|| panic!("operation {t}"))
}

pub fn reg(t: &str) -> Reg {
    match t {
        "sp" => Reg::SP,
        "xzr" | "wzr" => Reg::ZR,
        _ => t
            .strip_prefix('x')
            .and_then(|n| n.parse::<u8>().ok())
            .and_then(Reg::x)
            .unwrap_or_else(|| panic!("register {t}")),
    }
}

pub fn vreg(t: &str) -> VReg {
    t.strip_prefix('v')
        .and_then(|n| n.parse::<u8>().ok())
        .and_then(VReg::new)
        .unwrap_or_else(|| panic!("vreg {t}"))
}

pub fn width(t: &str) -> Width {
    match t {
        "w" => Width::W,
        "x" => Width::X,
        _ => panic!("width {t}"),
    }
}

pub fn fp(t: &str) -> Fp {
    match t {
        "s" => Fp::S,
        "d" => Fp::D,
        _ => panic!("fp {t}"),
    }
}

pub fn vec_size(t: &str) -> VecSize {
    match t {
        "s" => VecSize::S,
        "d" => VecSize::D,
        "q" => VecSize::Q,
        _ => panic!("vec_size {t}"),
    }
}

fn mem_size(t: &str) -> MemSize {
    match t {
        "b" => MemSize::B,
        "h" => MemSize::H,
        "w" => MemSize::W,
        "x" => MemSize::X,
        _ => panic!("mem_size {t}"),
    }
}

fn ext_size(t: &str) -> Ext {
    match t {
        "b" => Ext::B,
        "h" => Ext::H,
        "w" => Ext::W,
        _ => panic!("ext {t}"),
    }
}

fn idx_ext(t: &str) -> IdxExt {
    match t {
        "lsl" => IdxExt::Lsl,
        "uxtw" => IdxExt::Uxtw,
        "sxtw" => IdxExt::Sxtw,
        "sxtx" => IdxExt::Sxtx,
        _ => panic!("idx_ext {t}"),
    }
}

pub fn fcvt_round(t: &str) -> FcvtRound {
    find_op(&FCVT_RNDS, t)
}

pub fn int<T: std::str::FromStr>(t: &str) -> T {
    t.parse().unwrap_or_else(|_| panic!("number {t}"))
}

fn sym(t: &str) -> SymbolId {
    SymbolId(int(t.strip_prefix('s').unwrap_or_else(|| panic!("symbol {t}"))))
}

pub fn addr(t: &str) -> Addr {
    let p: Vec<&str> = t.split(':').collect();
    match p[0] {
        "off" if p.len() == 3 => Addr::Off(reg(p[1]), int(p[2])),
        "pre" if p.len() == 3 => Addr::Pre(reg(p[1]), int(p[2])),
        "post" if p.len() == 3 => Addr::Post(reg(p[1]), int(p[2])),
        "idx" if p.len() == 5 => {
            let scaled = match p[4] {
                "0" => false,
                "1" => true,
                s => panic!("scaled {s}"),
            };
            Addr::Idx { base: reg(p[1]), index: reg(p[2]), ext: idx_ext(p[3]), scaled }
        }
        _ => panic!("addr {t}"),
    }
}

/// The steps another unit's generator adds to the scalar ones: `None` for a step that is none of
/// them.
pub type ExtStep = fn(&Run, &mut Asm, &[&str]) -> Option<Result<(), EncError>>;

pub struct Run {
    a: Asm,
    labels: Vec<Label>,
    /// Labels of another buffer: `L<n>` past the made ones.
    foreign: Vec<Label>,
    ext: ExtStep,
}

impl Run {
    fn label(&self, t: &str) -> Label {
        let n: usize = int(t.strip_prefix('L').unwrap_or_else(|| panic!("label {t}")));
        if n < self.labels.len() { self.labels[n] } else { self.foreign[n] }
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
        let r = |i: usize| reg(t[i]);
        let vr = |i: usize| vreg(t[i]);
        let w = |i: usize| width(t[i]);
        let f = |i: usize| fp(t[i]);
        let vs = |i: usize| vec_size(t[i]);
        let ms = |i: usize| mem_size(t[i]);
        let lab = |i: usize| self.label(t[i]);
        match t[0] {
            "try" => {
                assert!(t.len() > 1, "empty try");
                let _ = self.inst(a, &t[1..]);
            }
            "long_branches" => match t[1] {
                "0" => a.set_long_branches(false),
                "1" => a.set_long_branches(true),
                x => panic!("long_branches {x}"),
            },
            "nops" => {
                for _ in 0..int::<usize>(t[1]) {
                    a.nop();
                }
            }
            "word" => {
                let word = u32::from_str_radix(t[1], 16).unwrap_or_else(|_| panic!("word {}", t[1]));
                a.word(word);
            }
            "line" => a.line(FileId(int(t[1])), int(t[2]), int(t[3])),
            "enc_logical" => {
                let out = match encode_logical(int(t[1]), int(t[2])) {
                    Some((n, immr, imms)) => (n << 16) | (immr << 8) | imms,
                    None => u32::MAX,
                };
                a.word(out);
            }
            "dec_logical" => match decode_logical(int(t[1]), int(t[2]), int(t[3]), int(t[4])) {
                Some(v) => {
                    a.word(1);
                    a.word(v as u32);
                    a.word((v >> 32) as u32);
                }
                None => {
                    a.word(0);
                    a.word(0);
                    a.word(0);
                }
            },
            "enc_fp8" => {
                let out = encode_fp8(f64::from_bits(int(t[1]))).unwrap_or(u32::MAX);
                a.word(out);
            }
            "movz" => return a.movz(w(1), r(2), int(t[3]), int(t[4])),
            "movn" => return a.movn(w(1), r(2), int(t[3]), int(t[4])),
            "movk" => return a.movk(w(1), r(2), int(t[3]), int(t[4])),
            "mov_imm" => return a.mov_imm(w(1), r(2), int(t[3])),
            "mov" => return a.mov(w(1), r(2), r(3)),
            "addsub_imm" => return a.addsub_imm(find_op(&ADDSUBS, t[1]), w(2), r(3), r(4), int(t[5])),
            "addsub_reg" => {
                return a.addsub_reg(
                    find_op(&ADDSUBS, t[1]),
                    w(2),
                    r(3),
                    r(4),
                    r(5),
                    find_op(&SHIFTS, t[6]),
                    int(t[7]),
                );
            }
            "add" => return a.add(w(1), r(2), r(3), r(4)),
            "sub" => return a.sub(w(1), r(2), r(3), r(4)),
            "cmp" => return a.cmp(w(1), r(2), r(3)),
            "cmp_imm" => return a.cmp_imm(w(1), r(2), int(t[3])),
            "cmn_imm" => return a.cmn_imm(w(1), r(2), int(t[3])),
            "neg" => return a.neg(w(1), r(2), r(3)),
            "logic_reg" => {
                return a.logic_reg(
                    find_op(&LOGICS, t[1]),
                    w(2),
                    r(3),
                    r(4),
                    r(5),
                    find_op(&SHIFTS, t[6]),
                    int(t[7]),
                );
            }
            "logic_imm" => return a.logic_imm(find_op(&LOGICS, t[1]), w(2), r(3), r(4), int(t[5])),
            "mvn" => return a.mvn(w(1), r(2), r(3)),
            "tst" => return a.tst(w(1), r(2), r(3)),
            "tst_imm" => return a.tst_imm(w(1), r(2), int(t[3])),
            "shift_reg" => return a.shift_reg(find_op(&SHIFTS, t[1]), w(2), r(3), r(4), r(5)),
            "sbfm" => return a.sbfm(w(1), r(2), r(3), int(t[4]), int(t[5])),
            "ubfm" => return a.ubfm(w(1), r(2), r(3), int(t[4]), int(t[5])),
            "shift_imm" => return a.shift_imm(find_op(&SHIFTS, t[1]), w(2), r(3), r(4), int(t[5])),
            "sxt" => return a.sxt(w(1), r(2), r(3), ext_size(t[4])),
            "uxt" => return a.uxt(r(1), r(2), ext_size(t[3])),
            "madd" => return a.madd(w(1), r(2), r(3), r(4), r(5)),
            "msub" => return a.msub(w(1), r(2), r(3), r(4), r(5)),
            "mul" => return a.mul(w(1), r(2), r(3), r(4)),
            "smulh" => return a.smulh(r(1), r(2), r(3)),
            "umulh" => return a.umulh(r(1), r(2), r(3)),
            "smull" => return a.smull(r(1), r(2), r(3)),
            "umull" => return a.umull(r(1), r(2), r(3)),
            "udiv" => return a.udiv(w(1), r(2), r(3), r(4)),
            "sdiv" => return a.sdiv(w(1), r(2), r(3), r(4)),
            "csel" => return a.csel(w(1), r(2), r(3), r(4), find_op(&CONDS, t[5])),
            "csinc" => return a.csinc(w(1), r(2), r(3), r(4), find_op(&CONDS, t[5])),
            "csinv" => return a.csinv(w(1), r(2), r(3), r(4), find_op(&CONDS, t[5])),
            "csneg" => return a.csneg(w(1), r(2), r(3), r(4), find_op(&CONDS, t[5])),
            "cset" => return a.cset(w(1), r(2), find_op(&CONDS, t[3])),
            "csetm" => return a.csetm(w(1), r(2), find_op(&CONDS, t[3])),
            "ccmp" => return a.ccmp(w(1), r(2), r(3), int(t[4]), find_op(&CONDS, t[5])),
            "ccmp_imm" => return a.ccmp_imm(w(1), r(2), int(t[3]), int(t[4]), find_op(&CONDS, t[5])),
            "ccmn" => return a.ccmn(w(1), r(2), r(3), int(t[4]), find_op(&CONDS, t[5])),
            "b" => return a.b(lab(1)),
            "bl" => return a.bl(lab(1)),
            "b_cond" => return a.b_cond(find_op(&CONDS, t[1]), lab(2)),
            "cbz" => return a.cbz(w(1), r(2), lab(3)),
            "cbnz" => return a.cbnz(w(1), r(2), lab(3)),
            "tbz" => return a.tbz(r(1), int(t[2]), lab(3)),
            "tbnz" => return a.tbnz(r(1), int(t[2]), lab(3)),
            "bl_sym" => a.bl_sym(sym(t[1])),
            "b_sym" => a.b_sym(sym(t[1])),
            "br" => return a.br(r(1)),
            "blr" => return a.blr(r(1)),
            "ret" => a.ret(),
            "ret_reg" => return a.ret_reg(r(1)),
            "adr" => return a.adr(r(1), lab(2)),
            "adrp_sym" => return a.adrp_sym(r(1), sym(t[2]), int(t[3])),
            "add_lo12_sym" => return a.add_lo12_sym(r(1), r(2), sym(t[3]), int(t[4])),
            "addr_of_sym" => return a.addr_of_sym(r(1), sym(t[2]), int(t[3])),
            "ldr_lo12_sym" => return a.ldr_lo12_sym(ms(1), r(2), r(3), sym(t[4]), int(t[5])),
            "ldr" => return a.ldr(ms(1), r(2), addr(t[3])),
            "ldrs" => return a.ldrs(ms(1), w(2), r(3), addr(t[4])),
            "str" => return a.str(ms(1), r(2), addr(t[3])),
            "ldr_fp" => return a.ldr_fp(vs(1), vr(2), addr(t[3])),
            "str_fp" => return a.str_fp(vs(1), vr(2), addr(t[3])),
            "ldr_lit" => return a.ldr_lit(w(1), r(2), lab(3)),
            "ldr_fp_lit" => return a.ldr_fp_lit(vs(1), vr(2), lab(3)),
            "ldp" => return a.ldp(w(1), r(2), r(3), addr(t[4])),
            "stp" => return a.stp(w(1), r(2), r(3), addr(t[4])),
            "ldp_fp" => return a.ldp_fp(vs(1), vr(2), vr(3), addr(t[4])),
            "stp_fp" => return a.stp_fp(vs(1), vr(2), vr(3), addr(t[4])),
            "svc" => a.svc(int(t[1])),
            "brk" => a.brk(int(t[1])),
            "udf" => a.udf(int(t[1])),
            "nop" => a.nop(),
            "fmov" => a.fmov(f(1), vr(2), vr(3)),
            "fmov_to_gpr" => return a.fmov_to_gpr(f(1), r(2), vr(3)),
            "fmov_from_gpr" => return a.fmov_from_gpr(f(1), vr(2), r(3)),
            "fmov_imm" => return a.fmov_imm(f(1), vr(2), f64::from_bits(int(t[3]))),
            "fp_bin" => a.fp_bin(find_op(&FP_BINS, t[1]), f(2), vr(3), vr(4), vr(5)),
            "fp_un" => a.fp_un(find_op(&FP_UNS, t[1]), f(2), vr(3), vr(4)),
            "fcvt" => return a.fcvt(f(1), vr(2), f(3), vr(4)),
            "fcvt_to_f16" => a.fcvt_to_f16(vr(1), f(2), vr(3)),
            "fcvt_from_f16" => a.fcvt_from_f16(f(1), vr(2), vr(3)),
            "fcmp" => a.fcmp(f(1), vr(2), vr(3)),
            "fcmp_zero" => a.fcmp_zero(f(1), vr(2)),
            "fcmpe" => a.fcmpe(f(1), vr(2), vr(3)),
            "fcsel" => a.fcsel(f(1), vr(2), vr(3), vr(4), find_op(&CONDS, t[5])),
            "fma" => a.fma(find_op(&FP_FMAS, t[1]), f(2), vr(3), vr(4), vr(5), vr(6)),
            "scvtf" => return a.scvtf(f(1), vr(2), w(3), r(4)),
            "ucvtf" => return a.ucvtf(f(1), vr(2), w(3), r(4)),
            "fcvt_int" => return a.fcvt_int(fcvt_round(t[1]), w(2), r(3), f(4), vr(5)),
            "fcvtzs" => return a.fcvtzs(w(1), r(2), f(3), vr(4)),
            "fcvtzu" => return a.fcvtzu(w(1), r(2), f(3), vr(4)),
            "rbit" => return a.rbit(w(1), r(2), r(3)),
            "clz" => return a.clz(w(1), r(2), r(3)),
            "cnt_8b" => a.cnt_8b(vr(1), vr(2)),
            "addv_8b" => a.addv_8b(vr(1), vr(2)),
            w => return (self.ext)(self, a, t).unwrap_or_else(|| panic!("step {w}")),
        }
        Ok(())
    }
}

fn run(case: &str) -> String {
    run_with(case, |_, _, _| None)
}

/// The result text of one case whose steps may also include those of `ext`.
pub fn run_with(case: &str, ext: ExtStep) -> String {
    let mut other = Asm::new();
    let foreign = (0..64).map(|_| other.new_label()).collect();
    let mut st = Run { a: Asm::new(), labels: Vec::new(), foreign, ext };
    for s in case.split(" ; ") {
        if let Err(e) = st.step(s) {
            return format!("!{e}");
        }
    }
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
        match r.kind {
            RelocKind::A64Branch26 => write!(o, " r:{}:a64_branch26:{}:{}", r.offset, r.sym.0, r.addend),
            RelocKind::A64AdrPage21 => write!(o, " r:{}:a64_adr_page21:{}:{}", r.offset, r.sym.0, r.addend),
            RelocKind::A64AddLo12 => write!(o, " r:{}:a64_add_lo12:{}:{}", r.offset, r.sym.0, r.addend),
            RelocKind::A64LdstLo12 { shift } => {
                write!(o, " r:{}:a64_ldst_lo12_{shift}:{}:{}", r.offset, r.sym.0, r.addend)
            }
            RelocKind::Abs64 => write!(o, " r:{}:abs64:{}:{}", r.offset, r.sym.0, r.addend),
            RelocKind::Abs64Body => write!(o, " r:{}:abs64_body:{}:{}", r.offset, r.sym.0, r.addend),
            k => panic!("reloc kind {k:?}"),
        }
        .unwrap();
    }
    for l in &fc.lines {
        write!(o, " l:{}:{}:{}:{}", l.offset, l.file.0, l.line, l.column).unwrap();
    }
    o
}

// ---- deterministic case generator ----

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    pub fn reg_any(&mut self) -> &'static str {
        REGS[self.below(REGS.len() as u64) as usize]
    }

    fn reg_gpr(&mut self) -> &'static str {
        REGS[self.below(31) as usize]
    }

    fn reg_sp(&mut self) -> &'static str {
        if self.below(6) == 0 { "sp" } else { self.reg_gpr() }
    }

    pub fn vreg(&mut self) -> String {
        format!("v{}", self.below(32))
    }

    pub fn width(&mut self) -> &'static str {
        WIDTHS[self.below(2) as usize]
    }

    fn bitmask(&mut self, bits: u32) -> u64 {
        let esize = [2u32, 4, 8, 16, 32, 64][self.below(if bits == 32 { 5 } else { 6 }) as usize];
        let ones = 1 + self.below(u64::from(esize - 1)) as u32;
        let rot = self.below(u64::from(esize)) as u32;
        let mask = if esize == 64 { u64::MAX } else { (1u64 << esize) - 1 };
        let run = (1u64 << ones) - 1;
        let elt = if rot == 0 { run } else { ((run >> rot) | (run << (esize - rot))) & mask };
        let mut v = 0u64;
        let mut i = 0;
        while i < bits {
            v |= elt << i;
            i += esize;
        }
        v
    }
}

struct Cases {
    lines: Vec<String>,
}

impl Cases {
    fn add(&mut self, steps: String) {
        self.lines.push(steps);
    }
}

fn imm_cases(c: &mut Cases) {
    let mut r = Rng::new(0xa641_0001_5eed_0001);
    let edge_masks: [u64; 18] = [
        0,
        1,
        2,
        0xff,
        0x1234,
        0x5555_5555_5555_5555,
        0xaaaa_aaaa_aaaa_aaaa,
        0xffff_fff0,
        0xffff_ffff,
        0x1_0000_00ff,
        0x8000_0000_0000_0000,
        0x00ff_ffff_ffff_ff00,
        !0xfu64,
        !0u64 - 1,
        u64::MAX,
        0x0f0f_0f0f_0f0f_0f0f,
        0x0001_0001_0001_0001,
        0xdead_beef_cafe_babe,
    ];
    for &w in &[16u32, 32, 64] {
        for &m in &edge_masks {
            c.add(format!("enc_logical {m} {w}"));
        }
    }
    for _ in 0..450 {
        let wide = r.below(2) == 0;
        let bits = if wide { 64 } else { 32 };
        let raw = if wide { r.next() } else { r.next() & 0xffff_ffff };
        c.add(format!("enc_logical {raw} {bits}"));
        let mask = r.bitmask(bits);
        c.add(format!("enc_logical {mask} {bits}"));
        if let Some((n, immr, imms)) = encode_logical(mask, bits) {
            c.add(format!("dec_logical {n} {immr} {imms} {bits}"));
        }
    }
    for (n, r_b, s_b, w) in
        [(0, 0, 0, 32), (1, 0, 7, 32), (0, 0, 63, 64), (1, 0, 63, 64), (0, 0, 0x3f, 64), (0, 5, 0x3c, 64)]
    {
        c.add(format!("dec_logical {n} {r_b} {s_b} {w}"));
    }
    for v in [
        0.0f64,
        -0.0,
        1.0,
        2.0,
        -0.5,
        0.125,
        31.0,
        -31.0,
        0.1,
        32.0,
        -32.0,
        f64::MIN_POSITIVE,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ] {
        c.add(format!("enc_fp8 {}", v.to_bits()));
    }
    for _ in 0..100 {
        let bits = r.next();
        c.add(format!("enc_fp8 {bits}"));
    }
}

fn move_cases(c: &mut Cases) {
    let mut r = Rng::new(0xa641_0002_5eed_0002);
    for w in WIDTHS {
        for &d in &REGS {
            for &n in &["x0", "x1", "x17", "x30", "sp", "xzr"] {
                c.add(format!("mov {w} {d} {n}"));
            }
        }
        for d in REGS_SAMPLE {
            for n in REGS_SAMPLE {
                c.add(format!("mov {w} {d} {n}"));
            }
        }
        for op in ["movz", "movn", "movk"] {
            for &d in &["x0", "x15", "x30", "sp", "xzr"] {
                for &sh in &[0u32, 8, 16, 32, 48, 64] {
                    for &imm in &[0u64, 1, 0x1234, 0xffff, 0x1_0000] {
                        c.add(format!("{op} {w} {d} {imm} {sh}"));
                    }
                }
            }
            for &d in &REGS {
                c.add(format!("{op} {w} {d} 4660 0"));
                c.add(format!("{op} {w} {d} 65535 16"));
            }
        }
        let edge_vals: [u64; 18] = [
            0,
            1,
            0x1234,
            0xffff,
            0x1_0000,
            0x0001_0002,
            0xffff_1234,
            0xffff_fff0,
            0xffff_ffff,
            0x1_0000_0000,
            0x5555_5555_5555_5555,
            0x0f0f_0f0f_0f0f_0f0f,
            0x1234_5678_9abc_def0,
            0xffff_ffff_ffff_1234,
            0xffff_ffff_ffff_ffff,
            0x8000_0000_0000_0000,
            0x0000_ffff_0000_ffff,
            0xdead_0000_beef_ffff,
        ];
        for &d in &["x0", "x1", "x9", "x17", "x30", "sp", "xzr"] {
            for &v in &edge_vals {
                c.add(format!("mov_imm {w} {d} {v}"));
            }
        }
        for _ in 0..500 {
            let v = match r.below(4) {
                0 => r.next(),
                1 => r.next() & 0xffff_0000_ffff,
                2 => !(r.next() & 0xffff_0000),
                _ => r.next() >> (r.next() % 64),
            };
            let v = if w == "w" { v & 0xffff_ffff } else { v };
            let d = if r.below(8) == 0 { "xzr" } else { r.reg_gpr() };
            c.add(format!("mov_imm {w} {d} {v}"));
        }
    }
}

fn addsub_cases(c: &mut Cases) {
    let pairs = [
        ("x0", "x1"),
        ("x0", "sp"),
        ("sp", "sp"),
        ("sp", "xzr"),
        ("xzr", "sp"),
        ("xzr", "x1"),
        ("x17", "x29"),
        ("x30", "x0"),
    ];
    let triples = [
        ("x0", "x1", "x2"),
        ("x0", "sp", "x17"),
        ("sp", "sp", "x17"),
        ("sp", "x1", "x2"),
        ("x0", "x1", "sp"),
        ("xzr", "x1", "x2"),
        ("x0", "xzr", "x2"),
        ("x0", "x1", "xzr"),
    ];
    let imms: [u64; 13] =
        [0, 1, 5, 4095, 4096, 4097, 8192, 0xfff_000, 0x100_0000, 0x1001, 1 << 24, 0xdead, u64::MAX];
    for w in WIDTHS {
        for op in ADDSUBS {
            let opn = name(op);
            for (d, n) in pairs {
                for &imm in &imms {
                    c.add(format!("addsub_imm {opn} {w} {d} {n} {imm}"));
                }
            }
            for (d, n, m) in triples {
                for sh in SHIFTS {
                    let shn = name(sh);
                    for &amt in &[0u32, 1, 3, 4, 5, 31, 32, 63, 64] {
                        c.add(format!("addsub_reg {opn} {w} {d} {n} {m} {shn} {amt}"));
                    }
                }
            }
        }
        for &d in &REGS {
            c.add(format!("add {w} {d} x1 x2"));
            c.add(format!("sub {w} x0 {d} x2"));
            c.add(format!("cmp {w} {d} x1"));
            c.add(format!("neg {w} {d} x3"));
            c.add(format!("cmp_imm {w} {d} 4095"));
            c.add(format!("cmn_imm {w} {d} 4096"));
        }
        for &imm in &[0u64, 1, 4095, 4096, 4097, 1 << 24] {
            for &n in &["x0", "sp", "xzr"] {
                c.add(format!("cmp_imm {w} {n} {imm}"));
                c.add(format!("cmn_imm {w} {n} {imm}"));
            }
        }
    }
}

fn logic_shift_cases(c: &mut Cases) {
    let triples = [
        ("x0", "x1", "x2"),
        ("x15", "x16", "x17"),
        ("x29", "x30", "xzr"),
        ("sp", "x1", "x2"),
        ("x0", "sp", "x2"),
        ("x0", "x1", "sp"),
    ];
    let pairs = [("x0", "x1"), ("sp", "x1"), ("x0", "sp"), ("xzr", "x1"), ("x0", "xzr"), ("x30", "x29")];
    let imm_vals: [u64; 14] = [
        0,
        1,
        0xff,
        0x1234,
        0xffff_fff0,
        0xffff_ffff,
        0x1_0000_0000,
        0x5555_5555_5555_5555,
        0x8000_0000_0000_0000,
        !0xfu64,
        u64::MAX,
        0x00ff_00ff_00ff_00ff,
        0x8000_0001,
        0x0f0f_0f0f_0f0f_0f0f,
    ];
    for w in WIDTHS {
        for op in LOGICS {
            let opn = name(op);
            for (d, n, m) in triples {
                for sh in SHIFTS {
                    let shn = name(sh);
                    for &amt in &[0u32, 4, 31, 32, 63, 64] {
                        c.add(format!("logic_reg {opn} {w} {d} {n} {m} {shn} {amt}"));
                    }
                }
            }
            for (d, n) in pairs {
                for &imm in &imm_vals {
                    c.add(format!("logic_imm {opn} {w} {d} {n} {imm}"));
                }
            }
        }
        for &d in &REGS {
            c.add(format!("mvn {w} {d} x1"));
            c.add(format!("tst {w} {d} x2"));
            c.add(format!("tst_imm {w} {d} 255"));
        }
        for sh in SHIFTS {
            let shn = name(sh);
            for (d, n, m) in triples {
                c.add(format!("shift_reg {shn} {w} {d} {n} {m}"));
            }
            for (d, n) in &[("x0", "x1"), ("x30", "xzr"), ("sp", "x1"), ("x0", "sp")] {
                for &amt in &[0u32, 1, 3, 8, 31, 32, 63, 64, 255] {
                    c.add(format!("shift_imm {shn} {w} {d} {n} {amt}"));
                }
            }
        }
        for op in ["sbfm", "ubfm"] {
            for (d, n) in &[("x0", "x1"), ("sp", "x1"), ("x0", "xzr"), ("xzr", "x2")] {
                for &immr in &[0u32, 4, 31, 32, 63, 64] {
                    for &imms in &[0u32, 7, 11, 15, 31, 32, 63, 64] {
                        c.add(format!("{op} {w} {d} {n} {immr} {imms}"));
                    }
                }
            }
        }
        for e in EXTS {
            for (d, n) in pairs {
                c.add(format!("sxt {w} {d} {n} {e}"));
            }
        }
    }
    for e in EXTS {
        for (d, n) in pairs {
            c.add(format!("uxt {d} {n} {e}"));
        }
    }
}

fn mul_div_cond_cases(c: &mut Cases) {
    let triples = [
        ("x0", "x1", "x2"),
        ("x15", "x16", "x17"),
        ("x29", "x30", "xzr"),
        ("xzr", "x1", "x2"),
        ("sp", "x1", "x2"),
        ("x0", "sp", "x2"),
        ("x0", "x1", "sp"),
    ];
    for w in WIDTHS {
        for (d, n, m) in triples {
            c.add(format!("madd {w} {d} {n} {m} x3"));
            c.add(format!("msub {w} {d} {n} {m} sp"));
            c.add(format!("msub {w} {d} {n} {m} xzr"));
            c.add(format!("mul {w} {d} {n} {m}"));
            c.add(format!("udiv {w} {d} {n} {m}"));
            c.add(format!("sdiv {w} {d} {n} {m}"));
        }
        for (d, n) in &[("x0", "x1"), ("x2", "x3"), ("x30", "xzr"), ("sp", "x1"), ("x0", "sp")] {
            c.add(format!("rbit {w} {d} {n}"));
            c.add(format!("clz {w} {d} {n}"));
        }
    }
    for (d, n, m) in triples {
        c.add(format!("smulh {d} {n} {m}"));
        c.add(format!("umulh {d} {n} {m}"));
        c.add(format!("smull {d} {n} {m}"));
        c.add(format!("umull {d} {n} {m}"));
    }
    for vd in VREGS_SAMPLE {
        for vn in ["v0", "v2", "v15", "v30"] {
            c.add(format!("cnt_8b {vd} {vn}"));
            c.add(format!("addv_8b {vd} {vn}"));
        }
    }
    for w in WIDTHS {
        for cc in CONDS {
            let ccn = name(cc);
            for (d, n, m) in
                &[("x0", "x1", "x2"), ("x15", "x15", "x16"), ("sp", "x1", "x2"), ("x0", "xzr", "sp")]
            {
                for op in ["csel", "csinc", "csinv", "csneg"] {
                    c.add(format!("{op} {w} {d} {n} {m} {ccn}"));
                }
            }
            for &d in &["x0", "x3", "x30", "sp", "xzr"] {
                c.add(format!("cset {w} {d} {ccn}"));
                c.add(format!("csetm {w} {d} {ccn}"));
            }
            for &nzcv in &[0u32, 4, 15, 16] {
                for (n, m) in &[("x0", "x1"), ("sp", "x1"), ("x0", "sp"), ("xzr", "x2")] {
                    c.add(format!("ccmp {w} {n} {m} {nzcv} {ccn}"));
                    c.add(format!("ccmn {w} {n} {m} {nzcv} {ccn}"));
                }
                for &imm5 in &[0u32, 31, 32] {
                    c.add(format!("ccmp_imm {w} x0 {imm5} {nzcv} {ccn}"));
                    c.add(format!("ccmp_imm {w} sp {imm5} {nzcv} {ccn}"));
                }
            }
        }
    }
}

fn branch_reloc_cases(c: &mut Cases) {
    for cc in CONDS {
        let ccn = name(cc);
        c.add(format!("labels 1 ; b_cond {ccn} L0 ; nop ; bind L0"));
        c.add(format!("labels 1 ; bind L0 ; nops 3 ; b_cond {ccn} L0"));
        c.add(format!("labels 1 ; long_branches 1 ; b_cond {ccn} L0 ; nops 2 ; bind L0"));
    }
    for w in WIDTHS {
        for &rt in &["x0", "x17", "sp", "xzr"] {
            c.add(format!("labels 1 ; cbz {w} {rt} L0 ; bind L0"));
            c.add(format!("labels 1 ; bind L0 ; cbnz {w} {rt} L0"));
            c.add(format!("labels 1 ; long_branches 1 ; cbz {w} {rt} L0 ; nops 2 ; bind L0"));
            c.add(format!("labels 1 ; long_branches 1 ; cbnz {w} {rt} L0 ; nops 2 ; bind L0"));
        }
        for &rt in &["x0", "x15", "sp", "xzr"] {
            c.add(format!("labels 1 ; ldr_lit {w} {rt} L0 ; nop ; bind L0"));
            c.add(format!("labels 1 ; bind L0 ; ldr_lit {w} {rt} L0"));
        }
    }
    for vs in VECSIZES {
        for vt in VREGS_SAMPLE {
            c.add(format!("labels 1 ; ldr_fp_lit {vs} {vt} L0 ; nop ; bind L0"));
            c.add(format!("labels 1 ; bind L0 ; ldr_fp_lit {vs} {vt} L0"));
        }
    }
    for &rt in &["x0", "x2", "x30", "sp", "xzr"] {
        for &bit in &[0u32, 3, 31, 32, 63, 64] {
            c.add(format!("labels 1 ; tbz {rt} {bit} L0 ; bind L0"));
            c.add(format!("labels 1 ; bind L0 ; tbnz {rt} {bit} L0"));
            c.add(format!("labels 1 ; long_branches 1 ; tbz {rt} {bit} L0 ; bind L0"));
        }
        c.add(format!("labels 1 ; adr {rt} L0 ; nop ; bind L0"));
        c.add(format!("labels 1 ; bind L0 ; nops 2 ; adr {rt} L0"));
    }
    for &r in &REGS {
        c.add(format!("br {r}"));
        c.add(format!("blr {r}"));
        c.add(format!("ret_reg {r}"));
    }
    for imm in [0u16, 1, 0x100, 0x3e8, 0xffff] {
        c.add(format!("svc {imm}"));
        c.add(format!("brk {imm}"));
        c.add(format!("udf {imm}"));
    }
    c.add("ret ; nop".into());
    for sy in [0u32, 3, 1_000_000] {
        c.add(format!("bl_sym s{sy}"));
        c.add(format!("b_sym s{sy}"));
        for &ad in &[0i64, 8, -8, 4096, i64::MAX, i64::MIN] {
            for &rd in &["x0", "x16", "x30", "sp", "xzr"] {
                c.add(format!("adrp_sym {rd} s{sy} {ad}"));
                c.add(format!("add_lo12_sym {rd} x1 s{sy} {ad}"));
                c.add(format!("add_lo12_sym x1 {rd} s{sy} {ad}"));
                c.add(format!("addr_of_sym {rd} s{sy} {ad}"));
                for ms in MEMSIZES {
                    c.add(format!("ldr_lo12_sym {ms} {rd} x1 s{sy} {ad}"));
                    c.add(format!("ldr_lo12_sym {ms} x1 {rd} s{sy} {ad}"));
                }
            }
        }
    }
    // branch-range edges: tbz/tbnz ±32 KiB, b_cond/cbz/cbnz/adr/ldr_lit ±1 MiB, and long_branches
    for n in [8190usize, 8191, 8192, 8193] {
        c.add(format!("labels 1 ; tbz x0 0 L0 ; nops {n} ; bind L0"));
        c.add(format!("labels 1 ; bind L0 ; nops {n} ; tbnz x0 40 L0"));
    }
    c.add("labels 1 ; b_cond eq L0 ; nops 262143 ; bind L0".into());
    c.add("labels 1 ; bind L0 ; nops 262145 ; b_cond ne L0".into());
    c.add("labels 1 ; cbz x0 L0 ; nops 262143 ; bind L0".into());
    c.add("labels 1 ; adr x0 L0 ; nops 262143 ; bind L0".into());
    c.add("labels 1 ; ldr_lit x0 L0 ; nops 262143 ; bind L0".into());
    c.add("labels 1 ; ldr_fp_lit d0 L0 ; nops 262143 ; bind L0".into());
    c.add(concat!(
        "labels 1 ; long_branches 1 ; b_cond eq L0 ; cbz x x0 L0 ; cbnz w x1 L0 ; ",
        "tbz x2 3 L0 ; tbnz x2 40 L0 ; b_cond al L0 ; b_cond nv L0 ; nops 262145 ; bind L0"
    )
    .into());
    // label errors, line rows, raw words, and `try` leaving the buffer untouched
    c.add("labels 1 ; bind L0 ; bind L0".into());
    c.add("labels 1 ; bind L5".into());
    c.add("labels 1 ; b L5".into());
    c.add("labels 2 ; b L0 ; bind L1".into());
    c.add("labels 3 ; bl L1 ; b_cond eq L0 ; cbz x x0 L2 ; bind L2".into());
    c.add("labels 1 ; bind L0 ; b L0 ; bl L0".into());
    c.add("word d503201f ; ret".into());
    c.add("line 0 1 1 ; nop ; line 0 2 5 ; line 1 3 7 ; ret ; line 2 9 0".into());
    c.add("line 0 1 1".into());
    c.add("try add x x0 x1 sp ; try mov_imm w x0 4294967296 ; try ldr x sp off:x1:0 ; try b L9 ; ret".into());
    c.add("labels 1 ; try b_cond eq L9 ; try adr sp L0 ; try tbz sp 0 L0 ; try ldp x x0 x0 off:x1:0".into());
}

fn load_store_cases(c: &mut Cases) {
    let offs: [i64; 22] = [
        -257, -256, -8, -1, 0, 1, 2, 3, 4, 8, 16, 255, 256, 4094, 4095, 4096, 8190, 16380, 32760, 32768,
        65520, 65536,
    ];
    let wb_offs: [i64; 9] = [-257, -256, -16, -8, 0, 8, 16, 255, 256];
    let rts = ["x0", "x1", "x15", "x30", "sp", "xzr"];
    let bases = ["x0", "x1", "x17", "sp", "xzr"];
    for ms in MEMSIZES {
        for rt in rts {
            for b in bases {
                for &off in &offs {
                    c.add(format!("ldr {ms} {rt} off:{b}:{off}"));
                    c.add(format!("str {ms} {rt} off:{b}:{off}"));
                }
                for &off in &wb_offs {
                    c.add(format!("ldr {ms} {rt} pre:{b}:{off}"));
                    c.add(format!("ldr {ms} {rt} post:{b}:{off}"));
                    c.add(format!("str {ms} {rt} pre:{b}:{off}"));
                    c.add(format!("str {ms} {rt} post:{b}:{off}"));
                }
            }
        }
        for ext in IDXEXTS {
            for sc in [0, 1] {
                for &b in &["x1", "sp", "xzr"] {
                    for &idx in &["x2", "xzr", "sp"] {
                        for &rt in &["x0", "sp", "xzr"] {
                            c.add(format!("ldr {ms} {rt} idx:{b}:{idx}:{ext}:{sc}"));
                            c.add(format!("str {ms} {rt} idx:{b}:{idx}:{ext}:{sc}"));
                        }
                    }
                }
            }
        }
        for w in WIDTHS {
            for &rt in &["x0", "sp", "xzr"] {
                for &b in &["x1", "sp", "xzr"] {
                    for &off in &[-257i64, -256, -4, 0, 2, 4, 255, 4095, 4096, 16380, 16384] {
                        c.add(format!("ldrs {ms} {w} {rt} off:{b}:{off}"));
                    }
                    c.add(format!("ldrs {ms} {w} {rt} pre:{b}:8"));
                    c.add(format!("ldrs {ms} {w} {rt} post:{b}:-8"));
                    c.add(format!("ldrs {ms} {w} {rt} idx:{b}:x2:sxtw:1"));
                }
            }
        }
    }
    for vs in VECSIZES {
        for vt in ["v0", "v8", "v31"] {
            for &b in &["x0", "x1", "sp", "xzr"] {
                for &off in &offs {
                    c.add(format!("ldr_fp {vs} {vt} off:{b}:{off}"));
                    c.add(format!("str_fp {vs} {vt} off:{b}:{off}"));
                }
                for &off in &wb_offs {
                    c.add(format!("ldr_fp {vs} {vt} pre:{b}:{off}"));
                    c.add(format!("str_fp {vs} {vt} post:{b}:{off}"));
                }
            }
            for ext in IDXEXTS {
                for sc in [0, 1] {
                    c.add(format!("ldr_fp {vs} {vt} idx:x1:x2:{ext}:{sc}"));
                    c.add(format!("str_fp {vs} {vt} idx:sp:xzr:{ext}:{sc}"));
                }
            }
        }
    }
    for w in WIDTHS {
        let unit = if w == "x" { 8i64 } else { 4 };
        for &off in &[-65 * unit, -64 * unit, -unit, 0, 1, unit, 63 * unit, 64 * unit] {
            for &(t1, t2) in &[("x0", "x1"), ("x0", "x0"), ("x29", "x30"), ("xzr", "xzr"), ("sp", "x1")] {
                for &b in &["x2", "sp", "xzr"] {
                    c.add(format!("ldp {w} {t1} {t2} off:{b}:{off}"));
                    c.add(format!("stp {w} {t1} {t2} off:{b}:{off}"));
                }
            }
        }
        for &(t1, t2, b) in &[
            ("x29", "x30", "sp"),
            ("x0", "x1", "x0"),
            ("x0", "x1", "x1"),
            ("xzr", "x1", "x31"),
            ("x0", "x1", "x2"),
        ] {
            let b = if b == "x31" { "xzr" } else { b };
            c.add(format!("ldp {w} {t1} {t2} pre:{b}:{}", -2 * unit));
            c.add(format!("stp {w} {t1} {t2} post:{b}:{}", 2 * unit));
        }
        c.add(format!("ldp {w} x0 x1 idx:x2:x3:lsl:0"));
        c.add(format!("stp {w} x0 x1 idx:x2:x3:lsl:0"));
    }
    for vs in VECSIZES {
        let unit = match vs {
            "s" => 4i64,
            "d" => 8,
            _ => 16,
        };
        for &off in &[-65 * unit, -64 * unit, -unit, 0, 1, unit, 63 * unit, 64 * unit] {
            for &(t1, t2) in &[("v0", "v1"), ("v8", "v8"), ("v30", "v31")] {
                for &b in &["x1", "sp", "xzr"] {
                    c.add(format!("ldp_fp {vs} {t1} {t2} off:{b}:{off}"));
                    c.add(format!("stp_fp {vs} {t1} {t2} off:{b}:{off}"));
                }
            }
        }
        c.add(format!("ldp_fp {vs} v0 v1 pre:sp:{}", -2 * unit));
        c.add(format!("stp_fp {vs} v0 v1 post:x2:{}", 2 * unit));
        c.add(format!("ldp_fp {vs} v0 v1 idx:x2:x3:lsl:0"));
    }
}

fn scalar_fp_cases(c: &mut Cases) {
    for f in FPS {
        for (d, n, m) in [("v0", "v1", "v2"), ("v7", "v15", "v16"), ("v31", "v30", "v29")] {
            for op in FP_BINS {
                c.add(format!("fp_bin {} {f} {d} {n} {m}", name(op)));
            }
            for cc in CONDS {
                c.add(format!("fcsel {f} {d} {n} {m} {}", name(cc)));
            }
            for op in FP_FMAS {
                c.add(format!("fma {} {f} {d} {n} {m} v3", name(op)));
            }
        }
        for (d, n) in [("v0", "v1"), ("v15", "v16"), ("v31", "v0")] {
            c.add(format!("fmov {f} {d} {n}"));
            c.add(format!("fcmp {f} {d} {n}"));
            c.add(format!("fcmpe {f} {d} {n}"));
            c.add(format!("fcmp_zero {f} {d}"));
            for op in FP_UNS {
                c.add(format!("fp_un {} {f} {d} {n}", name(op)));
            }
        }
        for &r in &["x0", "x15", "x30", "sp", "xzr"] {
            for vt in ["v0", "v15", "v31"] {
                c.add(format!("fmov_to_gpr {f} {r} {vt}"));
                c.add(format!("fmov_from_gpr {f} {vt} {r}"));
                for w in WIDTHS {
                    c.add(format!("scvtf {f} {vt} {w} {r}"));
                    c.add(format!("ucvtf {f} {vt} {w} {r}"));
                    c.add(format!("fcvtzs {w} {r} {f} {vt}"));
                    c.add(format!("fcvtzu {w} {r} {f} {vt}"));
                    for rnd in FCVT_RNDS {
                        c.add(format!("fcvt_int {} {w} {r} {f} {vt}", name(rnd)));
                    }
                }
            }
        }
        for val in [1.0f64, -0.5, 31.0, 0.125, 2.0, -31.0, 0.0, 0.1, 32.0, f64::NAN] {
            c.add(format!("fmov_imm {f} v0 {}", val.to_bits()));
            c.add(format!("fmov_imm {f} v31 {}", val.to_bits()));
        }
        for f2 in FPS {
            c.add(format!("fcvt {f} v0 {f2} v1"));
            c.add(format!("fcvt {f} v31 {f2} v16"));
        }
        c.add(format!("fcvt_to_f16 v0 {f} v1"));
        c.add(format!("fcvt_to_f16 v31 {f} v15"));
        c.add(format!("fcvt_from_f16 {f} v0 v1"));
        c.add(format!("fcvt_from_f16 {f} v31 v16"));
    }
}

fn random_batches(c: &mut Cases) {
    // Randomized loads/stores and pairs.
    let mut r = Rng::new(0x0123_4567_89ab_cdef);
    let sizes = [("b", 0u32), ("h", 1), ("w", 2), ("x", 3)];
    for _ in 0..2500 {
        let (sz, scale) = sizes[r.below(4) as usize];
        let rt = r.reg_gpr();
        let base = r.reg_sp();
        let store = r.below(2) == 0;
        let op = if store { "str" } else { "ldr" };
        match r.below(5) {
            0 => {
                let off = (r.below(4096) as i64) << scale;
                c.add(format!("{op} {sz} {rt} off:{base}:{off}"));
            }
            1 => {
                let off = r.below(512) as i64 - 256;
                c.add(format!("{op} {sz} {rt} off:{base}:{off}"));
            }
            2 => {
                let off = r.below(512) as i64 - 256;
                let mode = if r.below(2) == 0 { "pre" } else { "post" };
                c.add(format!("{op} {sz} {rt} {mode}:{base}:{off}"));
            }
            3 => {
                let idx = r.reg_any();
                let ext = IDXEXTS[r.below(4) as usize];
                let sc = r.below(2);
                c.add(format!("{op} {sz} {rt} idx:{base}:{idx}:{ext}:{sc}"));
            }
            _ => {
                let w = if sz == "x" || sz == "h" { "x" } else { "w" };
                let unit = if w == "x" { 8i64 } else { 4 };
                let off = (r.below(132) as i64 - 66) * unit;
                let rt2 = r.reg_any();
                let p = if store { "stp" } else { "ldp" };
                let mode = ["off", "pre", "post"][r.below(3) as usize];
                c.add(format!("{p} {w} {rt} {rt2} {mode}:{base}:{off}"));
            }
        }
    }
    // Randomized immediates, ALU, logic, shifts, bitfields, and multi-step sequences.
    let mut r2 = Rng::new(0xfeed_face_cafe_beef);
    for _ in 0..2500 {
        let w = r2.width();
        let bits = if w == "x" { 64 } else { 32 };
        match r2.below(5) {
            0 => {
                let (rd, rn) = (r2.reg_sp(), r2.reg_sp());
                let op = name(ADDSUBS[r2.below(4) as usize]);
                let imm12 = r2.below(4096);
                let imm = if r2.below(3) == 0 { imm12 << 12 } else { imm12 };
                c.add(format!("addsub_imm {op} {w} {rd} {rn} {imm}"));
            }
            1 => {
                let op = name(LOGICS[r2.below(4) as usize]);
                let rd = r2.reg_any();
                let rn = r2.reg_gpr();
                let imm = r2.bitmask(bits);
                c.add(format!("logic_imm {op} {w} {rd} {rn} {imm}"));
            }
            2 => {
                let rd = r2.reg_gpr();
                let shift = 16 * r2.below(u64::from(bits / 16)) as u32;
                let imm16 = r2.below(0x1_0005);
                let op = ["movz", "movn", "movk"][r2.below(3) as usize];
                c.add(format!("{op} {w} {rd} {imm16} {shift}"));
            }
            3 => {
                let (rd, rn, rm) = (r2.reg_gpr(), r2.reg_gpr(), r2.reg_gpr());
                let op = name(LOGICS[r2.below(8) as usize]);
                let sh = name(SHIFTS[r2.below(4) as usize]);
                let amt = r2.below(u64::from(bits) + 2);
                c.add(format!("logic_reg {op} {w} {rd} {rn} {rm} {sh} {amt}"));
            }
            _ => {
                let (rd, rn) = (r2.reg_gpr(), r2.reg_gpr());
                let immr = r2.below(u64::from(bits) + 2);
                let imms = r2.below(u64::from(bits) + 2);
                let op = if r2.below(2) == 0 { "sbfm" } else { "ubfm" };
                c.add(format!("{op} {w} {rd} {rn} {immr} {imms}"));
            }
        }
    }
    // Multi-step sequences with branches, relocations, and `try` invalid steps.
    let mut r3 = Rng::new(0x9e37_79b9_7f4a_7c15);
    for _ in 0..1600 {
        let mut steps = vec!["labels 2".to_string(), "bind L0".to_string()];
        let count = 2 + r3.below(5);
        for _ in 0..count {
            let w = r3.width();
            let (r1, r2, r3r) = (r3.reg_any(), r3.reg_any(), r3.reg_any());
            let vr = r3.vreg();
            let raw_imm = r3.next();
            let small = r3.next() as u32;
            let step = match r3.below(18) {
                0 => format!("mov_imm {w} {r1} {raw_imm}"),
                1 => format!("addsub_imm subs {w} {r1} {r2} {}", raw_imm >> (small % 64)),
                2 => format!("addsub_reg add {w} {r1} {r2} {r3r} lsl {}", small % 70),
                3 => format!("logic_imm and {w} {r1} {r2} {raw_imm}"),
                4 => format!("logic_reg orr {w} {r1} {r2} {r3r} ror {}", small % 70),
                5 => format!("shift_imm asr {w} {r1} {r2} {}", small % 70),
                6 => {
                    format!("ldr {} {r1} off:{r2}:{}", MEMSIZES[(small % 4) as usize], (raw_imm as i64) >> 48)
                }
                7 => {
                    format!("str {} {r1} pre:{r2}:{}", MEMSIZES[(small % 4) as usize], (raw_imm as i64) >> 54)
                }
                8 => format!(
                    "ldrs {} {w} {r1} post:{r2}:{}",
                    MEMSIZES[(small % 4) as usize],
                    (raw_imm as i64) >> 54
                ),
                9 => format!("ldp {w} {r1} {r3r} off:{r2}:{}", ((raw_imm as i64) >> 56) * 4),
                10 => format!("csel {w} {r1} {r2} {r3r} {}", name(CONDS[(small % 16) as usize])),
                11 => format!("ccmp_imm {w} {r1} {} {} eq", small % 40, small % 20),
                12 => format!("cbz {w} {r1} L1"),
                13 => format!("tbnz {r1} {} L0", small % 70),
                14 => format!("fmov_imm d {vr} {raw_imm}"),
                15 => format!("fcvtzs {w} {r1} s {vr}"),
                16 => format!("addr_of_sym {r1} s{} {}", small % 8, (raw_imm as i64) >> 48),
                _ => format!("sxt {w} {r1} {r2} {}", EXTS[(small % 3) as usize]),
            };
            if r3.below(3) == 0 {
                steps.push(format!("try {step}"));
            } else {
                steps.push(step);
            }
        }
        steps.push("bind L1".to_string());
        steps.push("ret".to_string());
        c.add(steps.join(" ; "));
    }
}

fn cases() -> Vec<String> {
    let mut c = Cases { lines: Vec::new() };
    imm_cases(&mut c);
    move_cases(&mut c);
    addsub_cases(&mut c);
    logic_shift_cases(&mut c);
    mul_div_cond_cases(&mut c);
    branch_reloc_cases(&mut c);
    load_store_cases(&mut c);
    scalar_fp_cases(&mut c);
    random_batches(&mut c);
    c.lines
}

#[test]
#[ignore]
fn write_scalar_goldens() {
    if std::env::var_os("STAVE_A64ENC_GOLD").is_none() && std::env::var_os("STAVE_A64SIMD_GOLD").is_some() {
        return;
    }
    let Ok(out) = std::env::var("STAVE_A64ENC_GOLD") else {
        panic!("set STAVE_A64ENC_GOLD");
    };
    let cases = cases();
    // a case listed twice (two lists overlap) is written once
    let mut seen = HashSet::new();
    let mut text = String::new();
    for k in &cases {
        if !seen.insert(k.as_str()) {
            continue;
        }
        writeln!(text, "{k} => {}", run(k)).unwrap();
    }
    std::fs::write(&out, text).unwrap_or_else(|e| panic!("{out}: {e}"));
}
