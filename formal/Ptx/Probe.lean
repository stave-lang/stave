import Ptx.Parse
import Ptx.Call

namespace Ptx.Probe

def threads : Nat := 1024
def slot : Nat := 32
def bufSize : Nat := threads * slot
def inBase : Nat := 0x10000000
def outBase : Nat := 0x20000000
def fill : UInt8 := 0xaa

def clsOf (t : Ty) : Cls :=
  match t with
  | .pred => .pred
  | .f32 => .f32
  | .f64 => .f64
  | t => if t.bits ≤ 16 then .b16 else if t.bits = 32 then .b32 else .b64

def bitTy (c : Cls) : Ty :=
  match c with
  | .pred => .pred | .b16 => .b16 | .b32 => .b32 | .b64 => .b64 | .f32 => .f32 | .f64 => .f64

def rr (c : Cls) (n : Nat) : Reg := ⟨c, n⟩
def ro (r : Reg) : Opnd := .reg r
def dc (z : Int) : Opnd := .imm (.dec z)
def pl (i : Instr) : Stmt := .instr none i
def gd (neg : Bool) (p : Reg) (i : Instr) : Stmt := .instr (some ⟨neg, p⟩) i
def at' (r : Reg) (off : Nat := 0) : Addr := ⟨.reg r, off⟩
def sy (n : String) (off : Nat := 0) : Addr := ⟨.sym n, off⟩

def loadSrc (k : Nat) (r : Reg) : List Stmt :=
  match r.cls with
  | .pred => [pl (.ld none .glob .b32 [rr .b32 19] (at' (rr .b64 3) (8 * k))),
      pl (.bin .and .b32 (rr .b32 19) (ro (rr .b32 19)) (dc 1)),
      pl (.setp .ne .u32 r (ro (rr .b32 19)) (dc 0))]
  | c => [pl (.ld none .glob (bitTy c) [r] (at' (rr .b64 3) (8 * k)))]

def storeDst (k : Nat) (r : Reg) : List Stmt :=
  match r.cls with
  | .pred => [pl (.selp .b32 (rr .b32 19) (dc 1) (dc 0) r),
      pl (.st none .glob .b32 (at' (rr .b64 4) (8 * k)) [ro (rr .b32 19)])]
  | c => [pl (.st none .glob (bitTy c) (at' (rr .b64 4) (8 * k)) [ro r])]

def params : List ParamDecl :=
  [⟨none, .u64, "p_in", none⟩, ⟨none, .u64, "p_out", none⟩, ⟨none, .u32, "p_w", none⟩,
   ⟨none, .u16, "p_h", none⟩, ⟨none, .u8, "p_b", none⟩, ⟨none, .s8, "p_c", none⟩, ⟨some 8, .b8, "p_s", some 16⟩]

def prologue : List Stmt :=
  [pl (.ld none .param .u64 [rr .b64 0] (sy "p_in")),
   pl (.ld none .param .u64 [rr .b64 1] (sy "p_out")),
   pl (.mov .u32 (rr .b32 0) (.sreg .tidX)),
   pl (.bin .mulWide .u32 (rr .b64 2) (ro (rr .b32 0)) (dc 32)),
   pl (.bin .add .u64 (rr .b64 3) (ro (rr .b64 0)) (ro (rr .b64 2))),
   pl (.bin .add .u64 (rr .b64 4) (ro (rr .b64 1)) (ro (rr .b64 2)))]

def indexed (f : Nat → Reg → List Stmt) (rs : List Reg) : List Stmt :=
  (rs.zipIdx).flatMap fun (r, k) => f k r

structure Case where
  name : String
  func : Func
  uses : List Func := []

def kernel (name : String) (srcs : List Reg) (code : List Stmt) (outs : List Reg)
    (vars : List VarDecl := []) (uses : List Func := []) : Case :=
  { name := name
    uses := uses
    func :=
      { head := ⟨.entry, true, name, [], params⟩
        regs := [(.pred, 20), (.b16, 20), (.b32, 20), (.b64, 20), (.f32, 20), (.f64, 20)]
        vars := vars
        body := (prologue ++ indexed loadSrc srcs ++ code ++ indexed storeDst outs ++ [pl .ret]).toArray } }

def allTy : List Ty :=
  [.pred, .b8, .b16, .b32, .b64, .u8, .u16, .u32, .u64, .s8, .s16, .s32, .s64, .f32, .f64]

def bins : List Bin :=
  [.add, .sub, .mulLo, .mulHi, .mulWide, .div, .rem, .min, .max, .and, .or, .xor, .shl, .shr,
   .addRn, .subRn, .mulRn, .divRn]

def uns : List Un := [.neg, .abs, .not, .popc, .clz, .brev, .sqrtRn]
def terns : List Tern := [.madLo, .fmaRn, .shfL, .shfR, .prmt]
def cmps : List Cmp := [.eq, .ne, .lt, .le, .gt, .ge, .neu, .nan]

def under (ps : List String) : String := "_".intercalate ps

def reg' (t : Ty) (n : Nat) : Reg := rr (clsOf t) n

def imms (op : Bin) (t : Ty) : List Int :=
  match op with
  | .shl | .shr => [0, 1, 15, 31, 40, 63, 64, 100]
  | .and | .or | .xor => if t = .pred then [] else [1, 255, 32767]
  | .addRn | .subRn | .mulRn | .divRn => []
  | .div | .rem => if t.signed then [1, 3, 8, -1, -5] else [1, 3, 8]
  | _ => if t.float then [] else if t.signed then [3, -1] else [3]

def binCases : List Case :=
  bins.flatMap fun op => (allTy.filter (op.okTy ·)).flatMap fun t =>
    let a := reg' t 10; let b := reg' (op.right t) 11; let d := reg' (op.dst t) 12
    let nm := under ("bin" :: op.parts ++ [t.text])
    kernel nm [a, b] [pl (.bin op t d (ro a) (ro b))] [d]
      :: ((imms op t).zipIdx).map fun (z, k) =>
        kernel (nm ++ s!"_i{k}") [a] [pl (.bin op t d (ro a) (dc z))] [d]

def unCases : List Case :=
  uns.flatMap fun op => (allTy.filter (op.okTy ·)).map fun t =>
    let a := reg' t 10; let d := reg' (op.dst t) 12
    kernel (under ("un" :: op.parts ++ [t.text])) [a] [pl (.un op t d (ro a))] [d]

def ternCases : List Case :=
  terns.flatMap fun op => (allTy.filter (op.okTy ·)).map fun t =>
    let a := reg' t 10; let b := reg' t 11; let c := reg' (op.third t) 13; let d := reg' t 12
    kernel (under ("tern" :: op.parts ++ [t.text])) [a, b, c] [pl (.tern op t d (ro a) (ro b) (ro c))] [d]

def rnds : List (Option Rnd) := [none, some .rn, some .rni, some .rzi, some .rmi, some .rpi]

def cvtCases : List Case :=
  rnds.flatMap fun r => allTy.flatMap fun dt => (allTy.filter (cvtOk r dt ·)).flatMap fun st =>
    let nm := under (["cvt"] ++ (r.map Rnd.text).toList ++ [dt.text, st.text])
    let a := reg' st 10; let d := reg' dt 12
    let narrow := kernel nm [a] [pl (.cvt r dt st d (ro a))] [d]
    if st.float || dt.float then [narrow]
    else [narrow, kernel (nm ++ "_wide") [rr .b64 10] [pl (.cvt r dt st (rr .b64 12) (ro (rr .b64 10)))] [rr .b64 12]]

def cmpCases : List Case :=
  (cmps.flatMap fun c => (allTy.filter (c.okTy ·)).map fun t =>
    let a := reg' t 10; let b := reg' t 11
    kernel (under ["setp", c.text, t.text]) [a, b] [pl (.setp c t (rr .pred 12) (ro a) (ro b))] [rr .pred 12])
  ++ (allTy.filter fun t => t != .pred && t.bits != 8).map fun t =>
    let a := reg' t 10; let b := reg' t 11; let d := reg' t 12
    kernel (under ["selp", t.text]) [a, b, rr .pred 13] [pl (.selp t d (ro a) (ro b) (rr .pred 13))] [d]

def movCases : List Case :=
  ((allTy.filter fun t => t.bits != 8).map fun t =>
    kernel (under ["mov", t.text]) [reg' t 10] [pl (.mov t (reg' t 12) (ro (reg' t 10)))] [reg' t 12])
  ++ ((allTy.filter fun t => t.bits != 8 && !t.float).map fun t =>
    kernel (under ["mov", t.text, "imm"]) [] [pl (.mov t (reg' t 12) (dc 1)), pl (.mov t (reg' t 13) (dc (-1)))]
      [reg' t 12, reg' t 13])
  ++ [ kernel "mov_hex" [] [pl (.mov .u32 (rr .b32 12) (.imm (.hex 8 0x80000000))),
        pl (.mov .b64 (rr .b64 13) (.imm (.hex 16 0x8000000000000001))), pl (.mov .s16 (rr .b16 14) (.imm (.hex 4 0x8000)))]
        [rr .b32 12, rr .b64 13, rr .b16 14],
      kernel "mov_float" [] [pl (.mov .f32 (rr .f32 12) (.imm (.f32 0x3f800001))),
        pl (.mov .f64 (rr .f64 13) (.imm (.f64 0x7ff0000000000001))),
        pl (.mov .b32 (rr .b32 14) (.imm (.f32 0xffc00001)))] [rr .f32 12, rr .f64 13, rr .b32 14],
      kernel "mov_sreg" [] [pl (.mov .u32 (rr .b32 12) (.sreg .ntidX)), pl (.mov .u32 (rr .b32 13) (.sreg .nctaidX)),
        pl (.mov .u32 (rr .b32 14) (.sreg .ctaidX)), pl (.mov .u32 (rr .b32 15) (.sreg .tidX))]
        [rr .b32 12, rr .b32 13, rr .b32 14, rr .b32 15],
      kernel "mov_sreg_yz" [] [pl (.mov .u32 (rr .b32 12) (.sreg .ntidY)), pl (.mov .u32 (rr .b32 13) (.sreg .nctaidZ)),
        pl (.mov .u32 (rr .b32 14) (.sreg .ctaidY)), pl (.mov .u32 (rr .b32 15) (.sreg .tidZ))]
        [rr .b32 12, rr .b32 13, rr .b32 14, rr .b32 15],
      kernel "mov_pack" [rr .b32 10, rr .b32 11] [pl (.pack (rr .b64 12) (rr .b32 10) (rr .b32 11))] [rr .b64 12],
      kernel "mov_unpack" [rr .b64 10] [pl (.unpack (rr .b32 12) (rr .b32 13) (rr .b64 10))] [rr .b32 12, rr .b32 13],
      kernel "mov_bits" [rr .f64 10, rr .b32 11] [pl (.mov .b64 (rr .b64 12) (ro (rr .f64 10))),
        pl (.mov .b32 (rr .f32 13) (ro (rr .b32 11)))] [rr .b64 12, rr .f32 13] ]

def memTy : List Ty := allTy.filter (· != .pred)

def sharedVar : VarDecl := ⟨.shared, some 16, .b8, "sh", some bufSize, []⟩
def localVar : VarDecl := ⟨.loc, some 16, .b8, "lo", some 64, []⟩

def hold (sp : Space) : List Stmt × Reg × List VarDecl :=
  match sp with
  | .shared => ([pl (.mov .u64 (rr .b64 5) (.sym "sh")), pl (.bin .add .u64 (rr .b64 5) (ro (rr .b64 5)) (ro (rr .b64 2)))],
      rr .b64 5, [sharedVar])
  | .loc => ([pl (.mov .u64 (rr .b64 5) (.sym "lo"))], rr .b64 5, [localVar])
  | _ => ([], rr .b64 4, [])

def seed (sp : Space) (r : Reg) : List Stmt :=
  [pl (.ld none .glob .b64 [rr .b64 6, rr .b64 7] (at' (rr .b64 3))),
   pl (.st none sp .b64 (at' r) [ro (rr .b64 6), ro (rr .b64 7)]),
   pl (.ld none .glob .b64 [rr .b64 6, rr .b64 7] (at' (rr .b64 3) 16)),
   pl (.st none sp .b64 (at' r 16) [ro (rr .b64 6), ro (rr .b64 7)])]

def memCases : List Case :=
  [Space.glob, .shared, .loc].flatMap fun sp =>
    let (pre, base, vars) := hold sp
    memTy.flatMap fun t =>
      let nm := under ["mem", sp.text, t.text]
      let wide := if t.float then clsOf t else .b64
      let off := (16 : Nat) + t.bytes
      kernel (nm ++ "_ld") [] (pre ++ seed sp base ++ [pl (.ld none sp t [reg' t 10] (at' base)),
          pl (.ld none sp t [rr wide 11] (at' base off))]) [reg' t 10, rr wide 11] vars
        :: kernel (nm ++ "_st") [rr wide 10] (pre ++ seed sp base ++ [pl (.st none sp t (at' base t.bytes) [ro (rr wide 10)]),
          pl (.ld none sp .b64 [rr .b64 12, rr .b64 13] (at' base))]) [rr .b64 12, rr .b64 13] vars
        :: (if t.bytes ≤ 4 then
            [kernel (nm ++ "_v4") [] (pre ++ seed sp base ++ [pl (.ld none sp t [rr wide 10, rr wide 11, rr wide 12, rr wide 13] (at' base 16)),
              pl (.st none sp t (at' base) [ro (rr wide 13), ro (rr wide 12), ro (rr wide 11), ro (rr wide 10)]),
              pl (.ld none sp .b64 [rr .b64 14, rr .b64 15] (at' base))]) [rr .b64 14, rr .b64 15] vars] else [])

def paramCases : List Case :=
  [ kernel "param_scalar" [] [pl (.ld none .param .u32 [rr .b32 10] (sy "p_w")), pl (.ld none .param .u16 [rr .b16 11] (sy "p_h")),
      pl (.ld none .param .u8 [rr .b16 12] (sy "p_b")), pl (.ld none .param .s8 [rr .b16 13] (sy "p_c"))]
      [rr .b32 10, rr .b16 11, rr .b16 12, rr .b16 13],
    kernel "param_struct" [] [pl (.ld none .param .u64 [rr .b64 10] (sy "p_s" 8)), pl (.ld none .param .u32 [rr .b32 11] (sy "p_s" 4)),
      pl (.ld none .param .u16 [rr .b16 12] (sy "p_s" 2)), pl (.ld none .param .u8 [rr .b16 13] (sy "p_s" 15))]
      [rr .b64 10, rr .b32 11, rr .b16 12, rr .b16 13] ]

def flowCases : List Case :=
  [ kernel "bra_over" [rr .b32 10, rr .pred 13] [pl (.mov .b32 (rr .b32 12) (dc 1)), gd false (rr .pred 13) (.bra "$L__A"),
      pl (.mov .b32 (rr .b32 12) (ro (rr .b32 10))), .label "$L__A"] [rr .b32 12],
    kernel "bra_not" [rr .b32 10, rr .pred 13] [pl (.mov .b32 (rr .b32 12) (dc 1)), gd true (rr .pred 13) (.bra "$L__A"),
      pl (.mov .b32 (rr .b32 12) (ro (rr .b32 10))), .label "$L__A"] [rr .b32 12],
    kernel "bra_back" [rr .b32 10] [pl (.bra "$L__B"), .label "$L__A", pl (.bin .add .u32 (rr .b32 12) (ro (rr .b32 10)) (dc 7)),
      pl (.bra "$L__C"), .label "$L__B", pl (.bra "$L__A"), .label "$L__C"] [rr .b32 12],
    kernel "guard_mov" [rr .b32 10, rr .b32 11, rr .pred 13] [pl (.mov .b32 (rr .b32 12) (ro (rr .b32 10))),
      gd false (rr .pred 13) (.mov .b32 (rr .b32 12) (ro (rr .b32 11)))] [rr .b32 12],
    kernel "guard_exit" [rr .b32 10, rr .pred 13] [gd false (rr .pred 13) .exit, pl (.mov .b32 (rr .b32 12) (ro (rr .b32 10)))]
      [rr .b32 12],
    kernel "guard_st" [rr .b32 10, rr .pred 13] [gd true (rr .pred 13) (.st none .glob .u32 (at' (rr .b64 4) 24) [ro (rr .b32 10)])] [] ]

def turn (sp : Space) : List Stmt :=
  [pl (.cvta sp (rr .b64 10) (ro (rr .b64 5))), pl (.isspacep .glob (rr .pred 10) (rr .b64 10)),
   pl (.isspacep .shared (rr .pred 11) (rr .b64 10)), pl (.isspacep .loc (rr .pred 12) (rr .b64 10)),
   pl (.cvtaTo sp (rr .b64 11) (ro (rr .b64 10))), pl (.setp .eq .u64 (rr .pred 13) (ro (rr .b64 11)) (ro (rr .b64 5)))]

def spaceCases : List Case :=
  [Space.glob, .shared, .loc].map fun sp =>
    let (pre, base, vars) := hold sp
    let pre := if sp = .glob then [pl (.mov .u64 (rr .b64 5) (ro base))] else pre
    kernel (under ["cvta", sp.text]) [] (pre ++ turn sp) [rr .pred 10, rr .pred 11, rr .pred 12, rr .pred 13] vars

def fn (name : String) (rets params : List ParamDecl) (vars : List VarDecl) (body : List Stmt) : Func :=
  { head := ⟨.func, false, name, rets, params⟩
    regs := [(.pred, 20), (.b16, 20), (.b32, 20), (.b64, 20), (.f32, 20), (.f64, 20)]
    vars := vars
    body := body.toArray }

def u32P (n : String) : ParamDecl := ⟨none, .u32, n, none⟩
def pairP (n : String) : ParamDecl := ⟨some 8, .b8, n, some 16⟩

def putP (n : String) (r : Reg) (off : Nat := 0) : Stmt := pl (.st none .param (bitTy r.cls) (sy n off) [ro r])
def getP (r : Reg) (n : String) (off : Nat := 0) : Stmt := pl (.ld none .param (bitTy r.cls) [r] (sy n off))

def callU32 (k : Nat) (f : String) (args : List Reg) (d : Reg) : List Stmt :=
  let a := fun i => s!"__c{k}_a{i}"
  [.openScope, .param (u32P s!"__c{k}_r")] ++ (args.zipIdx.map fun (_, i) => .param (u32P (a i)))
    ++ (args.zipIdx.map fun (r, i) => putP (a i) r)
    ++ [pl (.call (some s!"__c{k}_r") (.direct f) (args.zipIdx.map fun (_, i) => a i)), getP d s!"__c{k}_r", .closeScope]

def tripleFn (name : String) : Func :=
  fn name [u32P s!"{name}_ret_0"] [u32P s!"{name}_param_0", u32P s!"{name}_param_1"] []
    [getP (rr .b32 10) s!"{name}_param_0", getP (rr .b32 11) s!"{name}_param_1",
     pl (.tern .madLo .u32 (rr .b32 12) (ro (rr .b32 10)) (dc 3) (ro (rr .b32 11))),
     putP s!"{name}_ret_0" (rr .b32 12), pl .ret]

def swapFn (name : String) : Func :=
  fn name [pairP s!"{name}_ret_0"] [pairP s!"{name}_param_0"] []
    [getP (rr .b64 0) s!"{name}_param_0", getP (rr .b64 1) s!"{name}_param_0" 8,
     putP s!"{name}_ret_0" (rr .b64 1), putP s!"{name}_ret_0" (rr .b64 0) 8, pl .ret]

def keepFn (name inner : String) : Func :=
  fn name [u32P s!"{name}_ret_0"] [u32P s!"{name}_param_0"] [⟨.loc, some 8, .b8, "__s0", some 16, []⟩]
    ([getP (rr .b32 10) s!"{name}_param_0", pl (.st none .loc .u32 (sy "__s0" 4) [ro (rr .b32 10)])]
      ++ callU32 0 inner [rr .b32 10, rr .b32 10] (rr .b32 11)
      ++ [pl (.ld none .loc .u32 [rr .b32 12] (sy "__s0" 4)),
          pl (.bin .xor .b32 (rr .b32 12) (ro (rr .b32 12)) (ro (rr .b32 11))), putP s!"{name}_ret_0" (rr .b32 12), pl .ret])

def quitFn (name : String) : Func :=
  fn name [u32P s!"{name}_ret_0"] [u32P s!"{name}_param_0"] []
    [getP (rr .b32 10) s!"{name}_param_0", pl (.bin .and .b32 (rr .b32 11) (ro (rr .b32 10)) (dc 1)),
     pl (.setp .eq .u32 (rr .pred 0) (ro (rr .b32 11)) (dc 0)), gd false (rr .pred 0) .exit,
     putP s!"{name}_ret_0" (rr .b32 10), pl .ret]

def earlyFn (name : String) : Func :=
  fn name [u32P s!"{name}_ret_0"] [u32P s!"{name}_param_0"] []
    [getP (rr .b32 10) s!"{name}_param_0", putP s!"{name}_ret_0" (rr .b32 10),
     pl (.setp .gt .s32 (rr .pred 0) (ro (rr .b32 10)) (dc 0)), gd false (rr .pred 0) .ret,
     pl (.un .not .b32 (rr .b32 10) (ro (rr .b32 10))), putP s!"{name}_ret_0" (rr .b32 10), pl .ret]

def callCases : List Case :=
  [ kernel "call_two" [rr .b32 10, rr .b32 11] (callU32 0 "f_two" [rr .b32 10, rr .b32 11] (rr .b32 12)
        ++ callU32 1 "f_two" [rr .b32 12, rr .b32 10] (rr .b32 13)) [rr .b32 12, rr .b32 13] [] [tripleFn "f_two"],
    kernel "call_struct" [rr .b64 10, rr .b64 11] [.openScope, .param (pairP "__c0_r"), .param (pairP "__c0_a0"),
        putP "__c0_a0" (rr .b64 10), putP "__c0_a0" (rr .b64 11) 8,
        pl (.call (some "__c0_r") (.direct "f_swap") ["__c0_a0"]), getP (rr .b64 12) "__c0_r", getP (rr .b64 13) "__c0_r" 8,
        .closeScope] [rr .b64 12, rr .b64 13] [] [swapFn "f_swap"],
    kernel "call_frames" [rr .b32 10, rr .b32 11] ([pl (.st none .loc .u32 (sy "lo" 8) [ro (rr .b32 11)])]
        ++ callU32 0 "f_keep" [rr .b32 10] (rr .b32 12) ++ [pl (.ld none .loc .u32 [rr .b32 13] (sy "lo" 8))])
        [rr .b32 12, rr .b32 13] [localVar] [tripleFn "f_inner", keepFn "f_keep" "f_inner"],
    kernel "call_exit" [rr .b32 10] (callU32 0 "f_quit" [rr .b32 10] (rr .b32 12)) [rr .b32 12] [] [quitFn "f_quit"],
    kernel "call_early" [rr .b32 10] (callU32 0 "f_early" [rr .b32 10] (rr .b32 12)) [rr .b32 12] [] [earlyFn "f_early"],
    kernel "call_guard" [rr .b32 10, rr .pred 13] ([pl (.mov .b32 (rr .b32 12) (dc 5)), .openScope, .param (u32P "__c0_a0"),
        putP "__c0_a0" (rr .b32 10), gd false (rr .pred 13) (.call none (.direct "f_out") ["__c0_a0"]), .closeScope])
        [rr .b32 12] [] [fn "f_out" [] [u32P "f_out_param_0"] [] [getP (rr .b32 10) "f_out_param_0",
          pl (.setp .eq .u32 (rr .pred 0) (ro (rr .b32 10)) (dc 1)), gd false (rr .pred 0) .exit, pl .ret]],
    kernel "call_at" [rr .b32 10, rr .b32 11, rr .pred 13] ([pl (.mov .u64 (rr .b64 10) (.sym "f_at_x")),
        pl (.mov .u64 (rr .b64 11) (.sym "f_at_y")), pl (.selp .b64 (rr .b64 10) (ro (rr .b64 10)) (ro (rr .b64 11)) (rr .pred 13)),
        .openScope, .param (u32P "__c0_r"), .param (u32P "__c0_a0"), .param (u32P "__c0_a1"), putP "__c0_a0" (rr .b32 10),
        putP "__c0_a1" (rr .b32 11), .proto "_proto_0" [u32P "_"] [u32P "_", u32P "_"],
        pl (.call (some "__c0_r") (.indirect (rr .b64 10) "_proto_0") ["__c0_a0", "__c0_a1"]), getP (rr .b32 12) "__c0_r",
        .closeScope]) [rr .b32 12] []
        [tripleFn "f_at_x", fn "f_at_y" [u32P "f_at_y_ret_0"] [u32P "f_at_y_param_0", u32P "f_at_y_param_1"] []
          [getP (rr .b32 0) "f_at_y_param_1", putP "f_at_y_ret_0" (rr .b32 0), pl .ret]] ]

def constBytes : List Nat := (List.range 272).map fun i => (i * 89 + 7 + i / 5) % 256
def constVar : VarDecl := ⟨.const, some 16, .b8, "cn", some 272, constBytes.map .word⟩

def constCases : List Case :=
  (memTy.map fun t =>
    let wide := if t.float then clsOf t else .b64
    kernel (under ["const", t.text]) [rr .b64 10] [pl (.bin .and .b64 (rr .b64 11) (ro (rr .b64 10)) (dc 248)),
      pl (.mov .u64 (rr .b64 5) (.sym "cn")), pl (.bin .add .u64 (rr .b64 5) (ro (rr .b64 5)) (ro (rr .b64 11))),
      pl (.ld none .const t [reg' t 12] (at' (rr .b64 5))), pl (.ld none .const t [rr wide 13] (at' (rr .b64 5) 8)),
      pl (.ld none .const t [rr wide 14] (sy "cn" 16))] [reg' t 12, rr wide 13, rr wide 14])
  ++ [kernel "const_cvta" [] (pl (.mov .u64 (rr .b64 5) (.sym "cn")) :: turn .const
        ++ [pl (.isspacep .const (rr .pred 10) (rr .b64 10))]) [rr .pred 10, rr .pred 11, rr .pred 12, rr .pred 13]]

def orderCases : List Case :=
  [("sys", Order.mk .acquire .sys, Order.mk .release .sys), ("gpu", ⟨.acquire, .gpu⟩, ⟨.release, .gpu⟩), ("relaxed", ⟨.relaxed, .gpu⟩, ⟨.relaxed, .gpu⟩)].flatMap
    fun (n, l, r) => [Ty.b32, .b64, .u32, .u64].map fun t =>
      kernel (under ["order", n, t.text]) [reg' t 10] [pl (.st (some r) .glob t (at' (rr .b64 4) 16) [ro (reg' t 10)]),
        pl (.ld (some l) .glob t [reg' t 12] (at' (rr .b64 4) 16))] [reg' t 12]

def passCases : List Case :=
  memTy.map fun t =>
    let f := under ["f_id", t.text]
    let p := fun n => if t.bytes < 4 then ParamDecl.mk (some t.bytes) .b8 n (some t.bytes) else ⟨none, t, n, none⟩
    kernel (under ["pass", t.text]) [reg' t 10] [.openScope, .param (p "__c0_r"), .param (p "__c0_a0"),
      pl (.st none .param t (sy "__c0_a0") [ro (reg' t 10)]), pl (.call (some "__c0_r") (.direct f) ["__c0_a0"]),
      pl (.ld none .param t [reg' t 12] (sy "__c0_r")), .closeScope] [reg' t 12] []
      [fn f [p s!"{f}_ret_0"] [p s!"{f}_param_0"] [] [pl (.ld none .param t [reg' t 0] (sy s!"{f}_param_0")),
        pl (.st none .param t (sy s!"{f}_ret_0") [ro (reg' t 0)]), pl .ret]]

def cases : List Case :=
  binCases ++ unCases ++ ternCases ++ cvtCases ++ cmpCases ++ movCases ++ memCases ++ paramCases ++ flowCases ++ spaceCases ++ callCases
    ++ constCases ++ orderCases ++ passCases

def moduleOf (cs : List Case) : Module := ⟨7, 3, "sm_86", 64, .var constVar :: cs.flatMap fun c => (c.uses ++ [c.func]).map .define⟩

def edges64 : Array Nat :=
  #[0, 1, 2, 3, 5, 7, 8, 15, 16, 31, 32, 33, 63, 64, 127, 128, 255, 256, 0x7fff, 0x8000, 0xffff, 0x7fffffff, 0x80000000,
    0xffffffff, 0x100000000, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0xfffffffffffffffe,
    0xffffffffffffff80, 0xffffffffffff8000, 0xffffffff80000000]

def edges32 : Array Nat :=
  #[0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000, 0xbf800000, 0x3f800001, 0x3f7fffff, 0x40000000,
    0x40400000, 0x3f000000, 0x3fc00000, 0x40200000, 0xc0200000, 0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000,
    0x7f800001, 0xffc12345, 0x4f000000, 0xcf000000, 0x4f800000, 0x5f000000, 0x5f800000, 0x4effffff, 0x33800000, 0x47800000, 0x437f0000]

def edgesF64 : Array Nat :=
  #[0, 0x8000000000000000, 1, 0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000, 0xbff0000000000000,
    0x3ff0000000000001, 0x3fefffffffffffff, 0x4000000000000000, 0x4008000000000000, 0x3fe0000000000000, 0x3ff8000000000000,
    0x4004000000000000, 0xc004000000000000, 0x7fefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
    0x7ff0000000000001, 0xfff8000012345678, 0x41e0000000000000, 0xc1e0000000000000, 0x41f0000000000000, 0x43e0000000000000,
    0xc3e0000000000000, 0x43f0000000000000, 0x47efffffe0000000, 0x47effffff0000000, 0x36a0000000000000, 0x3690000000000000,
    0x380fffffc0000000]

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def shape (r k : UInt64) : UInt64 :=
  match (k % 8).toNat with
  | 0 => r &&& 0xff
  | 1 => r &&& 0xffff
  | 2 => r &&& 0xffffffff
  | 3 => 0 - (r &&& 0xff)
  | 4 => 0 - (r &&& 0xffff)
  | 5 => 0 - (r &&& 0xffffffff)
  | _ => r

def push64 (b : ByteArray) (v : UInt64) : ByteArray :=
  (List.range 8).foldl (fun b i => b.push (v >>> (8 * i).toUInt64).toUInt8) b

def crossed (es : Array Nat) (s0 : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity bufSize
  let mut s := s0
  for i in [0:threads] do
    s := next s
    let c := es[(s >>> 20).toNat % es.size]!
    b := push64 b (es[i % es.size]!).toUInt64
    b := push64 b (es[i / es.size % es.size]!).toUInt64
    b := push64 b c.toUInt64
    b := push64 b (s >>> 40)
  return b

def randoms (s0 : UInt64) (shaped : Bool) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity bufSize
  let mut s := s0
  for _ in [0:threads * 4] do
    s := next s
    let k := s >>> 33
    s := next s
    b := push64 b (if shaped then shape s k else s)
  return b

def near32 (s0 : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity bufSize
  let mut s := s0
  for _ in [0:threads * 4] do
    s := next s
    let e := (0x70 : UInt64) + (s >>> 50) % 40
    let w := (s &&& (0x807fffff : UInt64)) ||| (e <<< 23)
    b := push64 b w
  return b

def near64 (s0 : UInt64) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity bufSize
  let mut s := s0
  for _ in [0:threads * 4] do
    s := next s
    let e := (0x3f0 : UInt64) + (s >>> 53) % 80
    s := next s
    b := push64 b ((s &&& (0x800fffffffffffff : UInt64)) ||| (e <<< 52))
  return b

def buffers : List ByteArray :=
  [crossed edges64 0x9e3779b97f4a7c15, randoms 0xdeadbeefcafef00d true, crossed edges32 0x123456789abcdef1,
   crossed edgesF64 0x0fedcba987654321, near32 0x5555aaaa3333cccd, near64 0x1111222233334445]

def paramBytes : String → Option (List Nat)
  | "p_in" => some (le 8 inBase)
  | "p_out" => some (le 8 outBase)
  | "p_w" => some (le 4 0xdeadbeef)
  | "p_h" => some (le 2 0x8001)
  | "p_b" => some [0xfe]
  | "p_c" => some [0x9d]
  | "p_s" => some ((List.range 16).map fun i => (i * 37 + 129) % 256)
  | _ => none
where
  le (n v : Nat) : List Nat := (List.range n).map fun i => v / 256 ^ i % 256

def listMem (bs : List Nat) : Mem :=
  { mapped := fun a => decide (a.toNat < bs.length)
    byte := fun a => (bs[a.toNat]?).map (BitVec.ofNat 8) }

def globMem (input : ByteArray) : Mem :=
  { mapped := fun a => (inBase ≤ a.toNat && decide (a.toNat < inBase + bufSize))
      || (outBase ≤ a.toNat && decide (a.toNat < outBase + bufSize))
    byte := fun a =>
      if a.toNat < outBase then some (input.get! (a.toNat - inBase)).toBitVec else some fill.toBitVec }

def window (sp : Space) : Nat :=
  match sp with
  | .shared => 0x100000000
  | .loc => 0x200000000
  | .const => 0x300000000
  | _ => 0

def sizeOf' (sp : Space) : Nat :=
  match sp with
  | .glob => 0x100000000
  | _ => 0x1000000

def codeBase : Nat := 0x1000

def env (m : Module) : Env :=
  let fs := m.funcs.toArray
  { mod := m
    sym := fun n => if n = "sh" || n = "cn" then some 0#64
      else (fs.findIdx? fun f => f.head.name = n).map fun k => BitVec.ofNat 64 (codeBase + 16 * k)
    const := listMem constBytes
    gen := fun sp a => if a.toNat < sizeOf' sp then some (a + BitVec.ofNat 64 (window sp)) else none
    ungen := fun sp g => if sp != .param && decide (window sp ≤ g.toNat) && decide (g.toNat < window sp + sizeOf' sp)
      then some (g - BitVec.ofNat 64 (window sp)) else none
    func := fun a => if codeBase ≤ a.toNat ∧ a.toNat % 16 = 0 then fs[(a.toNat - codeBase) / 16]? else none }

def start (f : Func) (input : ByteArray) (tid : Nat) : Option State :=
  launch stackUp f (fun n => (paramBytes n).map listMem)
    (fun r => match r with
      | .tidX => some (BitVec.ofNat 64 tid)
      | .ntidX => some (BitVec.ofNat 64 threads)
      | .tidY | .tidZ | .ctaidX | .ctaidY | .ctaidZ => some 0#64
      | .ntidY | .ntidZ | .nctaidX | .nctaidY | .nctaidZ => some 1#64
      | _ => none)
    (globMem input) (Mem.fresh bufSize)

inductive End where
  | done (m : Mem)
  | open' (what : String)
  | broken (why : String)

def finish (e : Env) : Nat → State → End
  | 0, _ => .broken "no end"
  | n + 1, s => match deep stackUp e s with
    | .next s => finish e n s
    | .exit s | .ret s => .done s.glob
    | .ask q _ => .broken s!"asks {reprStr q}"
    | .stuck (.undefined w) => .open' w
    | .stuck w => .broken (reprStr w)

def wantAt (m : Mem) (tid k : Nat) : Option UInt8 :=
  (m.get (BitVec.ofNat 64 (outBase + tid * slot + k))).map UInt8.ofBitVec

structure Tally where
  same : Nat := 0
  open' : Nat := 0
  bad : Nat := 0
  note : String := ""

def showBytes (f : Nat → Option UInt8) : String :=
  " ".intercalate ((List.range 4).map fun j =>
    let v := (List.range 8).foldl (fun v i => v + ((f (8 * j + i)).getD 0).toNat * 256 ^ i) 0
    String.ofList (hexes 16 v))

def judge (e : Env) (c : Case) (input out : ByteArray) (outAt : Nat) : Tally := Id.run do
  let mut t : Tally := {}
  for tid in [0:threads] do
    let got := fun k => some (out.get! (outAt + tid * slot + k))
    match ((start c.func input tid).map (finish e 200)).getD (.broken "no start") with
    | .done m =>
      if (List.range slot).all fun k => wantAt m tid k == got k then t := { t with same := t.same + 1 }
      else
        t := { t with bad := t.bad + 1 }
        if t.note = "" then
          t := { t with note := s!"thread {tid} in {showBytes fun k => some (input.get! (tid * slot + k))} model {showBytes (wantAt m tid)} card {showBytes got}" }
    | .open' w =>
      t := { t with open' := t.open' + 1 }
      if t.note = "" then t := { t with note := s!"open: {w}: thread {tid} in {showBytes fun k => some (input.get! (tid * slot + k))} card {showBytes got}" }
    | .broken w =>
      t := { t with bad := t.bad + 1 }
      if t.note = "" then t := { t with note := s!"thread {tid}: {w}" }
  return t

end Ptx.Probe
