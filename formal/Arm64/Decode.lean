import Arm64.Base
import Arm64.DataProcImm
import Arm64.DataProcReg
import Arm64.BranchSys
import Arm64.LoadStore
import Arm64.SimdFp

namespace Arm64

inductive Inst where
  | dataProcImm (i : DataProcImmInst)
  | branchSys (i : BranchSysInst)
  | loadStore (i : LoadStoreInst)
  | dataProcReg (i : DataProcRegInst)
  | simdFp (i : SimdFpInst)
  deriving DecidableEq, Repr

def isClrexEncoding (w : BitVec 32) : Bool :=
  (w &&& 0xfffff0ff#32) == 0xd503305f#32

def isPacEncoding (w : BitVec 32) : Bool :=
  BitVec.extractLsb' 16 16 w == 0xdac1#16

def decodeInst (w : BitVec 32) : Option Inst :=
  let op0 := BitVec.extractLsb' 25 4 w
  if op0 == 0b1000#4 || op0 == 0b1001#4 then
    (decodeDataProcImm w).map .dataProcImm
  else if op0 == 0b1010#4 || op0 == 0b1011#4 then
    if isClrexEncoding w then
      (decodeLoadStore w).map .loadStore
    else
      (decodeBranchSys w).map .branchSys
  else if op0 == 0b0100#4 || op0 == 0b0110#4 || op0 == 0b1100#4 || op0 == 0b1110#4 then
    (decodeLoadStore w).map .loadStore
  else if op0 == 0b0101#4 || op0 == 0b1101#4 then
    match decodeDataProcReg w with
    | some i => some (.dataProcReg i)
    | none =>
      if isPacEncoding w then (decodeBranchSys w).map .branchSys else none
  else if op0 == 0b0010#4 || op0 == 0b0111#4 || op0 == 0b1111#4 then
    (decodeSimdFp w).map .simdFp
  else
    none

def encodeInst : Inst → Option (BitVec 32)
  | .dataProcImm i => encodeDataProcImm i
  | .branchSys i => encodeBranchSys i
  | .loadStore i => encodeLoadStore i
  | .dataProcReg i => encodeDataProcReg i
  | .simdFp i => encodeSimdFp i

def dataProcImmName : DataProcImmInst → String
  | .adr _ _ => "adr"
  | .adrp _ _ => "adrp"
  | .addImm _ _ _ _ _ => "add_imm"
  | .addsImm _ _ _ _ _ => "adds_imm"
  | .subImm _ _ _ _ _ => "sub_imm"
  | .subsImm _ _ _ _ _ => "subs_imm"
  | .andImm _ _ _ _ _ _ => "and_imm"
  | .orrImm _ _ _ _ _ _ => "orr_imm"
  | .eorImm _ _ _ _ _ _ => "eor_imm"
  | .andsImm _ _ _ _ _ _ => "ands_imm"
  | .movn _ _ _ _ => "movn"
  | .movz _ _ _ _ => "movz"
  | .movk _ _ _ _ => "movk"
  | .sbfm _ _ _ _ _ _ => "sbfm"
  | .bfm _ _ _ _ _ _ => "bfm"
  | .ubfm _ _ _ _ _ _ => "ubfm"
  | .extr _ _ _ _ _ _ => "extr"

def dataProcRegName : DataProcRegInst → String
  | .andShifted _ _ _ _ _ _ => "and_shifted"
  | .bicShifted _ _ _ _ _ _ => "bic_shifted"
  | .orrShifted _ _ _ _ _ _ => "orr_shifted"
  | .ornShifted _ _ _ _ _ _ => "orn_shifted"
  | .eorShifted _ _ _ _ _ _ => "eor_shifted"
  | .eonShifted _ _ _ _ _ _ => "eon_shifted"
  | .andsShifted _ _ _ _ _ _ => "ands_shifted"
  | .bicsShifted _ _ _ _ _ _ => "bics_shifted"
  | .addShifted _ _ _ _ _ _ => "add_shifted"
  | .addsShifted _ _ _ _ _ _ => "adds_shifted"
  | .subShifted _ _ _ _ _ _ => "sub_shifted"
  | .subsShifted _ _ _ _ _ _ => "subs_shifted"
  | .addExt _ _ _ _ _ _ => "add_ext"
  | .addsExt _ _ _ _ _ _ => "adds_ext"
  | .subExt _ _ _ _ _ _ => "sub_ext"
  | .subsExt _ _ _ _ _ _ => "subs_ext"
  | .adc _ _ _ _ => "adc"
  | .adcs _ _ _ _ => "adcs"
  | .sbc _ _ _ _ => "sbc"
  | .sbcs _ _ _ _ => "sbcs"
  | .rmif _ _ _ => "rmif"
  | .setf8 _ => "setf8"
  | .setf16 _ => "setf16"
  | .ccmnReg _ _ _ _ _ => "ccmn_reg"
  | .ccmpReg _ _ _ _ _ => "ccmp_reg"
  | .ccmnImm _ _ _ _ _ => "ccmn_imm"
  | .ccmpImm _ _ _ _ _ => "ccmp_imm"
  | .csel _ _ _ _ _ => "csel"
  | .csinc _ _ _ _ _ => "csinc"
  | .csinv _ _ _ _ _ => "csinv"
  | .csneg _ _ _ _ _ => "csneg"
  | .madd _ _ _ _ _ => "madd"
  | .msub _ _ _ _ _ => "msub"
  | .smaddl _ _ _ _ => "smaddl"
  | .smsubl _ _ _ _ => "smsubl"
  | .smulh _ _ _ => "smulh"
  | .umaddl _ _ _ _ => "umaddl"
  | .umsubl _ _ _ _ => "umsubl"
  | .umulh _ _ _ => "umulh"
  | .udiv _ _ _ _ => "udiv"
  | .sdiv _ _ _ _ => "sdiv"
  | .lslv _ _ _ _ => "lslv"
  | .lsrv _ _ _ _ => "lsrv"
  | .asrv _ _ _ _ => "asrv"
  | .rorv _ _ _ _ => "rorv"
  | .crc32b _ _ _ => "crc32b"
  | .crc32h _ _ _ => "crc32h"
  | .crc32w _ _ _ => "crc32w"
  | .crc32x _ _ _ => "crc32x"
  | .crc32cb _ _ _ => "crc32cb"
  | .crc32ch _ _ _ => "crc32ch"
  | .crc32cw _ _ _ => "crc32cw"
  | .crc32cx _ _ _ => "crc32cx"
  | .smax _ _ _ _ => "smax"
  | .smin _ _ _ _ => "smin"
  | .umax _ _ _ _ => "umax"
  | .umin _ _ _ _ => "umin"
  | .rbit _ _ _ => "rbit"
  | .rev16 _ _ _ => "rev16"
  | .rev32 _ _ _ => "rev32"
  | .rev64 _ _ => "rev64"
  | .clz _ _ _ => "clz"
  | .cls _ _ _ => "cls"
  | .cnt _ _ _ => "cnt"
  | .ctz _ _ _ => "ctz"
  | .abs _ _ _ => "abs"

def branchSysName : BranchSysInst → String
  | .b _ => "b"
  | .bl _ => "bl"
  | .cbz _ _ _ => "cbz"
  | .cbnz _ _ _ => "cbnz"
  | .tbz _ _ _ => "tbz"
  | .tbnz _ _ _ => "tbnz"
  | .bCond _ _ => "b_cond"
  | .br _ => "br"
  | .blr _ => "blr"
  | .ret _ => "ret"
  | .braa _ _ => "braa"
  | .brab _ _ => "brab"
  | .blraa _ _ => "blraa"
  | .blrab _ _ => "blrab"
  | .retaa => "retaa"
  | .retab => "retab"
  | .svc _ => "svc"
  | .hvc _ => "hvc"
  | .smc _ => "smc"
  | .brk _ => "brk"
  | .hlt _ => "hlt"
  | .eret => "eret"
  | .eretaa => "eretaa"
  | .eretab => "eretab"
  | .pacia _ _ => "pacia"
  | .pacib _ _ => "pacib"
  | .pacda _ _ => "pacda"
  | .pacdb _ _ => "pacdb"
  | .paciza _ => "paciza"
  | .pacizb _ => "pacizb"
  | .paciasp => "paciasp"
  | .pacibsp => "pacibsp"
  | .autia _ _ => "autia"
  | .autib _ _ => "autib"
  | .autda _ _ => "autda"
  | .autdb _ _ => "autdb"
  | .autiza _ => "autiza"
  | .autizb _ => "autizb"
  | .autiasp => "autiasp"
  | .autibsp => "autibsp"
  | .xpaci _ => "xpaci"
  | .xpacd _ => "xpacd"
  | .bti .none => "bti"
  | .bti .c => "bti_c"
  | .bti .j => "bti_j"
  | .bti .jc => "bti_jc"
  | .mrs _ _ => "mrs"
  | .msrReg _ _ => "msr_reg"
  | .msrImm _ _ => "msr_imm"
  | .dmb _ _ => "dmb"
  | .dsb _ _ => "dsb"
  | .isb => "isb"
  | .sb => "sb"
  | .csdb => "csdb"
  | .ssbb => "ssbb"
  | .pssbb => "pssbb"
  | .clrbhb => "clrbhb"
  | .nop => "nop"
  | .yieldHint => "yield"
  | .wfe => "wfe"
  | .wfi => "wfi"
  | .sev => "sev"
  | .sevl => "sevl"
  | .sys (.tlbi _ _ _ _) => "tlbi"
  | .sys (.dc _ _ _ _) => "dc"
  | .sys (.ic _ _ _ _) => "ic"
  | .sys (.at _ _ _ _) => "at"

def loadStoreName : LoadStoreInst → String
  | .ldstReg true _ _ _ _ _ _ => "ldr"
  | .ldstReg false _ _ _ _ _ _ => "str"
  | .ldrLit _ _ _ => "ldr_lit"
  | .ldtr _ _ _ _ _ _ => "ldtr"
  | .sttr _ _ _ _ => "sttr"
  | .ldnp _ _ _ _ _ => "ldnp"
  | .stnp _ _ _ _ _ => "stnp"
  | .ldnpFp _ _ _ _ _ => "ldnp_fp"
  | .stnpFp _ _ _ _ _ => "stnp_fp"
  | .ldp _ _ _ _ _ => "ldp"
  | .stp _ _ _ _ _ => "stp"
  | .ldar _ _ _ => "ldar"
  | .stlr _ _ _ => "stlr"
  | .ldapr _ _ _ => "ldapr"
  | .ldapur _ _ _ _ _ _ => "ldapur"
  | .stlur _ _ _ _ => "stlur"
  | .ldxr _ _ _ _ => "ldxr"
  | .stxr _ _ _ _ _ => "stxr"
  | .ldxp _ _ _ _ _ => "ldxp"
  | .stxp _ _ _ _ _ _ => "stxp"
  | .clrex _ => "clrex"
  | .ldAtomic _ _ _ _ _ _ => "ldatomic"
  | .swp _ _ _ _ _ => "swp"
  | .cas _ _ _ _ _ => "cas"
  | .casp _ _ _ _ _ => "casp"
  | .ldrFp _ _ _ _ => "ldr_fp"
  | .strFp _ _ _ _ => "str_fp"
  | .ldpFp _ _ _ _ _ => "ldp_fp"
  | .stpFp _ _ _ _ _ => "stp_fp"

def simdFpName : SimdFpInst → String
  | .fadd _ _ _ _ => "fadd"
  | .fsub _ _ _ _ => "fsub"
  | .fmul _ _ _ _ => "fmul"
  | .fdiv _ _ _ _ => "fdiv"
  | .fnmul _ _ _ _ => "fnmul"
  | .fmovImm _ _ _ => "fmov_imm"
  | .fmadd _ _ _ _ _ => "fmadd"
  | .fabs _ _ _ => "fabs"
  | .fneg _ _ _ => "fneg"
  | .fmovReg _ _ _ => "fmov_reg"
  | .fcmp _ _ _ _ _ => "fcmp"
  | .fccmp _ _ _ _ _ _ => "fccmp"
  | .fcsel _ _ _ _ _ => "fcsel"
  | .scvtf _ _ _ _ => "scvtf"
  | .ucvtf _ _ _ _ => "ucvtf"
  | .fcvtzs _ _ _ _ => "fcvtzs"
  | .fcvtzu _ _ _ _ => "fcvtzu"
  | .fmovGpr _ _ _ => "fmov_gpr"
  | .dupGpr _ _ _ => "dup_gpr"
  | .dupElem _ _ _ _ => "dup_elem"
  | .insGpr _ _ _ _ => "ins_gpr"
  | .insElem _ _ _ _ _ => "ins_elem"
  | .umov _ _ _ _ => "umov"
  | .smov _ _ _ _ _ => "smov"
  | .ext _ _ _ _ _ => "ext"
  | .tbl _ _ _ _ => "tbl"
  | .tbx _ _ _ _ => "tbx"
  | .uzp1 _ _ _ _ => "uzp1"
  | .uzp2 _ _ _ _ => "uzp2"
  | .zip1 _ _ _ _ => "zip1"
  | .zip2 _ _ _ _ => "zip2"
  | .trn1 _ _ _ _ => "trn1"
  | .trn2 _ _ _ _ => "trn2"
  | .rev16 _ _ _ => "vrev16"
  | .rev32 _ _ _ => "vrev32"
  | .rev64 _ _ _ => "vrev64"
  | .addV _ _ _ _ => "add_v"
  | .subV _ _ _ _ => "sub_v"
  | .mulV _ _ _ _ => "mul_v"
  | .sqadd _ _ _ _ => "sqadd"
  | .uqadd _ _ _ _ => "uqadd"
  | .sqsub _ _ _ _ => "sqsub"
  | .uqsub _ _ _ _ => "uqsub"
  | .andV _ _ _ _ => "and_v"
  | .bicV _ _ _ _ => "bic_v"
  | .orrV _ _ _ _ => "orr_v"
  | .ornV _ _ _ _ => "orn_v"
  | .eorV _ _ _ _ => "eor_v"
  | .bsl _ _ _ _ => "bsl"
  | .bit _ _ _ _ => "bit"
  | .bif _ _ _ _ => "bif"
  | .cmeq _ _ _ _ => "cmeq"
  | .cmhi _ _ _ _ => "cmhi"
  | .cmhs _ _ _ _ => "cmhs"
  | .cmgt _ _ _ _ => "cmgt"
  | .cmge _ _ _ _ => "cmge"
  | .cmtst _ _ _ _ => "cmtst"
  | .shlV _ _ _ _ => "shl_v"
  | .ushrV _ _ _ _ => "ushr_v"
  | .sshrV _ _ _ _ => "sshr_v"
  | .addv _ _ _ => "addv"
  | .umaxv _ _ _ => "umaxv"
  | .uminv _ _ _ => "uminv"
  | .smaxv _ _ _ => "smaxv"
  | .sminv _ _ _ => "sminv"
  | .cntV _ _ _ => "cnt_v"
  | .rbitV _ _ _ => "rbit_v"
  | .aese _ _ => "aese"
  | .aesd _ _ => "aesd"
  | .aesmc _ _ => "aesmc"
  | .aesimc _ _ => "aesimc"
  | .pmull _ _ _ _ => "pmull"
  | .ptrue _ _ _ => "ptrue"
  | .whilelt _ _ _ _ _ => "whilelt"
  | .addSve _ _ _ _ => "add_sve"
  | .movSve _ _ _ _ => "mov_sve"

def instName : Inst → String
  | .dataProcImm i => "dataProcImm:" ++ dataProcImmName i
  | .branchSys i => "branchSys:" ++ branchSysName i
  | .loadStore i => "loadStore:" ++ loadStoreName i
  | .dataProcReg i => "dataProcReg:" ++ dataProcRegName i
  | .simdFp i => "simdFp:" ++ simdFpName i

private theorem op0_of_group5 (v : BitVec 32) (h : BitVec.extractLsb' 24 5 v = 16#5) :
    BitVec.extractLsb' 25 4 v = 0b1000#4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk0 := congrArg (fun x => x.getLsbD (k + 1)) h
  simp only [BitVec.getLsbD_extractLsb'] at hk0 ⊢
  have h1 : decide (k + 1 < 5) = true := by simp; omega
  have h2 : decide (k < 4) = true := by simp; omega
  rw [h1, Bool.true_and, show 24 + (k + 1) = 25 + k by omega] at hk0
  rw [h2, Bool.true_and, hk0]
  match k, hk with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

private theorem op0_of_group6 (v : BitVec 32) (g : BitVec 6) (r : BitVec 4)
    (h : BitVec.extractLsb' 23 6 v = g)
    (hr : BitVec.extractLsb' 2 4 g = r) :
    BitVec.extractLsb' 25 4 v = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk0 := congrArg (fun x => x.getLsbD (k + 2)) h
  have hkr := congrArg (fun x => x.getLsbD k) hr
  simp only [BitVec.getLsbD_extractLsb'] at hk0 hkr ⊢
  have h1 : decide (k + 2 < 6) = true := by simp; omega
  have h2 : decide (k < 4) = true := by simp; omega
  rw [h1, Bool.true_and, show 23 + (k + 2) = 25 + k by omega] at hk0
  rw [h2, Bool.true_and] at hkr ⊢
  rw [hk0, ← hkr, show 2 + k = k + 2 by omega]

private theorem encodeDataProcImm_op0 (i : DataProcImmInst) (w : BitVec 32)
    (h : encodeDataProcImm i = some w) :
    BitVec.extractLsb' 25 4 w = 0b1000#4 ∨ BitVec.extractLsb' 25 4 w = 0b1001#4 := by
  have hd : decodeDataProcImm w = some i := decode_encode_roundtrip i w h
  unfold decodeDataProcImm at hd
  dsimp only at hd
  split at hd
  · exact Or.inl (op0_of_group5 w (eq_of_beq ‹_›))
  · split at hd
    · exact Or.inl (op0_of_group6 w 0x22#6 0b1000#4 (eq_of_beq ‹_›) rfl)
    · split at hd
      · exact Or.inr (op0_of_group6 w 0x24#6 0b1001#4 (eq_of_beq ‹_›) rfl)
      · split at hd
        · exact Or.inr (op0_of_group6 w 0x25#6 0b1001#4 (eq_of_beq ‹_›) rfl)
        · split at hd
          · exact Or.inr (op0_of_group6 w 0x26#6 0b1001#4 (eq_of_beq ‹_›) rfl)
          · split at hd
            · exact Or.inr (op0_of_group6 w 0x27#6 0b1001#4 (eq_of_beq ‹_›) rfl)
            · contradiction

theorem decodeInst_encodeInst_dataProcImm (i : DataProcImmInst) (w : BitVec 32)
    (h : encodeInst (.dataProcImm i) = some w) :
    decodeInst w = some (.dataProcImm i) := by
  have hop0 := encodeDataProcImm_op0 i w h
  have hd : decodeDataProcImm w = some i := decode_encode_roundtrip i w h
  unfold decodeInst
  rcases hop0 with h0 | h0 <;> simp [h0, hd]

theorem decodeInst_encodeInst_dataProcReg (i : DataProcRegInst) (w : BitVec 32)
    (h : encodeInst (.dataProcReg i) = some w)
    (hop : BitVec.extractLsb' 25 4 w = 0b0101#4 ∨ BitVec.extractLsb' 25 4 w = 0b1101#4) :
    decodeInst w = some (.dataProcReg i) := by
  have hd : decodeDataProcReg w = some i := decode_encode_all i w h
  unfold decodeInst
  rcases hop with h0 | h0 <;> simp [h0, hd]

theorem decodeInst_branchSys_b (imm26 : BitVec 26) :
    decodeInst (0x14000000#32 ||| BitVec.zeroExtend 32 imm26) = some (.branchSys (.b imm26)) := by
  have h := decode_encode_b imm26
  have hop :
      BitVec.extractLsb' 25 4 (0x14000000#32 ||| BitVec.zeroExtend 32 imm26) = 0b1010#4 ∨
      BitVec.extractLsb' 25 4 (0x14000000#32 ||| BitVec.zeroExtend 32 imm26) = 0b1011#4 := by
    by_cases hb : imm26.getLsbD 25 = true
    · right
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
      rw [show decide (k < 4) = true by simp; omega, Bool.true_and]
      match k, hk with
      | 0, _ => simp [hb]
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
    · left
      have hbf : imm26.getLsbD 25 = false := by cases h0 : imm26.getLsbD 25 <;> simp_all
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
      rw [show decide (k < 4) = true by simp; omega, Bool.true_and]
      match k, hk with
      | 0, _ => simp; exact hbf
      | 1, _ => simp
      | 2, _ => simp
      | 3, _ => simp
  have hclrex : isClrexEncoding (0x14000000#32 ||| BitVec.zeroExtend 32 imm26) = false := by
    unfold isClrexEncoding
    rw [beq_eq_false_iff_ne]
    intro heq
    have hb := congrArg (fun x => x.getLsbD 31) heq
    simp at hb
  unfold decodeInst
  rcases hop with h0 | h0 <;> simp [h0, hclrex, h]

theorem decodeInst_clrex (crm : BitVec 4) :
    decodeInst (0xd5033#20 ++ crm ++ 0x5f#8) = some (.loadStore (.clrex crm)) := by
  have hd : decodeLoadStore (0xd5033#20 ++ crm ++ 0x5f#8) = some (.clrex crm) := by
    have h0 := decode_encode_clrex crm
    simpa [encodeLoadStore] using h0
  have hop : BitVec.extractLsb' 25 4 (0xd5033#20 ++ crm ++ 0x5f#8) = 0b1010#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have h1 : ¬(25 + k < 8) := by omega
    have h2 : ¬(25 + k - 8 < 4) := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    rw [show decide (k < 4) = true from by simp; omega, Bool.true_and,
        ite_eq_right h1, ite_eq_right h2]
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  have hclrex : isClrexEncoding (0xd5033#20 ++ crm ++ 0x5f#8) = true := by
    unfold isClrexEncoding
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
    by_cases h8 : k < 8
    · rw [ite_eq_left h8]
      match k, h8 with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
    · rw [ite_eq_right h8]
      by_cases h12 : k < 12
      · rw [ite_eq_left (by omega)]
        match k, h8, h12 with
        | 8, _, _ => simp
        | 9, _, _ => simp
        | 10, _, _ => simp
        | 11, _, _ => simp
      · rw [ite_eq_right (by omega)]
        have : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
               k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨
               k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold decodeInst
  simp [hop, hclrex, hd]

theorem decodeInst_nop :
    decodeInst 0xd503201f#32 = some (.branchSys .nop) := by
  decide

theorem decodeInst_paciasp :
    decodeInst 0xd503233f#32 = some (.branchSys .paciasp) := by
  decide

theorem decodeInst_bti_c :
    decodeInst 0xd503245f#32 = some (.branchSys (.bti .c)) := by
  decide

theorem decodeInst_mrs_sctlr :
    decodeInst 0xd5381000#32 = some (.branchSys (.mrs 0#5 SysRegId.SCTLR_EL1)) := by
  decide

theorem decodeInst_tlbi_vmalle1is :
    decodeInst 0xd508831f#32 = some (.branchSys (.sys (.tlbi 0#3 3#4 0#3 31#5))) := by
  decide

theorem decodeInst_dc_civac :
    decodeInst 0xd50b7e20#32 = some (.branchSys (.sys (.dc 3#3 14#4 1#3 0#5))) := by
  decide

theorem decodeInst_ic_ialluis :
    decodeInst 0xd508711f#32 = some (.branchSys (.sys (.ic 0#3 1#4 0#3 31#5))) := by
  decide

theorem decodeInst_add_x0_x1_x2 :
    decodeInst 0x8b020020#32 = some (.dataProcReg (.addShifted true 0#5 1#5 2#5 .lsl 0#6)) := by
  decide

theorem decodeInst_ldr_x0_x1 :
    decodeInst 0xf9400020#32 = some (.loadStore (.ldstReg true false false .x64 0#5 1#5 (.uimm 0#12))) := by
  decide

theorem decodeInst_fadd_s0_s1_s2 :
    decodeInst 0x1e222820#32 = some (.simdFp (.fadd .f32 0#5 1#5 2#5)) := by
  decide

theorem decodeInst_ptrue_p0_b :
    decodeInst 0x2518e3e0#32 = some (.simdFp (.ptrue .b 0#4 31#5)) := by
  decide

theorem decodeInst_aese_v0_v1 :
    decodeInst 0x4e284820#32 = some (.simdFp (.aese 0#5 1#5)) := by
  decide

theorem decodeInst_unknown_udf :
    decodeInst 0x00000000#32 = none := by
  decide

end Arm64
