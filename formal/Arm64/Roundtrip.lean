import Arm64.Base
import Arm64.DataProcImm
import Arm64.DataProcReg
import Arm64.BranchSys
import Arm64.LoadStore
import Arm64.SimdFp
import Arm64.Decode

namespace Arm64

def CanonicalDataProcImm : DataProcImmInst → Bool
  | .adr _ _ => true
  | .adrp _ _ => true
  | .addImm _ _ _ _ _ => true
  | .addsImm _ _ _ _ _ => true
  | .subImm _ _ _ _ _ => true
  | .subsImm _ _ _ _ _ => true
  | .andImm is64 n immr imms _ _ =>
    (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome
  | .orrImm is64 n immr imms _ _ =>
    (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome
  | .eorImm is64 n immr imms _ _ =>
    (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome
  | .andsImm is64 n immr imms _ _ =>
    (decodeBitMasks (if is64 then 64 else 32) n imms immr true).isSome
  | .movn is64 hw _ _ => validMoveWideHw is64 hw
  | .movz is64 hw _ _ => validMoveWideHw is64 hw
  | .movk is64 hw _ _ => validMoveWideHw is64 hw
  | .sbfm is64 n immr imms _ _ => validBitfield is64 n immr imms
  | .bfm is64 n immr imms _ _ => validBitfield is64 n immr imms
  | .ubfm is64 n immr imms _ _ => validBitfield is64 n immr imms
  | .extr is64 n _ imms _ _ => validExtr is64 n imms

def CanonicalDataProcReg : DataProcRegInst → Bool
  | .andShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .bicShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .orrShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .ornShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .eorShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .eonShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .andsShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .bicsShifted is64 _ _ _ _ imm6 => is64 || imm6.toNat < 32
  | .addShifted is64 _ _ _ shift imm6 => shift != .ror && (is64 || imm6.toNat < 32)
  | .addsShifted is64 _ _ _ shift imm6 => shift != .ror && (is64 || imm6.toNat < 32)
  | .subShifted is64 _ _ _ shift imm6 => shift != .ror && (is64 || imm6.toNat < 32)
  | .subsShifted is64 _ _ _ shift imm6 => shift != .ror && (is64 || imm6.toNat < 32)
  | .addExt _ _ _ _ _ imm3 => imm3.toNat ≤ 4
  | .addsExt _ _ _ _ _ imm3 => imm3.toNat ≤ 4
  | .subExt _ _ _ _ _ imm3 => imm3.toNat ≤ 4
  | .subsExt _ _ _ _ _ imm3 => imm3.toNat ≤ 4
  | .adc _ _ _ _ => true
  | .adcs _ _ _ _ => true
  | .sbc _ _ _ _ => true
  | .sbcs _ _ _ _ => true
  | .rmif _ _ _ => true
  | .setf8 _ => true
  | .setf16 _ => true
  | .ccmnReg _ _ _ _ _ => true
  | .ccmpReg _ _ _ _ _ => true
  | .ccmnImm _ _ _ _ _ => true
  | .ccmpImm _ _ _ _ _ => true
  | .csel _ _ _ _ _ => true
  | .csinc _ _ _ _ _ => true
  | .csinv _ _ _ _ _ => true
  | .csneg _ _ _ _ _ => true
  | .madd _ _ _ _ _ => true
  | .msub _ _ _ _ _ => true
  | .smaddl _ _ _ _ => true
  | .smsubl _ _ _ _ => true
  | .smulh _ _ _ => true
  | .umaddl _ _ _ _ => true
  | .umsubl _ _ _ _ => true
  | .umulh _ _ _ => true
  | .udiv _ _ _ _ => true
  | .sdiv _ _ _ _ => true
  | .lslv _ _ _ _ => true
  | .lsrv _ _ _ _ => true
  | .asrv _ _ _ _ => true
  | .rorv _ _ _ _ => true
  | .crc32b _ _ _ => true
  | .crc32h _ _ _ => true
  | .crc32w _ _ _ => true
  | .crc32x _ _ _ => true
  | .crc32cb _ _ _ => true
  | .crc32ch _ _ _ => true
  | .crc32cw _ _ _ => true
  | .crc32cx _ _ _ => true
  | .rbit _ _ _ => true
  | .rev16 _ _ _ => true
  | .rev32 _ _ _ => true
  | .rev64 _ _ => true
  | .clz _ _ _ => true
  | .cls _ _ _ => true
  | .cnt _ _ _ => true
  | .ctz _ _ _ => true
  | .abs _ _ _ => true
  | .smax _ _ _ _ => true
  | .smin _ _ _ _ => true
  | .umax _ _ _ _ => true
  | .umin _ _ _ _ => true

def CanonicalBranchSys : BranchSysInst → Bool
  | .b _ => true
  | .bl _ => true
  | .cbz _ _ _ => true
  | .cbnz _ _ _ => true
  | .tbz _ _ _ => true
  | .tbnz _ _ _ => true
  | .bCond _ _ => true
  | .br _ => true
  | .blr _ => true
  | .ret _ => true
  | .braa _ _ => true
  | .brab _ _ => true
  | .blraa _ _ => true
  | .blrab _ _ => true
  | .retaa => true
  | .retab => true
  | .svc _ => true
  | .hvc _ => true
  | .smc _ => true
  | .brk _ => true
  | .hlt _ => true
  | .eret => true
  | .eretaa => true
  | .eretab => true
  | .pacia _ _ => true
  | .pacib _ _ => true
  | .pacda _ _ => true
  | .pacdb _ _ => true
  | .paciza _ => true
  | .pacizb _ => true
  | .paciasp => true
  | .pacibsp => true
  | .autia _ _ => true
  | .autib _ _ => true
  | .autda _ _ => true
  | .autdb _ _ => true
  | .autiza _ => true
  | .autizb _ => true
  | .autiasp => true
  | .autibsp => true
  | .xpaci _ => true
  | .xpacd _ => true
  | .bti _ => true
  | .mrs _ reg => reg.op0 == 2#2 || reg.op0 == 3#2
  | .msrReg reg _ => reg.op0 == 2#2 || reg.op0 == 3#2
  | .msrImm _ _ => true
  | .dmb _ _ => true
  | .dsb dom kind => encodeBarrierCrm dom kind != 0#4 && encodeBarrierCrm dom kind != 4#4
  | .isb => true
  | .sb => true
  | .csdb => true
  | .ssbb => true
  | .pssbb => true
  | .clrbhb => true
  | .nop => true
  | .yieldHint => true
  | .wfe => true
  | .wfi => true
  | .sev => true
  | .sevl => true
  | .sys (.tlbi op1 crm op2 _) => isValidTlbiOp op1 crm op2
  | .sys (.dc op1 crm op2 _) => isValidDcOp op1 crm op2
  | .sys (.ic op1 crm op2 _) => isValidIcOp op1 crm op2
  | .sys (.at op1 crm op2 _) => isValidAtOp op1 crm op2

def validAddrMode : AddrMode → Bool
  | .regOffset _ ext _ => extendOptionValid ext
  | _ => true

def validLoadOpc (signed target64 : Bool) (size : AccessSize) : Bool :=
  if !signed then !target64
  else if target64 then size != .x64
  else size == .b8 || size == .h16

def CanonicalLoadStore : LoadStoreInst → Bool
  | .ldstReg isLoad signed target64 size _ _ mode =>
    (if !isLoad then !signed && !target64 else validLoadOpc signed target64 size) &&
    validAddrMode mode
  | .ldrLit _ _ _ => true
  | .ldtr signed target64 size _ _ _ => validLoadOpc signed target64 size
  | .sttr _ _ _ _ => true
  | .ldnp width _ _ _ _ => width != .sw64
  | .stnp width _ _ _ _ => width != .sw64
  | .ldnpFp _ _ _ _ _ => true
  | .stnpFp _ _ _ _ _ => true
  | .ldp _ _ _ _ _ => true
  | .stp width _ _ _ _ => width != .sw64
  | .ldar _ _ _ => true
  | .stlr _ _ _ => true
  | .ldapr _ _ _ => true
  | .ldapur signed target64 size _ _ _ => validLoadOpc signed target64 size
  | .stlur _ _ _ _ => true
  | .ldxr _ _ _ _ => true
  | .stxr _ _ _ _ _ => true
  | .ldxp _ _ _ _ _ => true
  | .stxp _ _ _ _ _ _ => true
  | .clrex _ => true
  | .ldAtomic _ _ _ _ _ _ => true
  | .swp _ _ _ _ _ => true
  | .cas _ _ _ _ _ => true
  | .casp _ _ rs rt _ => !(rs.getLsbD 0) && !(rt.getLsbD 0)
  | .ldrFp _ _ _ mode => validAddrMode mode
  | .strFp _ _ _ mode => validAddrMode mode
  | .ldpFp _ _ _ _ _ => true
  | .stpFp _ _ _ _ _ => true

def CanonicalSimdFp : SimdFpInst → Bool
  | .fcmp _ _ rm isZero _ => !isZero || rm == 0#5
  | .fccmp _ _ _ _ _ _ => true
  | .fcsel _ _ _ _ _ => true
  | .fabs _ _ _ => true
  | .fneg _ _ _ => true
  | .fmovReg _ _ _ => true
  | .fmovGpr _ _ _ => true
  | .fadd _ _ _ _ => true
  | .fsub _ _ _ _ => true
  | .fmul _ _ _ _ => true
  | .fdiv _ _ _ _ => true
  | .fnmul _ _ _ _ => true
  | .fmovImm _ _ _ => true
  | .fmadd _ _ _ _ _ => true
  | .scvtf _ _ _ _ => true
  | .ucvtf _ _ _ _ => true
  | .fcvtzs _ _ _ _ => true
  | .fcvtzu _ _ _ _ => true
  | .dupGpr sh _ _ => (encodeImm5 sh.elemBits 0).isSome
  | .dupElem sh _ _ idx => (encodeImm5 sh.elemBits idx).isSome
  | .insGpr eb _ _ idx => (encodeImm5 eb idx).isSome
  | .insElem eb _ _ dstIdx srcIdx => (encodeImm5 eb dstIdx).isSome && (encodeImm4 eb srcIdx).isSome
  | .umov eb _ _ idx => (encodeImm5 eb idx).isSome
  | .smov eb dst64 _ _ idx =>
    (if dst64 then eb < 64 else eb < 32) && (encodeImm5 eb idx).isSome
  | .ext isQ _ _ _ imm4 => isQ || !(imm4.getLsbD 3)
  | .tbl _ _ _ _ => true
  | .tbx _ _ _ _ => true
  | .uzp1 _ _ _ _ => true
  | .uzp2 _ _ _ _ => true
  | .zip1 _ _ _ _ => true
  | .zip2 _ _ _ _ => true
  | .trn1 _ _ _ _ => true
  | .trn2 _ _ _ _ => true
  | .rev16 sh _ _ => sh.elemBits == 8
  | .rev32 sh _ _ => sh.elemBits ≤ 16
  | .rev64 sh _ _ => sh.elemBits ≤ 32
  | .addV _ _ _ _ => true
  | .subV _ _ _ _ => true
  | .mulV sh _ _ _ => sh.elemBits ≤ 32
  | .sqadd _ _ _ _ => true
  | .uqadd _ _ _ _ => true
  | .sqsub _ _ _ _ => true
  | .uqsub _ _ _ _ => true
  | .andV _ _ _ _ => true
  | .bicV _ _ _ _ => true
  | .orrV _ _ _ _ => true
  | .ornV _ _ _ _ => true
  | .eorV _ _ _ _ => true
  | .bsl _ _ _ _ => true
  | .bit _ _ _ _ => true
  | .bif _ _ _ _ => true
  | .cmeq _ _ _ _ => true
  | .cmhi _ _ _ _ => true
  | .cmhs _ _ _ _ => true
  | .cmgt _ _ _ _ => true
  | .cmge _ _ _ _ => true
  | .cmtst _ _ _ _ => true
  | .shlV sh _ _ shift => (encodeShiftImm sh false shift).isSome
  | .ushrV sh _ _ shift => (encodeShiftImm sh true shift).isSome
  | .sshrV sh _ _ shift => (encodeShiftImm sh true shift).isSome
  | .addv sh _ _ => sh != .d2 && sh != .s2
  | .umaxv sh _ _ => sh != .d2 && sh != .s2
  | .uminv sh _ _ => sh != .d2 && sh != .s2
  | .smaxv sh _ _ => sh != .d2 && sh != .s2
  | .sminv sh _ _ => sh != .d2 && sh != .s2
  | .cntV _ _ _ => true
  | .rbitV _ _ _ => true
  | .aese _ _ => true
  | .aesd _ _ => true
  | .aesmc _ _ => true
  | .aesimc _ _ => true
  | .pmull _ _ _ _ => true
  | .ptrue _ _ _ => true
  | .whilelt _ _ _ _ _ => true
  | .addSve _ _ _ _ => true
  | .movSve _ _ _ _ => true

def CanonicalInst : Inst → Bool
  | .dataProcImm i => CanonicalDataProcImm i
  | .dataProcReg i => CanonicalDataProcReg i
  | .branchSys i => CanonicalBranchSys i
  | .loadStore i => CanonicalLoadStore i
  | .simdFp i => CanonicalSimdFp i

private theorem bv_lsb_ge {n : Nat} (x : BitVec n) (k : Nat) (h : n ≤ k) :
    x.getLsbD k = false :=
  BitVec.getLsbD_of_ge x k h

private theorem bv_lsb_append_left {n m i : Nat} (a : BitVec n) (b : BitVec m) (h : m ≤ i) :
    (a ++ b).getLsbD i = a.getLsbD (i - m) := by
  rw [BitVec.getLsbD_append, ite_eq_right (by omega)]

private theorem bv_lsb_append_right {n m i : Nat} (a : BitVec n) (b : BitVec m) (h : i < m) :
    (a ++ b).getLsbD i = b.getLsbD i := by
  rw [BitVec.getLsbD_append, ite_eq_left h]

private theorem bv_ext_append_left {n m start len : Nat} (a : BitVec n) (b : BitVec m) (h : m ≤ start) :
    BitVec.extractLsb' start len (a ++ b) = BitVec.extractLsb' (start - m) len a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  rw [show decide (i < len) = true from by simp [hi], Bool.true_and, Bool.true_and]
  rw [bv_lsb_append_left a b (by omega)]
  congr 1; omega

private theorem bv_ext_append_right {n m start len : Nat} (a : BitVec n) (b : BitVec m)
    (h : start + len ≤ m) :
    BitVec.extractLsb' start len (a ++ b) = BitVec.extractLsb' start len b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  rw [show decide (i < len) = true from by simp [hi], Bool.true_and, Bool.true_and]
  exact bv_lsb_append_right a b (by omega)

private theorem bv_ext_self {n : Nat} (a : BitVec n) :
    BitVec.extractLsb' 0 n a = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', show decide (i < n) = true from by simp [hi], Bool.true_and, Nat.zero_add]

private theorem bv_lsb_zext_shift {n : Nat} (x : BitVec n) (s k : Nat) :
    (BitVec.zeroExtend 32 x <<< s).getLsbD k =
      if k < s then false else if k < 32 then x.getLsbD (k - s) else false := by
  by_cases hlt32 : k < 32
  · rw [BitVec.getLsbD_shiftLeft, show decide (k < 32) = true from by simp [hlt32], Bool.true_and]
    by_cases hks : k < s
    · simp [hks]
    · simp only [hks, hlt32, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
      have hsub : k - s < 32 := by omega
      change (BitVec.setWidth 32 x).getLsbD (k - s) = x.getLsbD (k - s)
      rw [BitVec.getLsbD_setWidth, show decide (k - s < 32) = true from by simp [hsub], Bool.true_and]
  · have hge : (BitVec.zeroExtend 32 x <<< s).getLsbD k = false :=
      BitVec.getLsbD_of_ge (BitVec.zeroExtend 32 x <<< s) k (by omega)
    rw [hge]
    by_cases hks : k < s <;> simp [hks, hlt32]

private theorem bv_lsb_eq_of_ext_zero {c : BitVec 32} {s n k : Nat}
    (h : BitVec.extractLsb' s n c = 0#n) (h1 : s ≤ k) (h2 : k < s + n) :
    c.getLsbD k = false := by
  have hb := congrArg (fun v => v.getLsbD (k - s)) h
  rw [BitVec.getLsbD_extractLsb', show decide (k - s < n) = true from by simp; omega,
      Bool.true_and, show s + (k - s) = k by omega] at hb
  simpa using hb

private theorem bv_lsb_or_zero {a b : BitVec 32} {k : Nat}
    (ha : a.getLsbD k = false) (hb : b.getLsbD k = false) :
    (a ||| b).getLsbD k = false := by
  rw [BitVec.getLsbD_or, ha, hb]; rfl

private theorem bv_lsb_or_shift {n : Nat} (base : BitVec 32) (x : BitVec n) (s k : Nat) :
    (base ||| (BitVec.zeroExtend 32 x <<< s)).getLsbD k =
      (base.getLsbD k || if k < s then false else if k < 32 then x.getLsbD (k - s) else false) := by
  rw [BitVec.getLsbD_or, bv_lsb_zext_shift]

private theorem bv_lsb_or_shift_out {n : Nat} (c : BitVec 32) (x : BitVec n) (s k : Nat)
    (hout : k < s ∨ s + n ≤ k) :
    (c ||| (BitVec.zeroExtend 32 x <<< s)).getLsbD k = c.getLsbD k := by
  rw [bv_lsb_or_shift]
  rcases hout with h | h
  · simp [h]
  · by_cases hlt32 : k < 32
    · by_cases hks : k < s
      · simp [hks]
      · simp [hks, hlt32, bv_lsb_ge x (k - s) (by omega)]
    · simp [hlt32]

private theorem bv_lsb_or_zext_out {n k : Nat} (c : BitVec 32) (x : BitVec n) (h : n ≤ k) :
    (c ||| BitVec.zeroExtend 32 x).getLsbD k = c.getLsbD k := by
  simpa [BitVec.shiftLeft_zero] using bv_lsb_or_shift_out c x 0 k (Or.inr (by omega))

private theorem bv_ext_or_shift_out {n start len : Nat} (c : BitVec 32) (x : BitVec n) (s : Nat)
    (hout : start + len ≤ s ∨ s + n ≤ start) :
    BitVec.extractLsb' start len (c ||| (BitVec.zeroExtend 32 x <<< s)) = BitVec.extractLsb' start len c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  rw [show decide (i < len) = true from by simp [hi], Bool.true_and, Bool.true_and]
  exact bv_lsb_or_shift_out c x s (start + i) (by omega)

private theorem bv_ext_or_shift_in {n : Nat} (c : BitVec 32) (x : BitVec n) (s : Nat)
    (hlo : ∀ k, s ≤ k → k < s + n → c.getLsbD k = false)
    (hhi : s + n ≤ 32) :
    BitVec.extractLsb' s n (c ||| (BitVec.zeroExtend 32 x <<< s)) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', show decide (i < n) = true from by simp [hi], Bool.true_and]
  rw [bv_lsb_or_shift, hlo (s + i) (by omega) (by omega)]
  simp [show ¬(s + i < s) by omega, show s + i < 32 by omega, show s + i - s = i by omega]

private theorem bv_ext_or_zext_in {n : Nat} (c : BitVec 32) (x : BitVec n)
    (hlo : ∀ k, k < n → c.getLsbD k = false) (hhi : n ≤ 32) :
    BitVec.extractLsb' 0 n (c ||| BitVec.zeroExtend 32 x) = x := by
  simpa [BitVec.shiftLeft_zero] using bv_ext_or_shift_in c x 0 (fun k _ hk => hlo k (by omega)) (by omega)

private theorem bv_ext_or_zext_out {n start len : Nat} (c : BitVec 32) (x : BitVec n) (hout : n ≤ start) :
    BitVec.extractLsb' start len (c ||| BitVec.zeroExtend 32 x) = BitVec.extractLsb' start len c := by
  simpa [BitVec.shiftLeft_zero] using bv_ext_or_shift_out (start := start) (len := len) c x 0 (Or.inr (by omega))

private theorem bv_and_or_shift {n : Nat} (c mask target : BitVec 32) (x : BitVec n) (s : Nat)
    (hmask : ∀ k, s ≤ k → k < s + n → mask.getLsbD k = false)
    (hc : c &&& mask = target) :
    (c ||| (BitVec.zeroExtend 32 x <<< s)) &&& mask = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_and, bv_lsb_or_shift]
  by_cases hin : s ≤ k ∧ k < s + n
  · rw [hmask k hin.1 hin.2, Bool.and_false]
    have hck := congrArg (fun v => v.getLsbD k) hc
    rw [BitVec.getLsbD_and, hmask k hin.1 hin.2, Bool.and_false] at hck
    exact hck
  · have hx : (if k < s then false else if k < 32 then x.getLsbD (k - s) else false) = false := by
      by_cases hks : k < s
      · simp [hks]
      · simp [hks, hk, bv_lsb_ge x (k - s) (by omega)]
    rw [hx, Bool.or_false, ← BitVec.getLsbD_and]
    exact congrArg (fun v => v.getLsbD k) hc

private theorem bv_and_or_zext {n : Nat} (c mask target : BitVec 32) (x : BitVec n)
    (hmask : ∀ k, k < n → mask.getLsbD k = false) (hc : c &&& mask = target) :
    (c ||| BitVec.zeroExtend 32 x) &&& mask = target := by
  simpa [BitVec.shiftLeft_zero] using bv_and_or_shift c mask target x 0 (fun k _ hk => hmask k (by omega)) hc

private theorem bv_ne_of_lsb {w c : BitVec 32} (k : Nat) (h : w.getLsbD k ≠ c.getLsbD k) :
    w ≠ c := fun heq => h (congrArg (fun v => v.getLsbD k) heq)

private theorem bv_and_ne_of_lsb {w mask c : BitVec 32} (k : Nat)
    (hm : mask.getLsbD k = true) (h : w.getLsbD k ≠ c.getLsbD k) :
    (w &&& mask) ≠ c := fun heq => by
  have hb := congrArg (fun v => v.getLsbD k) heq
  rw [BitVec.getLsbD_and, hm, Bool.and_true] at hb
  exact h hb

private theorem bv_lsb_eq_of_ext {w : BitVec 32} {start len i : Nat} {v : BitVec len}
    (h : BitVec.extractLsb' start len w = v) (hi : i < len) :
    w.getLsbD (start + i) = v.getLsbD i := by
  have hb := congrArg (fun x => x.getLsbD i) h
  rw [BitVec.getLsbD_extractLsb', show decide (i < len) = true from by simp [hi], Bool.true_and] at hb
  exact hb

private theorem bit1_zero_lsb : (0#1 : BitVec 1).getLsbD 0 = false := rfl
private theorem bit1_one_lsb : (1#1 : BitVec 1).getLsbD 0 = true := rfl
private theorem encBit_lsb (b : Bool) : (encBit b).getLsbD 0 = b := by cases b <;> rfl
private theorem fpPrec_rt (p : FpPrec) : FpPrec.fromFtypeBits p.ftypeBits = some p := by
  cases p <;> rfl
private theorem vecShape_rt (sh : VecShape) : VecShape.fromQSize sh.isQ sh.sizeCode = some sh := by
  cases sh <;> rfl
private theorem sveElemSize_rt (es : SveElemSize) : SveElemSize.fromSizeCode es.sizeCode = es := by
  cases es <;> rfl

private theorem decodeImm5_8 (idx : Nat) (h : idx < 16) :
    decodeImm5 (BitVec.ofNat 5 ((idx <<< 1) ||| 1)) = some (8, idx) := by
  have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
         idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem decodeImm5_16 (idx : Nat) (h : idx < 8) :
    decodeImm5 (BitVec.ofNat 5 ((idx <<< 2) ||| 2)) = some (16, idx) := by
  match idx, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem decodeImm5_32 (idx : Nat) (h : idx < 4) :
    decodeImm5 (BitVec.ofNat 5 ((idx <<< 3) ||| 4)) = some (32, idx) := by
  match idx, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem decodeImm5_64 (idx : Nat) (h : idx < 2) :
    decodeImm5 (BitVec.ofNat 5 ((idx <<< 4) ||| 8)) = some (64, idx) := by
  match idx, h with
  | 0, _ | 1, _ => rfl

private theorem encodeImm5_decodeImm5 (eb idx : Nat) (imm5 : BitVec 5)
    (h : encodeImm5 eb idx = some imm5) :
    decodeImm5 imm5 = some (eb, idx) := by
  unfold encodeImm5 at h
  split at h
  · split at h
    · injection h with hi; subst hi; exact decodeImm5_8 idx ‹_›
    · contradiction
  · split at h
    · injection h with hi; subst hi; exact decodeImm5_16 idx ‹_›
    · contradiction
  · split at h
    · injection h with hi; subst hi; exact decodeImm5_32 idx ‹_›
    · contradiction
  · split at h
    · injection h with hi; subst hi; exact decodeImm5_64 idx ‹_›
    · contradiction
  · contradiction

private theorem decodeImm4_8 (idx : Nat) (h : idx < 16) :
    decodeImm4 8 (BitVec.ofNat 4 idx) = some idx := by
  have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 ∨
         idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem decodeImm4_16 (idx : Nat) (h : idx < 8) :
    decodeImm4 16 (BitVec.ofNat 4 (idx <<< 1)) = some idx := by
  match idx, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem decodeImm4_32 (idx : Nat) (h : idx < 4) :
    decodeImm4 32 (BitVec.ofNat 4 (idx <<< 2)) = some idx := by
  match idx, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

private theorem decodeImm4_64 (idx : Nat) (h : idx < 2) :
    decodeImm4 64 (BitVec.ofNat 4 (idx <<< 3)) = some idx := by
  match idx, h with
  | 0, _ | 1, _ => rfl

private theorem encodeImm4_decodeImm4 (eb idx : Nat) (imm4 : BitVec 4)
    (h : encodeImm4 eb idx = some imm4) :
    decodeImm4 eb imm4 = some idx := by
  unfold encodeImm4 at h
  split at h
  · split at h
    · injection h with hi; subst hi; exact decodeImm4_8 idx ‹_›
    · contradiction
  · split at h
    · injection h with hi; subst hi; exact decodeImm4_16 idx ‹_›
    · contradiction
  · split at h
    · injection h with hi; subst hi; exact decodeImm4_32 idx ‹_›
    · contradiction
  · split at h
    · injection h with hi; subst hi; exact decodeImm4_64 idx ‹_›
    · contradiction
  · contradiction

private theorem decodeShiftImm_b8_r (s : Nat) (h : 1 ≤ s ∧ s ≤ 8) :
    decodeShiftImm false (BitVec.ofNat 7 (16 - s)) true = some (.b8, s) := by
  have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem decodeShiftImm_b16_r (s : Nat) (h : 1 ≤ s ∧ s ≤ 8) :
    decodeShiftImm true (BitVec.ofNat 7 (16 - s)) true = some (.b16, s) := by
  have : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem decodeShiftImm_b8_l (s : Nat) (h : s < 8) :
    decodeShiftImm false (BitVec.ofNat 7 (8 + s)) false = some (.b8, s) := by
  match s, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem decodeShiftImm_b16_l (s : Nat) (h : s < 8) :
    decodeShiftImm true (BitVec.ofNat 7 (8 + s)) false = some (.b16, s) := by
  match s, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

private theorem decodeShiftImm_h_aux (q : Bool) (isRight : Bool) (v : Nat) (h1 : 16 ≤ v) (h2 : v < 32) :
    decodeShiftImm q (BitVec.ofNat 7 v) isRight =
      some (if q then .h8 else .h4, if isRight then 32 - v else v - 16) := by
  have : v = 16 ∨ v = 17 ∨ v = 18 ∨ v = 19 ∨ v = 20 ∨ v = 21 ∨ v = 22 ∨ v = 23 ∨
         v = 24 ∨ v = 25 ∨ v = 26 ∨ v = 27 ∨ v = 28 ∨ v = 29 ∨ v = 30 ∨ v = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases q <;> cases isRight <;> rfl

private theorem nat_immh_32 (v : Nat) (h1 : 32 ≤ v) (h2 : v < 64) :
    ((v >>> 3) &&& 0xf) &&& 0x8 = 0 ∧ ((v >>> 3) &&& 0xf) &&& 0x4 = 4 := by
  have hd : v >>> 3 = 4 ∨ v >>> 3 = 5 ∨ v >>> 3 = 6 ∨ v >>> 3 = 7 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rcases hd with h | h | h | h <;> rw [h] <;> decide

private theorem nat_immh_64 (v : Nat) (h1 : 64 ≤ v) (h2 : v < 128) :
    ((v >>> 3) &&& 0xf) &&& 0x8 = 8 := by
  have hd : v >>> 3 = 8 ∨ v >>> 3 = 9 ∨ v >>> 3 = 10 ∨ v >>> 3 = 11 ∨
            v >>> 3 = 12 ∨ v >>> 3 = 13 ∨ v >>> 3 = 14 ∨ v >>> 3 = 15 := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  rcases hd with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem encodeShiftImm_decodeShiftImm (sh : VecShape) (isRight : Bool) (shift : Nat)
    (immhb : BitVec 7) (h : encodeShiftImm sh isRight shift = some immhb) :
    decodeShiftImm sh.isQ immhb isRight = some (sh, shift) := by
  have hr_iff : ∀ a b : Nat, ((decide (a ≥ 1) && decide (a ≤ b)) = true) ↔ (1 ≤ a ∧ a ≤ b) :=
    fun a b => by simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  cases sh <;> cases isRight <;> unfold encodeShiftImm at h <;>
    simp only [VecShape.elemBits, Bool.false_eq_true, ↓reduceIte] at h
  · by_cases hr : shift < 8 <;> simp [hr] at h
    subst immhb; exact decodeShiftImm_b8_l shift hr
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 8
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb; exact decodeShiftImm_b8_r shift hr
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction
  · by_cases hr : shift < 8 <;> simp [hr] at h
    subst immhb; exact decodeShiftImm_b16_l shift hr
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 8
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb; exact decodeShiftImm_b16_r shift hr
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction
  · by_cases hr : shift < 16 <;> simp [hr] at h
    subst immhb
    have := decodeShiftImm_h_aux false false (16 + shift) (by omega) (by omega)
    simpa [VecShape.isQ, show 16 + shift - 16 = shift by omega] using this
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 16
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb
      have := decodeShiftImm_h_aux false true (32 - shift) (by omega) (by omega)
      simpa [VecShape.isQ, show 32 - (32 - shift) = shift by omega] using this
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction
  · by_cases hr : shift < 16 <;> simp [hr] at h
    subst immhb
    have := decodeShiftImm_h_aux true false (16 + shift) (by omega) (by omega)
    simpa [VecShape.isQ, show 16 + shift - 16 = shift by omega] using this
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 16
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb
      have := decodeShiftImm_h_aux true true (32 - shift) (by omega) (by omega)
      simpa [VecShape.isQ, show 32 - (32 - shift) = shift by omega] using this
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction
  · by_cases hr : shift < 32 <;> simp [hr] at h
    subst immhb
    have ⟨h8, h4⟩ := nat_immh_32 (32 + shift) (by omega) (by omega)
    unfold decodeShiftImm; simp only [VecShape.isQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 + shift < 128), h8, h4]
    simp [show 32 + shift - 32 = shift by omega]
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 32
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb
      have ⟨h8, h4⟩ := nat_immh_32 (64 - shift) (by omega) (by omega)
      unfold decodeShiftImm; simp only [VecShape.isQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - shift < 128), h8, h4]
      simp [show 64 - (64 - shift) = shift by omega]
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction
  · by_cases hr : shift < 32 <;> simp [hr] at h
    subst immhb
    have ⟨h8, h4⟩ := nat_immh_32 (32 + shift) (by omega) (by omega)
    unfold decodeShiftImm; simp only [VecShape.isQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 32 + shift < 128), h8, h4]
    simp [show 32 + shift - 32 = shift by omega]
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 32
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb
      have ⟨h8, h4⟩ := nat_immh_32 (64 - shift) (by omega) (by omega)
      unfold decodeShiftImm; simp only [VecShape.isQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 - shift < 128), h8, h4]
      simp [show 64 - (64 - shift) = shift by omega]
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction
  · by_cases hr : shift < 64 <;> simp [hr] at h
    subst immhb
    have h8 := nat_immh_64 (64 + shift) (by omega) (by omega)
    unfold decodeShiftImm; simp only [VecShape.isQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 + shift < 128), h8]
    simp [show 64 + shift - 64 = shift by omega]
  · by_cases hr : 1 ≤ shift ∧ shift ≤ 64
    · simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, hr, and_self, ↓reduceIte, Option.some.injEq] at h
      subst immhb
      have h8 := nat_immh_64 (128 - shift) (by omega) (by omega)
      unfold decodeShiftImm; simp only [VecShape.isQ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 128 - shift < 128), h8]
      simp [show 128 - (128 - shift) = shift by omega]
    · split at h
      · exact (hr ((hr_iff _ _).mp ‹_›)).elim
      · contradiction

private theorem op0_of_grp28_24 (w : BitVec 32) (g : BitVec 5) (r : BitVec 4)
    (h : BitVec.extractLsb' 24 5 w = g) (hr : BitVec.extractLsb' 1 4 g = r) :
    BitVec.extractLsb' 25 4 w = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk0 := congrArg (fun x => x.getLsbD (k + 1)) h
  have hkr := congrArg (fun x => x.getLsbD k) hr
  simp only [BitVec.getLsbD_extractLsb'] at hk0 hkr ⊢
  rw [show decide (k + 1 < 5) = true from by simp; omega, Bool.true_and,
      show 24 + (k + 1) = 25 + k by omega] at hk0
  rw [show decide (k < 4) = true from by simp; omega, Bool.true_and] at hkr ⊢
  rw [hk0, ← hkr, show 1 + k = k + 1 by omega]

private theorem op0_of_grp28_21 (w : BitVec 32) (g : BitVec 8) (r : BitVec 4)
    (h : BitVec.extractLsb' 21 8 w = g) (hr : BitVec.extractLsb' 4 4 g = r) :
    BitVec.extractLsb' 25 4 w = r := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk0 := congrArg (fun x => x.getLsbD (k + 4)) h
  have hkr := congrArg (fun x => x.getLsbD k) hr
  simp only [BitVec.getLsbD_extractLsb'] at hk0 hkr ⊢
  rw [show decide (k + 4 < 8) = true from by simp; omega, Bool.true_and,
      show 21 + (k + 4) = 25 + k by omega] at hk0
  rw [show decide (k < 4) = true from by simp; omega, Bool.true_and] at hkr ⊢
  rw [hk0, ← hkr, show 4 + k = k + 4 by omega]

private theorem encodeDataProcReg_op0 (i : DataProcRegInst) (w : BitVec 32)
    (h : encodeDataProcReg i = some w) :
    BitVec.extractLsb' 25 4 w = 0b0101#4 ∨ BitVec.extractLsb' 25 4 w = 0b1101#4 := by
  have hd : decodeDataProcReg w = some i := decode_encode_all i w h
  by_cases h1 : BitVec.extractLsb' 24 5 w = 0b01010#5
  · exact Or.inl (op0_of_grp28_24 w 0b01010#5 0b0101#4 h1 rfl)
  · by_cases h2 : BitVec.extractLsb' 24 5 w = 0b01011#5
    · exact Or.inl (op0_of_grp28_24 w 0b01011#5 0b0101#4 h2 rfl)
    · by_cases h3 : BitVec.extractLsb' 24 5 w = 0b11011#5
      · exact Or.inr (op0_of_grp28_24 w 0b11011#5 0b1101#4 h3 rfl)
      · by_cases h4 : BitVec.extractLsb' 21 8 w = 0b11010000#8
        · exact Or.inr (op0_of_grp28_21 w 0b11010000#8 0b1101#4 h4 rfl)
        · by_cases h5 : BitVec.extractLsb' 21 8 w = 0b11010010#8
          · exact Or.inr (op0_of_grp28_21 w 0b11010010#8 0b1101#4 h5 rfl)
          · by_cases h6 : BitVec.extractLsb' 21 8 w = 0b11010100#8
            · exact Or.inr (op0_of_grp28_21 w 0b11010100#8 0b1101#4 h6 rfl)
            · by_cases h7 : BitVec.extractLsb' 21 8 w = 0b11010110#8
              · exact Or.inr (op0_of_grp28_21 w 0b11010110#8 0b1101#4 h7 rfl)
              · unfold decodeDataProcReg at hd
                simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
                  beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4,
                  beq_eq_false_iff_ne.mpr h5, beq_eq_false_iff_ne.mpr h6,
                  beq_eq_false_iff_ne.mpr h7, Bool.false_eq_true, ↓reduceIte] at hd
                contradiction

theorem decodeInst_encodeInst_dataProcReg_canonical (i : DataProcRegInst) (w : BitVec 32)
    (_hc : CanonicalDataProcReg i = true) (h : encodeInst (.dataProcReg i) = some w) :
    decodeInst w = some (.dataProcReg i) :=
  decodeInst_encodeInst_dataProcReg i w h (encodeDataProcReg_op0 i w h)

private theorem isClrex_false_of_top8 (w : BitVec 32) (h : BitVec.extractLsb' 24 8 w ≠ 0xd5#8) :
    isClrexEncoding w = false := by
  unfold isClrexEncoding
  rw [beq_eq_false_iff_ne]
  intro heq
  apply h
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hb := congrArg (fun v => v.getLsbD (24 + k)) heq
  rw [BitVec.getLsbD_and] at hb
  have hm : (0xfffff0ff#32 : BitVec 32).getLsbD (24 + k) = true := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hm, Bool.and_true] at hb
  rw [BitVec.getLsbD_extractLsb', show decide (k < 8) = true from by simp [hk], Bool.true_and, hb]
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem decodeInst_bs_1010 (w : BitVec 32) (i : BranchSysInst)
    (hop : BitVec.extractLsb' 25 4 w = 0b1010#4 ∨ BitVec.extractLsb' 25 4 w = 0b1011#4)
    (hcl : isClrexEncoding w = false)
    (hd : decodeBranchSys w = some i) :
    decodeInst w = some (.branchSys i) := by
  unfold decodeInst
  rcases hop with h0 | h0 <;> simp [h0, hcl, hd]

private theorem decodeInst_bs_pac (w : BitVec 32) (i : BranchSysInst)
    (hop : BitVec.extractLsb' 25 4 w = 0b1101#4)
    (hdp : decodeDataProcReg w = none)
    (hpac : isPacEncoding w = true)
    (hd : decodeBranchSys w = some i) :
    decodeInst w = some (.branchSys i) := by
  unfold decodeInst
  simp [hop, hdp, hpac, hd]

private theorem decodeInst_ls_op0 (w : BitVec 32) (i : LoadStoreInst)
    (hop : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4 ∨
           BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4)
    (hd : decodeLoadStore w = some i) :
    decodeInst w = some (.loadStore i) := by
  unfold decodeInst
  rcases hop with h0 | h0 | h0 | h0 <;> simp [h0, hd]

private theorem decodeInst_sf_op0 (w : BitVec 32) (i : SimdFpInst)
    (hop : BitVec.extractLsb' 25 4 w = 0b0010#4 ∨ BitVec.extractLsb' 25 4 w = 0b0111#4 ∨
           BitVec.extractLsb' 25 4 w = 0b1111#4)
    (hd : decodeSimdFp w = some i) :
    decodeInst w = some (.simdFp i) := by
  unfold decodeInst
  rcases hop with h0 | h0 | h0 <;> simp [h0, hd]

private theorem decodeBranchSys_bl (imm26 : BitVec 26) :
    decodeInst (0x94000000#32 ||| BitVec.zeroExtend 32 imm26) = some (.branchSys (.bl imm26)) := by
  let w := 0x94000000#32 ||| BitVec.zeroExtend 32 imm26
  have h24 : BitVec.extractLsb' 24 8 w = 0x94#8 ||| BitVec.zeroExtend 8 (BitVec.extractLsb' 24 2 imm26) := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      show decide (k < 8) = true from by simp [hk], Bool.true_and, show 24 + k < 32 by omega, decide_true]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
  have h_imm : BitVec.extractLsb' 0 26 w = imm26 := by
    apply bv_ext_or_zext_in 0x94000000#32 imm26 _ (by omega)
    intro k hk; exact bv_lsb_eq_of_ext_zero (s := 0) (n := 26) (by decide) (by omega) hk
  have h25_2 : BitVec.extractLsb' 25 4 w = 0b1010#4 ∨ BitVec.extractLsb' 25 4 w = 0b1011#4 := by
    by_cases h25 : imm26.getLsbD 25 = true
    · right; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        show decide (k < 4) = true from by simp [hk], Bool.true_and, show 25 + k < 32 by omega, decide_true]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp [h25]
      · simp
      · simp
      · simp
    · left; have hf : imm26.getLsbD 25 = false := by cases h0 : imm26.getLsbD 25 <;> simp_all
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [w, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
        show decide (k < 4) = true from by simp [hk], Bool.true_and, show 25 + k < 32 by omega, decide_true]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp; exact hf
      · simp
      · simp
      · simp
  have hcl : isClrexEncoding w = false :=
    isClrex_false_of_top8 w (by
      intro heq
      have h30 := congrArg (fun x => x.getLsbD 6) heq
      rw [h24] at h30; simp at h30)
  apply decodeInst_bs_1010 w _ h25_2 hcl
  unfold decodeBranchSys
  rw [h24, h_imm]
  cases h24b : imm26.getLsbD 24 <;> cases h25b : imm26.getLsbD 25
  · have hx : BitVec.extractLsb' 24 2 imm26 = 0#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', show decide (i < 2) = true from by simp [hi], Bool.true_and]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h24b
      · exact h25b
    rw [hx]; rfl
  · have hx : BitVec.extractLsb' 24 2 imm26 = 2#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', show decide (i < 2) = true from by simp [hi], Bool.true_and]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h24b
      · exact h25b
    rw [hx]; rfl
  · have hx : BitVec.extractLsb' 24 2 imm26 = 1#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', show decide (i < 2) = true from by simp [hi], Bool.true_and]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h24b
      · exact h25b
    rw [hx]; rfl
  · have hx : BitVec.extractLsb' 24 2 imm26 = 3#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', show decide (i < 2) = true from by simp [hi], Bool.true_and]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact h24b
      · exact h25b
    rw [hx]; rfl

private theorem decodeInst_bs_cbz_cbnz (is64 isNz : Bool) (imm19 : BitVec 19) (rt : GprIdx) :
    decodeInst ((if is64 then 0x80000000#32 else 0#32) |||
      (if isNz then 0x35000000#32 else 0x34000000#32) |||
      (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 rt) =
    some (.branchSys (if isNz then .cbnz is64 imm19 rt else .cbz is64 imm19 rt)) := by
  let c := (if is64 then 0x80000000#32 else 0#32) ||| (if isNz then 0x35000000#32 else 0x34000000#32)
  let w := c ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 rt
  have h25 : BitVec.extractLsb' 25 4 w = 0b1010#4 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    cases is64 <;> cases isNz <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = BitVec.extractLsb' 24 8 c := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
  have h31 : w.getLsbD 31 = is64 := by
    simp only [w]; rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 31 (Or.inr (by omega))]
    cases is64 <;> cases isNz <;> decide
  have himm : BitVec.extractLsb' 5 19 w = imm19 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    dsimp only [c]
    cases is64 <;> cases isNz <;> exact bv_lsb_eq_of_ext_zero (s := 5) (n := 19) (by decide) h1 h2
  have hrt : BitVec.extractLsb' 0 5 w = rt := by
    simp only [w]; apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk; rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl hk)]
    dsimp only [c]
    cases is64 <;> cases isNz <;> exact bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk
  have hcl : isClrexEncoding w = false :=
    isClrex_false_of_top8 w (by rw [h24]; cases is64 <;> cases isNz <;> decide)
  apply decodeInst_bs_1010 w _ (Or.inl h25) hcl
  unfold decodeBranchSys
  rw [h24, h31, himm, hrt]
  cases is64 <;> cases isNz <;> simp [c] <;> rfl

private theorem decodeInst_bs_tbz_tbnz (isNz : Bool) (bit : BitVec 6) (imm14 : BitVec 14) (rt : GprIdx) :
    decodeInst ((if bit.getLsbD 5 then 0x80000000#32 else 0#32) |||
      (if isNz then 0x37000000#32 else 0x36000000#32) |||
      (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 5 bit) <<< 19) |||
      (BitVec.zeroExtend 32 imm14 <<< 5) ||| BitVec.zeroExtend 32 rt) =
    some (.branchSys (if isNz then .tbnz bit imm14 rt else .tbz bit imm14 rt)) := by
  let b40 : BitVec 5 := BitVec.extractLsb' 0 5 bit
  let c := (if bit.getLsbD 5 then 0x80000000#32 else 0#32) ||| (if isNz then 0x37000000#32 else 0x36000000#32)
  let w := c ||| (BitVec.zeroExtend 32 b40 <<< 19) ||| (BitVec.zeroExtend 32 imm14 <<< 5) ||| BitVec.zeroExtend 32 rt
  have h25 : BitVec.extractLsb' 25 4 w = 0b1011#4 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 19 (Or.inr (by omega))]
    dsimp only [c]; cases hb : bit.getLsbD 5 <;> cases isNz <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = BitVec.extractLsb' 24 8 c := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 19 (Or.inr (by omega))]
  have h31 : BitVec.extractLsb' 31 1 w = BitVec.extractLsb' 5 1 bit := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 19 (Or.inr (by omega))]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have : k = 0 := by omega
    subst this
    simp only [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true from rfl, Bool.true_and]
    cases hb : bit.getLsbD 5 <;> cases isNz <;> simp only [c, hb, Bool.false_eq_true, ↓reduceIte] <;> decide
  have hb40 : BitVec.extractLsb' 19 5 w = b40 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    apply bv_ext_or_shift_in _ _ 19 _ (by omega)
    intro k h1 h2; dsimp only [c]
    cases bit.getLsbD 5 <;> cases isNz <;> exact bv_lsb_eq_of_ext_zero (s := 19) (n := 5) (by decide) h1 h2
  have himm : BitVec.extractLsb' 5 14 w = imm14 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    rw [bv_lsb_or_shift_out _ _ 19 k (Or.inl (by omega))]; dsimp only [c]
    cases bit.getLsbD 5 <;> cases isNz <;> exact bv_lsb_eq_of_ext_zero (s := 5) (n := 14) (by decide) h1 h2
  have hrt : BitVec.extractLsb' 0 5 w = rt := by
    simp only [w]
    apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk
    rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl hk), bv_lsb_or_shift_out _ _ 19 k (Or.inl (by omega))]; dsimp only [c]
    cases bit.getLsbD 5 <;> cases isNz <;> exact bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk
  have hbit : BitVec.extractLsb' 5 1 bit ++ b40 = bit := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', b40]
    by_cases h5 : k < 5
    · rw [ite_eq_left h5, show decide (k < 5) = true from by simp [h5], Bool.true_and, Nat.zero_add]
    · rw [ite_eq_right h5, show decide (k - 5 < 1) = true from by simp; omega, Bool.true_and]
      congr 1; omega
  have hcl : isClrexEncoding w = false :=
    isClrex_false_of_top8 w (by rw [h24]; dsimp only [c]; cases bit.getLsbD 5 <;> cases isNz <;> decide)
  apply decodeInst_bs_1010 w _ (Or.inr h25) hcl
  unfold decodeBranchSys
  rw [h24, h31, hb40, himm, hrt]
  have hbit' : BitVec.extractLsb' 5 1 bit ++ b40 = bit := hbit
  dsimp only [c]; cases bit.getLsbD 5 <;> cases isNz <;>
    (show some _ = some _; simp only [hbit']; rfl)

private theorem decodeInst_bs_bCond (cond : Cond) (imm19 : BitVec 19) :
    decodeInst (0x54000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 cond.toBits) =
    some (.branchSys (.bCond cond imm19)) := by
  let w := 0x54000000#32 ||| (BitVec.zeroExtend 32 imm19 <<< 5) ||| BitVec.zeroExtend 32 cond.toBits
  have h25 : BitVec.extractLsb' 25 4 w = 0b1010#4 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]; decide
  have h24 : BitVec.extractLsb' 24 8 w = 0x54#8 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]; decide
  have h4 : w.getLsbD 4 = false := by
    simp only [w]
    rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 4 (Or.inl (by omega))]; decide
  have hcond : BitVec.extractLsb' 0 4 w = cond.toBits := by
    simp only [w]
    apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk; rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl (by omega))]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have himm : BitVec.extractLsb' 5 19 w = imm19 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
           k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcl : isClrexEncoding w = false := isClrex_false_of_top8 w (by rw [h24]; decide)
  apply decodeInst_bs_1010 w _ (Or.inl h25) hcl
  unfold decodeBranchSys
  rw [h24, h4, hcond, himm, cond_roundtrip, show (0x54#8 : BitVec 8).toNat = 0x54 from rfl]
  rfl

private theorem decodeInst_bs_br_blr_ret (c : BitVec 32) (i : BranchSysInst) (rn : GprIdx)
    (hc : (c = 0xd61f0000#32 ∧ i = .br rn) ∨ (c = 0xd63f0000#32 ∧ i = .blr rn) ∨
          (c = 0xd65f0000#32 ∧ i = .ret rn)) :
    decodeInst (c ||| (BitVec.zeroExtend 32 rn <<< 5)) = some (.branchSys i) := by
  let w := c ||| (BitVec.zeroExtend 32 rn <<< 5)
  have h25 : BitVec.extractLsb' 25 4 w = 0b1011#4 := by
    simp only [w]; rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xd6#8 := by
    simp only [w]; rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    simp only [w]; apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hcl : isClrexEncoding w = false := isClrex_false_of_top8 w (by rw [h24]; decide)
  have h0 : w.getLsbD 0 = false := by
    simp only [w]; rw [bv_lsb_or_shift_out _ _ 5 0 (Or.inl (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h23 : w.getLsbD 23 = false := by
    simp only [w]; rw [bv_lsb_or_shift_out _ _ 5 23 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hmask : (w &&& 0xfffffc1f#32) = c := by
    simp only [w]; apply bv_and_or_shift c 0xfffffc1f#32 c rn 5
    · intro k h1 h2; exact bv_lsb_eq_of_ext_zero (s := 5) (n := 5) (by decide) h1 h2
    · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hne_retaa : w ≠ 0xd65f0bff#32 := bv_ne_of_lsb 0 (by rw [h0]; decide)
  have hne_retab : w ≠ 0xd65f0fff#32 := bv_ne_of_lsb 0 (by rw [h0]; decide)
  have hne_eret : w ≠ 0xd69f03e0#32 := bv_ne_of_lsb 23 (by rw [h23]; decide)
  have hne_eretaa : w ≠ 0xd69f0bff#32 := bv_ne_of_lsb 0 (by rw [h0]; decide)
  have hne_eretab : w ≠ 0xd69f0fff#32 := bv_ne_of_lsb 0 (by rw [h0]; decide)
  apply decodeInst_bs_1010 w _ (Or.inr h25) hcl
  unfold decodeBranchSys decodeBranchRegGroup
  rw [h24, show (0xd6#8 : BitVec 8).toNat = 0xd6 from rfl]
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [beq_iff_eq, hne_retaa, hne_retab, hne_eret, hne_eretaa, hne_eretab, hmask, hrn]

private theorem decodeInst_bs_braa (c : BitVec 32) (i : BranchSysInst) (rn rm : GprIdx)
    (hc : (c = 0xd71f0800#32 ∧ i = .braa rn rm) ∨ (c = 0xd71f0c00#32 ∧ i = .brab rn rm) ∨
          (c = 0xd73f0800#32 ∧ i = .blraa rn rm) ∨ (c = 0xd73f0c00#32 ∧ i = .blrab rn rm)) :
    decodeInst (c ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rm) =
    some (.branchSys i) := by
  let w := c ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rm
  have h25 : BitVec.extractLsb' 25 4 w = 0b1011#4 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xd7#8 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2; have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hrm : BitVec.extractLsb' 0 5 w = rm := by
    simp only [w]; apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk; rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl hk)]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hcl : isClrexEncoding w = false := isClrex_false_of_top8 w (by rw [h24]; decide)
  have hmask : (w &&& 0xfffffc00#32) = c := by
    simp only [w]
    apply bv_and_or_zext _ _ c rm (fun k hk => bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk)
    apply bv_and_or_shift c _ c rn 5 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 5) (n := 5) (by decide) h1 h2)
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24w : w.getLsbD 24 = true := (bv_lsb_eq_of_ext h24 (by omega : 0 < 8)).trans (by decide)
  have hne : ∀ c' : BitVec 32, c'.getLsbD 24 = false → w ≠ c' := fun c' hc' =>
    bv_ne_of_lsb 24 (by rw [h24w, hc']; decide)
  have hne_br : (w &&& 0xfffffc1f#32) ≠ 0xd61f0000#32 :=
    bv_and_ne_of_lsb 24 (by decide) (by rw [h24w]; decide)
  have hne_blr : (w &&& 0xfffffc1f#32) ≠ 0xd63f0000#32 :=
    bv_and_ne_of_lsb 24 (by decide) (by rw [h24w]; decide)
  have hne_ret : (w &&& 0xfffffc1f#32) ≠ 0xd65f0000#32 :=
    bv_and_ne_of_lsb 24 (by decide) (by rw [h24w]; decide)
  apply decodeInst_bs_1010 w _ (Or.inr h25) hcl
  unfold decodeBranchSys decodeBranchRegGroup
  rw [h24, hrn, hrm, show (0xd7#8 : BitVec 8).toNat = 0xd7 from rfl]
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [beq_iff_eq, hne 0xd65f0bff#32 (by decide), hne 0xd65f0fff#32 (by decide),
      hne 0xd69f03e0#32 (by decide), hne 0xd69f0bff#32 (by decide), hne 0xd69f0fff#32 (by decide),
      hne_br, hne_blr, hne_ret, hmask]

private theorem decodeInst_bs_exc (c : BitVec 32) (i : BranchSysInst) (imm16 : BitVec 16)
    (hc : (c = 0xd4000001#32 ∧ i = .svc imm16) ∨ (c = 0xd4000002#32 ∧ i = .hvc imm16) ∨
          (c = 0xd4000003#32 ∧ i = .smc imm16) ∨ (c = 0xd4200000#32 ∧ i = .brk imm16) ∨
          (c = 0xd4400000#32 ∧ i = .hlt imm16)) :
    decodeInst (c ||| (BitVec.zeroExtend 32 imm16 <<< 5)) = some (.branchSys i) := by
  let w := c ||| (BitVec.zeroExtend 32 imm16 <<< 5)
  have h25 : BitVec.extractLsb' 25 4 w = 0b1010#4 := by
    simp only [w]; rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xd4#8 := by
    simp only [w]; rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have himm : BitVec.extractLsb' 5 16 w = imm16 := by
    simp only [w]; apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
           k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hcl : isClrexEncoding w = false := isClrex_false_of_top8 w (by rw [h24]; decide)
  have hmask : (w &&& 0xffe0001f#32) = c := by
    simp only [w]; apply bv_and_or_shift c 0xffe0001f#32 c imm16 5
    · intro k h1 h2; exact bv_lsb_eq_of_ext_zero (s := 5) (n := 16) (by decide) h1 h2
    · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  apply decodeInst_bs_1010 w _ (Or.inl h25) hcl
  unfold decodeBranchSys decodeExcGroup
  rw [h24, himm, show (0xd4#8 : BitVec 8).toNat = 0xd4 from rfl]
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [hmask]

private theorem decodeInst_bs_pac2 (c : BitVec 32) (i : BranchSysInst) (rd rn : GprIdx)
    (hc : (c = 0xdac10000#32 ∧ i = .pacia rd rn) ∨ (c = 0xdac10400#32 ∧ i = .pacib rd rn) ∨
          (c = 0xdac10800#32 ∧ i = .pacda rd rn) ∨ (c = 0xdac10c00#32 ∧ i = .pacdb rd rn) ∨
          (c = 0xdac11000#32 ∧ i = .autia rd rn) ∨ (c = 0xdac11400#32 ∧ i = .autib rd rn) ∨
          (c = 0xdac11800#32 ∧ i = .autda rd rn) ∨ (c = 0xdac11c00#32 ∧ i = .autdb rd rn)) :
    decodeInst (c ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) =
    some (.branchSys i) := by
  let w := c ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd
  have h25 : BitVec.extractLsb' 25 4 w = 0b1101#4 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xda#8 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpac : isPacEncoding w = true := by
    unfold isPacEncoding
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hdp : decodeDataProcReg w = none := by
    have hrm : BitVec.extractLsb' 16 5 w = 1#5 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hg24 : BitVec.extractLsb' 24 5 w = 0b11010#5 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hg21 : BitVec.extractLsb' 21 8 w = 0b11010110#8 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hop : w.getLsbD 30 = true := by
      simp only [w]; rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 30 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hs : w.getLsbD 29 = false := by
      simp only [w]; rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 29 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    unfold decodeDataProcReg
    simp only [hg24, hg21, hrm, hop]
    simp
  have hrd : BitVec.extractLsb' 0 5 w = rd := by
    simp only [w]; apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk; rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl hk)]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2; have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hmask : (w &&& 0xfffffc00#32) = c := by
    simp only [w]
    apply bv_and_or_zext _ _ c rd (fun k hk => bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk)
    apply bv_and_or_shift c _ c rn 5 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 5) (n := 5) (by decide) h1 h2)
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  apply decodeInst_bs_pac w _ h25 hdp hpac
  unfold decodeBranchSys decodePacGroup
  rw [h24, hrd, hrn, show (0xda#8 : BitVec 8).toNat = 0xda from rfl]
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [hmask]

private theorem decodeInst_bs_pac1 (c : BitVec 32) (i : BranchSysInst) (rd : GprIdx)
    (hc : (c = 0xdac123e0#32 ∧ i = .paciza rd) ∨ (c = 0xdac127e0#32 ∧ i = .pacizb rd) ∨
          (c = 0xdac133e0#32 ∧ i = .autiza rd) ∨ (c = 0xdac137e0#32 ∧ i = .autizb rd) ∨
          (c = 0xdac143e0#32 ∧ i = .xpaci rd) ∨ (c = 0xdac147e0#32 ∧ i = .xpacd rd)) :
    decodeInst (c ||| BitVec.zeroExtend 32 rd) = some (.branchSys i) := by
  let w := c ||| BitVec.zeroExtend 32 rd
  have h25 : BitVec.extractLsb' 25 4 w = 0b1101#4 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xda#8 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpac : isPacEncoding w = true := by
    unfold isPacEncoding; simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hdp : decodeDataProcReg w = none := by
    have hrm : BitVec.extractLsb' 16 5 w = 1#5 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hg24 : BitVec.extractLsb' 24 5 w = 0b11010#5 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hg21 : BitVec.extractLsb' 21 8 w = 0b11010110#8 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hop : w.getLsbD 30 = true := by
      simp only [w]; rw [bv_lsb_or_zext_out _ _ (by omega)]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have hs : w.getLsbD 29 = false := by
      simp only [w]; rw [bv_lsb_or_zext_out _ _ (by omega)]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    unfold decodeDataProcReg
    simp only [hg24, hg21, hrm, hop]
    simp
  have hrd : BitVec.extractLsb' 0 5 w = rd := by
    simp only [w]; apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hmask : (w &&& 0xffffffe0#32) = c := by
    simp only [w]; apply bv_and_or_zext c 0xffffffe0#32 c rd
    · intro k hk; exact bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk
    · rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h13b : (w &&& 0xfffffc00#32) ≠ 0xdac10000#32 ∧ (w &&& 0xfffffc00#32) ≠ 0xdac10400#32 ∧
      (w &&& 0xfffffc00#32) ≠ 0xdac10800#32 ∧ (w &&& 0xfffffc00#32) ≠ 0xdac10c00#32 ∧
      (w &&& 0xfffffc00#32) ≠ 0xdac11000#32 ∧ (w &&& 0xfffffc00#32) ≠ 0xdac11400#32 ∧
      (w &&& 0xfffffc00#32) ≠ 0xdac11800#32 ∧ (w &&& 0xfffffc00#32) ≠ 0xdac11c00#32 := by
    have hhi : BitVec.extractLsb' 12 4 w = 2#4 ∨ BitVec.extractLsb' 12 4 w = 3#4 ∨ BitVec.extractLsb' 12 4 w = 4#4 := by
      simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have h12 : BitVec.extractLsb' 12 4 (w &&& 0xfffffc00#32) = BitVec.extractLsb' 12 4 w := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
        show decide (k < 4) = true from by simp [hk], Bool.true_and]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro heq; have hx := congrArg (fun v => BitVec.extractLsb' 12 4 v) heq;
       rw [h12] at hx; rcases hhi with hh | hh | hh <;> (rw [hh] at hx; revert hx; decide))
  apply decodeInst_bs_pac w _ h25 hdp hpac
  unfold decodeBranchSys decodePacGroup
  rw [h24, hrd, show (0xda#8 : BitVec 8).toNat = 0xda from rfl]
  dsimp only
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [beq_iff_eq, h13b.1, h13b.2.1, h13b.2.2.1, h13b.2.2.2.1, h13b.2.2.2.2.1,
      h13b.2.2.2.2.2.1, h13b.2.2.2.2.2.2.1, h13b.2.2.2.2.2.2.2, hmask]

private theorem decodeSysGroup_not_fixed_of_lsb (w : BitVec 32) (k : Nat)
    (h1 : w.getLsbD k = true)
    (hc1 : (0xd503201f#32 : BitVec 32).getLsbD k = false)
    (hc2 : (0xd503203f#32 : BitVec 32).getLsbD k = false)
    (hc3 : (0xd503205f#32 : BitVec 32).getLsbD k = false)
    (hc4 : (0xd503207f#32 : BitVec 32).getLsbD k = false)
    (hc5 : (0xd503209f#32 : BitVec 32).getLsbD k = false)
    (hc6 : (0xd50320bf#32 : BitVec 32).getLsbD k = false)
    (hc7 : (0xd503229f#32 : BitVec 32).getLsbD k = false)
    (hc8 : (0xd50322df#32 : BitVec 32).getLsbD k = false)
    (hc9 : (0xd503233f#32 : BitVec 32).getLsbD k = false)
    (hc10 : (0xd503237f#32 : BitVec 32).getLsbD k = false)
    (hc11 : (0xd50323bf#32 : BitVec 32).getLsbD k = false)
    (hc12 : (0xd50323ff#32 : BitVec 32).getLsbD k = false)
    (hc13 : (0xd503241f#32 : BitVec 32).getLsbD k = false)
    (hc14 : (0xd503245f#32 : BitVec 32).getLsbD k = false)
    (hc15 : (0xd503249f#32 : BitVec 32).getLsbD k = false)
    (hc16 : (0xd50324df#32 : BitVec 32).getLsbD k = false)
    (hc17 : (0xd5033fdf#32 : BitVec 32).getLsbD k = false)
    (hc18 : (0xd50330ff#32 : BitVec 32).getLsbD k = false)
    (hc19 : (0xd503309f#32 : BitVec 32).getLsbD k = false)
    (hc20 : (0xd503349f#32 : BitVec 32).getLsbD k = false) :
    w ≠ 0xd503201f#32 ∧ w ≠ 0xd503203f#32 ∧ w ≠ 0xd503205f#32 ∧ w ≠ 0xd503207f#32 ∧
    w ≠ 0xd503209f#32 ∧ w ≠ 0xd50320bf#32 ∧ w ≠ 0xd503229f#32 ∧ w ≠ 0xd50322df#32 ∧
    w ≠ 0xd503233f#32 ∧ w ≠ 0xd503237f#32 ∧ w ≠ 0xd50323bf#32 ∧ w ≠ 0xd50323ff#32 ∧
    w ≠ 0xd503241f#32 ∧ w ≠ 0xd503245f#32 ∧ w ≠ 0xd503249f#32 ∧ w ≠ 0xd50324df#32 ∧
    w ≠ 0xd5033fdf#32 ∧ w ≠ 0xd50330ff#32 ∧ w ≠ 0xd503309f#32 ∧ w ≠ 0xd503349f#32 :=
  ⟨bv_ne_of_lsb k (by rw [h1, hc1]; decide), bv_ne_of_lsb k (by rw [h1, hc2]; decide),
   bv_ne_of_lsb k (by rw [h1, hc3]; decide), bv_ne_of_lsb k (by rw [h1, hc4]; decide),
   bv_ne_of_lsb k (by rw [h1, hc5]; decide), bv_ne_of_lsb k (by rw [h1, hc6]; decide),
   bv_ne_of_lsb k (by rw [h1, hc7]; decide), bv_ne_of_lsb k (by rw [h1, hc8]; decide),
   bv_ne_of_lsb k (by rw [h1, hc9]; decide), bv_ne_of_lsb k (by rw [h1, hc10]; decide),
   bv_ne_of_lsb k (by rw [h1, hc11]; decide), bv_ne_of_lsb k (by rw [h1, hc12]; decide),
   bv_ne_of_lsb k (by rw [h1, hc13]; decide), bv_ne_of_lsb k (by rw [h1, hc14]; decide),
   bv_ne_of_lsb k (by rw [h1, hc15]; decide), bv_ne_of_lsb k (by rw [h1, hc16]; decide),
   bv_ne_of_lsb k (by rw [h1, hc17]; decide), bv_ne_of_lsb k (by rw [h1, hc18]; decide),
   bv_ne_of_lsb k (by rw [h1, hc19]; decide), bv_ne_of_lsb k (by rw [h1, hc20]; decide)⟩

private theorem decodeInst_bs_mrs_msr (isMrs : Bool) (rt : GprIdx) (reg : SysRegId)
    (hop : reg.op0 = 2#2 ∨ reg.op0 = 3#2) :
    decodeInst ((if isMrs then 0xd5300000#32 else 0xd5100000#32) |||
      (BitVec.zeroExtend 32 reg.toBits15 <<< 5) ||| BitVec.zeroExtend 32 rt) =
    some (.branchSys (if isMrs then .mrs rt reg else .msrReg reg rt)) := by
  let base : BitVec 32 := if isMrs then 0xd5300000#32 else 0xd5100000#32
  let w := base ||| (BitVec.zeroExtend 32 reg.toBits15 <<< 5) ||| BitVec.zeroExtend 32 rt
  have h20 : w.getLsbD 20 = true := by
    simp only [w]; rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 20 (Or.inr (by omega))]
    cases isMrs <;> decide
  have h25 : BitVec.extractLsb' 25 4 w = 0b1010#4 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    cases isMrs <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xd5#8 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    cases isMrs <;> decide
  have hsys : BitVec.extractLsb' 5 15 w = reg.toBits15 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
           k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> cases isMrs <;> decide
  have hrt : BitVec.extractLsb' 0 5 w = rt := by
    simp only [w]; apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk; rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl hk)]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> cases isMrs <;> decide
  have hcl : isClrexEncoding w = false := by
    unfold isClrexEncoding; rw [beq_eq_false_iff_ne]
    exact bv_and_ne_of_lsb 20 (by decide) (by rw [h20]; decide)
  have hnf := decodeSysGroup_not_fixed_of_lsb w 20 h20
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hndmb : (w &&& 0xfffff0ff#32) ≠ 0xd50330bf#32 :=
    bv_and_ne_of_lsb 20 (by decide) (by rw [h20]; decide)
  have hndsb : (w &&& 0xfffff0ff#32) ≠ 0xd503309f#32 :=
    bv_and_ne_of_lsb 20 (by decide) (by rw [h20]; decide)
  have hnmsrImm : (w &&& 0xfff8f01f#32) ≠ 0xd500401f#32 :=
    bv_and_ne_of_lsb 20 (by decide) (by rw [h20]; decide)
  have hmask : (w &&& 0xfff00000#32) = base := by
    simp only [w]
    apply bv_and_or_zext _ _ base rt (fun k hk => bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk)
    apply bv_and_or_shift base _ base reg.toBits15 5 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 5) (n := 15) (by decide) h1 h2)
    cases isMrs <;> decide
  apply decodeInst_bs_1010 w _ (Or.inl h25) hcl
  unfold decodeBranchSys decodeSysGroup
  rw [h24, show (0xd5#8 : BitVec 8).toNat = 0xd5 from rfl]
  dsimp only
  simp only [beq_iff_eq, hnf.1, hnf.2.1, hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1, hnf.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hndmb, hndsb, hnmsrImm, hmask, ↓reduceIte, hsys, hrt, sysRegId_roundtrip reg hop]
  cases isMrs <;> simp [base]

private theorem decodeInst_bs_msrImm (f : PStateField) (imm4 : BitVec 4) :
    decodeInst (0xd500401f#32 ||| (BitVec.zeroExtend 32 f.toOp1Op2.1 <<< 16) |||
      (BitVec.zeroExtend 32 imm4 <<< 8) ||| (BitVec.zeroExtend 32 f.toOp1Op2.2 <<< 5)) =
    some (.branchSys (.msrImm f imm4)) := by
  let op1 := f.toOp1Op2.1
  let op2 := f.toOp1Op2.2
  let w := 0xd500401f#32 ||| (BitVec.zeroExtend 32 op1 <<< 16) |||
    (BitVec.zeroExtend 32 imm4 <<< 8) ||| (BitVec.zeroExtend 32 op2 <<< 5)
  have h14 : w.getLsbD 14 = true := by
    simp only [w]
    rw [bv_lsb_or_shift_out _ _ 5 14 (Or.inr (by omega)),
        bv_lsb_or_shift_out _ _ 8 14 (Or.inr (by omega)),
        bv_lsb_or_shift_out _ _ 16 14 (Or.inl (by omega))]; decide
  have h25 : BitVec.extractLsb' 25 4 w = 0b1010#4 := by
    simp only [w]
    rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 16 (Or.inr (by omega))]; decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xd5#8 := by
    simp only [w]
    rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 16 (Or.inr (by omega))]; decide
  have hop1 : BitVec.extractLsb' 16 3 w = op1 := by
    simp only [w]
    rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega))]
    apply bv_ext_or_shift_in _ _ 16 _ (by omega)
    intro k h1 h2; have : k = 16 ∨ k = 17 ∨ k = 18 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcrm : BitVec.extractLsb' 8 4 w = imm4 := by
    simp only [w]; rw [bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    apply bv_ext_or_shift_in _ _ 8 _ (by omega)
    intro k h1 h2; rw [bv_lsb_or_shift_out _ _ 16 k (Or.inl (by omega))]
    have : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hop2 : BitVec.extractLsb' 5 3 w = op2 := by
    simp only [w]; apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    rw [bv_lsb_or_shift_out _ _ 8 k (Or.inl (by omega)),
        bv_lsb_or_shift_out _ _ 16 k (Or.inl (by omega))]
    have : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcl : isClrexEncoding w = false := by
    unfold isClrexEncoding; rw [beq_eq_false_iff_ne]
    exact bv_and_ne_of_lsb 14 (by decide) (by rw [h14]; decide)
  have hnf := decodeSysGroup_not_fixed_of_lsb w 14 h14
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hndmb : (w &&& 0xfffff0ff#32) ≠ 0xd50330bf#32 :=
    bv_and_ne_of_lsb 14 (by decide) (by rw [h14]; decide)
  have hndsb : (w &&& 0xfffff0ff#32) ≠ 0xd503309f#32 :=
    bv_and_ne_of_lsb 14 (by decide) (by rw [h14]; decide)
  have hmask : (w &&& 0xfff8f01f#32) = 0xd500401f#32 := by
    simp only [w]
    apply bv_and_or_shift _ _ 0xd500401f#32 op2 5 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 5) (n := 3) (by decide) h1 h2)
    apply bv_and_or_shift _ _ 0xd500401f#32 imm4 8 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 8) (n := 4) (by decide) h1 h2)
    apply bv_and_or_shift 0xd500401f#32 _ 0xd500401f#32 op1 16 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 16) (n := 3) (by decide) h1 h2)
    decide
  apply decodeInst_bs_1010 w _ (Or.inl h25) hcl
  unfold decodeBranchSys decodeSysGroup
  rw [h24, show (0xd5#8 : BitVec 8).toNat = 0xd5 from rfl]
  dsimp only
  simp only [beq_iff_eq, hnf.1, hnf.2.1, hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1, hnf.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hndmb, hndsb, hmask, ↓reduceIte, hop1, hcrm, hop2]
  rw [show PStateField.fromOp1Op2 op1 op2 = some f from pstateField_roundtrip f]

private theorem decodeInst_bs_sys (base : BitVec 32) (op1 : BitVec 3) (crm : BitVec 4) (op2 : BitVec 3)
    (rt : GprIdx) (op : SysOp)
    (hc : (base = 0xd5088000#32 ∧ op = .tlbi op1 crm op2 rt ∧ isValidTlbiOp op1 crm op2 = true) ∨
          (base = 0xd5087000#32 ∧ op = .dc op1 crm op2 rt ∧ isValidDcOp op1 crm op2 = true) ∨
          (base = 0xd5087000#32 ∧ op = .ic op1 crm op2 rt ∧ isValidIcOp op1 crm op2 = true) ∨
          (base = 0xd5087000#32 ∧ op = .at op1 crm op2 rt ∧ isValidAtOp op1 crm op2 = true)) :
    decodeInst (base ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 crm <<< 8) |||
      (BitVec.zeroExtend 32 op2 <<< 5) ||| BitVec.zeroExtend 32 rt) =
    some (.branchSys (.sys op)) := by
  let w := base ||| (BitVec.zeroExtend 32 op1 <<< 16) ||| (BitVec.zeroExtend 32 crm <<< 8) |||
    (BitVec.zeroExtend 32 op2 <<< 5) ||| BitVec.zeroExtend 32 rt
  have h19 : w.getLsbD 19 = true := by
    simp only [w]
    rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 19 (Or.inr (by omega)),
        bv_lsb_or_shift_out _ _ 8 19 (Or.inr (by omega)), bv_lsb_or_shift_out _ _ 16 19 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h25 : BitVec.extractLsb' 25 4 w = 0b1010#4 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega)), bv_ext_or_shift_out _ _ 16 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have h24 : BitVec.extractLsb' 24 8 w = 0xd5#8 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega)), bv_ext_or_shift_out _ _ 16 (Or.inr (by omega))]
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hop1 : BitVec.extractLsb' 16 3 w = op1 := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega))]
    apply bv_ext_or_shift_in _ _ 16 _ (by omega)
    intro k h1 h2; have : k = 16 ∨ k = 17 ∨ k = 18 := by omega
    rcases this with rfl | rfl | rfl <;> rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hcrn : BitVec.extractLsb' 12 4 w = BitVec.extractLsb' 12 4 base := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega)),
        bv_ext_or_shift_out _ _ 8 (Or.inr (by omega)), bv_ext_or_shift_out _ _ 16 (Or.inl (by omega))]
  have hcrm : BitVec.extractLsb' 8 4 w = crm := by
    simp only [w]
    rw [bv_ext_or_zext_out _ _ (by omega), bv_ext_or_shift_out _ _ 5 (Or.inr (by omega))]
    apply bv_ext_or_shift_in _ _ 8 _ (by omega)
    intro k h1 h2; rw [bv_lsb_or_shift_out _ _ 16 k (Or.inl (by omega))]
    have : k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hop2 : BitVec.extractLsb' 5 3 w = op2 := by
    simp only [w]; rw [bv_ext_or_zext_out _ _ (by omega)]
    apply bv_ext_or_shift_in _ _ 5 _ (by omega)
    intro k h1 h2
    rw [bv_lsb_or_shift_out _ _ 8 k (Or.inl (by omega)),
        bv_lsb_or_shift_out _ _ 16 k (Or.inl (by omega))]
    have : k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with rfl | rfl | rfl <;> rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hrt : BitVec.extractLsb' 0 5 w = rt := by
    simp only [w]; apply bv_ext_or_zext_in _ _ _ (by omega)
    intro k hk
    rw [bv_lsb_or_shift_out _ _ 5 k (Or.inl hk),
        bv_lsb_or_shift_out _ _ 8 k (Or.inl (by omega)),
        bv_lsb_or_shift_out _ _ 16 k (Or.inl (by omega))]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hcl : isClrexEncoding w = false := by
    unfold isClrexEncoding; rw [beq_eq_false_iff_ne]
    exact bv_and_ne_of_lsb 19 (by decide) (by rw [h19]; decide)
  have hnf := decodeSysGroup_not_fixed_of_lsb w 19 h19
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hndmb : (w &&& 0xfffff0ff#32) ≠ 0xd50330bf#32 :=
    bv_and_ne_of_lsb 19 (by decide) (by rw [h19]; decide)
  have hndsb : (w &&& 0xfffff0ff#32) ≠ 0xd503309f#32 :=
    bv_and_ne_of_lsb 19 (by decide) (by rw [h19]; decide)
  have hnmsrImm : (w &&& 0xfff8f01f#32) ≠ 0xd500401f#32 :=
    bv_and_ne_of_lsb 19 (by decide) (by rw [h19]; decide)
  have hnmrs : (w &&& 0xfff00000#32) ≠ 0xd5300000#32 := by
    have h21 : w.getLsbD 21 = false := by
      simp only [w]
      rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 21 (Or.inr (by omega)),
          bv_lsb_or_shift_out _ _ 8 21 (Or.inr (by omega)), bv_lsb_or_shift_out _ _ 16 21 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    exact bv_and_ne_of_lsb 21 (by decide) (by rw [h21]; decide)
  have hnmsr : (w &&& 0xfff00000#32) ≠ 0xd5100000#32 := by
    have h20 : w.getLsbD 20 = false := by
      simp only [w]
      rw [bv_lsb_or_zext_out _ _ (by omega), bv_lsb_or_shift_out _ _ 5 20 (Or.inr (by omega)),
          bv_lsb_or_shift_out _ _ 8 20 (Or.inr (by omega)), bv_lsb_or_shift_out _ _ 16 20 (Or.inr (by omega))]
      rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    exact bv_and_ne_of_lsb 20 (by decide) (by rw [h20]; decide)
  have hmask : (w &&& 0xfff80000#32) = 0xd5080000#32 := by
    simp only [w]
    apply bv_and_or_zext _ _ 0xd5080000#32 rt (fun k hk => bv_lsb_eq_of_ext_zero (s := 0) (n := 5) (by decide) (by omega) hk)
    apply bv_and_or_shift _ _ 0xd5080000#32 op2 5 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 5) (n := 3) (by decide) h1 h2)
    apply bv_and_or_shift _ _ 0xd5080000#32 crm 8 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 8) (n := 4) (by decide) h1 h2)
    apply bv_and_or_shift base _ 0xd5080000#32 op1 16 (fun k h1 h2 => bv_lsb_eq_of_ext_zero (s := 16) (n := 3) (by decide) h1 h2)
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  apply decodeInst_bs_1010 w _ (Or.inl h25) hcl
  unfold decodeBranchSys decodeSysGroup
  rw [h24, show (0xd5#8 : BitVec 8).toNat = 0xd5 from rfl]
  dsimp only
  simp only [beq_iff_eq, hnf.1, hnf.2.1, hnf.2.2.1, hnf.2.2.2.1, hnf.2.2.2.2.1, hnf.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hnf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    hndmb, hndsb, hnmsrImm, hnmrs, hnmsr, hmask, ↓reduceIte, hop1, hcrn, hcrm, hop2, hrt]
  rcases hc with ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩ | ⟨rfl, rfl, hv⟩
  · simp [hv]
  · have hnic : isValidIcOp op1 crm op2 = false := by
      have hnot : crm.toNat ≠ 1 ∧ crm.toNat ≠ 5 := by
        unfold isValidDcOp at hv; split at hv <;> first | contradiction | omega
      unfold isValidIcOp; split <;> first | omega | rfl
    have hnat : isValidAtOp op1 crm op2 = false := by
      have hnot : crm.toNat ≠ 8 ∧ crm.toNat ≠ 9 := by
        unfold isValidDcOp at hv; split at hv <;> first | contradiction | omega
      unfold isValidAtOp; split <;> first | omega | rfl
    simp [hnic, hnat, hv]
  · simp [hv]
  · have hnic : isValidIcOp op1 crm op2 = false := by
      have hc : crm.toNat = 8 ∨ crm.toNat = 9 := by
        unfold isValidAtOp at hv; split at hv <;> first | contradiction | omega
      unfold isValidIcOp; split <;> first | omega | rfl
    simp [hnic, hv]

theorem decodeInst_encodeInst_branchSys_canonical (i : BranchSysInst) (w : BitVec 32)
    (hc : CanonicalBranchSys i = true) (h : encodeInst (.branchSys i) = some w) :
    decodeInst w = some (.branchSys i) := by
  cases i with
  | b imm26 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_branchSys_b imm26
  | bl imm26 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeBranchSys_bl imm26
  | cbz is64 imm19 rt =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    simpa using decodeInst_bs_cbz_cbnz is64 false imm19 rt
  | cbnz is64 imm19 rt =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    simpa using decodeInst_bs_cbz_cbnz is64 true imm19 rt
  | tbz bit imm14 rt =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    simpa using decodeInst_bs_tbz_tbnz false bit imm14 rt
  | tbnz bit imm14 rt =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    simpa using decodeInst_bs_tbz_tbnz true bit imm14 rt
  | bCond cond imm19 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_bCond cond imm19
  | br rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_br_blr_ret 0xd61f0000#32 (.br rn) rn (Or.inl ⟨rfl, rfl⟩)
  | blr rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_br_blr_ret 0xd63f0000#32 (.blr rn) rn (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | ret rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_br_blr_ret 0xd65f0000#32 (.ret rn) rn (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | braa rn rm =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_braa 0xd71f0800#32 (.braa rn rm) rn rm (Or.inl ⟨rfl, rfl⟩)
  | brab rn rm =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_braa 0xd71f0c00#32 (.brab rn rm) rn rm (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | blraa rn rm =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_braa 0xd73f0800#32 (.blraa rn rm) rn rm (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | blrab rn rm =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_braa 0xd73f0c00#32 (.blrab rn rm) rn rm (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | retaa => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | retab => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | svc imm16 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_exc 0xd4000001#32 (.svc imm16) imm16 (Or.inl ⟨rfl, rfl⟩)
  | hvc imm16 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_exc 0xd4000002#32 (.hvc imm16) imm16 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | smc imm16 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_exc 0xd4000003#32 (.smc imm16) imm16 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | brk imm16 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_exc 0xd4200000#32 (.brk imm16) imm16 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  | hlt imm16 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_exc 0xd4400000#32 (.hlt imm16) imm16 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  | eret => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | eretaa => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | eretab => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | pacia rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac10000#32 (.pacia rd rn) rd rn (Or.inl ⟨rfl, rfl⟩)
  | pacib rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac10400#32 (.pacib rd rn) rd rn (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | pacda rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac10800#32 (.pacda rd rn) rd rn (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | pacdb rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac10c00#32 (.pacdb rd rn) rd rn (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  | autia rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac11000#32 (.autia rd rn) rd rn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  | autib rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac11400#32 (.autib rd rn) rd rn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  | autda rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac11800#32 (.autda rd rn) rd rn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  | autdb rd rn =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac2 0xdac11c00#32 (.autdb rd rn) rd rn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  | paciza rd =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac1 0xdac123e0#32 (.paciza rd) rd (Or.inl ⟨rfl, rfl⟩)
  | pacizb rd =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac1 0xdac127e0#32 (.pacizb rd) rd (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | autiza rd =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac1 0xdac133e0#32 (.autiza rd) rd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | autizb rd =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac1 0xdac137e0#32 (.autizb rd) rd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  | xpaci rd =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac1 0xdac143e0#32 (.xpaci rd) rd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  | xpacd rd =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_pac1 0xdac147e0#32 (.xpacd rd) rd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  | paciasp => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | pacibsp => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | autiasp => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | autibsp => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | bti kind => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; cases kind <;> decide
  | mrs rt reg =>
    simp only [CanonicalBranchSys, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [encodeInst, encodeBranchSys] at h
    have hcond : (reg.op0 == 2#2 || reg.op0 == 3#2) = true := by simp [beq_iff_eq]; exact hc
    rw [ite_eq_left hcond] at h; injection h with hw; subst hw
    simpa using decodeInst_bs_mrs_msr true rt reg hc
  | msrReg reg rt =>
    simp only [CanonicalBranchSys, Bool.or_eq_true, beq_iff_eq] at hc
    simp only [encodeInst, encodeBranchSys] at h
    have hcond : (reg.op0 == 2#2 || reg.op0 == 3#2) = true := by simp [beq_iff_eq]; exact hc
    rw [ite_eq_left hcond] at h; injection h with hw; subst hw
    simpa using decodeInst_bs_mrs_msr false rt reg hc
  | msrImm field imm4 =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    exact decodeInst_bs_msrImm field imm4
  | dmb dom kind =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    cases dom <;> cases kind <;> decide
  | dsb dom kind =>
    simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h
    cases dom <;> cases kind <;> decide
  | isb => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | sb => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | csdb => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | ssbb => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | pssbb => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | clrbhb => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | nop => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | yieldHint => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | wfe => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | wfi => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | sev => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | sevl => simp only [encodeInst, encodeBranchSys, Option.some.injEq] at h; subst h; decide
  | sys op =>
    cases op with
    | tlbi op1 crm op2 rt =>
      simp only [CanonicalBranchSys] at hc
      simp only [encodeInst, encodeBranchSys, hc, ↓reduceIte, Option.some.injEq] at h; subst h
      exact decodeInst_bs_sys 0xd5088000#32 op1 crm op2 rt _ (Or.inl ⟨rfl, rfl, hc⟩)
    | dc op1 crm op2 rt =>
      simp only [CanonicalBranchSys] at hc
      simp only [encodeInst, encodeBranchSys, hc, ↓reduceIte, Option.some.injEq] at h; subst h
      exact decodeInst_bs_sys 0xd5087000#32 op1 crm op2 rt _ (Or.inr (Or.inl ⟨rfl, rfl, hc⟩))
    | ic op1 crm op2 rt =>
      simp only [CanonicalBranchSys] at hc
      simp only [encodeInst, encodeBranchSys, hc, ↓reduceIte, Option.some.injEq] at h; subst h
      exact decodeInst_bs_sys 0xd5087000#32 op1 crm op2 rt _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hc⟩)))
    | «at» op1 crm op2 rt =>
      simp only [CanonicalBranchSys] at hc
      simp only [encodeInst, encodeBranchSys, hc, ↓reduceIte, Option.some.injEq] at h; subst h
      exact decodeInst_bs_sys 0xd5087000#32 op1 crm op2 rt _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hc⟩)))

private theorem bv_ext_append_eq {n m : Nat} (a : BitVec n) (b : BitVec m) :
    BitVec.extractLsb' m n (a ++ b) = a ∧ BitVec.extractLsb' 0 m (a ++ b) = b :=
  ⟨by rw [bv_ext_append_left a b (by omega), show m - m = 0 by omega, bv_ext_self],
   by rw [bv_ext_append_right a b (by omega), bv_ext_self]⟩

private theorem ls_clrex_false (w : BitVec 32)
    (h : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4 ∨
         BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4) :
    (w &&& 0xfffff0ff#32) ≠ 0xd503305f#32 := by
  intro heq
  have h25 : BitVec.extractLsb' 25 4 (w &&& 0xfffff0ff#32) = BitVec.extractLsb' 25 4 w := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      show decide (k < 4) = true from by simp [hk], Bool.true_and]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
  have hx := congrArg (fun v => BitVec.extractLsb' 25 4 v) heq
  rw [h25] at hx
  rcases h with hh | hh | hh | hh <;> (rw [hh] at hx; revert hx; decide)

private theorem ls_ldrLit_rt (sz : BitVec 2) (tag : BitVec 6) (imm19 : BitVec 19) (rt : BitVec 5)
    (htag : tag = 0b011000#6 ∨ tag = 0b011100#6) :
    let w : BitVec 32 := sz ++ tag ++ imm19 ++ rt
    (BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4) ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 27 3 w = 3#3 ∧
    BitVec.extractLsb' 26 1 w = BitVec.extractLsb' 2 1 tag ∧
    BitVec.extractLsb' 24 2 w = 0#2 ∧
    BitVec.extractLsb' 5 19 w = imm19 ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htag with rfl | rfl
    · left; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
    · right; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self imm19
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_pair_fields (sz : BitVec 2) (tag : BitVec 5) (mBits : BitVec 2) (lBit : BitVec 1)
    (imm7 : BitVec 7) (rt2 rn rt : BitVec 5)
    (htag : tag = 0b10100#5 ∨ tag = 0b10110#5) :
    let w : BitVec 32 := sz ++ tag ++ mBits ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt
    (BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4) ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 27 3 w = 5#3 ∧
    BitVec.extractLsb' 26 1 w = BitVec.extractLsb' 1 1 tag ∧
    BitVec.extractLsb' 25 1 w = 0#1 ∧
    BitVec.extractLsb' 23 2 w = mBits ∧
    BitVec.extractLsb' 22 1 w = lBit ∧
    BitVec.extractLsb' 15 7 w = imm7 ∧
    BitVec.extractLsb' 10 5 w = rt2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htag with rfl | rfl
    · left; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_right _ _ (by omega)]; decide
    · right; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self mBits
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self lBit
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self imm7
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_np_fields (sz : BitVec 2) (tag : BitVec 7) (lBit : BitVec 1)
    (imm7 : BitVec 7) (rt2 rn rt : BitVec 5)
    (htag : tag = 0b1010000#7 ∨ tag = 0b1011000#7) :
    let w : BitVec 32 := sz ++ tag ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt
    (BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4) ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 27 3 w = 5#3 ∧
    BitVec.extractLsb' 26 1 w = BitVec.extractLsb' 3 1 tag ∧
    BitVec.extractLsb' 25 1 w = 0#1 ∧
    BitVec.extractLsb' 23 2 w = 0#2 ∧
    BitVec.extractLsb' 22 1 w = lBit ∧
    BitVec.extractLsb' 15 7 w = imm7 ∧
    BitVec.extractLsb' 10 5 w = rt2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htag with rfl | rfl
    · left; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
    · right; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self lBit
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self imm7
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_excl9_fields (sz : BitVec 2) (mid : BitVec 9) (rm : BitVec 5) (o0 : BitVec 1)
    (rt2 rn rt : BitVec 5)
    (hmid : BitVec.extractLsb' 2 7 mid = 0b0010001#7 ∨ BitVec.extractLsb' 2 7 mid = 0b0010000#7) :
    let w : BitVec 32 := sz ++ mid ++ rm ++ o0 ++ rt2 ++ rn ++ rt
    BitVec.extractLsb' 25 4 w = 0b0100#4 ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 23 7 w = BitVec.extractLsb' 2 7 mid ∧
    BitVec.extractLsb' 22 1 w = BitVec.extractLsb' 1 1 mid ∧
    BitVec.extractLsb' 21 1 w = BitVec.extractLsb' 0 1 mid ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 15 1 w = o0 ∧
    BitVec.extractLsb' 10 5 w = rt2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 4) = true from by simp [hk], Bool.true_and]
    rcases hmid with hm1 | hm1
    · have hb := congrArg (fun v => v.getLsbD (k + 2)) hm1
      rw [BitVec.getLsbD_extractLsb', show decide (k + 2 < 7) = true from by simp; omega, Bool.true_and] at hb
      rw [show 4 + k = 2 + (k + 2) by omega, hb]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    · have hb := congrArg (fun v => v.getLsbD (k + 2)) hm1
      rw [BitVec.getLsbD_extractLsb', show decide (k + 2 < 7) = true from by simp; omega, Bool.true_and] at hb
      rw [show 4 + k = 2 + (k + 2) by omega, hb]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rm
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self o0
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_cas_fields (b31 : BitVec 1) (b30 : BitVec 1) (mid7 : BitVec 7)
    (a : BitVec 1) (rs : BitVec 5) (r : BitVec 1) (rn rt : BitVec 5)
    (hmid : mid7 = 0b0010000#7 ∨ mid7 = 0b0010001#7) :
    let w : BitVec 32 := b31 ++ b30 ++ mid7 ++ a ++ 1#1 ++ rs ++ r ++ 31#5 ++ rn ++ rt
    BitVec.extractLsb' 25 4 w = 0b0100#4 ∧
    BitVec.extractLsb' 31 1 w = b31 ∧
    BitVec.extractLsb' 30 1 w = b30 ∧
    BitVec.extractLsb' 30 2 w = b31 ++ b30 ∧
    BitVec.extractLsb' 23 7 w = mid7 ∧
    BitVec.extractLsb' 22 1 w = a ∧
    BitVec.extractLsb' 21 1 w = 1#1 ∧
    BitVec.extractLsb' 16 5 w = rs ∧
    BitVec.extractLsb' 15 1 w = r ∧
    BitVec.extractLsb' 10 5 w = 31#5 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    rcases hmid with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self b31
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self b30
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 2) = true from by simp [hk], Bool.true_and]
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self mid7
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self a
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 1#1
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rs
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self r
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 31#5
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_atomic_fields (sz : BitVec 2) (a r : BitVec 1) (rs : BitVec 5)
    (b15 : BitVec 1) (op3 : BitVec 3) (rn rt : BitVec 5) :
    let w : BitVec 32 := sz ++ 0b111000#6 ++ a ++ r ++ 1#1 ++ rs ++ b15 ++ op3 ++ 0#2 ++ rn ++ rt
    BitVec.extractLsb' 25 4 w = 0b1100#4 ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 24 6 w = 0b111000#6 ∧
    BitVec.extractLsb' 23 1 w = a ∧
    BitVec.extractLsb' 22 1 w = r ∧
    BitVec.extractLsb' 21 1 w = 1#1 ∧
    BitVec.extractLsb' 16 5 w = rs ∧
    BitVec.extractLsb' 15 1 w = b15 ∧
    BitVec.extractLsb' 12 3 w = op3 ∧
    BitVec.extractLsb' 10 2 w = 0#2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 0b111000#6
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self a
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self r
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 1#1
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rs
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self b15
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self op3
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 0#2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_ldapr_fields (sz : BitVec 2) (rn rt : BitVec 5) :
    let w : BitVec 32 := sz ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt
    BitVec.extractLsb' 25 4 w = 0b1100#4 ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    (w &&& 0x3ffffc00#32) = 0x38bfc000#32 ∧
    BitVec.extractLsb' 27 3 w = 7#3 ∧
    BitVec.extractLsb' 24 2 w = 0#2 ∧
    BitVec.extractLsb' 24 6 w = 0b111000#6 ∧
    BitVec.extractLsb' 23 7 w ≠ 0b0010000#7 ∧
    BitVec.extractLsb' 23 7 w ≠ 0b0010001#7 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and]
    by_cases h10 : k < 10
    · have hm : (0x3ffffc00#32 : BitVec 32).getLsbD k = false := bv_lsb_eq_of_ext_zero (s := 0) (n := 10) (by decide) (by omega) h10
      have hc : (0x38bfc000#32 : BitVec 32).getLsbD k = false := bv_lsb_eq_of_ext_zero (s := 0) (n := 10) (by decide) (by omega) h10
      rw [hm, Bool.and_false, hc]
    · by_cases h16 : k < 16
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
        have : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · by_cases h21 : k < 21
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
              bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          have : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
        · by_cases h30 : k < 30
          · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                bv_lsb_append_right _ _ (by omega)]
            have : k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · have : k = 30 ∨ k = 31 := by omega
            rcases this with rfl | rfl
            · rw [show (0x3ffffc00#32 : BitVec 32).getLsbD 30 = false from by decide,
                  show (0x38bfc000#32 : BitVec 32).getLsbD 30 = false from by decide, Bool.and_false]
            · rw [show (0x3ffffc00#32 : BitVec 32).getLsbD 31 = false from by decide,
                  show (0x38bfc000#32 : BitVec 32).getLsbD 31 = false from by decide, Bool.and_false]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_ldapur_fields (sz : BitVec 2) (opc : BitVec 2) (imm9 : BitVec 9) (rn rt : BitVec 5) :
    let w : BitVec 32 := sz ++ 0b011001#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt
    BitVec.extractLsb' 25 4 w = 0b1100#4 ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 24 6 w = 0b011001#6 ∧
    BitVec.extractLsb' 22 2 w = opc ∧
    BitVec.extractLsb' 21 1 w = 0#1 ∧
    BitVec.extractLsb' 12 9 w = imm9 ∧
    BitVec.extractLsb' 10 2 w = 0#2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 0b011001#6
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self opc
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 0#1
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self imm9
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 0#2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_uimm_fields (sz : BitVec 2) (tag : BitVec 6) (opc : BitVec 2)
    (imm12 : BitVec 12) (rn rt : BitVec 5)
    (htag : tag = 0b111001#6 ∨ tag = 0b111101#6) :
    let w : BitVec 32 := sz ++ tag ++ opc ++ imm12 ++ rn ++ rt
    (BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4) ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 27 3 w = 7#3 ∧
    BitVec.extractLsb' 26 1 w = BitVec.extractLsb' 2 1 tag ∧
    BitVec.extractLsb' 24 2 w = 1#2 ∧
    BitVec.extractLsb' 24 6 w = tag ∧
    BitVec.extractLsb' 23 7 w ≠ 0b0010000#7 ∧
    BitVec.extractLsb' 23 7 w ≠ 0b0010001#7 ∧
    BitVec.extractLsb' 23 1 w = BitVec.extractLsb' 1 1 opc ∧
    BitVec.extractLsb' 22 1 w = BitVec.extractLsb' 0 1 opc ∧
    BitVec.extractLsb' 22 2 w = opc ∧
    BitVec.extractLsb' 10 12 w = imm12 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htag with rfl | rfl
    · left; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
    · right; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self tag
  · intro heq; have hb := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)] at hb
    rcases htag with rfl | rfl <;> (revert hb; decide)
  · intro heq; have hb := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)] at hb
    rcases htag with rfl | rfl <;> (revert hb; decide)
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self opc
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self imm12
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_imm9_fields (sz : BitVec 2) (tag : BitVec 6) (opc : BitVec 2)
    (imm9 : BitVec 9) (idx2 : BitVec 2) (rn rt : BitVec 5)
    (htag : tag = 0b111000#6 ∨ tag = 0b111100#6) :
    let w : BitVec 32 := sz ++ tag ++ opc ++ 0#1 ++ imm9 ++ idx2 ++ rn ++ rt
    (BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4) ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 27 3 w = 7#3 ∧
    BitVec.extractLsb' 26 1 w = BitVec.extractLsb' 2 1 tag ∧
    BitVec.extractLsb' 24 2 w = 0#2 ∧
    BitVec.extractLsb' 24 6 w = tag ∧
    BitVec.extractLsb' 23 1 w = BitVec.extractLsb' 1 1 opc ∧
    BitVec.extractLsb' 22 1 w = BitVec.extractLsb' 0 1 opc ∧
    BitVec.extractLsb' 22 2 w = opc ∧
    BitVec.extractLsb' 21 1 w = 0#1 ∧
    BitVec.extractLsb' 12 9 w = imm9 ∧
    BitVec.extractLsb' 10 2 w = idx2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htag with rfl | rfl
    · left; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_right _ _ (by omega)]; decide
    · right; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self tag
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self opc
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 0#1
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self imm9
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self idx2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_regoff_fields (sz : BitVec 2) (tag : BitVec 6) (opc : BitVec 2)
    (rm : BitVec 5) (ext : BitVec 3) (s : BitVec 1) (rn rt : BitVec 5)
    (htag : tag = 0b111000#6 ∨ tag = 0b111100#6) :
    let w : BitVec 32 := sz ++ tag ++ opc ++ 1#1 ++ rm ++ ext ++ s ++ 2#2 ++ rn ++ rt
    (BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4) ∧
    BitVec.extractLsb' 30 2 w = sz ∧
    BitVec.extractLsb' 27 3 w = 7#3 ∧
    BitVec.extractLsb' 26 1 w = BitVec.extractLsb' 2 1 tag ∧
    BitVec.extractLsb' 24 2 w = 0#2 ∧
    BitVec.extractLsb' 24 6 w = tag ∧
    BitVec.extractLsb' 23 1 w = BitVec.extractLsb' 1 1 opc ∧
    BitVec.extractLsb' 22 1 w = BitVec.extractLsb' 0 1 opc ∧
    BitVec.extractLsb' 22 2 w = opc ∧
    BitVec.extractLsb' 21 1 w = 1#1 ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 13 3 w = ext ∧
    BitVec.extractLsb' 12 1 w = s ∧
    BitVec.extractLsb' 10 2 w = 2#2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases htag with rfl | rfl
    · left; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
    · right; rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
                 bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; exact bv_ext_self sz
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; rcases htag with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self tag
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self opc
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 1#1
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rm
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self ext
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self s
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self 2#2
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rt

private theorem ls_ne_27_3_of_7 {w : BitVec 32} (h : BitVec.extractLsb' 27 3 w = 7#3) :
    BitVec.extractLsb' 27 3 w ≠ 3#3 ∧ BitVec.extractLsb' 27 3 w ≠ 5#3 ∧
    BitVec.extractLsb' 23 7 w ≠ 0b0010000#7 ∧ BitVec.extractLsb' 23 7 w ≠ 0b0010001#7 := by
  refine ⟨by rw [h]; decide, by rw [h]; decide, ?_, ?_⟩
  · intro heq; have hb := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
    have hb2 := bv_lsb_eq_of_ext h (show 1 < 3 by omega)
    rw [show 23 + 5 = 27 + 1 by omega, hb2] at hb; revert hb; decide
  · intro heq; have hb := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
    have hb2 := bv_lsb_eq_of_ext h (show 1 < 3 by omega)
    rw [show 23 + 5 = 27 + 1 by omega, hb2] at hb; revert hb; decide

private theorem ls_ne_27_3_of_5 {w : BitVec 32} (h : BitVec.extractLsb' 27 3 w = 5#3) :
    BitVec.extractLsb' 27 3 w ≠ 3#3 := by rw [h]; decide

private theorem ls_ne_27_3_of_2 {w : BitVec 32}
    (h : BitVec.extractLsb' 23 7 w = 0b0010000#7 ∨ BitVec.extractLsb' 23 7 w = 0b0010001#7) :
    BitVec.extractLsb' 27 3 w ≠ 3#3 ∧ BitVec.extractLsb' 27 3 w ≠ 5#3 := by
  have hb28 : w.getLsbD 28 = false := by
    rcases h with h1 | h1
    · exact (bv_lsb_eq_of_ext h1 (show 5 < 7 by omega)).trans (by decide)
    · exact (bv_lsb_eq_of_ext h1 (show 5 < 7 by omega)).trans (by decide)
  have hb29 : w.getLsbD 29 = false := by
    rcases h with h1 | h1
    · exact (bv_lsb_eq_of_ext h1 (show 6 < 7 by omega)).trans (by decide)
    · exact (bv_lsb_eq_of_ext h1 (show 6 < 7 by omega)).trans (by decide)
  refine ⟨fun heq => by have := bv_lsb_eq_of_ext heq (show 1 < 3 by omega); rw [hb28] at this; revert this; decide,
          fun heq => by have := bv_lsb_eq_of_ext heq (show 2 < 3 by omega); rw [hb29] at this; revert this; decide⟩

private theorem ls_ne_ldapr_of_b15 {w : BitVec 32} (h : BitVec.extractLsb' 15 1 w = 0#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  bv_and_ne_of_lsb 15 (by decide) (by rw [bv_lsb_eq_of_ext h (show 0 < 1 by omega)]; decide)

private theorem ls_ne_ldapr_of_b12 {w : BitVec 32} (h : BitVec.extractLsb' 12 3 w = 0#3) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  bv_and_ne_of_lsb 14 (by decide) (by rw [bv_lsb_eq_of_ext h (show 2 < 3 by omega)]; decide)

private theorem ls_ne_ldapr_of_24_6 {w : BitVec 32} (h : BitVec.extractLsb' 24 6 w = 0b011001#6) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 ∧ BitVec.extractLsb' 24 2 w ≠ 0#2 ∧
    BitVec.extractLsb' 27 3 w ≠ 5#3 ∧ BitVec.extractLsb' 23 7 w ≠ 0b0010000#7 ∧
    BitVec.extractLsb' 23 7 w ≠ 0b0010001#7 := by
  have hb29 : w.getLsbD 29 = false := (bv_lsb_eq_of_ext h (show 5 < 6 by omega)).trans (by decide)
  have hb24 : w.getLsbD 24 = true := (bv_lsb_eq_of_ext h (show 0 < 6 by omega)).trans (by decide)
  refine ⟨bv_and_ne_of_lsb 29 (by decide) (by rw [hb29]; decide),
          fun heq => by have := bv_lsb_eq_of_ext heq (show 0 < 2 by omega); rw [hb24] at this; revert this; decide,
          fun heq => by have := bv_lsb_eq_of_ext heq (show 2 < 3 by omega); rw [hb29] at this; revert this; decide,
          fun heq => by have := bv_lsb_eq_of_ext heq (show 1 < 7 by omega); rw [hb24] at this; revert this; decide,
          fun heq => by have := bv_lsb_eq_of_ext heq (show 1 < 7 by omega); rw [hb24] at this; revert this; decide⟩

private theorem ls_ne_atomic_of_b21 {w : BitVec 32} (h : BitVec.extractLsb' 21 1 w = 0#1) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  bv_and_ne_of_lsb 21 (by decide) (by rw [bv_lsb_eq_of_ext h (show 0 < 1 by omega)]; decide)

private theorem ls_ne_ldapr_of_idx10 {w : BitVec 32} (h : BitVec.extractLsb' 10 2 w = 2#2) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  bv_and_ne_of_lsb 11 (by decide) (by rw [bv_lsb_eq_of_ext h (show 1 < 2 by omega)]; decide)

private theorem ls_ne_ldapr_of_b24 {w : BitVec 32} (h : BitVec.extractLsb' 24 2 w = 1#2) :
    (w &&& 0x3ffffc00#32) ≠ 0x38bfc000#32 :=
  bv_and_ne_of_lsb 24 (by decide) (by rw [bv_lsb_eq_of_ext h (show 0 < 2 by omega)]; decide)

private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h := x.isLt
  have hv : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases hv with h0 | h0 | h0 | h0
  · left; exact BitVec.eq_of_toNat_eq h0
  · right; left; exact BitVec.eq_of_toNat_eq h0
  · right; right; left; exact BitVec.eq_of_toNat_eq h0
  · right; right; right; exact BitVec.eq_of_toNat_eq h0

private theorem ls_rt_ldapur (signed target64 : Bool) (size : AccessSize) (rt rn : BitVec 5)
    (imm9 : BitVec 9) (w : BitVec 32)
    (hc : validLoadOpc signed target64 size = true)
    (h : encodeLoadStore (.ldapur signed target64 size rt rn imm9) = some w) :
    decodeInst w = some (.loadStore (.ldapur signed target64 size rt rn imm9)) := by
  simp only [encodeLoadStore] at h
  split at h
  · contradiction
  · rename_i opc hopc_eq; injection h with hw; subst hw
    obtain ⟨hop, hsz, h24, hopc, h21, himm, h10, hrn, hrt⟩ := ls_ldapur_fields size.toBits opc imm9 rn rt
    have ⟨_, hne3, hne5, hne10, hne11⟩ := ls_ne_ldapr_of_24_6 h24
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr (Or.inl hop))); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr (Or.inl hop))))]
    simp only [hsz, h24, hopc, h21, himm, h10, hrn, hrt, beq_eq_false_iff_ne.mpr hne3,
      beq_eq_false_iff_ne.mpr hne5, beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
    cases signed <;> cases target64 <;> cases size <;>
      simp [validLoadOpc] at hc hopc_eq <;> first | contradiction | (cases hopc_eq; rfl)

private theorem ls_rt_ldtr (signed target64 : Bool) (size : AccessSize) (rt rn : BitVec 5)
    (imm9 : BitVec 9) (w : BitVec 32)
    (hc : validLoadOpc signed target64 size = true)
    (h : encodeLoadStore (.ldtr signed target64 size rt rn imm9) = some w) :
    decodeInst w = some (.loadStore (.ldtr signed target64 size rt rn imm9)) := by
  simp only [encodeLoadStore] at h
  split at h
  · contradiction
  · rename_i opc hopc_eq; injection h with hw; subst hw
    obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt⟩ :=
      ls_imm9_fields size.toBits 0b111000#6 opc imm9 2#2 rn rt (Or.inl rfl)
    have ⟨hne3, hne5, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
    have hnld := ls_ne_ldapr_of_idx10 h10
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
    simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
    cases signed <;> cases target64 <;> cases size <;>
      simp [validLoadOpc] at hc hopc_eq <;> first | contradiction | (cases hopc_eq; rfl)

private theorem ls_opc_inv_int (isLoad signed target64 : Bool) (size : AccessSize) (opc : BitVec 2)
    (hc : (if !isLoad then !signed && !target64 else validLoadOpc signed target64 size) = true)
    (h : (if !isLoad then if !signed && !target64 then some 0#2 else none
          else if !signed then some 1#2
          else if target64 then if size == .x64 then none else some 2#2
          else if size == .b8 || size == .h16 then some 3#2 else none) = some opc) :
    (opc = 0#2 ∧ isLoad = false ∧ signed = false ∧ target64 = false) ∨
    (opc = 1#2 ∧ isLoad = true ∧ signed = false ∧ target64 = false) ∨
    (opc = 2#2 ∧ isLoad = true ∧ signed = true ∧ target64 = true ∧ size ≠ .x64) ∨
    (opc = 3#2 ∧ isLoad = true ∧ signed = true ∧ target64 = false ∧ (size = .b8 ∨ size = .h16)) := by
  cases isLoad <;> cases signed <;> cases target64 <;> cases size <;>
    simp [validLoadOpc] at hc h <;> first | contradiction | (cases h; simp)

private theorem ls_rt_ldstReg_aux (isLoad signed target64 : Bool) (size : AccessSize)
    (opc : BitVec 2) (rt rn : BitVec 5) (mode : AddrMode) (w : BitVec 32)
    (hinv : (opc = 0#2 ∧ isLoad = false ∧ signed = false ∧ target64 = false) ∨
      (opc = 1#2 ∧ isLoad = true ∧ signed = false ∧ target64 = false) ∨
      (opc = 2#2 ∧ isLoad = true ∧ signed = true ∧ target64 = true ∧ size ≠ .x64) ∨
      (opc = 3#2 ∧ isLoad = true ∧ signed = true ∧ target64 = false ∧ (size = .b8 ∨ size = .h16)))
    (h : (match mode with
      | .uimm imm12 => some (size.toBits ++ 0b111001#6 ++ opc ++ imm12 ++ rn ++ rt)
      | .unscaled imm9 => some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt)
      | .postIndex imm9 => some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 1#2 ++ rn ++ rt)
      | .preIndex imm9 => some (size.toBits ++ 0b111000#6 ++ opc ++ 0#1 ++ imm9 ++ 3#2 ++ rn ++ rt)
      | .regOffset rm ext shift =>
        if extendOptionValid ext then
          let s : BitVec 1 := if shift then 1#1 else 0#1
          some (size.toBits ++ 0b111000#6 ++ opc ++ 1#1 ++ rm ++ ext.encode ++ s ++ 2#2 ++ rn ++ rt)
        else none) = some w) :
    decodeInst w = some (.loadStore (.ldstReg isLoad signed target64 size rt rn mode)) := by
  cases mode with
  | uimm imm12 =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hop, hsz, h27, hv, h24, h24_6, hne10, hne11, h23, h22, hopc, himm, hrn, hrt⟩ :=
      ls_uimm_fields size.toBits 0b111001#6 opc imm12 rn rt (Or.inl rfl)
    rw [show BitVec.extractLsb' 2 1 (0b111001#6 : BitVec 6) = 0#1 from by decide] at hv
    have ⟨_, _, _, _⟩ := ls_ne_27_3_of_7 h27
    have hnld := ls_ne_ldapr_of_b24 h24
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
    simp only [hsz, h27, hv, h24, h24_6, hopc, himm, hrn, hrt,
      show (7#3 == 3#3) = false from by decide,
      show (7#3 == 5#3) = false from by decide,
      show (57#6 == 25#6) = false from by decide,
      show (57#6 == 56#6) = false from by decide,
      show (1#2 == 0#2) = false from by decide,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.or_true,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
    rcases hinv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl, rfl, hs⟩
    · rfl
    · rfl
    · cases size <;> first | (exfalso; exact hne rfl) | rfl
    · rcases hs with rfl | rfl <;> rfl
  | unscaled imm9 =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt⟩ :=
      ls_imm9_fields size.toBits 0b111000#6 opc imm9 0#2 rn rt (Or.inl rfl)
    rw [show BitVec.extractLsb' 2 1 (0b111000#6 : BitVec 6) = 0#1 from by decide] at hv
    have ⟨_, _, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
    have hnld := ls_ne_atomic_of_b21 h21
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
    simp only [hsz, h27, hv, h24, h24_6, hopc, h21, himm, h10, hrn, hrt,
      show (7#3 == 3#3) = false from by decide,
      show (7#3 == 5#3) = false from by decide,
      show (56#6 == 25#6) = false from by decide,
      show (56#6 == 56#6) = true from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
    rcases hinv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl, rfl, hs⟩
    · rfl
    · rfl
    · cases size <;> first | (exfalso; exact hne rfl) | rfl
    · rcases hs with rfl | rfl <;> rfl
  | postIndex imm9 =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt⟩ :=
      ls_imm9_fields size.toBits 0b111000#6 opc imm9 1#2 rn rt (Or.inl rfl)
    rw [show BitVec.extractLsb' 2 1 (0b111000#6 : BitVec 6) = 0#1 from by decide] at hv
    have ⟨_, _, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
    have hnld := ls_ne_atomic_of_b21 h21
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
    simp only [hsz, h27, hv, h24, h24_6, hopc, h21, himm, h10, hrn, hrt,
      show (7#3 == 3#3) = false from by decide,
      show (7#3 == 5#3) = false from by decide,
      show (56#6 == 25#6) = false from by decide,
      show (56#6 == 56#6) = true from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
    rcases hinv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl, rfl, hs⟩
    · rfl
    · rfl
    · cases size <;> first | (exfalso; exact hne rfl) | rfl
    · rcases hs with rfl | rfl <;> rfl
  | preIndex imm9 =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt⟩ :=
      ls_imm9_fields size.toBits 0b111000#6 opc imm9 3#2 rn rt (Or.inl rfl)
    rw [show BitVec.extractLsb' 2 1 (0b111000#6 : BitVec 6) = 0#1 from by decide] at hv
    have ⟨_, _, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
    have hnld := ls_ne_atomic_of_b21 h21
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
    simp only [hsz, h27, hv, h24, h24_6, hopc, h21, himm, h10, hrn, hrt,
      show (7#3 == 3#3) = false from by decide,
      show (7#3 == 5#3) = false from by decide,
      show (56#6 == 25#6) = false from by decide,
      show (56#6 == 56#6) = true from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
    rcases hinv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl, rfl, hs⟩
    · rfl
    · rfl
    · cases size <;> first | (exfalso; exact hne rfl) | rfl
    · rcases hs with rfl | rfl <;> rfl
  | regOffset rm ext sh =>
    dsimp only at h
    split at h
    · rename_i hext; simp only [Option.some.injEq] at h; subst h
      cases sh
      · obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, hrm, hext3, hs, h10, hrn, hrt⟩ :=
          ls_regoff_fields size.toBits 0b111000#6 opc rm ext.encode 0#1 rn rt (Or.inl rfl)
        rw [show BitVec.extractLsb' 2 1 (0b111000#6 : BitVec 6) = 0#1 from by decide] at hv
        have ⟨_, _, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
        have hnld := ls_ne_ldapr_of_idx10 h10
        apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
        rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
        simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, hrm, hext3, hs, h10, hrn, hrt,
          show (7#3 == 3#3) = false from by decide,
          show (7#3 == 5#3) = false from by decide,
          show (56#6 == 25#6) = false from by decide,
          show (56#6 == 56#6) = true from by decide,
          show (0#1 == 1#1) = false from by decide,
          show (1#1 == 0#1) = false from by decide,
          beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
          Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
          beq_self_eq_true, ↓reduceIte, accessSize_roundtrip, extendType_roundtrip, hext]
        rcases hinv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl, rfl, hs⟩
        · rfl
        · rfl
        · cases size <;> first | (exfalso; exact hne rfl) | rfl
        · rcases hs with rfl | rfl <;> rfl
      · obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, hrm, hext3, hs, h10, hrn, hrt⟩ :=
          ls_regoff_fields size.toBits 0b111000#6 opc rm ext.encode 1#1 rn rt (Or.inl rfl)
        rw [show BitVec.extractLsb' 2 1 (0b111000#6 : BitVec 6) = 0#1 from by decide] at hv
        have ⟨_, _, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
        have hnld := ls_ne_ldapr_of_idx10 h10
        apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
        rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
        simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, hrm, hext3, hs, h10, hrn, hrt,
          show (7#3 == 3#3) = false from by decide,
          show (7#3 == 5#3) = false from by decide,
          show (56#6 == 25#6) = false from by decide,
          show (56#6 == 56#6) = true from by decide,
          show (1#1 == 0#1) = false from by decide,
          beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
          Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
          beq_self_eq_true, ↓reduceIte, accessSize_roundtrip, extendType_roundtrip, hext]
        rcases hinv with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, hne⟩ | ⟨rfl, rfl, rfl, rfl, hs⟩
        · rfl
        · rfl
        · cases size <;> first | (exfalso; exact hne rfl) | rfl
        · rcases hs with rfl | rfl <;> rfl
    · contradiction

private theorem ls_rt_ldstReg (isLoad signed target64 : Bool) (size : AccessSize)
    (rt rn : BitVec 5) (mode : AddrMode) (w : BitVec 32)
    (hc : (if !isLoad then !signed && !target64 else validLoadOpc signed target64 size) = true)
    (h : encodeLoadStore (.ldstReg isLoad signed target64 size rt rn mode) = some w) :
    decodeInst w = some (.loadStore (.ldstReg isLoad signed target64 size rt rn mode)) := by
  simp only [encodeLoadStore] at h
  generalize hopc_def : (if !isLoad then if !signed && !target64 then some 0#2 else none
    else if !signed then some 1#2
    else if target64 then if size == .x64 then none else some 2#2
    else if size == .b8 || size == .h16 then some 3#2 else none) = opcOpt at h
  cases opcOpt with
  | none => contradiction
  | some opc =>
    exact ls_rt_ldstReg_aux isLoad signed target64 size opc rt rn mode w
      (ls_opc_inv_int isLoad signed target64 size opc hc hopc_def) h

private theorem ls_rt_fp_uimm (isLoad : Bool) (imm12 : BitVec 12) (rn rt : BitVec 5)
    (size : FpAccessSize) :
    decodeInst (size.toSizeOpc.1 ++ 0b111101#6 ++ (size.toSizeOpc.2 ++ (if isLoad then 1#1 else 0#1)) ++ imm12 ++ rn ++ rt) =
    some (.loadStore (if isLoad then .ldrFp size rt rn (.uimm imm12) else .strFp size rt rn (.uimm imm12))) := by
  obtain ⟨hop, hsz, h27, hv, h24, h24_6, hne10, hne11, h23, h22, hopc, himm, hrn, hrt⟩ :=
    ls_uimm_fields size.toSizeOpc.1 0b111101#6 (size.toSizeOpc.2 ++ (if isLoad then 1#1 else 0#1)) imm12 rn rt (Or.inr rfl)
  rw [show BitVec.extractLsb' 2 1 (0b111101#6 : BitVec 6) = 1#1 from by decide] at hv
  have ⟨hne3, hne5, _, _⟩ := ls_ne_27_3_of_7 h27
  have hnld := ls_ne_ldapr_of_b24 h24
  apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
  simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, himm, hrn, hrt,
    beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, ↓reduceIte]
  cases size <;> cases isLoad <;> rfl

private theorem ls_rt_fp_imm9 (isLoad : Bool) (imm9 : BitVec 9) (idx2 : BitVec 2)
    (rn rt : BitVec 5) (size : FpAccessSize) (hidx : idx2 = 0#2 ∨ idx2 = 1#2 ∨ idx2 = 3#2) :
    decodeInst (size.toSizeOpc.1 ++ 0b111100#6 ++ (size.toSizeOpc.2 ++ (if isLoad then 1#1 else 0#1)) ++ 0#1 ++ imm9 ++ idx2 ++ rn ++ rt) =
    some (.loadStore (if isLoad then .ldrFp size rt rn (match idx2.toNat with | 0 => .unscaled imm9 | 1 => .postIndex imm9 | _ => .preIndex imm9)
                      else .strFp size rt rn (match idx2.toNat with | 0 => .unscaled imm9 | 1 => .postIndex imm9 | _ => .preIndex imm9))) := by
  obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt⟩ :=
    ls_imm9_fields size.toSizeOpc.1 0b111100#6 (size.toSizeOpc.2 ++ (if isLoad then 1#1 else 0#1)) imm9 idx2 rn rt (Or.inr rfl)
  rw [show BitVec.extractLsb' 2 1 (0b111100#6 : BitVec 6) = 1#1 from by decide] at hv
  have ⟨hne3, hne5, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
  have hnld := ls_ne_atomic_of_b21 h21
  apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
  simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt,
    beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, ↓reduceIte]
  rcases hidx with rfl | rfl | rfl <;> cases size <;> cases isLoad <;> rfl

private theorem ls_rt_fp_regoff (isLoad : Bool) (rm : BitVec 5) (ext : ExtendType) (sh : Bool)
    (rn rt : BitVec 5) (size : FpAccessSize) (hext : extendOptionValid ext = true) :
    decodeInst (size.toSizeOpc.1 ++ 0b111100#6 ++ (size.toSizeOpc.2 ++ (if isLoad then 1#1 else 0#1)) ++ 1#1 ++ rm ++ ext.encode ++ (if sh then 1#1 else 0#1) ++ 2#2 ++ rn ++ rt) =
    some (.loadStore (if isLoad then .ldrFp size rt rn (.regOffset rm ext sh)
                      else .strFp size rt rn (.regOffset rm ext sh))) := by
  obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, hrm, hext3, hs, h10, hrn, hrt⟩ :=
    ls_regoff_fields size.toSizeOpc.1 0b111100#6 (size.toSizeOpc.2 ++ (if isLoad then 1#1 else 0#1)) rm ext.encode (if sh then 1#1 else 0#1) rn rt (Or.inr rfl)
  rw [show BitVec.extractLsb' 2 1 (0b111100#6 : BitVec 6) = 1#1 from by decide] at hv
  have ⟨hne3, hne5, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
  have hnld := ls_ne_ldapr_of_idx10 h10
  apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
  simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, hrm, hext3, hs, h10, hrn, hrt,
    beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, ↓reduceIte,
    extendType_roundtrip, hext]
  cases size <;> cases isLoad <;> cases sh <;> rfl

private theorem ls_rt_ldrFp (size : FpAccessSize) (rt rn : BitVec 5) (mode : AddrMode) (w : BitVec 32)
    (h : encodeLoadStore (.ldrFp size rt rn mode) = some w) :
    decodeInst w = some (.loadStore (.ldrFp size rt rn mode)) := by
  cases mode with
  | uimm imm12 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_uimm true imm12 rn rt size
  | unscaled imm9 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_imm9 true imm9 0#2 rn rt size (Or.inl rfl)
  | postIndex imm9 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_imm9 true imm9 1#2 rn rt size (Or.inr (Or.inl rfl))
  | preIndex imm9 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_imm9 true imm9 3#2 rn rt size (Or.inr (Or.inr rfl))
  | regOffset rm ext sh =>
    simp only [encodeLoadStore] at h
    split at h
    · rename_i hext; simp only [Option.some.injEq] at h; subst h
      simpa using ls_rt_fp_regoff true rm ext sh rn rt size hext
    · contradiction

private theorem ls_rt_strFp (size : FpAccessSize) (rt rn : BitVec 5) (mode : AddrMode) (w : BitVec 32)
    (h : encodeLoadStore (.strFp size rt rn mode) = some w) :
    decodeInst w = some (.loadStore (.strFp size rt rn mode)) := by
  cases mode with
  | uimm imm12 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_uimm false imm12 rn rt size
  | unscaled imm9 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_imm9 false imm9 0#2 rn rt size (Or.inl rfl)
  | postIndex imm9 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_imm9 false imm9 1#2 rn rt size (Or.inr (Or.inl rfl))
  | preIndex imm9 =>
    simp only [encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_fp_imm9 false imm9 3#2 rn rt size (Or.inr (Or.inr rfl))
  | regOffset rm ext sh =>
    simp only [encodeLoadStore] at h
    split at h
    · rename_i hext; simp only [Option.some.injEq] at h; subst h
      simpa using ls_rt_fp_regoff false rm ext sh rn rt size hext
    · contradiction

private theorem ls_rt_ldrLit_aux (sz : BitVec 2) (tag : BitVec 6) (imm19 : BitVec 19)
    (rt : BitVec 5) (kind : LiteralKind) (htag : tag = 0b011000#6 ∨ tag = 0b011100#6)
    (hvalid : ¬(tag = 0b011100#6 ∧ sz = 3#2))
    (hk : (if BitVec.extractLsb' 2 1 tag == 0#1 then
      match sz.toNat with | 0 => some LiteralKind.w32 | 1 => some .x64 | 2 => some .sw64 | _ => some .prfm
      else match sz.toNat with | 0 => some .s32 | 1 => some .d64 | 2 => some .q128 | _ => none) = some kind) :
    decodeInst (sz ++ tag ++ imm19 ++ rt) = some (.loadStore (.ldrLit kind rt imm19)) := by
  obtain ⟨hop, hsz, h27, hv, h24, himm, hrt⟩ := ls_ldrLit_rt sz tag imm19 rt htag
  apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
  simp only [hsz, h27, hv, h24, himm, hrt, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self]
  rcases htag with rfl | rfl <;> rcases bv2_cases sz with rfl | rfl | rfl | rfl
  all_goals first | (exfalso; exact hvalid ⟨rfl, rfl⟩) | (simp only [BitVec.extractLsb', BitVec.toNat_ofNat] at hk; cases hk; rfl)

private theorem ls_rt_ldrLit (kind : LiteralKind) (rt : BitVec 5) (imm19 : BitVec 19) (w : BitVec 32)
    (h : encodeLoadStore (.ldrLit kind rt imm19) = some w) :
    decodeInst w = some (.loadStore (.ldrLit kind rt imm19)) := by
  cases kind <;> simp only [encodeLoadStore, Option.some.injEq] at h <;> subst h
  · exact ls_rt_ldrLit_aux 0#2 0b011000#6 imm19 rt .w32 (Or.inl rfl) (by decide) (by decide)
  · exact ls_rt_ldrLit_aux 1#2 0b011000#6 imm19 rt .x64 (Or.inl rfl) (by decide) (by decide)
  · exact ls_rt_ldrLit_aux 2#2 0b011000#6 imm19 rt .sw64 (Or.inl rfl) (by decide) (by decide)
  · exact ls_rt_ldrLit_aux 0#2 0b011100#6 imm19 rt .s32 (Or.inr rfl) (by decide) (by decide)
  · exact ls_rt_ldrLit_aux 1#2 0b011100#6 imm19 rt .d64 (Or.inr rfl) (by decide) (by decide)
  · exact ls_rt_ldrLit_aux 2#2 0b011100#6 imm19 rt .q128 (Or.inr rfl) (by decide) (by decide)
  · exact ls_rt_ldrLit_aux 3#2 0b011000#6 imm19 rt .prfm (Or.inl rfl) (by decide) (by decide)

private theorem ls_rt_np_int (pw : PairWidth) (lBit : BitVec 1)
    (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) (hsw : pw ≠ .sw64) :
    decodeInst (pw.toOpc ++ 0b1010000#7 ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt) =
    some (.loadStore (if lBit == 1#1 then .ldnp pw rt rt2 rn imm7 else .stnp pw rt rt2 rn imm7)) := by
  let w : BitVec 32 := pw.toOpc ++ 0b1010000#7 ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt
  obtain ⟨hop, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt⟩ := ls_np_fields pw.toOpc 0b1010000#7 lBit imm7 rt2 rn rt (Or.inl rfl)
  have hop4 : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4 ∨
      BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4 := by
    rcases hop with h0 | h0; exact Or.inl h0; exact Or.inr (Or.inl h0)
  apply decodeInst_ls_op0 w _ hop4; unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false w hop4)]
  simp only [w, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt,
    show (5#3 == 3#3) = false from by decide,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, beq_self_eq_true, ↓reduceIte]
  have hl_cases : lBit = 0#1 ∨ lBit = 1#1 := by
    have := lBit.isLt
    rcases (show lBit.toNat = 0 ∨ lBit.toNat = 1 by omega) with h0 | h0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h0
  cases pw <;> rcases hl_cases with rfl | rfl
  all_goals first | (exfalso; exact hsw rfl) | rfl

private theorem ls_rt_np_fp (pw : FpPairWidth) (lBit : BitVec 1)
    (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) :
    decodeInst (pw.toOpc ++ 0b1011000#7 ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt) =
    some (.loadStore (if lBit == 1#1 then .ldnpFp pw rt rt2 rn imm7 else .stnpFp pw rt rt2 rn imm7)) := by
  let w : BitVec 32 := pw.toOpc ++ 0b1011000#7 ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt
  obtain ⟨hop, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt⟩ := ls_np_fields pw.toOpc 0b1011000#7 lBit imm7 rt2 rn rt (Or.inr rfl)
  have hop4 : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4 ∨
      BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4 := by
    rcases hop with h0 | h0; exact Or.inl h0; exact Or.inr (Or.inl h0)
  apply decodeInst_ls_op0 w _ hop4; unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false w hop4)]
  simp only [w, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt,
    show (5#3 == 3#3) = false from by decide,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, beq_self_eq_true, ↓reduceIte]
  have hl_cases : lBit = 0#1 ∨ lBit = 1#1 := by
    have := lBit.isLt
    rcases (show lBit.toNat = 0 ∨ lBit.toNat = 1 by omega) with h0 | h0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h0
  cases pw <;> rcases hl_cases with rfl | rfl <;> rfl

private theorem ls_rt_pair_int (pw : PairWidth) (mode : PairAddrMode) (lBit : BitVec 1)
    (rt2 rn rt : BitVec 5) (hsw : lBit = 1#1 ∨ pw ≠ .sw64) :
    let (mBits, imm7) := match mode with | .postIndex im => (1#2, im) | .signedOffset im => (2#2, im) | .preIndex im => (3#2, im)
    decodeInst (pw.toOpc ++ 0b10100#5 ++ mBits ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt) =
    some (.loadStore (if lBit == 1#1 then .ldp pw rt rt2 rn mode else .stp pw rt rt2 rn mode)) := by
  let mb := match mode with | .postIndex im => (1#2, im) | .signedOffset im => (2#2, im) | .preIndex im => (3#2, im)
  let w : BitVec 32 := pw.toOpc ++ 0b10100#5 ++ mb.1 ++ lBit ++ mb.2 ++ rt2 ++ rn ++ rt
  obtain ⟨hop, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt⟩ := ls_pair_fields pw.toOpc 0b10100#5 mb.1 lBit mb.2 rt2 rn rt (Or.inl rfl)
  have hop4 : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4 ∨
      BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4 := by
    rcases hop with h0 | h0; exact Or.inl h0; exact Or.inr (Or.inl h0)
  apply decodeInst_ls_op0 w _ hop4; unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false w hop4)]
  simp only [w, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt,
    show (5#3 == 3#3) = false from by decide,
    show BitVec.extractLsb' 1 1 (0b10100#5 : BitVec 5) = 0#1 from by decide,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, beq_self_eq_true, ↓reduceIte]
  have hl_cases : lBit = 0#1 ∨ lBit = 1#1 := by
    have := lBit.isLt
    rcases (show lBit.toNat = 0 ∨ lBit.toNat = 1 by omega) with h0 | h0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h0
  rcases hl_cases with rfl | rfl <;> cases mode <;> cases pw
  all_goals dsimp only [mb]
  all_goals first | rfl | (cases hsw with | inl h1 => exact absurd h1 (by decide) | inr h1 => exact absurd rfl h1)

private theorem ls_rt_pair_fp (pw : FpPairWidth) (mode : PairAddrMode) (lBit : BitVec 1)
    (rt2 rn rt : BitVec 5) :
    let (mBits, imm7) := match mode with | .postIndex im => (1#2, im) | .signedOffset im => (2#2, im) | .preIndex im => (3#2, im)
    decodeInst (pw.toOpc ++ 0b10110#5 ++ mBits ++ lBit ++ imm7 ++ rt2 ++ rn ++ rt) =
    some (.loadStore (if lBit == 1#1 then .ldpFp pw rt rt2 rn mode else .stpFp pw rt rt2 rn mode)) := by
  let mb := match mode with | .postIndex im => (1#2, im) | .signedOffset im => (2#2, im) | .preIndex im => (3#2, im)
  let w : BitVec 32 := pw.toOpc ++ 0b10110#5 ++ mb.1 ++ lBit ++ mb.2 ++ rt2 ++ rn ++ rt
  obtain ⟨hop, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt⟩ := ls_pair_fields pw.toOpc 0b10110#5 mb.1 lBit mb.2 rt2 rn rt (Or.inr rfl)
  have hop4 : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨ BitVec.extractLsb' 25 4 w = 0b0110#4 ∨
      BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4 := by
    rcases hop with h0 | h0; exact Or.inl h0; exact Or.inr (Or.inl h0)
  apply decodeInst_ls_op0 w _ hop4; unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false w hop4)]
  simp only [w, hsz, h27, hv, h25, h23, hl, himm, hrt2, hrn, hrt,
    show (5#3 == 3#3) = false from by decide,
    Bool.false_eq_true, Bool.false_and, Bool.and_self, beq_self_eq_true, ↓reduceIte]
  have hl_cases : lBit = 0#1 ∨ lBit = 1#1 := by
    have := lBit.isLt
    rcases (show lBit.toNat = 0 ∨ lBit.toNat = 1 by omega) with h0 | h0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h0
  cases pw <;> cases mode <;> rcases hl_cases with rfl | rfl <;> rfl

private theorem ls_rt_excl_ar (isLoad : Bool) (size : AccessSize) (rt rn : BitVec 5) :
    decodeInst (size.toBits ++ (if isLoad then 0b001000110#9 else 0b001000100#9) ++ 31#5 ++ 1#1 ++ 31#5 ++ rn ++ rt) =
    some (.loadStore (if isLoad then .ldar size rt rn else .stlr size rt rn)) := by
  cases isLoad
  · obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
      ls_excl9_fields size.toBits 0b001000100#9 31#5 1#1 31#5 rn rt (Or.inl (by decide))
    rw [show BitVec.extractLsb' 2 7 (0b001000100#9 : BitVec 9) = 0b0010001#7 from by decide] at h23
    rw [show BitVec.extractLsb' 1 1 (0b001000100#9 : BitVec 9) = 0#1 from by decide] at h22
    rw [show BitVec.extractLsb' 0 1 (0b001000100#9 : BitVec 9) = 0#1 from by decide] at h21
    have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inr h23)
    apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
    simp only [hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
      show (0b0010001#7 == 0b0010000#7) = false from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
  · obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
      ls_excl9_fields size.toBits 0b001000110#9 31#5 1#1 31#5 rn rt (Or.inl (by decide))
    rw [show BitVec.extractLsb' 2 7 (0b001000110#9 : BitVec 9) = 0b0010001#7 from by decide] at h23
    rw [show BitVec.extractLsb' 1 1 (0b001000110#9 : BitVec 9) = 1#1 from by decide] at h22
    rw [show BitVec.extractLsb' 0 1 (0b001000110#9 : BitVec 9) = 0#1 from by decide] at h21
    have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inr h23)
    apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
    simp only [hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
      show (0b0010001#7 == 0b0010000#7) = false from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]

private theorem ls_rt_excl_xr (isLoad acqRel : Bool) (size : AccessSize) (ws rt rn : BitVec 5)
    (hws : isLoad = false ∨ ws = 31#5) :
    decodeInst (size.toBits ++ (if isLoad then 0b001000010#9 else 0b001000000#9) ++ ws ++ (if acqRel then 1#1 else 0#1) ++ 31#5 ++ rn ++ rt) =
    some (.loadStore (if isLoad then .ldxr acqRel size rt rn else .stxr acqRel size ws rt rn)) := by
  cases isLoad <;> cases acqRel
  · obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
      ls_excl9_fields size.toBits 0b001000000#9 ws 0#1 31#5 rn rt (Or.inr (by decide))
    rw [show BitVec.extractLsb' 2 7 (0b001000000#9 : BitVec 9) = 0b0010000#7 from by decide] at h23
    rw [show BitVec.extractLsb' 1 1 (0b001000000#9 : BitVec 9) = 0#1 from by decide] at h22
    rw [show BitVec.extractLsb' 0 1 (0b001000000#9 : BitVec 9) = 0#1 from by decide] at h21
    have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inl h23)
    apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
    simp only [hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
      show (0b0010000#7 == 0b0010001#7) = false from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
  · obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
      ls_excl9_fields size.toBits 0b001000000#9 ws 1#1 31#5 rn rt (Or.inr (by decide))
    rw [show BitVec.extractLsb' 2 7 (0b001000000#9 : BitVec 9) = 0b0010000#7 from by decide] at h23
    rw [show BitVec.extractLsb' 1 1 (0b001000000#9 : BitVec 9) = 0#1 from by decide] at h22
    rw [show BitVec.extractLsb' 0 1 (0b001000000#9 : BitVec 9) = 0#1 from by decide] at h21
    have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inl h23)
    apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
    simp only [hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
      show (0b0010000#7 == 0b0010001#7) = false from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
  · rcases hws with h0 | rfl; · contradiction
    obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
      ls_excl9_fields size.toBits 0b001000010#9 31#5 0#1 31#5 rn rt (Or.inr (by decide))
    rw [show BitVec.extractLsb' 2 7 (0b001000010#9 : BitVec 9) = 0b0010000#7 from by decide] at h23
    rw [show BitVec.extractLsb' 1 1 (0b001000010#9 : BitVec 9) = 1#1 from by decide] at h22
    rw [show BitVec.extractLsb' 0 1 (0b001000010#9 : BitVec 9) = 0#1 from by decide] at h21
    have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inl h23)
    apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
    simp only [hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
      show (0b0010000#7 == 0b0010001#7) = false from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
  · rcases hws with h0 | rfl; · contradiction
    obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
      ls_excl9_fields size.toBits 0b001000010#9 31#5 1#1 31#5 rn rt (Or.inr (by decide))
    rw [show BitVec.extractLsb' 2 7 (0b001000010#9 : BitVec 9) = 0b0010000#7 from by decide] at h23
    rw [show BitVec.extractLsb' 1 1 (0b001000010#9 : BitVec 9) = 1#1 from by decide] at h22
    rw [show BitVec.extractLsb' 0 1 (0b001000010#9 : BitVec 9) = 0#1 from by decide] at h21
    have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inl h23)
    apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
    simp only [hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
      show (0b0010000#7 == 0b0010001#7) = false from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]

private theorem ls_rt_excl_xp_aux (is64 : Bool) (mid : BitVec 9) (ws : BitVec 5) (o0 : BitVec 1)
    (rt2 rn rt : BitVec 5) (hmid : BitVec.extractLsb' 2 7 mid = 0b0010000#7)
    (h1 : BitVec.extractLsb' 0 1 mid = 1#1)
    (hws : BitVec.extractLsb' 1 1 mid = 0#1 ∨ ws = 31#5) :
    decodeInst ((if is64 then 3#2 else 2#2) ++ mid ++ ws ++ o0 ++ rt2 ++ rn ++ rt) =
    some (.loadStore (if BitVec.extractLsb' 1 1 mid == 1#1 then .ldxp (o0 == 1#1) is64 rt rt2 rn else .stxp (o0 == 1#1) is64 ws rt rt2 rn)) := by
  let w : BitVec 32 := (if is64 then 3#2 else 2#2) ++ mid ++ ws ++ o0 ++ rt2 ++ rn ++ rt
  obtain ⟨hop, hsz, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt⟩ :=
    ls_excl9_fields (if is64 then 3#2 else 2#2) mid ws o0 rt2 rn rt (Or.inr hmid)
  rw [hmid] at h23; rw [h1] at h21
  have ⟨hne3, hne5⟩ := ls_ne_27_3_of_2 (Or.inl h23)
  have h31 : BitVec.extractLsb' 31 1 w = 1#1 := by
    have hb := bv_lsb_eq_of_ext hsz (show 1 < 2 by omega)
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have : k = 0 := by omega
    subst this; rw [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true from rfl, Bool.true_and, Nat.add_zero, hb]
    cases is64 <;> decide
  have h30 : BitVec.extractLsb' 30 1 w = (if is64 then 1#1 else 0#1) := by
    have hb := bv_lsb_eq_of_ext hsz (show 0 < 2 by omega)
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have : k = 0 := by omega
    subst this; rw [BitVec.getLsbD_extractLsb', show decide (0 < 1) = true from rfl, Bool.true_and, Nat.add_zero, hb]
    cases is64 <;> decide
  apply decodeInst_ls_op0 w _ (Or.inl hop); unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false w (Or.inl hop))]
  simp only [w, h31, h30, h23, h22, h21, hrm, ho0, hrt2, hrn, hrt,
    show (0b0010000#7 == 0b0010001#7) = false from by decide,
    show (1#1 == 0#1) = false from by decide,
    beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, beq_self_eq_true, ↓reduceIte]
  have hm : BitVec.extractLsb' 1 1 mid = 0#1 ∨ BitVec.extractLsb' 1 1 mid = 1#1 := by
    have := (BitVec.extractLsb' 1 1 mid).isLt
    rcases (show (BitVec.extractLsb' 1 1 mid).toNat = 0 ∨ (BitVec.extractLsb' 1 1 mid).toNat = 1 by omega) with h0 | h0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h0
  have ho : o0 = 0#1 ∨ o0 = 1#1 := by
    have := o0.isLt
    rcases (show o0.toNat = 0 ∨ o0.toNat = 1 by omega) with h0 | h0
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h0
  cases is64 <;> rcases hm with h2 | h2 <;> rcases ho with rfl | rfl
  all_goals simp only [h2, show (0#1 == 1#1) = false from by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  all_goals first | rfl | (cases hws with | inl h3 => exact absurd (h2.symm.trans h3) (by decide) | inr h3 => subst h3; rfl)

private theorem ls_rt_excl_xp (isLoad acqRel is64 : Bool) (ws rt rt2 rn : BitVec 5)
    (hws : isLoad = false ∨ ws = 31#5) :
    decodeInst ((if is64 then 3#2 else 2#2) ++ (if isLoad then 0b001000011#9 else 0b001000001#9) ++ ws ++ (if acqRel then 1#1 else 0#1) ++ rt2 ++ rn ++ rt) =
    some (.loadStore (if isLoad then .ldxp acqRel is64 rt rt2 rn else .stxp acqRel is64 ws rt rt2 rn)) := by
  cases isLoad <;> cases acqRel
  · simpa using ls_rt_excl_xp_aux is64 0b001000001#9 ws 0#1 rt2 rn rt (by decide) (by decide) (Or.inl (by decide))
  · simpa using ls_rt_excl_xp_aux is64 0b001000001#9 ws 1#1 rt2 rn rt (by decide) (by decide) (Or.inl (by decide))
  · rcases hws with h0 | rfl; · contradiction
    simpa using ls_rt_excl_xp_aux is64 0b001000011#9 31#5 0#1 rt2 rn rt (by decide) (by decide) (Or.inr rfl)
  · rcases hws with h0 | rfl; · contradiction
    simpa using ls_rt_excl_xp_aux is64 0b001000011#9 31#5 1#1 rt2 rn rt (by decide) (by decide) (Or.inr rfl)

private theorem ls_rt_atomic_swp (isSwp : Bool) (op : AtomicOp) (ord : MemOrdering) (size : AccessSize)
    (rs rt rn : BitVec 5) :
    decodeInst (size.toBits ++ 0b111000#6 ++ ord.toAR.1 ++ ord.toAR.2 ++ 1#1 ++ rs ++ (if isSwp then 1#1 else 0#1) ++ (if isSwp then 0#3 else op.toBits) ++ 0#2 ++ rn ++ rt) =
    some (.loadStore (if isSwp then .swp ord size rs rt rn else .ldAtomic op ord size rs rt rn)) := by
  cases isSwp
  · obtain ⟨hop, hsz, h24, h23, h22, h21, hrs, h15, hop3, h10, hrn, hrt⟩ :=
      ls_atomic_fields size.toBits ord.toAR.1 ord.toAR.2 rs 0#1 op.toBits rn rt
    have hnld := ls_ne_ldapr_of_b15 h15
    have hne3 : BitVec.extractLsb' 27 3 _ ≠ 3#3 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 2 < 3 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 5 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    have hne5 : BitVec.extractLsb' 27 3 _ ≠ 5#3 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 1 < 3 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 4 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    have hne10 : BitVec.extractLsb' 23 7 _ ≠ 0b0010000#7 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 4 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    have hne11 : BitVec.extractLsb' 23 7 _ ≠ 0b0010001#7 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 4 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr (Or.inl hop))); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr (Or.inl hop))))]
    simp only [hsz, h24, h23, h22, h21, hrs, h15, hop3, h10, hrn, hrt,
      show (0b111000#6 == 0b011001#6) = false from by decide,
      show (0b111000#6 == 0b111000#6) = true from by decide,
      show (0#1 == 1#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hnld, beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, beq_self_eq_true, ↓reduceIte,
      accessSize_roundtrip, memOrdering_roundtrip, atomicOp_roundtrip]
  · obtain ⟨hop, hsz, h24, h23, h22, h21, hrs, h15, hop3, h10, hrn, hrt⟩ :=
      ls_atomic_fields size.toBits ord.toAR.1 ord.toAR.2 rs 1#1 0#3 rn rt
    have hnld := ls_ne_ldapr_of_b12 hop3
    have hne3 : BitVec.extractLsb' 27 3 _ ≠ 3#3 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 2 < 3 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 5 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    have hne5 : BitVec.extractLsb' 27 3 _ ≠ 5#3 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 1 < 3 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 4 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    have hne10 : BitVec.extractLsb' 23 7 _ ≠ 0b0010000#7 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 4 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    have hne11 : BitVec.extractLsb' 23 7 _ ≠ 0b0010001#7 := fun heq => by
      have h1 := bv_lsb_eq_of_ext heq (show 5 < 7 by omega)
      have h2 := bv_lsb_eq_of_ext h24 (show 4 < 6 by omega)
      rw [h2] at h1; revert h1; decide
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr (Or.inl hop))); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr (Or.inl hop))))]
    simp only [hsz, h24, h23, h22, h21, hrs, h15, hop3, h10, hrn, hrt,
      show (0b111000#6 == 0b011001#6) = false from by decide,
      show (0b111000#6 == 0b111000#6) = true from by decide,
      show (1#1 == 0#1) = false from by decide,
      beq_eq_false_iff_ne.mpr hnld, beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, beq_self_eq_true, ↓reduceIte,
      accessSize_roundtrip, memOrdering_roundtrip]

private theorem ls_rt_stlur (size : AccessSize) (rt rn : BitVec 5) (imm9 : BitVec 9) :
    decodeInst (size.toBits ++ 0b011001000#9 ++ imm9 ++ 0#2 ++ rn ++ rt) =
    some (.loadStore (.stlur size rt rn imm9)) := by
  have hcat : size.toBits ++ 0b011001000#9 ++ imm9 ++ 0#2 ++ rn ++ rt =
      size.toBits ++ 0b011001#6 ++ 0#2 ++ 0#1 ++ imm9 ++ 0#2 ++ rn ++ rt := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    by_cases h1 : k < 5
    · rw [bv_lsb_append_right _ _ h1, bv_lsb_append_right _ _ h1]
    · by_cases h2 : k < 10
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega),
            bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
      · by_cases h3 : k < 12
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega),
              bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
        · by_cases h4 : k < 21
          · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega),
                bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          · by_cases h5 : k < 22
            · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
              have : k = 21 := by omega
              subst this; decide
            · by_cases h6 : k < 24
              · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega),
                    bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
                have : k = 22 ∨ k = 23 := by omega
                rcases this with rfl | rfl <;> decide
              · by_cases h7 : k < 30
                · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega),
                      bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
                  have : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
                  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                      bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
                  exact congrArg size.toBits.getLsbD (by omega)
  rw [hcat]
  obtain ⟨hop, hsz, h24, hopc, h21, himm, h10, hrn, hrt⟩ := ls_ldapur_fields size.toBits 0#2 imm9 rn rt
  have ⟨_, hne3, hne5, hne10, hne11⟩ := ls_ne_ldapr_of_24_6 h24
  apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr (Or.inl hop))); unfold decodeLoadStore
  rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr (Or.inl hop))))]
  simp only [hsz, h24, hopc, h21, himm, h10, hrn, hrt, beq_eq_false_iff_ne.mpr hne3,
    beq_eq_false_iff_ne.mpr hne5, beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11,
    Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
  rfl

theorem decodeInst_encodeInst_loadStore_canonical (i : LoadStoreInst) (w : BitVec 32)
    (hc : CanonicalLoadStore i = true) (h : encodeInst (.loadStore i) = some w) :
    decodeInst w = some (.loadStore i) := by
  cases i with
  | clrex crm =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    exact decodeInst_clrex crm
  | ldrLit kind rt imm19 =>
    exact ls_rt_ldrLit kind rt imm19 w h
  | ldnp width rt rt2 rn imm7 =>
    cases width <;> simp only [CanonicalLoadStore, bne_self_eq_false] at hc
    all_goals (try contradiction)
    · simp only [encodeInst, encodeLoadStore, show (PairWidth.w32 == .sw64) = false from by decide,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ls_rt_np_int .w32 1#1 imm7 rt2 rn rt (by decide)
    · simp only [encodeInst, encodeLoadStore, show (PairWidth.x64 == .sw64) = false from by decide,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ls_rt_np_int .x64 1#1 imm7 rt2 rn rt (by decide)
  | stnp width rt rt2 rn imm7 =>
    cases width <;> simp only [CanonicalLoadStore, bne_self_eq_false] at hc
    all_goals (try contradiction)
    · simp only [encodeInst, encodeLoadStore, show (PairWidth.w32 == .sw64) = false from by decide,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ls_rt_np_int .w32 0#1 imm7 rt2 rn rt (by decide)
    · simp only [encodeInst, encodeLoadStore, show (PairWidth.x64 == .sw64) = false from by decide,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      exact ls_rt_np_int .x64 0#1 imm7 rt2 rn rt (by decide)
  | ldnpFp width rt rt2 rn imm7 =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_np_fp width 1#1 imm7 rt2 rn rt
  | stnpFp width rt rt2 rn imm7 =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_np_fp width 0#1 imm7 rt2 rn rt
  | ldp width rt rt2 rn mode =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    cases mode with
    | postIndex im => exact ls_rt_pair_int width (.postIndex im) 1#1 rt2 rn rt (Or.inl rfl)
    | signedOffset im => exact ls_rt_pair_int width (.signedOffset im) 1#1 rt2 rn rt (Or.inl rfl)
    | preIndex im => exact ls_rt_pair_int width (.preIndex im) 1#1 rt2 rn rt (Or.inl rfl)
  | stp width rt rt2 rn mode =>
    cases width <;> simp only [CanonicalLoadStore, bne_self_eq_false] at hc
    all_goals (try contradiction)
    · simp only [encodeInst, encodeLoadStore, show (PairWidth.w32 == .sw64) = false from by decide,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      cases mode with
      | postIndex im => exact ls_rt_pair_int .w32 (.postIndex im) 0#1 rt2 rn rt (Or.inr (by decide))
      | signedOffset im => exact ls_rt_pair_int .w32 (.signedOffset im) 0#1 rt2 rn rt (Or.inr (by decide))
      | preIndex im => exact ls_rt_pair_int .w32 (.preIndex im) 0#1 rt2 rn rt (Or.inr (by decide))
    · simp only [encodeInst, encodeLoadStore, show (PairWidth.x64 == .sw64) = false from by decide,
        Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
      cases mode with
      | postIndex im => exact ls_rt_pair_int .x64 (.postIndex im) 0#1 rt2 rn rt (Or.inr (by decide))
      | signedOffset im => exact ls_rt_pair_int .x64 (.signedOffset im) 0#1 rt2 rn rt (Or.inr (by decide))
      | preIndex im => exact ls_rt_pair_int .x64 (.preIndex im) 0#1 rt2 rn rt (Or.inr (by decide))
  | ldpFp width rt rt2 rn mode =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    cases mode with
    | postIndex im => exact ls_rt_pair_fp width (.postIndex im) 1#1 rt2 rn rt
    | signedOffset im => exact ls_rt_pair_fp width (.signedOffset im) 1#1 rt2 rn rt
    | preIndex im => exact ls_rt_pair_fp width (.preIndex im) 1#1 rt2 rn rt
  | stpFp width rt rt2 rn mode =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    cases mode with
    | postIndex im => exact ls_rt_pair_fp width (.postIndex im) 0#1 rt2 rn rt
    | signedOffset im => exact ls_rt_pair_fp width (.signedOffset im) 0#1 rt2 rn rt
    | preIndex im => exact ls_rt_pair_fp width (.preIndex im) 0#1 rt2 rn rt
  | ldar size rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_excl_ar true size rt rn
  | stlr size rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_excl_ar false size rt rn
  | ldxr acq size rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_excl_xr true acq size 31#5 rt rn (Or.inr rfl)
  | stxr rel size ws wt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_excl_xr false rel size ws wt rn (Or.inl rfl)
  | ldxp acq is64 rt rt2 rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_excl_xp true acq is64 31#5 rt rt2 rn (Or.inr rfl)
  | stxp rel is64 ws wt wt2 rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_excl_xp false rel is64 ws wt wt2 rn (Or.inl rfl)
  | cas ord size rs rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    have hsz_eq : BitVec.extractLsb' 1 1 size.toBits ++ BitVec.extractLsb' 0 1 size.toBits = size.toBits := by
      cases size <;> rfl
    let w : BitVec 32 := BitVec.extractLsb' 1 1 size.toBits ++ BitVec.extractLsb' 0 1 size.toBits ++ 0b0010001#7 ++ ord.toAR.1 ++ 1#1 ++ rs ++ ord.toAR.2 ++ 31#5 ++ rn ++ rt
    have hw : size.toBits ++ 0b0010001#7 ++ ord.toAR.1 ++ 1#1 ++ rs ++ ord.toAR.2 ++ 31#5 ++ rn ++ rt = w := by
      dsimp only [w]; rw [hsz_eq]
    rw [hw]
    obtain ⟨hop, _, _, hsz, h23, h22, h21, hrs, hr, hrt2, hrn, hrt⟩ :=
      ls_cas_fields (BitVec.extractLsb' 1 1 size.toBits) (BitVec.extractLsb' 0 1 size.toBits) 0b0010001#7 ord.toAR.1 rs ord.toAR.2 rn rt (Or.inr rfl)
    change BitVec.extractLsb' 25 4 w = 0b0100#4 at hop
    change BitVec.extractLsb' 30 2 w = _ at hsz
    change BitVec.extractLsb' 23 7 w = 0b0010001#7 at h23
    change BitVec.extractLsb' 22 1 w = ord.toAR.1 at h22
    change BitVec.extractLsb' 21 1 w = 1#1 at h21
    change BitVec.extractLsb' 16 5 w = rs at hrs
    change BitVec.extractLsb' 15 1 w = ord.toAR.2 at hr
    change BitVec.extractLsb' 10 5 w = 31#5 at hrt2
    change BitVec.extractLsb' 5 5 w = rn at hrn
    change BitVec.extractLsb' 0 5 w = rt at hrt
    have hsz' : BitVec.extractLsb' 30 2 w = size.toBits := hsz.trans hsz_eq
    have h27 : BitVec.extractLsb' 27 3 w = 1#3 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_extractLsb', show decide (k < 3) = true from by simp [hk], Bool.true_and]
      have hkr : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hkr with rfl | rfl | rfl
      · exact (bv_lsb_eq_of_ext h23 (show 4 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 5 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 6 < 7 by omega)).trans (by decide)
    have h24_2 : BitVec.extractLsb' 24 2 w = 0#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_extractLsb', show decide (k < 2) = true from by simp [hk], Bool.true_and]
      have hkr : k = 0 ∨ k = 1 := by omega
      rcases hkr with rfl | rfl
      · exact (bv_lsb_eq_of_ext h23 (show 1 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 2 < 7 by omega)).trans (by decide)
    have h29_6 : BitVec.extractLsb' 24 6 w = 0b001000#6 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      rw [BitVec.getLsbD_extractLsb', show decide (k < 6) = true from by simp [hk], Bool.true_and]
      have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (bv_lsb_eq_of_ext h23 (show 1 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 2 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 3 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 4 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 5 < 7 by omega)).trans (by decide)
      · exact (bv_lsb_eq_of_ext h23 (show 6 < 7 by omega)).trans (by decide)
    have hhop4 : BitVec.extractLsb' 25 4 w = 0b0100#4 ∨
        BitVec.extractLsb' 25 4 w = 0b0110#4 ∨ BitVec.extractLsb' 25 4 w = 0b1100#4 ∨ BitVec.extractLsb' 25 4 w = 0b1110#4 := Or.inl hop
    apply decodeInst_ls_op0 w _ hhop4; unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false w hhop4)]
    simp only [hsz', h23, h22, h21, hrs, hr, hrt2, hrn, hrt, h27, h24_2, show (0b0010001#7 == 0b0010000#7) = false from by decide,
      show (1#3 == 3#3) = false from by decide,
      show (1#3 == 5#3) = false from by decide,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip, memOrdering_roundtrip]
  | casp ord is64 rs rt rn =>
    simp only [CanonicalLoadStore, Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [encodeInst, encodeLoadStore, hc.1, hc.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    have aux : ∀ (b30 : BitVec 1),
        let w : BitVec 32 := (0#1 ++ b30) ++ 0b0010000#7 ++ ord.toAR.1 ++ 1#1 ++ rs ++ ord.toAR.2 ++ 31#5 ++ rn ++ rt
        decodeInst w = some (.loadStore (.casp ord (b30 == 1#1) rs rt rn)) := by
      intro b30
      dsimp only
      obtain ⟨hop, h31, h30, _, h23, h22, h21, hrs, hr, hrt2, hrn, hrt⟩ :=
        ls_cas_fields 0#1 b30 0b0010000#7 ord.toAR.1 rs ord.toAR.2 rn rt (Or.inl rfl)
      have h27 : BitVec.extractLsb' 27 3 ((0#1 ++ b30) ++ 0b0010000#7 ++ ord.toAR.1 ++ 1#1 ++ rs ++ ord.toAR.2 ++ 31#5 ++ rn ++ rt) = 1#3 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_extractLsb', show decide (k < 3) = true from by simp [hk], Bool.true_and]
        have hkr : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases hkr with rfl | rfl | rfl
        · exact (bv_lsb_eq_of_ext h23 (show 4 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 5 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 6 < 7 by omega)).trans (by decide)
      have h24_2 : BitVec.extractLsb' 24 2 ((0#1 ++ b30) ++ 0b0010000#7 ++ ord.toAR.1 ++ 1#1 ++ rs ++ ord.toAR.2 ++ 31#5 ++ rn ++ rt) = 0#2 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_extractLsb', show decide (k < 2) = true from by simp [hk], Bool.true_and]
        have hkr : k = 0 ∨ k = 1 := by omega
        rcases hkr with rfl | rfl
        · exact (bv_lsb_eq_of_ext h23 (show 1 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 2 < 7 by omega)).trans (by decide)
      have h29_6 : BitVec.extractLsb' 24 6 ((0#1 ++ b30) ++ 0b0010000#7 ++ ord.toAR.1 ++ 1#1 ++ rs ++ ord.toAR.2 ++ 31#5 ++ rn ++ rt) = 0b001000#6 := by
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        rw [BitVec.getLsbD_extractLsb', show decide (k < 6) = true from by simp [hk], Bool.true_and]
        have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
        rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (bv_lsb_eq_of_ext h23 (show 1 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 2 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 3 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 4 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 5 < 7 by omega)).trans (by decide)
        · exact (bv_lsb_eq_of_ext h23 (show 6 < 7 by omega)).trans (by decide)
      apply decodeInst_ls_op0 _ _ (Or.inl hop); unfold decodeLoadStore
      rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inl hop))]
      simp only [h31, h30, h23, h22, h21, hrs, hr, hrt2, hrn, hrt, h27, h24_2, hc.1, hc.2,
        show (1#3 == 3#3) = false from by decide,
        show (1#3 == 5#3) = false from by decide,
        Bool.or_self, Bool.false_eq_true, Bool.false_and, Bool.and_self,
        beq_self_eq_true, ↓reduceIte, memOrdering_roundtrip]
    cases is64
    · exact aux 0#1
    · exact aux 1#1
  | ldAtomic op ord size rs rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_atomic_swp false op ord size rs rt rn
  | swp ord size rs rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    simpa using ls_rt_atomic_swp true .add ord size rs rt rn
  | ldapr size rt rn =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    obtain ⟨hop, hsz, hmask, h27, _, h24_6, hne10, hne11, hrn, hrt⟩ := ls_ldapr_fields size.toBits rn rt
    have hne3 : BitVec.extractLsb' 27 3 (size.toBits ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt) ≠ 3#3 := by
      rw [h27]; decide
    have hne5 : BitVec.extractLsb' 27 3 (size.toBits ++ 0b111000101#9 ++ 31#5 ++ 0b110000#6 ++ rn ++ rt) ≠ 5#3 := by
      rw [h27]; decide
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr (Or.inl hop))); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr (Or.inl hop))))]
    simp only [hsz, hmask, h24_6, hrn, hrt, beq_eq_false_iff_ne.mpr hne3, beq_eq_false_iff_ne.mpr hne5,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11,
      show (0b111000#6 == 25#6) = false from by decide,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]
  | stlur size rt rn imm9 =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    exact ls_rt_stlur size rt rn imm9
  | ldapur signed target64 size rt rn imm9 =>
    simp only [encodeInst] at h
    exact ls_rt_ldapur signed target64 size rt rn imm9 w hc h
  | sttr size rt rn imm9 =>
    simp only [encodeInst, encodeLoadStore, Option.some.injEq] at h; subst h
    obtain ⟨hop, hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt⟩ :=
      ls_imm9_fields size.toBits 0b111000#6 0#2 imm9 2#2 rn rt (Or.inl rfl)
    have ⟨hne3, hne5, hne10, hne11⟩ := ls_ne_27_3_of_7 h27
    have hnld := ls_ne_ldapr_of_idx10 h10
    apply decodeInst_ls_op0 _ _ (Or.inr (Or.inr hop)); unfold decodeLoadStore
    rw [beq_eq_false_iff_ne.mpr (ls_clrex_false _ (Or.inr (Or.inr hop)))]
    simp only [hsz, h27, hv, h24, h24_6, h23, h22, hopc, h21, himm, h10, hrn, hrt,
      beq_eq_false_iff_ne.mpr hne10, beq_eq_false_iff_ne.mpr hne11, beq_eq_false_iff_ne.mpr hnld,
      Bool.false_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.true_or,
      beq_self_eq_true, ↓reduceIte, accessSize_roundtrip]; rfl
  | ldtr signed target64 size rt rn imm9 =>
    simp only [encodeInst] at h
    exact ls_rt_ldtr signed target64 size rt rn imm9 w hc h
  | ldstReg isLoad signed target64 size rt rn mode =>
    simp only [CanonicalLoadStore, Bool.and_eq_true] at hc
    simp only [encodeInst] at h
    exact ls_rt_ldstReg isLoad signed target64 size rt rn mode w hc.1 h
  | ldrFp size rt rn mode =>
    simp only [encodeInst] at h
    exact ls_rt_ldrFp size rt rn mode w h
  | strFp size rt rn mode =>
    simp only [encodeInst] at h
    exact ls_rt_strFp size rt rn mode w h

private theorem sf_aes_mask (base : BitVec 32) (rn rd : BitVec 5)
    (hlow : (base &&& 0x3ff#32) = 0#32)
    (hmask : (base &&& 0xfffffc00#32) = base) :
    let w := base ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd
    (w &&& 0xfffffc00#32) = base ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  have h1 : (base ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) &&& 0xfffffc00#32 = base := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_or]
    by_cases h10 : k < 10
    · have hm : (0xfffffc00#32 : BitVec 32).getLsbD k = false :=
        bv_lsb_eq_of_ext_zero (s := 0) (n := 10) (by decide) (Nat.zero_le k) (by omega)
      have hb : base.getLsbD k = false := by
        have := congrArg (fun v => v.getLsbD k) hlow
        rw [BitVec.getLsbD_and] at this
        have hmt : (0x3ff#32 : BitVec 32).getLsbD k = true := by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hmt, Bool.and_true] at this
        exact this.trans (bv_lsb_eq_of_ext_zero (s := 0) (n := 32) (by decide) (Nat.zero_le k) (by omega))
      rw [hm, Bool.and_false, hb]
    · have hsr : (BitVec.zeroExtend 32 rn <<< 5).getLsbD k = false := by
        rw [BitVec.getLsbD_shiftLeft]; simp only [hk, decide_true, Bool.true_and, show ¬(k < 5) by omega, decide_false, Bool.not_false, Bool.true_and]
        rw [BitVec.getLsbD_setWidth]; simp [show k - 5 < 32 by omega, BitVec.getLsbD_of_ge rn (k - 5) (by omega)]
      have hrd : (BitVec.zeroExtend 32 rd).getLsbD k = false := by
        rw [BitVec.getLsbD_setWidth]; simp [hk, BitVec.getLsbD_of_ge rd k (by omega)]
      rw [hsr, hrd, Bool.or_false, Bool.or_false]
      have := congrArg (fun v => v.getLsbD k) hmask
      rw [BitVec.getLsbD_and] at this; exact this
  have h2 : BitVec.extractLsb' 5 5 (base ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) = rn := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 5) = true from by simp [hk], Bool.true_and]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or]
    have hb : base.getLsbD (5 + k) = false := by
      have := congrArg (fun v => v.getLsbD (5 + k)) hlow
      rw [BitVec.getLsbD_and] at this
      have hmt : (0x3ff#32 : BitVec 32).getLsbD (5 + k) = true := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hmt, Bool.and_true] at this
      have hz : (0#32 : BitVec 32).getLsbD (5 + k) = false := by
        have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hkr with rfl | rfl | rfl | rfl | rfl <;> decide
      exact this.trans hz
    have hsr : (BitVec.zeroExtend 32 rn <<< 5).getLsbD (5 + k) = rn.getLsbD k := by
      rw [BitVec.getLsbD_shiftLeft]; simp [show 5 + k < 32 by omega, show ¬(5 + k < 5) by omega, hk, show k < 32 by omega]
    have hrd : (BitVec.zeroExtend 32 rd).getLsbD (5 + k) = false := by
      rw [BitVec.getLsbD_setWidth]; simp [show 5 + k < 32 by omega]
    rw [hb, hsr, hrd, Bool.false_or, Bool.or_false]
  have h3 : BitVec.extractLsb' 0 5 (base ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) = rd := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 5) = true from by simp [hk], Bool.true_and, Nat.zero_add]
    rw [BitVec.getLsbD_or, BitVec.getLsbD_or]
    have hb : base.getLsbD k = false := by
      have := congrArg (fun v => v.getLsbD k) hlow
      rw [BitVec.getLsbD_and] at this
      have hmt : (0x3ff#32 : BitVec 32).getLsbD k = true := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hmt, Bool.and_true] at this
      exact this.trans (bv_lsb_eq_of_ext_zero (s := 0) (n := 32) (by decide) (Nat.zero_le k) (by omega))
    have hsr : (BitVec.zeroExtend 32 rn <<< 5).getLsbD k = false := by
      rw [BitVec.getLsbD_shiftLeft]; simp [show k < 5 by omega]
    have hrd : (BitVec.zeroExtend 32 rd).getLsbD k = rd.getLsbD k := by
      rw [BitVec.getLsbD_setWidth]; simp [show k < 32 by omega, hk]
    rw [hb, hsr, hrd, Bool.false_or, Bool.false_or]
  exact ⟨h1, h2, h3⟩

private theorem sf_op0_of_and {w mask target : BitVec 32} {r : BitVec 4}
    (h : (w &&& mask) = target)
    (hm : BitVec.extractLsb' 25 4 mask = 0xf#4)
    (ht : BitVec.extractLsb' 25 4 target = r) :
    BitVec.extractLsb' 25 4 w = r := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hw := congrArg (fun v => v.getLsbD (25 + k)) h
  rw [BitVec.getLsbD_and] at hw
  have hmk := bv_lsb_eq_of_ext hm hk
  have hmt : (0xf#4 : BitVec 4).getLsbD k = true := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  rw [hmk, hmt, Bool.and_true] at hw
  rw [BitVec.getLsbD_extractLsb', show decide (k < 4) = true from by simp [hk], Bool.true_and, hw]
  exact bv_lsb_eq_of_ext ht hk

private theorem sf_rt_aese (rd rn : BitVec 5) :
    decodeInst (0x4e284800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) =
    some (.simdFp (.aese rd rn)) := by
  obtain ⟨hm, hrn, hrd⟩ := sf_aes_mask 0x4e284800#32 rn rd (by decide) (by decide)
  apply decodeInst_sf_op0 _ _ (Or.inr (Or.inl (sf_op0_of_and hm (by decide) (by decide))))
  unfold decodeSimdFp; simp [hm, hrn, hrd]

private theorem sf_rt_aesd (rd rn : BitVec 5) :
    decodeInst (0x4e285800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) =
    some (.simdFp (.aesd rd rn)) := by
  obtain ⟨hm, hrn, hrd⟩ := sf_aes_mask 0x4e285800#32 rn rd (by decide) (by decide)
  apply decodeInst_sf_op0 _ _ (Or.inr (Or.inl (sf_op0_of_and hm (by decide) (by decide))))
  unfold decodeSimdFp; simp [hm, hrn, hrd]

private theorem sf_rt_aesmc (rd rn : BitVec 5) :
    decodeInst (0x4e286800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) =
    some (.simdFp (.aesmc rd rn)) := by
  obtain ⟨hm, hrn, hrd⟩ := sf_aes_mask 0x4e286800#32 rn rd (by decide) (by decide)
  apply decodeInst_sf_op0 _ _ (Or.inr (Or.inl (sf_op0_of_and hm (by decide) (by decide))))
  unfold decodeSimdFp; simp [hm, hrn, hrd]

private theorem sf_rt_aesimc (rd rn : BitVec 5) :
    decodeInst (0x4e287800#32 ||| (BitVec.zeroExtend 32 rn <<< 5) ||| BitVec.zeroExtend 32 rd) =
    some (.simdFp (.aesimc rd rn)) := by
  obtain ⟨hm, hrn, hrd⟩ := sf_aes_mask 0x4e287800#32 rn rd (by decide) (by decide)
  apply decodeInst_sf_op0 _ _ (Or.inr (Or.inl (sf_op0_of_and hm (by decide) (by decide))))
  unfold decodeSimdFp; simp [hm, hrn, hrd]

private theorem sf_and_eq_of_bits {w mask target : BitVec 32}
    (h : ∀ k, k < 32 → mask.getLsbD k = true → w.getLsbD k = target.getLsbD k)
    (ht : ∀ k, k < 32 → mask.getLsbD k = false → target.getLsbD k = false) :
    (w &&& mask) = target := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and]
  cases hm : mask.getLsbD k
  · simp [ht k hk hm]
  · simp [h k hk hm]

private theorem sf_ne_aes_of_and_ne {w : BitVec 32} (k : Nat) (_hk : k < 32)
    (hm : (0xfffffc00#32 : BitVec 32).getLsbD k = true)
    (hb : w.getLsbD k ≠ (0x4e284800#32 : BitVec 32).getLsbD k) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 := by
  intro h; have := congrArg (fun v => v.getLsbD k) h; rw [BitVec.getLsbD_and, hm, Bool.and_true] at this; exact hb this

private theorem sf_ne_mask_of_bit {w mask target : BitVec 32} (k : Nat)
    (hm : mask.getLsbD k = true) (hb : w.getLsbD k ≠ target.getLsbD k) :
    (w &&& mask) ≠ target := by
  intro h; have := congrArg (fun v => v.getLsbD k) h; rw [BitVec.getLsbD_and, hm, Bool.and_true] at this; exact hb this

private theorem sf_rt_pmull (upper : Bool) (rd rn rm : BitVec 5) :
    decodeInst (0#1 ++ encBit upper ++ 0x0e#6 ++ 3#2 ++ 1#1 ++ rm ++ 0x38#6 ++ rn ++ rd) =
    some (.simdFp (.pmull upper rd rn rm)) := by
  let w : BitVec 32 := 0#1 ++ encBit upper ++ 0x0e#6 ++ 3#2 ++ 1#1 ++ rm ++ 0x38#6 ++ rn ++ rd
  have h25 : BitVec.extractLsb' 25 4 w = 0b0111#4 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; decide
  have h30 : w.getLsbD 30 = upper := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    exact encBit_lsb upper
  have hrm : BitVec.extractLsb' 16 5 w = rm := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rm
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rn
  have hrd : BitVec.extractLsb' 0 5 w = rd := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self rd
  have h15 : w.getLsbD 15 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  have hpmull : (w &&& 0xbfe0fc00#32) = 0x0ee0e000#32 := by
    apply sf_and_eq_of_bits
    · intro k hk hmk
      by_cases h1 : k < 10
      · have hk1 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
        rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
      · by_cases h2 : k < 16
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          have hk2 : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
          rcases hk2 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · by_cases h3 : k < 21
          · have hk3 : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
            rcases hk3 with rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
          · by_cases h4 : k < 22
            · have hk4 : k = 21 := by omega
              subst hk4
              rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
            · by_cases h5 : k < 24
              · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                    bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
                have hk5 : k = 22 ∨ k = 23 := by omega
                rcases hk5 with rfl | rfl <;> decide
              · by_cases h6 : k < 30
                · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                      bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                      bv_lsb_append_right _ _ (by omega)]
                  have hk6 : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 := by omega
                  rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                · by_cases h7 : k = 30
                  · subst h7; exact absurd hmk (by decide)
                  · have hk7 : k = 31 := by omega
                    subst hk7
                    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
    · intro k hk hmk
      have hkr : k < 10 ∨ (16 ≤ k ∧ k < 21) ∨ k = 30 := by
        by_cases hc : k < 10 ∨ (16 ≤ k ∧ k < 21) ∨ k = 30
        · exact hc
        · have hkc : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
               k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 31 := by omega
          rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
      rcases hkr with h1 | ⟨h1, h2⟩ | rfl
      · exact bv_lsb_eq_of_ext_zero (s := 0) (n := 10) (by decide) (Nat.zero_le k) (by omega)
      · exact bv_lsb_eq_of_ext_zero (s := 16) (n := 5) (by decide) h1 (by omega)
      · decide
  apply decodeInst_sf_op0 w _ (Or.inr (Or.inl h25)); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e284800#32) 15 (by decide) (by rw [h15]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e285800#32) 15 (by decide) (by rw [h15]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e286800#32) 15 (by decide) (by rw [h15]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e287800#32) 15 (by decide) (by rw [h15]; decide)),
    hpmull, h30, hrm, hrn, hrd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem sf_rt_ptrue (es : SveElemSize) (pd : BitVec 4) (pat : BitVec 5) :
    decodeInst (0x25#8 ++ es.sizeCode ++ 0x18#6 ++ 0x38#6 ++ pat ++ 0#1 ++ pd) =
    some (.simdFp (.ptrue es pd pat)) := by
  let w : BitVec 32 := 0x25#8 ++ es.sizeCode ++ 0x18#6 ++ 0x38#6 ++ pat ++ 0#1 ++ pd
  have h25 : BitVec.extractLsb' 25 4 w = 0b0010#4 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  have hsz : BitVec.extractLsb' 22 2 w = es.sizeCode := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hpd : BitVec.extractLsb' 0 4 w = pd := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hpat : BitVec.extractLsb' 5 5 w = pat := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h29 : w.getLsbD 29 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h26 : w.getLsbD 26 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h27 : w.getLsbD 27 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have hmask : (w &&& 0xff3ffc10#32) = 0x2518e000#32 := by
    apply sf_and_eq_of_bits
    · intro k hk hmk
      by_cases h1 : k = 4
      · subst h1; rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · by_cases h2 : 10 ≤ k ∧ k < 16
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          have hkr : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
          rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · by_cases h3 : 16 ≤ k ∧ k < 22
          · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
            have hkr : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
            rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · by_cases h4 : 24 ≤ k
            · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
              have hkr : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
              rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            · have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 22 ∨ k = 23 := by omega
              rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
    · intro k hk hmk
      have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 22 ∨ k = 23 := by
        by_cases hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 22 ∨ k = 23
        · exact hc
        · have hkc : k = 4 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                   k = 20 ∨ k = 21 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
          rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
      rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply decodeInst_sf_op0 w _ (Or.inl h25); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e284800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e285800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e286800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e287800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xbfe0fc00#32) (target := 0x0ee0e000#32) 27 (by decide) (by rw [h27]; decide)),
    hmask, hsz, hpd, hpat, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, sveElemSize_rt]

private theorem sf_rt_whilelt (es : SveElemSize) (is64 : Bool) (pd : BitVec 4) (rn rm : BitVec 5) :
    decodeInst (0x25#8 ++ es.sizeCode ++ 1#1 ++ rm ++ 0#3 ++ encBit is64 ++ 1#2 ++ rn ++ 0#1 ++ pd) =
    some (.simdFp (.whilelt es is64 pd rn rm)) := by
  let w : BitVec 32 := 0x25#8 ++ es.sizeCode ++ 1#1 ++ rm ++ 0#3 ++ encBit is64 ++ 1#2 ++ rn ++ 0#1 ++ pd
  have h25 : BitVec.extractLsb' 25 4 w = 0b0010#4 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  have hsz : BitVec.extractLsb' 22 2 w = es.sizeCode := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hrm : BitVec.extractLsb' 16 5 w = rm := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h12 : w.getLsbD 12 = is64 := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; exact encBit_lsb is64
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hpd : BitVec.extractLsb' 0 4 w = pd := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h29 : w.getLsbD 29 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h26 : w.getLsbD 26 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h21 : w.getLsbD 21 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  have h27 : w.getLsbD 27 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have hmask : (w &&& 0xff20ec10#32) = 0x25200400#32 := by
    apply sf_and_eq_of_bits
    · intro k hk hmk
      by_cases h1 : k = 4
      · subst h1; rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · by_cases h2 : 10 ≤ k ∧ k < 12
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          have hkr : k = 10 ∨ k = 11 := by omega
          rcases hkr with rfl | rfl <;> decide
        · by_cases h3 : 13 ≤ k ∧ k < 16
          · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
            have hkr : k = 13 ∨ k = 14 ∨ k = 15 := by omega
            rcases hkr with rfl | rfl | rfl <;> decide
          · by_cases h4 : k = 21
            · subst h4; rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
            · by_cases h5 : 24 ≤ k
              · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                    bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                    bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
                have hkr : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
                rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
              · have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨
                           k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 22 ∨ k = 23 := by omega
                rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
    · intro k hk hmk
      have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨
                 k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 22 ∨ k = 23 := by
        by_cases hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨
                 k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 22 ∨ k = 23
        · exact hc
        · have hkc : k = 4 ∨ k = 10 ∨ k = 11 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 21 ∨
                   k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
          rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
      rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply decodeInst_sf_op0 w _ (Or.inl h25); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e284800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e285800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e286800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e287800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xbfe0fc00#32) (target := 0x0ee0e000#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xff3ffc10#32) (target := 0x2518e000#32) 21 (by decide) (by rw [h21]; decide)),
    hmask, hsz, h12, hpd, hrn, hrm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, sveElemSize_rt]

private theorem sf_rt_addSve (es : SveElemSize) (pg : BitVec 3) (zdn zm : BitVec 5) :
    decodeInst (0x04#8 ++ es.sizeCode ++ 0#6 ++ 0#3 ++ pg ++ zm ++ zdn) =
    some (.simdFp (.addSve es pg zdn zm)) := by
  let w : BitVec 32 := 0x04#8 ++ es.sizeCode ++ 0#6 ++ 0#3 ++ pg ++ zm ++ zdn
  have h25 : BitVec.extractLsb' 25 4 w = 0b0010#4 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  have hsz : BitVec.extractLsb' 22 2 w = es.sizeCode := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hpg : BitVec.extractLsb' 10 3 w = pg := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hzm : BitVec.extractLsb' 5 5 w = zm := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hzdn : BitVec.extractLsb' 0 5 w = zdn := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h30 : w.getLsbD 30 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h29 : w.getLsbD 29 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h26 : w.getLsbD 26 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h27 : w.getLsbD 27 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have hmask : (w &&& 0xff3fe000#32) = 0x04000000#32 := by
    apply sf_and_eq_of_bits
    · intro k hk hmk
      by_cases h1 : 13 ≤ k ∧ k < 16
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
        have hkr : k = 13 ∨ k = 14 ∨ k = 15 := by omega
        rcases hkr with rfl | rfl | rfl <;> decide
      · by_cases h2 : 16 ≤ k ∧ k < 22
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          have hkr : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
          rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · by_cases h3 : 24 ≤ k
          · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
            have hkr : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
            rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          · have hkr : k < 13 ∨ k = 22 ∨ k = 23 := by omega
            rcases hkr with hlt | rfl | rfl
            · exact absurd (bv_lsb_eq_of_ext_zero (c := 0xff3fe000#32) (s := 0) (n := 13) (by decide) (Nat.zero_le k) (by omega)) (by rw [hmk]; decide)
            · exact absurd hmk (by decide)
            · exact absurd hmk (by decide)
    · intro k hk hmk
      have hkr : k < 13 ∨ k = 22 ∨ k = 23 := by
        by_cases hc : k < 13 ∨ k = 22 ∨ k = 23
        · exact hc
        · have hkc : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨
                   k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
          rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
      rcases hkr with hlt | rfl | rfl
      · exact bv_lsb_eq_of_ext_zero (c := 0x04000000#32) (s := 0) (n := 13) (by decide) (Nat.zero_le k) (by omega)
      · decide
      · decide
  apply decodeInst_sf_op0 w _ (Or.inl h25); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e284800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e285800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e286800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e287800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xbfe0fc00#32) (target := 0x0ee0e000#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xff3ffc10#32) (target := 0x2518e000#32) 29 (by decide) (by rw [h29]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xff20ec10#32) (target := 0x25200400#32) 29 (by decide) (by rw [h29]; decide)),
    hmask, hsz, hpg, hzm, hzdn, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, sveElemSize_rt]

private theorem sf_rt_movSve (es : SveElemSize) (pg : BitVec 3) (zd zn : BitVec 5) :
    decodeInst (0x05#8 ++ es.sizeCode ++ 1#1 ++ zd ++ 3#2 ++ 0#1 ++ pg ++ zn ++ zd) =
    some (.simdFp (.movSve es pg zd zn)) := by
  let w : BitVec 32 := 0x05#8 ++ es.sizeCode ++ 1#1 ++ zd ++ 3#2 ++ 0#1 ++ pg ++ zn ++ zd
  have h25 : BitVec.extractLsb' 25 4 w = 0b0010#4 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  have hsz : BitVec.extractLsb' 22 2 w = es.sizeCode := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hrm : BitVec.extractLsb' 16 5 w = zd := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hpg : BitVec.extractLsb' 10 3 w = pg := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hzn : BitVec.extractLsb' 5 5 w = zn := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hzd : BitVec.extractLsb' 0 5 w = zd := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h24 : w.getLsbD 24 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h30 : w.getLsbD 30 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h29 : w.getLsbD 29 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h26 : w.getLsbD 26 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have h27 : w.getLsbD 27 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  have hmask : (w &&& 0xff20e000#32) = 0x0520c000#32 := by
    apply sf_and_eq_of_bits
    · intro k hk hmk
      by_cases h1 : k = 13
      · subst h1; rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · by_cases h2 : 14 ≤ k ∧ k < 16
        · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
          have hkr : k = 14 ∨ k = 15 := by omega
          rcases hkr with rfl | rfl <;> decide
        · by_cases h4 : k = 21
          · subst h4; rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
          · by_cases h5 : 24 ≤ k
            · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
                  bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
              have hkr : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
              rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            · have hkr : k < 13 ∨ (16 ≤ k ∧ k < 21) ∨ k = 22 ∨ k = 23 := by omega
              rcases hkr with hlt | hrm' | rfl | rfl
              · exact absurd (bv_lsb_eq_of_ext_zero (c := 0xff20e000#32) (s := 0) (n := 13) (by decide) (Nat.zero_le k) (by omega)) (by rw [hmk]; decide)
              · exact absurd (bv_lsb_eq_of_ext_zero (c := 0xff20e000#32) (s := 16) (n := 5) (by decide) hrm'.1 hrm'.2) (by rw [hmk]; decide)
              · exact absurd hmk (by decide)
              · exact absurd hmk (by decide)
    · intro k hk hmk
      have hkr : k < 13 ∨ (16 ≤ k ∧ k < 21) ∨ k = 22 ∨ k = 23 := by
        by_cases hc : k < 13 ∨ (16 ≤ k ∧ k < 21) ∨ k = 22 ∨ k = 23
        · exact hc
        · have hkc : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 21 ∨
                   k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
          rcases hkc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hmk (by decide)
      rcases hkr with hlt | hrm' | rfl | rfl
      · exact bv_lsb_eq_of_ext_zero (c := 0x0520c000#32) (s := 0) (n := 13) (by decide) (Nat.zero_le k) (by omega)
      · exact bv_lsb_eq_of_ext_zero (c := 0x0520c000#32) (s := 16) (n := 5) (by decide) hrm'.1 hrm'.2
      · decide
      · decide
  have hnotadd : (w &&& 0xff3fe000#32) ≠ 0x04000000#32 :=
    sf_ne_mask_of_bit 24 (by decide) (by rw [h24]; decide)
  apply decodeInst_sf_op0 w _ (Or.inl h25); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e284800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e285800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e286800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xfffffc00#32) (target := 0x4e287800#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xbfe0fc00#32) (target := 0x0ee0e000#32) 27 (by decide) (by rw [h27]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xff3ffc10#32) (target := 0x2518e000#32) 29 (by decide) (by rw [h29]; decide)),
    beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit (w := w) (mask := 0xff20ec10#32) (target := 0x25200400#32) 29 (by decide) (by rw [h29]; decide)),
    beq_eq_false_iff_ne.mpr hnotadd,
    hmask, hrm, hsz, hpg, hzn, hzd, beq_self_eq_true, Bool.false_eq_true, Bool.true_and, ↓reduceIte, sveElemSize_rt]

private theorem sf_ne_9_fp {w : BitVec 32} (h : BitVec.extractLsb' 24 8 w = 0x1e#8 ∨ BitVec.extractLsb' 24 8 w = 0x9e#8 ∨ BitVec.extractLsb' 24 8 w = 0x1f#8) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 ∧
    (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 ∧
    (w &&& 0xff3ffc10#32) ≠ 0x2518e000#32 ∧
    (w &&& 0xff20ec10#32) ≠ 0x25200400#32 ∧
    (w &&& 0xff3fe000#32) ≠ 0x04000000#32 ∧
    (w &&& 0xff20e000#32) ≠ 0x0520c000#32 := by
  have hb28 : w.getLsbD 28 = true := by
    rcases h with hh | hh | hh <;> exact (bv_lsb_eq_of_ext hh (show 4 < 8 by omega)).trans (by decide)
  have hb27 : w.getLsbD 27 = true := by
    rcases h with hh | hh | hh <;> exact (bv_lsb_eq_of_ext hh (show 3 < 8 by omega)).trans (by decide)
  refine ⟨sf_ne_mask_of_bit 28 (by decide) (by rw [hb28]; decide),
    sf_ne_mask_of_bit 28 (by decide) (by rw [hb28]; decide),
    sf_ne_mask_of_bit 28 (by decide) (by rw [hb28]; decide),
    sf_ne_mask_of_bit 28 (by decide) (by rw [hb28]; decide),
    sf_ne_mask_of_bit 28 (by decide) (by rw [hb28]; decide),
    sf_ne_mask_of_bit 27 (by decide) (by rw [hb27]; decide),
    sf_ne_mask_of_bit 27 (by decide) (by rw [hb27]; decide),
    sf_ne_mask_of_bit 27 (by decide) (by rw [hb27]; decide),
    sf_ne_mask_of_bit 27 (by decide) (by rw [hb27]; decide)⟩

private theorem sf_ne_sve_of_g24 {w : BitVec 32}
    (h : BitVec.extractLsb' 24 5 w = 0x0e#5 ∨ BitVec.extractLsb' 24 5 w = 0x0f#5) :
    (w &&& 0xff3ffc10#32) ≠ 0x2518e000#32 ∧
    (w &&& 0xff20ec10#32) ≠ 0x25200400#32 ∧
    (w &&& 0xff3fe000#32) ≠ 0x04000000#32 ∧
    (w &&& 0xff20e000#32) ≠ 0x0520c000#32 := by
  have hb25 : w.getLsbD 25 = true := by
    rcases h with hh | hh <;> exact (bv_lsb_eq_of_ext hh (show 1 < 5 by omega)).trans (by decide)
  refine ⟨sf_ne_mask_of_bit 25 (by decide) (by rw [hb25]; decide),
    sf_ne_mask_of_bit 25 (by decide) (by rw [hb25]; decide),
    sf_ne_mask_of_bit 25 (by decide) (by rw [hb25]; decide),
    sf_ne_mask_of_bit 25 (by decide) (by rw [hb25]; decide)⟩

private theorem sf_ne_aes_of_bit {w : BitVec 32} (k : Nat) (_hk : k < 32)
    (hm : (0xfffffc00#32 : BitVec 32).getLsbD k = true)
    (ht : (0x4e284800#32 : BitVec 32).getLsbD k = (0x4e285800#32 : BitVec 32).getLsbD k)
    (ht2 : (0x4e284800#32 : BitVec 32).getLsbD k = (0x4e286800#32 : BitVec 32).getLsbD k)
    (ht3 : (0x4e284800#32 : BitVec 32).getLsbD k = (0x4e287800#32 : BitVec 32).getLsbD k)
    (hb : w.getLsbD k ≠ (0x4e284800#32 : BitVec 32).getLsbD k) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 :=
  ⟨sf_ne_mask_of_bit k hm hb,
   sf_ne_mask_of_bit k hm (by rwa [← ht]),
   sf_ne_mask_of_bit k hm (by rwa [← ht2]),
   sf_ne_mask_of_bit k hm (by rwa [← ht3])⟩

private theorem sf_ne_crypto_of_b21 {w : BitVec 32} (h : w.getLsbD 21 = false) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 ∧
    (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 :=
  let ⟨a1, a2, a3, a4⟩ := sf_ne_aes_of_bit 21 (by omega) (by decide) (by decide) (by decide) (by decide) (by rw [h]; decide)
  ⟨a1, a2, a3, a4, sf_ne_mask_of_bit 21 (by decide) (by rw [h]; decide)⟩

private theorem sf_ne_crypto_of_b15 {w : BitVec 32} (h : w.getLsbD 15 = false) :
    (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 :=
  sf_ne_mask_of_bit 15 (by decide) (by rw [h]; decide)

private theorem sf_ne_crypto_of_b24 {w : BitVec 32} (h : w.getLsbD 24 = true) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 ∧
    (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 :=
  let ⟨a1, a2, a3, a4⟩ := sf_ne_aes_of_bit 24 (by omega) (by decide) (by decide) (by decide) (by decide) (by rw [h]; decide)
  ⟨a1, a2, a3, a4, sf_ne_mask_of_bit 24 (by decide) (by rw [h]; decide)⟩

private theorem sf_decode_fp_1e_enter {w : BitVec 32}
    (htop : BitVec.extractLsb' 24 8 w = 0x1e#8) (hb21 : w.getLsbD 21 = true)
    (p : FpPrec) (hft : BitVec.extractLsb' 22 2 w = p.ftypeBits)
    (i : SimdFpInst)
    (hbody : (let rd := BitVec.extractLsb' 0 5 w
      let rn := BitVec.extractLsb' 5 5 w
      let rm := BitVec.extractLsb' 16 5 w
      let cond := Cond.fromBits (BitVec.extractLsb' 12 4 w)
      let nzcv := BitVec.extractLsb' 0 4 w
      let sf := w.getLsbD 31
      let bits21_16 := BitVec.extractLsb' 16 6 w
      let bits15_10 := BitVec.extractLsb' 10 6 w
      if bits15_10 == 0x08 && BitVec.extractLsb' 0 3 w == 0#3 then
        if w.getLsbD 3 && rm != 0#5 then none
        else some (.fcmp p rn rm (w.getLsbD 3) (w.getLsbD 4))
      else if BitVec.extractLsb' 10 2 w == 1#2 then
        some (.fccmp p rn rm nzcv cond (w.getLsbD 4))
      else if BitVec.extractLsb' 10 2 w == 3#2 then
        some (.fcsel p rd rn rm cond)
      else if bits21_16 == 0x20 && bits15_10 == 0x10 then
        some (.fmovReg p rd rn)
      else if bits21_16 == 0x20 && bits15_10 == 0x30 then
        some (.fabs p rd rn)
      else if bits21_16 == 0x21 && bits15_10 == 0x10 then
        some (.fneg p rd rn)
      else if bits15_10 == 0x0a then some (.fadd p rd rn rm)
      else if bits15_10 == 0x0e then some (.fsub p rd rn rm)
      else if bits15_10 == 0x02 then some (.fmul p rd rn rm)
      else if bits15_10 == 0x06 then some (.fdiv p rd rn rm)
      else if bits15_10 == 0x00 then
        let rmode := BitVec.extractLsb' 19 2 w
        let opc := BitVec.extractLsb' 16 3 w
        match rmode.toNat, opc.toNat with
        | 0, 2 => some (.scvtf sf p rd rn)
        | 0, 3 => some (.ucvtf sf p rd rn)
        | 3, 0 => some (.fcvtzs sf p rd rn)
        | 3, 1 => some (.fcvtzu sf p rd rn)
        | 0, 6 =>
          match sf, p with
          | false, .f32 => some (.fmovGpr .wFromS rd rn)
          | true, .f64 => some (.fmovGpr .xFromD rd rn)
          | false, .f16 => some (.fmovGpr .wFromH rd rn)
          | true, .f16 => some (.fmovGpr .xFromH rd rn)
          | _, _ => none
        | 0, 7 =>
          match sf, p with
          | false, .f32 => some (.fmovGpr .sFromW rd rn)
          | true, .f64 => some (.fmovGpr .dFromX rd rn)
          | false, .f16 => some (.fmovGpr .hFromW rd rn)
          | true, .f16 => some (.fmovGpr .hFromX rd rn)
          | _, _ => none
        | _, _ => none
      else if bits15_10 == 0x22 then some (.fnmul p rd rn rm)
      else if BitVec.extractLsb' 10 3 w == 4#3 && rn == 0#5 then
        some (.fmovImm p rd (BitVec.extractLsb' 13 8 w))
      else none) = some i) :
    decodeInst w = some (.simdFp i) := by
  have ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := sf_ne_9_fp (Or.inl htop)
  have hop0 : BitVec.extractLsb' 25 4 w = 0b1111#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have := bv_lsb_eq_of_ext htop (show k + 1 < 8 by omega)
    rw [BitVec.getLsbD_extractLsb', show decide (k < 4) = true from by simp [hk], Bool.true_and,
        show 25 + k = 24 + (k + 1) by omega, this]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  apply decodeInst_sf_op0 w _ (Or.inr (Or.inr hop0)); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2, beq_eq_false_iff_ne.mpr n3,
    beq_eq_false_iff_ne.mpr n4, beq_eq_false_iff_ne.mpr n5, beq_eq_false_iff_ne.mpr n6,
    beq_eq_false_iff_ne.mpr n7, beq_eq_false_iff_ne.mpr n8, beq_eq_false_iff_ne.mpr n9,
    htop, hb21, hft, fpPrec_rt, Bool.false_eq_true, ↓reduceIte]
  exact hbody

private theorem sf_decode_fp_9e_enter {w : BitVec 32}
    (htop : BitVec.extractLsb' 24 8 w = 0x9e#8) (hb21 : w.getLsbD 21 = true)
    (hb15_10 : BitVec.extractLsb' 10 6 w = 0x00#6) (i : SimdFpInst)
    (hbody : (let rd := BitVec.extractLsb' 0 5 w
      let rn := BitVec.extractLsb' 5 5 w
      let ftype := BitVec.extractLsb' 22 2 w
      let rmode := BitVec.extractLsb' 19 2 w
      let opc := BitVec.extractLsb' 16 3 w
      if ftype == 2#2 && rmode == 1#2 && opc == 6#3 then some (.fmovGpr .xFromD1 rd rn)
      else if ftype == 2#2 && rmode == 1#2 && opc == 7#3 then some (.fmovGpr .d1FromX rd rn)
      else
        match FpPrec.fromFtypeBits ftype, rmode.toNat, opc.toNat with
        | some p, 0, 2 => some (.scvtf true p rd rn)
        | some p, 0, 3 => some (.ucvtf true p rd rn)
        | some p, 3, 0 => some (.fcvtzs true p rd rn)
        | some p, 3, 1 => some (.fcvtzu true p rd rn)
        | some .f64, 0, 6 => some (.fmovGpr .xFromD rd rn)
        | some .f64, 0, 7 => some (.fmovGpr .dFromX rd rn)
        | some .f16, 0, 6 => some (.fmovGpr .xFromH rd rn)
        | some .f16, 0, 7 => some (.fmovGpr .hFromX rd rn)
        | _, _, _ => none) = some i) :
    decodeInst w = some (.simdFp i) := by
  have ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := sf_ne_9_fp (Or.inr (Or.inl htop))
  have hop0 : BitVec.extractLsb' 25 4 w = 0b1111#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have := bv_lsb_eq_of_ext htop (show k + 1 < 8 by omega)
    rw [BitVec.getLsbD_extractLsb', show decide (k < 4) = true from by simp [hk], Bool.true_and,
        show 25 + k = 24 + (k + 1) by omega, this]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  apply decodeInst_sf_op0 w _ (Or.inr (Or.inr hop0)); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2, beq_eq_false_iff_ne.mpr n3,
    beq_eq_false_iff_ne.mpr n4, beq_eq_false_iff_ne.mpr n5, beq_eq_false_iff_ne.mpr n6,
    beq_eq_false_iff_ne.mpr n7, beq_eq_false_iff_ne.mpr n8, beq_eq_false_iff_ne.mpr n9,
    htop, hb21, hb15_10, Bool.false_eq_true, ↓reduceIte]
  exact hbody

private theorem sf_rt_fp_fields (p : FpPrec) (rm : BitVec 5) (b15_10 : BitVec 6) (rn rd : BitVec 5) :
    let w : BitVec 32 := 0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ b15_10 ++ rn ++ rd
    BitVec.extractLsb' 24 8 w = 0x1e#8 ∧
    BitVec.extractLsb' 22 2 w = p.ftypeBits ∧
    w.getLsbD 21 = true ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = b15_10 ∧
    BitVec.extractLsb' 10 2 w = BitVec.extractLsb' 0 2 b15_10 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_rt_fp_unary_fields (p : FpPrec) (b20_15 : BitVec 6) (rn rd : BitVec 5)
    (b21_16 : BitVec 6) (b15_10 : BitVec 6)
    (hb : (b20_15 = 0x00#6 ∧ b21_16 = 0x20#6 ∧ b15_10 = 0x10#6) ∨
          (b20_15 = 0x01#6 ∧ b21_16 = 0x20#6 ∧ b15_10 = 0x30#6) ∨
          (b20_15 = 0x02#6 ∧ b21_16 = 0x21#6 ∧ b15_10 = 0x10#6)) :
    let w : BitVec 32 := 0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ b20_15 ++ 0x10#5 ++ rn ++ rd
    BitVec.extractLsb' 24 8 w = 0x1e#8 ∧
    BitVec.extractLsb' 22 2 w = p.ftypeBits ∧
    w.getLsbD 21 = true ∧
    BitVec.extractLsb' 16 6 w = b21_16 ∧
    BitVec.extractLsb' 10 6 w = b15_10 ∧
    BitVec.extractLsb' 10 2 w = 0#2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 6) = true from by simp [hk], Bool.true_and]
    rcases hb with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
    · have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 6) = true from by simp [hk], Bool.true_and]
    rcases hb with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
    · have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hkr with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
      · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_rt_fp_sys_fields (sf : BitVec 1) (ft : BitVec 2) (rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5) :
    let w : BitVec 32 := sf ++ 0x1e#7 ++ ft ++ 1#1 ++ rmode ++ opc ++ 0#6 ++ rn ++ rd
    BitVec.extractLsb' 24 8 w = (if sf == 1#1 then 0x9e#8 else 0x1e#8) ∧
    w.getLsbD 31 = (sf == 1#1) ∧
    BitVec.extractLsb' 22 2 w = ft ∧
    w.getLsbD 21 = true ∧
    BitVec.extractLsb' 19 2 w = rmode ∧
    BitVec.extractLsb' 16 3 w = opc ∧
    BitVec.extractLsb' 10 6 w = 0#6 ∧
    BitVec.extractLsb' 10 2 w = 0#2 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega)]
    have : sf = 0#1 ∨ sf = 1#1 := by
      have := sf.isLt; rcases (show sf.toNat = 0 ∨ sf.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases this with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]
    have : sf = 0#1 ∨ sf = 1#1 := by
      have := sf.isLt; rcases (show sf.toNat = 0 ∨ sf.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases this with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_ne_mask_of_bit' {w mask target : BitVec 32} (k : Nat)
    (hm : mask.getLsbD k = true) (hb : w.getLsbD k ≠ target.getLsbD k) :
    (w &&& mask == target) = false :=
  beq_eq_false_iff_ne.mpr (sf_ne_mask_of_bit k hm hb)

private theorem sf_op0_of_g24 {w : BitVec 32}
    (h : BitVec.extractLsb' 24 5 w = 0x0e#5 ∨ BitVec.extractLsb' 24 5 w = 0x0f#5) :
    BitVec.extractLsb' 25 4 w = 0b0111#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', show decide (k < 4) = true from by simp [hk], Bool.true_and,
      show 25 + k = 24 + (k + 1) by omega]
  have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases h with hh | hh <;>
  · have hb := bv_lsb_eq_of_ext hh (show k + 1 < 5 by omega)
    rw [hb]
    rcases hkr with rfl | rfl | rfl | rfl <;> decide

private theorem sf_rt_neon_fields (q _u : BitVec 1) (op6 : BitVec 6) (sz : BitVec 2) (b21 : BitVec 1)
    (rm : BitVec 5) (b15_10 : BitVec 6) (rn rd : BitVec 5)
    (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6) :
    let w : BitVec 32 := 0#1 ++ q ++ op6 ++ sz ++ b21 ++ rm ++ b15_10 ++ rn ++ rd
    w.getLsbD 31 = false ∧
    w.getLsbD 30 = (q == 1#1) ∧
    w.getLsbD 29 = (op6 == 0x2e#6) ∧
    BitVec.extractLsb' 24 5 w = 0x0e#5 ∧
    BitVec.extractLsb' 22 2 w = sz ∧
    w.getLsbD 21 = (b21 == 1#1) ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = b15_10 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    have hq : q = 0#1 ∨ q = 1#1 := by
      have := q.isLt; rcases (show q.toNat = 0 ∨ q.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hq with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    have hb : b21 = 0#1 ∨ b21 = 1#1 := by
      have := b21.isLt; rcases (show b21.toNat = 0 ∨ b21.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hb with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_rt_neon_0e_enter {w : BitVec 32}
    (hsf : w.getLsbD 31 = false) (hg : BitVec.extractLsb' 24 5 w = 0x0e#5)
    (nc1 : (w &&& 0xfffffc00#32) ≠ 0x4e284800#32)
    (nc2 : (w &&& 0xfffffc00#32) ≠ 0x4e285800#32)
    (nc3 : (w &&& 0xfffffc00#32) ≠ 0x4e286800#32)
    (nc4 : (w &&& 0xfffffc00#32) ≠ 0x4e287800#32)
    (nc5 : (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32)
    (i : SimdFpInst)
    (hbody : (let rd := BitVec.extractLsb' 0 5 w
      let rn := BitVec.extractLsb' 5 5 w
      let rm := BitVec.extractLsb' 16 5 w
      let q := w.getLsbD 30
      let u := w.getLsbD 29
      let size := BitVec.extractLsb' 22 2 w
      let bits21_16 := BitVec.extractLsb' 16 6 w
      let bits15_10 := BitVec.extractLsb' 10 6 w
      if BitVec.extractLsb' 21 3 w == 0#3 then
        let imm5 := BitVec.extractLsb' 16 5 w
        if !u then
          if bits15_10 == 0x00 then some (.tbl q rd rn rm)
          else if bits15_10 == 0x04 then some (.tbx q rd rn rm)
          else if bits15_10 == 0x06 || bits15_10 == 0x0a || bits15_10 == 0x0e ||
                  bits15_10 == 0x16 || bits15_10 == 0x1a || bits15_10 == 0x1e then
            match VecShape.fromQSize q 0#2 with
            | none => none
            | some sh =>
              match bits15_10.toNat with
              | 0x06 => some (.uzp1 sh rd rn rm)
              | 0x0a => some (.trn1 sh rd rn rm)
              | 0x0e => some (.zip1 sh rd rn rm)
              | 0x16 => some (.uzp2 sh rd rn rm)
              | 0x1a => some (.trn2 sh rd rn rm)
              | 0x1e => some (.zip2 sh rd rn rm)
              | _ => none
          else
            match decodeImm5 imm5 with
            | none => none
            | some (eb, idx) =>
              if bits15_10 == 0x01 then
                match VecShape.fromQSize q (match eb with | 8 => 0#2 | 16 => 1#2 | 32 => 2#2 | _ => 3#2) with
                | some sh => some (.dupElem sh rd rn idx)
                | none => none
              else if bits15_10 == 0x03 then
                if idx != 0 then none
                else
                  match VecShape.fromQSize q (match eb with | 8 => 0#2 | 16 => 1#2 | 32 => 2#2 | _ => 3#2) with
                  | some sh => some (.dupGpr sh rd rn)
                  | none => none
              else if bits15_10 == 0x07 && q then some (.insGpr eb rd rn idx)
              else if bits15_10 == 0x0f then
                if q == (eb == 64) then some (.umov eb rd rn idx) else none
              else if bits15_10 == 0x0b then
                if (if q then eb < 64 else eb < 32) then some (.smov eb q rd rn idx) else none
              else none
        else
          if q && w.getLsbD 10 && !w.getLsbD 15 then
            match decodeImm5 imm5 with
            | some (eb, dstIdx) =>
              match decodeImm4 eb (BitVec.extractLsb' 11 4 w) with
              | some srcIdx => some (.insElem eb rd rn dstIdx srcIdx)
              | none => none
            | none => none
          else if !w.getLsbD 15 && !w.getLsbD 10 then
            let imm4 := BitVec.extractLsb' 11 4 w
            if q || !imm4.getLsbD 3 then some (.ext q rd rn rm imm4) else none
          else none
      else if !u && !w.getLsbD 21 then
        match VecShape.fromQSize q size with
        | none => none
        | some sh =>
          match bits15_10.toNat with
          | 0x06 => some (.uzp1 sh rd rn rm)
          | 0x0a => some (.trn1 sh rd rn rm)
          | 0x0e => some (.zip1 sh rd rn rm)
          | 0x16 => some (.uzp2 sh rd rn rm)
          | 0x1a => some (.trn2 sh rd rn rm)
          | 0x1e => some (.zip2 sh rd rn rm)
          | _ => none
      else if bits21_16 == 0x20 && bits15_10 == 0x16 then
        if !u && size == 0#2 then some (.cntV q rd rn)
        else if u && size == 1#2 then some (.rbitV q rd rn)
        else none
      else if bits21_16 == 0x20 && (bits15_10 == 0x02 || bits15_10 == 0x06) then
        match VecShape.fromQSize q size with
        | none => none
        | some sh =>
          if !u && bits15_10 == 0x06 then
            if sh.elemBits == 8 then some (.rev16 sh rd rn) else none
          else if u && bits15_10 == 0x02 then
            if sh.elemBits <= 16 then some (.rev32 sh rd rn) else none
          else if !u && bits15_10 == 0x02 then
            if sh.elemBits <= 32 then some (.rev64 sh rd rn) else none
          else none
      else if (bits21_16 == 0x31 || bits21_16 == 0x30) && (bits15_10 == 0x2e || bits15_10 == 0x2a) then
        match VecShape.fromQSize q size with
        | none => none
        | some sh =>
          if sh == .d2 || sh == .s2 then none
          else
            match u, bits21_16.toNat, bits15_10.toNat with
            | false, 0x31, 0x2e => some (.addv sh rd rn)
            | true,  0x30, 0x2a => some (.umaxv sh rd rn)
            | true,  0x31, 0x2a => some (.uminv sh rd rn)
            | false, 0x30, 0x2a => some (.smaxv sh rd rn)
            | false, 0x31, 0x2a => some (.sminv sh rd rn)
            | _, _, _ => none
      else if w.getLsbD 21 && bits15_10 == 0x07 then
        match u, size.toNat with
        | false, 0 => some (.andV q rd rn rm)
        | false, 1 => some (.bicV q rd rn rm)
        | false, 2 => some (.orrV q rd rn rm)
        | false, 3 => some (.ornV q rd rn rm)
        | true,  0 => some (.eorV q rd rn rm)
        | true,  1 => some (.bsl q rd rn rm)
        | true,  2 => some (.bit q rd rn rm)
        | true,  3 => some (.bif q rd rn rm)
        | _, _ => none
      else if w.getLsbD 21 then
        match VecShape.fromQSize q size with
        | none => none
        | some sh =>
          match u, bits15_10.toNat with
          | false, 0x21 => some (.addV sh rd rn rm)
          | true,  0x21 => some (.subV sh rd rn rm)
          | false, 0x27 => if sh.elemBits <= 32 then some (.mulV sh rd rn rm) else none
          | false, 0x03 => some (.sqadd sh rd rn rm)
          | true,  0x03 => some (.uqadd sh rd rn rm)
          | false, 0x0b => some (.sqsub sh rd rn rm)
          | true,  0x0b => some (.uqsub sh rd rn rm)
          | true,  0x23 => some (.cmeq sh rd rn rm)
          | true,  0x0d => some (.cmhi sh rd rn rm)
          | true,  0x0f => some (.cmhs sh rd rn rm)
          | false, 0x0d => some (.cmgt sh rd rn rm)
          | false, 0x0f => some (.cmge sh rd rn rm)
          | false, 0x23 => some (.cmtst sh rd rn rm)
          | _, _ => none
      else none) = some i) :
    decodeInst w = some (.simdFp i) := by
  have ⟨ns1, ns2, ns3, ns4⟩ := sf_ne_sve_of_g24 (Or.inl hg)
  have hb28 : w.getLsbD 28 = false := (bv_lsb_eq_of_ext hg (show 4 < 5 by omega)).trans (by decide)
  have hb24 : w.getLsbD 24 = false := (bv_lsb_eq_of_ext hg (show 0 < 5 by omega)).trans (by decide)
  have hnt1 : (BitVec.extractLsb' 24 8 w == 0x1e) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 4 < 8 by omega)
    rw [show 24 + 4 = 28 by omega, hb28] at hbit; exact absurd hbit (by decide))
  have hnt2 : (BitVec.extractLsb' 24 8 w == 0x9e) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 4 < 8 by omega)
    rw [show 24 + 4 = 28 by omega, hb28] at hbit; exact absurd hbit (by decide))
  have hnt3 : (BitVec.extractLsb' 24 8 w == 0x1f) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 0 < 8 by omega)
    rw [show 24 + 0 = 24 by omega, hb24] at hbit; exact absurd hbit (by decide))
  have hg' : (BitVec.extractLsb' 24 5 w == 0x0e) = true := beq_iff_eq.mpr hg
  apply decodeInst_sf_op0 w _ (Or.inr (Or.inl (sf_op0_of_g24 (Or.inl hg)))); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr nc1, beq_eq_false_iff_ne.mpr nc2, beq_eq_false_iff_ne.mpr nc3,
    beq_eq_false_iff_ne.mpr nc4, beq_eq_false_iff_ne.mpr nc5,
    beq_eq_false_iff_ne.mpr ns1, beq_eq_false_iff_ne.mpr ns2, beq_eq_false_iff_ne.mpr ns3,
    beq_eq_false_iff_ne.mpr ns4,
    hnt1, hnt2, hnt3, hg', hsf,
    Bool.not_false, Bool.false_eq_true, Bool.false_and, Bool.true_and, Bool.and_self, ↓reduceIte]
  exact hbody

private theorem sf_rt_neon_0e_b21_0_fields (q : BitVec 1) (op6 : BitVec 6) (rm : BitVec 5)
    (b15_10 : BitVec 6) (rn rd : BitVec 5) (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6) :
    let w : BitVec 32 := 0#1 ++ q ++ op6 ++ 0#3 ++ rm ++ b15_10 ++ rn ++ rd
    w.getLsbD 31 = false ∧
    w.getLsbD 30 = (q == 1#1) ∧
    w.getLsbD 29 = (op6 == 0x2e#6) ∧
    BitVec.extractLsb' 24 5 w = 0x0e#5 ∧
    BitVec.extractLsb' 21 3 w = 0#3 ∧
    BitVec.extractLsb' 22 2 w = 0#2 ∧
    w.getLsbD 21 = false ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    BitVec.extractLsb' 10 6 w = b15_10 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_right _ _ (by omega)]
    have hq : q = 0#1 ∨ q = 1#1 := by
      have := q.isLt; rcases (show q.toNat = 0 ∨ q.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hq with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_rt_neon_0e_unary_fields (q : BitVec 1) (op6 : BitVec 6) (sz : BitVec 2)
    (b21_16 : BitVec 6) (b15_10 : BitVec 6) (rn rd : BitVec 5)
    (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6) :
    let w : BitVec 32 := 0#1 ++ q ++ op6 ++ sz ++ b21_16 ++ b15_10 ++ rn ++ rd
    w.getLsbD 31 = false ∧
    w.getLsbD 30 = (q == 1#1) ∧
    w.getLsbD 29 = (op6 == 0x2e#6) ∧
    BitVec.extractLsb' 24 5 w = 0x0e#5 ∧
    BitVec.extractLsb' 22 2 w = sz ∧
    BitVec.extractLsb' 16 6 w = b21_16 ∧
    w.getLsbD 21 = b21_16.getLsbD 5 ∧
    BitVec.extractLsb' 10 6 w = b15_10 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_right _ _ (by omega)]
    have hq : q = 0#1 ∨ q = 1#1 := by
      have := q.isLt; rcases (show q.toNat = 0 ∨ q.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hq with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_right _ _ (by omega)]
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_rt_neon_ext_fields (q : BitVec 1) (op6 : BitVec 6) (rm : BitVec 5)
    (imm4 : BitVec 4) (b10 : BitVec 1) (rn rd : BitVec 5) (hop : op6 = 0x2e#6) :
    let w : BitVec 32 := 0#1 ++ q ++ op6 ++ 0#3 ++ rm ++ 0#1 ++ imm4 ++ b10 ++ rn ++ rd
    w.getLsbD 31 = false ∧
    w.getLsbD 30 = (q == 1#1) ∧
    w.getLsbD 29 = true ∧
    BitVec.extractLsb' 24 5 w = 0x0e#5 ∧
    BitVec.extractLsb' 21 3 w = 0#3 ∧
    w.getLsbD 21 = false ∧
    BitVec.extractLsb' 16 5 w = rm ∧
    w.getLsbD 15 = false ∧
    BitVec.extractLsb' 11 4 w = imm4 ∧
    w.getLsbD 10 = (b10 == 1#1) ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    have hq : q = 0#1 ∨ q = 1#1 := by
      have := q.isLt; rcases (show q.toNat = 0 ∨ q.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hq with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    subst hop; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    subst hop; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    have hb : b10 = 0#1 ∨ b10 = 1#1 := by
      have := b10.isLt; rcases (show b10.toNat = 0 ∨ b10.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hb with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_rt_shift_fields (q : BitVec 1) (op7 : BitVec 7) (immhb : BitVec 7)
    (b15_10 : BitVec 6) (rn rd : BitVec 5) (hop : op7 = 0x1e#7 ∨ op7 = 0x5e#7) :
    let w : BitVec 32 := 0#1 ++ q ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd
    w.getLsbD 31 = false ∧
    w.getLsbD 30 = (q == 1#1) ∧
    w.getLsbD 29 = (op7 == 0x5e#7) ∧
    BitVec.extractLsb' 24 5 w = 0x0f#5 ∧
    w.getLsbD 23 = false ∧
    BitVec.extractLsb' 16 7 w = immhb ∧
    BitVec.extractLsb' 10 6 w = b15_10 ∧
    BitVec.extractLsb' 5 5 w = rn ∧
    BitVec.extractLsb' 0 5 w = rd := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    have hq : q = 0#1 ∨ q = 1#1 := by
      have := q.isLt; rcases (show q.toNat = 0 ∨ q.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hq with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]
    rcases hop with rfl | rfl <;> decide
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  · rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _

private theorem sf_ne_crypto_of_b15_10 {w : BitVec 32} {b15_10 : BitVec 6}
    (hb : BitVec.extractLsb' 10 6 w = b15_10)
    (h14 : b15_10.getLsbD 4 = false) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 ∧
    (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 := by
  have hb14 : w.getLsbD 14 = false := (bv_lsb_eq_of_ext hb (show 4 < 6 by omega)).trans h14
  obtain ⟨a1, a2, a3, a4⟩ := sf_ne_aes_of_bit 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by rw [hb14]; decide)
  exact ⟨a1, a2, a3, a4, sf_ne_mask_of_bit 14 (by decide) (by rw [hb14]; decide)⟩

private theorem sf_ne_crypto_of_b15_10_hi {w : BitVec 32} {b15_10 : BitVec 6}
    (hb : BitVec.extractLsb' 10 6 w = b15_10)
    (h14 : b15_10.getLsbD 4 = false)
    (h15 : b15_10.getLsbD 5 = true) :
    (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧
    (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 ∧
    (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 := by
  have hb14 : w.getLsbD 14 = false := (bv_lsb_eq_of_ext hb (show 4 < 6 by omega)).trans h14
  have hb15 : w.getLsbD 15 = true := (bv_lsb_eq_of_ext hb (show 5 < 6 by omega)).trans h15
  obtain ⟨a1, a2, a3, a4⟩ := sf_ne_aes_of_bit 15 (by omega) (by decide) (by decide) (by decide) (by decide) (by rw [hb15]; decide)
  exact ⟨a1, a2, a3, a4, sf_ne_mask_of_bit 14 (by decide) (by rw [hb14]; decide)⟩

private theorem sf_b21_16_eq_of_parts {w : BitVec 32} {b21 : BitVec 1} {rm : BitVec 5}
    (h21 : w.getLsbD 21 = (b21 == 1#1)) (hrm : BitVec.extractLsb' 16 5 w = rm) :
    BitVec.extractLsb' 16 6 w = b21 ++ rm := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', show decide (k < 6) = true from by simp [hk], Bool.true_and]
  by_cases h5 : k < 5
  · rw [bv_lsb_append_right _ _ h5]; exact bv_lsb_eq_of_ext hrm h5
  · have hk5 : k = 5 := by omega
    subst hk5
    rw [bv_lsb_append_left _ _ (by omega), show 16 + 5 = 21 by omega, h21]
    have hb : b21 = 0#1 ∨ b21 = 1#1 := by
      have := b21.isLt
      rcases (show b21.toNat = 0 ∨ b21.toNat = 1 by omega) with h0 | h0
      · left; exact BitVec.eq_of_toNat_eq h0
      · right; exact BitVec.eq_of_toNat_eq h0
    rcases hb with rfl | rfl <;> decide

private theorem sf_rt_uzp_trn_zip (isQ : Bool) (sh : VecShape) (op : BitVec 6) (rd rn rm : BitVec 5)
    (i : SimdFpInst) (hsh : sh.isQ = isQ)
    (hop : op = 0x06#6 ∨ op = 0x0a#6 ∨ op = 0x0e#6 ∨ op = 0x16#6 ∨ op = 0x1a#6 ∨ op = 0x1e#6)
    (hi : (match op.toNat with
      | 0x06 => some (.uzp1 sh rd rn rm)
      | 0x0a => some (.trn1 sh rd rn rm)
      | 0x0e => some (.zip1 sh rd rn rm)
      | 0x16 => some (.uzp2 sh rd rn rm)
      | 0x1a => some (.trn2 sh rd rn rm)
      | 0x1e => some (.zip2 sh rd rn rm)
      | _ => none) = some i) :
    decodeInst (0#1 ++ encBit isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ op ++ rn ++ rd) =
    some (.simdFp i) := by
  subst hsh
  obtain ⟨hsf, hq, hu, hg, hsz, hb21, hrm, hb15, hrn, hrd⟩ :=
    sf_rt_neon_fields (encBit sh.isQ) 0#1 0x0e#6 sh.sizeCode 0#1 rm op rn rd (Or.inl rfl)
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b21 hb21
  have h21_3 : BitVec.extractLsb' 21 3 (0#1 ++ encBit sh.isQ ++ 0x0e#6 ++ sh.sizeCode ++ 0#1 ++ rm ++ op ++ rn ++ rd) = sh.sizeCode ++ 0#1 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', show decide (k < 3) = true from by simp [hk], Bool.true_and]
    by_cases h0 : k = 0
    · subst h0; rw [bv_lsb_append_right _ _ (show 0 < 1 by omega)]; exact hb21
    · rw [bv_lsb_append_left _ _ (show 1 ≤ k by omega)]
      have hszb := bv_lsb_eq_of_ext hsz (show k - 1 < 2 by omega)
      rw [show 22 + (k - 1) = 21 + k by omega] at hszb
      exact hszb
  have hq' : (encBit sh.isQ == 1#1) = sh.isQ := by cases sh.isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, hsz, hb21, hrm, hb15, hrn, hrd, h21_3,
    show (0x0e#6 == 0x2e#6) = false from by decide,
    show (0#1 == 1#1) = false from by decide,
    Bool.not_false, Bool.and_true, ↓reduceIte]
  by_cases hs0 : sh.sizeCode = 0#2
  · rw [hs0]
    simp only [← hs0, vecShape_rt]
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hi
      | (simp only [show (0x06#6 == 0x00) = false from by decide,
          show (0x06#6 == 0x04) = false from by decide,
          show (0x0a#6 == 0x00) = false from by decide,
          show (0x0a#6 == 0x04) = false from by decide,
          show (0x0e#6 == 0x00) = false from by decide,
          show (0x0e#6 == 0x04) = false from by decide,
          show (0x16#6 == 0x00) = false from by decide,
          show (0x16#6 == 0x04) = false from by decide,
          show (0x1a#6 == 0x00) = false from by decide,
          show (0x1a#6 == 0x04) = false from by decide,
          show (0x1e#6 == 0x00) = false from by decide,
          show (0x1e#6 == 0x04) = false from by decide,
          Bool.false_eq_true, ↓reduceIte]
         simpa using hi)
  · have hne0 : (sh.sizeCode ++ 0#1 == 0#3) = false := by
      apply beq_eq_false_iff_ne.mpr; intro heq
      apply hs0; apply BitVec.eq_of_getLsbD_eq; intro k hk
      have hb0 : (sh.sizeCode ++ 0#1).getLsbD (k + 1) = (0#3 : BitVec 3).getLsbD (k + 1) :=
        congrArg (fun v => v.getLsbD (k + 1)) heq
      rw [bv_lsb_append_left _ _ (show 1 ≤ k + 1 by omega), show k + 1 - 1 = k by omega] at hb0
      exact hb0.trans (by
        have hkr : k = 0 ∨ k = 1 := by omega
        rcases hkr with rfl | rfl <;> decide)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, vecShape_rt]
    exact hi

private theorem sf_rt_bin_arith (op6 : BitVec 6) (sh : VecShape) (b15_10 : BitVec 6)
    (rd rn rm : BitVec 5) (i : SimdFpInst)
    (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6)
    (h14 : b15_10.getLsbD 4 = false)
    (hi : (match (op6 == 0x2e#6), b15_10.toNat with
      | false, 0x21 => some (.addV sh rd rn rm)
      | true,  0x21 => some (.subV sh rd rn rm)
      | false, 0x27 => if sh.elemBits <= 32 then some (.mulV sh rd rn rm) else none
      | false, 0x03 => some (.sqadd sh rd rn rm)
      | true,  0x03 => some (.uqadd sh rd rn rm)
      | false, 0x0b => some (.sqsub sh rd rn rm)
      | true,  0x0b => some (.uqsub sh rd rn rm)
      | true,  0x23 => some (.cmeq sh rd rn rm)
      | true,  0x0d => some (.cmhi sh rd rn rm)
      | true,  0x0f => some (.cmhs sh rd rn rm)
      | false, 0x0d => some (.cmgt sh rd rn rm)
      | false, 0x0f => some (.cmge sh rd rn rm)
      | false, 0x23 => some (.cmtst sh rd rn rm)
      | _, _ => none) = some i) :
    decodeInst (0#1 ++ encBit sh.isQ ++ op6 ++ sh.sizeCode ++ 1#1 ++ rm ++ b15_10 ++ rn ++ rd) =
    some (.simdFp i) := by
  obtain ⟨hsf, hq, hu, hg, hsz, hb21, hrm, hb15, hrn, hrd⟩ :=
    sf_rt_neon_fields (encBit sh.isQ) 0#1 op6 sh.sizeCode 1#1 rm b15_10 rn rd hop
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b15_10 hb15 h14
  have h21_3 : BitVec.extractLsb' 21 3 (0#1 ++ encBit sh.isQ ++ op6 ++ sh.sizeCode ++ 1#1 ++ rm ++ b15_10 ++ rn ++ rd) ≠ 0#3 := by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 0 < 3 by omega)
    rw [show 21 + 0 = 21 by omega, hb21] at hbit; exact absurd hbit (by decide)
  have h21_16 := sf_b21_16_eq_of_parts hb21 hrm
  have hne16 : b15_10 ≠ 0x16#6 := by intro heq; rw [heq] at h14; cases h14
  have hne02 : b15_10 ≠ 0x02#6 := by intro heq; subst heq; cases hop with | inl h0 => subst h0; simp at hi | inr h0 => subst h0; simp at hi
  have hne06 : b15_10 ≠ 0x06#6 := by intro heq; subst heq; cases hop with | inl h0 => subst h0; simp at hi | inr h0 => subst h0; simp at hi
  have hne07 : b15_10 ≠ 0x07#6 := by intro heq; subst heq; cases hop with | inl h0 => subst h0; simp at hi | inr h0 => subst h0; simp at hi
  have hne2e : b15_10 ≠ 0x2e#6 := by intro heq; subst heq; cases hop with | inl h0 => subst h0; simp at hi | inr h0 => subst h0; simp at hi
  have hne2a : b15_10 ≠ 0x2a#6 := by intro heq; subst heq; cases hop with | inl h0 => subst h0; simp at hi | inr h0 => subst h0; simp at hi
  have hq' : (encBit sh.isQ == 1#1) = sh.isQ := by cases sh.isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  have hb15_ne16 : (b15_10 == 0x16) = false := beq_eq_false_iff_ne.mpr hne16
  have hb15_ne02 : (b15_10 == 0x02) = false := beq_eq_false_iff_ne.mpr hne02
  have hb15_ne06 : (b15_10 == 0x06) = false := beq_eq_false_iff_ne.mpr hne06
  have hb15_ne07 : (b15_10 == 0x07) = false := beq_eq_false_iff_ne.mpr hne07
  have hb15_ne2e : (b15_10 == 0x2e) = false := beq_eq_false_iff_ne.mpr hne2e
  have hb15_ne2a : (b15_10 == 0x2a) = false := beq_eq_false_iff_ne.mpr hne2a
  simp only [hq, hq', hu, hsz, hb21, hrm, hb15, hrn, hrd, h21_16,
    beq_eq_false_iff_ne.mpr h21_3, hb15_ne16, hb15_ne02, hb15_ne06, hb15_ne07, hb15_ne2e, hb15_ne2a,
    show (1#1 == 1#1) = true from by decide,
    Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte, vecShape_rt]
  exact hi

private theorem sf_rt_logic (op6 : BitVec 6) (isQ : Bool) (sz : BitVec 2) (rd rn rm : BitVec 5)
    (i : SimdFpInst) (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6)
    (hi : (match (op6 == 0x2e#6), sz.toNat with
      | false, 0 => some (.andV isQ rd rn rm)
      | false, 1 => some (.bicV isQ rd rn rm)
      | false, 2 => some (.orrV isQ rd rn rm)
      | false, 3 => some (.ornV isQ rd rn rm)
      | true,  0 => some (.eorV isQ rd rn rm)
      | true,  1 => some (.bsl isQ rd rn rm)
      | true,  2 => some (.bit isQ rd rn rm)
      | true,  3 => some (.bif isQ rd rn rm)
      | _, _ => none) = some i) :
    decodeInst (0#1 ++ encBit isQ ++ op6 ++ sz ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd) =
    some (.simdFp i) := by
  obtain ⟨hsf, hq, hu, hg, hsz, hb21, hrm, hb15, hrn, hrd⟩ :=
    sf_rt_neon_fields (encBit isQ) 0#1 op6 sz 1#1 rm 0x07#6 rn rd hop
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b15_10 hb15 (by decide)
  have h21_3 : BitVec.extractLsb' 21 3 (0#1 ++ encBit isQ ++ op6 ++ sz ++ 1#1 ++ rm ++ 0x07#6 ++ rn ++ rd) ≠ 0#3 := by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 0 < 3 by omega)
    rw [show 21 + 0 = 21 by omega, hb21] at hbit; exact absurd hbit (by decide)
  have h21_16 := sf_b21_16_eq_of_parts hb21 hrm
  have hq' : (encBit isQ == 1#1) = isQ := by cases isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, hsz, hb21, hrm, hb15, hrn, hrd, h21_16,
    beq_eq_false_iff_ne.mpr h21_3,
    show (0x07#6 == 0x16) = false from by decide,
    show (0x07#6 == 0x02) = false from by decide,
    show (0x07#6 == 0x06) = false from by decide,
    show (0x07#6 == 0x2e) = false from by decide,
    show (0x07#6 == 0x2a) = false from by decide,
    show (0x07#6 == 0x07) = true from by decide,
    show (1#1 == 1#1) = true from by decide,
    Bool.not_true, Bool.and_false, Bool.and_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  exact hi

private theorem sf_rt_shift (op7 : BitVec 7) (sh : VecShape) (isRight : Bool)
    (b15_10 : BitVec 6) (rd rn : BitVec 5) (shift : Nat) (i : SimdFpInst)
    (hop : op7 = 0x1e#7 ∨ op7 = 0x5e#7)
    (hs : (encodeShiftImm sh isRight shift).isSome = true)
    (hi : (match (op7 == 0x5e#7), b15_10.toNat with
      | false, 0x15 => if !isRight then some (.shlV sh rd rn shift) else none
      | true,  0x01 => if isRight then some (.ushrV sh rd rn shift) else none
      | false, 0x01 => if isRight then some (.sshrV sh rd rn shift) else none
      | _, _ => none) = some i) :
    ∀ immhb, encodeShiftImm sh isRight shift = some immhb →
      decodeInst (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd) = some (.simdFp i) := by
  intro immhb henc
  obtain ⟨hsf, hq, hu, hg, hb23, himm, hb15, hrn, hrd⟩ :=
    sf_rt_shift_fields (encBit sh.isQ) op7 immhb b15_10 rn rd hop
  have hb24 : (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd).getLsbD 24 = true :=
    (bv_lsb_eq_of_ext hg (show 0 < 5 by omega)).trans (by decide)
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b24 hb24
  have ⟨ns1, ns2, ns3, ns4⟩ := sf_ne_sve_of_g24 (Or.inr hg)
  have hb28 : (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd).getLsbD 28 = false :=
    (bv_lsb_eq_of_ext hg (show 4 < 5 by omega)).trans (by decide)
  have hdec := encodeShiftImm_decodeShiftImm sh isRight shift immhb henc
  have hq' : (encBit sh.isQ == 1#1) = sh.isQ := by cases sh.isQ <;> decide
  have hnt1 : (BitVec.extractLsb' 24 8 (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd) == 0x1e) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 4 < 8 by omega)
    rw [show 24 + 4 = 28 by omega, hb28] at hbit; exact absurd hbit (by decide))
  have hnt2 : (BitVec.extractLsb' 24 8 (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd) == 0x9e) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 4 < 8 by omega)
    rw [show 24 + 4 = 28 by omega, hb28] at hbit; exact absurd hbit (by decide))
  have hnt3 : (BitVec.extractLsb' 24 8 (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd) == 0x1f) = false := beq_eq_false_iff_ne.mpr (by
    intro heq
    have hbit : (BitVec.extractLsb' 24 8 (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd)).getLsbD 4 = (0x1f#8 : BitVec 8).getLsbD 4 :=
      congrArg (fun v => v.getLsbD 4) heq
    rw [BitVec.getLsbD_extractLsb', show decide (4 < 8) = true from by decide, Bool.true_and,
        show 24 + 4 = 28 by omega, hb28] at hbit
    exact absurd hbit (by decide))
  have hg_ne : (BitVec.extractLsb' 24 5 (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd) == 0x0e) = false := by
    rw [hg]; decide
  have hg_eq : (BitVec.extractLsb' 24 5 (0#1 ++ encBit sh.isQ ++ op7 ++ immhb ++ b15_10 ++ rn ++ rd) == 0x0f) = true := by
    rw [hg]; decide
  apply decodeInst_sf_op0 _ _ (Or.inr (Or.inl (sf_op0_of_g24 (Or.inr hg)))); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr nc1, beq_eq_false_iff_ne.mpr nc2, beq_eq_false_iff_ne.mpr nc3,
    beq_eq_false_iff_ne.mpr nc4, beq_eq_false_iff_ne.mpr nc5,
    beq_eq_false_iff_ne.mpr ns1, beq_eq_false_iff_ne.mpr ns2, beq_eq_false_iff_ne.mpr ns3,
    beq_eq_false_iff_ne.mpr ns4,
    hnt1, hnt2, hnt3, hg_ne, hg_eq, hsf, hq, hq', hu, hb23, himm, hb15, hrn, hrd,
    Bool.not_false, Bool.false_eq_true, Bool.false_and, Bool.true_and, Bool.and_self, ↓reduceIte]
  rcases hop with rfl | rfl <;> cases isRight <;>
    (simp only [show (0x1e#7 == 0x5e#7) = false from by decide,
      show (0x5e#7 == 0x5e#7) = true from by decide,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hi ⊢
     simp only [hdec]
     by_cases h1 : b15_10.toNat = 0x15
     · simp only [h1] at hi ⊢; first | exact hi | cases hi
     · by_cases h2 : b15_10.toNat = 0x01
       · simp only [h2] at hi ⊢; first | exact hi | cases hi
       · cases hb15n : b15_10.toNat <;> simp_all)

private theorem sf_rt_tbl_tbx (isQ : Bool) (op : BitVec 6) (rd rn rm : BitVec 5)
    (i : SimdFpInst) (hop : op = 0x00#6 ∨ op = 0x04#6)
    (hi : (if op == 0x00#6 then some (.tbl isQ rd rn rm) else some (.tbx isQ rd rn rm)) = some i) :
    decodeInst (0#1 ++ encBit isQ ++ 0x0e#6 ++ 0#3 ++ rm ++ op ++ rn ++ rd) = some (.simdFp i) := by
  obtain ⟨hsf, hq, hu, hg, h21_3, _, hb21, hrm, hb15, hrn, hrd⟩ :=
    sf_rt_neon_0e_b21_0_fields (encBit isQ) 0x0e#6 rm op rn rd (Or.inl rfl)
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b21 hb21
  have hq' : (encBit isQ == 1#1) = isQ := by cases isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, h21_3, hrm, hb15, hrn, hrd,
    show (0x0e#6 == 0x2e#6) = false from by decide,
    beq_self_eq_true, Bool.not_false, ↓reduceIte]
  rcases hop with rfl | rfl
  · simp_all
  · simp_all

private theorem sf_rt_cnt_rbit (isQ : Bool) (op6 : BitVec 6) (sz : BitVec 2) (rd rn : BitVec 5)
    (i : SimdFpInst)
    (hi : (if op6 == 0x0e#6 ∧ sz == 0#2 then some (.cntV isQ rd rn)
           else if op6 == 0x2e#6 ∧ sz == 1#2 then some (.rbitV isQ rd rn) else none) = some i)
    (hop : (op6 = 0x0e#6 ∧ sz = 0#2) ∨ (op6 = 0x2e#6 ∧ sz = 1#2)) :
    decodeInst (0#1 ++ encBit isQ ++ op6 ++ sz ++ 0x20#6 ++ 0x16#6 ++ rn ++ rd) = some (.simdFp i) := by
  have hop' : op6 = 0x0e#6 ∨ op6 = 0x2e#6 := by
    rcases hop with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  let w : BitVec 32 := 0#1 ++ encBit isQ ++ op6 ++ sz ++ 0x20#6 ++ 0x16#6 ++ rn ++ rd
  obtain ⟨hsf, hq, hu, hg, hsz, h21_16, hb21, hb15, hrn, hrd⟩ :=
    sf_rt_neon_0e_unary_fields (encBit isQ) op6 sz 0x20#6 0x16#6 rn rd hop'
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ :
      (w &&& 0xfffffc00#32) ≠ 0x4e284800#32 ∧ (w &&& 0xfffffc00#32) ≠ 0x4e285800#32 ∧
      (w &&& 0xfffffc00#32) ≠ 0x4e286800#32 ∧ (w &&& 0xfffffc00#32) ≠ 0x4e287800#32 ∧
      (w &&& 0xbfe0fc00#32) ≠ 0x0ee0e000#32 := by
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hb19 : w.getLsbD 19 = false := by
        rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
            bv_lsb_append_right _ _ (by omega)]; decide
      obtain ⟨a1, a2, a3, a4⟩ := sf_ne_aes_of_bit 19 (by omega) (by decide) (by decide) (by decide) (by decide) (by rw [hb19]; decide)
      exact ⟨a1, a2, a3, a4, sf_ne_crypto_of_b15 ((bv_lsb_eq_of_ext hb15 (show 5 < 6 by omega)).trans (by decide))⟩
    · have hb29 : w.getLsbD 29 = true := by rw [hu]; decide
      obtain ⟨a1, a2, a3, a4⟩ := sf_ne_aes_of_bit 29 (by omega) (by decide) (by decide) (by decide) (by decide) (by rw [hb29]; decide)
      exact ⟨a1, a2, a3, a4, sf_ne_crypto_of_b15 ((bv_lsb_eq_of_ext hb15 (show 5 < 6 by omega)).trans (by decide))⟩
  have h21_3 : BitVec.extractLsb' 21 3 (0#1 ++ encBit isQ ++ op6 ++ sz ++ 0x20#6 ++ 0x16#6 ++ rn ++ rd) ≠ 0#3 := by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 0 < 3 by omega)
    rw [show 21 + 0 = 21 by omega, hb21] at hbit; exact absurd hbit (by decide)
  have hq' : (encBit isQ == 1#1) = isQ := by cases isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, hsz, h21_16, hb21, hb15, hrn, hrd,
    beq_eq_false_iff_ne.mpr h21_3,
    Bool.false_eq_true, ↓reduceIte]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

private theorem sf_rt_rev (op6 : BitVec 6) (sh : VecShape) (b15_10 : BitVec 6) (rd rn : BitVec 5)
    (i : SimdFpInst) (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6)
    (hb : b15_10 = 0x02#6 ∨ b15_10 = 0x06#6)
    (hi : (if op6 == 0x0e#6 && b15_10 == 0x06#6 then
             if sh.elemBits == 8 then some (.rev16 sh rd rn) else none
           else if op6 == 0x2e#6 && b15_10 == 0x02#6 then
             if sh.elemBits <= 16 then some (.rev32 sh rd rn) else none
           else if op6 == 0x0e#6 && b15_10 == 0x02#6 then
             if sh.elemBits <= 32 then some (.rev64 sh rd rn) else none
           else none) = some i) :
    decodeInst (0#1 ++ encBit sh.isQ ++ op6 ++ sh.sizeCode ++ 0x20#6 ++ b15_10 ++ rn ++ rd) = some (.simdFp i) := by
  obtain ⟨hsf, hq, hu, hg, hsz, h21_16, hb21, hb15, hrn, hrd⟩ :=
    sf_rt_neon_0e_unary_fields (encBit sh.isQ) op6 sh.sizeCode 0x20#6 b15_10 rn rd hop
  have h14 : b15_10.getLsbD 4 = false := by
    rcases hb with rfl | rfl <;> decide
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b15_10 hb15 h14
  have h21_3 : BitVec.extractLsb' 21 3 (0#1 ++ encBit sh.isQ ++ op6 ++ sh.sizeCode ++ 0x20#6 ++ b15_10 ++ rn ++ rd) ≠ 0#3 := by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 0 < 3 by omega)
    rw [show 21 + 0 = 21 by omega, hb21] at hbit; exact absurd hbit (by decide)
  have hq' : (encBit sh.isQ == 1#1) = sh.isQ := by cases sh.isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, hsz, h21_16, hb21, hb15, hrn, hrd,
    beq_eq_false_iff_ne.mpr h21_3,
    Bool.false_eq_true, ↓reduceIte, vecShape_rt]
  rcases hop with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all

private theorem sf_rt_across (op6 : BitVec 6) (sh : VecShape) (b21_16 b15_10 : BitVec 6)
    (rd rn : BitVec 5) (i : SimdFpInst)
    (hop : op6 = 0x0e#6 ∨ op6 = 0x2e#6)
    (h21 : b21_16 = 0x30#6 ∨ b21_16 = 0x31#6)
    (h15 : b15_10 = 0x2a#6 ∨ b15_10 = 0x2e#6)
    (hsh : sh != .d2 && sh != .s2)
    (hi : (match (op6 == 0x2e#6), b21_16.toNat, b15_10.toNat with
      | false, 0x31, 0x2e => some (.addv sh rd rn)
      | true,  0x30, 0x2a => some (.umaxv sh rd rn)
      | true,  0x31, 0x2a => some (.uminv sh rd rn)
      | false, 0x30, 0x2a => some (.smaxv sh rd rn)
      | false, 0x31, 0x2a => some (.sminv sh rd rn)
      | _, _, _ => none) = some i) :
    decodeInst (0#1 ++ encBit sh.isQ ++ op6 ++ sh.sizeCode ++ b21_16 ++ b15_10 ++ rn ++ rd) = some (.simdFp i) := by
  obtain ⟨hsf, hq, hu, hg, hsz, h21_16, hb21, hb15, hrn, hrd⟩ :=
    sf_rt_neon_0e_unary_fields (encBit sh.isQ) op6 sh.sizeCode b21_16 b15_10 rn rd hop
  have ⟨hd14, hd15⟩ : b15_10.getLsbD 4 = false ∧ b15_10.getLsbD 5 = true := by
    rcases h15 with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b15_10_hi hb15 hd14 hd15
  have h21_3 : BitVec.extractLsb' 21 3 (0#1 ++ encBit sh.isQ ++ op6 ++ sh.sizeCode ++ b21_16 ++ b15_10 ++ rn ++ rd) ≠ 0#3 := by
    intro heq
    have hbit := bv_lsb_eq_of_ext heq (show 0 < 3 by omega)
    rw [show 21 + 0 = 21 by omega, hb21] at hbit
    rcases h21 with rfl | rfl <;> exact absurd hbit (by decide)
  have hq' : (encBit sh.isQ == 1#1) = sh.isQ := by cases sh.isQ <;> decide
  have hshf : (sh == .d2 || sh == .s2) = false := by cases sh <;> simp_all
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, hsz, h21_16, hb21, hb15, hrn, hrd, hshf,
    beq_eq_false_iff_ne.mpr h21_3,
    Bool.false_eq_true, ↓reduceIte, vecShape_rt]
  rcases hop with rfl | rfl <;> rcases h21 with rfl | rfl <;> rcases h15 with rfl | rfl <;> simp_all

private theorem sf_rt_imm5_op (isQ : Bool) (imm5 : BitVec 5) (b15_10 : BitVec 6) (rn rd : BitVec 5)
    (eb idx : Nat)
    (hb : b15_10 = 0x01#6 ∨ b15_10 = 0x03#6 ∨ b15_10 = 0x07#6 ∨ b15_10 = 0x0b#6 ∨ b15_10 = 0x0f#6)
    (i : SimdFpInst)
    (hi : (if b15_10 == 0x01#6 then
             match VecShape.fromQSize isQ (match eb with | 8 => 0#2 | 16 => 1#2 | 32 => 2#2 | _ => 3#2) with
             | some sh => some (.dupElem sh rd rn idx)
             | none => none
           else if b15_10 == 0x03#6 then
             if idx != 0 then none
             else
               match VecShape.fromQSize isQ (match eb with | 8 => 0#2 | 16 => 1#2 | 32 => 2#2 | _ => 3#2) with
               | some sh => some (.dupGpr sh rd rn)
               | none => none
           else if b15_10 == 0x07#6 && isQ then some (.insGpr eb rd rn idx)
           else if b15_10 == 0x0f#6 then
             if isQ == (eb == 64) then some (.umov eb rd rn idx) else none
           else if b15_10 == 0x0b#6 then
             if (if isQ then eb < 64 else eb < 32) then some (.smov eb isQ rd rn idx) else none
           else none) = some i)
    (hdec : decodeImm5 imm5 = some (eb, idx)) :
    decodeInst (0#1 ++ encBit isQ ++ 0x0e#6 ++ 0#3 ++ imm5 ++ b15_10 ++ rn ++ rd) = some (.simdFp i) := by
  obtain ⟨hsf, hq, hu, hg, h21_3, _, hb21, hrm, hb15, hrn, hrd⟩ :=
    sf_rt_neon_0e_b21_0_fields (encBit isQ) 0x0e#6 imm5 b15_10 rn rd (Or.inl rfl)
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b21 hb21
  have hq' : (encBit isQ == 1#1) = isQ := by cases isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, h21_3, hrm, hb15, hrn, hrd,
    show (0x0e#6 == 0x2e#6) = false from by decide,
    beq_self_eq_true, Bool.not_false, ↓reduceIte]
  rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [show (0x01#6 == 0x00) = false from by decide,
      show (0x01#6 == 0x04) = false from by decide,
      show (0x01#6 == 0x06) = false from by decide,
      show (0x01#6 == 0x0a) = false from by decide,
      show (0x01#6 == 0x0e) = false from by decide,
      show (0x01#6 == 0x16) = false from by decide,
      show (0x01#6 == 0x1a) = false from by decide,
      show (0x01#6 == 0x1e) = false from by decide,
      show (0x03#6 == 0x00) = false from by decide,
      show (0x03#6 == 0x04) = false from by decide,
      show (0x03#6 == 0x06) = false from by decide,
      show (0x03#6 == 0x0a) = false from by decide,
      show (0x03#6 == 0x0e) = false from by decide,
      show (0x03#6 == 0x16) = false from by decide,
      show (0x03#6 == 0x1a) = false from by decide,
      show (0x03#6 == 0x1e) = false from by decide,
      show (0x07#6 == 0x00) = false from by decide,
      show (0x07#6 == 0x04) = false from by decide,
      show (0x07#6 == 0x06) = false from by decide,
      show (0x07#6 == 0x0a) = false from by decide,
      show (0x07#6 == 0x0e) = false from by decide,
      show (0x07#6 == 0x16) = false from by decide,
      show (0x07#6 == 0x1a) = false from by decide,
      show (0x07#6 == 0x1e) = false from by decide,
      show (0x0b#6 == 0x00) = false from by decide,
      show (0x0b#6 == 0x04) = false from by decide,
      show (0x0b#6 == 0x06) = false from by decide,
      show (0x0b#6 == 0x0a) = false from by decide,
      show (0x0b#6 == 0x0e) = false from by decide,
      show (0x0b#6 == 0x16) = false from by decide,
      show (0x0b#6 == 0x1a) = false from by decide,
      show (0x0b#6 == 0x1e) = false from by decide,
      show (0x0f#6 == 0x00) = false from by decide,
      show (0x0f#6 == 0x04) = false from by decide,
      show (0x0f#6 == 0x06) = false from by decide,
      show (0x0f#6 == 0x0a) = false from by decide,
      show (0x0f#6 == 0x0e) = false from by decide,
      show (0x0f#6 == 0x16) = false from by decide,
      show (0x0f#6 == 0x1a) = false from by decide,
      show (0x0f#6 == 0x1e) = false from by decide,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hi ⊢
     rw [hdec]
     dsimp only
     simp only [show (0x01#6 == 0x01) = true from by decide,
       show (0x03#6 == 0x01) = false from by decide,
       show (0x03#6 == 0x03) = true from by decide,
       show (0x07#6 == 0x01) = false from by decide,
       show (0x07#6 == 0x03) = false from by decide,
       show (0x07#6 == 0x07) = true from by decide,
       show (0x0b#6 == 0x01) = false from by decide,
       show (0x0b#6 == 0x03) = false from by decide,
       show (0x0b#6 == 0x07) = false from by decide,
       show (0x0b#6 == 0x0b) = true from by decide,
       show (0x0b#6 == 0x0f) = false from by decide,
       show (0x0f#6 == 0x01) = false from by decide,
       show (0x0f#6 == 0x03) = false from by decide,
       show (0x0f#6 == 0x07) = false from by decide,
       show (0x0f#6 == 0x0f) = true from by decide,
       Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hi ⊢
     exact hi)

private theorem sf_rt_insElem (eb dstIdx srcIdx : Nat) (rd rn : BitVec 5)
    (imm5 : BitVec 5) (imm4 : BitVec 4)
    (h5 : encodeImm5 eb dstIdx = some imm5) (h4 : encodeImm4 eb srcIdx = some imm4) :
    decodeInst (0#1 ++ 1#1 ++ 0x2e#6 ++ 0#3 ++ imm5 ++ 0#1 ++ imm4 ++ 1#1 ++ rn ++ rd) =
    some (.simdFp (.insElem eb rd rn dstIdx srcIdx)) := by
  obtain ⟨hsf, hq, hu, hg, h21_3, hb21, hrm, hb15, himm4, hb10, hrn, hrd⟩ :=
    sf_rt_neon_ext_fields 1#1 0x2e#6 imm5 imm4 1#1 rn rd rfl
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b21 hb21
  have hd5 := encodeImm5_decodeImm5 eb dstIdx imm5 h5
  have hd4 := encodeImm4_decodeImm4 eb srcIdx imm4 h4
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hu, h21_3, hrm, hb15, himm4, hb10, hrn, hrd, hd5, hd4,
    show (0#3 == 0#3) = true from by decide,
    show (1#1 == 1#1) = true from by decide,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_self, ↓reduceIte]

private theorem sf_rt_ext (isQ : Bool) (rd rn rm : BitVec 5) (imm4 : BitVec 4)
    (h : (isQ || !imm4.getLsbD 3) = true) :
    decodeInst (0#1 ++ encBit isQ ++ 0x2e#6 ++ 0#3 ++ rm ++ 0#1 ++ imm4 ++ 0#1 ++ rn ++ rd) =
    some (.simdFp (.ext isQ rd rn rm imm4)) := by
  obtain ⟨hsf, hq, hu, hg, h21_3, hb21, hrm, hb15, himm4, hb10, hrn, hrd⟩ :=
    sf_rt_neon_ext_fields (encBit isQ) 0x2e#6 rm imm4 0#1 rn rd rfl
  have ⟨nc1, nc2, nc3, nc4, nc5⟩ := sf_ne_crypto_of_b21 hb21
  have hq' : (encBit isQ == 1#1) = isQ := by cases isQ <;> decide
  apply sf_rt_neon_0e_enter hsf hg nc1 nc2 nc3 nc4 nc5
  dsimp only
  simp only [hq, hq', hu, h21_3, hrm, hb15, himm4, hb10, hrn, hrd, h,
    show (0#3 == 0#3) = true from by decide,
    show (0#1 == 1#1) = false from by decide,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.and_self, ↓reduceIte]

private theorem sf_rt_fmadd (p : FpPrec) (rd rn rm ra : BitVec 5) :
    decodeInst (0#3 ++ 0x1f#5 ++ p.ftypeBits ++ 0#1 ++ rm ++ 0#1 ++ ra ++ rn ++ rd) =
    some (.simdFp (.fmadd p rd rn rm ra)) := by
  let w : BitVec 32 := 0#3 ++ 0x1f#5 ++ p.ftypeBits ++ 0#1 ++ rm ++ 0#1 ++ ra ++ rn ++ rd
  have htop : BitVec.extractLsb' 24 8 w = 0x1f#8 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega)]; decide
  have hft : BitVec.extractLsb' 22 2 w = p.ftypeBits := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hb21 : w.getLsbD 21 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  have hrm : BitVec.extractLsb' 16 5 w = rm := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hb15 : w.getLsbD 15 = false := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_right _ _ (by omega)]; decide
  have hra : BitVec.extractLsb' 10 5 w = ra := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hrn : BitVec.extractLsb' 5 5 w = rn := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hrd : BitVec.extractLsb' 0 5 w = rd := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := sf_ne_9_fp (Or.inr (Or.inr htop))
  have hop0 : BitVec.extractLsb' 25 4 w = 0b1111#4 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have := bv_lsb_eq_of_ext htop (show k + 1 < 8 by omega)
    rw [BitVec.getLsbD_extractLsb', show decide (k < 4) = true from by simp [hk], Bool.true_and,
        show 25 + k = 24 + (k + 1) by omega, this]
    have hkr : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkr with rfl | rfl | rfl | rfl <;> decide
  apply decodeInst_sf_op0 w _ (Or.inr (Or.inr hop0)); unfold decodeSimdFp
  simp only [beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2, beq_eq_false_iff_ne.mpr n3,
    beq_eq_false_iff_ne.mpr n4, beq_eq_false_iff_ne.mpr n5, beq_eq_false_iff_ne.mpr n6,
    beq_eq_false_iff_ne.mpr n7, beq_eq_false_iff_ne.mpr n8, beq_eq_false_iff_ne.mpr n9,
    htop, hft, hb21, hrm, hb15, hra, hrn, hrd, fpPrec_rt,
    show (0x1f#8 == 0x1e) = false from by decide,
    show (0x1f#8 == 0x9e) = false from by decide,
    show (0x1f#8 == 0x1f) = true from by decide,
    Bool.not_false, Bool.false_eq_true, Bool.false_and, Bool.and_self, ↓reduceIte]

private theorem sf_rt_fp_sys_0x1e (p : FpPrec) (opc : BitVec 3) (rmode : BitVec 2) (rn rd : BitVec 5)
    (i : SimdFpInst)
    (hi : (match rmode.toNat, opc.toNat with
      | 0, 2 => some (.scvtf false p rd rn)
      | 0, 3 => some (.ucvtf false p rd rn)
      | 3, 0 => some (.fcvtzs false p rd rn)
      | 3, 1 => some (.fcvtzu false p rd rn)
      | 0, 6 =>
        match p with
        | .f32 => some (.fmovGpr .wFromS rd rn)
        | .f16 => some (.fmovGpr .wFromH rd rn)
        | .f64 => none
      | 0, 7 =>
        match p with
        | .f32 => some (.fmovGpr .sFromW rd rn)
        | .f16 => some (.fmovGpr .hFromW rd rn)
        | .f64 => none
      | _, _ => none) = some i) :
    decodeInst (0#1 ++ 0x1e#7 ++ p.ftypeBits ++ 1#1 ++ rmode ++ opc ++ 0#6 ++ rn ++ rd) = some (.simdFp i) := by
  obtain ⟨htop, hsf, hft, hb21, hrmode, hopc, hb15, hb10_2, hrn, hrd⟩ :=
    sf_rt_fp_sys_fields 0#1 p.ftypeBits rmode opc rn rd
  simp only [show (0#1 == 1#1) = false from by decide, Bool.false_eq_true, ↓reduceIte] at htop hsf
  apply sf_decode_fp_1e_enter htop hb21 p hft
  dsimp only
  simp only [hsf, hrmode, hopc, hb15, hb10_2, hrn, hrd,
    show (0x00#6 == 0x08) = false from by decide,
    show (0x00#2 == 1#2) = false from by decide,
    show (0x00#2 == 3#2) = false from by decide,
    show (0x00#6 == 0x10) = false from by decide,
    show (0x00#6 == 0x30) = false from by decide,
    show (0x00#6 == 0x0a) = false from by decide,
    show (0x00#6 == 0x0e) = false from by decide,
    show (0x00#6 == 0x02) = false from by decide,
    show (0x00#6 == 0x06) = false from by decide,
    show (0x00#6 == 0x00) = true from by decide,
    Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hrm_lt := rmode.isLt
  have hop_lt := opc.isLt
  have hrm_c : rmode.toNat = 0 ∨ rmode.toNat = 1 ∨ rmode.toNat = 2 ∨ rmode.toNat = 3 := by omega
  have hop_c : opc.toNat = 0 ∨ opc.toNat = 1 ∨ opc.toNat = 2 ∨ opc.toNat = 3 ∨
               opc.toNat = 4 ∨ opc.toNat = 5 ∨ opc.toNat = 6 ∨ opc.toNat = 7 := by omega
  rcases hrm_c with hr | hr | hr | hr <;> rcases hop_c with ho | ho | ho | ho | ho | ho | ho | ho <;>
    (simp only [hr, ho] at hi ⊢; cases p <;> exact hi)

private theorem sf_rt_fp_sys_0x9e (ft : BitVec 2) (rmode : BitVec 2) (opc : BitVec 3) (rn rd : BitVec 5)
    (i : SimdFpInst)
    (hi : (if ft == 2#2 && rmode == 1#2 && opc == 6#3 then some (.fmovGpr .xFromD1 rd rn)
      else if ft == 2#2 && rmode == 1#2 && opc == 7#3 then some (.fmovGpr .d1FromX rd rn)
      else
        match FpPrec.fromFtypeBits ft, rmode.toNat, opc.toNat with
        | some p, 0, 2 => some (.scvtf true p rd rn)
        | some p, 0, 3 => some (.ucvtf true p rd rn)
        | some p, 3, 0 => some (.fcvtzs true p rd rn)
        | some p, 3, 1 => some (.fcvtzu true p rd rn)
        | some .f64, 0, 6 => some (.fmovGpr .xFromD rd rn)
        | some .f64, 0, 7 => some (.fmovGpr .dFromX rd rn)
        | some .f16, 0, 6 => some (.fmovGpr .xFromH rd rn)
        | some .f16, 0, 7 => some (.fmovGpr .hFromX rd rn)
        | _, _, _ => none) = some i) :
    decodeInst (1#1 ++ 0x1e#7 ++ ft ++ 1#1 ++ rmode ++ opc ++ 0#6 ++ rn ++ rd) = some (.simdFp i) := by
  obtain ⟨htop, _, hft, hb21, hrmode, hopc, hb15, _, hrn, hrd⟩ :=
    sf_rt_fp_sys_fields 1#1 ft rmode opc rn rd
  simp only [show (1#1 == 1#1) = true from by decide, ↓reduceIte] at htop
  apply sf_decode_fp_9e_enter htop hb21 hb15
  dsimp only
  simp only [hft, hrmode, hopc, hrn, hrd]
  exact hi

private theorem sf_ext6_ne {w : BitVec 32} (h : BitVec.extractLsb' 10 3 w = 4#3) (c : BitVec 6)
    (hc : BitVec.extractLsb' 0 3 c ≠ 4#3) : (BitVec.extractLsb' 10 6 w == c) = false := by
  refine beq_eq_false_iff_ne.mpr fun heq => hc ?_
  rw [← h, ← heq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hk, Nat.zero_add, decide_true, Bool.true_and, show k < 6 by omega]

private theorem sf_rt_fmovImm (p : FpPrec) (rd : BitVec 5) (imm8 : BitVec 8) :
    decodeInst (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ imm8 ++ 4#3 ++ 0#5 ++ rd) =
    some (.simdFp (.fmovImm p rd imm8)) := by
  let w : BitVec 32 := 0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ imm8 ++ 4#3 ++ 0#5 ++ rd
  have htop : BitVec.extractLsb' 24 8 w = 0x1e#8 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
  have hft : BitVec.extractLsb' 22 2 w = p.ftypeBits := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hb21 : w.getLsbD 21 = true := by
    rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
        bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
  have himm : BitVec.extractLsb' 13 8 w = imm8 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
        bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h3 : BitVec.extractLsb' 10 3 w = 4#3 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have h2 : BitVec.extractLsb' 10 2 w = 0#2 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; decide
  have hrn : BitVec.extractLsb' 5 5 w = 0#5 := by
    rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  have hrd : BitVec.extractLsb' 0 5 w = rd := by
    rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
  apply sf_decode_fp_1e_enter htop hb21 p hft
  dsimp only
  simp only [h3, h2, hrn, hrd, himm,
    sf_ext6_ne h3 0x08 (by decide), sf_ext6_ne h3 0x10 (by decide), sf_ext6_ne h3 0x30 (by decide),
    sf_ext6_ne h3 0x0a (by decide), sf_ext6_ne h3 0x0e (by decide), sf_ext6_ne h3 0x02 (by decide),
    sf_ext6_ne h3 0x06 (by decide), sf_ext6_ne h3 0x00 (by decide), sf_ext6_ne h3 0x22 (by decide),
    show (0#2 == 1#2) = false from by decide,
    show (0#2 == 3#2) = false from by decide,
    beq_self_eq_true, Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

theorem decodeInst_encodeInst_simdFp_canonical (i : SimdFpInst) (w : BitVec 32)
    (hc : CanonicalSimdFp i = true) (h : encodeInst (.simdFp i) = some w) :
    decodeInst w = some (.simdFp i) := by
  cases i with
  | fcmp p rn rm isZero signal =>
    simp only [CanonicalSimdFp, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    have hrm_eq : (if isZero then 0#5 else rm) = rm := by
      rcases hc with rfl | rfl <;> simp
    rw [hrm_eq]
    obtain ⟨htop, hft, hb21, hrm, hb15, _, hrn, hop⟩ :=
      sf_rt_fp_fields p rm 0x08#6 rn (encBit signal ++ encBit isZero ++ 0#3)
    have h0_3 : BitVec.extractLsb' 0 3 (encBit signal ++ encBit isZero ++ 0#3) = 0#3 := by
      rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have h3 : (encBit signal ++ encBit isZero ++ 0#3).getLsbD 3 = isZero := by
      rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; exact encBit_lsb isZero
    have h4 : (encBit signal ++ encBit isZero ++ 0#3).getLsbD 4 = signal := by
      rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; exact encBit_lsb signal
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only
    simp only [hrm, hb15, hrn, show (0x08#6 == 0x08) = true from by decide]
    have h0_3' : BitVec.extractLsb' 0 3 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x08#6 ++ rn ++ (encBit signal ++ encBit isZero ++ 0#3)) = 0#3 := by
      rw [bv_ext_append_right _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have h3' : (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x08#6 ++ rn ++ (encBit signal ++ encBit isZero ++ 0#3)).getLsbD 3 = isZero := by
      rw [bv_lsb_append_right _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; exact encBit_lsb isZero
    have h4' : (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ 0x08#6 ++ rn ++ (encBit signal ++ encBit isZero ++ 0#3)).getLsbD 4 = signal := by
      rw [bv_lsb_append_right _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega)]; exact encBit_lsb signal
    rw [h0_3', h3', h4']
    rcases hc with rfl | rfl <;> simp
  | fccmp p rn rm nzcv cond signal =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    have htop : BitVec.extractLsb' 24 8 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = 0x1e#8 := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega)]; decide
    have hft : BitVec.extractLsb' 22 2 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = p.ftypeBits := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hb21 : (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv).getLsbD 21 = true := by
      rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_right _ _ (by omega)]; decide
    have hrm : BitVec.extractLsb' 16 5 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = rm := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hcond : BitVec.extractLsb' 12 4 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = cond.toBits := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have h10_2' : BitVec.extractLsb' 10 2 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = 1#2 := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hrn : BitVec.extractLsb' 5 5 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = rn := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have h4 : (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv).getLsbD 4 = signal := by
      rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; exact encBit_lsb signal
    have hnz : BitVec.extractLsb' 0 4 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) = nzcv := by
      rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hne08 : (BitVec.extractLsb' 10 6 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv) == 0x08) = false :=
      beq_eq_false_iff_ne.mpr (by
        intro heq
        have h1 : (BitVec.extractLsb' 10 6 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv)).getLsbD 0 = (0x08#6 : BitVec 6).getLsbD 0 :=
          congrArg (fun v => v.getLsbD 0) heq
        have h0 : (BitVec.extractLsb' 10 2 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 1#2 ++ rn ++ encBit signal ++ nzcv)).getLsbD 0 = (1#2 : BitVec 2).getLsbD 0 :=
          congrArg (fun v => v.getLsbD 0) h10_2'
        rw [BitVec.getLsbD_extractLsb', show decide (0 < 6) = true from by decide, Bool.true_and] at h1
        rw [BitVec.getLsbD_extractLsb', show decide (0 < 2) = true from by decide, Bool.true_and] at h0
        rw [h0] at h1; exact absurd h1 (by decide))
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only
    simp only [hrm, hrn, h4, hnz, hcond, h10_2', hne08, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, cond_roundtrip]
  | fcsel p rd rn rm cond =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    have htop : BitVec.extractLsb' 24 8 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = 0x1e#8 := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega)]; decide
    have hft : BitVec.extractLsb' 22 2 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = p.ftypeBits := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hb21 : (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd).getLsbD 21 = true := by
      rw [bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega),
          bv_lsb_append_left _ _ (by omega), bv_lsb_append_left _ _ (by omega), bv_lsb_append_right _ _ (by omega)]; decide
    have hrm : BitVec.extractLsb' 16 5 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = rm := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hcond : BitVec.extractLsb' 12 4 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = cond.toBits := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega),
          bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have h10_2' : BitVec.extractLsb' 10 2 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = 3#2 := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hrn : BitVec.extractLsb' 5 5 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = rn := by
      rw [bv_ext_append_left _ _ (by omega), bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hrd : BitVec.extractLsb' 0 5 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) = rd := by
      rw [bv_ext_append_right _ _ (by omega)]; exact bv_ext_self _
    have hne08 : (BitVec.extractLsb' 10 6 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd) == 0x08) = false :=
      beq_eq_false_iff_ne.mpr (by
        intro heq
        have h1 : (BitVec.extractLsb' 10 6 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd)).getLsbD 0 = (0x08#6 : BitVec 6).getLsbD 0 :=
          congrArg (fun v => v.getLsbD 0) heq
        have h0 : (BitVec.extractLsb' 10 2 (0#3 ++ 0x1e#5 ++ p.ftypeBits ++ 1#1 ++ rm ++ cond.toBits ++ 3#2 ++ rn ++ rd)).getLsbD 0 = (3#2 : BitVec 2).getLsbD 0 :=
          congrArg (fun v => v.getLsbD 0) h10_2'
        rw [BitVec.getLsbD_extractLsb', show decide (0 < 6) = true from by decide, Bool.true_and] at h1
        rw [BitVec.getLsbD_extractLsb', show decide (0 < 2) = true from by decide, Bool.true_and] at h0
        rw [h0] at h1; exact absurd h1 (by decide))
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only
    simp only [hrm, hrn, hrd, hcond, h10_2', hne08,
      show (3#2 == 1#2) = false from by decide,
      beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, cond_roundtrip]
  | fabs p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, h21_16, h15_10, h10_2, hrn, hrd⟩ :=
      sf_rt_fp_unary_fields p 0x01#6 rn rd 0x20#6 0x30#6 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only
    simp only [h21_16, h15_10, h10_2, hrn, hrd,
      show (0x30#6 == 0x08) = false from by decide,
      show (0#2 == 1#2) = false from by decide,
      show (0#2 == 3#2) = false from by decide,
      show (0x20#6 == 0x20) = true from by decide,
      show (0x30#6 == 0x10) = false from by decide,
      show (0x30#6 == 0x30) = true from by decide,
      Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  | fneg p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, h21_16, h15_10, h10_2, hrn, hrd⟩ :=
      sf_rt_fp_unary_fields p 0x02#6 rn rd 0x21#6 0x10#6 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only
    simp only [h21_16, h15_10, h10_2, hrn, hrd,
      show (0x10#6 == 0x08) = false from by decide,
      show (0#2 == 1#2) = false from by decide,
      show (0#2 == 3#2) = false from by decide,
      show (0x21#6 == 0x20) = false from by decide,
      show (0x21#6 == 0x21) = true from by decide,
      show (0x10#6 == 0x10) = true from by decide,
      Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  | fmovReg p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, h21_16, h15_10, h10_2, hrn, hrd⟩ :=
      sf_rt_fp_unary_fields p 0x00#6 rn rd 0x20#6 0x10#6 (Or.inl ⟨rfl, rfl, rfl⟩)
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only
    simp only [h21_16, h15_10, h10_2, hrn, hrd,
      show (0x10#6 == 0x08) = false from by decide,
      show (0#2 == 1#2) = false from by decide,
      show (0#2 == 3#2) = false from by decide,
      show (0x20#6 == 0x20) = true from by decide,
      show (0x10#6 == 0x10) = true from by decide,
      Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  | fmovGpr kind rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    cases kind
    · exact sf_rt_fp_sys_0x1e .f32 6#3 0#2 rn rd (.fmovGpr .wFromS rd rn) rfl
    · exact sf_rt_fp_sys_0x1e .f32 7#3 0#2 rn rd (.fmovGpr .sFromW rd rn) rfl
    · exact sf_rt_fp_sys_0x9e 1#2 0#2 6#3 rn rd (.fmovGpr .xFromD rd rn) rfl
    · exact sf_rt_fp_sys_0x9e 1#2 0#2 7#3 rn rd (.fmovGpr .dFromX rd rn) rfl
    · exact sf_rt_fp_sys_0x1e .f16 6#3 0#2 rn rd (.fmovGpr .wFromH rd rn) rfl
    · exact sf_rt_fp_sys_0x1e .f16 7#3 0#2 rn rd (.fmovGpr .hFromW rd rn) rfl
    · exact sf_rt_fp_sys_0x9e 3#2 0#2 6#3 rn rd (.fmovGpr .xFromH rd rn) rfl
    · exact sf_rt_fp_sys_0x9e 3#2 0#2 7#3 rn rd (.fmovGpr .hFromX rd rn) rfl
    · exact sf_rt_fp_sys_0x9e 2#2 1#2 6#3 rn rd (.fmovGpr .xFromD1 rd rn) rfl
    · exact sf_rt_fp_sys_0x9e 2#2 1#2 7#3 rn rd (.fmovGpr .d1FromX rd rn) rfl
  | fadd p rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, hrm, hb15, h10_2, hrn, hrd⟩ := sf_rt_fp_fields p rm 0x0a#6 rn rd
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only; simp only [hrm, hb15, h10_2, hrn, hrd,
      show (0x0a#6 == 0x08) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x0a#6 == 1#2) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x0a#6 == 3#2) = false from by decide,
      show (0x0a#6 == 0x10) = false from by decide,
      show (0x0a#6 == 0x30) = false from by decide,
      show (0x0a#6 == 0x0a) = true from by decide,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | fsub p rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, hrm, hb15, h10_2, hrn, hrd⟩ := sf_rt_fp_fields p rm 0x0e#6 rn rd
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only; simp only [hrm, hb15, h10_2, hrn, hrd,
      show (0x0e#6 == 0x08) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x0e#6 == 1#2) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x0e#6 == 3#2) = false from by decide,
      show (0x0e#6 == 0x10) = false from by decide,
      show (0x0e#6 == 0x30) = false from by decide,
      show (0x0e#6 == 0x0a) = false from by decide,
      show (0x0e#6 == 0x0e) = true from by decide,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | fmul p rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, hrm, hb15, h10_2, hrn, hrd⟩ := sf_rt_fp_fields p rm 0x02#6 rn rd
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only; simp only [hrm, hb15, h10_2, hrn, hrd,
      show (0x02#6 == 0x08) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x02#6 == 1#2) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x02#6 == 3#2) = false from by decide,
      show (0x02#6 == 0x10) = false from by decide,
      show (0x02#6 == 0x30) = false from by decide,
      show (0x02#6 == 0x0a) = false from by decide,
      show (0x02#6 == 0x0e) = false from by decide,
      show (0x02#6 == 0x02) = true from by decide,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | fdiv p rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, hrm, hb15, h10_2, hrn, hrd⟩ := sf_rt_fp_fields p rm 0x06#6 rn rd
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only; simp only [hrm, hb15, h10_2, hrn, hrd,
      show (0x06#6 == 0x08) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x06#6 == 1#2) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x06#6 == 3#2) = false from by decide,
      show (0x06#6 == 0x10) = false from by decide,
      show (0x06#6 == 0x30) = false from by decide,
      show (0x06#6 == 0x0a) = false from by decide,
      show (0x06#6 == 0x0e) = false from by decide,
      show (0x06#6 == 0x02) = false from by decide,
      show (0x06#6 == 0x06) = true from by decide,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | fnmul p rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    obtain ⟨htop, hft, hb21, hrm, hb15, h10_2, hrn, hrd⟩ := sf_rt_fp_fields p rm 0x22#6 rn rd
    apply sf_decode_fp_1e_enter htop hb21 p hft
    dsimp only; simp only [hrm, hb15, h10_2, hrn, hrd,
      show (0x22#6 == 0x08) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x22#6 == 1#2) = false from by decide,
      show (BitVec.extractLsb' 0 2 0x22#6 == 3#2) = false from by decide,
      show (0x22#6 == 0x10) = false from by decide,
      show (0x22#6 == 0x30) = false from by decide,
      show (0x22#6 == 0x0a) = false from by decide,
      show (0x22#6 == 0x0e) = false from by decide,
      show (0x22#6 == 0x02) = false from by decide,
      show (0x22#6 == 0x06) = false from by decide,
      show (0x22#6 == 0x00) = false from by decide,
      show (0x22#6 == 0x22) = true from by decide,
      Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  | fmovImm p rd imm8 =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_fmovImm p rd imm8
  | fmadd p rd rn rm ra =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_fmadd p rd rn rm ra
  | scvtf is64 p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    cases is64
    · exact sf_rt_fp_sys_0x1e p 2#3 0#2 rn rd (.scvtf false p rd rn) rfl
    · exact sf_rt_fp_sys_0x9e p.ftypeBits 0#2 2#3 rn rd (.scvtf true p rd rn) (by cases p <;> rfl)
  | ucvtf is64 p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    cases is64
    · exact sf_rt_fp_sys_0x1e p 3#3 0#2 rn rd (.ucvtf false p rd rn) rfl
    · exact sf_rt_fp_sys_0x9e p.ftypeBits 0#2 3#3 rn rd (.ucvtf true p rd rn) (by cases p <;> rfl)
  | fcvtzs is64 p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    cases is64
    · exact sf_rt_fp_sys_0x1e p 0#3 3#2 rn rd (.fcvtzs false p rd rn) rfl
    · exact sf_rt_fp_sys_0x9e p.ftypeBits 3#2 0#3 rn rd (.fcvtzs true p rd rn) (by cases p <;> rfl)
  | fcvtzu is64 p rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    cases is64
    · exact sf_rt_fp_sys_0x1e p 1#3 3#2 rn rd (.fcvtzu false p rd rn) rfl
    · exact sf_rt_fp_sys_0x9e p.ftypeBits 3#2 1#3 rn rd (.fcvtzu true p rd rn) (by cases p <;> rfl)
  | dupGpr sh rd rn =>
    simp only [encodeInst, encodeSimdFp] at h
    cases h5 : encodeImm5 sh.elemBits 0 with
    | none => simp [h5] at h
    | some imm5 =>
      simp only [h5, Option.some.injEq] at h; subst h
      exact sf_rt_imm5_op sh.isQ imm5 0x03#6 rn rd sh.elemBits 0
        (Or.inr (Or.inl rfl)) _ (by cases sh <;> rfl) (encodeImm5_decodeImm5 sh.elemBits 0 imm5 h5)
  | dupElem sh rd rn idx =>
    simp only [encodeInst, encodeSimdFp] at h
    cases h5 : encodeImm5 sh.elemBits idx with
    | none => simp [h5] at h
    | some imm5 =>
      simp only [h5, Option.some.injEq] at h; subst h
      exact sf_rt_imm5_op sh.isQ imm5 0x01#6 rn rd sh.elemBits idx
        (Or.inl rfl) _ (by cases sh <;> rfl) (encodeImm5_decodeImm5 sh.elemBits idx imm5 h5)
  | insGpr eb rd rn idx =>
    simp only [encodeInst, encodeSimdFp] at h
    cases h5 : encodeImm5 eb idx with
    | none => simp [h5] at h
    | some imm5 =>
      simp only [h5, Option.some.injEq] at h; subst h
      exact sf_rt_imm5_op true imm5 0x07#6 rn rd eb idx
        (Or.inr (Or.inr (Or.inl rfl))) _ rfl (encodeImm5_decodeImm5 eb idx imm5 h5)
  | insElem eb rd rn dstIdx srcIdx =>
    simp only [encodeInst, encodeSimdFp] at h
    cases h5 : encodeImm5 eb dstIdx with
    | none => simp [h5] at h
    | some imm5 =>
      cases h4 : encodeImm4 eb srcIdx with
      | none => simp [h5, h4] at h
      | some imm4 =>
        simp only [h5, h4, Option.some.injEq] at h; subst h
        exact sf_rt_insElem eb dstIdx srcIdx rd rn imm5 imm4 h5 h4
  | umov eb rd rn idx =>
    simp only [encodeInst, encodeSimdFp] at h
    cases h5 : encodeImm5 eb idx with
    | none => simp [h5] at h
    | some imm5 =>
      simp only [h5, Option.some.injEq] at h; subst h
      exact sf_rt_imm5_op (eb == 64) imm5 0x0f#6 rn rd eb idx
        (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) _ (by simp) (encodeImm5_decodeImm5 eb idx imm5 h5)
  | smov eb dst64 rd rn idx =>
    simp only [CanonicalSimdFp, Bool.and_eq_true] at hc
    simp only [encodeInst, encodeSimdFp] at h
    cases h5 : encodeImm5 eb idx with
    | none => simp [h5] at h
    | some imm5 =>
      have hcond : (if dst64 then decide (eb ≥ 64) else decide (eb ≥ 32)) = false := by
        cases dst64 <;> simp_all
      cases dst64
      · have hlt : eb < 32 := by simp at hc; exact hc.1
        simp only [Bool.false_and, Bool.not_false, Bool.true_and, show decide (eb ≥ 32) = false by simp; omega,
          Bool.false_eq_true, ↓reduceIte, h5, Option.some.injEq] at h; subst h
        exact sf_rt_imm5_op false imm5 0x0b#6 rn rd eb idx
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ (by simp [hlt]) (encodeImm5_decodeImm5 eb idx imm5 h5)
      · have hlt : eb < 64 := by simp at hc; exact hc.1
        have hge : ¬(eb ≥ 64) := by omega
        simp only [Bool.true_and, Bool.not_true, Bool.false_and,
          show decide (eb ≥ 64) = false from decide_eq_false hge,
          Bool.false_eq_true, ↓reduceIte, h5, Option.some.injEq] at h; subst h
        exact sf_rt_imm5_op true imm5 0x0b#6 rn rd eb idx
          (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ (by simp [hlt]) (encodeImm5_decodeImm5 eb idx imm5 h5)
  | ext isQ rd rn rm imm4 =>
    simp only [CanonicalSimdFp] at hc
    simp only [encodeInst, encodeSimdFp] at h
    have hnf : (!isQ && imm4.getLsbD 3) = false := by
      cases isQ <;> simp_all
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_ext isQ rd rn rm imm4 hc
  | tbl isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_tbl_tbx isQ 0x00#6 rd rn rm _ (Or.inl rfl) rfl
  | tbx isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_tbl_tbx isQ 0x04#6 rd rn rm _ (Or.inr rfl) rfl
  | uzp1 sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_uzp_trn_zip sh.isQ sh 0x06#6 rd rn rm _ rfl (Or.inl rfl) rfl
  | trn1 sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_uzp_trn_zip sh.isQ sh 0x0a#6 rd rn rm _ rfl (Or.inr (Or.inl rfl)) rfl
  | zip1 sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_uzp_trn_zip sh.isQ sh 0x0e#6 rd rn rm _ rfl (Or.inr (Or.inr (Or.inl rfl))) rfl
  | uzp2 sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_uzp_trn_zip sh.isQ sh 0x16#6 rd rn rm _ rfl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) rfl
  | trn2 sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_uzp_trn_zip sh.isQ sh 0x1a#6 rd rn rm _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) rfl
  | zip2 sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_uzp_trn_zip sh.isQ sh 0x1e#6 rd rn rm _ rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) rfl
  | rev16 sh rd rn =>
    simp only [CanonicalSimdFp, beq_iff_eq] at hc
    simp only [encodeInst, encodeSimdFp, show (sh.elemBits != 8) = false by simp [hc], Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_rev 0x0e#6 sh 0x06#6 rd rn _ (Or.inl rfl) (Or.inr rfl) (by simp [hc])
  | rev32 sh rd rn =>
    simp only [CanonicalSimdFp, decide_eq_true_eq] at hc
    have hgt : ¬(sh.elemBits > 16) := by omega
    simp only [encodeInst, encodeSimdFp, hgt, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_rev 0x2e#6 sh 0x02#6 rd rn _ (Or.inr rfl) (Or.inl rfl) (by simp [hc])
  | rev64 sh rd rn =>
    simp only [CanonicalSimdFp, decide_eq_true_eq] at hc
    have hgt : ¬(sh.elemBits > 32) := by omega
    simp only [encodeInst, encodeSimdFp, hgt, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_rev 0x0e#6 sh 0x02#6 rd rn _ (Or.inl rfl) (Or.inl rfl) (by simp [hc])
  | addV sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x21#6 rd rn rm _ (Or.inl rfl) (by decide) rfl
  | subV sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x2e#6 sh 0x21#6 rd rn rm _ (Or.inr rfl) (by decide) rfl
  | mulV sh rd rn rm =>
    simp only [CanonicalSimdFp, decide_eq_true_eq] at hc
    have hgt : ¬(sh.elemBits > 32) := by omega
    simp only [encodeInst, encodeSimdFp, hgt, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x27#6 rd rn rm _ (Or.inl rfl) (by decide) (by simp [hc])
  | sqadd sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x03#6 rd rn rm _ (Or.inl rfl) (by decide) rfl
  | uqadd sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x2e#6 sh 0x03#6 rd rn rm _ (Or.inr rfl) (by decide) rfl
  | sqsub sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x0b#6 rd rn rm _ (Or.inl rfl) (by decide) rfl
  | uqsub sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x2e#6 sh 0x0b#6 rd rn rm _ (Or.inr rfl) (by decide) rfl
  | andV isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x0e#6 isQ 0#2 rd rn rm _ (Or.inl rfl) rfl
  | bicV isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x0e#6 isQ 1#2 rd rn rm _ (Or.inl rfl) rfl
  | orrV isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x0e#6 isQ 2#2 rd rn rm _ (Or.inl rfl) rfl
  | ornV isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x0e#6 isQ 3#2 rd rn rm _ (Or.inl rfl) rfl
  | eorV isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x2e#6 isQ 0#2 rd rn rm _ (Or.inr rfl) rfl
  | bsl isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x2e#6 isQ 1#2 rd rn rm _ (Or.inr rfl) rfl
  | bit isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x2e#6 isQ 2#2 rd rn rm _ (Or.inr rfl) rfl
  | «bif» isQ rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_logic 0x2e#6 isQ 3#2 rd rn rm _ (Or.inr rfl) rfl
  | cmeq sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x2e#6 sh 0x23#6 rd rn rm _ (Or.inr rfl) (by decide) rfl
  | cmhi sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x2e#6 sh 0x0d#6 rd rn rm _ (Or.inr rfl) (by decide) rfl
  | cmhs sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x2e#6 sh 0x0f#6 rd rn rm _ (Or.inr rfl) (by decide) rfl
  | cmgt sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x0d#6 rd rn rm _ (Or.inl rfl) (by decide) rfl
  | cmge sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x0f#6 rd rn rm _ (Or.inl rfl) (by decide) rfl
  | cmtst sh rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_bin_arith 0x0e#6 sh 0x23#6 rd rn rm _ (Or.inl rfl) (by decide) rfl
  | shlV sh rd rn shift =>
    simp only [CanonicalSimdFp] at hc
    simp only [encodeInst, encodeSimdFp] at h
    cases hs : encodeShiftImm sh false shift with
    | none => simp [hs] at h
    | some immhb =>
      simp only [hs, Option.some.injEq] at h; subst h
      exact sf_rt_shift 0x1e#7 sh false 0x15#6 rd rn shift _ (Or.inl rfl) hc rfl immhb hs
  | ushrV sh rd rn shift =>
    simp only [CanonicalSimdFp] at hc
    simp only [encodeInst, encodeSimdFp] at h
    cases hs : encodeShiftImm sh true shift with
    | none => simp [hs] at h
    | some immhb =>
      simp only [hs, Option.some.injEq] at h; subst h
      exact sf_rt_shift 0x5e#7 sh true 0x01#6 rd rn shift _ (Or.inr rfl) hc rfl immhb hs
  | sshrV sh rd rn shift =>
    simp only [CanonicalSimdFp] at hc
    simp only [encodeInst, encodeSimdFp] at h
    cases hs : encodeShiftImm sh true shift with
    | none => simp [hs] at h
    | some immhb =>
      simp only [hs, Option.some.injEq] at h; subst h
      exact sf_rt_shift 0x1e#7 sh true 0x01#6 rd rn shift _ (Or.inl rfl) hc rfl immhb hs
  | addv sh rd rn =>
    simp only [CanonicalSimdFp] at hc
    have hsh : (sh == .d2 || sh == .s2) = false := by cases sh <;> simp_all
    simp only [encodeInst, encodeSimdFp, hsh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_across 0x0e#6 sh 0x31#6 0x2e#6 rd rn _ (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hc rfl
  | umaxv sh rd rn =>
    simp only [CanonicalSimdFp] at hc
    have hsh : (sh == .d2 || sh == .s2) = false := by cases sh <;> simp_all
    simp only [encodeInst, encodeSimdFp, hsh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_across 0x2e#6 sh 0x30#6 0x2a#6 rd rn _ (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hc rfl
  | uminv sh rd rn =>
    simp only [CanonicalSimdFp] at hc
    have hsh : (sh == .d2 || sh == .s2) = false := by cases sh <;> simp_all
    simp only [encodeInst, encodeSimdFp, hsh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_across 0x2e#6 sh 0x31#6 0x2a#6 rd rn _ (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) hc rfl
  | smaxv sh rd rn =>
    simp only [CanonicalSimdFp] at hc
    have hsh : (sh == .d2 || sh == .s2) = false := by cases sh <;> simp_all
    simp only [encodeInst, encodeSimdFp, hsh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_across 0x0e#6 sh 0x30#6 0x2a#6 rd rn _ (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hc rfl
  | sminv sh rd rn =>
    simp only [CanonicalSimdFp] at hc
    have hsh : (sh == .d2 || sh == .s2) = false := by cases sh <;> simp_all
    simp only [encodeInst, encodeSimdFp, hsh, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
    exact sf_rt_across 0x0e#6 sh 0x31#6 0x2a#6 rd rn _ (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) hc rfl
  | cntV isQ rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_cnt_rbit isQ 0x0e#6 0#2 rd rn _ rfl (Or.inl ⟨rfl, rfl⟩)
  | rbitV isQ rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_cnt_rbit isQ 0x2e#6 1#2 rd rn _ rfl (Or.inr ⟨rfl, rfl⟩)
  | aese rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_aese rd rn
  | aesd rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_aesd rd rn
  | aesmc rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_aesmc rd rn
  | aesimc rd rn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_aesimc rd rn
  | pmull upper rd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_pmull upper rd rn rm
  | ptrue es pd pat =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_ptrue es pd pat
  | whilelt es is64 pd rn rm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_whilelt es is64 pd rn rm
  | addSve es pg zdn zm =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_addSve es pg zdn zm
  | movSve es pg zd zn =>
    simp only [encodeInst, encodeSimdFp, Option.some.injEq] at h; subst h
    exact sf_rt_movSve es pg zd zn

theorem decodeInst_encodeInst_canonical (i : Inst) (w : BitVec 32)
    (hc : CanonicalInst i = true) (h : encodeInst i = some w) :
    decodeInst w = some i := by
  cases i with
  | dataProcImm j =>
    exact decodeInst_encodeInst_dataProcImm j w h
  | dataProcReg j =>
    exact decodeInst_encodeInst_dataProcReg_canonical j w hc h
  | branchSys j =>
    exact decodeInst_encodeInst_branchSys_canonical j w hc h
  | loadStore j =>
    exact decodeInst_encodeInst_loadStore_canonical j w hc h
  | simdFp j =>
    exact decodeInst_encodeInst_simdFp_canonical j w hc h

theorem witness_dsb_ish_full :
    ∃ w, CanonicalInst (.branchSys (.dsb .ish .full)) = true ∧
      encodeInst (.branchSys (.dsb .ish .full)) = some w ∧
      decodeInst w = some (.branchSys (.dsb .ish .full)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_tlbi :
    ∃ w, CanonicalInst (.branchSys (.sys (.tlbi 0#3 7#4 1#3 31#5))) = true ∧
      encodeInst (.branchSys (.sys (.tlbi 0#3 7#4 1#3 31#5))) = some w ∧
      decodeInst w = some (.branchSys (.sys (.tlbi 0#3 7#4 1#3 31#5))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_dc :
    ∃ w, CanonicalInst (.branchSys (.sys (.dc 3#3 4#4 1#3 0#5))) = true ∧
      encodeInst (.branchSys (.sys (.dc 3#3 4#4 1#3 0#5))) = some w ∧
      decodeInst w = some (.branchSys (.sys (.dc 3#3 4#4 1#3 0#5))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_ic :
    ∃ w, CanonicalInst (.branchSys (.sys (.ic 0#3 5#4 0#3 31#5))) = true ∧
      encodeInst (.branchSys (.sys (.ic 0#3 5#4 0#3 31#5))) = some w ∧
      decodeInst w = some (.branchSys (.sys (.ic 0#3 5#4 0#3 31#5))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_at :
    ∃ w, CanonicalInst (.branchSys (.sys (.at 0#3 8#4 0#3 0#5))) = true ∧
      encodeInst (.branchSys (.sys (.at 0#3 8#4 0#3 0#5))) = some w ∧
      decodeInst w = some (.branchSys (.sys (.at 0#3 8#4 0#3 0#5))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_paciasp :
    ∃ w, CanonicalInst (.branchSys .paciasp) = true ∧
      encodeInst (.branchSys .paciasp) = some w ∧
      decodeInst w = some (.branchSys .paciasp) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_bti :
    ∃ w, CanonicalInst (.branchSys (.bti .c)) = true ∧
      encodeInst (.branchSys (.bti .c)) = some w ∧
      decodeInst w = some (.branchSys (.bti .c)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_mrs :
    ∃ w, CanonicalInst (.branchSys (.mrs 0#5 ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩)) = true ∧
      encodeInst (.branchSys (.mrs 0#5 ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩)) = some w ∧
      decodeInst w = some (.branchSys (.mrs 0#5 ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_msrReg :
    ∃ w, CanonicalInst (.branchSys (.msrReg ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩ 0#5)) = true ∧
      encodeInst (.branchSys (.msrReg ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩ 0#5)) = some w ∧
      decodeInst w = some (.branchSys (.msrReg ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩ 0#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_msrImm :
    ∃ w, CanonicalInst (.branchSys (.msrImm .daifSet 15#4)) = true ∧
      encodeInst (.branchSys (.msrImm .daifSet 15#4)) = some w ∧
      decodeInst w = some (.branchSys (.msrImm .daifSet 15#4)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_branchSys_families :
    (∃ w, CanonicalInst (.branchSys (.b 4#26)) = true ∧ encodeInst (.branchSys (.b 4#26)) = some w ∧ decodeInst w = some (.branchSys (.b 4#26))) ∧
    (∃ w, CanonicalInst (.branchSys (.bl 4#26)) = true ∧ encodeInst (.branchSys (.bl 4#26)) = some w ∧ decodeInst w = some (.branchSys (.bl 4#26))) ∧
    (∃ w, CanonicalInst (.branchSys (.cbz true 4#19 0#5)) = true ∧ encodeInst (.branchSys (.cbz true 4#19 0#5)) = some w ∧ decodeInst w = some (.branchSys (.cbz true 4#19 0#5))) ∧
    (∃ w, CanonicalInst (.branchSys (.tbz 1#6 4#14 0#5)) = true ∧ encodeInst (.branchSys (.tbz 1#6 4#14 0#5)) = some w ∧ decodeInst w = some (.branchSys (.tbz 1#6 4#14 0#5))) ∧
    (∃ w, CanonicalInst (.branchSys (.bCond .eq 4#19)) = true ∧ encodeInst (.branchSys (.bCond .eq 4#19)) = some w ∧ decodeInst w = some (.branchSys (.bCond .eq 4#19))) ∧
    (∃ w, CanonicalInst (.branchSys (.br 30#5)) = true ∧ encodeInst (.branchSys (.br 30#5)) = some w ∧ decodeInst w = some (.branchSys (.br 30#5))) ∧
    (∃ w, CanonicalInst (.branchSys (.svc 0#16)) = true ∧ encodeInst (.branchSys (.svc 0#16)) = some w ∧ decodeInst w = some (.branchSys (.svc 0#16))) ∧
    (∃ w, CanonicalInst (.branchSys (.dmb .ish .full)) = true ∧ encodeInst (.branchSys (.dmb .ish .full)) = some w ∧ decodeInst w = some (.branchSys (.dmb .ish .full))) ∧
    (∃ w, CanonicalInst (.branchSys .isb) = true ∧ encodeInst (.branchSys .isb) = some w ∧ decodeInst w = some (.branchSys .isb)) ∧
    (∃ w, CanonicalInst (.branchSys .nop) = true ∧ encodeInst (.branchSys .nop) = some w ∧ decodeInst w = some (.branchSys .nop)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem witness_stxr :
    ∃ w, CanonicalInst (.loadStore (.stxr false .x64 0#5 1#5 2#5)) = true ∧
      encodeInst (.loadStore (.stxr false .x64 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.loadStore (.stxr false .x64 0#5 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_stxp :
    ∃ w, CanonicalInst (.loadStore (.stxp true true 0#5 1#5 2#5 3#5)) = true ∧
      encodeInst (.loadStore (.stxp true true 0#5 1#5 2#5 3#5)) = some w ∧
      decodeInst w = some (.loadStore (.stxp true true 0#5 1#5 2#5 3#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_cas :
    ∃ w, CanonicalInst (.loadStore (.cas .acqrel .x64 0#5 1#5 2#5)) = true ∧
      encodeInst (.loadStore (.cas .acqrel .x64 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.loadStore (.cas .acqrel .x64 0#5 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_casp :
    ∃ w, CanonicalInst (.loadStore (.casp .acqrel true 0#5 2#5 4#5)) = true ∧
      encodeInst (.loadStore (.casp .acqrel true 0#5 2#5 4#5)) = some w ∧
      decodeInst w = some (.loadStore (.casp .acqrel true 0#5 2#5 4#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_ldrFp :
    ∃ w, CanonicalInst (.loadStore (.ldrFp .q128 0#5 1#5 (.uimm 0#12))) = true ∧
      encodeInst (.loadStore (.ldrFp .q128 0#5 1#5 (.uimm 0#12))) = some w ∧
      decodeInst w = some (.loadStore (.ldrFp .q128 0#5 1#5 (.uimm 0#12))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_ldpFp :
    ∃ w, CanonicalInst (.loadStore (.ldpFp .q128 0#5 1#5 2#5 (.signedOffset 0#7))) = true ∧
      encodeInst (.loadStore (.ldpFp .q128 0#5 1#5 2#5 (.signedOffset 0#7))) = some w ∧
      decodeInst w = some (.loadStore (.ldpFp .q128 0#5 1#5 2#5 (.signedOffset 0#7))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_loadStore_families :
    (∃ w, CanonicalInst (.loadStore (.ldstReg true false false .x64 0#5 1#5 (.uimm 0#12))) = true ∧
      encodeInst (.loadStore (.ldstReg true false false .x64 0#5 1#5 (.uimm 0#12))) = some w ∧
      decodeInst w = some (.loadStore (.ldstReg true false false .x64 0#5 1#5 (.uimm 0#12)))) ∧
    (∃ w, CanonicalInst (.loadStore (.ldp .x64 0#5 1#5 2#5 (.signedOffset 0#7))) = true ∧
      encodeInst (.loadStore (.ldp .x64 0#5 1#5 2#5 (.signedOffset 0#7))) = some w ∧
      decodeInst w = some (.loadStore (.ldp .x64 0#5 1#5 2#5 (.signedOffset 0#7)))) ∧
    (∃ w, CanonicalInst (.loadStore (.stp .x64 0#5 1#5 2#5 (.signedOffset 0#7))) = true ∧
      encodeInst (.loadStore (.stp .x64 0#5 1#5 2#5 (.signedOffset 0#7))) = some w ∧
      decodeInst w = some (.loadStore (.stp .x64 0#5 1#5 2#5 (.signedOffset 0#7)))) ∧
    (∃ w, CanonicalInst (.loadStore (.ldar .x64 0#5 1#5)) = true ∧
      encodeInst (.loadStore (.ldar .x64 0#5 1#5)) = some w ∧
      decodeInst w = some (.loadStore (.ldar .x64 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.loadStore (.ldapr .x64 0#5 1#5)) = true ∧
      encodeInst (.loadStore (.ldapr .x64 0#5 1#5)) = some w ∧
      decodeInst w = some (.loadStore (.ldapr .x64 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.loadStore (.ldAtomic .add .acqrel .x64 0#5 1#5 2#5)) = true ∧
      encodeInst (.loadStore (.ldAtomic .add .acqrel .x64 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.loadStore (.ldAtomic .add .acqrel .x64 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.loadStore (.swp .acqrel .x64 0#5 1#5 2#5)) = true ∧
      encodeInst (.loadStore (.swp .acqrel .x64 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.loadStore (.swp .acqrel .x64 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.loadStore (.clrex 15#4)) = true ∧
      encodeInst (.loadStore (.clrex 15#4)) = some w ∧
      decodeInst w = some (.loadStore (.clrex 15#4))) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem witness_fadd :
    ∃ w, CanonicalInst (.simdFp (.fadd .f64 0#5 1#5 2#5)) = true ∧
      encodeInst (.simdFp (.fadd .f64 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.simdFp (.fadd .f64 0#5 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_fcmp :
    ∃ w, CanonicalInst (.simdFp (.fcmp .f64 0#5 0#5 true false)) = true ∧
      encodeInst (.simdFp (.fcmp .f64 0#5 0#5 true false)) = some w ∧
      decodeInst w = some (.simdFp (.fcmp .f64 0#5 0#5 true false)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_dupGpr :
    ∃ w, CanonicalInst (.simdFp (.dupGpr .s4 0#5 1#5)) = true ∧
      encodeInst (.simdFp (.dupGpr .s4 0#5 1#5)) = some w ∧
      decodeInst w = some (.simdFp (.dupGpr .s4 0#5 1#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_insElem :
    ∃ w, CanonicalInst (.simdFp (.insElem 32 0#5 1#5 1 2)) = true ∧
      encodeInst (.simdFp (.insElem 32 0#5 1#5 1 2)) = some w ∧
      decodeInst w = some (.simdFp (.insElem 32 0#5 1#5 1 2)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_tbl :
    ∃ w, CanonicalInst (.simdFp (.tbl true 0#5 1#5 2#5)) = true ∧
      encodeInst (.simdFp (.tbl true 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.simdFp (.tbl true 0#5 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_aese :
    ∃ w, CanonicalInst (.simdFp (.aese 0#5 1#5)) = true ∧
      encodeInst (.simdFp (.aese 0#5 1#5)) = some w ∧
      decodeInst w = some (.simdFp (.aese 0#5 1#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_pmull :
    ∃ w, CanonicalInst (.simdFp (.pmull true 0#5 1#5 2#5)) = true ∧
      encodeInst (.simdFp (.pmull true 0#5 1#5 2#5)) = some w ∧
      decodeInst w = some (.simdFp (.pmull true 0#5 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_ptrue :
    ∃ w, CanonicalInst (.simdFp (.ptrue .b 0#4 31#5)) = true ∧
      encodeInst (.simdFp (.ptrue .b 0#4 31#5)) = some w ∧
      decodeInst w = some (.simdFp (.ptrue .b 0#4 31#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_whilelt :
    ∃ w, CanonicalInst (.simdFp (.whilelt .s true 0#4 1#5 2#5)) = true ∧
      encodeInst (.simdFp (.whilelt .s true 0#4 1#5 2#5)) = some w ∧
      decodeInst w = some (.simdFp (.whilelt .s true 0#4 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_addSve :
    ∃ w, CanonicalInst (.simdFp (.addSve .d 0#3 1#5 2#5)) = true ∧
      encodeInst (.simdFp (.addSve .d 0#3 1#5 2#5)) = some w ∧
      decodeInst w = some (.simdFp (.addSve .d 0#3 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_movSve :
    ∃ w, CanonicalInst (.simdFp (.movSve .d 0#3 1#5 2#5)) = true ∧
      encodeInst (.simdFp (.movSve .d 0#3 1#5 2#5)) = some w ∧
      decodeInst w = some (.simdFp (.movSve .d 0#3 1#5 2#5)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem witness_simdFp_families :
    (∃ w, CanonicalInst (.simdFp (.fmovGpr .xFromD 0#5 1#5)) = true ∧ encodeInst (.simdFp (.fmovGpr .xFromD 0#5 1#5)) = some w ∧ decodeInst w = some (.simdFp (.fmovGpr .xFromD 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.fcsel .f64 0#5 1#5 2#5 .eq)) = true ∧ encodeInst (.simdFp (.fcsel .f64 0#5 1#5 2#5 .eq)) = some w ∧ decodeInst w = some (.simdFp (.fcsel .f64 0#5 1#5 2#5 .eq))) ∧
    (∃ w, CanonicalInst (.simdFp (.fmadd .f32 0#5 1#5 2#5 3#5)) = true ∧ encodeInst (.simdFp (.fmadd .f32 0#5 1#5 2#5 3#5)) = some w ∧ decodeInst w = some (.simdFp (.fmadd .f32 0#5 1#5 2#5 3#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.ext true 0#5 1#5 2#5 4#4)) = true ∧ encodeInst (.simdFp (.ext true 0#5 1#5 2#5 4#4)) = some w ∧ decodeInst w = some (.simdFp (.ext true 0#5 1#5 2#5 4#4))) ∧
    (∃ w, CanonicalInst (.simdFp (.uzp1 .s4 0#5 1#5 2#5)) = true ∧ encodeInst (.simdFp (.uzp1 .s4 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.simdFp (.uzp1 .s4 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.rev32 .h8 0#5 1#5)) = true ∧ encodeInst (.simdFp (.rev32 .h8 0#5 1#5)) = some w ∧ decodeInst w = some (.simdFp (.rev32 .h8 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.addv .s4 0#5 1#5)) = true ∧ encodeInst (.simdFp (.addv .s4 0#5 1#5)) = some w ∧ decodeInst w = some (.simdFp (.addv .s4 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.addV .s4 0#5 1#5 2#5)) = true ∧ encodeInst (.simdFp (.addV .s4 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.simdFp (.addV .s4 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.bsl true 0#5 1#5 2#5)) = true ∧ encodeInst (.simdFp (.bsl true 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.simdFp (.bsl true 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.cmeq .s4 0#5 1#5 2#5)) = true ∧ encodeInst (.simdFp (.cmeq .s4 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.simdFp (.cmeq .s4 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.simdFp (.shlV .s4 0#5 1#5 4)) = true ∧ encodeInst (.simdFp (.shlV .s4 0#5 1#5 4)) = some w ∧ decodeInst w = some (.simdFp (.shlV .s4 0#5 1#5 4))) ∧
    (∃ w, CanonicalInst (.simdFp (.cntV true 0#5 1#5)) = true ∧ encodeInst (.simdFp (.cntV true 0#5 1#5)) = some w ∧ decodeInst w = some (.simdFp (.cntV true 0#5 1#5))) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem witness_dataProcReg_families :
    (∃ w, CanonicalInst (.dataProcReg (.addShifted true 0#5 1#5 2#5 .lsl 0#6)) = true ∧ encodeInst (.dataProcReg (.addShifted true 0#5 1#5 2#5 .lsl 0#6)) = some w ∧ decodeInst w = some (.dataProcReg (.addShifted true 0#5 1#5 2#5 .lsl 0#6))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.andShifted true 0#5 1#5 2#5 .lsl 0#6)) = true ∧ encodeInst (.dataProcReg (.andShifted true 0#5 1#5 2#5 .lsl 0#6)) = some w ∧ decodeInst w = some (.dataProcReg (.andShifted true 0#5 1#5 2#5 .lsl 0#6))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.addExt true 0#5 1#5 2#5 .uxtw 0#3)) = true ∧ encodeInst (.dataProcReg (.addExt true 0#5 1#5 2#5 .uxtw 0#3)) = some w ∧ decodeInst w = some (.dataProcReg (.addExt true 0#5 1#5 2#5 .uxtw 0#3))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.adc true 0#5 1#5 2#5)) = true ∧ encodeInst (.dataProcReg (.adc true 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.dataProcReg (.adc true 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.csel true 0#5 1#5 2#5 .eq)) = true ∧ encodeInst (.dataProcReg (.csel true 0#5 1#5 2#5 .eq)) = some w ∧ decodeInst w = some (.dataProcReg (.csel true 0#5 1#5 2#5 .eq))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.madd true 0#5 1#5 2#5 3#5)) = true ∧ encodeInst (.dataProcReg (.madd true 0#5 1#5 2#5 3#5)) = some w ∧ decodeInst w = some (.dataProcReg (.madd true 0#5 1#5 2#5 3#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.udiv true 0#5 1#5 2#5)) = true ∧ encodeInst (.dataProcReg (.udiv true 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.dataProcReg (.udiv true 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.lslv true 0#5 1#5 2#5)) = true ∧ encodeInst (.dataProcReg (.lslv true 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.dataProcReg (.lslv true 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.crc32b 0#5 1#5 2#5)) = true ∧ encodeInst (.dataProcReg (.crc32b 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.dataProcReg (.crc32b 0#5 1#5 2#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.rbit true 0#5 1#5)) = true ∧ encodeInst (.dataProcReg (.rbit true 0#5 1#5)) = some w ∧ decodeInst w = some (.dataProcReg (.rbit true 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.clz true 0#5 1#5)) = true ∧ encodeInst (.dataProcReg (.clz true 0#5 1#5)) = some w ∧ decodeInst w = some (.dataProcReg (.clz true 0#5 1#5))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.rmif 0#5 0#6 1#4)) = true ∧ encodeInst (.dataProcReg (.rmif 0#5 0#6 1#4)) = some w ∧ decodeInst w = some (.dataProcReg (.rmif 0#5 0#6 1#4))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.ccmpReg true 0#5 1#5 .eq 0#4)) = true ∧ encodeInst (.dataProcReg (.ccmpReg true 0#5 1#5 .eq 0#4)) = some w ∧ decodeInst w = some (.dataProcReg (.ccmpReg true 0#5 1#5 .eq 0#4))) ∧
    (∃ w, CanonicalInst (.dataProcReg (.smax true 0#5 1#5 2#5)) = true ∧ encodeInst (.dataProcReg (.smax true 0#5 1#5 2#5)) = some w ∧ decodeInst w = some (.dataProcReg (.smax true 0#5 1#5 2#5))) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

end Arm64
