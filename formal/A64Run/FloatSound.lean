import A64Run.VecI
import A64Run.FloatMem
import A64Run.Fix

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def codeNz (x : BitVec 32) : Nzcv :=
  if x = 0#32 then Nzcv.ofBitVec 8#4 else if x = 1#32 then Nzcv.ofBitVec 6#4
  else if x = 2#32 then Nzcv.ofBitVec 2#4 else Nzcv.ofBitVec 3#4

theorem code_if (x : BitVec 32) :
    (if (x != 0#32) = true then (if (x != 1#32) = true then (if (x != 2#32) = true then Nzcv.ofBitVec 3#4
      else Nzcv.ofBitVec 2#4) else Nzcv.ofBitVec 6#4) else Nzcv.ofBitVec 8#4) = codeNz x := by
  unfold codeNz
  by_cases h0 : x = 0#32
  · subst h0; rfl
  · by_cases h1 : x = 1#32
    · subst h1; rfl
    · by_cases h2 : x = 2#32
      · subst h2; rfl
      · rw [ite_eq_left (bne_iff_ne.2 h0), ite_eq_left (bne_iff_ne.2 h1), ite_eq_left (bne_iff_ne.2 h2), ite_eq_right h0,
          ite_eq_right h1, ite_eq_right h2]

theorem cmpFl_ev (ρ : Env) (e : E) : (cmpFl e).ev ρ = codeNz (e.ev ρ .w) := code_if (e.ev ρ .w)

theorem nz_four (p : Arm64.FpPrec) (sig fz : Bool) (a b : BitVec 64) :
    (Arm64.fpCompare p sig a b fz).1 = ⟨true, false, false, false⟩ ∨ (Arm64.fpCompare p sig a b fz).1 = ⟨false, true, true, false⟩ ∨
    (Arm64.fpCompare p sig a b fz).1 = ⟨false, false, true, false⟩ ∨ (Arm64.fpCompare p sig a b fz).1 = ⟨false, false, true, true⟩ := by
  unfold Arm64.fpCompare
  generalize Arm64.fpFlushInput p fz a = x
  generalize Arm64.fpFlushInput p fz b = y
  obtain ⟨a, _⟩ := x
  obtain ⟨b, _⟩ := y
  dsimp only
  split
  · exact .inr (.inr (.inr rfl))
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))

theorem nz_sig (p : Arm64.FpPrec) (sig fz : Bool) (a b : BitVec 64) :
    (Arm64.fpCompare p sig a b fz).1 = (Arm64.fpCompare p false a b fz).1 := by
  unfold Arm64.fpCompare
  generalize Arm64.fpFlushInput p fz a = x
  generalize Arm64.fpFlushInput p fz b = y
  obtain ⟨a, _⟩ := x
  obtain ⟨b, _⟩ := y
  dsimp only
  split <;> rfl

theorem code_ok (sig : Bool) (a b : BitVec 64) :
    let f := (Arm64.fpCompare .f64 sig a b false).1
    (⟨f.n, f.z, f.c, f.v⟩ : Nzcv) = codeNz (fcmp64 a b) := by
  unfold fcmp64
  rw [nz_sig]
  rcases nz_four .f64 false false a b with h | h | h | h <;> rw [h] <;> rfl

theorem trap_none (s : State) : Arm64.fpSimdTrap? (toArch s) = none := by
  have h : Arm64.cpacrFpen (toArch s) = 3#2 := by
    show BitVec.extractLsb' 20 2 (0x300000#64) = 3#2
    decide
  have he : (toArch s).pstate.el = .el0 := rfl
  simp only [Arm64.fpSimdTrap?, h, he, beq_self_eq_true, ite_true]

theorem dn_ok (s : State) : Arm64.fpcrDn (toArch s) = false := by
  show (0#32).getLsbD 25 = false
  decide

theorem rm_ok (s : State) : Arm64.fpcrRMode (toArch s) = 0#2 := by
  show BitVec.extractLsb' 22 2 (0#32) = 0#2
  decide

theorem fz_ok (s : State) : Arm64.fpcrFz (toArch s) .f64 = false := by
  show (0#32).getLsbD 24 = false
  decide

theorem readD (s : State) (r : Reg) : Arm64.readFpScalar (toArch s) .f64 r = (vreg s r).setWidth 64 := by
  show (vreg s r).extractLsb' 0 64 &&& 0xffffffffffffffff#64 = _
  rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem readX (s : State) (r : Reg) : Arm64.readGpr64 (toArch s) r = gpr s r.toNat := rfl

theorem readW (s : State) (r : Reg) : Arm64.readGpr32 (toArch s) r = (gpr s r.toNat).setWidth 32 := by
  show (gpr s r.toNat).extractLsb' 0 32 = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

theorem out_d (s : State) (r : Reg) (x : BitVec 64) (q : BitVec 32) :
    ofArch s { { Arm64.writeFpScalar (toArch s) .f64 r x with fpsr := q } with pc := (toArch s).pc + 4#64 } = advance (putD s r x) := by
  have h : (x &&& 0xffffffffffffffff#64) = x := by
    rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
  unfold advance State.setPc putD ofArch Arm64.writeFpScalar Arm64.writeVreg
  simp only [toArch, State.mk.injEq, true_and, and_true, Arm64.FpPrec.widthMask, h]
  funext i
  by_cases hi : i.val = r.toNat
  · rw [ite_eq_left hi]
    exact ite_eq_left (beq_iff_eq.2 (Fin.ext hi))
  · rw [ite_eq_right hi]
    exact ite_eq_right (fun c => hi (congrArg Fin.val (beq_iff_eq.1 c)))

theorem out_x (s : State) (r : Reg) (x : BitVec 64) (q : BitVec 32) :
    ofArch s { { Arm64.writeGpr64 (toArch s) r x with fpsr := q } with pc := (toArch s).pc + 4#64 } =
      advance (s.writeGpr r .x x) := by
  unfold advance State.setPc State.writeGpr ofArch Arm64.writeGpr64
  by_cases hr : r.toNat < 31
  · rw [dite_eq_left hr, ite_eq_left hr]
    simp only [toArch, State.mk.injEq, and_true, State.maskWidth]
    funext i
    by_cases hi : i.val = r.toNat
    · rw [ite_eq_left hi]
      exact ite_eq_left (beq_iff_eq.2 (Fin.ext hi))
    · rw [ite_eq_right hi]
      exact ite_eq_right (fun c => hi (congrArg Fin.val (beq_iff_eq.1 c)))
  · rw [dite_eq_right hr, ite_eq_right hr]
    rfl

theorem out_f (s : State) (f : Arm64.Nzcv) (q : BitVec 32) :
    ofArch s { { Arm64.setNzcv (toArch s) f with fpsr := q } with pc := (toArch s).pc + 4#64 } =
      advance (s.setNzcv ⟨f.n, f.z, f.c, f.v⟩) := rfl

theorem fpsr_id (a : Arm64.ArchState) : { a with fpsr := a.fpsr } = a := rfl

theorem cond_ok (c : Arm64.Cond) (s : State) :
    Arm64.Cond.conditionHolds c (Arm64.getNzcv (toArch s)) = Nzcv.condHolds (condOf c) s.nzcv := by
  have h : Arm64.getNzcv (toArch s) = ⟨s.nzcv.n, s.nzcv.z, s.nzcv.c, s.nzcv.v⟩ := rfl
  rw [h]
  cases c <;> simp only [Arm64.Cond.conditionHolds, condOf, Nzcv.condHolds]
  rw [Bool.not_and, Bool.not_not]

def FSrc.ev (ρ : Env) : FSrc → BitVec 64
  | .atom e => e.ev ρ .x
  | .rhs r => r.ev ρ .x
  | .call w g as => zx w (fopT w g (argVals ρ as))

def effF (ρ : Env) (s : State) (x : BitVec 64) : FDst → State
  | .d r => putD s r x
  | .g r => s.writeGpr r .x x
  | .fl => s.setNzcv (codeNz (x.setWidth 32))
  | .cc c k => s.setNzcv (if c.ev ρ then codeNz (x.setWidth 32) else Nzcv.ofBitVec k)

theorem out_w (s : State) (r : Reg) (x : BitVec 32) (q : BitVec 32) :
    ofArch s { { Arm64.writeGpr32 (toArch s) r x with fpsr := q } with pc := (toArch s).pc + 4#64 } =
      advance (s.writeGpr r .x (x.setWidth 64)) := out_x s r (x.setWidth 64) q

theorem out_d' (s : State) (r : Reg) (x : BitVec 64) :
    ofArch s { Arm64.writeFpScalar (toArch s) .f64 r x with pc := (toArch s).pc + 4#64 } = advance (putD s r x) :=
  out_d s r x (toArch s).fpsr

theorem out_x' (s : State) (r : Reg) (x : BitVec 64) :
    ofArch s { Arm64.writeGpr64 (toArch s) r x with pc := (toArch s).pc + 4#64 } = advance (s.writeGpr r .x x) := by
  rw [← out_x s r x (toArch s).fpsr]
  unfold Arm64.writeGpr64
  split <;> rfl

theorem exec_of {s : State} {i : Arm64.SimdFpInst} {a : Arm64.ArchState} (h : Arm64.execSimdFp i (toArch s) = .ok a) :
    execFp s i = some (ofArch s a) := by
  unfold execFp
  rw [h]

theorem ex_d {s : State} {i : Arm64.SimdFpInst} {d : Reg} {x : BitVec 64}
    (h : ∃ y : BitVec 64 × Arm64.FpExceptions, Arm64.execSimdFp i (toArch s) =
      .ok { { Arm64.writeFpScalar (toArch s) .f64 d y.1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr y.2 } with
        pc := (toArch s).pc + 4#64 } ∧ y.1 = x) : execFp s i = some (advance (putD s d x)) := by
  obtain ⟨y, h, rfl⟩ := h
  rw [exec_of h, out_d]

theorem ex_g {s : State} {i : Arm64.SimdFpInst} {d : Reg} {x : BitVec 64}
    (h : ∃ y : BitVec 64 × Arm64.FpExceptions, Arm64.execSimdFp i (toArch s) =
      .ok { { Arm64.writeGpr64 (toArch s) d y.1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr y.2 } with
        pc := (toArch s).pc + 4#64 } ∧ y.1 = x) : execFp s i = some (advance (s.writeGpr d .x x)) := by
  obtain ⟨y, h, rfl⟩ := h
  rw [exec_of h, out_x]

theorem ex_w {s : State} {i : Arm64.SimdFpInst} {d : Reg} {x : BitVec 32}
    (h : ∃ y : BitVec 64 × Arm64.FpExceptions, Arm64.execSimdFp i (toArch s) =
      .ok { { Arm64.writeGpr32 (toArch s) d (y.1.extractLsb' 0 32) with fpsr := Arm64.mergeFpsr (toArch s).fpsr y.2 } with
        pc := (toArch s).pc + 4#64 } ∧ y.1.extractLsb' 0 32 = x) :
    execFp s i = some (advance (s.writeGpr d .x (x.setWidth 64))) := by
  obtain ⟨y, h, rfl⟩ := h
  rw [exec_of h, out_w]

theorem ex_f {s : State} {i : Arm64.SimdFpInst} {f : Nzcv}
    (h : ∃ y : Arm64.Nzcv × Arm64.FpExceptions, Arm64.execSimdFp i (toArch s) =
      .ok { { Arm64.setNzcv (toArch s) y.1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr y.2 } with
        pc := (toArch s).pc + 4#64 } ∧ (⟨y.1.n, y.1.z, y.1.c, y.1.v⟩ : Nzcv) = f) :
    execFp s i = some (advance (s.setNzcv f)) := by
  obtain ⟨y, h, rfl⟩ := h
  rw [exec_of h, out_f]

section exec

variable (s : State) (d n m a : Reg)

macro "fp_run" : tactic =>
  `(tactic| simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, ite_true, trap_none, dn_ok, rm_ok, fz_ok,
    readD, readX, readW, cond_ok])

theorem ex_add : execFp s (.fadd .f64 d n m) = some (advance (putD s d (fadd64 ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)))) :=
  ex_d ⟨Arm64.fpAdd .f64 false ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) 0#2 false, by
    fp_run, rfl⟩

theorem ex_sub : execFp s (.fsub .f64 d n m) = some (advance (putD s d (fsub64 ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)))) :=
  ex_d ⟨Arm64.fpSub .f64 false ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) 0#2 false, by
    fp_run, rfl⟩

theorem ex_mul : execFp s (.fmul .f64 d n m) = some (advance (putD s d (fmul64 ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)))) :=
  ex_d ⟨Arm64.fpMul .f64 false ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) 0#2 false, by
    fp_run, rfl⟩

theorem ex_div : execFp s (.fdiv .f64 d n m) = some (advance (putD s d (fdiv64 ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)))) :=
  ex_d ⟨Arm64.fpDiv .f64 false ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) 0#2 false, by
    fp_run, rfl⟩

theorem ex_nmul : execFp s (.fnmul .f64 d n m) = some (advance (putD s d (fnmul64 ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)))) :=
  ex_d ⟨Arm64.fpNmul .f64 false ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) 0#2 false, by
    fp_run, rfl⟩

theorem ex_madd : execFp s (.fmadd .f64 d n m a) = some (advance (putD s d (fmadd64 ((vreg s a).setWidth 64) ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)))) :=
  ex_d ⟨Arm64.fpMadd .f64 false ((vreg s a).setWidth 64) ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) 0#2 false, by
    fp_run, rfl⟩

theorem ex_sw : execFp s (.scvtf false .f64 d n) = some (advance (putD s d (f64_of_i32 ((gpr s n.toNat).setWidth 32)))) :=
  ex_d ⟨Arm64.fpFromSigned .f64 ((gpr s n.toNat).setWidth 32).toInt 0#2 false, by
    fp_run, rfl⟩

theorem ex_uw : execFp s (.ucvtf false .f64 d n) = some (advance (putD s d (f64_of_u32 ((gpr s n.toNat).setWidth 32)))) :=
  ex_d ⟨Arm64.fpFromUnsigned .f64 ((gpr s n.toNat).setWidth 32).toNat 0#2 false, by
    fp_run, rfl⟩

theorem ex_sx : execFp s (.scvtf true .f64 d n) = some (advance (putD s d (f64_of_i64 (gpr s n.toNat)))) :=
  ex_d ⟨Arm64.fpFromSigned .f64 (gpr s n.toNat).toInt 0#2 false, by
    fp_run, rfl⟩

theorem ex_ux : execFp s (.ucvtf true .f64 d n) = some (advance (putD s d (f64_of_u64 (gpr s n.toNat)))) :=
  ex_d ⟨Arm64.fpFromUnsigned .f64 (gpr s n.toNat).toNat 0#2 false, by
    fp_run, rfl⟩

theorem ex_zsx : execFp s (.fcvtzs true .f64 d n) = some (advance (s.writeGpr d .x (f64_to_i64 ((vreg s n).setWidth 64)))) :=
  ex_g ⟨Arm64.fpToIntTrunc .f64 ((vreg s n).setWidth 64) 64 true false, by
    fp_run, rfl⟩

theorem ex_zux : execFp s (.fcvtzu true .f64 d n) = some (advance (s.writeGpr d .x (f64_to_u64 ((vreg s n).setWidth 64)))) :=
  ex_g ⟨Arm64.fpToIntTrunc .f64 ((vreg s n).setWidth 64) 64 false false, by
    fp_run, rfl⟩

theorem ex_zsw : execFp s (.fcvtzs false .f64 d n) = some (advance (s.writeGpr d .x ((f64_to_i32 ((vreg s n).setWidth 64)).setWidth 64))) :=
  ex_w ⟨Arm64.fpToIntTrunc .f64 ((vreg s n).setWidth 64) 32 true false, by
    fp_run, rfl⟩

theorem ex_zuw : execFp s (.fcvtzu false .f64 d n) = some (advance (s.writeGpr d .x ((f64_to_u32 ((vreg s n).setWidth 64)).setWidth 64))) :=
  ex_w ⟨Arm64.fpToIntTrunc .f64 ((vreg s n).setWidth 64) 32 false false, by
    fp_run, rfl⟩

theorem ex_cmp (z sig : Bool) : execFp s (.fcmp .f64 n m z sig) = some (advance (s.setNzcv (codeNz
    (fcmp64 ((vreg s n).setWidth 64) (if z then 0#64 else (vreg s m).setWidth 64))))) :=
  ex_f ⟨Arm64.fpCompare .f64 sig ((vreg s n).setWidth 64) (if z then 0#64 else (vreg s m).setWidth 64) false, by
    fp_run
    rw [show Arm64.FpPrec.posZero .f64 = 0#64 from rfl], code_ok _ _ _⟩

theorem ex_ccmp (k : BitVec 4) (c : Arm64.Cond) (sig : Bool) : execFp s (.fccmp .f64 n m k c sig) =
    some (advance (s.setNzcv (if Nzcv.condHolds (condOf c) s.nzcv then codeNz
      (fcmp64 ((vreg s n).setWidth 64) ((vreg s m).setWidth 64)) else Nzcv.ofBitVec k))) := by
  by_cases hc : Nzcv.condHolds (condOf c) s.nzcv = true
  · rw [ite_eq_left hc]
    refine ex_f ⟨Arm64.fpCompare .f64 sig ((vreg s n).setWidth 64) ((vreg s m).setWidth 64) false, ?_, code_ok _ _ _⟩
    fp_run
    rw [ite_eq_left hc]
  · rw [ite_eq_right hc]
    rw [exec_of (a := { Arm64.setNzcv (toArch s) (Arm64.Nzcv.fromBitVec4 k) with pc := (toArch s).pc + 4#64 })]
    · rfl
    · fp_run
      rw [ite_eq_right hc]

theorem ex_csel (c : Arm64.Cond) : execFp s (.fcsel .f64 d n m c) =
    some (advance (putD s d (if Nzcv.condHolds (condOf c) s.nzcv then (vreg s n).setWidth 64 else (vreg s m).setWidth 64))) := by
  rw [← out_d']
  apply exec_of
  fp_run

theorem ex_neg : execFp s (.fneg .f64 d n) = some (advance (putD s d ((vreg s n).setWidth 64 ^^^ 0x8000000000000000#64))) := by
  have h (x : BitVec 64) : Arm64.fpNeg .f64 x = x ^^^ 0x8000000000000000#64 := by
    unfold Arm64.fpNeg
    rw [show Arm64.FpPrec.widthMask .f64 = BitVec.allOnes 64 from by decide, BitVec.and_allOnes,
      show Arm64.FpPrec.signBitMask .f64 = 0x8000000000000000#64 from by decide]
  rw [← out_d', ← h]
  apply exec_of
  fp_run

theorem ex_abs : execFp s (.fabs .f64 d n) = some (advance (putD s d ((vreg s n).setWidth 64 &&& 0x7fffffffffffffff#64))) := by
  have h (x : BitVec 64) : Arm64.fpAbs .f64 x = x &&& 0x7fffffffffffffff#64 := by
    unfold Arm64.fpAbs
    rw [show Arm64.FpPrec.widthMask .f64 = BitVec.allOnes 64 from by decide, BitVec.and_allOnes,
      show ~~~Arm64.FpPrec.signBitMask .f64 = 0x7fffffffffffffff#64 from by decide]
  rw [← out_d', ← h]
  apply exec_of
  fp_run

theorem ex_mov : execFp s (.fmovReg .f64 d n) = some (advance (putD s d ((vreg s n).setWidth 64))) := by
  rw [← out_d']
  apply exec_of
  fp_run

theorem ex_imm (k : BitVec 8) : execFp s (.fmovImm .f64 d k) = some (advance (putD s d (Arm64.fpExpandImm .f64 k))) := by
  rw [← out_d']
  apply exec_of
  fp_run

theorem ex_dx : execFp s (.fmovGpr .dFromX d n) = some (advance (putD s d (gpr s n.toNat))) := by
  rw [← out_d']
  apply exec_of
  fp_run

theorem ex_xd : execFp s (.fmovGpr .xFromD d n) = some (advance (s.writeGpr d .x ((vreg s n).setWidth 64))) := by
  rw [← out_x']
  apply exec_of
  fp_run

end exec

theorem ev_w (ρ : Env) (e : E) {x : BitVec 32} (h : x.setWidth 64 = zx .w (e.ev ρ .w)) : x = e.ev ρ .w := by
  have h1 := congrArg (of64 .w) h
  rw [of64_zx] at h1
  rw [← h1]
  exact (of64_zx .w x).symm

theorem readGpr_x {s : State} {n : Reg} {v : BitVec 64} (h : s.readGpr n .x = v) : gpr s n.toNat = v := by
  rw [← h, readGpr_eq]
  rfl

theorem readGpr_w {s : State} {n : Reg} {ρ : Env} {e : E} (h : s.readGpr n .w = zx .w (e.ev ρ .w)) :
    (gpr s n.toNat).setWidth 32 = e.ev ρ .w := by
  refine ev_w ρ e ?_
  rw [← h, readGpr_eq]
  rfl

theorem floatV_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hc : Core u ρ s0 st s rbase) {i : Arm64.SimdFpInst}
    {src : FSrc} {t : FDst} (h : floatV (rdE st) (rdD st) (known st.fl) i = some (src, t)) :
    execFp s i = some (advance (effF ρ s (src.ev ρ) t)) := by
  have D {r : Reg} {e : E} (h : rdD st r = some e) := rdD_ok hc.vec h
  have X {r : Reg} {e : E} (h : rdE st r .x = some e) : gpr s r.toNat = e.ev ρ .x := readGpr_x (rdE_ok hc.regs h)
  have W {r : Reg} {e : E} (h : rdE st r .w = some e) : (gpr s r.toNat).setWidth 32 = e.ev ρ .w := readGpr_w (rdE_ok hc.regs h)
  have K {c : Cond} {g : Cnd} (h : known st.fl c = some g) := known_ok hc.fl h
  unfold floatV at h
  split at h <;>
    simp only [call2, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq, reduceCtorEq] at h
  · obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [ex_add, D ha, D hb]; rfl
  · obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [ex_sub, D ha, D hb]; rfl
  · obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [ex_mul, D ha, D hb]; rfl
  · obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [ex_div, D ha, D hb]; rfl
  · obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [ex_nmul, D ha, D hb]; rfl
  · obtain ⟨a, ha, b, hb, c, hc, rfl, rfl⟩ := h
    rw [ex_madd, D ha, D hb, D hc]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_sw, W ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_uw, W ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_sx, X ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_ux, X ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_zsx, D ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_zux, D ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_zsw, D ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_zuw, D ha]; rfl
  · rename_i n m z q
    obtain ⟨a, ha, b, hb, rfl, rfl⟩ := h
    rw [ex_cmp, D ha]
    have hz : (if z then 0#64 else (vreg s m).setWidth 64) = b.ev ρ .x := by
      cases z
      · exact D hb
      · cases hb; rfl
    rw [hz]
    show _ = some (advance (s.setNzcv (codeNz ((zx .w (fcmp64 (a.ev ρ .x) (b.ev ρ .x))).setWidth 32))))
    rw [show (zx .w (fcmp64 (a.ev ρ .x) (b.ev ρ .x))).setWidth 32 = fcmp64 (a.ev ρ .x) (b.ev ρ .x) from of64_zx .w _]
  · rename_i n m k c q
    obtain ⟨a, ha, b, hb, g, hg, rfl, rfl⟩ := h
    rw [ex_ccmp, D ha, D hb, ← K hg]
    show _ = some (advance (s.setNzcv (if g.ev ρ then codeNz ((zx .w (fcmp64 (a.ev ρ .x) (b.ev ρ .x))).setWidth 32) else _)))
    rw [show (zx .w (fcmp64 (a.ev ρ .x) (b.ev ρ .x))).setWidth 32 = fcmp64 (a.ev ρ .x) (b.ev ρ .x) from of64_zx .w _]
  · obtain ⟨a, ha, b, hb, g, hg, rfl, rfl⟩ := h
    rw [ex_csel, D ha, D hb, ← K hg]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_neg, D ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_abs, D ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_mov, D ha]; rfl
  · rename_i d k
    obtain ⟨rfl, rfl⟩ := h
    rw [ex_imm]
    show _ = some (advance (putD s d (BitVec.ofNat 64 (Arm64.fpExpandImm .f64 k).toNat)))
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_dx, X ha]; rfl
  · obtain ⟨a, ha, rfl, rfl⟩ := h
    rw [ex_xd, D ha]; rfl

theorem floatV_cc {st : St} {i : Arm64.SimdFpInst} {src : FSrc} {c : Cnd} {k : BitVec 4}
    (h : floatV (rdE st) (rdD st) (known st.fl) i = some (src, .cc c k)) : ∃ c', known st.fl c' = some c := by
  unfold floatV at h
  split at h <;>
    simp only [call2, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
      and_false, exists_false, FDst.cc.injEq] at h
  obtain ⟨a, ha, b, hb, g, hg, h1, h2, h3⟩ := h
  exact ⟨_, h2 ▸ hg⟩

theorem floatV_op {rg : Reg → Width → Option E} {rd : Reg → Option E} {kn : Cond → Option Cnd} {i : Arm64.SimdFpInst} {v : Width}
    {g : Nat} {as : List (Width × E)} {t : FDst} (h : floatV rg rd kn i = some (.call v g as, t)) : ∃ j, g = fbase + j := by
  unfold floatV at h
  split at h <;>
    simp only [call2, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
      false_and, and_false, exists_false, FSrc.call.injEq] at h
  all_goals
    first
    | obtain ⟨_, _, ⟨_, rfl, _⟩, _⟩ := h; exact ⟨_, rfl⟩
    | obtain ⟨_, _, _, _, ⟨_, rfl, _⟩, _⟩ := h; exact ⟨_, rfl⟩
    | obtain ⟨_, _, _, _, _, _, ⟨_, rfl, _⟩, _⟩ := h; exact ⟨_, rfl⟩

theorem effF_pc (ρ : Env) (s : State) (x : BitVec 64) (t : FDst) : (effF ρ s x t).pc = s.pc := by
  cases t with
  | g r => exact write_pc _ _ _ _
  | _ => rfl

theorem effF_congr {ρ ρ' : Env} (s : State) (x : BitVec 64) {t : FDst} (h : ∀ c k, t = .cc c k → c.ev ρ' = c.ev ρ) :
    effF ρ' s x t = effF ρ s x t := by
  cases t with
  | cc c k =>
    show s.setNzcv (if c.ev ρ' then _ else _) = s.setNzcv (if c.ev ρ then _ else _)
    rw [h c k rfl]
  | _ => rfl

theorem putF_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hc : Core u ρ s0 st s rbase) {e : E} {x : BitVec 64} (n : Nat)
    (t : FDst) (hx : x = e.ev ρ .x ∧ x.setWidth 32 = e.ev ρ .w) :
    Core u ρ s0 (putF { st with n := n } e t) (effF ρ s x t) rbase := by
  cases t with
  | d r =>
    exact hc.of_same (regs_vec hc.regs r fun _ => rfl) hc.fl (hc.vec.set r (fun r' => rfl) (dRV_ok hx.1)) hc.sp hc.spLe rfl rfl
  | g r =>
    refine hc.of_same (regs_put (x := x) hc.regs (fun _ => hx) fun k => ?_) ?_ (hc.vec.put (write_vregs _ _ _ _) _ _)
      ((write_sp _ _ _ _).trans hc.sp) hc.spLe (write_mem _ _ _ _) rfl
    · show gpr (s.writeGpr r .x x) k = _
      rw [gpr_write]
      rfl
    · intro c g hg
      show g.ev ρ = Nzcv.condHolds c (s.writeGpr r .x x).nzcv
      rw [write_nzcv]
      exact hc.fl c g hg
  | fl =>
    refine hc.of_same hc.regs (flags_of (fun _ => ?_) nofun) hc.vec hc.sp hc.spLe rfl rfl
    show codeNz (x.setWidth 32) = (cmpFl e).ev ρ
    rw [cmpFl_ev, hx.2]
  | cc c k =>
    refine hc.of_same hc.regs (flags_of (fun _ => ?_) nofun) hc.vec hc.sp hc.spLe rfl rfl
    show (if c.ev ρ then codeNz (x.setWidth 32) else Nzcv.ofBitVec k) = if c.ev ρ then (cmpFl e).ev ρ else Nzcv.ofBitVec k
    rw [cmpFl_ev, hx.2]

theorem putF_n (st : St) (e : E) (t : FDst) : (putF st e t).n = st.n := by cases t <;> rfl

theorem floatI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {C : Calls} (hf : FloatOk C) {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} (h : floatI pc w st k = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    ∃ s', (decodeFp w).bind (execFp s) = some (advance s') ∧ s'.pc = s.pc ∧ ∃ st' ρ' p', k st' = .ok p' ∧ Rel u s0 ρ' st' m s' rbase ∧
      ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = p'.run C F st'.n ρ' m := by
  unfold floatI at h
  split at h
  · cases h
  rename_i i hi
  rw [hi, Option.bind_some]
  have hcore := hr.core ρ (Agree.refl _ _)
  have mem (x : BitVec 64) (t : FDst) : (effF ρ s x t).mem = s.mem := by
    cases t with
    | g r => exact write_mem _ _ _ _
    | _ => rfl
  have cong {src : FSrc} {t : FDst} (hv : floatV (rdE st) (rdD st) (known st.fl) i = some (src, t)) {ρ' : Env}
      (hc : Core u ρ' s0 st s rbase) (x : BitVec 64) : effF ρ' s x t = effF ρ s x t := by
    refine effF_congr s x fun c k' ht => ?_
    subst ht
    obtain ⟨c', hc'⟩ := floatV_cc hv
    rw [known_ok hc.fl hc', known_ok hcore.fl hc']
  have fresh {src : FSrc} {t : FDst} (hv : floatV (rdE st) (rdD st) (known st.fl) i = some (src, t)) {v : Width}
      {x : BitVec v.bits} (hx : zx v x = src.ev ρ) :
      Rel u s0 (ρ.set st.n (Val.mk v x)) (putF { st with n := st.n + 1 } (.var v st.n) t) m (effF ρ s (src.ev ρ) t) rbase := by
    refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (mem _ _)⟩
    rw [putF_n] at hρ
    obtain ⟨hag, hn⟩ := Agree.set hρ
    have hc := hr.core ρ' hag
    rw [← cong hv hc]
    refine putF_ok hc _ _ ?_
    rw [← hx]
    exact var_ev hn
  split at h
  · cases h
  · rename_i e t hv
    split at h
    · rename_i ha
      refine ⟨_, floatV_ok hcore hv, effF_pc _ _ _ _, _, ρ, p, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem (mem _ _)⟩, fun F => ?_⟩
      · rw [putF_n] at hρ
        have hc := hr.core ρ' hρ
        have h1 := floatV_ok hcore hv
        rw [floatV_ok hc hv] at h1
        have h2 : effF ρ' s (e.ev ρ' .x) t = effF ρ s (e.ev ρ .x) t := by
          have h3 := Option.some.inj h1
          have h4 : (advance (effF ρ' s (e.ev ρ' .x) t)).setPc s.pc = (advance (effF ρ s (e.ev ρ .x) t)).setPc s.pc :=
            congrArg (fun a => a.setPc s.pc) h3
          have h5 (a : State) (hp : a.pc = s.pc) : (advance a).setPc s.pc = a := by
            rw [← hp]
            rfl
          exact (h5 _ (effF_pc _ _ _ _)).symm.trans (h4.trans (h5 _ (effF_pc _ _ _ _)))
        show Core u ρ' s0 _ (effF ρ s (e.ev ρ .x) t) rbase
        rw [← h2]
        exact putF_ok hc st.n t (atom_ev ha _ rfl)
      · rw [putF_n]
    · cases h
  · rename_i r t hv
    obtain ⟨q, hq, rfl⟩ := map_ok h
    refine ⟨_, floatV_ok hcore hv, effF_pc _ _ _ _, _, _, q, hq, fresh hv (v := .x) rfl, fun F => ?_⟩
    rw [putF_n]
    rfl
  · rename_i v g as t hv
    obtain ⟨q, hq, rfl⟩ := map_ok h
    obtain ⟨j, rfl⟩ := floatV_op hv
    refine ⟨_, floatV_ok hcore hv, effF_pc _ _ _ _, _, _, q, hq, fresh hv (v := v) rfl, fun F => ?_⟩
    rw [putF_n]
    show q.run C F (st.n + 1) (ρ.set st.n (Val.mk v (onTop (C.t v (fbase + j) (argVals ρ as))))) m = _
    rw [onTop_eq, Nat.add_comm fbase j, hf v j _]

theorem fixI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {C : Calls} (hf : FloatOk C) {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} {rd rn : Reg} {j : Nat} (h : fixI pc w st k rd rn j = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    ∃ s', execV s (.fix rd rn j) = some (advance s') ∧ s'.pc = s.pc ∧ ∃ st' ρ' p', k st' = .ok p' ∧ Rel u s0 ρ' st' m s' rbase ∧
      ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = p'.run C F st'.n ρ' m := by
  unfold fixI at h
  split at h
  · rename_i e he
    split at h
    · rename_i hj
      obtain ⟨q, hq, rfl⟩ := map_ok h
      have hcore := hr.core ρ (Agree.refl _ _)
      obtain ⟨x, hx⟩ : ∃ x : BitVec 32, x = e.ev ρ .w := ⟨_, rfl⟩
      have hv : (s.readGpr rn .w).setWidth 32 = x := by
        rw [rdE_ok hcore.regs he, ← hx]
        exact BitVec.setWidth_setWidth_of_le _ (by decide)
      obtain ⟨a, ha⟩ : ∃ a, f64_of_u32 x = a := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, fixD j x = b := ⟨_, rfl⟩
      have hab : fmul64 a (BitVec.ofNat 64 (scaleLit j)) = b := by rw [← ha, ← hb, fix_ok hj]
      have hex : execV s (.fix rd rn j) = some (advance (putD s rd b)) := by
        rw [← hb, ← hv]
        rfl
      refine ⟨putD s rd b, hex, rfl, _, (ρ.set st.n (.x a)).set (st.n + 1) (.x b), q, hq,
        ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun F => ?_⟩
      · obtain ⟨h1, h2⟩ := Agree.set hρ
        obtain ⟨h3, h4⟩ := Agree.set h1
        have hc := hr.core ρ' h3
        exact hc.of_same (regs_vec hc.regs rd fun _ => rfl) hc.fl (hc.vec.set rd (fun _ => rfl)
          (dRV_ok (e := .var .x (st.n + 1)) (var_ev (w := .x) h2).1)) hc.sp hc.spLe rfl rfl
      · show q.run C F (st.n + 1 + 1) ((ρ.set st.n (Val.mk .x (onTop (C.t .x (fbase + 7) (argVals ρ [(.w, e)]))))).set (st.n + 1)
          (Val.mk .x (onTop (C.t .x (fbase + 2) (argVals (ρ.set st.n (Val.mk .x (onTop (C.t .x (fbase + 7) (argVals ρ [(.w, e)]))))) [(.x, .var .x st.n), (.x, .lit (scaleLit j))]))))) m = _
        have e1 : C.t .x (fbase + 7) (argVals ρ [(.w, e)]) = a := by
          rw [Nat.add_comm, hf .x 7 _, ← ha, hx]
          rfl
        rw [onTop_eq, onTop_eq, e1, Nat.add_comm fbase 2, hf .x 2 _]
        have e2 : fopT .x (2 + fbase) (argVals (ρ.set st.n (Val.mk .x a)) [(.x, .var .x st.n), (.x, .lit (scaleLit j))]) = b := by
          rw [← hab]
          show fmul64 ((E.var .x st.n).ev (ρ.set st.n (Val.mk .x a)) .x) _ = _
          rw [show (E.var .x st.n).ev (ρ.set st.n (Val.mk .x a)) .x = a from ((var_ev (w := .x) (Agree.set (Agree.refl _ _)).2).1).symm]
          rfl
        rw [e2]
        rfl
    · cases h
  · cases h

theorem maskI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {C : Calls} (hf : FloatOk C) {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} {gt : Bool} {rd rn rm : Reg} (h : maskI pc w st k gt rd rn rm = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    ∃ s', execV s (.mask gt rd rn rm) = some (advance s') ∧ s'.pc = s.pc ∧ ∃ st' ρ' p', k st' = .ok p' ∧ Rel u s0 ρ' st' m s' rbase ∧
      ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = p'.run C F st'.n ρ' m := by
  unfold maskI at h
  split at h
  · rename_i a b c ha hb hc
    obtain ⟨q, hq, rfl⟩ := map_ok h
    have hcore := hr.core ρ (Agree.refl _ _)
    obtain ⟨i, hi⟩ : ∃ i : BitVec 64, a.ev ρ .x = i := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : BitVec 64, b.ev ρ .x = j := ⟨_, rfl⟩
    have va := (rdD_ok hcore.vec ha).trans hi
    have vb := (rdD_ok hcore.vec hb).trans hj
    obtain ⟨y, hy⟩ : ∃ y : BitVec 32, fcmp64 i j = y := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, maskD gt i j = x := ⟨_, rfl⟩
    have h1 : (E.var .w st.n).ev (ρ.set st.n (Val.mk .w y)) .w = y := by
      have h2 := (var_ev (w := .w) (Agree.set (Agree.refl _ (ρ.set st.n (Val.mk .w y)))).2).2
      rw [← h2]
      exact of64_zx .w y
    have h2 : c.ev (ρ.set st.n (Val.mk .w y)) = Nzcv.condHolds (if gt then .gt else .ge) (codeNz y) :=
      flags_of (f := cmpFl (.var .w st.n)) (fun _ => by rw [cmpFl_ev, h1]) nofun _ c hc
    have h3 : (if c.ev (ρ.set st.n (Val.mk .w y)) then (0xffffffffffffffff#64) else 0#64) = x := by
      have h4 := code_ok false i j
      dsimp only at h4
      rw [h2, ← hy, ← h4, ← hx]
      unfold maskD
      cases gt
      · simp [Nzcv.condHolds]
      · simp [Nzcv.condHolds, Bool.and_comm]
    have hex : execV s (.mask gt rd rn rm) = some (advance (putD s rd x)) := by
      rw [← hx, ← va, ← vb]
      rfl
    refine ⟨putD s rd x, hex, rfl, _, (ρ.set st.n (.w y)).set (st.n + 1) (.x x), q, hq,
      ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun F => ?_⟩
    · obtain ⟨g1, g2⟩ := Agree.set hρ
      obtain ⟨g3, g4⟩ := Agree.set g1
      have hc := hr.core ρ' g3
      exact hc.of_same (regs_vec hc.regs rd fun _ => rfl) hc.fl (hc.vec.set rd (fun _ => rfl)
        (dRV_ok (e := .var .x (st.n + 1)) (var_ev (w := .x) g2).1)) hc.sp hc.spLe rfl rfl
    · have e1 : C.t .w (fbase + 2) (argVals ρ [(.x, a), (.x, b)]) = y := by
        rw [Nat.add_comm, hf .w 2 _, ← hy, ← hi, ← hj]
        rfl
      show q.run C F (st.n + 1 + 1) ((ρ.set st.n (Val.mk .w (onTop (C.t .w (fbase + 2) (argVals ρ [(.x, a), (.x, b)]))))).set (st.n + 1)
        (Val.mk .x ((Rhs.sel c (.lit 0xffffffffffffffff) (.lit 0)).ev (ρ.set st.n (Val.mk .w (onTop (C.t .w (fbase + 2) (argVals ρ [(.x, a), (.x, b)]))))) .x))) m = _
      rw [onTop_eq, e1]
      exact congrArg (fun v => q.run C F (st.n + 2) ((ρ.set st.n (.w y)).set (st.n + 1) (.x v)) m) h3
  · cases h

theorem next1_fp {s s' : State} {w : BitVec 32} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = none) (hm : decodeDM w = none) (hv : decodeV w = none) (hs : (decodeFp w).bind (execFp s) = some s') : runN 1 s = some s' := by
  have : isAligned s.pc 4 = true := by
    unfold isAligned
    rw [beq_iff_eq]
    exact ha
  have h1 : step s = .unmodeled w s := by
    simp only [step, this, Bool.not_true, Bool.false_eq_true, ite_false, hw, hd]
  cases hf : decodeFp w with
  | none =>
    rw [hf] at hs
    cases hs
  | some i =>
    rw [hf] at hs
    simp only [runN, next1, h1, execY, execX, hm, hv, hf, Option.bind_some] at hs ⊢
    simp only [hs, Option.bind_some]

end A64Run
