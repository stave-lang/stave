import X64Leaf.Sim.Goal

set_option autoImplicit false

namespace X64Leaf.Sim

open A64Leaf (SymExpr SymCond SymEnv SymWrite SymRead SymBin evalSymExpr evalSymCond evalSymBin evalSymUn
  evalSymCmp simpConst CanonIntsOk zextBv sextBv evalMulOv)

namespace ShiftSim

theorem trunc_trunc (wd : X64.Width) (v : BitVec 64) : X64.trunc wd (X64.trunc wd v) = X64.trunc wd v := by
  cases wd <;> simp [X64.trunc]

theorem trunc_sext (wd : X64.Width) (v : BitVec 64) : X64.trunc wd (X64.sext wd v) = X64.trunc wd v := by
  cases wd <;> simp only [X64.trunc, X64.sext]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
    grind

theorem mod_w (c : BitVec 64) : ((c.setWidth 32).setWidth 64).toNat % 32 = c.toNat % 32 := by
  simp only [BitVec.toNat_setWidth]; omega

theorem shift_value_q {op : X64.ShiftOp} {bop : SymBin} (v c : BitVec 64) (h : SymShift.plainOp op = some bop) :
    X64.trunc .q (evalSymBin bop .x (extV (SymShift.signedRead op .q) .q v) c) =
      X64.trunc .q (X64.Shift.res op .q v (c.toNat % 64)) := by
  cases op <;> cases h <;> rfl

theorem shift_value_d {op : X64.ShiftOp} {bop : SymBin} (v c : BitVec 64) (h : SymShift.plainOp op = some bop) :
    X64.trunc .d (evalSymBin bop .w (extV (SymShift.signedRead op .d) .d v) c) =
      X64.trunc .d (X64.Shift.res op .d v (c.toNat % 32)) := by
  have hn : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  cases op <;> cases h <;>
    simp only [evalSymBin, A64.State.maskWidth, mod_w, X64.Shift.res, X64.trunc, X64.sext, extV,
      SymShift.signedRead, Bool.false_eq_true, ite_false] <;>
    generalize c.toNat % 32 = n at hn ⊢ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] <;>
    grind

theorem shift_value_w {op : X64.ShiftOp} {bop : SymBin} (v c : BitVec 64) (h : SymShift.plainOp op = some bop) :
    X64.trunc .w (evalSymBin bop .w (extV (SymShift.signedRead op .w) .w v) c) =
      X64.trunc .w (X64.Shift.res op .w v (c.toNat % 32)) := by
  have hn : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  cases op <;> cases h <;>
    simp only [evalSymBin, A64.State.maskWidth, mod_w, X64.Shift.res, X64.trunc, X64.sext, extV,
      SymShift.signedRead, Bool.false_eq_true, ite_false, ite_true] <;>
    generalize c.toNat % 32 = n at hn ⊢ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] <;>
    grind

theorem shift_value_b {op : X64.ShiftOp} {bop : SymBin} (v c : BitVec 64) (h : SymShift.plainOp op = some bop) :
    X64.trunc .b (evalSymBin bop .w (extV (SymShift.signedRead op .b) .b v) c) =
      X64.trunc .b (X64.Shift.res op .b v (c.toNat % 32)) := by
  have hn : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  cases op <;> cases h <;>
    simp only [evalSymBin, A64.State.maskWidth, mod_w, X64.Shift.res, X64.trunc, X64.sext, extV,
      SymShift.signedRead, Bool.false_eq_true, ite_false, ite_true] <;>
    generalize c.toNat % 32 = n at hn ⊢ <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last] <;>
    grind

theorem shift_value {op : X64.ShiftOp} {bop : SymBin} (wd : X64.Width) (v c : BitVec 64)
    (h : SymShift.plainOp op = some bop) :
    X64.trunc wd (evalSymBin bop (SymShift.armW wd) (extV (SymShift.signedRead op wd) wd v) c) =
      X64.trunc wd (X64.Shift.res op wd v (c.toNat % X64.Shift.countMod wd)) := by
  cases wd
  · exact shift_value_b v c h
  · exact shift_value_w v c h
  · exact shift_value_d v c h
  · exact shift_value_q v c h

theorem sshr_last_32 (x : BitVec 32) :
    x.sshiftRight 31 = if x.getLsbD 31 then BitVec.allOnes 32 else 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; cases h : x.getLsbD 31 <;> simp [h]
  · have h1 : ¬ 31 + i < 32 := by omega
    have h2 : ¬ 32 ≤ i := by omega
    cases h : x.getLsbD 31 <;> simp only [h1, h2, h, hi, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero]

theorem sshr_last_64 (x : BitVec 64) :
    x.sshiftRight 63 = if x.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  by_cases h0 : i = 0
  · subst h0; cases h : x.getLsbD 63 <;> simp [h]
  · have h1 : ¬ 63 + i < 64 := by omega
    have h2 : ¬ 64 ≤ i := by omega
    cases h : x.getLsbD 63 <;> simp only [h1, h2, h, hi, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_and, ite_true, ite_false, Bool.false_eq_true, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero]

theorem sign_eval_d (a : BitVec 64) :
    evalSymBin .asr .w a (BitVec.ofNat 64 31) =
      ((if a.getLsbD 31 then BitVec.allOnes 32 else 0#32 : BitVec 32)).setWidth 64 := by
  have h : ((((BitVec.ofNat 64 31).setWidth 32).setWidth 64).toNat % 32) = 31 := by decide
  simp only [evalSymBin, A64.State.maskWidth, h, sshr_last_32]
  congr 2
  simp

theorem sign_eval_q (a : BitVec 64) :
    evalSymBin .asr .x a (BitVec.ofNat 64 63) = if a.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  have h : ((BitVec.ofNat 64 63).toNat % 64) = 63 := by decide
  simp only [evalSymBin, A64.State.maskWidth, h, sshr_last_64]

theorem sign_value (wd : X64.Width) (hw : SymShift.wide wd = true) (a : BitVec 64) :
    X64.trunc wd (evalSymBin .asr (SymShift.armW wd) a (BitVec.ofNat 64 (wd.bits - 1))) =
      X64.trunc wd (if X64.Shift.msb wd a then BitVec.allOnes 64 else 0#64) := by
  cases wd <;> first | cases hw | skip
  · change X64.trunc .d (evalSymBin .asr .w a (BitVec.ofNat 64 31)) =
      X64.trunc .d (if a.getLsbD 31 then BitVec.allOnes 64 else 0#64)
    rw [sign_eval_d]
    cases a.getLsbD 31 <;> decide
  · change X64.trunc .q (evalSymBin .asr .x a (BitVec.ofNat 64 63)) =
      X64.trunc .q (if a.getLsbD 63 then BitVec.allOnes 64 else 0#64)
    rw [sign_eval_q]

theorem trunc_d_mul (x y : BitVec 64) :
    X64.trunc .d (x * y) = X64.trunc .d (X64.trunc .d x * X64.trunc .d y) := by
  simp only [X64.trunc]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_mul]
  have h := Nat.mul_mod x.toNat y.toNat (2 ^ 32)
  have e1 : x.toNat * y.toNat % 2 ^ 64 % 2 ^ 32 = x.toNat * y.toNat % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
  have e2 : ∀ z : Nat, z % 2 ^ 32 % 2 ^ 64 = z % 2 ^ 32 := fun z => Nat.mod_eq_of_lt (by omega)
  have e3 : ∀ z : Nat, z % 2 ^ 64 % 2 ^ 32 = z % 2 ^ 32 := fun z => Nat.mod_mod_of_dvd _ (by decide)
  rw [e1, e2, e3, h]
  simp only [e2]

theorem mul_low_u (wd : X64.Width) (hw : SymShift.wide wd = true) (a b : BitVec 64) :
    X64.trunc wd (evalSymBin .mul (SymShift.armW wd) a b) = X64.trunc wd (X64.Shift.mulU wd a b).2.1 := by
  cases wd <;> first | cases hw | skip
  · simp only [evalSymBin, SymShift.armW, X64.Shift.mulU]
    change X64.trunc .d (X64.trunc .d (X64.trunc .d a * X64.trunc .d b)) = _
    rw [trunc_trunc]
    congr 1
  · simp only [evalSymBin, SymShift.armW, X64.Shift.mulU, X64.trunc, A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul]

theorem mul_low_s (wd : X64.Width) (hw : SymShift.wide wd = true) (a b : BitVec 64) :
    X64.trunc wd (evalSymBin .mul (SymShift.armW wd) a b) = X64.trunc wd (X64.Shift.mulS wd a b).2.1 := by
  have hz : ∀ x y : BitVec 64, BitVec.ofInt 64 (x.toInt * y.toInt) = x * y := fun x y => by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  cases wd <;> first | cases hw | skip
  · simp only [evalSymBin, SymShift.armW, X64.Shift.mulS, hz]
    change X64.trunc .d (X64.trunc .d (X64.trunc .d a * X64.trunc .d b)) = _
    rw [trunc_trunc, trunc_d_mul (X64.sext .d a), trunc_sext, trunc_sext, ← trunc_d_mul]
  · simp only [evalSymBin, SymShift.armW, X64.Shift.mulS, hz, X64.trunc, A64.State.maskWidth, X64.sext]

theorem mul_high_u (wd : X64.Width) (hw : SymShift.wide wd = true) (ρ : SymEnv) (a b : SymExpr) :
    X64.trunc wd (evalSymExpr ρ (SymShift.mulHigh false wd a b)) =
      X64.trunc wd (X64.Shift.mulU wd (evalSymExpr ρ a) (evalSymExpr ρ b)).1 := by
  cases wd <;> first | cases hw | skip
  · simp only [SymShift.mulHigh, evalSymExpr, X64.Shift.mulU, evalSymBin, A64.State.maskWidth]
    simp only [extE, Bool.false_eq_true, ite_false, eval_zextE]
    generalize evalSymExpr ρ a = x
    generalize evalSymExpr ρ b = y
    have hx : (X64.trunc .d x).toNat < 2 ^ 32 := by simp only [X64.trunc, BitVec.toNat_setWidth]; omega
    have hy : (X64.trunc .d y).toNat < 2 ^ 32 := by simp only [X64.trunc, BitVec.toNat_setWidth]; omega
    have hp : (X64.trunc .d x).toNat * (X64.trunc .d y).toNat < 2 ^ 64 := by
      have := Nat.mul_lt_mul'' hx hy; omega
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat, X64.Width.bits, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hp, show 32 % 2 ^ 64 % 64 = 32 by decide]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp)).symm
  · rfl

theorem mul_high_s (wd : X64.Width) (hw : SymShift.wide wd = true) (ρ : SymEnv) (a b : SymExpr) :
    X64.trunc wd (evalSymExpr ρ (SymShift.mulHigh true wd a b)) =
      X64.trunc wd (X64.Shift.mulS wd (evalSymExpr ρ a) (evalSymExpr ρ b)).1 := by
  have hz : ∀ x y : BitVec 64, x * y = BitVec.ofInt 64 (x.toInt * y.toInt) := fun x y => by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  cases wd <;> first | cases hw | skip
  · simp only [SymShift.mulHigh, evalSymExpr, X64.Shift.mulS, evalSymBin, A64.State.maskWidth]
    simp only [extE, ite_true, eval_sextE, hz]
    generalize (X64.sext .d (evalSymExpr ρ a)).toInt * (X64.sext .d (evalSymExpr ρ b)).toInt = p
    simp only [X64.trunc]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofInt,
      X64.Width.bits, Nat.shiftRight_eq_div_pow, show 32 % 2 ^ 64 % 64 = 32 by decide]
    omega
  · simp only [SymShift.mulHigh, evalSymExpr, X64.Shift.mulS, evalSymBin, X64.trunc, X64.sext, ite_true]
    generalize (evalSymExpr ρ a).toInt * (evalSymExpr ρ b).toInt = p
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, X64.Width.bits, Nat.shiftRight_eq_div_pow]
    omega

theorem fits_u (bits p : Nat) : decide (2 ^ bits ≤ p) = !(Ir.IT.mk false bits).fits (p : Int) := by
  have h : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by exact_mod_cast rfl
  have h1 := Nat.two_pow_pos bits
  rw [Bool.eq_iff_iff]
  simp only [Ir.IT.fits, Ir.IT.lo, Ir.IT.hi, Bool.false_eq_true, ite_false, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, ← h]
  omega

theorem over_u (wd : X64.Width) (hw : SymShift.wide wd = true) (a b : BitVec 64) :
    (X64.Shift.mulU wd a b).2.2 = evalMulOv false wd.bits a b := by
  cases wd <;> first | cases hw | skip
  · change decide (2 ^ 32 ≤ (X64.trunc .d a).toNat * (X64.trunc .d b).toNat) = _
    rw [fits_u, Int.natCast_mul]; rfl
  · change decide (2 ^ 64 ≤ a.toNat * b.toNat) = _
    rw [fits_u, Int.natCast_mul]; rfl

theorem over_s (wd : X64.Width) (hw : SymShift.wide wd = true) (a b : BitVec 64) :
    (X64.Shift.mulS wd a b).2.2 = evalMulOv true wd.bits a b := by
  cases wd <;> first | cases hw | skip
  · simp only [X64.Shift.mulS, evalMulOv, X64.Width.bits, sextBv, X64.sext]
    simp only [ite_true, show ¬(32 ≥ 64) by decide, ite_false, Ir.IT.fits, Ir.IT.lo, Ir.IT.hi]
    generalize (BitVec.signExtend 64 (BitVec.setWidth 32 a)).toInt * (BitVec.signExtend 64 (BitVec.setWidth 32 b)).toInt = p
    have h : (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofInt 64 p))).toInt = p.bmod (2 ^ 32) := by
      rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth, BitVec.toNat_ofInt]
      rw [Int.bmod_def, Int.bmod_def]; omega
    rw [h, Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Int.bmod_def]
    omega
  · simp only [X64.Shift.mulS, evalMulOv, X64.Width.bits, sextBv, X64.sext]
    simp only [ite_true, ge_iff_le, Nat.le_refl, Ir.IT.fits, Ir.IT.lo, Ir.IT.hi]
    generalize a.toInt * b.toInt = p
    rw [BitVec.toInt_ofInt, Bool.eq_iff_iff]
    simp only [bne_iff_ne, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Int.bmod_def]
    omega

theorem ofInt_low (z : Int) : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem trunc_ofInt (z : Int) : X64.trunc .d (BitVec.ofInt 64 z) = (BitVec.ofInt 32 z).setWidth 64 := by
  simp only [X64.trunc, ofInt_low]

theorem udiv_eval (w : A64.Width) (a b : BitVec 64) (h : (A64.State.maskWidth w b).toNat ≠ 0) :
    evalSymBin .udiv w a b = A64.State.maskWidth w
      (BitVec.ofNat 64 ((A64.State.maskWidth w a).toNat / (A64.State.maskWidth w b).toNat)) := by
  simp only [evalSymBin]
  rw [ite_eq_right (by simpa using h)]

theorem umod_eval (w : A64.Width) (a b : BitVec 64) (h : (A64.State.maskWidth w b).toNat ≠ 0) :
    evalSymBin .umod w a b = A64.State.maskWidth w
      (BitVec.ofNat 64 ((A64.State.maskWidth w a).toNat % (A64.State.maskWidth w b).toNat)) := by
  simp only [evalSymBin]
  rw [ite_eq_right (by simpa using h)]

theorem divU_ok (wd : X64.Width) (hw : SymShift.wide wd = true) (a b : BitVec 64)
    (hb : X64.trunc wd b ≠ 0#64) :
    ∃ q r, X64.Shift.divU wd (X64.trunc wd a).toNat (X64.trunc wd b) = some (q, r) ∧
      X64.trunc wd (evalSymBin .udiv (SymShift.armW wd) a b) = X64.trunc wd q ∧
      X64.trunc wd (evalSymBin .umod (SymShift.armW wd) a b) = X64.trunc wd r := by
  have hd : (X64.trunc wd b).toNat ≠ 0 := fun h => hb (BitVec.eq_of_toNat_eq h)
  have hlt : (X64.trunc wd a).toNat < 2 ^ wd.bits := by
    cases wd <;> first | cases hw | skip
    · simp only [X64.trunc, BitVec.toNat_setWidth, X64.Width.bits]; omega
    · exact (X64.trunc .q a).isLt
  have hq : ¬ 2 ^ wd.bits ≤ (X64.trunc wd a).toNat / (X64.trunc wd b).toNat := by
    have := Nat.div_le_self (X64.trunc wd a).toNat (X64.trunc wd b).toNat
    omega
  refine ⟨BitVec.ofNat 64 ((X64.trunc wd a).toNat / (X64.trunc wd b).toNat),
    BitVec.ofNat 64 ((X64.trunc wd a).toNat % (X64.trunc wd b).toNat), ?_, ?_, ?_⟩
  · unfold X64.Shift.divU
    simp only [trunc_trunc]
    rw [ite_eq_right hd, ite_eq_right hq]
  · cases wd <;> first | cases hw | skip
    · exact (congrArg (X64.trunc .d) (udiv_eval .w a b hd)).trans (trunc_trunc .d _)
    · exact udiv_eval .x a b hd
  · cases wd <;> first | cases hw | skip
    · exact (congrArg (X64.trunc .d) (umod_eval .w a b hd)).trans (trunc_trunc .d _)
    · exact umod_eval .x a b hd

theorem tdiv_range (x d : Int) (m : Nat) (h1 : -(m : Int) ≤ x) (h2 : x < m) (hd : d ≠ 0)
    (hn : ¬ (x = -(m : Int) ∧ d = -1)) : -(m : Int) ≤ x.tdiv d ∧ x.tdiv d < m := by
  have ha : (x.tdiv d).natAbs = x.natAbs / d.natAbs := Int.natAbs_tdiv x d
  by_cases hd1 : d = 1
  · subst hd1; rw [Int.tdiv_one]; omega
  · by_cases hd2 : d = -1
    · subst hd2; rw [Int.tdiv_neg, Int.tdiv_one]; omega
    · have h2' : 2 ≤ d.natAbs := by omega
      have h3 : x.natAbs / d.natAbs ≤ x.natAbs / 2 := Nat.div_le_div_left h2' (by decide)
      omega

theorem wide_d (x : BitVec 32) :
    (BitVec.ofNat 64 ((if x.getLsbD 31 then BitVec.allOnes 32 else 0#32 : BitVec 32).toNat * 2 ^ 32 + x.toNat)).toInt =
      x.toInt := by
  rw [BitVec.toInt_ofNat', BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last]
  have hx := x.isLt
  cases x.getLsbD (32 - 1) <;> simp [Int.bmod_def] <;> omega

theorem wide_q (x : BitVec 64) :
    (BitVec.ofNat 128 ((if x.getLsbD 63 then BitVec.allOnes 64 else 0#64 : BitVec 64).toNat * 2 ^ 64 + x.toNat)).toInt =
      x.toInt := by
  rw [BitVec.toInt_ofNat', BitVec.toInt_eq_msb_cond, BitVec.msb_eq_getLsbD_last]
  have hx := x.isLt
  cases x.getLsbD (64 - 1) <;> simp [Int.bmod_def] <;> omega

theorem sext_d_toInt (v : BitVec 64) : (X64.sext .d v).toInt = (v.setWidth 32).toInt :=
  BitVec.toInt_signExtend_of_le (by decide)

theorem mask_low (v : BitVec 64) : (A64.State.maskWidth .w v).setWidth 32 = v.setWidth 32 := by
  simp [A64.State.maskWidth]

theorem divS_core (wd : X64.Width) (n : Nat) (b : BitVec 64) (x d : Int)
    (hx : (BitVec.ofNat (2 * wd.bits) n).toInt = x) (hb : (X64.sext wd b).toInt = d) (hd : d ≠ 0)
    (h1 : -(2 ^ (wd.bits - 1)) ≤ x.tdiv d) (h2 : x.tdiv d < 2 ^ (wd.bits - 1)) :
    X64.Shift.divS wd n b = some (BitVec.ofInt 64 (x.tdiv d), BitVec.ofInt 64 (x.tmod d)) := by
  subst hx hb
  unfold X64.Shift.divS
  dsimp only
  rw [ite_eq_right hd, ite_eq_right]
  rintro (h | h)
  · exact absurd h (Int.not_lt.mpr h1)
  · exact absurd h (Int.not_le.mpr h2)

theorem divS_ok_d (a b : BitVec 64) (n : Nat)
    (hn : (BitVec.ofNat 64 n).toInt = (a.setWidth 32).toInt) (hb : b.setWidth 32 ≠ 0#32)
    (hq : ¬ (a.setWidth 32 = 0x80000000#32 ∧ b.setWidth 32 = -1#32)) :
    ∃ q r, X64.Shift.divS .d n (X64.trunc .d b) = some (q, r) ∧
      X64.trunc .d (evalSymBin .sdiv .w a b) = X64.trunc .d q ∧
      X64.trunc .d (evalSymBin .smod .w a b) = X64.trunc .d r := by
  have hs : (X64.sext .d (X64.trunc .d b)).toInt = (b.setWidth 32).toInt := by
    rw [sext_d_toInt]; simp [X64.trunc]
  have hd : (b.setWidth 32).toInt ≠ 0 := fun h => hb (BitVec.eq_of_toInt_eq (by simpa using h))
  have h1 := BitVec.le_toInt (a.setWidth 32)
  have h2 := BitVec.toInt_lt (x := a.setWidth 32)
  have hr := tdiv_range (a.setWidth 32).toInt (b.setWidth 32).toInt (2 ^ 31) (by simpa using h1) (by simpa using h2) hd
    (fun h => hq ⟨BitVec.eq_of_toInt_eq (by rw [h.1]; decide), BitVec.eq_of_toInt_eq (by rw [h.2]; decide)⟩)
  refine ⟨_, _, divS_core .d n _ _ _ hn hs hd hr.1 hr.2, ?_, ?_⟩
  · simp only [evalSymBin, mask_low]
    rw [ite_eq_right (by simpa using hd), trunc_ofInt]
    simp [X64.trunc]
  · simp only [evalSymBin, mask_low]
    rw [ite_eq_right (by simpa using hd), trunc_ofInt]
    simp [X64.trunc]

theorem divS_ok_q (a b : BitVec 64) (n : Nat) (hn : (BitVec.ofNat 128 n).toInt = a.toInt) (hb : b ≠ 0#64)
    (hq : ¬ (a = 0x8000000000000000#64 ∧ b = -1#64)) :
    ∃ q r, X64.Shift.divS .q n b = some (q, r) ∧
      evalSymBin .sdiv .x a b = q ∧ evalSymBin .smod .x a b = r := by
  have hd : b.toInt ≠ 0 := fun h => hb (BitVec.eq_of_toInt_eq (by simpa using h))
  have h1 := BitVec.le_toInt a
  have h2 := BitVec.toInt_lt (x := a)
  have hr := tdiv_range a.toInt b.toInt (2 ^ 63) (by simpa using h1) (by simpa using h2) hd
    (fun h => hq ⟨BitVec.eq_of_toInt_eq (by rw [h.1]; decide), BitVec.eq_of_toInt_eq (by rw [h.2]; decide)⟩)
  have hc : ¬ ((b.toInt == 0) = true) := by simpa using hd
  exact ⟨_, _, divS_core .q n b _ _ hn rfl hd hr.1 hr.2, ite_eq_right hc, ite_eq_right hc⟩

theorem sext_small (k : Nat) (h0 : 0 < k) (hk : k ≤ 32) (v : BitVec 64) :
    X64.sext .d (sextBv k v) = sextBv k v := by
  have hk' : ¬ k ≥ 64 := by omega
  simp only [sextBv, hk', ite_false]
  have hx : ((v.setWidth k).signExtend 64).toInt = (v.setWidth k).toInt := BitVec.toInt_signExtend_of_le (by omega)
  have h1 := BitVec.le_toInt (v.setWidth k)
  have h2 := BitVec.toInt_lt (x := v.setWidth k)
  have hp : (2 : Int) ^ (k - 1) ≤ 2 ^ 31 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - 1 ≤ 31)
  apply BitVec.eq_of_toInt_eq
  rw [sext_d_toInt, BitVec.toInt_setWidth, hx]
  rw [BitVec.toInt_eq_toNat_cond] at hx
  rw [Int.bmod_def]
  split at hx <;> omega

theorem canon_sound {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (signed : Bool)
    (e : SymExpr) (h : SymShift.isCanon ci signed e = true) :
    (if signed then X64.sext .d (evalSymExpr ρ e) else X64.trunc .d (evalSymExpr ρ e)) = evalSymExpr ρ e := by
  unfold SymShift.isCanon at h
  split at h
  · rename_i c
    have := beq_iff_eq.mp h
    cases signed <;> simpa [evalSymExpr, X64.sext, X64.trunc] using this
  · rename_i k e'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, h0⟩, h32⟩ := h
    subst hs
    exact sext_small k h0 h32 (evalSymExpr ρ e')
  · have h1 := congrArg (evalSymExpr ρ) (beq_iff_eq.mp h)
    rw [A64Leaf.eval_simpCanon ρ ci hci, A64Leaf.eval_simpConst] at h1
    cases signed
    · exact h1
    · exact h1

theorem differs_sound {ρ : SymEnv} {path : SymCond} (hp : evalSymCond ρ path = true) (wd : A64.Width)
    (e : SymExpr) (v : BitVec 64) (h : SymShift.differs path wd e v = true) :
    match wd with
    | .x => evalSymExpr ρ e ≠ v
    | .w => (evalSymExpr ρ e).setWidth 32 ≠ v.setWidth 32 := by
  unfold SymShift.differs at h
  split at h
  · simpa [evalSymExpr] using h
  · simpa [evalSymExpr] using h
  · rcases Bool.or_eq_true _ _ ▸ h with h | h
    · have := A64Leaf.entails_sound _ _ h ρ hp
      cases wd <;> simpa [evalSymCond, evalSymCmp, evalSymExpr] using this
    · have := A64Leaf.entails_sound _ _ h ρ hp
      cases wd <;> simpa [evalSymCond, evalSymCmp, evalSymExpr] using this


theorem ror_value (wd : X64.Width) (hw : SymShift.wide wd = true) (v c : BitVec 64) (n : Nat)
    (hn : c.toNat % wd.bits = n % wd.bits) :
    X64.trunc wd (evalSymBin .ror (SymShift.armW wd) (X64.trunc wd v) c) =
      X64.trunc wd (X64.Shift.res .ror wd v n) := by
  cases wd <;> first | cases hw | skip
  · simp only [X64.Width.bits] at hn
    have hk : n % 32 < 32 := Nat.mod_lt _ (by decide)
    simp only [evalSymBin, SymShift.armW, A64.State.maskWidth, mod_w, hn, X64.Shift.res, X64.trunc, X64.Width.bits]
    generalize n % 32 = k at hk ⊢
    by_cases h0 : k = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      grind
    · have h1 : ¬ ((k == 0) = true) := by simpa using h0
      rw [ite_eq_right h1]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      grind
  · simp only [X64.Width.bits] at hn
    have hk : n % 64 < 64 := Nat.mod_lt _ (by decide)
    simp only [evalSymBin, SymShift.armW, A64.State.maskWidth, hn, X64.Shift.res, X64.trunc, X64.Width.bits]
    generalize n % 64 = k at hk ⊢
    by_cases h0 : k = 0
    · subst h0
      simp only [beq_self_eq_true, ite_true]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      grind
    · have h1 : ¬ ((k == 0) = true) := by simpa using h0
      rw [ite_eq_right h1]

theorem rol_as_ror (wd : X64.Width) (hw : SymShift.wide wd = true) (v : BitVec 64) (n m : Nat)
    (hm : m % wd.bits = (wd.bits - n % wd.bits) % wd.bits) :
    X64.trunc wd (X64.Shift.res .ror wd v m) = X64.trunc wd (X64.Shift.res .rol wd v n) := by
  cases wd <;> first | cases hw | skip
  all_goals
    simp only [X64.Width.bits] at hm
    simp only [X64.Shift.res, X64.trunc, X64.Width.bits, hm]
  · have hk : n % 32 < 32 := Nat.mod_lt _ (by decide)
    generalize n % 32 = k at hk ⊢
    by_cases h0 : k = 0
    · subst h0
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      grind
    · rw [Nat.mod_eq_of_lt (by omega : 32 - k < 32), show 32 - (32 - k) = k by omega, BitVec.or_comm]
  · have hk : n % 64 < 64 := Nat.mod_lt _ (by decide)
    generalize n % 64 = k at hk ⊢
    by_cases h0 : k = 0
    · subst h0
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
      grind
    · rw [Nat.mod_eq_of_lt (by omega : 64 - k < 64), show 64 - (64 - k) = k by omega, BitVec.or_comm]

def fromTop (n : Nat) : Option Nat → Nat
  | some j => n - 1 - j
  | none => n

theorem highest_lt (v : BitVec 64) : ∀ (n j : Nat), X64.Shift.highest v n = some j → j < n
  | 0, _, h => by cases h
  | n + 1, j, h => by
    unfold X64.Shift.highest at h
    split at h
    · cases h; omega
    · have := highest_lt v n j h; omega

theorem clz_go (v : BitVec 64) (bits : Nat) :
    ∀ (n i acc : Nat), n = bits - i → A64Leaf.clzBv.go v bits i acc = acc + fromTop n (X64.Shift.highest v n)
  | 0, i, acc, h => by
    unfold A64Leaf.clzBv.go
    rw [ite_eq_left (by omega)]
    simp [X64.Shift.highest, fromTop]
  | n + 1, i, acc, h => by
    unfold A64Leaf.clzBv.go X64.Shift.highest
    rw [ite_eq_right (by omega), show bits - 1 - i = n by omega]
    split
    · simp [fromTop]
    · rw [clz_go v bits n (i + 1) (acc + 1) (by omega)]
      cases hh : X64.Shift.highest v n with
      | none => simp only [fromTop]; omega
      | some j =>
        have := highest_lt v n j hh
        simp only [fromTop]; omega

theorem clz_eq (v : BitVec 64) (bits : Nat) :
    A64Leaf.clzBv v bits = fromTop bits (X64.Shift.highest v bits) := by
  unfold A64Leaf.clzBv
  rw [clz_go v bits bits 0 0 (by omega), Nat.zero_add]

theorem highest_none (v : BitVec 64) : ∀ n : Nat, X64.Shift.highest v n = none → ∀ i, i < n → v.getLsbD i = false
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    unfold X64.Shift.highest at h
    split at h
    · cases h
    · rename_i hb
      by_cases hin : i = n
      · subst hin; simpa using hb
      · exact highest_none v n h i (by omega)

theorem highest_some (wd : X64.Width) (v : BitVec 64) (h : X64.trunc wd v ≠ 0#64) :
    ∃ j, X64.Shift.highest v wd.bits = some j := by
  cases hh : X64.Shift.highest v wd.bits with
  | some j => exact ⟨j, rfl⟩
  | none =>
    refine absurd ?_ h
    have h0 := highest_none v _ hh
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at h0 ⊢ <;>
      grind

theorem clz_value (wd : X64.Width) (hw : SymShift.wide wd = true) (v : BitVec 64) :
    evalSymUn .clz (SymShift.armW wd) v = BitVec.ofNat 64 (fromTop wd.bits (X64.Shift.highest v wd.bits)) := by
  cases wd <;> first | cases hw | skip
  · change BitVec.ofNat 64 (A64Leaf.clzBv v 32) = _; rw [clz_eq]; rfl
  · change BitVec.ofNat 64 (A64Leaf.clzBv v 64) = _; rw [clz_eq]; rfl

theorem rbit_go (v : BitVec 64) (bits : Nat) (hb : bits ≤ 64) :
    ∀ (n i : Nat) (acc : BitVec 64), n = bits - i → i ≤ bits → (∀ j, j < bits - i → acc.getLsbD j = false) →
      ∀ k, k < bits → (A64Leaf.rbitBv.go v bits i acc).getLsbD k =
        if k < bits - i then v.getLsbD (bits - 1 - k) else acc.getLsbD k
  | 0, i, acc, hn, _, _, k, _ => by
    unfold A64Leaf.rbitBv.go
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  | n + 1, i, acc, hn, hi, hacc, k, hk => by
    unfold A64Leaf.rbitBv.go
    rw [ite_eq_right (by omega)]
    have hstep : ∀ j, j < 64 → (acc ||| if v.getLsbD i then 1#64 <<< (bits - 1 - i) else 0#64).getLsbD j =
        (acc.getLsbD j || (v.getLsbD i && decide (j = bits - 1 - i))) := by
      intro j hj
      rw [BitVec.getLsbD_or]
      cases v.getLsbD i
      · simp
      · simp only [ite_true, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.true_and]
        congr 1
        by_cases h : j = bits - 1 - i
        · subst h; simp [hj]
        · simp only [h, decide_false]
          by_cases h2 : j < bits - 1 - i
          · simp [h2]
          · have : j - (bits - 1 - i) ≠ 0 := by omega
            simp [this]
    rw [rbit_go v bits hb n (i + 1) _ (by omega) (by omega) _ k hk]
    · rw [hstep k (by omega)]
      by_cases h1 : k < bits - (i + 1)
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : k = bits - 1 - i
        · rw [ite_eq_left (by omega), hacc k (by omega)]
          subst h2
          rw [show bits - 1 - (bits - 1 - i) = i by omega]
          simp
        · rw [ite_eq_right (by omega)]
          simp [h2]
    · intro j hj
      rw [hstep j (by omega), hacc j (by omega)]
      have : j ≠ bits - 1 - i := by omega
      simp [this]

theorem rbit_bit (v : BitVec 64) (bits : Nat) (hb : bits ≤ 64) (k : Nat) (hk : k < bits) :
    (A64Leaf.rbitBv v bits).getLsbD k = v.getLsbD (bits - 1 - k) := by
  unfold A64Leaf.rbitBv
  rw [rbit_go v bits hb bits 0 0#64 (by omega) (by omega) (fun _ _ => BitVec.getLsbD_zero) k hk,
    ite_eq_left (by omega)]

theorem lowest_highest (v r : BitVec 64) (bits : Nat) (hr : ∀ k, k < bits → r.getLsbD k = v.getLsbD (bits - 1 - k)) :
    ∀ n i : Nat, n + i = bits → X64.Shift.lowest v n i = (X64.Shift.highest r n).map (fun j => bits - 1 - j)
  | 0, _, _ => rfl
  | n + 1, i, h => by
    unfold X64.Shift.lowest X64.Shift.highest
    rw [hr n (by omega), show bits - 1 - n = i by omega]
    split
    · simp only [Option.map]; congr 1; omega
    · exact lowest_highest v r bits hr n (i + 1) (by omega)

theorem lowest_congr (v w : BitVec 64) : ∀ n i : Nat, (∀ k, k < i + n → v.getLsbD k = w.getLsbD k) →
    X64.Shift.lowest v n i = X64.Shift.lowest w n i
  | 0, _, _ => rfl
  | n + 1, i, h => by
    unfold X64.Shift.lowest
    rw [h i (by omega), lowest_congr v w n (i + 1) (fun k hk => h k (by omega))]

theorem lowest_trunc (wd : X64.Width) (v : BitVec 64) :
    X64.Shift.lowest (X64.trunc wd v) wd.bits 0 = X64.Shift.lowest v wd.bits 0 := by
  refine lowest_congr _ _ _ _ fun i hi => ?_
  cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth] at hi ⊢ <;> grind

theorem lowest_none (v : BitVec 64) : ∀ n i : Nat, X64.Shift.lowest v n i = none →
    ∀ k, i ≤ k → k < i + n → v.getLsbD k = false
  | 0, _, _, k, _, _ => by omega
  | n + 1, i, h, k, h1, h2 => by
    unfold X64.Shift.lowest at h
    split at h
    · cases h
    · rename_i hb
      by_cases hk : k = i
      · subst hk; simpa using hb
      · exact lowest_none v n (i + 1) h k (by omega) (by omega)

theorem lowest_some (wd : X64.Width) (v : BitVec 64) (h : X64.trunc wd v ≠ 0#64) :
    ∃ j, X64.Shift.lowest v wd.bits 0 = some j := by
  cases hh : X64.Shift.lowest v wd.bits 0 with
  | some j => exact ⟨j, rfl⟩
  | none =>
    refine absurd ?_ h
    have h0 := lowest_none v _ _ hh
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] at h0 ⊢ <;>
      grind

theorem bit_zero (wd : X64.Width) (v : BitVec 64) (h : X64.trunc wd v = 0#64) (i : Nat) (hi : i < wd.bits) : v.getLsbD i = false := by
  have h1 : (X64.trunc wd v).getLsbD i = v.getLsbD i := by
    cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth] at hi ⊢ <;> grind
  rw [← h1, h, BitVec.getLsbD_zero]

theorem highest_zero (wd : X64.Width) (v : BitVec 64) (h : X64.trunc wd v = 0#64) : X64.Shift.highest v wd.bits = none := by
  have hb := bit_zero wd v h
  generalize wd.bits = n at hb ⊢
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold X64.Shift.highest
    rw [hb n (by omega)]
    exact ih fun i hi => hb i (by omega)

theorem lowest_zero (wd : X64.Width) (v : BitVec 64) (h : X64.trunc wd v = 0#64) : X64.Shift.lowest v wd.bits 0 = none := by
  have hb := bit_zero wd v h
  have hg : ∀ n i, i + n ≤ wd.bits → X64.Shift.lowest v n i = none := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro i hi
      unfold X64.Shift.lowest
      rw [hb i (by omega)]
      exact ih (i + 1) (by omega)
  exact hg _ 0 (by omega)

theorem ones_count (v : BitVec 64) : ∀ n, A64Leaf.onesBv v n = X64.Shift.ones v n
  | 0 => rfl
  | n + 1 => by unfold A64Leaf.onesBv X64.Shift.ones; rw [ones_count v n]

theorem ones_congr (v w : BitVec 64) : ∀ n, (∀ i, i < n → v.getLsbD i = w.getLsbD i) → X64.Shift.ones v n = X64.Shift.ones w n
  | 0, _ => rfl
  | n + 1, h => by
    unfold X64.Shift.ones
    rw [h n (by omega), ones_congr v w n (fun i hi => h i (by omega))]

theorem ones_value (wd : X64.Width) (hw : SymShift.wide wd = true) (v : BitVec 64) :
    evalSymUn .ones (SymShift.armW wd) (X64.trunc wd v) = BitVec.ofNat 64 (X64.Shift.ones v wd.bits) := by
  have hg : ∀ i, i < wd.bits → (X64.trunc wd v).getLsbD i = v.getLsbD i := by
    intro i hi
    cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth] at hi ⊢ <;> grind
  cases wd <;> first | cases hw | skip
  · change BitVec.ofNat 64 (A64Leaf.onesBv (X64.trunc .d v) 32) = _
    rw [ones_count, ones_congr _ _ 32 hg]; rfl
  · rfl

theorem ctz_eq (v r : BitVec 64) (bits : Nat) (hr : ∀ k, k < bits → r.getLsbD k = v.getLsbD (bits - 1 - k)) :
    A64Leaf.clzBv r bits = (X64.Shift.lowest v bits 0).getD bits := by
  rw [clz_eq, lowest_highest v r bits hr bits 0 rfl]
  cases X64.Shift.highest r bits <;> rfl

theorem ctz_value (wd : X64.Width) (hw : SymShift.wide wd = true) (v : BitVec 64) :
    evalSymUn .clz (SymShift.armW wd) (evalSymUn .rbit (SymShift.armW wd) (X64.trunc wd v)) =
      BitVec.ofNat 64 ((X64.Shift.lowest v wd.bits 0).getD wd.bits) := by
  rw [← lowest_trunc]
  cases wd <;> first | cases hw | skip
  · have hm : A64.State.maskWidth .w (X64.trunc .d v) = X64.trunc .d v := by
      change (((v.setWidth 32).setWidth 64).setWidth 32).setWidth 64 = (v.setWidth 32).setWidth 64
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth]; grind
    change BitVec.ofNat 64 (A64Leaf.clzBv (A64Leaf.rbitBv (A64.State.maskWidth .w (X64.trunc .d v)) 32) 32) = _
    rw [hm, ctz_eq (X64.trunc .d v) _ 32 (rbit_bit _ 32 (by decide))]; rfl
  · change BitVec.ofNat 64 (A64Leaf.clzBv (A64Leaf.rbitBv (X64.trunc .q v) 64) 64) = _
    rw [ctz_eq (X64.trunc .q v) _ 64 (rbit_bit _ 64 (by decide))]; rfl

theorem andn_value (wd : X64.Width) (hw : SymShift.wide wd = true) (x y : BitVec 64) :
    X64.trunc wd (evalSymBin .and (SymShift.armW wd) (evalSymUn .not (SymShift.armW wd) x) (X64.trunc wd y)) =
      X64.trunc wd (~~~(X64.trunc wd x) &&& X64.trunc wd y) := by
  cases wd <;> first | cases hw | skip
  · simp only [evalSymBin, evalSymUn, SymShift.armW, A64.State.maskWidth, X64.trunc]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not]; grind
  · rfl

theorem pair_value (left : Bool) (wd : X64.Width) (hw : SymShift.wide wd = true) (v x : BitVec 64) (n : Nat)
    (h0 : n ≠ 0) (hn : n < wd.bits) (ρ : SymEnv) (e f : SymExpr) (he : evalSymExpr ρ e = X64.trunc wd v)
    (hf : X64.trunc wd (evalSymExpr ρ f) = X64.trunc wd x) :
    X64.trunc wd (evalSymExpr ρ (SymShift.pairE left wd e f n)) =
      X64.trunc wd (X64.Shift.pair left wd (X64.trunc wd v) (X64.trunc wd x) n) := by
  cases wd <;> first | cases hw | skip
  all_goals
    simp only [X64.Width.bits] at hn
    have h1 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  · have h2 : (BitVec.ofNat 64 (32 - n)).toNat = 32 - n := by rw [BitVec.toNat_ofNat]; omega
    simp only [X64.trunc] at he hf
    cases left <;>
      simp only [SymShift.pairE, Bool.false_eq_true, ite_true, ite_false, evalSymExpr, evalSymBin, SymShift.armW,
        A64.State.maskWidth, X64.Shift.pair, X64.Width.bits, X64.trunc, mod_w, he, hf, h1, h2,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 32 - n < 32)] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight] <;>
      grind
  · have h2 : (BitVec.ofNat 64 (64 - n)).toNat = 64 - n := by rw [BitVec.toNat_ofNat]; omega
    simp only [X64.trunc] at he hf
    cases left <;>
      simp only [SymShift.pairE, Bool.false_eq_true, ite_true, ite_false, evalSymExpr, evalSymBin, SymShift.armW,
        A64.State.maskWidth, X64.Shift.pair, X64.Width.bits, X64.trunc, he, hf, h1, h2,
        Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : 64 - n < 64)]

end ShiftSim

end X64Leaf.Sim
