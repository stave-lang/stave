import Wasm.VecExec

set_option autoImplicit false

namespace Wasm.VecIr

variable {w : Nat}

def num (g : Bool) (a : BitVec w) : Int := if g then a.toInt else (a.toNat : Int)

def tyOf (g : Bool) (w : Nat) : Ir.IT := ⟨g, w⟩

theorem rep_eq (g : Bool) (z : Int) : (tyOf g w).rep z = (BitVec.ofInt w z).toNat := by
  simp [Ir.IT.rep, tyOf, BitVec.toNat_ofInt]

theorem ofInt_nat (n : Nat) : BitVec.ofInt w (n : Int) = BitVec.ofNat w n := BitVec.ofInt_natCast w n

theorem ofInt_num (g : Bool) (a : BitVec w) : BitVec.ofInt w (num g a) = a := by
  cases g
  · simp [num]
  · simp [num]

theorem ofInt_mod {x y : Int} (h : x % (2 ^ w : Nat) = y % (2 ^ w : Nat)) : BitVec.ofInt w x = BitVec.ofInt w y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  rw [h]

theorem ofInt_wrap (g : Bool) (z : Int) : BitVec.ofInt w ((tyOf g w).wrap z) = BitVec.ofInt w z := by
  apply ofInt_mod
  have h2 : (0 : Int) < (2 ^ w : Nat) := by exact_mod_cast Nat.two_pow_pos w
  have h3 : (((tyOf g w).rep z : Nat) : Int) = z % (2 ^ w : Nat) := by
    simp only [Ir.IT.rep, tyOf]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  unfold Ir.IT.wrap
  split
  · rw [h3]
    show (z % ((2 ^ w : Nat) : Int) - ((2 ^ w : Nat) : Int)) % _ = _
    rw [Int.sub_emod_right, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  · rw [h3, Int.emod_emod_of_dvd _ (Int.dvd_refl _)]

theorem rep_wrap (g : Bool) (z : Int) : (tyOf g w).rep ((tyOf g w).wrap z) = (tyOf g w).rep z := by
  rw [rep_eq, rep_eq, ofInt_wrap]

theorem wrap_num (hw : 0 < w) (g : Bool) (a : BitVec w) : (tyOf g w).wrap (a.toNat : Int) = num g a := by
  have h1 : (tyOf g w).rep (a.toNat : Int) = a.toNat := by rw [rep_eq, ofInt_nat]; simp
  have hp : 2 * 2 ^ (w - 1) = 2 ^ w := by rw [← Nat.pow_succ']; congr 1; omega
  unfold Ir.IT.wrap
  rw [h1]
  cases g
  · simp [tyOf, num]
  · simp only [tyOf, num, true_and, ite_true]
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> split <;> first | rfl | omega

theorem rep_num (g : Bool) (a : BitVec w) : (tyOf g w).rep (num g a) = a.toNat := by rw [rep_eq, ofInt_num]

theorem total_of (hw : 0 < w) (g : Bool) (o : Ir.Total) (h1 : o ≠ .eq) (h2 : o ≠ .ne) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) o a.toNat b.toNat = (BitVec.ofInt w (o.int (tyOf g w) (num g a) (num g b))).toNat := by
  unfold Ir.Soft.total
  simp only [wrap_num hw]
  cases o <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact rep_eq _ _

theorem ofInt_sub (x y : Int) : BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem total_add (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .addWrap a.toNat b.toNat = (a + b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, BitVec.ofInt_add, ofInt_num]

theorem total_sub (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .subWrap a.toNat b.toNat = (a - b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, ofInt_sub, ofInt_num]

theorem total_mul (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .mulWrap a.toNat b.toNat = (a * b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, BitVec.ofInt_mul, ofInt_num]

theorem total_and (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .and a.toNat b.toNat = (a &&& b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, rep_num, ofInt_nat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_and]
  exact Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ b.isLt)

theorem total_or (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .or a.toNat b.toNat = (a ||| b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, rep_num, ofInt_nat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_or]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt b.isLt)

theorem total_xor (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .xor a.toNat b.toNat = (a ^^^ b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, rep_num, ofInt_nat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_xor]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt b.isLt)

theorem total_not (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .not a.toNat b.toNat = (~~~a).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, ofInt_wrap, rep_num]
  congr 1
  rw [show (2 : Int) ^ (tyOf g w).bits - 1 - (a.toNat : Int) = ((2 ^ w - 1 - a.toNat : Nat) : Int) by
    have := a.isLt
    have := Nat.two_pow_pos w
    have h : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by norm_cast
    show (2 : Int) ^ w - 1 - _ = _
    omega]
  rw [ofInt_nat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_not]
  exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos w; omega)

theorem total_addSat (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .addSat a.toNat b.toNat = ((if g then VecBin.addSatS else .addSatU).eval a b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  cases g <;> rfl

theorem total_subSat (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .subSat a.toNat b.toNat = ((if g then VecBin.subSatS else .subSatU).eval a b).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  cases g <;> rfl

theorem total_popcount (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.total (.int (tyOf g w)) .popcount a.toNat b.toNat = (VecUn.popcnt.eval a).toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  simp only [Ir.Total.int, rep_num, ofInt_nat]
  rfl

theorem least_of (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.least (.int (tyOf g w)) a.toNat b.toNat = ((if g then VecBin.minS else .minU).eval a b).toNat := by
  simp only [Ir.Soft.least, wrap_num hw, rep_eq]
  congr 1
  cases g
  · simp only [num, Bool.false_eq_true, ite_false, VecBin.eval, BitVec.ult_eq_decide, decide_eq_true_eq]
    split
    · rw [Int.min_eq_left (by omega), ofInt_nat]; simp
    · rw [Int.min_eq_right (by omega), ofInt_nat]; simp
  · simp only [num, ite_true, VecBin.eval, BitVec.slt_eq_decide, decide_eq_true_eq]
    split
    · rw [Int.min_eq_left (by omega)]; simp
    · rw [Int.min_eq_right (by omega)]; simp

theorem most_of (hw : 0 < w) (g : Bool) (a b : BitVec w) :
    Ir.Soft.most (.int (tyOf g w)) a.toNat b.toNat = ((if g then VecBin.maxS else .maxU).eval a b).toNat := by
  simp only [Ir.Soft.most, wrap_num hw, rep_eq]
  congr 1
  cases g
  · simp only [num, Bool.false_eq_true, ite_false, VecBin.eval, BitVec.ult_eq_decide, decide_eq_true_eq]
    split
    · rw [Int.max_eq_left (by omega), ofInt_nat]; simp
    · rw [Int.max_eq_right (by omega), ofInt_nat]; simp
  · simp only [num, ite_true, VecBin.eval, BitVec.slt_eq_decide, decide_eq_true_eq]
    split
    · rw [Int.max_eq_left (by omega)]; simp
    · rw [Int.max_eq_right (by omega)]; simp

def relOf (g : Bool) : Ir.Total → Option IntRel
  | .eq => some .eq | .ne => some .ne
  | .lt => some (if g then .ltS else .ltU) | .le => some (if g then .leS else .leU)
  | .gt => some (if g then .gtS else .gtU) | .ge => some (if g then .geS else .geU)
  | _ => none

theorem rep_flag (hw : 0 < w) (g : Bool) (p : Prop) [Decidable p] : ((tyOf g w).rep (if p then 1 else 0) != 0) = decide p := by
  rw [rep_eq]
  have h : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  by_cases hp : p
  · simp only [hp, ite_true, decide_true]
    rw [show ((1 : Int)) = ((1 : Nat) : Int) from rfl, ofInt_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; rfl
  · simp only [hp, ite_false, decide_false]
    rw [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, ofInt_nat, BitVec.toNat_ofNat, Nat.zero_mod]; rfl

theorem num_inj (g : Bool) {a b : BitVec w} : num g a = num g b ↔ a = b :=
  ⟨fun h => by rw [← ofInt_num g a, h, ofInt_num], fun h => by rw [h]⟩

theorem total_rel (hw : 0 < w) (g : Bool) {o : Ir.Total} {r : IntRel} (h : relOf g o = some r) (a b : BitVec w) :
    (Ir.Soft.total (.int (tyOf g w)) o a.toNat b.toNat != 0) = Vec.rel r a b := by
  cases o <;> simp only [relOf] at h <;> first | contradiction | skip
  all_goals
    cases h
    simp only [Ir.Soft.total, wrap_num hw, Ir.Total.int]
  · rw [show (if num g a = num g b then (1 : Int) else 0) = if num g a = num g b then 1 else 0 from rfl, rep_flag hw]
    simp only [num_inj, Vec.rel]
    by_cases hab : a = b <;> simp [hab]
  · rw [show (if num g a = num g b then (0 : Int) else 1) = if ¬ num g a = num g b then 1 else 0 by split <;> simp_all, rep_flag hw]
    simp only [num_inj, Vec.rel]
    by_cases hab : a = b <;> simp [hab]
  all_goals
    rw [rep_flag hw]
    cases g <;> simp [num, Vec.rel, BitVec.ult_eq_decide, BitVec.slt_eq_decide, BitVec.ule_eq_decide, BitVec.sle_eq_decide]

theorem abs_of (hw : 0 < w) (a : BitVec w) :
    (tyOf true w).rep ((tyOf true w).wrap (a.toNat : Int)).natAbs = (VecUn.abs.eval a).toNat := by
  rw [wrap_num hw, rep_eq]
  congr 1
  simp only [num, ite_true, VecUn.eval]
  split
  · rw [Int.natAbs_of_nonneg (by assumption)]; simp
  · rw [show ((a.toInt.natAbs : Nat) : Int) = -a.toInt by omega, BitVec.ofInt_neg]; simp

end Wasm.VecIr
