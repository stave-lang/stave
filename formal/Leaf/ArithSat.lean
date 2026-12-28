import Leaf.ArithShift
import Leaf.ArithMem

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  exprMemLe condMemLe exprMemLe_const exprMemLe_ite condMemLe_cmp condMemLe_addOv condMemLe_subOv condMemLe_addCarry)
open ArithInt ArithBin ArithMul ArithDiv ArithShift

namespace ArithSat

def satOf (s : Bool) (o : Arith.SatOp) (x y : Int) : Int :=
  (Ir.IT.mk s 64).clamp (match o with | .add => x + y | .sub => x - y | .mul => x * y)

theorem clampU (z : Int) : (Ir.IT.mk false 64).clamp z = max 0 (min 18446744073709551615 z) := rfl

theorem clampS (z : Int) : (Ir.IT.mk true 64).clamp z = max (-9223372036854775808) (min 9223372036854775807 z) := rfl

theorem pick {ρ : SymEnv} {t : Ir.IT} {c : SymCond} {r e : SymExpr} {z w : Int} (hc : evalSymCond ρ c = !t.fits z)
    (h1 : t.fits z = true → evalSymExpr ρ r = BitVec.ofInt 64 w) (h2 : t.fits z = false → evalSymExpr ρ e = BitVec.ofInt 64 w) :
    evalSymExpr ρ (.ite c e r) = BitVec.ofInt 64 w := by
  simp only [evalSymExpr]
  rw [hc]
  cases h : t.fits z
  · exact h2 h
  · exact h1 h

theorem pickNot {ρ : SymEnv} {t : Ir.IT} {c : SymCond} {r e : SymExpr} {z w : Int} (hc : evalSymCond ρ c = t.fits z)
    (h1 : t.fits z = true → evalSymExpr ρ r = BitVec.ofInt 64 w) (h2 : t.fits z = false → evalSymExpr ρ e = BitVec.ofInt 64 w) :
    evalSymExpr ρ (.ite c r e) = BitVec.ofInt 64 w := by
  simp only [evalSymExpr]
  rw [hc]
  cases h : t.fits z
  · exact h2 h
  · exact h1 h

theorem asr63 {ρ : SymEnv} {e : SymExpr} : evalSymExpr ρ (Arith.satEdge e) =
    if (evalSymExpr ρ e).msb then BitVec.ofInt 64 (-9223372036854775808) else BitVec.ofInt 64 9223372036854775807 := by
  unfold Arith.satEdge
  rw [eval_bin, eval_bin]
  simp only [evalSymBin, A64.State.maskWidth, evalSymExpr]
  generalize evalSymExpr ρ e = v
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, show (63#64 : BitVec 64).toNat % 64 = 63 from rfl, BitVec.getLsbD_sshiftRight]
  have h63 : v.getLsbD 63 = v.msb := (BitVec.msb_eq_getLsbD_last v).symm
  have hv : (!decide (64 ≤ i) && if 63 + i < 64 then v.getLsbD (63 + i) else v.msb) = v.msb := by
    rw [decide_eq_false (by omega), Bool.not_false, Bool.true_and]
    split
    · rw [show 63 + i = 63 by omega, h63]
    · rfl
  rw [hv]
  have hc : ∀ i, i < 64 → (BitVec.ofInt 64 (-9223372036854775808)).getLsbD i = !(BitVec.ofInt 64 9223372036854775807).getLsbD i := by decide
  cases v.msb
  · simp only [Bool.false_eq_true, ite_false, Bool.false_bne]; rfl
  · simp only [ite_true]; rw [hc i hi, Bool.true_xor]; rfl

theorem msb_of {x : Int} (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).msb = decide (x < 0) := by
  rw [BitVec.msb_eq_toInt, toInt_of hx.1 hx.2]

theorem sat64_eval {ρ : SymEnv} {x86 s : Bool} {o : Arith.SatOp} {a b e : SymExpr} {x y : Int}
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s 64).fits x = true) (hy : (Ir.IT.mk s 64).fits y = true)
    (h : Arith.sat64 x86 s o a b = some e) : evalSymExpr ρ e = BitVec.ofInt 64 (satOf s o x y) := by
  have hn : Bits 64 := ⟨by omega⟩
  have hxf := hx
  have hyf := hy
  unfold Arith.sat64 at h
  unfold satOf
  cases s
  · rw [clampU]
    rw [fits_iff] at hxf hyf
    simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hxf hyf
    have hones : evalSymExpr ρ (.const (-1#64)) = BitVec.ofInt 64 18446744073709551615 := rfl
    have hin : ∀ z : Int, 0 ≤ z → ((Ir.IT.mk false 64).fits z = true → max 0 (min 18446744073709551615 z) = z) ∧
        ((Ir.IT.mk false 64).fits z = false → max 0 (min 18446744073709551615 z) = 18446744073709551615) := by
      intro z h0
      rw [← Bool.not_eq_true, fits_iff]
      simp only [Bool.false_eq_true, ite_false, Int.reducePow]
      omega
    cases o
    · have hs := hin (x + y) (by omega)
      have hr := add_x ha hb
      have hc := addCarry_x ha hb hx hy
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h; exact pick hc (fun h => by rw [hs.1 h]; exact hr) (fun h => by rw [hs.2 h]; exact hones)
      · cases h
        exact pickNot (by simp only [evalSymCond] at hc ⊢; rw [hc, Bool.not_not]) (fun h => by rw [hs.1 h]; exact hr) (fun h => by rw [hs.2 h]; exact hones)
    · have hr := sub_x ha hb
      have hf : (Ir.IT.mk false 64).fits (x - y) = decide (y ≤ x) := by
        rw [Bool.eq_iff_iff, fits_iff]
        simp only [Bool.false_eq_true, ite_false, Int.reducePow, decide_eq_true_eq]
        omega
      have h1 : (Ir.IT.mk false 64).fits (x - y) = true → evalSymExpr ρ (Arith.bin .sub .x a b) = BitVec.ofInt 64 (max 0 (min 18446744073709551615 (x - y))) := by
        intro h
        rw [hf, decide_eq_true_eq] at h
        rw [hr]; congr 1; omega
      have h2 : (Ir.IT.mk false 64).fits (x - y) = false → evalSymExpr ρ Arith.zero = BitVec.ofInt 64 (max 0 (min 18446744073709551615 (x - y))) := by
        intro h
        rw [hf, decide_eq_false_iff_not] at h
        rw [show max 0 (min 18446744073709551615 (x - y)) = 0 by omega]; rfl
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
        refine pick ?_ h1 h2
        rw [ult_x ha hb hxf hyf, hf, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      · cases h
        refine pickNot ?_ h1 h2
        have h3 : evalSymCond ρ (.cmp .ule .x b a) = !evalSymCond ρ (.cmp .ult .x a b) := by
          simp only [evalSymCond, evalSymCmp]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
        rw [h3, ult_x ha hb hxf hyf, hf, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · have hs := hin (x * y) (prod_nonneg hx hy)
      have hr := mul_x ha hb
      simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h
        exact pick (mulOv_eval (Or.inr rfl) ha hb hx hy) (fun h => by rw [hs.1 h]; exact hr) (fun h => by rw [hs.2 h]; exact hones)
      · cases h
        refine pickNot ?_ (fun h => by rw [hs.1 h]; exact hr) (fun h => by rw [hs.2 h]; exact hones)
        have hu := umulh_eval hx hy
        rw [← Bool.not_not ((Ir.IT.mk false 64).fits (x * y)), ← hu]
        simp only [evalSymCond, evalSymCmp, eval_bin, ha, hb, Arith.zero, evalSymExpr, bne, Bool.not_not]
  · rw [clampS]
    rw [fits_iff] at hxf hyf
    simp only [ite_true, Nat.reduceSub, Int.reducePow] at hxf hyf
    have hin : ∀ z : Int, ((Ir.IT.mk true 64).fits z = true → max (-9223372036854775808) (min 9223372036854775807 z) = z) ∧
        ((Ir.IT.mk true 64).fits z = false → (z < -9223372036854775808 ∧ max (-9223372036854775808) (min 9223372036854775807 z) = -9223372036854775808) ∨
          (9223372036854775807 < z ∧ max (-9223372036854775808) (min 9223372036854775807 z) = 9223372036854775807)) := by
      intro z
      rw [← Bool.not_eq_true, fits_iff]
      simp only [ite_true, Nat.reduceSub, Int.reducePow]
      omega
    have hedge : ∀ z : Int, (z < 0 → x < 0) → (0 < z → 0 ≤ x) → (Ir.IT.mk true 64).fits z = false →
        evalSymExpr ρ (Arith.satEdge a) = BitVec.ofInt 64 (max (-9223372036854775808) (min 9223372036854775807 z)) := by
      intro z h1 h2 hf
      rw [asr63, ha, msb_of hxf]
      rcases (hin z).2 hf with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h4, decide_eq_true (h1 (by omega))]; rfl
      · rw [h4, decide_eq_false (by have := h2 (by omega); omega)]; rfl
    simp only [ite_true] at h
    cases o
    · cases h
      refine pick (addOv_x ha hb hx hy) (fun h => by rw [(hin _).1 h]; exact add_x ha hb) ?_
      intro h
      have := (hin _).2 h
      exact hedge (x + y) (by omega) (by omega) h |>.trans rfl
    · cases h
      refine pick (subOv_x ha hb hx hy) (fun h => by rw [(hin _).1 h]; exact sub_x ha hb) ?_
      intro h
      have := (hin _).2 h
      exact hedge (x - y) (by omega) (by omega) h |>.trans rfl
    · have hr := mul_x ha hb
      have hedge2 : (Ir.IT.mk true 64).fits (x * y) = false → evalSymExpr ρ (Arith.satEdge (Arith.bin .xor .x a b)) =
          BitVec.ofInt 64 (max (-9223372036854775808) (min 9223372036854775807 (x * y))) := by
        intro h
        have hz := (hin _).2 h
        rw [asr63]
        have hm : (evalSymExpr ρ (Arith.bin .xor .x a b)).msb = (decide (x < 0) != decide (y < 0)) := by
          rw [eval_bin, ha, hb]
          simp only [evalSymBin, A64.State.maskWidth]
          rw [BitVec.msb_xor, msb_of hxf, msb_of hyf]
        rw [hm]
        by_cases hx0 : x < 0 <;> by_cases hy0 : y < 0
        · have := Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt hx0) (Int.le_of_lt hy0)
          rcases hz with ⟨h3, _⟩ | ⟨_, h4⟩
          · omega
          · rw [h4]; simp [hx0, hy0]
        · have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hx0) (show 0 ≤ y by omega)
          rcases hz with ⟨_, h4⟩ | ⟨h3, _⟩
          · rw [h4]; simp [hx0, hy0]
          · omega
        · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by omega) (Int.le_of_lt hy0)
          rcases hz with ⟨_, h4⟩ | ⟨h3, _⟩
          · rw [h4]; simp [hx0, hy0]
          · omega
        · have := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y by omega)
          rcases hz with ⟨h3, _⟩ | ⟨_, h4⟩
          · omega
          · rw [h4]; simp [hx0, hy0]
      simp only at h
      split at h
      · cases h
        exact pick (mulOv_eval (Or.inr rfl) ha hb hx hy) (fun h => by rw [(hin _).1 h]; exact hr) hedge2
      · cases h
        refine pickNot (z := x * y) ?_ (fun h => by rw [(hin _).1 h]; exact hr) hedge2
        have hu := smulh_eval hx hy
        rw [← Bool.not_not ((Ir.IT.mk true 64).fits (x * y)), ← hu]
        simp only [evalSymCond, evalSymCmp, evalSymExpr, hr, bne, Bool.not_not]
        rw [eval_bin, ha, hb]
        rfl

theorem satEdge_le {m : Nat} {e : SymExpr} (h : exprMemLe m e) : exprMemLe m (Arith.satEdge e) :=
  ArithMem.bin_le _ _ (ArithMem.bin_le _ _ h (exprMemLe_const _)) (exprMemLe_const _)

theorem not_le {m : Nat} {c : SymCond} (h : condMemLe m c) : condMemLe m (.not c) := by
  obtain ⟨c0, h0, he⟩ := h
  exact ⟨.not c0, h0, fun ρ => by simp only [evalSymCond, he ρ]⟩

theorem sat64_le {m : Nat} {x86 s : Bool} {o : Arith.SatOp} {a b e : SymExpr} (ha : exprMemLe m a) (hb : exprMemLe m b)
    (h : Arith.sat64 x86 s o a b = some e) : exprMemLe m e := by
  have hr := fun op => ArithMem.bin_le op .x ha hb
  have hc := fun v => exprMemLe_const (bound := m) v
  unfold Arith.sat64 at h
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h
    cases o <;> simp only at h <;> split at h <;> cases h
    · exact exprMemLe_ite (condMemLe_addCarry _ ha hb) (hc _) (hr _)
    · exact exprMemLe_ite (not_le (condMemLe_addCarry _ ha hb)) (hr _) (hc _)
    · exact exprMemLe_ite (condMemLe_cmp _ _ ha hb) (hc _) (hr _)
    · exact exprMemLe_ite (condMemLe_cmp _ _ hb ha) (hr _) (hc _)
    · exact exprMemLe_ite (ArithMem.mulOv_le _ _ ha hb) (hc _) (hr _)
    · exact exprMemLe_ite (condMemLe_cmp _ _ (hr _) (hc _)) (hr _) (hc _)
  · simp only [ite_true] at h
    cases o <;> simp only at h
    · cases h; exact exprMemLe_ite (condMemLe_addOv _ ha hb) (satEdge_le ha) (hr _)
    · cases h; exact exprMemLe_ite (condMemLe_subOv _ ha hb) (satEdge_le ha) (hr _)
    split at h <;> cases h
    · exact exprMemLe_ite (ArithMem.mulOv_le _ _ ha hb) (satEdge_le (hr _)) (hr _)
    · exact exprMemLe_ite (condMemLe_cmp _ _ (hr _) (A64Leaf.exprMemLe_bin _ _ (hr _) (hc _))) (hr _) (satEdge_le (hr _))

end ArithSat

end Leaf
