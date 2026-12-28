import Wasm.VecGuard

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

theorem tdiv_small {a b : Int} {H : Int} (h1 : -H ≤ a) (h2 : a ≤ H) : -H ≤ a.tdiv b ∧ a.tdiv b ≤ H := by
  have h := Int.natAbs_tdiv a b
  have h' : a.natAbs.div b.natAbs ≤ a.natAbs := Nat.div_le_self _ _
  omega

theorem tdiv_edge {a b H : Int} (h0 : 0 < H) (h1 : -H ≤ a) (h2 : a < H) (h : a.tdiv b = H) : a = -H ∧ b = -1 := by
  have e := Int.natAbs_tdiv a b
  rw [h] at e
  have e' : H.natAbs = a.natAbs / b.natAbs := e
  have h' : a.natAbs / b.natAbs ≤ a.natAbs := Nat.div_le_self _ _
  have ha : a = -H := by omega
  have hb : b.natAbs = 1 := by
    rw [ha, Int.natAbs_neg] at e'
    rcases Nat.lt_or_ge 1 b.natAbs with hb | hb
    · have := Nat.div_lt_self (n := H.natAbs) (k := b.natAbs) (by omega) hb
      omega
    · rcases Nat.eq_zero_or_pos b.natAbs with hz | hz
      · rw [hz, Nat.div_zero] at e'; omega
      · omega
  refine ⟨ha, ?_⟩
  rcases Int.natAbs_eq b with hb' | hb'
  · rw [hb] at hb'
    rw [ha, hb'] at h
    have : (-H).tdiv ((1 : Nat) : Int) = -H := Int.tdiv_one _
    omega
  · rw [hb] at hb'; exact hb'

theorem div_run {w : Nat} (hw : 0 < w) (g : Bool) (x y : BitVec w) : Ir.Arith.div.run (tyOf g w) (num g x) (num g y) =
    if num g y = 0 then .trap .divByZero else if g = true ∧ num g y = -1 ∧ num g x = (tyOf g w).lo then .trap .overflow
    else .ok ((num g x).tdiv (num g y)) := by
  have hx := num_range hw g x
  have hp := half_pos w
  show (if num g y = 0 then Ir.Res.trap .divByZero else if (tyOf g w).fits ((num g x).tdiv (num g y)) then .ok _ else .trap .overflow) = _
  by_cases h0 : num g y = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  generalize hb : num g y = b at *
  generalize ha : num g x = a at *
  cases g
  · simp only [Ir.IT.lo, Ir.IT.hi, Ir.IT.fits, tyOf, Bool.false_eq_true, false_and, ite_false] at *
    have hb0 : 0 ≤ b := by rw [← hb]; exact Int.natCast_nonneg _
    have h3 := Int.tdiv_nonneg hx.1 hb0
    have h4 := (tdiv_small (b := b) (H := a) (by omega) (Int.le_refl a)).2
    rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)]
  · simp only [Ir.IT.lo, Ir.IT.hi, Ir.IT.fits, tyOf, true_and, ite_true] at *
    have h3 := tdiv_small (b := b) (H := 2 ^ (w - 1)) hx.1 (by omega)
    by_cases h : b = -1 ∧ a = -2 ^ (w - 1)
    · rw [ite_eq_left h, ite_eq_right]
      have e : a.tdiv b = 2 ^ (w - 1) := by rw [h.1, h.2, Int.neg_tdiv_neg]; exact Int.tdiv_one _
      rw [e]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    · rw [ite_eq_right h, ite_eq_left]
      have h4 : a.tdiv b ≠ 2 ^ (w - 1) := fun e => h (tdiv_edge hp hx.1 (by omega) e).symm
      simp only [Bool.and_eq_true, decide_eq_true_eq]; omega

theorem arith_div {w : Nat} (hw : 0 < w) (g : Bool) (x y : BitVec w) : Ir.Soft.arith (.int (tyOf g w)) .div x.toNat y.toNat =
    if num g y = 0 then .error .divByZero else if g = true ∧ num g y = -1 ∧ num g x = (tyOf g w).lo then .error .overflow
    else .ok (BitVec.ofInt w ((num g x).tdiv (num g y))).toNat := by
  simp only [Ir.Soft.arith]
  rw [wrap_num hw, wrap_num hw, div_run hw]
  by_cases h0 : num g y = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h : g = true ∧ num g y = -1 ∧ num g x = (tyOf g w).lo
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      simp only [rep_eq]

theorem div_eval {u : Nat} (g : Bool) (x y : BitVec u) (h0 : y ≠ 0) (h : ¬ (g = true ∧ x = BitVec.intMin u ∧ y = BitVec.allOnes u)) :
    (if g then IntBin.divS else .divU).eval x y = .ok (BitVec.ofInt u ((num g x).tdiv (num g y))) := by
  cases g
  · simp only [Bool.false_eq_true, ite_false, IntBin.eval]
    rw [ite_eq_right h0]
    refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
    simp only [num, Bool.false_eq_true, ite_false]
    rw [← Int.ofNat_tdiv, ofInt_nat, BitVec.toNat_ofNat, BitVec.udiv_eq, BitVec.toNat_udiv]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm
  · simp only [ite_true, IntBin.eval]
    rw [ite_eq_right h0, ite_eq_right fun k => h ⟨rfl, k⟩]
    refine congrArg _ (BitVec.eq_of_toInt_eq ?_)
    simp only [num, ite_true]
    rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]

end Wasm.VecIr
