import Leaf.ArithInt
import A64Leaf.SymIrArith
import Leaf.ArithNarrow

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv simpConst evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv evalAddOv evalSubOv evalAddCarry evalMulOv it_wrap_eq_of_fits int_wrap_fits)
open ArithInt

def Good (ρ : SymEnv) (t : Ir.IT) (r : Ir.Res) (o : Out) : Prop :=
  match r with
  | .trap k => firstTrap ρ o.traps = some k
  | .ok z => firstTrap ρ o.traps = none ∧ evalSymExpr ρ o.val = BitVec.ofInt 64 z ∧ t.fits z = true

namespace ArithBin

theorem Bits.pos {n : Nat} (hn : Bits n) : 0 < n := by have := hn.or; omega

theorem wrap_fits {s : Bool} {n : Nat} {z : Int} (hn : Bits n) (h : (Ir.IT.mk s n).fits z = true) :
    (Ir.IT.mk s n).wrap z = z := it_wrap_eq_of_fits (Bits.pos hn) h

theorem keep_good {ρ : SymEnv} {t : Ir.IT} {z : Int} {r : SymExpr} {c : SymCond}
    (hc : evalSymCond ρ c = !t.fits z) (hv : t.fits z = true → evalSymExpr ρ r = BitVec.ofInt 64 z) :
    Good ρ t (t.keep z) (Arith.over r c) := by
  unfold Ir.IT.keep Good Arith.over
  cases h : t.fits z
  · simp only [Bool.false_eq_true, ite_false, firstTrap, hc, h, Bool.not_false, ite_true]
  · simp only [ite_true, firstTrap, hc, h, Bool.not_true, Bool.false_eq_true, ite_false]
    exact ⟨trivial, hv h, trivial⟩

theorem keep_free {ρ : SymEnv} {t : Ir.IT} {z : Int} {r : SymExpr}
    (hf : t.fits z = true) (hv : evalSymExpr ρ r = BitVec.ofInt 64 z) : Good ρ t (t.keep z) ⟨[], r⟩ := by
  unfold Ir.IT.keep Good
  simp only [hf, ite_true, firstTrap]
  exact ⟨trivial, hv, trivial⟩

section Ops

variable {ρ : SymEnv} {a b : SymExpr} {x y : Int}

theorem add_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) :
    evalSymExpr ρ (Arith.bin .add .x a b) = BitVec.ofInt 64 (x + y) := by
  rw [eval_bin, ha, hb, BitVec.ofInt_add]; rfl

theorem sub_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) :
    evalSymExpr ρ (Arith.bin .sub .x a b) = BitVec.ofInt 64 (x - y) := by
  rw [eval_bin, ha, hb, ofInt_sub']; rfl

theorem mul_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) :
    evalSymExpr ρ (Arith.bin .mul .x a b) = BitVec.ofInt 64 (x * y) := by
  rw [eval_bin, ha, hb, BitVec.ofInt_mul]; rfl

theorem lowOf (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) :
    (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x := by rw [ha, low_ofInt]

theorem lowLow (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x) :
    (evalSymExpr ρ (Arith.low a)).setWidth 32 = BitVec.ofInt 32 x := by
  rw [eval_low, low_mask, ha]

theorem val_w {op : A64Leaf.SymBin} (hop : op = .add ∨ op = .sub ∨ op = .mul)
    (h : (evalSymExpr ρ (Arith.bin op .w a b)).setWidth 32 = BitVec.ofInt 32 x) (h1 : 0 ≤ x) (h2 : x < 4294967296) :
    evalSymExpr ρ (Arith.bin op .w a b) = BitVec.ofInt 64 x := by
  rw [← W_of h1 h2, ← mask_of_low h, eval_bin, mask_bin op hop]

theorem addOv_w (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x)
    (hb : (evalSymExpr ρ b).setWidth 32 = BitVec.ofInt 32 y)
    (hx : (Ir.IT.mk true 32).fits x = true) (hy : (Ir.IT.mk true 32).fits y = true) :
    evalSymCond ρ (.addOv .w a b) = !(Ir.IT.mk true 32).fits (x + y) := by
  rw [fits_iff] at hx hy
  simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
  simp only [evalSymCond, evalAddOv, ha, hb]
  rw [← BitVec.ofInt_add, toInt32_of hx.1 hx.2, toInt32_of hy.1 hy.2, BitVec.toInt_ofInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true, Nat.reduceSub, Int.reducePow]
  unfold Int.bmod
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem subOv_w (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x)
    (hb : (evalSymExpr ρ b).setWidth 32 = BitVec.ofInt 32 y)
    (hx : (Ir.IT.mk true 32).fits x = true) (hy : (Ir.IT.mk true 32).fits y = true) :
    evalSymCond ρ (.subOv .w a b) = !(Ir.IT.mk true 32).fits (x - y) := by
  rw [fits_iff] at hx hy
  simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
  simp only [evalSymCond, evalSubOv, ha, hb]
  rw [← ofInt_sub', toInt32_of hx.1 hx.2, toInt32_of hy.1 hy.2, BitVec.toInt_ofInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true, Nat.reduceSub, Int.reducePow]
  unfold Int.bmod
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem addOv_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk true 64).fits x = true) (hy : (Ir.IT.mk true 64).fits y = true) :
    evalSymCond ρ (.addOv .x a b) = !(Ir.IT.mk true 64).fits (x + y) := by
  rw [fits_iff] at hx hy
  simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
  simp only [evalSymCond, evalAddOv, ha, hb]
  rw [← BitVec.ofInt_add, toInt_of hx.1 hx.2, toInt_of hy.1 hy.2, BitVec.toInt_ofInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true, Nat.reduceSub, Int.reducePow]
  unfold Int.bmod
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem subOv_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk true 64).fits x = true) (hy : (Ir.IT.mk true 64).fits y = true) :
    evalSymCond ρ (.subOv .x a b) = !(Ir.IT.mk true 64).fits (x - y) := by
  rw [fits_iff] at hx hy
  simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx hy
  simp only [evalSymCond, evalSubOv, ha, hb]
  rw [← ofInt_sub', toInt_of hx.1 hx.2, toInt_of hy.1 hy.2, BitVec.toInt_ofInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true, Nat.reduceSub, Int.reducePow]
  unfold Int.bmod
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem addCarry_w (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x)
    (hb : (evalSymExpr ρ b).setWidth 32 = BitVec.ofInt 32 y)
    (hx : (Ir.IT.mk false 32).fits x = true) (hy : (Ir.IT.mk false 32).fits y = true) :
    evalSymCond ρ (.addCarry .w a b) = !(Ir.IT.mk false 32).fits (x + y) := by
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
  have e1 := toNat32_of hx.1 hx.2
  have e2 := toNat32_of hy.1 hy.2
  simp only [evalSymCond, evalAddCarry, ha, hb]
  rw [BitVec.toNat_ofNat, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow,
    Nat.reducePow]
  omega

theorem addCarry_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk false 64).fits x = true) (hy : (Ir.IT.mk false 64).fits y = true) :
    evalSymCond ρ (.addCarry .x a b) = !(Ir.IT.mk false 64).fits (x + y) := by
  rw [fits_iff] at hx hy
  simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
  have e1 := toNat_of hx.1 hx.2
  have e2 := toNat_of hy.1 hy.2
  simp only [evalSymCond, evalAddCarry, ha, hb]
  rw [BitVec.toNat_ofNat, Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow,
    Nat.reducePow]
  omega

theorem ult_w (ha : (evalSymExpr ρ a).setWidth 32 = BitVec.ofInt 32 x)
    (hb : (evalSymExpr ρ b).setWidth 32 = BitVec.ofInt 32 y)
    (hx : 0 ≤ x ∧ x < 4294967296) (hy : 0 ≤ y ∧ y < 4294967296) :
    evalSymCond ρ (.cmp .ult .w a b) = decide (x < y) := by
  have e1 := toNat32_of hx.1 hx.2
  have e2 := toNat32_of hy.1 hy.2
  simp only [evalSymCond, evalSymCmp, ha, hb]
  rw [decide_eq_decide]
  omega

theorem ult_x (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : 0 ≤ x ∧ x < 18446744073709551616) (hy : 0 ≤ y ∧ y < 18446744073709551616) :
    evalSymCond ρ (.cmp .ult .x a b) = decide (x < y) := by
  have e1 := toNat_of hx.1 hx.2
  have e2 := toNat_of hy.1 hy.2
  simp only [evalSymCond, evalSymCmp, ha, hb]
  rw [decide_eq_decide]
  omega

end Ops

def opOf (sub : Bool) (x y : Int) : Int := if sub then x - y else x + y

theorem immOrLow_low {ρ : SymEnv} {b : SymExpr} {y : Int} (h : (evalSymExpr ρ b).setWidth 32 = BitVec.ofInt 32 y) :
    (evalSymExpr ρ (Arith.immOrLow b)).setWidth 32 = BitVec.ofInt 32 y := by
  unfold Arith.immOrLow
  split
  · split
    · exact h
    · exact lowLow h
  · exact lowLow (lowLow h)

theorem addSubArm_good {ρ : SymEnv} {sub s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s (if n < 32 then 32 else n)).fits y = true)
    (h : Arith.addSubArm sub s n a b = some o) : Good ρ ⟨s, n⟩ ((Ir.IT.mk s n).keep (opOf sub x y)) o := by
  have hr : evalSymExpr ρ (Arith.bin (if sub then .sub else .add) .x a b) = BitVec.ofInt 64 (opOf sub x y) := by
    cases sub
    · exact add_x ha hb
    · exact sub_x ha hb
  unfold Arith.addSubArm at h
  by_cases h32 : n < 32
  · have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
    simp only [h32, ite_true, Option.some.injEq] at h hy
    subst h
    refine keep_good (outArm_eval hn' hr ?_ ?_) (fun _ => hr)
    all_goals
      rw [fits_iff] at hx hy
      rcases hn' with rfl | rfl | rfl <;> cases s <;> cases sub <;>
        simp only [opOf, Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow] at hx hy ⊢ <;> omega
  · simp only [h32, ite_false] at h hy
    by_cases h32' : n = 32
    · subst h32'
      simp only [ite_true, Option.some.injEq] at h
      subst h
      have la := lowLow (lowOf ha)
      have lb := immOrLow_low (lowOf hb)
      generalize Arith.immOrLow b = b' at lb ⊢
      refine keep_good ?_ ?_
      · cases sub <;> cases s <;> simp only [opOf, Bool.false_eq_true, ite_false, ite_true]
        · exact addCarry_w la lb hx hy
        · exact addOv_w la lb hx hy
        · rw [fits_iff] at hx hy
          simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
          rw [ult_w la lb hx hy, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow]
          omega
        · exact subOv_w la lb hx hy
      · intro hf
        rw [norm_wrap (z := opOf sub x y) hn (Or.inr ⟨rfl, ?_⟩), wrap_fits hn hf]
        rw [eval_bin]
        cases sub
        · exact low_add la lb
        · exact low_sub la lb
    · have h64 : n = 64 := by have := hn.or; omega
      subst h64
      simp only [h32', ite_false, Option.some.injEq] at h
      subst h
      refine keep_good ?_ (fun _ => hr)
      cases sub <;> cases s <;> simp only [opOf, Bool.false_eq_true, ite_false, ite_true]
      · exact addCarry_x ha hb hx hy
      · exact addOv_x ha hb hx hy
      · rw [fits_iff] at hx hy
        simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
        rw [ult_x ha hb hx hy, Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow]
        omega
      · exact subOv_x ha hb hx hy

theorem range64 {n : Nat} {x : Int} (hn : Bits n) (hx : (Ir.IT.mk true n).fits x = true) :
    -9223372036854775808 ≤ x ∧ x < 9223372036854775808 := by
  rw [fits_iff] at hx
  rcases hn.or with rfl | rfl | rfl | rfl <;> simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx <;> omega

theorem low_small {n : Nat} (hn : n = 8 ∨ n = 16) (z : Int) : (BitVec.ofInt 64 z).setWidth n = BitVec.ofInt n z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  rcases hn with rfl | rfl <;> simp only [Nat.reducePow, Int.cast_ofNat_Int] <;> omega

theorem low_zext {n : Nat} (hn : n = 8 ∨ n = 16) (z : Int) : (zextBv n (BitVec.ofInt 64 z)).setWidth n = BitVec.ofInt n z := by
  rw [← low_small hn]
  apply BitVec.eq_of_toNat_eq
  rcases hn with rfl | rfl <;>
    simp only [zextBv, Nat.reduceLeDiff, ge_iff_le, ite_false, BitVec.toNat_setWidth, Nat.reducePow] <;> omega

theorem toInt_small {n : Nat} (hn : n = 8 ∨ n = 16) {z : Int} (h : (Ir.IT.mk true n).fits z = true) : (BitVec.ofInt n z).toInt = z := by
  rw [fits_iff] at h
  rw [BitVec.toInt_ofInt]
  rcases hn with rfl | rfl <;> simp only [ite_true, Nat.reduceSub, Int.reducePow] at h <;> unfold Int.bmod <;>
    simp only [Nat.reducePow, Int.cast_ofNat_Int] <;> split <;> omega

theorem addSubX64_good {ρ : SymEnv} {sub s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.addSubX64 sub s n a b = some o) : Good ρ ⟨s, n⟩ ((Ir.IT.mk s n).keep (opOf sub x y)) o := by
  unfold Arith.addSubX64 at h
  by_cases h32 : n < 32
  rotate_left
  · simp only [h32, ite_false] at h; cases h
  have hn' : n = 8 ∨ n = 16 := by have := hn.or; omega
  simp only [h32, ite_true] at h
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h
    rw [fits_iff] at hx hy
    cases sub
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      have hl : (evalSymExpr ρ (Arith.bin .add .w a b)).setWidth 32 = BitVec.ofInt 32 (x + y) := by
        rw [eval_bin]; exact low_add (lowOf ha) (lowOf hb)
      have hv : evalSymExpr ρ (Arith.bin .add .w a b) = BitVec.ofInt 64 (x + y) := by
        refine val_w (Or.inl rfl) hl ?_ ?_ <;> rcases hn' with rfl | rfl <;>
          simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy <;> omega
      refine keep_good ?_ (fun hf => ?_)
      rotate_left
      · split
        · rw [norm_wrap hn (Or.inl hv)]
          exact congrArg _ (wrap_fits hn hf)
        · exact hv
      rcases hn' with rfl | rfl <;> simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
      all_goals
        rw [ult_w (x := Arith.topOf false _) (lowOf rfl) hl (by simp [Arith.topOf]) (by omega), Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, Int.reducePow,
          Arith.topOf, opOf]
        omega
    · simp only [ite_true, Option.some.injEq] at h
      subst h
      refine keep_good ?_ ?_
      · rcases hn' with rfl | rfl <;> simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx hy
        all_goals
          rw [ult_w (lowOf ha) (lowOf hb) (by omega) (by omega), Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false, ite_true,
            Int.reducePow, opOf]
          omega
      · intro hf
        rw [fits_iff] at hf
        refine val_w (Or.inr (Or.inl rfl)) (by rw [eval_bin]; exact low_sub (lowOf ha) (lowOf hb)) ?_ ?_ <;>
          rcases hn' with rfl | rfl <;>
          simp only [opOf, Bool.false_eq_true, ite_false, ite_true, Int.reducePow] at hx hy hf ⊢ <;> omega
  · simp only [ite_true, Option.some.injEq] at h
    subst h
    have hlow : ∀ {e : SymExpr} {z : Int}, evalSymExpr ρ e = BitVec.ofInt 64 z →
        (evalSymExpr ρ (simpConst (Arith.ext false n e))).setWidth n = BitVec.ofInt n z := by
      intro e z he
      rw [eval_simpConst, eval_ext, he]
      exact low_zext hn' z
    have hp := hlow ha
    have hq := hlow hb
    generalize simpConst (Arith.ext false n a) = p at hp ⊢
    generalize simpConst (Arith.ext false n b) = q at hq ⊢
    have hr : (evalSymExpr ρ (.bin (if sub then .sub else .add) .w p q)).setWidth n = BitVec.ofInt n (opOf sub x y) := by
      cases sub
      · simp only [Bool.false_eq_true, ite_false, evalSymExpr, opOf]
        rw [ArithNarrow.low_add hn', hp, hq, BitVec.ofInt_add]
      · simp only [ite_true, evalSymExpr, opOf]
        rw [ArithNarrow.low_sub hn', hp, hq, ofInt_sub']
    have hw : evalSymExpr ρ (Arith.norm true n (.bin (if sub then .sub else .add) .w p q)) =
        BitVec.ofInt 64 ((Ir.IT.mk true n).wrap (opOf sub x y)) := by
      rw [← norm_wrap (ρ := ρ) (s := true) (e := .const (BitVec.ofInt 64 (opOf sub x y))) hn (Or.inl rfl)]
      unfold Arith.norm
      rw [ite_eq_left (show n < 64 by omega), ite_eq_left (show n < 64 by omega), eval_simpConst, eval_simpConst, eval_ext, eval_ext]
      simp only [ite_true]
      rw [ArithNarrow.sext_is hn' hr]
      exact (ArithNarrow.sext_is hn' (low_small hn' _)).symm
    refine keep_good ?_ (fun hf => by rw [hw, wrap_fits hn hf])
    have hsx : sextBv n (evalSymExpr ρ p) = BitVec.ofInt 64 x := by
      rw [ArithNarrow.sext_is hn' hp, toInt_small hn' hx]
    have hsy : sextBv n (evalSymExpr ρ q) = BitVec.ofInt 64 y := by
      rw [ArithNarrow.sext_is hn' hq, toInt_small hn' hy]
    have hz : -9223372036854775808 ≤ opOf sub x y ∧ opOf sub x y < 9223372036854775808 := by
      rw [fits_iff] at hx hy
      rcases hn' with rfl | rfl <;> cases sub <;>
        simp only [opOf, Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow] at hx hy ⊢ <;> omega
    have hw64 := range64 hn (int_wrap_fits ⟨true, n⟩ (Bits.pos hn) (opOf sub x y))
    have hc : evalSymCond ρ (ovNarrow (if sub then .sub else .add) n p q) =
        (BitVec.ofInt 64 ((Ir.IT.mk true n).wrap (opOf sub x y)) != BitVec.ofInt 64 (opOf sub x y)) := by
      rw [← hw]
      unfold Arith.norm
      rw [ite_eq_left (show n < 64 by omega), eval_simpConst, eval_ext]
      simp only [ovNarrow, evalSymCond, evalSymCmp, ite_true]
      congr 1
      cases sub
      · simp only [Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, evalSymUn, opOf]
        rw [hsx, hsy, BitVec.ofInt_add]
      · simp only [ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, evalSymUn, opOf]
        rw [hsx, hsy, ofInt_sub']
    rw [hc, ArithNarrow.ne_int hw64 hz]
    cases hf : (Ir.IT.mk true n).fits (opOf sub x y)
    · rw [Bool.not_false, bne_iff_ne]
      intro he
      rw [← he, int_wrap_fits _ (Bits.pos hn)] at hf
      cases hf
    · rw [wrap_fits hn hf]; simp

end ArithBin

end Leaf
