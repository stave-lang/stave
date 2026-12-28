import Leaf.Arith

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv)

namespace ArithInt

def W (z : Int) : BitVec 64 := (BitVec.ofInt 32 z).setWidth 64

theorem toInt_of {z : Int} (h1 : -9223372036854775808 ≤ z) (h2 : z < 9223372036854775808) :
    (BitVec.ofInt 64 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  simp only [Nat.reducePow, Int.cast_ofNat_Int] at *
  omega

theorem toNat_of {z : Int} (h1 : 0 ≤ z) (h2 : z < 18446744073709551616) :
    ((BitVec.ofInt 64 z).toNat : Int) = z := by
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem toNat_neg {z : Int} (h1 : -9223372036854775808 ≤ z) (h2 : z < 0) :
    ((BitVec.ofInt 64 z).toNat : Int) = z + 18446744073709551616 := by
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem toInt32_of {z : Int} (h1 : -2147483648 ≤ z) (h2 : z < 2147483648) :
    (BitVec.ofInt 32 z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  unfold Int.bmod
  simp only [Nat.reducePow, Int.cast_ofNat_Int] at *
  omega

theorem toNat32_of {z : Int} (h1 : 0 ≤ z) (h2 : z < 4294967296) :
    ((BitVec.ofInt 32 z).toNat : Int) = z := by
  rw [BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem low_ofInt (z : Int) : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem low_W (z : Int) : (W z).setWidth 32 = BitVec.ofInt 32 z := by
  unfold W
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have := (BitVec.ofInt 32 z).isLt
  simp only [Nat.reducePow] at *
  omega

theorem low_mask (v : BitVec 64) : (A64.State.maskWidth .w v).setWidth 32 = v.setWidth 32 := by
  simp only [A64.State.maskWidth]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem mask_of_low {v : BitVec 64} {z : Int} (h : v.setWidth 32 = BitVec.ofInt 32 z) :
    A64.State.maskWidth .w v = W z := by
  simp only [A64.State.maskWidth, h, W]

theorem W_of {z : Int} (h1 : 0 ≤ z) (h2 : z < 4294967296) : W z = BitVec.ofInt 64 z := by
  unfold W
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem zext32_eq (v : BitVec 64) : zextBv 32 v = A64.State.maskWidth .w v := rfl

theorem sext32_low {v : BitVec 64} {z : Int} (h : v.setWidth 32 = BitVec.ofInt 32 z)
    (h1 : -2147483648 ≤ z) (h2 : z < 2147483648) : sextBv 32 v = BitVec.ofInt 64 z := by
  simp only [sextBv, show ¬ (32 ≥ 64) by omega, ite_false, h]
  rw [BitVec.signExtend, toInt32_of h1 h2]

theorem low_add {a b : BitVec 64} {x y : Int} (ha : a.setWidth 32 = BitVec.ofInt 32 x)
    (hb : b.setWidth 32 = BitVec.ofInt 32 y) :
    (evalSymBin .add .w a b).setWidth 32 = BitVec.ofInt 32 (x + y) := by
  simp only [evalSymBin]
  rw [low_mask, BitVec.setWidth_add _ _ (by omega), low_mask, low_mask, ha, hb, BitVec.ofInt_add]

theorem low_mul {a b : BitVec 64} {x y : Int} (ha : a.setWidth 32 = BitVec.ofInt 32 x)
    (hb : b.setWidth 32 = BitVec.ofInt 32 y) :
    (evalSymBin .mul .w a b).setWidth 32 = BitVec.ofInt 32 (x * y) := by
  simp only [evalSymBin]
  rw [low_mask, BitVec.setWidth_mul _ _ (by omega), low_mask, low_mask, ha, hb, BitVec.ofInt_mul]

theorem ofInt_sub' (w : Nat) (x y : Int) : BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem low_sub {a b : BitVec 64} {x y : Int} (ha : a.setWidth 32 = BitVec.ofInt 32 x)
    (hb : b.setWidth 32 = BitVec.ofInt 32 y) :
    (evalSymBin .sub .w a b).setWidth 32 = BitVec.ofInt 32 (x - y) := by
  simp only [evalSymBin]
  rw [low_mask, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_neg_of_le (by omega), low_mask, low_mask, ha, hb,
    ofInt_sub', BitVec.sub_eq_add_neg]

theorem mask_bin (op : A64Leaf.SymBin) (h : op = .add ∨ op = .sub ∨ op = .mul) (a b : BitVec 64) :
    A64.State.maskWidth .w (evalSymBin op .w a b) = evalSymBin op .w a b := by
  have h2 : ∀ v : BitVec 64, A64.State.maskWidth .w (A64.State.maskWidth .w v) = A64.State.maskWidth .w v := by
    intro v
    simp only [A64.State.maskWidth]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  rcases h with rfl | rfl | rfl <;> simp only [evalSymBin, h2]

theorem eval_bin (ρ : SymEnv) (op : A64Leaf.SymBin) (wd : A64.Width) (a b : SymExpr) :
    evalSymExpr ρ (Arith.bin op wd a b) = evalSymBin op wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  rw [Arith.bin, eval_simpConst]; rfl

theorem eval_ext (ρ : SymEnv) (s : Bool) (n : Nat) (e : SymExpr) :
    evalSymExpr ρ (Arith.ext s n e) = if s then sextBv n (evalSymExpr ρ e) else zextBv n (evalSymExpr ρ e) := by
  cases s <;> rfl

theorem eval_low (ρ : SymEnv) (e : SymExpr) :
    evalSymExpr ρ (Arith.low e) = A64.State.maskWidth .w (evalSymExpr ρ e) := rfl

theorem litOf_some {b : SymExpr} {c : BitVec 64} (h : Arith.litOf b = some c) : b = .const c := by
  unfold Arith.litOf at h
  split at h
  · cases h; rfl
  · cases h

structure Bits (n : Nat) : Prop where
  or : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

theorem fits_iff {s : Bool} {n : Nat} {z : Int} : (Ir.IT.mk s n).fits z = true ↔
    (if s then -(2 ^ (n - 1) : Int) ≤ z ∧ z < 2 ^ (n - 1) else 0 ≤ z ∧ z < 2 ^ n) := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi
  cases s
  · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem sext_ofInt {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32) (z : Int) :
    sextBv n (BitVec.ofInt 64 z) = BitVec.ofInt 64 (z.bmod (2 ^ n)) := by
  rcases hn with rfl | rfl | rfl
  all_goals
    simp only [sextBv]
    rw [ite_eq_right (by omega), BitVec.signExtend, BitVec.toInt_setWidth, BitVec.toNat_ofInt]
    refine congrArg (BitVec.ofInt 64) ?_
    unfold Int.bmod
    simp only [Nat.reducePow, Int.cast_ofNat_Int]
    omega

theorem zext_ofInt {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32) (z : Int) :
    zextBv n (BitVec.ofInt 64 z) = BitVec.ofInt 64 (z % (2 ^ n)) := by
  rcases hn with rfl | rfl | rfl
  all_goals
    simp only [zextBv]
    rw [ite_eq_right (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    simp only [Nat.reducePow, Int.cast_ofNat_Int, Int.reducePow]
    omega

theorem bmod_range {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32) (z : Int) :
    -9223372036854775808 ≤ z.bmod (2 ^ n) ∧ z.bmod (2 ^ n) < 9223372036854775808 := by
  rcases hn with rfl | rfl | rfl <;> unfold Int.bmod <;> simp only [Nat.reducePow, Int.cast_ofNat_Int] <;> omega

theorem toNat_mod {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32) (z : Int) :
    ((BitVec.ofInt 64 (z % 2 ^ n)).toNat : Int) = z % 2 ^ n := by
  rcases hn with rfl | rfl | rfl <;> simp only [Int.reducePow] <;> exact toNat_of (by omega) (by omega)

theorem ofInt_inj {x y : Int} (h1 : -9223372036854775808 ≤ x) (h2 : x < 9223372036854775808)
    (h3 : -9223372036854775808 ≤ y) (h4 : y < 9223372036854775808) :
    (BitVec.ofInt 64 x = BitVec.ofInt 64 y) ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toInt h
    rwa [toInt_of h1 h2, toInt_of h3 h4] at this
  · intro h; rw [h]

theorem ofInt_injU {x y : Int} (h1 : 0 ≤ x) (h2 : x < 18446744073709551616)
    (h3 : 0 ≤ y) (h4 : y < 18446744073709551616) :
    (BitVec.ofInt 64 x = BitVec.ofInt 64 y) ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun v : BitVec 64 => (v.toNat : Int)) h
    simpa only [toNat_of h1 h2, toNat_of h3 h4] using this
  · intro h; rw [h]

theorem and_high {n : Nat} (hn : n < 64) (v : BitVec 64) :
    (v &&& Arith.highMask n = 0#64) ↔ v.toNat < 2 ^ n := by
  have hbit : ∀ i, (Arith.highMask n).getLsbD i = (decide (i < 64) && !decide (i < n)) := by
    intro i
    unfold Arith.highMask
    rw [BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 64 <;> simp [h]
  constructor
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have := congrArg (fun x : BitVec 64 => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, hbit, BitVec.getLsbD_zero] at this
    by_cases h64 : i < 64
    · have h2 : v.getLsbD i = false := by simpa only [h64, show ¬ i < n by omega, decide_true, decide_false, Bool.not_false, Bool.and_self, Bool.and_true] using this
      exact h2
    · exact BitVec.getLsbD_of_ge v i (by omega)
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hbit, BitVec.getLsbD_zero]
    by_cases hin : i < n
    · simp [hin]
    · have : v.getLsbD i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]

theorem mul_abs {x y : Int} {B : Nat} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) : (x * y).natAbs ≤ B * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy

theorem outArm_eval {ρ : SymEnv} {s : Bool} {n : Nat} {r : SymExpr} {z : Int}
    (hn : n = 8 ∨ n = 16 ∨ n = 32) (hr : evalSymExpr ρ r = BitVec.ofInt 64 z)
    (h1 : -9223372036854775808 ≤ z) (h2 : z < if s then 9223372036854775808 else 18446744073709551616) :
    evalSymCond ρ (Arith.outArm s n r) = !(Ir.IT.mk s n).fits z := by
  cases s
  · simp only [Arith.outArm, Bool.false_eq_true, ite_false, evalSymCond, evalSymCmp, evalSymExpr, evalSymBin,
      A64.State.maskWidth, Arith.zero, hr] at h2 ⊢
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false]
    rw [and_high (by omega)]
    by_cases hz : 0 ≤ z
    · have := toNat_of hz h2
      rcases hn with rfl | rfl | rfl <;> simp only [Nat.reducePow, Int.reducePow] <;> omega
    · have := toNat_neg h1 (by omega)
      rcases hn with rfl | rfl | rfl <;> simp only [Nat.reducePow, Int.reducePow] <;> omega
  · simp only [Arith.outArm, ite_true, evalSymCond, evalSymCmp, eval_simpConst, eval_ext, hr] at h2 ⊢
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, ite_true]
    rw [sext_ofInt hn, ofInt_inj (bmod_range hn z).1 (bmod_range hn z).2 h1 h2]
    rcases hn with rfl | rfl | rfl
    all_goals
      unfold Int.bmod
      simp only [Nat.reducePow, Int.cast_ofNat_Int, Nat.reduceSub, Int.reducePow]
      omega

theorem outX64_eval {ρ : SymEnv} {s : Bool} {n : Nat} {r : SymExpr} {z : Int}
    (hn : n = 8 ∨ n = 16 ∨ n = 32) (hr : evalSymExpr ρ r = BitVec.ofInt 64 z)
    (h1 : -9223372036854775808 ≤ z) (h2 : z < if s then 9223372036854775808 else 18446744073709551616) :
    evalSymCond ρ (Arith.outX64 s n r) = !(Ir.IT.mk s n).fits z := by
  cases s
  · simp only [Arith.outX64, Bool.false_eq_true, ite_false, evalSymCond, evalSymCmp, eval_simpConst, eval_ext, hr] at h2 ⊢
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff, Bool.false_eq_true, ite_false]
    rw [zext_ofInt hn, ← BitVec.toNat_inj]
    by_cases hz : 0 ≤ z
    · have e1 := toNat_of hz h2
      have e2 := toNat_mod hn z
      rcases hn with rfl | rfl | rfl
      all_goals
        simp only [Int.reducePow] at e2 ⊢
        omega
    · have e1 := toNat_neg h1 (by omega)
      have e2 := toNat_mod hn z
      rcases hn with rfl | rfl | rfl
      all_goals
        simp only [Int.reducePow] at e2 ⊢
        omega
  · exact outArm_eval (s := true) hn hr h1 h2

theorem norm_wrap {ρ : SymEnv} {s : Bool} {n : Nat} {e : SymExpr} {z : Int} (hn : Bits n)
    (h : evalSymExpr ρ e = BitVec.ofInt 64 z ∨ (n = 32 ∧ (evalSymExpr ρ e).setWidth 32 = BitVec.ofInt 32 z)) :
    evalSymExpr ρ (Arith.norm s n e) = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap z) := by
  have hw : ∀ m : Nat, (m = 8 ∨ m = 16 ∨ m = 32 ∨ m = 64) →
      (Ir.IT.mk s m).wrap z = if s then z.bmod (2 ^ m) else z % (2 ^ m) := by
    intro m hm
    unfold Ir.IT.wrap Ir.IT.rep Int.bmod
    rcases hm with rfl | rfl | rfl | rfl <;> cases s <;>
      simp only [Nat.reducePow, Nat.reduceSub, Int.cast_ofNat_Int, Bool.false_eq_true, false_and, true_and, ite_false,
        ite_true, Int.reducePow] <;> omega
  unfold Arith.norm
  by_cases h64 : n = 64
  · subst h64
    rw [ite_eq_right (by omega), hw 64 (by omega)]
    rcases h with h | h
    · rw [h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
      unfold Int.bmod
      cases s <;> simp only [Nat.reducePow, Int.cast_ofNat_Int, Bool.false_eq_true, ite_false, ite_true, Int.reducePow] <;> omega
    · exact absurd h.1 (by omega)
  · have hn' : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
    rw [ite_eq_left (by omega), eval_simpConst, eval_ext, hw n hn.or]
    rcases h with h | ⟨rfl, h⟩
    · rw [h]
      cases s
      · simp only [Bool.false_eq_true, ite_false]; exact zext_ofInt hn' z
      · simp only [ite_true]; exact sext_ofInt hn' z
    · have hv : sextBv 32 (evalSymExpr ρ e) = sextBv 32 (BitVec.ofInt 64 z) := by
        simp only [sextBv, h, low_ofInt, show ¬ (32 ≥ 64) by omega, ite_false]
      have hv2 : zextBv 32 (evalSymExpr ρ e) = zextBv 32 (BitVec.ofInt 64 z) := by
        simp only [zextBv, h, low_ofInt, show ¬ (32 ≥ 64) by omega, ite_false]
      cases s
      · simp only [Bool.false_eq_true, ite_false]; rw [hv2]; exact zext_ofInt hn' z
      · simp only [ite_true]; rw [hv]; exact sext_ofInt hn' z

end ArithInt

end Leaf
