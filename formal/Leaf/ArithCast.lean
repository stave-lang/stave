import Leaf.ArithTotal
import Leaf.ArithMagic

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  exprMemLe exprMemLe_const exprMemLe_ite condMemLe_cmp)
open ArithInt ArithBin ArithMul ArithDiv ArithShift ArithTotal

namespace ArithCast

theorem edges {s : Bool} {n : Nat} (hn : Bits n) : 0 ≤ Arith.topOf s n ∧ Arith.botOf s n ≤ 0 ∧
    -9223372036854775808 ≤ Arith.botOf s n ∧ Arith.topOf s n < 18446744073709551616 ∧
    (s = true → Arith.topOf s n < 9223372036854775808) ∧ (s = false → Arith.botOf s n = 0) := by
  rcases hn.or with rfl | rfl | rfl | rfl <;> cases s <;> decide

theorem within {s : Bool} {n : Nat} {x : Int} (hx : (Ir.IT.mk s n).fits x = true) : Arith.botOf s n ≤ x ∧ x ≤ Arith.topOf s n := by
  rw [fits_iff] at hx
  unfold Arith.botOf Arith.topOf
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hx ⊢ <;> omega

theorem satCast_eval {ρ : SymEnv} {s t : Bool} {m n : Nat} {a : SymExpr} {x : Int} (hm : Bits m) (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hx : (Ir.IT.mk s m).fits x = true) :
    evalSymExpr ρ (Arith.satCast s m t n a) = BitVec.ofInt 64 ((Ir.IT.mk t n).clamp x) := by
  have hcl : (Ir.IT.mk t n).clamp x = max (Arith.botOf t n) (min (Arith.topOf t n) x) := by
    unfold Ir.IT.clamp Ir.IT.lo Ir.IT.hi Arith.botOf Arith.topOf; cases t <;> rfl
  have hw := within hx
  have hs := edges (s := s) hm
  have ht := edges (s := t) hn
  rw [hcl]
  unfold Arith.satCast
  dsimp only
  generalize Arith.topOf s m = ts at hw hs ⊢
  generalize Arith.botOf s m = bs at hw hs ⊢
  generalize Arith.topOf t n = tt at ht ⊢
  generalize Arith.botOf t n = bt at ht ⊢
  have h1 : evalSymExpr ρ (if ts ≤ tt then a else .ite (.cmp (if s then .slt else .ult) .x (Arith.lit tt) a) (Arith.lit tt) a) =
      BitVec.ofInt 64 (min tt x) := by
    split
    · rw [ha, Int.min_eq_right (by omega)]
    · rename_i hlt
      rw [eval_ite]
      have hc : evalSymCond ρ (.cmp (if s then .slt else .ult) .x (Arith.lit tt) a) = decide (tt < x) := by
        cases s
        · have := hs.2.2.2.2.2 rfl
          exact ult_x (lit_x ρ _) ha (by omega) (by omega)
        · have := hs.2.2.2.2.1 rfl
          exact slt_x (lit_x ρ _) ha (by omega) (by omega)
      rw [hc, lit_x, ha]
      by_cases h : tt < x
      · rw [ite_eq_left (by simpa using h), Int.min_eq_left (by omega)]
      · rw [ite_eq_right (by simpa using h), Int.min_eq_right (by omega)]
  split
  · rw [h1, Int.max_eq_right (by omega)]
  · rename_i hlt
    have hst : s = true := by
      cases s
      · have := hs.2.2.2.2.2 rfl; omega
      · rfl
    have := hs.2.2.2.2.1 hst
    rw [eval_ite, slt_x h1 (lit_x ρ _) (by omega) (by omega), lit_x, h1]
    by_cases h : min tt x < bt
    · rw [ite_eq_left (by simpa using h), Int.max_eq_left (by omega)]
    · rw [ite_eq_right (by simpa using h), Int.max_eq_right (by omega)]

theorem satCast_le {k : Nat} {s t : Bool} {m n : Nat} {a : SymExpr} (ha : exprMemLe k a) :
    exprMemLe k (Arith.satCast s m t n a) := by
  have hc := fun z => exprMemLe_const (bound := k) (BitVec.ofInt 64 z)
  have hr : exprMemLe k (if Arith.topOf s m ≤ Arith.topOf t n then a
      else .ite (.cmp (if s then .slt else .ult) .x (Arith.lit (Arith.topOf t n)) a) (Arith.lit (Arith.topOf t n)) a) := by
    split
    · exact ha
    · exact exprMemLe_ite (condMemLe_cmp _ _ (hc _) ha) (hc _) ha
  unfold Arith.satCast
  dsimp only
  split
  · exact hr
  · exact exprMemLe_ite (condMemLe_cmp _ _ hr (hc _)) (hc _) hr

theorem smulh_wide {x y : Int} (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808) :
    evalSymBin .smulh .x (BitVec.ofInt 64 x) (BitVec.ofInt 64 y) = BitVec.ofInt 64 (x * y / 18446744073709551616) := by
  simp only [evalSymBin]
  rw [toInt_of hx.1 hx.2, toInt_of hy.1 hy.2]
  have h := mul_abs (x := x) (y := y) (B := 9223372036854775808) (by omega) (by omega)
  generalize x * y = p at h ⊢
  simp only [Nat.reduceMul] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow, Int.cast_ofNat_Int]
  omega

theorem umulh_wide {x y : Nat} (hx : x < 18446744073709551616) (hy : y < 18446744073709551616) :
    evalSymBin .umulh .x (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 18446744073709551616) := by
  simp only [evalSymBin]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem high_fits {s : Bool} {n : Nat} {x y : Int} (hn : n = 32 ∨ n = 64) (hx : (Ir.IT.mk s n).fits x = true)
    (hy : (Ir.IT.mk s n).fits y = true) : (Ir.IT.mk s n).fits (x * y / 2 ^ n) = true := by
  rw [fits_iff] at hx hy ⊢
  rcases hn with rfl | rfl <;> cases s <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.reduceSub, Int.reducePow] at hx hy ⊢
  · have h1 := Int.mul_nonneg hx.1 hy.1
    have h2 := mul_abs (x := x) (y := y) (B := 4294967295) (by omega) (by omega)
    generalize x * y = p at h1 h2 ⊢
    simp only [Nat.reduceMul] at h2
    omega
  · have h2 := mul_abs (x := x) (y := y) (B := 2147483648) (by omega) (by omega)
    generalize x * y = p at h2 ⊢
    simp only [Nat.reduceMul] at h2
    omega
  · have h1 := Int.mul_nonneg hx.1 hy.1
    have h2 := mul_abs (x := x) (y := y) (B := 18446744073709551615) (by omega) (by omega)
    generalize x * y = p at h1 h2 ⊢
    simp only [Nat.reduceMul] at h2
    omega
  · have h2 := mul_abs (x := x) (y := y) (B := 9223372036854775808) (by omega) (by omega)
    generalize x * y = p at h2 ⊢
    simp only [Nat.reduceMul] at h2
    omega

theorem wideOf_eval {ρ : SymEnv} {s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} (hn : n = 32 ∨ n = 64)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true) :
    evalSymExpr ρ (Arith.wideOf s n a b).1 = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap (x * y / 2 ^ n)) ∧
      evalSymExpr ρ (Arith.wideOf s n a b).2 = BitVec.ofInt 64 ((Ir.IT.mk s n).wrap (x * y)) := by
  have hbn : Bits n := ⟨by omega⟩
  have hp := mul_x ha hb
  rw [wrap_fits hbn (high_fits hn hx hy)]
  unfold Arith.wideOf
  rcases hn with rfl | rfl
  · rw [ite_eq_right (by omega)]
    refine ⟨?_, norm_wrap hbn (Or.inl hp)⟩
    have hr := prod_small (Or.inr (Or.inr rfl)) hx hy
    cases s
    · simp only [Bool.false_eq_true, ite_false] at hr ⊢
      have h0 := prod_nonneg hx hy
      obtain ⟨p, hpn⟩ := Int.eq_ofNat_of_zero_le h0
      rw [hpn] at hp hr ⊢
      rw [BitVec.ofInt_natCast] at hp
      rw [ArithMagic.lsr_nat hp (by omega) (by omega), ← BitVec.ofInt_natCast]
      congr 1
    · simp only [ite_true] at hr ⊢
      exact asr_x hp hr rfl (by omega)
  · rw [ite_eq_left rfl]
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [eval_bin, ha, hb]
      cases s
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨i, rfl, _, hi⟩ := nat_of hbn hx
        obtain ⟨j, rfl, _, hj⟩ := nat_of hbn hy
        rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast, umulh_wide hi hj, ← BitVec.ofInt_natCast]
        congr 1
      · simp only [ite_true]
        exact smulh_wide (range64 hbn hx) (range64 hbn hy)
    · dsimp only
      rw [hp]
      have h := norm_wrap (s := s) (e := Arith.bin .mul .x a b) hbn (Or.inl hp)
      unfold Arith.norm at h
      rw [ite_eq_right (by omega), hp] at h
      exact h

theorem wideOf_le {k n : Nat} {s : Bool} {a b : SymExpr} (ha : exprMemLe k a) (hb : exprMemLe k b) :
    exprMemLe k (Arith.wideOf s n a b).1 ∧ exprMemLe k (Arith.wideOf s n a b).2 := by
  have hp := fun op => ArithMem.bin_le op .x ha hb
  unfold Arith.wideOf
  split
  · exact ⟨hp _, hp _⟩
  · exact ⟨ArithMem.bin_le _ _ (hp _) (exprMemLe_const _), ArithMem.norm_le _ _ (hp _)⟩

end ArithCast

end Leaf
