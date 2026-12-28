import Leaf.ArithMul

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymEnv evalSymExpr evalSymCond evalSymBin evalSymCmp evalSymUn eval_simpConst
  sextBv zextBv)
open ArithInt ArithBin ArithMul

namespace ArithDiv

def divRes (t : Ir.IT) (rem : Bool) (x y : Int) : Ir.Res :=
  if y = 0 then .trap .divByZero
  else if t.fits (x.tdiv y) then .ok (if rem then x.tmod y else x.tdiv y) else .trap .overflow

theorem run_div (t : Ir.IT) (x y : Int) : Ir.Arith.run t .div x y = divRes t false x y := by
  simp only [Ir.Arith.run, divRes, Ir.IT.keep, Bool.false_eq_true, ite_false]

theorem run_rem (t : Ir.IT) (x y : Int) : Ir.Arith.run t .rem x y = divRes t true x y := by
  simp only [Ir.Arith.run, divRes, ite_true]

theorem tdiv_fits {n : Nat} {x y : Int} (hn : Bits n) (hx : (Ir.IT.mk true n).fits x = true) (hy : y ≠ 0) :
    (Ir.IT.mk true n).fits (x.tdiv y) = !(decide (x = -(2 ^ (n - 1))) && decide (y = -1)) := by
  rw [fits_iff] at hx
  simp only [ite_true] at hx
  have hP : (1 : Int) ≤ 2 ^ (n - 1) := by rcases hn.or with rfl | rfl | rfl | rfl <;> decide
  generalize hp : (2 : Int) ^ (n - 1) = p at hx hP ⊢
  rw [Bool.eq_iff_iff, fits_iff]
  simp only [ite_true, hp, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h1 : y = -1
  · subst h1
    rw [Int.tdiv_neg, Int.tdiv_one]
    omega
  · by_cases h2 : y = 1
    · subst h2
      rw [Int.tdiv_one]
      omega
    · have hq : (x.tdiv y).natAbs = x.natAbs / y.natAbs := Int.natAbs_tdiv x y
      have hle : x.natAbs / y.natAbs ≤ x.natAbs / 2 := Nat.div_le_div_left (by omega) (by decide)
      rw [← hq] at hle
      omega

theorem tmod_fits {s : Bool} {n : Nat} {x y : Int} (hx : (Ir.IT.mk s n).fits x = true) (hy : s = false → 0 ≤ y) :
    (Ir.IT.mk s n).fits (x.tmod y) = true := by
  rw [fits_iff] at hx ⊢
  have ha : (x.tmod y).natAbs ≤ x.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  cases s
  · simp only [Bool.false_eq_true, ite_false] at hx ⊢
    have := Int.tmod_nonneg y hx.1
    omega
  · simp only [ite_true] at hx ⊢
    by_cases h0 : 0 ≤ x
    · have := Int.tmod_nonneg y h0
      omega
    · have h1 := Int.tmod_nonneg (a := -x) y (by omega)
      rw [Int.neg_tmod] at h1
      omega

theorem eqz_x {ρ : SymEnv} {b : SymExpr} {y : Int} (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hy : -9223372036854775808 ≤ y ∧ y < 18446744073709551616) :
    evalSymCond ρ (.cmp .eq .x b Arith.zero) = decide (y = 0) := by
  simp only [evalSymCond, evalSymCmp, hb, Arith.zero, evalSymExpr]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofInt]
  simp only [Nat.reducePow, Int.cast_ofNat_Int, show (0#64).toNat = 0 from rfl]
  omega

theorem eql_x {ρ : SymEnv} {a : SymExpr} {x z : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hz : -9223372036854775808 ≤ z ∧ z < 9223372036854775808) :
    evalSymCond ρ (.cmp .eq .x a (Arith.lit z)) = decide (x = z) := by
  simp only [evalSymCond, evalSymCmp, ha, Arith.lit, evalSymExpr]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact ofInt_inj hx.1 hx.2 hz.1 hz.2

theorem range64u {s : Bool} {n : Nat} {x : Int} (hn : Bits n) (hx : (Ir.IT.mk s n).fits x = true) :
    -9223372036854775808 ≤ x ∧ x < 18446744073709551616 := by
  cases s
  · rw [fits_iff] at hx
    rcases hn.or with rfl | rfl | rfl | rfl <;>
      simp only [Bool.false_eq_true, ite_false, Int.reducePow] at hx <;> omega
  · have := range64 hn hx; omega

theorem min_range {n : Nat} (hn : Bits n) : -9223372036854775808 ≤ Arith.botOf true n ∧ Arith.botOf true n < 9223372036854775808 := by
  rcases hn.or with rfl | rfl | rfl | rfl <;> decide

theorem ovX64_eval {ρ : SymEnv} {n : Nat} {a b : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk true n).fits x = true) (hy : (Ir.IT.mk true n).fits y = true) :
    evalSymCond ρ (Arith.ovX64 n a b) = (decide (x = -(2 ^ (n - 1))) && decide (y = -1)) := by
  change (evalSymCond ρ (.cmp .eq .x a (Arith.lit (Arith.botOf true n))) &&
    evalSymCond ρ (.cmp .eq .x b (Arith.lit (-1)))) = _
  rw [eql_x ha (range64 hn hx) (min_range hn), eql_x hb (range64 hn hy) (by decide)]
  rfl

theorem ovArm_eval {ρ : SymEnv} {n : Nat} {a b : SymExpr} {x y : Int} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk true n).fits x = true) (hy : (Ir.IT.mk true n).fits y = true) :
    evalSymCond ρ (Arith.ovArm n a b) = (decide (x = -(2 ^ (n - 1))) && decide (y = -1)) := by
  have h1 : evalSymExpr ρ (.bin .add .x b (.const 1#64)) = BitVec.ofInt 64 (y + 1) := by
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, hb, BitVec.ofInt_add]; rfl
  have h2 : evalSymExpr ρ (.bin .sub .x a (Arith.lit (Arith.botOf true n))) = BitVec.ofInt 64 (x - Arith.botOf true n) := by
    simp only [evalSymExpr, evalSymBin, A64.State.maskWidth, ha, ofInt_sub', Arith.lit]
  have hx' := range64 hn hx
  have hy' := range64 hn hy
  have hm := min_range hn
  have hneg : Arith.botOf true n ≤ 0 := by rcases hn.or with rfl | rfl | rfl | rfl <;> decide
  change (evalSymCond ρ (.cmp .eq .x (.bin .add .x b (.const 1#64)) Arith.zero) &&
    evalSymCond ρ (.cmp .eq .x (.bin .sub .x a (Arith.lit (Arith.botOf true n))) Arith.zero)) = _
  rw [eqz_x h1 (by omega), eqz_x h2 (by omega), Bool.and_comm]
  have hb0 : Arith.botOf true n = -(2 ^ (n - 1)) := rfl
  rw [hb0] at hm hneg ⊢
  generalize (2 : Int) ^ (n - 1) = p at hm hneg ⊢
  congr 1 <;> rw [decide_eq_decide] <;> omega

theorem nat_of {n : Nat} {x : Int} (hn : Bits n) (hx : (Ir.IT.mk false n).fits x = true) :
    ∃ m : Nat, x = m ∧ m < 2 ^ n ∧ m < 18446744073709551616 := by
  rw [fits_iff] at hx
  simp only [Bool.false_eq_true, ite_false] at hx
  refine ⟨x.toNat, by omega, ?_⟩
  rcases hn.or with rfl | rfl | rfl | rfl <;> simp only [Int.reducePow, Nat.reducePow] at hx ⊢ <;> omega

theorem udiv_x {ρ : SymEnv} {a b : SymExpr} {m k : Nat} (ha : evalSymExpr ρ a = BitVec.ofInt 64 m)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 k) (hm : m < 18446744073709551616) (hk : k < 18446744073709551616)
    (h0 : k ≠ 0) : evalSymExpr ρ (Arith.bin .udiv .x a b) = BitVec.ofInt 64 ((m : Int).tdiv k) := by
  rw [eval_bin, ha, hb, ← Int.ofNat_tdiv, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk, ite_eq_right (by simpa using h0)]

theorem sdiv_x {ρ : SymEnv} {a b : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808) (h0 : y ≠ 0) :
    evalSymExpr ρ (Arith.bin .sdiv .x a b) = BitVec.ofInt 64 (x.tdiv y) := by
  rw [eval_bin, ha, hb]
  simp only [evalSymBin, A64.State.maskWidth, toInt_of hx.1 hx.2, toInt_of hy.1 hy.2]
  rw [ite_eq_right (by simpa using h0)]

theorem msub {ρ : SymEnv} {a b q : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hq : evalSymExpr ρ q = BitVec.ofInt 64 (x.tdiv y)) :
    evalSymExpr ρ (Arith.bin .sub .x a (.bin .mul .x q b)) = BitVec.ofInt 64 (x.tmod y) := by
  have hm : evalSymExpr ρ (.bin .mul .x q b) = BitVec.ofInt 64 (y * x.tdiv y) := by
    rw [Int.mul_comm, BitVec.ofInt_mul, ← hq, ← hb]; rfl
  rw [sub_x ha hm, Int.tmod_def]

theorem mask_nat {m : Nat} (hm : m < 4294967296) : (A64.State.maskWidth .w (BitVec.ofNat 64 m)).toNat = m := by
  simp only [A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem small_w {m : Nat} (hm : m < 4294967296) : A64.State.maskWidth .w (BitVec.ofNat 64 m) = BitVec.ofNat 64 m := by
  apply BitVec.eq_of_toNat_eq
  rw [mask_nat hm, BitVec.toNat_ofNat]
  simp only [Nat.reducePow]
  omega

theorem u_w {ρ : SymEnv} {a b : SymExpr} {m k : Nat} (rem : Bool) (ha : evalSymExpr ρ a = BitVec.ofInt 64 m)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 k) (hm : m < 4294967296) (hk : k < 4294967296)
    (h0 : k ≠ 0) : evalSymExpr ρ (Arith.bin (if rem then .umod else .udiv) .w a b) =
      BitVec.ofInt 64 (if rem then (m : Int).tmod k else (m : Int).tdiv k) := by
  rw [eval_bin, ha, hb, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  cases rem
  · simp only [Bool.false_eq_true, ite_false]
    rw [← Int.ofNat_tdiv, BitVec.ofInt_natCast]
    simp only [evalSymBin, mask_nat hm, mask_nat hk]
    rw [ite_eq_right (by simpa using h0), small_w (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm)]
  · simp only [ite_true]
    rw [← Int.ofNat_tmod, BitVec.ofInt_natCast]
    simp only [evalSymBin, mask_nat hm, mask_nat hk]
    rw [ite_eq_right (by simpa using h0), small_w (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hm)]

theorem umod_x {ρ : SymEnv} {a b : SymExpr} {m k : Nat} (ha : evalSymExpr ρ a = BitVec.ofInt 64 m)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 k) (hm : m < 18446744073709551616) (hk : k < 18446744073709551616)
    (h0 : k ≠ 0) : evalSymExpr ρ (Arith.bin .umod .x a b) = BitVec.ofInt 64 ((m : Int).tmod k) := by
  rw [eval_bin, ha, hb, ← Int.ofNat_tmod, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hk, ite_eq_right (by simpa using h0)]

theorem smod_x {ρ : SymEnv} {a b : SymExpr} {x y : Int} (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808)
    (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808) (h0 : y ≠ 0) :
    evalSymExpr ρ (Arith.bin .smod .x a b) = BitVec.ofInt 64 (x.tmod y) := by
  rw [eval_bin, ha, hb]
  simp only [evalSymBin, A64.State.maskWidth, toInt_of hx.1 hx.2, toInt_of hy.1 hy.2]
  rw [ite_eq_right (by simpa using h0)]

theorem s_w {ρ : SymEnv} {a b : SymExpr} {x y : Int} (rem : Bool) (ha : evalSymExpr ρ a = BitVec.ofInt 64 x)
    (hb : evalSymExpr ρ b = BitVec.ofInt 64 y) (hx : -2147483648 ≤ x ∧ x < 2147483648)
    (hy : -2147483648 ≤ y ∧ y < 2147483648) (h0 : y ≠ 0) :
    (evalSymExpr ρ (Arith.bin (if rem then .smod else .sdiv) .w a b)).setWidth 32 =
      BitVec.ofInt 32 (if rem then x.tmod y else x.tdiv y) := by
  have hW : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := by
    intro v
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have := v.isLt
    simp only [Nat.reducePow] at *
    omega
  rw [eval_bin]
  cases rem <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, evalSymBin, low_mask, ha, hb, low_ofInt, toInt32_of hx.1 hx.2,
      toInt32_of hy.1 hy.2] <;>
    rw [ite_eq_right (by simpa using h0), hW]

theorem divVar_good {ρ : SymEnv} {x86 rem s : Bool} {n : Nat} {a b : SymExpr} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hb : evalSymExpr ρ b = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk s n).fits x = true) (hy : (Ir.IT.mk s n).fits y = true)
    (h : Arith.divVar x86 rem s n a b = some o) : Good ρ ⟨s, n⟩ (divRes ⟨s, n⟩ rem x y) o := by
  have hz := eqz_x hb (range64u hn hy)
  unfold Arith.divVar at h
  simp only [Option.some.injEq] at h
  subst h
  unfold divRes
  by_cases h0 : y = 0
  · simp only [h0, ite_true, Good]
    unfold Arith.divTraps
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, firstTrap, hz, h0, decide_true]
  · simp only [h0, ite_false]
    have hrem : (Ir.IT.mk s n).fits (x.tmod y) = true := by
      apply tmod_fits hx
      intro hs; subst hs
      rw [fits_iff] at hy
      simp only [Bool.false_eq_true, ite_false] at hy
      exact hy.1
    cases s
    · obtain ⟨m, rfl, hm, hm64⟩ := nat_of hn hx
      obtain ⟨k, rfl, hk, hk64⟩ := nat_of hn hy
      have hk0 : k ≠ 0 := by omega
      have hfit : (Ir.IT.mk false n).fits ((m : Int).tdiv k) = true := by
        rw [fits_iff]
        simp only [Bool.false_eq_true, ite_false]
        rw [← Int.ofNat_tdiv, show ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) by rw [Int.natCast_pow]; rfl]
        have := Nat.lt_of_le_of_lt (Nat.div_le_self m k) hm
        generalize m / k = q at this ⊢
        omega
      simp only [hfit, ite_true, Good]
      refine ⟨?_, ?_, ?_⟩
      · unfold Arith.divTraps
        simp only [Bool.false_eq_true, ite_false, firstTrap, hz, h0, decide_false]
      · cases x86
        · simp only [Bool.false_eq_true, ite_false]
          have hq := udiv_x ha hb hm64 hk64 hk0
          cases rem
          · simp only [Bool.false_eq_true, ite_false]; exact hq
          · simp only [ite_true]; exact msub ha hb hq
        · simp only [ite_true]
          by_cases h32 : n ≤ 32
          · simp only [h32, ite_true, Bool.false_eq_true, ite_false]
            have hle : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h32
            have := u_w rem ha hb (by omega) (by omega) hk0
            cases rem <;> exact this
          · simp only [h32, ite_false]
            cases rem
            · exact udiv_x ha hb hm64 hk64 hk0
            · exact umod_x ha hb hm64 hk64 hk0
      · cases rem
        · exact hfit
        · exact hrem
    · have hx' := range64 hn hx
      have hy' := range64 hn hy
      have hov : evalSymCond ρ (if x86 then Arith.ovX64 n a b else Arith.ovArm n a b) = !(Ir.IT.mk true n).fits (x.tdiv y) := by
        rw [tdiv_fits hn hx h0, Bool.not_not]
        cases x86
        · exact ovArm_eval hn ha hb hx hy
        · exact ovX64_eval hn ha hb hx hy
      cases hf : (Ir.IT.mk true n).fits (x.tdiv y)
      · simp only [Bool.false_eq_true, ite_false, Good]
        unfold Arith.divTraps
        simp only [ite_true, firstTrap, hz, h0, decide_false, Bool.false_eq_true, ite_false, hov, hf, Bool.not_false]
      · simp only [ite_true, Good]
        refine ⟨?_, ?_, ?_⟩
        · unfold Arith.divTraps
          simp only [ite_true, firstTrap, hz, h0, decide_false, Bool.false_eq_true, ite_false, hov, hf, Bool.not_true]
        · cases x86
          · simp only [Bool.false_eq_true, ite_false]
            have hq := sdiv_x ha hb hx' hy' h0
            cases rem
            · simp only [Bool.false_eq_true, ite_false]; exact hq
            · simp only [ite_true]; exact msub ha hb hq
          · simp only [ite_true]
            by_cases h32 : n ≤ 32
            · simp only [h32, ite_true]
              have hr32 : ∀ z : Int, (Ir.IT.mk true n).fits z = true → (Ir.IT.mk true 32).fits z = true := by
                intro z hz
                rw [fits_iff] at hz ⊢
                have hn3 : n = 8 ∨ n = 16 ∨ n = 32 := by have := hn.or; omega
                rcases hn3 with rfl | rfl | rfl <;> simp only [ite_true, Nat.reduceSub, Int.reducePow] at hz ⊢ <;> omega
              have hx32 := hr32 x hx
              have hy32 := hr32 y hy
              have hw32 : (Ir.IT.mk true 32).fits (if rem then x.tmod y else x.tdiv y) = true := by
                cases rem
                · exact hr32 _ hf
                · exact hr32 _ hrem
              rw [fits_iff] at hx32 hy32
              simp only [ite_true, Nat.reduceSub, Int.reducePow] at hx32 hy32
              have hv := s_w rem ha hb hx32 hy32 h0
              have hnw := norm_wrap (ρ := ρ) (s := true) (n := 32)
                (e := Arith.bin (if rem then .smod else .sdiv) .w a b) ⟨by omega⟩ (Or.inr ⟨rfl, hv⟩)
              rw [wrap_fits ⟨by omega⟩ hw32] at hnw
              cases rem <;> exact hnw
            · simp only [h32, ite_false]
              cases rem
              · exact sdiv_x ha hb hx' hy' h0
              · exact smod_x ha hb hx' hy' h0
        · cases rem
          · exact hf
          · exact hrem

theorem divConst_good {ρ : SymEnv} {rem : Bool} {n : Nat} {a : SymExpr} {c : BitVec 64} {x y : Int} {o : Out} (hn : Bits n)
    (ha : evalSymExpr ρ a = BitVec.ofInt 64 x) (hc : evalSymExpr ρ (.const c) = BitVec.ofInt 64 y)
    (hx : (Ir.IT.mk false n).fits x = true) (hy : (Ir.IT.mk false n).fits y = true)
    (h : Arith.divConst rem a c = some o) : Good ρ ⟨false, n⟩ (divRes ⟨false, n⟩ rem x y) o := by
  have hrem : (Ir.IT.mk false n).fits (x.tmod y) = true := by
    apply tmod_fits hx
    intro _
    rw [fits_iff] at hy
    simp only [Bool.false_eq_true, ite_false] at hy
    exact hy.1
  obtain ⟨m, rfl, hm, hm64⟩ := nat_of hn hx
  obtain ⟨k, rfl, hk, hk64⟩ := nat_of hn hy
  have ek : c.toNat = k := by have := lit_eval hc (by omega); omega
  have hfit : k ≠ 0 → (Ir.IT.mk false n).fits ((m : Int).tdiv k) = true := by
    intro _
    rw [fits_iff]
    simp only [Bool.false_eq_true, ite_false]
    rw [← Int.ofNat_tdiv, show ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) by rw [Int.natCast_pow]; rfl]
    have := Nat.lt_of_le_of_lt (Nat.div_le_self m k) hm
    generalize m / k = q at this ⊢
    omega
  have hgood : ∀ v : SymExpr, k ≠ 0 → evalSymExpr ρ v = BitVec.ofInt 64 (if rem then (m : Int).tmod k else (m : Int).tdiv k) →
      Good ρ ⟨false, n⟩ (divRes ⟨false, n⟩ rem m k) ⟨[], v⟩ := by
    intro v h0 hv
    unfold divRes
    rw [ite_eq_right (by omega)]
    simp only [hfit h0, ite_true, Good, firstTrap]
    refine ⟨trivial, hv, ?_⟩
    cases rem
    · exact hfit h0
    · exact hrem
  have ham : (evalSymExpr ρ a).toNat = m := by have := toNat_of (z := (m : Int)) (by omega) (by omega); rw [ha]; omega
  unfold Arith.divConst at h
  dsimp only at h
  rw [ek] at h
  split at h
  · rename_i h1
    cases h
    subst h1
    refine hgood _ (by decide) ?_
    cases rem
    · simp only [Bool.false_eq_true, ite_false]
      rw [show ((1 : Nat) : Int) = 1 from rfl, Int.tdiv_one]; exact ha
    · simp only [ite_true]
      rw [show ((1 : Nat) : Int) = 1 from rfl, Int.tmod_one]; rfl
  · split at h
    · rename_i hp
      cases h
      have hs := pow2_spec hp
      have hl : k.log2 < 64 := log_lt hp (by omega)
      refine hgood _ hs.2 ?_
      cases rem
      · simp only [Bool.false_eq_true, ite_false]
        rw [eval_bin, ← Int.ofNat_tdiv, BitVec.ofInt_natCast]
        apply BitVec.eq_of_toNat_eq
        have hbj : (evalSymExpr ρ (.const (BitVec.ofNat 64 k.log2))).toNat = k.log2 := by
          simp only [evalSymExpr, BitVec.toNat_ofNat]; omega
        simp only [evalSymBin, A64.State.maskWidth, hbj]
        rw [Nat.mod_eq_of_lt hl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ← hs.1, ham, BitVec.toNat_ofNat]
        have := Nat.div_le_self m k
        generalize m / k = q at this ⊢
        simp only [Nat.reducePow]
        omega
      · simp only [ite_true]
        rw [eval_bin, ← Int.ofNat_tmod, BitVec.ofInt_natCast]
        apply BitVec.eq_of_toNat_eq
        have hbj : (evalSymExpr ρ (.const (BitVec.ofNat 64 (k - 1)))).toNat = 2 ^ k.log2 - 1 := by
          simp only [evalSymExpr, BitVec.toNat_ofNat]
          rw [← hs.1]
          simp only [Nat.reducePow]
          omega
        simp only [evalSymBin, A64.State.maskWidth]
        rw [BitVec.toNat_and, hbj, Nat.and_two_pow_sub_one_eq_mod, ham, ← hs.1, BitVec.toNat_ofNat]
        have := Nat.mod_le m k
        generalize m % k = q at this ⊢
        simp only [Nat.reducePow]
        omega
    · cases h

end ArithDiv

end Leaf
