import A64Safe.Learn

set_option autoImplicit false

namespace A64Safe.Chk

open A64 A64Run

theorem asr_sign (b : BitVec 64) : b.sshiftRight 63 = if b.toNat < 2 ^ 63 then 0#64 else BitVec.allOnes 64 := by
  split
  · rename_i h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm : b.msb = false := by rw [BitVec.msb_eq_decide]; exact decide_eq_false (by omega)
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_zero, hm]
    by_cases h0 : i = 0
    · subst h0
      rw [BitVec.msb_eq_getLsbD_last] at hm
      simpa using hm
    · simp [show ¬ 63 + i < 64 by omega]
  · rename_i h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm : b.msb = true := by rw [BitVec.msb_eq_decide]; exact decide_eq_true (by omega)
    rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, hm]
    by_cases h0 : i = 0
    · subst h0
      rw [BitVec.msb_eq_getLsbD_last] at hm
      simpa using hm
    · simp [show ¬ 63 + i < 64 by omega, hi]

theorem int_of (b : BitVec 64) : b.toInt = if b.toNat < 2 ^ 63 then (b.toNat : Int) else (b.toNat : Int) - 2 ^ 64 := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> split <;> first | rfl | omega

theorem high_same (P : Int) : (BitVec.ofInt 64 (P / 2 ^ 64) = (BitVec.ofInt 64 P).sshiftRight 63) ↔ (P / 2 ^ 64 % 2 ^ 64 = if P % 2 ^ 64 < 2 ^ 63 then 0 else 2 ^ 64 - 1) := by
  rw [asr_sign, BitVec.toNat_ofInt]
  have h1 := Int.emod_nonneg P (show (2 ^ 64 : Int) ≠ 0 by decide)
  have h2 := Int.emod_nonneg (P / 2 ^ 64) (show (2 ^ 64 : Int) ≠ 0 by decide)
  have e : (P % ((2 ^ 64 : Nat) : Int)).toNat < 2 ^ 63 ↔ P % 2 ^ 64 < 2 ^ 63 := by
    constructor <;> intro h <;> omega
  by_cases h : P % 2 ^ 64 < 2 ^ 63
  · rw [ite_eq_left (e.2 h), ite_eq_left h]
    constructor
    · intro hx
      have := congrArg BitVec.toNat hx
      rw [BitVec.toNat_ofInt] at this
      have h9 : (0#64).toNat = 0 := rfl
      rw [h9] at this
      omega
    · intro hx
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have h9 : (0#64).toNat = 0 := rfl
      rw [h9]
      omega
  · rw [ite_eq_right (fun x => h (e.1 x)), ite_eq_right h]
    constructor
    · intro hx
      have := congrArg BitVec.toNat hx
      rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes] at this
      omega
    · intro hx
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
      omega

theorem mul_fits (c : Nat) (h1 : 1 ≤ c) (h2 : c < 2 ^ 63) (x : BitVec 64) :
    (smulh (BitVec.ofNat 64 c) x == (BitVec.ofNat 64 c * x).sshiftRight 63) =
      decide ((x + BitVec.ofNat 64 (2 ^ 63 / c)).toNat ≤ (BitVec.ofNat 64 (2 ^ 63 / c + (2 ^ 63 - 1) / c)).toNat) := by
  have hc : (BitVec.ofNat 64 c).toInt = c := by
    rw [int_of, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left h2]
  have hp : BitVec.ofNat 64 c * x = BitVec.ofInt 64 ((c : Int) * x.toInt) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_mul, hc, BitVec.toInt_ofInt]
  have hs : smulh (BitVec.ofNat 64 c) x = BitVec.ofInt 64 ((c : Int) * x.toInt / 2 ^ 64) := by
    unfold smulh
    rw [hc]
    generalize (c : Int) * x.toInt = P
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have h3 := Int.emod_nonneg P (show (2 ^ 128 : Int) ≠ 0 by decide)
    omega
  rw [hs, hp]
  have hx := x.isLt
  have hX := int_of x
  generalize x.toInt = X at *
  have m1 : 2 ^ 63 / c ≤ 2 ^ 63 := Nat.div_le_self _ _
  have m2 : (2 ^ 63 - 1) / c ≤ 2 ^ 63 - 1 := Nat.div_le_self _ _
  have b1 : (X < -((2 ^ 63 / c : Nat) : Int)) ↔ (c : Int) * X < -2 ^ 63 := by
    have h3 := Nat.div_mul_le_self (2 ^ 63) c
    have h4 := Nat.lt_div_mul_add (a := 2 ^ 63) (b := c) h1
    constructor
    · intro h
      have : (c : Int) * X ≤ c * (-((2 ^ 63 / c : Nat) : Int) - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one, Int.mul_comm (c : Int) ((2 ^ 63 / c : Nat) : Int)] at this
      have h5 : ((2 ^ 63 / c * c : Nat) : Int) = ((2 ^ 63 / c : Nat) : Int) * c := Int.natCast_mul _ _
      omega
    · intro h
      apply Classical.byContradiction
      intro hn
      have : (c : Int) * (-((2 ^ 63 / c : Nat) : Int)) ≤ c * X := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_neg, Int.mul_comm (c : Int) ((2 ^ 63 / c : Nat) : Int)] at this
      have h5 : ((2 ^ 63 / c * c : Nat) : Int) = ((2 ^ 63 / c : Nat) : Int) * c := Int.natCast_mul _ _
      omega
  have b2 : (((2 ^ 63 - 1) / c : Nat) : Int) < X ↔ 2 ^ 63 ≤ (c : Int) * X := by
    have h3 := Nat.div_mul_le_self (2 ^ 63 - 1) c
    have h4 := Nat.lt_div_mul_add (a := 2 ^ 63 - 1) (b := c) h1
    constructor
    · intro h
      have : (c : Int) * ((((2 ^ 63 - 1) / c : Nat) : Int) + 1) ≤ c * X := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one, Int.mul_comm (c : Int) (((2 ^ 63 - 1) / c : Nat) : Int)] at this
      have h5 : (((2 ^ 63 - 1) / c * c : Nat) : Int) = (((2 ^ 63 - 1) / c : Nat) : Int) * c := Int.natCast_mul _ _
      omega
    · intro h
      apply Classical.byContradiction
      intro hn
      have : (c : Int) * X ≤ c * (((2 ^ 63 - 1) / c : Nat) : Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_comm (c : Int) (((2 ^ 63 - 1) / c : Nat) : Int)] at this
      have h5 : (((2 ^ 63 - 1) / c * c : Nat) : Int) = (((2 ^ 63 - 1) / c : Nat) : Int) * c := Int.natCast_mul _ _
      omega
  have b3 : -(2 ^ 126 : Int) ≤ (c : Int) * X ∧ (c : Int) * X ≤ 2 ^ 126 := by
    have r1 : -(2 ^ 63 : Int) ≤ X ∧ X < 2 ^ 63 := by constructor <;> split at hX <;> omega
    have q1 : (c : Int) * X ≤ c * 2 ^ 63 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have q2 : (c : Int) * (-(2 ^ 63)) ≤ c * X := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    constructor <;> omega
  generalize (c : Int) * X = P at *
  have key : (BitVec.ofInt 64 (P / 2 ^ 64) = (BitVec.ofInt 64 P).sshiftRight 63) ↔ (-2 ^ 63 ≤ P ∧ P < 2 ^ 63) := by
    rw [high_same]
    split <;> constructor <;> intro h <;> omega
  rw [Bool.eq_iff_iff, beq_iff_eq, key, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize 2 ^ 63 / c = m at *
  generalize (2 ^ 63 - 1) / c = M at *
  rw [Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (a := m + M) (by omega)]
  split at hX
  · constructor
    · intro h
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · intro h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      constructor <;> omega
  · constructor
    · intro h
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · intro h
      by_cases hq : x.toNat + m < 2 ^ 64
      · rw [Nat.mod_eq_of_lt hq] at h
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
        constructor <;> omega

end A64Safe.Chk
