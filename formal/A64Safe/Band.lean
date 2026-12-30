set_option autoImplicit false

namespace A64Safe

theorem nat_band (x t k : Nat) : x &&& (2 ^ t * (2 ^ k - 1)) = 2 ^ t * (x / 2 ^ t % 2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : t ≤ j
  · rw [Nat.sub_add_cancel h]
    cases x.testBit j <;> cases decide (j - t < k) <;> simp [h]
  · simp [h]

def lowOf (m : Nat) : Nat := Nat.log2 (m ^^^ (m - 1))

def runOf (m : Nat) : Nat := Nat.log2 (m / 2 ^ lowOf m + 1)

def isBand (m : Nat) : Bool := decide (1 ≤ m ∧ m = 2 ^ lowOf m * (2 ^ runOf m - 1))

theorem isBand_and {m : Nat} (h : isBand m = true) (x : Nat) : x &&& m = 2 ^ lowOf m * (x / 2 ^ lowOf m % 2 ^ runOf m) := by
  unfold isBand at h
  rw [decide_eq_true_eq] at h
  have h1 := nat_band x (lowOf m) (runOf m)
  rwa [← h.2] at h1

end A64Safe
