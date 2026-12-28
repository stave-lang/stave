import A64Stave.FloatSpec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Arm64 (fpClassify fpExpNat fpFracNat fpPropagateNan2 fpPropagateNan3 fpQuietNan fpMask FpClass FpPrec)

theorem quiet_bits {a : BitVec 64} (h : quiet64 a = true) : a &&& 0x7ff8000000000000#64 = 0x7ff8000000000000#64 := eq_of_beq h

theorem quiet_exp {a : BitVec 64} (h : quiet64 a = true) : fpExpNat .f64 a = 0x7ff := by
  have h1 : (a >>> 52) &&& 0x7ff#64 = 0x7ff#64 := by
    have := congrArg (fun x : BitVec 64 => x >>> 52) (quiet_bits h)
    simp only [BitVec.ushiftRight_and_distrib] at this
    exact this
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight] at h2
  exact h2

theorem quiet_frac {a : BitVec 64} (h : quiet64 a = true) : fpFracNat .f64 a &&& 0x8000000000000 = 0x8000000000000 := by
  have h1 : (a &&& 0xfffffffffffff#64) &&& 0x8000000000000#64 = 0x8000000000000#64 := by
    rw [BitVec.and_assoc]
    have e : (0xfffffffffffff#64 &&& 0x8000000000000#64) = (0x7ff8000000000000#64 &&& 0x8000000000000#64) := by decide
    rw [e, ← BitVec.and_assoc, quiet_bits h]
    decide
  have h2 := congrArg BitVec.toNat h1
  rw [BitVec.toNat_and, BitVec.toNat_and] at h2
  exact h2

theorem quiet_class {a : BitVec 64} (h : quiet64 a = true) : fpClassify .f64 a = .qnan := by
  have he := quiet_exp h
  have hq := quiet_frac h
  have hf : (fpFracNat .f64 a == 0) = false := by
    cases e : (fpFracNat .f64 a == 0) with
    | false => rfl
    | true => rw [eq_of_beq e] at hq; exact absurd hq (by decide)
  unfold fpClassify
  simp only [he, hf]
  have hz : (fpFracNat .f64 a &&& FpPrec.f64.qnanBitNat != 0) = true := by
    show (fpFracNat .f64 a &&& 0x8000000000000 != 0) = true
    rw [hq]; rfl
  rw [hz]
  rfl

theorem quiet_of_bits {a : BitVec 64} (h1 : fpExpNat .f64 a = 0x7ff) (h2 : a.getLsbD 51 = true) : quiet64 a = true := by
  have h3 : ∀ i, i < 11 → a.getLsbD (52 + i) = true := by
    intro i hi
    have h4 := congrArg (Nat.testBit · i) h1
    have h5 : fpExpNat .f64 a = (a.toNat >>> 52) &&& 0x7ff := rfl
    simp only [h5, Nat.testBit_and, Nat.testBit_shiftRight] at h4
    have h6 : Nat.testBit 0x7ff i = true := by
      have : ∀ i, i < 11 → Nat.testBit 0x7ff i = true := by decide
      exact this i hi
    rw [h6, Bool.and_true] at h4
    exact h4
  unfold quiet64
  rw [beq_iff_eq]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_and]
  have hc : ∀ i, i < 64 → (0x7ff8000000000000#64).getLsbD i = decide (51 ≤ i ∧ i < 63) := by decide
  rw [hc i hi]
  by_cases h7 : 51 ≤ i ∧ i < 63
  · have h8 : a.getLsbD i = true := by
      by_cases h9 : i = 51
      · rw [h9]; exact h2
      · have := h3 (i - 52) (by omega)
        rwa [show 52 + (i - 52) = i by omega] at this
    simp [h8, h7]
  · simp [h7]

theorem nan_exp {a : BitVec 64} (h : fpClassify .f64 a = .qnan ∨ fpClassify .f64 a = .snan) : fpExpNat .f64 a = 0x7ff := by
  unfold fpClassify at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
  · split at h
    · rename_i _ e
      exact eq_of_beq e
    · rcases h with h | h <;> cases h

theorem bit51 (a : BitVec 64) : a.getLsbD 51 = (fpFracNat .f64 a &&& FpPrec.f64.qnanBitNat != 0) := by
  have e : fpFracNat .f64 a &&& FpPrec.f64.qnanBitNat = a.toNat &&& 2 ^ 51 := by
    show (a.toNat &&& 0xfffffffffffff) &&& 0x8000000000000 = _
    rw [Nat.and_assoc]
    rfl
  rw [e]
  show a.toNat.testBit 51 = _
  have h := Nat.testBit_and a.toNat (2 ^ 51) 51
  rw [Nat.testBit_two_pow_self, Bool.and_true] at h
  cases hb : a.toNat.testBit 51 with
  | true =>
    rw [hb] at h
    cases hz : (a.toNat &&& 2 ^ 51 != 0) with
    | true => rfl
    | false =>
      rw [bne_eq_false_iff_eq] at hz
      rw [hz, Nat.zero_testBit] at h
      cases h
  | false =>
    have hz : a.toNat &&& 2 ^ 51 = 0 := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases hj : 51 = j
      · rw [← hj, hb]; rfl
      · simp [hj]
    rw [hz]; rfl

theorem class_quiet {a : BitVec 64} (h : fpClassify .f64 a = .qnan) : quiet64 a = true := by
  refine quiet_of_bits (nan_exp (.inl h)) ?_
  rw [bit51]
  unfold fpClassify at h
  dsimp only at h
  split at h
  · split at h
    · split at h <;> cases h
    · cases h
  · split at h
    · split at h
      · split at h <;> cases h
      · split at h
        · assumption
        · cases h
    · cases h

theorem mask64 (a : BitVec 64) : fpMask .f64 a = a := by
  show a &&& 0xffffffffffffffff#64 = a
  exact BitVec.and_allOnes

theorem quieted {a : BitVec 64} (h : fpClassify .f64 a = .snan) : quiet64 (fpQuietNan .f64 false a) = true := by
  have e : fpQuietNan .f64 false a = a ||| 0x8000000000000#64 := by
    show fpMask .f64 a ||| _ = _
    rw [mask64]; rfl
  rw [e]
  refine quiet_of_bits ?_ ?_
  · have h1 := nan_exp (.inr h)
    show ((a ||| 0x8000000000000#64).toNat >>> 52) &&& 0x7ff = 0x7ff
    rw [BitVec.toNat_or, Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]
    show ((a.toNat >>> 52) &&& 0x7ff) ||| _ = _
    rw [show (a.toNat >>> 52) &&& 0x7ff = 0x7ff from h1]
    rfl
  · rw [BitVec.getLsbD_or]
    simp

theorem nan2_quiet {a b : BitVec 64} (h : fpClassify .f64 a = .qnan ∨ fpClassify .f64 a = .snan ∨ fpClassify .f64 b = .qnan ∨ fpClassify .f64 b = .snan) :
    quiet64 (fpPropagateNan2 .f64 false a b).1 = true := by
  unfold fpPropagateNan2
  dsimp only
  rw [ite_eq_right_iff.2 (by simp)]
  split
  · rename_i e; exact quieted (eq_of_beq e)
  · split
    · rename_i e; exact quieted (eq_of_beq e)
    · split
      · rename_i e; rw [mask64]; exact class_quiet (eq_of_beq e)
      · rename_i e1 e2 e3
        rw [mask64]
        rcases h with h | h | h | h
        · rw [h] at e3; exact absurd rfl e3
        · rw [h] at e1; exact absurd rfl e1
        · exact class_quiet h
        · rw [h] at e2; exact absurd rfl e2

end A64Stave
