import A64Run.Expr
import A64Run.Word

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

theorem clzLoop_go_le (v : BitVec 64) (bits : Nat) : ∀ k i acc, bits - i ≤ k → i ≤ bits →
    A64.clzLoop.go v bits i acc ≤ acc + (bits - i)
  | 0, i, acc, h, _ => by
    unfold A64.clzLoop.go
    have : i ≥ bits := by omega
    simp [this]
  | k + 1, i, acc, h, hi => by
    unfold A64.clzLoop.go
    split
    · omega
    · split
      · omega
      · have ih := clzLoop_go_le v bits k (i + 1) (acc + 1) (by omega) (by omega)
        omega

theorem clzLoop_le (v : BitVec 64) (bits : Nat) : A64.clzLoop v bits ≤ bits := by
  have h := clzLoop_go_le v bits bits 0 0 (by omega) (by omega)
  simpa [A64.clzLoop] using h

theorem clzLoop_go_lt (v : BitVec 64) (bits j : Nat) (hj : j < bits) (hb : v.getLsbD j = true) :
    ∀ k i acc, bits - i ≤ k → i ≤ bits - 1 - j →
    A64.clzLoop.go v bits i acc < acc + (bits - i)
  | 0, i, acc, h, hi => by omega
  | k + 1, i, acc, h, hi => by
    unfold A64.clzLoop.go
    have hlt : ¬ i ≥ bits := by omega
    simp only [hlt, ite_false]
    by_cases he : i = bits - 1 - j
    · have : bits - 1 - i = j := by omega
      simp only [this, hb, ite_true]
      omega
    · split
      · omega
      · have ih := clzLoop_go_lt v bits j hj hb k (i + 1) (acc + 1) (by omega) (by omega)
        omega

theorem clz_bound (w : Width) (x : BitVec w.bits) :
    (evBit .clz w x).toNat ≤ w.bits ∧ (0 < x.toNat → (evBit .clz w x).toNat ≤ w.bits - 1) := by
  have hval : (evBit .clz w x).toNat = A64.clzLoop (zx w x) w.bits := by
    cases w
    · have hle := clzLoop_le (x.setWidth 64) 32
      show ((BitVec.ofNat 64 (A64.clzLoop (x.setWidth 64) 32)).setWidth 32).toNat = A64.clzLoop (x.setWidth 64) 32
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · have hle := clzLoop_le x 64
      show (BitVec.ofNat 64 (A64.clzLoop x 64)).toNat = A64.clzLoop x 64
      simp only [BitVec.toNat_ofNat]
      omega
  rw [hval]
  refine ⟨clzLoop_le _ _, fun hpos => ?_⟩
  have hex : ∃ j, j < w.bits ∧ (zx w x).getLsbD j = true := by
    apply Classical.byContradiction
    intro hall
    have hx0 : x = 0#w.bits := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_zero]
      cases hg : x.getLsbD j
      · rfl
      · exfalso
        apply hall
        refine ⟨j, hj, ?_⟩
        cases w
        · show (x.setWidth 64).getLsbD j = true
          rw [BitVec.getLsbD_setWidth]
          have hj' : j < 64 := by change j < 32 at hj; omega
          simp [hj', hg]
        · exact hg
    subst hx0
    simp at hpos
  obtain ⟨j, hj, hb⟩ := hex
  have hlt := clzLoop_go_lt (zx w x) w.bits j hj hb w.bits 0 0 (by omega) (by omega)
  change A64.clzLoop (zx w x) w.bits < 0 + (w.bits - 0) at hlt
  omega

theorem clzLoop_go_grows (v : BitVec 64) (bits : Nat) : ∀ k i acc, bits - i ≤ k → acc ≤ A64.clzLoop.go v bits i acc
  | 0, i, acc, h => by
    unfold A64.clzLoop.go
    have : i ≥ bits := by omega
    simp [this]
  | k + 1, i, acc, h => by
    unfold A64.clzLoop.go
    split
    · omega
    · split
      · omega
      · have ih := clzLoop_go_grows v bits k (i + 1) (acc + 1) (by omega)
        omega

theorem clzLoop_go_zeros (v : BitVec 64) (bits low : Nat) (hv : ∀ j, low ≤ j → v.getLsbD j = false) : ∀ k i acc, bits - i ≤ k → i + low ≤ bits →
    acc + (bits - low - i) ≤ A64.clzLoop.go v bits i acc
  | 0, i, acc, h, hi => by
    have h1 := clzLoop_go_grows v bits 0 i acc h
    omega
  | k + 1, i, acc, h, hi => by
    rcases Nat.lt_or_ge (i + low) bits with h1 | h1
    · unfold A64.clzLoop.go
      have h2 : ¬ i ≥ bits := by omega
      have h3 : v.getLsbD (bits - 1 - i) = false := hv _ (by omega)
      simp only [h2, h3, ite_false, Bool.false_eq_true]
      have ih := clzLoop_go_zeros v bits low hv k (i + 1) (acc + 1) (by omega) (by omega)
      omega
    · have h2 := clzLoop_go_grows v bits (k + 1) i acc h
      omega

theorem clz_low (w : Width) (x : BitVec w.bits) (low : Nat) (h : x.toNat < 2 ^ low) (hl : low ≤ w.bits) : w.bits - low ≤ (evBit .clz w x).toNat := by
  have hval : (evBit .clz w x).toNat = A64.clzLoop (zx w x) w.bits := by
    cases w
    · have hle := clzLoop_le (x.setWidth 64) 32
      show ((BitVec.ofNat 64 (A64.clzLoop (x.setWidth 64) 32)).setWidth 32).toNat = A64.clzLoop (x.setWidth 64) 32
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · have hle := clzLoop_le x 64
      show (BitVec.ofNat 64 (A64.clzLoop x 64)).toNat = A64.clzLoop x 64
      simp only [BitVec.toNat_ofNat]
      omega
  have hz : (zx w x).toNat = x.toNat := by
    cases w
    · show (x.setWidth 64).toNat = x.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))
    · rfl
  have hv (j : Nat) (hj : low ≤ j) : (zx w x).getLsbD j = false := by
    rw [BitVec.getLsbD, hz]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj))
  rw [hval]
  have h1 := clzLoop_go_zeros (zx w x) w.bits low hv w.bits 0 0 (by omega) (by omega)
  change 0 + (w.bits - low - 0) ≤ A64.clzLoop (zx w x) w.bits at h1
  omega

theorem some_bit {n : Nat} {x : BitVec n} (h : 0 < x.toNat) : ∃ j, j < n ∧ x.getLsbD j = true := by
  apply Classical.byContradiction
  intro hall
  have hx : x = 0#n := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_zero]
    cases hg : x.getLsbD j
    · rfl
    · exact absurd ⟨j, hj, hg⟩ hall
  subst hx
  simp at h

theorem rbitLoop_go_some (v : BitVec 64) (bits : Nat) (hb : bits ≤ 64) : ∀ k i acc, bits - i ≤ k →
    ((∃ j, j < bits ∧ acc.getLsbD j = true) ∨ ∃ j, i ≤ j ∧ j < bits ∧ v.getLsbD j = true) →
    ∃ j, j < bits ∧ (A64.rbitLoop.go v bits i acc).getLsbD j = true
  | k, i, acc, hk, h => by
    unfold A64.rbitLoop.go
    by_cases hi : i ≥ bits
    · simp only [hi, ite_true]
      rcases h with h | ⟨j, h1, h2, _⟩
      · exact h
      · omega
    · simp only [hi, ite_false]
      match k, hk with
      | 0, hk => omega
      | k + 1, hk =>
        refine rbitLoop_go_some v bits hb k (i + 1) _ (by omega) ?_
        rcases h with ⟨j, h1, h2⟩ | ⟨j, h1, h2, h3⟩
        · exact .inl ⟨j, h1, by rw [BitVec.getLsbD_or, h2, Bool.true_or]⟩
        · rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · refine .inl ⟨bits - 1 - i, by omega, ?_⟩
            rw [h3, ite_eq_left rfl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
            simp
            omega
          · exact .inr ⟨j, h1, h2, h3⟩

theorem rbit_pos (w : Width) (x : BitVec w.bits) (h : 0 < x.toNat) : 0 < (evBit .rbit w x).toNat := by
  obtain ⟨j, hj, hx⟩ := some_bit h
  have pos {n : Nat} {y : BitVec n} {j : Nat} (h : y.getLsbD j = true) : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h1 | h1
    · have : y = 0#n := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
      subst this
      simp at h
    · exact h1
  cases w
  · obtain ⟨k, hk, h1⟩ := rbitLoop_go_some (State.maskWidth .w (x.setWidth 64)) 32 (by decide) 32 0 0#64 (by omega)
      (.inr ⟨j, Nat.zero_le _, hj, by
        change j < 32 at hj
        have hj' : j < 64 := by omega
        simp [State.maskWidth, BitVec.getLsbD_setWidth, hj, hj', hx]⟩)
    refine pos (j := k) ?_
    show ((A64.rbitLoop (State.maskWidth .w (x.setWidth 64)) 32).setWidth 32).getLsbD k = true
    rw [BitVec.getLsbD_setWidth]
    simp only [hk, decide_true, Bool.true_and]
    exact h1
  · obtain ⟨k, hk, h1⟩ := rbitLoop_go_some x 64 (by decide) 64 0 0#64 (by omega) (.inr ⟨j, Nat.zero_le _, hj, hx⟩)
    exact pos (j := k) h1

end A64Safe
