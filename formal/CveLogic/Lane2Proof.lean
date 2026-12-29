import CveLogic.Base
import CveLogic.Lane2Spec
import Boundary.Counts
import Core.Slots

set_option autoImplicit false

namespace CveLogic.Lane2

theorem cve_2021_3156_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2021_3156_vuln_model, cve_2021_3156_fixed_model⟩
      cve_2021_3156_pre
      cve_2021_3156_spec := by
  refine CveLogic.exhibits_of_witness (4, 4, true) trivial ?_ ?_
  · intro h
    have hlt : (4 : UInt64).toNat < (4 : UInt64).toNat := h rfl
    exact Nat.lt_irrefl _ hlt
  · rintro ⟨idx, argLen, isBs⟩ _ hok
    unfold cve_2021_3156_fixed_model at hok
    by_cases hlt : idx < argLen
    · exact UInt64.lt_iff_toNat_lt.mp hlt
    · simp [hlt] at hok

theorem cve_2025_14847_silent_wrap_overflows :
    let offset : UInt64 := 0xffffffffffffffff
    let count : UInt64 := 16
    (offset + count).toNat < offset.toNat ∧
    cve_2025_14847_vuln_model (100, 32, offset, count) = true ∧
    cve_2025_14847_fixed_model (100, 32, offset, count) = false := by
  refine ⟨by decide, by decide, by decide⟩

theorem cve_2025_14847_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2025_14847_vuln_model, cve_2025_14847_fixed_model⟩
      cve_2025_14847_pre
      cve_2025_14847_spec := by
  refine CveLogic.exhibits_of_witness (100, 32, 0xffffffffffffffff, 16) trivial ?_ ?_
  · intro h
    have hok : cve_2025_14847_vuln_model (100, 32, 0xffffffffffffffff, 16) = true := by decide
    have ⟨hd, _, _⟩ := h hok
    exact absurd hd (by decide)
  · rintro ⟨declaredLen, actualLen, offset, count⟩ _ hok
    exact CveLogic.framedRangeOk_sound declaredLen actualLen offset count hok

theorem cve_2025_48384_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2025_48384_vuln_model, cve_2025_48384_fixed_model⟩
      cve_2025_48384_pre
      cve_2025_48384_spec := by
  refine CveLogic.exhibits_of_witness (5, true, false) (by unfold cve_2025_48384_pre; decide) ?_ ?_
  · unfold cve_2025_48384_spec cve_2025_48384_vuln_model
    decide
  · rintro ⟨len, endsWithCr, isQuoted⟩ _
    simp [cve_2025_48384_fixed_model, cve_2025_48384_spec]

theorem cve_2026_48710_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_48710_vuln_model, cve_2026_48710_fixed_model⟩
      cve_2026_48710_pre
      cve_2026_48710_spec := by
  refine CveLogic.exhibits_of_witness (false, 7, 1, 7) trivial ?_ ?_
  · intro h
    have hok : cve_2026_48710_vuln_model (false, 7, 1, 7) = true := by decide
    have ⟨hh, _, _⟩ := h hok
    cases hh
  · rintro ⟨hostValid, rawPathTag, rebuiltPathTag, policyPathTag⟩ _ hok
    unfold cve_2026_48710_fixed_model at hok
    cases hostValid
    · simp at hok
    · by_cases heq : rawPathTag = rebuiltPathTag
      · by_cases hp : rawPathTag = policyPathTag
        · subst heq; simp [hp] at hok
        · exact ⟨rfl, heq, hp⟩
      · simp [heq] at hok

theorem cve_2021_3156_counts_get_ok
    {w : Model.World} {b : Model.Buf} {xs : List Nat}
    {idx argLen : UInt64} {isBs : Bool}
    (hholds : b.Holds w.mem xs)
    (hlen : b.len = argLen.toNat)
    (hallow : cve_2021_3156_fixed_model (idx, argLen, isBs) = true) :
    idx.toNat < b.len ∧
    Model.Act.Ensures (Boundary.step true b (.get idx.toNat)) w
      (fun b' w' => Boundary.Kept b b' w w') (Boundary.Ended b w) := by
  have hlt : idx.toNat < argLen.toNat := by
    unfold cve_2021_3156_fixed_model at hallow
    by_cases h : idx < argLen
    · exact UInt64.lt_iff_toNat_lt.mp h
    · simp [h] at hallow
  have hi : idx.toNat < b.len := hlen ▸ hlt
  refine ⟨hi, ?_⟩
  unfold Boundary.step
  refine Model.Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ idx.toNat < b.len) ?_ ?_
  · exact Model.Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => Boundary.Holds.ended hholds (.refl _ _))
  · rintro _ w₁ ⟨rfl, hidx⟩
    exact Model.Act.ensures_bind (R := fun _ w₂ => Boundary.Kept b b w₁ w₂)
      (Boundary.ensures_read hholds hidx (fun _ _ _ hh hu => ⟨rfl, rfl, rfl, hu, xs, hh⟩))
      (fun _ _ hk => Model.Act.ensures_pure hk)

theorem cve_2025_14847_counts_spare_guard
    {b : Model.Buf} {declaredLen actualLen offset count : UInt64}
    (hlen : b.len = offset.toNat)
    (hcap : b.cap = actualLen.toNat)
    (hallow : cve_2025_14847_fixed_model (declaredLen, actualLen, offset, count) = true) :
    count.toNat ≤ b.cap - b.len := by
  have ⟨_, _, hsum⟩ := CveLogic.framedRangeOk_sound declaredLen actualLen offset count hallow
  omega

theorem cve_2025_14847_slots_append_in_tail
    {w : Model.World} {s : Core.Sl} {src : Buffers.Part} {xs ys : List Nat}
    {declaredLen actualLen offset count : UInt64}
    (hs : s.Has w.mem xs)
    (hsrc : Buffers.Source w.mem src ys)
    (ha : ∀ i, i < src.len → s.part.covers src.ptr.block (src.ptr.off + i) → Model.Above s.p.tag src.ptr.tag)
    (hroom : s.room = actualLen.toNat)
    (hlen : s.len = offset.toNat)
    (hcnt : src.len = count.toNat)
    (hallow : cve_2025_14847_fixed_model (declaredLen, actualLen, offset, count) = true) :
    ∃ s' m',
      Core.append s src w = .ok (true, s') { w with mem := m' } ∧
      Core.Moved w.mem m' s.part src ∧
      s'.part = s.part ∧
      s'.tail = s.tail ∧
      s'.Has m' (xs ++ ys) ∧
      (∀ i, i < count.toNat → s.part.covers s.p.block (s.p.off + (offset.toNat + i))) := by
  have ⟨_, _, hsum⟩ := CveLogic.framedRangeOk_sound declaredLen actualLen offset count hallow
  have hfit : src.len ≤ s.room - s.len := by omega
  obtain ⟨r, s', m', hrun, hmov, hpart, htail, _, hbranch⟩ := Core.append_ok hs hsrc ha
  rw [ite_eq_left hfit] at hbranch
  rcases hbranch with ⟨rfl, hhas⟩
  refine ⟨s', m', hrun, hmov, hpart, htail, hhas, ?_⟩
  intro i hi
  exact Core.covers_off (q := s.part) (i := offset.toNat + i) (by show offset.toNat + i < s.room; omega)

theorem cve_2025_48384_preserves_slot_length
    {m : Model.Mem} {s : Core.Sl} {xs : List Nat}
    {len : UInt64} {endsWithCr isQuoted : Bool}
    (hs : s.Has m xs)
    (hlen : s.len = len.toNat) :
    (cve_2025_48384_fixed_model (len, endsWithCr, isQuoted)).toNat = xs.length := by
  have heq : cve_2025_48384_fixed_model (len, endsWithCr, isQuoted) = len := by
    simp [cve_2025_48384_fixed_model]
  rw [heq, ← hlen, hs.len]

end CveLogic.Lane2
