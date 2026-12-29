import CveLogic.Base
import CveLogic.Lane6Spec
import Invariants.Reload
import Boundary.Poison
import Threads

set_option autoImplicit false

namespace CveLogic.Lane6

theorem cve_2025_38352_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2025_38352_vuln_model, cve_2025_38352_fixed_model⟩
      cve_2025_38352_pre cve_2025_38352_spec := by
  refine CveLogic.exhibits_of_witness (10, 11, true, true) trivial ?_ ?_
  · intro h
    have hbad := h rfl
    exact absurd hbad.2.2 (by decide)
  · rintro ⟨checkedEpoch, currentEpoch, checkAllowed, taskReaped⟩ _ hfix
    unfold cve_2025_38352_fixed_model at hfix
    have hcons := (CveLogic.epochConsistent_iff checkedEpoch currentEpoch (checkAllowed && !taskReaped)).mp hfix
    have hb : checkAllowed = true ∧ taskReaped = false := by
      cases checkAllowed <;> cases taskReaped <;> simp_all
    exact ⟨hb.1, hb.2, hcons.2⟩

theorem cve_2025_59718_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2025_59718_vuln_model, cve_2025_59718_fixed_model⟩
      cve_2025_59718_pre cve_2025_59718_spec := by
  refine CveLogic.exhibits_of_witness (true, false, true, false) trivial ?_ ?_
  · intro h
    have hbad := h (by decide)
    cases hbad.2.1
  · rintro ⟨sigPresent, sigValid, keyTrusted, assertUnsignedOk⟩ _ hfix
    unfold cve_2025_59718_fixed_model cve_2025_59718_flags at hfix
    cases sigPresent <;> cases sigValid <;> cases keyTrusted <;> simp_all [CveLogic.AllBitsSet]

theorem cve_2026_5430_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_5430_vuln_model, cve_2026_5430_fixed_model⟩
      cve_2026_5430_pre cve_2026_5430_spec := by
  refine CveLogic.exhibits_of_witness (0, 2, false) trivial ?_ ?_
  · intro h
    have hbad := h (by decide)
    exact absurd hbad.1 (by decide)
  · rintro ⟨algId, allowedAlgMask, sigVerified⟩ _ hfix
    unfold cve_2026_5430_fixed_model at hfix
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfix
    exact ⟨hfix.1.1.1, hfix.1.1.2, hfix.2, hfix.1.2⟩

theorem cve_2026_68554_exhibits_logical_bug :
    CveLogic.ExhibitsLogicalBug
      ⟨cve_2026_68554_vuln_model, cve_2026_68554_fixed_model⟩
      cve_2026_68554_pre cve_2026_68554_spec := by
  refine CveLogic.exhibits_of_witness (40, 64, 8, true) trivial ?_ ?_
  · intro h
    have hbad := h (by decide)
    rcases hbad.2.2 with heq | heq <;> exact absurd heq (by decide)
  · rintro ⟨integrityEnd, msgLen, fingerprintLen, hmacOk⟩ _ hfix
    unfold cve_2026_68554_fixed_model at hfix
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfix
    rcases hfix with ⟨hhmac, hle, htail⟩
    refine ⟨hhmac, UInt64.le_iff_toNat_le.mp hle, ?_⟩
    rcases htail with heq | hdiff
    · left
      exact congrArg UInt64.toNat heq
    · right
      have hsub := UInt64.toNat_sub_of_le msgLen integrityEnd hle
      have hnat := congrArg UInt64.toNat hdiff
      have hleNat := UInt64.le_iff_toNat_le.mp hle
      omega

theorem stun_replay_rejects_stale
    (integrityEnd msgLen fingerprintLen : UInt64) (hmacOk : Bool)
    (highSeq seq windowBits bitmap : UInt64)
    (hle : seq ≤ highSeq)
    (hstale : highSeq.toNat - seq.toNat ≥ windowBits.toNat) :
    stun_replay_accept integrityEnd msgLen fingerprintLen hmacOk highSeq seq windowBits bitmap = false := by
  unfold stun_replay_accept
  rw [CveLogic.replayWindowAccept_rejects_stale highSeq seq windowBits bitmap hle hstale]
  simp

theorem stun_replay_in_window
    (integrityEnd msgLen fingerprintLen : UInt64) (hmacOk : Bool)
    (highSeq seq windowBits bitmap : UInt64)
    (hle : seq ≤ highSeq)
    (h : stun_replay_accept integrityEnd msgLen fingerprintLen hmacOk highSeq seq windowBits bitmap = true) :
    cve_2026_68554_spec (integrityEnd, msgLen, fingerprintLen, hmacOk) true ∧
    highSeq.toNat - seq.toNat < windowBits.toNat ∧
    highSeq.toNat - seq.toNat < 64 ∧
    ((bitmap >>> (highSeq - seq)) &&& 1) = 0 := by
  unfold stun_replay_accept at h
  simp only [Bool.and_eq_true] at h
  have hrep := CveLogic.replayWindowAccept_in_window highSeq seq windowBits bitmap hle h.2
  have hspec := cve_2026_68554_exhibits_logical_bug.2 (integrityEnd, msgLen, fingerprintLen, hmacOk) trivial
  have hfix : cve_2026_68554_fixed_model (integrityEnd, msgLen, fingerprintLen, hmacOk) = true := h.1
  refine ⟨?_, hrep⟩
  rw [← hfix]
  exact hspec

theorem cve_2025_38352_reload_same_when_consistent
    {m₀ m₁ m₂ m₃ : Model.Mem} {p q : Model.Ptr} {t : Model.Tag} {v w : Nat}
    {ds : List Invariants.Deed}
    {checkedEpoch currentEpoch : UInt64} {checkAllowed taskReaped : Bool}
    (hfix : cve_2025_38352_fixed_model (checkedEpoch, currentEpoch, checkAllowed, taskReaped) = true)
    (h₁ : m₀.read p = some (v, m₁))
    (hd : Invariants.deeds m₁ ds = some m₂)
    (h₂ : m₂.read q = some (w, m₃))
    (hp : Model.Above t p.tag)
    (hq : Model.Above t q.tag)
    (hb : q.block = p.block)
    (ho : q.off = p.off)
    (ht : ∃ k, m₀.permAt p.block p.off t = some k ∧ k ≠ .cell)
    (hs : ∀ d ∈ ds, Invariants.Spares t p.block p.off d) :
    checkedEpoch = currentEpoch ∧ w = v := by
  have hcons := (CveLogic.epochConsistent_iff checkedEpoch currentEpoch (checkAllowed && !taskReaped)).mp hfix
  exact ⟨hcons.2, Invariants.reload_same h₁ hd h₂ hp hq hb ho ht hs⟩

theorem cve_2025_38352_stale_reload_counterexample :
    (∃ (m₀ m₁ m₂ m₃ : Model.Mem) (p q : Model.Ptr) (t : Model.Tag) (v w : Nat) (ds : List Invariants.Deed),
      m₀.read p = some (v, m₁) ∧ Invariants.deeds m₁ ds = some m₂ ∧ m₂.read q = some (w, m₃) ∧
      Model.Above t p.tag ∧ Model.Above t q.tag ∧ q.block = p.block ∧ q.off = p.off ∧
      m₀.permAt p.block p.off t = some .cell ∧ (∀ d ∈ ds, Invariants.Spares t p.block p.off d) ∧ w ≠ v) ∧
    cve_2025_38352_vuln_model (10, 11, true, true) = true ∧
    cve_2025_38352_fixed_model (10, 11, true, true) = false :=
  ⟨Invariants.reload_cell_differs, rfl, rfl⟩

theorem cve_2025_38352_lock_requires_holder
    {data : Threads.Region} {holder : Option Nat} {i : Nat} {t : Threads.LThread}
    {p : Model.Ptr} {k : Model.Kind} {epoch : UInt64}
    (hi : t.inside data holder i)
    (hn : Threads.lnext t = some (p, k)) :
    holder = some i ∧ data.has p ∧ cve_2025_38352_fixed_model (epoch, epoch, true, false) = true := by
  have hacc := Threads.guarded_access hi hn
  refine ⟨hacc.1, hacc.2, ?_⟩
  unfold cve_2025_38352_fixed_model CveLogic.EpochConsistent
  simp

theorem cve_2025_59718_poison_refuses_unverified
    {flag : Model.Ptr} {w : Model.World} {v : Nat}
    (hf : Boundary.Flagged flag v w) (hv : v ≠ 0) (e : Model.Act Unit)
    (sigPresent keyTrusted assertUnsignedOk : Bool) :
    (∃ m', Boundary.guarded flag e w = .stop { w with mem := m' } ∧
      Boundary.Flagged flag v { w with mem := m' }) ∧
    cve_2025_59718_fixed_model (sigPresent, false, keyTrusted, assertUnsignedOk) = false := by
  obtain ⟨m', hstop, hflag, _⟩ := Boundary.poisoned_refuses hf hv e
  refine ⟨⟨m', hstop, hflag⟩, ?_⟩
  unfold cve_2025_59718_fixed_model cve_2025_59718_flags
  cases sigPresent <;> cases keyTrusted <;> rfl

theorem cve_2026_5430_poison_refuses_none_alg
    {flag : Model.Ptr} {w : Model.World} {v : Nat}
    (hf : Boundary.Flagged flag v w) (hv : v ≠ 0) (e : Model.Act Unit)
    (allowedAlgMask : UInt32) (sigVerified : Bool) :
    (∃ m', Boundary.guarded flag e w = .stop { w with mem := m' } ∧
      Boundary.Flagged flag v { w with mem := m' }) ∧
    cve_2026_5430_vuln_model (0, allowedAlgMask, sigVerified) = true ∧
    cve_2026_5430_fixed_model (0, allowedAlgMask, sigVerified) = false := by
  obtain ⟨m', hstop, hflag, _⟩ := Boundary.poisoned_refuses hf hv e
  refine ⟨⟨m', hstop, hflag⟩, rfl, ?_⟩
  unfold cve_2026_5430_fixed_model
  simp

end CveLogic.Lane6
