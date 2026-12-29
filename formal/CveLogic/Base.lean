set_option autoImplicit false

namespace CveLogic

structure LogicPair (α β : Type) where
  vuln : α → β
  fixed : α → β

def ExhibitsLogicalBug {α β : Type} (p : LogicPair α β)
    (pre : α → Prop) (spec : α → β → Prop) : Prop :=
  (∃ x, pre x ∧ ¬ spec x (p.vuln x)) ∧ (∀ x, pre x → spec x (p.fixed x))

def SilentUnderGuard {α β : Type} (trapFree : (α → β) → Prop) (p : LogicPair α β)
    (pre : α → Prop) (spec : α → β → Prop) : Prop :=
  trapFree p.vuln ∧ trapFree p.fixed ∧ ExhibitsLogicalBug p pre spec

theorem silent_implies_logical {α β : Type} {trapFree : (α → β) → Prop} {p : LogicPair α β}
    {pre : α → Prop} {spec : α → β → Prop}
    (h : SilentUnderGuard trapFree p pre spec) : ExhibitsLogicalBug p pre spec :=
  h.2.2

theorem exhibits_of_witness {α β : Type} {p : LogicPair α β}
    {pre : α → Prop} {spec : α → β → Prop} (x : α)
    (hpre : pre x) (hfail : ¬ spec x (p.vuln x))
    (hfix : ∀ y, pre y → spec y (p.fixed y)) :
    ExhibitsLogicalBug p pre spec :=
  ⟨⟨x, hpre, hfail⟩, hfix⟩

def AllBitsSet (flags mask : UInt32) : Bool :=
  (flags &&& mask) == mask

def AnyBitSet (flags mask : UInt32) : Bool :=
  (flags &&& mask) != 0

def AuthTransitionOk (authed : Bool) (state requiredState : UInt32) : Bool :=
  authed && state == requiredState

def FramedRangeOk (declaredLen actualLen offset count : UInt64) : Bool :=
  decide (declaredLen ≤ actualLen ∧ offset ≤ declaredLen ∧ count ≤ declaredLen - offset)

def QuotaAddOk (used delta cap : UInt64) : Bool :=
  decide (used ≤ cap ∧ delta ≤ cap - used)

def ReplayWindowAccept (highSeq seq windowBits bitmap : UInt64) : Bool :=
  if seq > highSeq then true
  else
    let age := highSeq - seq
    if age ≥ windowBits || age ≥ 64 then false
    else ((bitmap >>> age) &&& 1) == 0

def EpochConsistent (checkedEpoch currentEpoch : UInt64) (allowed : Bool) : Bool :=
  allowed && checkedEpoch == currentEpoch

theorem allBitsSet_iff (flags mask : UInt32) :
    AllBitsSet flags mask = true ↔ (flags &&& mask) = mask := by
  unfold AllBitsSet
  simp [beq_iff_eq]

theorem anyBitSet_permits_missing_bit :
    ∃ flags mask : UInt32,
      AnyBitSet flags mask = true ∧ AllBitsSet flags mask = false :=
  ⟨1, 3, by decide, by decide⟩

theorem authTransitionOk_iff (authed : Bool) (state requiredState : UInt32) :
    AuthTransitionOk authed state requiredState = true ↔
      authed = true ∧ state = requiredState := by
  unfold AuthTransitionOk
  simp [beq_iff_eq]

theorem framedRangeOk_sound (declaredLen actualLen offset count : UInt64)
    (h : FramedRangeOk declaredLen actualLen offset count = true) :
    declaredLen.toNat ≤ actualLen.toNat ∧
    offset.toNat ≤ declaredLen.toNat ∧
    offset.toNat + count.toNat ≤ actualLen.toNat := by
  unfold FramedRangeOk at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨hd, ho, hc⟩
  have hd' : declaredLen.toNat ≤ actualLen.toNat := UInt64.le_iff_toNat_le.mp hd
  have ho' : offset.toNat ≤ declaredLen.toNat := UInt64.le_iff_toNat_le.mp ho
  have hc' : count.toNat ≤ (declaredLen - offset).toNat := UInt64.le_iff_toNat_le.mp hc
  rw [UInt64.toNat_sub_of_le declaredLen offset ho] at hc'
  omega

theorem quotaAddOk_no_overflow (used delta cap : UInt64)
    (h : QuotaAddOk used delta cap = true) :
    used.toNat + delta.toNat ≤ cap.toNat := by
  unfold QuotaAddOk at h
  simp only [decide_eq_true_eq] at h
  rcases h with ⟨hu, hd⟩
  have hu' : used.toNat ≤ cap.toNat := UInt64.le_iff_toNat_le.mp hu
  have hd' : delta.toNat ≤ (cap - used).toNat := UInt64.le_iff_toNat_le.mp hd
  rw [UInt64.toNat_sub_of_le cap used hu] at hd'
  omega

theorem replayWindowAccept_in_window (highSeq seq windowBits bitmap : UInt64)
    (hle : seq ≤ highSeq)
    (h : ReplayWindowAccept highSeq seq windowBits bitmap = true) :
    highSeq.toNat - seq.toNat < windowBits.toNat ∧
    highSeq.toNat - seq.toNat < 64 ∧
    ((bitmap >>> (highSeq - seq)) &&& 1) = 0 := by
  unfold ReplayWindowAccept at h
  have hnotgt : ¬ seq > highSeq := by
    intro hgt
    have := UInt64.lt_iff_toNat_lt.mp hgt
    have := UInt64.le_iff_toNat_le.mp hle
    omega
  rw [ite_eq_right hnotgt] at h
  by_cases hage : highSeq - seq ≥ windowBits || highSeq - seq ≥ 64
  · rw [ite_eq_left hage] at h; cases h
  · rw [ite_eq_right hage] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hage
    have hsub := UInt64.toNat_sub_of_le highSeq seq hle
    have h1 : ¬ windowBits.toNat ≤ (highSeq - seq).toNat :=
      fun hle1 => hage.1 (UInt64.le_iff_toNat_le.mpr hle1)
    have h2 : ¬ (64 : UInt64).toNat ≤ (highSeq - seq).toNat :=
      fun hle2 => hage.2 (UInt64.le_iff_toNat_le.mpr hle2)
    refine ⟨?_, ?_, ?_⟩
    · omega
    · change ¬ 64 ≤ (highSeq - seq).toNat at h2; omega
    · simpa [beq_iff_eq] using h

theorem replayWindowAccept_rejects_stale (highSeq seq windowBits bitmap : UInt64)
    (hle : seq ≤ highSeq)
    (hstale : highSeq.toNat - seq.toNat ≥ windowBits.toNat) :
    ReplayWindowAccept highSeq seq windowBits bitmap = false := by
  unfold ReplayWindowAccept
  have hnotgt : ¬ seq > highSeq := by
    intro hgt
    have := UInt64.lt_iff_toNat_lt.mp hgt
    have := UInt64.le_iff_toNat_le.mp hle
    omega
  rw [ite_eq_right hnotgt]
  have hage : (highSeq - seq ≥ windowBits || highSeq - seq ≥ 64) = true := by
    have hsub := UInt64.toNat_sub_of_le highSeq seq hle
    have hge : windowBits ≤ highSeq - seq := UInt64.le_iff_toNat_le.mpr (by omega)
    simp [hge]
  rw [ite_eq_left hage]

theorem epochConsistent_iff (checkedEpoch currentEpoch : UInt64) (allowed : Bool) :
    EpochConsistent checkedEpoch currentEpoch allowed = true ↔
      allowed = true ∧ checkedEpoch = currentEpoch := by
  unfold EpochConsistent
  simp [beq_iff_eq]

end CveLogic
