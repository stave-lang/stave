import X64Leaf.Sim.Top
import A64Leaf.EntryExists

set_option autoImplicit false

namespace X64Leaf.Sim

open A64Leaf (Code TrapEnv CheckConfig Span zeroVal zeroVal_rep noMem)

def quiet (c : Code) (sp : BitVec 64) : X64.State where
  gprs := fun r => if r = X64.Reg.rsp then sp else 0#64
  xmm := fun _ => 0#128
  rip := c.base
  flags := ⟨none, none, none, none, none, none⟩
  mem := fun a => some ((c.readU8 a).getD 0#8)

def quietLayout (c : Code) (sp : BitVec 64) (fr : Frame) (th : BitVec 64 := 0#64) : Layout where
  codeSpan := ⟨c.base, c.size, []⟩
  frameSpan := ⟨sp - BitVec.ofNat 64 (24 + fr.locals), fr.bytes, fr.holes⟩
  guardSpan := ⟨0#64, 0, []⟩
  entrySp := sp
  frame := fr
  thread := th

theorem closed_frame {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (hfr : FrameIsHint) (h : checkClosedX64 cfg M c hint tenv f = .ok ()) :
    (frameOfHint hint).ok = true ∧ c.base.toNat % 16 = 0 := by
  unfold checkClosedX64 checkClosedAtX64 at h
  split at h
  · cases h
  · rename_i fr cuts hrc
    obtain ⟨h1, h2, _, h4, _⟩ := hfr M c hint tenv f fr cuts 0 hrc
    have h1 : fr = frameOfHint hint := h1
    exact ⟨h1 ▸ h2, h4⟩

theorem closed_climbed {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (hfr : FrameIsHint) (h : checkClosedX64 cfg M c hint tenv f = .ok ()) :
    4096 ≤ (frameOfHint hint).locals → (frameOfHint hint).climbed c = true := by
  unfold checkClosedX64 checkClosedAtX64 at h
  split at h
  · cases h
  · rename_i fr cuts hrc
    obtain ⟨h1, _, _, _, h5⟩ := hfr M c hint tenv f fr cuts 0 hrc
    have h1 : fr = frameOfHint hint := h1
    exact h1 ▸ h5

theorem entry_exists_of (hfr : FrameIsHint) {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} {f : Ir.FnId} (hck : checkLeafX64 cfg M c hint tenv f = .ok ())
    (hfits : c.base.toNat + c.size ≤ 2 ^ 64) {sp : BitVec 64} (hsp : sp.toNat % 16 = 8)
    (hroom : 24 + (frameOfHint hint).locals ≤ sp.toNat) (htop : sp.toNat + 8 < 2 ^ 64)
    (hapart : sp.toNat + 8 ≤ c.base.toNat ∨ c.base.toNat + c.size + 24 + (frameOfHint hint).locals ≤ sp.toNat)
    (hret : c.inBounds (retAddr (quietLayout c sp (frameOfHint hint)) (quiet c sp)) 1 = false) :
    ∃ args : List Ir.Val,
      EntryRelX64 M f (quietLayout c sp (frameOfHint hint)) c args noMem (quiet c sp) := by
  obtain ⟨⟨hd, b0, S⟩, M', _, hck'⟩ := accepted_parts hck
  obtain ⟨hok, hal⟩ := closed_frame hfr hck'
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  have hb : (sp - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat = sp.toNat - (24 + (frameOfHint hint).locals) := by
    have := sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  refine ⟨hd.params.map (zeroVal M.tab.types), ⟨hd, b0, S.entry (List.length_map ..).symm ?_⟩, ?_, ?_, rfl, ?_, hret, rfl⟩
  · intro k t v w ht hv hr
    rw [argWord_plain (accepted_clean hck)] at hr
    obtain ⟨r, hq, rfl⟩ := Option.map_eq_some_iff.mp hr
    rw [List.getElem?_map, ht] at hv
    cases hv
    have h0 : (quiet c sp).gprs r = 0#64 := by
      have hm : r ∈ argRegs := List.mem_of_getElem? hq
      have hne : r ≠ X64.Reg.rsp := by
        rintro rfl
        revert hm
        decide
      show (if r = X64.Reg.rsp then sp else 0#64) = 0#64
      rw [ite_eq_right hne]
    rw [h0]
    exact zeroVal_rep (S.scalar t (List.mem_of_getElem? ht))
  · refine ⟨rfl, hal, decide_eq_true hfits, ?_, rfl, ?_, hz _, hz _, hsp, hok, rfl, rfl, ?_, htop⟩
    · refine decide_eq_true ?_
      show (sp - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat + (32 + (frameOfHint hint).locals) ≤ 2 ^ 64
      omega
    · unfold quietLayout Span.disjoint
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      rw [hb]
      have h32 : (frameOfHint hint).bytes = 32 + (frameOfHint hint).locals := rfl
      omega
    · show (sp - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat + 24 + (frameOfHint hint).locals = sp.toNat
      omega
  · refine ⟨⟨List.Pairwise.nil, fun _ h => (nomatch h), fun a b h => ?_⟩, fun _ h => (nomatch h), ?_, fun _ h => (nomatch h),
      fun _ _ => ⟨_, rfl⟩, fun _ h => (nomatch h), rfl⟩
    · unfold Ir.Mem.byte noMem at h
      simp only [Ir.Bytes.getElem?_empty] at h
      cases h
    · intro i hi
      show some ((c.readU8 _).getD 0#8) = _
      have hn : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      unfold A64Leaf.Code.readU8
      unfold A64Leaf.Code.size at hi
      rw [dite_eq_left ⟨by omega, by omega⟩]
      rfl
  · show (if X64.Reg.rsp = X64.Reg.rsp then sp else 0#64) = sp
    rw [ite_eq_left rfl]

end X64Leaf.Sim
