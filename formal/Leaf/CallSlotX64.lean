import Leaf.CallKeptX64
import Leaf.SlotX64

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Lay Region Dest)
open A64Leaf (Code)
open X64Leaf (MemAgree calleeSaved savable)
open X64Leaf.Sim (quietLayout)

structure KeptSlots (P : Prog X64.Reg) (M : Module) (f : FnId) (rs : List Region) (m0 : Mem) (a0 : X64.State) (m : Mem)
    (a : X64.State) : Prop where
  shut : Kept P M f m0 a0 (m.close rs) a
  slots : Slots P (P.top f (sp a0).toNat) rs m0 m a.mem

section Kept

variable {P : Prog X64.Reg} {M : Module} {f g : FnId} {args : List Val} {rs : List Region} {m0 m m' : Mem} {a0 a a' b : X64.State}
  {fr : X64Leaf.Frame} {c : Code}

theorem SlotFrame.toKept {sv : List (X64.Reg × Nat)} (F : SlotFrame P M f sv rs m0 a0 m a) : KeptSlots P M f rs m0 a0 m a :=
  ⟨F.shut.toKept, F.slots⟩

theorem KeptSlots.nil (K : Kept P M f m0 a0 m a) : KeptSlots P M f [] m0 a0 m a := ⟨by rw [close_none]; exact K, .nil K.mem⟩

theorem KeptSlots.bare (K : KeptSlots P M f [] m0 a0 m a) : Kept P M f m0 a0 m a := by
  have h := K.shut
  rwa [close_none] at h

theorem KeptSlots.next (K : KeptSlots P M f rs m0 a0 m a) (h : Kept P M f m0 a0 (m'.close rs) b) (hok : m'.Ok) (ha : MemAgree m' b.mem)
    (hl : ∀ r ∈ rs, r ∈ m'.live) : KeptSlots P M f rs m0 a0 m' b :=
  ⟨h, h.mem, hok, ha, fun r hr => ⟨hl r hr, (K.slots.held r hr).2⟩, K.slots.inside⟩

theorem KeptSlots.open {room : Nat} {sv : List Nat} {ls : List Lay} {os : List Nat} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hr : P.lo + room + 8 ≤ (sp a0).toNat) (h : spotsOk room sv ls os = true) :
    KeptSlots P M f (spots (sp a0 - 8#64) ls os) m0 a0 (m0.open (spots (sp a0 - 8#64) ls os)) a0 := by
  have hg := hP.guard
  have hl := hP.low
  have h16 := E.align
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  obtain ⟨S, _⟩ := Slots.open E.mem E.high (by rw [h8]; omega) (by omega) (by rw [h8]; omega) (by rw [h8]; omega) h
  have hc : ∀ r ∈ ((m0.open (spots (sp a0 - 8#64) ls os)).close (spots (sp a0 - 8#64) ls os)).live, r ∈ m0.live := fun r hr' =>
    (List.mem_append.mp (close_live.mp hr').1).resolve_left (close_live.mp hr').2
  exact ⟨{ Kept.start E with
    mem := S.shut
    live := fun r hr' => .inl (hc r hr')
    slots := fun r hr' _ => close_live.mpr ⟨List.mem_append.mpr (.inr hr'), fun h1 => (S.held r h1).2.2 hr'⟩ }, S⟩

theorem KeptSlots.call {v : Option Val} (F : KeptSlots P M f rs m0 a0 m a) (hhi : P.top f (sp a0).toNat ≤ P.hi)
    (L : Leave P M g m a v m' a') (ho : (P.abi g).out = none) (hd : P.top g (sp a).toNat ≤ P.top f (sp a0).toNat) :
    KeptSlots P M f rs m0 a0 m' a' := by
  have S := F.slots.call hhi L.mem L.live L.slots
  have hfree : ∀ x : BitVec 64, (∀ r ∈ m0.live, r.has x 1 = false) → (∃ b : BitVec 8, a0.mem x = some b) → ∀ r ∈ m.live, r ∉ rs →
      r.has x 1 = false := by
    intro x hn hb r hr h3
    cases hz : r.has x 1 with
    | false => rfl
    | true =>
      obtain ⟨b, hb⟩ := hb
      rcases F.shut.live r (close_live.mpr ⟨hr, h3⟩) with h1 | h1
      · rw [hn r h1] at hz; cases hz
      · rcases h1 x (.inl hz) with h2 | ⟨q, hq, h2⟩
        · rw [hb] at h2; cases h2
        · rw [hn q hq] at h2; cases h2
  refine ⟨⟨S.shut, ?_, ?_, ?_, ?_, L.fs.trans F.shut.fs, L.thread.trans F.shut.thread⟩, S⟩
  · intro r hr
    obtain ⟨hr1, hr2⟩ := close_live.mp hr
    rcases F.slots.fresh L.mem.ok L.live L.slots hr1 hr2 with h1 | h1
    · exact F.shut.live r h1
    · refine .inr fun x hx => ?_
      rcases h1 x hx with h2 | ⟨q, hq, h2⟩
      · cases hc : a0.mem x with
        | none => exact .inl rfl
        | some b =>
          refine .inr (Classical.byContradiction fun hn => ?_)
          obtain ⟨c, hc'⟩ := F.shut.maps x b hc fun q hq => by
            cases hz : q.has x 1 with
            | false => rfl
            | true => exact absurd ⟨q, hq, hz⟩ hn
          rw [h2] at hc'
          cases hc'
      · rcases F.shut.live q hq with h3 | h3
        · exact .inr ⟨q, h3, h2⟩
        · exact h3 x (.inl h2)
  · intro r hr hk
    obtain ⟨h1, h2⟩ := close_live.mp (F.shut.slots r hr hk)
    exact close_live.mpr ⟨L.slots r h1 hk, h2⟩
  · intro x b hb hn
    by_cases h1 : ∃ r ∈ rs, r.has x 1 = true
    · obtain ⟨r, hr, h2⟩ := h1
      exact L.mem.live_mapped (S.held r hr).1 h2
    · obtain ⟨c, hc⟩ := F.shut.maps x b hb hn
      refine L.maps x c hc fun r hr => ?_
      by_cases h2 : r ∈ rs
      · cases hz : r.has x 1 with
        | false => rfl
        | true => exact absurd ⟨r, h2, hz⟩ h1
      · exact hfree x hn ⟨b, hb⟩ r hr h2
  · intro x b hb h1 h2 h3
    refine L.kept x b (F.shut.kept x b hb h1 h2 h3) (fun h4 => h1 ⟨h4.1, by have := h4.2; omega⟩) (fun r hr => ?_) (fun h4 => ?_)
    · by_cases h4 : r ∈ rs
      · cases hz : r.has x 1 with
        | false => rfl
        | true =>
          have h5 := has_one.mp hz
          have h6 := F.slots.inside r h4
          exact absurd ⟨by omega, by omega⟩ h1
      · exact hfree x h2 ⟨b, hb⟩ r hr h4
    · obtain ⟨r, hr, _⟩ := h4
      rw [ho] at hr
      cases hr

theorem InFrame.withSlots {sv : List (X64.Reg × Nat)} {room : Nat} {ls : List Lay} {os : List Nat}
    (K : KeptSlots P M f (spots (sp a0 - 8#64) ls os) m0 a0 m a) (F : InFrame P M f sv m0 a0 (m.close (spots (sp a0 - 8#64) ls os)) a)
    (hr : room + 8 ≤ (sp a0).toNat) (h : spotsOk room (sv.map Prod.snd) ls os = true) :
    SlotFrame P M f sv (spots (sp a0 - 8#64) ls os) m0 a0 m a := by
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  have hspot : ∀ r ∈ spots (sp a0 - 8#64) ls os, ∃ l o, SpotIn room (sv.map Prod.snd) l o ∧ r.size = l.size ∧
      r.base.toNat = (sp a0).toNat - 8 - o := by
    intro r hr'
    obtain ⟨p, hp, rfl⟩ := mem_spots hr'
    have h1 := zip_in h p hp
    have h2 := h1.room
    refine ⟨p.1, p.2, h1, rfl, ?_⟩
    show (sp a0 - 8#64 - BitVec.ofNat 64 p.2).toNat = _
    rw [spot_toNat (by rw [h8]; omega), h8]
  refine ⟨F, K.slots, fun r hr' => ?_, fun p hp' r hr' => ?_⟩
  · obtain ⟨l, o, h1, h2, h3⟩ := hspot r hr'
    have h4 := h1.size
    have h5 := h1.room
    omega
  · obtain ⟨l, o, h1, h2, h3⟩ := hspot r hr'
    have h4 := h1.size
    have h5 := h1.room
    have h6 := h1.saved p.2 (List.mem_map_of_mem hp')
    omega

theorem turn_kept {W : World} {calls : FnId → List FnId} {R : Ir.State → X64.State → Prop} {s t : Ir.State} {as : List Val} {n : Nat}
    {a1 : X64.State} {d : Dest} {φ : Ir.Frame} {room : Nat} {ls : List Lay} {os : List Nat} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [φ]) (hf : φ.fn = f) (hg : g ∈ calls f)
    (hm : Reach (contract P M) a1 a) (K : KeptSlots P M f (spots (sp a0 - 8#64) ls os) m0 a0 t.mem a)
    (hL : (quietLayout c (sp a0) fr a0.fs).Ok c) (hroom : P.lo + 16 + fr.locals ≤ (sp a0).toNat)
    (near : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a a')
    (V : X64Leaf.SavedOk (quietLayout c (sp a0) fr a0.fs) { a0 with mem := fill P (sp a0).toNat (ownOf fr) a0.mem } a')
    (hs : spotsOk room (fr.saved.map Prod.snd) ls os = true) (hin : room ≤ fr.locals) (S : Site P f g fr.saved a0 a n)
    (hu : ∀ r ∈ spots (sp a0 - 8#64) ls os, (sp a).toNat + (P.abi g).stack ≤ r.base.toNat) (hq : Places (P.abi g))
    (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a)
    (hR : ∀ v m' b, SlotBack P M f g fr.saved (spots (sp a0 - 8#64) ls os) m0 a0 a (a.rip + BitVec.ofNat 64 n) v m' b →
      KeptSlots P M f (spots (sp a0 - 8#64) ls os) m0 a0 m' b →
      (∀ b', Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) b b' →
        X64Leaf.SavedOk (quietLayout c (sp a0) fr a0.fs) { a0 with mem := fill P (sp a0).toNat (ownOf fr) a0.mem } b') →
      R ⟨[{ φ with env := Ir.give φ.env d v }], m'⟩ b) : Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  have F := InFrame.withSlots (room := room) K (saved_frame hP E hL hroom K.shut near V) (by omega) hs
  refine turn_slots hP E hr hc hf hg hm F S hu hq ho A fun v m' b B => hR v m' b B B.frame.toKept fun b' h => ?_
  exact frame_saved hP E hL hroom B.frame.shut h

end Kept

end Leaf.X
