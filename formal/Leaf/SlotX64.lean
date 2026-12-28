import Leaf.SlotCopy
import Leaf.CallTurn

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Dest Region Lay)
open A64Leaf (Code)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)

structure SlotFrame (P : Prog X64.Reg) (M : Module) (f : FnId) (sv : List (X64.Reg × Nat)) (rs : List Region) (m0 : Mem)
    (a0 : X64.State) (m : Mem) (a : X64.State) : Prop where
  shut : InFrame P M f sv m0 a0 (m.close rs) a
  slots : Slots P (P.top f (sp a0).toNat) rs m0 m a.mem
  under : ∀ r ∈ rs, r.base.toNat + r.size + 8 ≤ (sp a0).toNat
  clear : ∀ p ∈ sv, ∀ r ∈ rs, r.base.toNat + r.size + 8 + p.2 ≤ (sp a0).toNat ∨ (sp a0).toNat ≤ r.base.toNat + p.2

section Slot

variable {P : Prog X64.Reg} {M : Module} {f g : FnId} {sv : List (X64.Reg × Nat)} {rs : List Region} {m0 m m' : Mem}
  {a0 a : X64.State}

theorem SlotFrame.nil (F : InFrame P M f sv m0 a0 m a) : SlotFrame P M f sv [] m0 a0 m a where
  shut := by rw [close_none]; exact F
  slots := .nil F.mem
  under _ h := nomatch h
  clear _ _ _ h := nomatch h

theorem SlotFrame.bare (F : SlotFrame P M f sv [] m0 a0 m a) : InFrame P M f sv m0 a0 m a := by
  have h := F.shut
  rwa [close_none] at h

theorem SlotFrame.open {room : Nat} {ls : List Lay} {os : List Nat} (hP : P.Ok) (F : InFrame P M f sv m0 a0 m0 a)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) (h16 : (sp a0).toNat % 16 = 8) (hr : P.lo + room + 8 ≤ (sp a0).toNat)
    (h : spotsOk room (sv.map Prod.snd) ls os = true) :
    SlotFrame P M f sv (spots (sp a0 - 8#64) ls os) m0 a0 (m0.open (spots (sp a0 - 8#64) ls os)) a ∧
      Ir.place ls (seats (sp a0 - 8#64) os) m0.live = some (spots (sp a0 - 8#64) ls os) := by
  have hg := hP.guard
  have hl := hP.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  obtain ⟨S, hp⟩ := Slots.open F.mem hhi (by rw [h8]; omega) (by omega) (by rw [h8]; omega) (by rw [h8]; omega) h
  have hspot : ∀ r ∈ spots (sp a0 - 8#64) ls os, ∃ l o, SpotIn room (sv.map Prod.snd) l o ∧ r.size = l.size ∧
      r.base.toNat = (sp a0).toNat - 8 - o := by
    intro r hr'
    obtain ⟨p, hp, rfl⟩ := mem_spots hr'
    have h1 := zip_in h p hp
    have h2 := h1.room
    refine ⟨p.1, p.2, h1, rfl, ?_⟩
    show (sp a0 - 8#64 - BitVec.ofNat 64 p.2).toNat = _
    rw [spot_toNat (by rw [h8]; omega), h8]
  refine ⟨⟨?_, S, fun r hr' => ?_, fun p hp' r hr' => ?_⟩, hp⟩
  · have hc : ∀ r ∈ ((m0.open (spots (sp a0 - 8#64) ls os)).close (spots (sp a0 - 8#64) ls os)).live, r ∈ m0.live := fun r hr' =>
      (List.mem_append.mp (close_live.mp hr').1).resolve_left (close_live.mp hr').2
    exact { F with
      mem := S.shut
      live := fun r hr' => F.live r (hc r hr')
      slots := fun r hr' _ => close_live.mpr ⟨List.mem_append.mpr (.inr hr'), fun h1 => (S.held r h1).2.2 hr'⟩ }
  · obtain ⟨l, o, h1, h2, h3⟩ := hspot r hr'
    have h4 := h1.size
    have h5 := h1.room
    omega
  · obtain ⟨l, o, h1, h2, h3⟩ := hspot r hr'
    have h4 := h1.size
    have h5 := h1.room
    have h6 := h1.saved p.2 (List.mem_map_of_mem hp')
    omega

theorem start_open {room : Nat} {sv os : List Nat} {args : List Val} {b : Ir.Block} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hb : M.block? f 0 = some b) (hr : room + 8 < P.guard) (h : spotsOk room sv (Ir.slotLays M.tab.types b) os = true)
    (o : Bool) (fill : Ir.Raw) :
    Ir.start M ⟨o, seats (sp a0 - 8#64) os, fill⟩ f args m0 =
      some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, spots (sp a0 - 8#64) (Ir.slotLays M.tab.types b) os, .none⟩],
        m0.open (spots (sp a0 - 8#64) (Ir.slotLays M.tab.types b) os)⟩ := by
  have hl := hP.low
  have h1 := E.low
  have h2 := E.align
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  obtain ⟨hd, b', _, hb', _, _, h3, h4⟩ := E.head
  rw [hb] at hb'
  cases hb'
  refine start_slots hb ?_ (place_free E.mem (by omega) (by omega) (by omega) (by omega) h) o fill
  have h5 := congrArg List.length h3
  rw [List.length_map] at h5
  have h6 := h4.1
  omega

theorem SlotFrame.mem_at (hP : P.Ok) (F : SlotFrame P M f sv rs m0 a0 m a) (hhi : P.top f (sp a0).toNat ≤ P.hi) {t : Nat}
    (ht : t ≤ P.top f (sp a0).toNat) (hb : ∀ r ∈ rs, t ≤ r.base.toNat) : MemOk P t m a.mem := F.slots.below hP hhi ht hb

theorem Leave.word_slots (hP : P.Ok) {t : Nat} {b0 b : X64.State} {v : Option Val} (S : Slots P t rs m0 m b0.mem)
    (ht : t ≤ P.hi) (L : Leave P M g m b0 v m' b) (ho : (P.abi g).out = none) (hs : P.lo ≤ (Leaf.X.sp b0).toNat)
    {x : BitVec 64} (h1 : P.top g (Leaf.X.sp b0).toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ t)
    (hc : ∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat) :
    X64.load64 b.mem x = X64.load64 b0.mem x := by
  have hh := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := x) (by omega) hj
  unfold Prog.top at h1
  obtain ⟨c, hc'⟩ := S.shut.stack (x + BitVec.ofNat 64 j) (by omega) (by omega)
  rw [hc']
  refine L.kept _ _ hc' (fun hb => ?_) (fun r hr => ?_) (fun hx => ?_)
  · have := hb.2
    unfold Prog.top at this
    omega
  · cases hq : r.has (x + BitVec.ofNat 64 j) 1 with
    | false => rfl
    | true =>
      have hlow := hP.low
      by_cases h3 : r ∈ rs
      · have h4 := has_one.mp hq
        have h5 := hc r h3
        omega
      · exact absurd (⟨by omega, by omega⟩ : Below P t (x + BitVec.ofNat 64 j)) (S.shut.off r (close_live.mpr ⟨hr, h3⟩) _ hq).1
  · obtain ⟨r, hr, _⟩ := hx
    rw [ho] at hr
    cases hr

theorem SlotFrame.call (hP : P.Ok) {a' : X64.State} {v : Option Val} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) (L : Leave P M g m a v m' a') (ho : (P.abi g).out = none)
    (hs : P.lo ≤ (sp a).toNat) (hd : P.top g (sp a).toNat + 8 ≤ (sp a0).toNat)
    (hv : ∀ p ∈ sv, P.top g (sp a).toNat + 8 + p.2 ≤ (sp a0).toNat) : SlotFrame P M f sv rs m0 a0 m' a' := by
  have hh := hP.hi
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hg : P.top g (sp a).toNat = (sp a).toNat + 8 + (P.abi g).stack := rfl
  have hsub : ∀ k : Nat, k ≤ (sp a0).toNat → (sp a0 - BitVec.ofNat 64 k).toNat = (sp a0).toNat - k := fun k hk => sub_toNat hk
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := hsub 8 (by omega)
  have hbp : X64.Reg.rbp ∈ calleeSaved := by decide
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
  refine ⟨⟨(L.regs _ hbp).trans F.shut.rbp, ?_, ?_, ?_, ?_, S.shut, ?_, ?_, ?_, ?_, L.fs.trans F.shut.fs, L.thread.trans F.shut.thread⟩, S, F.under, F.clear⟩
  · rw [L.word_slots hP F.slots hhi ho hs (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.old
  · rw [L.word_slots hP F.slots hhi ho hs (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.ret
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (8 + p.2) (by omega)
    rw [L.word_slots hP F.slots hhi ho hs (by omega) (by omega) fun r hr => by have := F.clear p hp r hr; omega]
    exact F.shut.saved p hp
  · intro r hr hn
    rw [L.regs r (List.mem_cons_of_mem _ hr)]
    exact F.shut.regs r hr hn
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

theorem SlotFrame.store (hP : P.Ok) {b : X64.State} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) {x v : BitVec 64} (h1 : P.lo ≤ x.toNat) (h2 : x.toNat + 16 ≤ (sp a0).toNat)
    (hv : ∀ p ∈ sv, x.toNat + 16 + p.2 ≤ (sp a0).toNat) (hr : ∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat)
    (hm : b.mem = X64.storeRaw a.mem .q x v) (hg : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r) (hfs : b.fs = a.fs) :
    SlotFrame P M f sv rs m0 a0 m b where
  shut := F.shut.store hP hhi h1 h2 hv hm hg hfs
  slots := by
    have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
    rw [hm]
    exact F.slots.store hP hhi (t := x.toNat + 8) (by omega) hr h1 (Nat.le_refl _)
  under := F.under
  clear := F.clear

theorem SlotFrame.wrote (hP : P.Ok) {b : X64.State} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) (hl : P.lo + 8 ≤ (sp a0).toNat) (hv : ∀ p ∈ sv, P.lo + 8 + p.2 ≤ (sp a0).toNat)
    {to : BitVec 64} {k : Nat} {cs : Ir.Cells} (hd : m.reach to k true = none) (hk : cs.length ≤ k)
    (hw : Wrote P 0 to cs a.mem b.mem) (hr : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r) (hfs : b.fs = a.fs) :
    SlotFrame P M f sv rs m0 a0 (m.write to cs) b := by
  have hh := hP.hi
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hsub : ∀ k : Nat, k ≤ (sp a0).toNat → (sp a0 - BitVec.ofNat 64 k).toNat = (sp a0).toNat - k := fun k hk => sub_toNat hk
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := hsub 8 (by omega)
  have hbp : X64.Reg.rbp ∈ calleeSaved := by decide
  have S := F.slots.wrote hP hhi (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hd hk hw
  have far : ∀ x : BitVec 64, (∀ r ∈ m.live, r.has x 1 = false) → b.mem x = a.mem x := fun x hx =>
    hw.rest x (fun j hj => reach_far F.slots.ok hd hx j (by omega)) no_below
  refine ⟨⟨(hr _ hbp).trans F.shut.rbp, ?_, ?_, ?_, ?_, S.shut, ?_, ?_, ?_, ?_, hfs.trans F.shut.fs,
    (write_thread cs m to).trans F.shut.thread⟩, S, F.under, F.clear⟩
  · rw [F.slots.word hP hhi hd hk hw (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.old
  · rw [F.slots.word hP hhi hd hk hw (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.ret
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (8 + p.2) (by omega)
    rw [F.slots.word hP hhi hd hk hw (by omega) (by omega) fun r hr => by have := F.clear p hp r hr; omega]
    exact F.shut.saved p hp
  · intro r h1 hn
    rw [hr r (List.mem_cons_of_mem _ h1)]
    exact F.shut.regs r h1 hn
  · intro r h1
    obtain ⟨h2, h3⟩ := close_live.mp h1
    exact F.shut.live r (close_live.mpr ⟨write_live.mp h2, h3⟩)
  · intro r h1 h2
    obtain ⟨h3, h4⟩ := close_live.mp (F.shut.slots r h1 h2)
    exact close_live.mpr ⟨write_live.mpr h3, h4⟩
  · intro x c hx hn
    obtain ⟨d, hd'⟩ := F.shut.maps x c hx hn
    by_cases h1 : ∃ j, j < cs.length ∧ x = to + BitVec.ofNat 64 j
    · obtain ⟨j, hj, e⟩ := h1
      rw [e]; exact (hw.put j hj).1
    · exact ⟨d, by rw [hw.rest x (fun j hj e => h1 ⟨j, hj, e⟩) no_below]; exact hd'⟩
  · intro x c hx h1 h2 h3
    rw [far x fun r h4 => ?_]
    · exact F.shut.kept x c hx h1 h2 h3
    · cases hz : r.has x 1 with
      | false => rfl
      | true =>
        by_cases h5 : r ∈ rs
        · have h6 := has_one.mp hz
          have h7 := F.slots.inside r h5
          exact absurd ⟨by omega, by omega⟩ h1
        · rcases F.shut.live r (close_live.mpr ⟨h4, h5⟩) with h6 | h6
          · rw [h2 r h6] at hz; cases hz
          · rcases h6 x (.inl hz) with h7 | ⟨q, hq, h7⟩
            · rw [hx] at h7; cases h7
            · rw [h2 q hq] at h7; cases h7

theorem SlotFrame.regs_only {b : X64.State} (F : SlotFrame P M f sv rs m0 a0 m a) (hm : b.mem = a.mem)
    (hr : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r) (hfs : b.fs = a.fs) : SlotFrame P M f sv rs m0 a0 m b :=
  ⟨F.shut.regs_only hm hr hfs, by rw [hm]; exact F.slots, F.under, F.clear⟩

theorem SlotFrame.finish {args : List Val} {pc : BitVec 64} {v : Option Val} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (F : SlotFrame P M f sv rs m0 a0 m a) (hreg : ∀ r ∈ savable, a.gprs r = a0.gprs r)
    (hpc : a.rip = pc) (h1 : decodeAt P.code pc = some (.mem .leave, 1))
    (h2 : decodeAt P.code (pc + 1#64) = some (.flow .ret, 1))
    (hv : ∀ b : X64.State, (∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b.gprs r = a.gprs r) → b.mem = a.mem →
      ∃ h, M.head? f = some h ∧ match h.ret, v with
        | none, none => True
        | some t, some v => match (P.abi f).out with
          | none => Held (fun r => some (b.gprs r)) M.tab.types t v (P.abi f).ret
          | some r => b.gprs X64.Reg.rax = a0.gprs r ∧ M.tab.types.ok t v ∧
              ImageAt b.mem (M.tab.types.store t v) (a0.gprs r)
        | _, _ => False) :
    ∃ b, Moves (contract P M) a [] b ∧ Leave P M f m0 a0 v (m.close rs) b :=
  F.shut.finish hP E hreg hpc h1 h2 hv

structure SlotBack (P : Prog X64.Reg) (M : Module) (f g : FnId) (sv : List (X64.Reg × Nat)) (rs : List Region) (m0 : Mem)
    (a0 a : X64.State) (ret : BitVec 64) (v : Option Val) (m : Mem) (b : X64.State) : Prop where
  pc : b.rip = ret
  sp : Leaf.X.sp b = Leaf.X.sp a
  regs : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r
  frame : SlotFrame P M f sv rs m0 a0 m b
  words : ∀ x : BitVec 64, (Leaf.X.sp a).toNat + (P.abi g).stack ≤ x.toNat → x.toNat + 8 ≤ P.top f (Leaf.X.sp a0).toNat →
    (∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat) → X64.load64 b.mem x = X64.load64 a.mem x
  value : ∃ h, M.head? g = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => Held (fun r => some (b.gprs r)) M.tab.types t v (P.abi g).ret
    | _, _ => False

theorem call_slots {args as : List Val} {n : Nat} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (F : SlotFrame P M f sv rs m0 a0 m a) (S : Site P f g sv a0 a n) (hu : ∀ r ∈ rs, (sp a).toNat + (P.abi g).stack ≤ r.base.toNat)
    (hq : Places (P.abi g)) (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a) :
    ((sp a0).toNat - P.lo < P.size f + P.own g ∧ Fault P a) ∨
      ∃ b, X64.step a = .next b ∧ Enter P M g as m b ∧ (sp b).toNat - P.lo < (sp a0).toNat - P.lo ∧
        (sp a0).toNat - P.lo ≤ (sp b).toNat - P.lo + P.size f ∧
        ∀ v m' b', Leave P M g m b v m' b' → SlotBack P M f g sv rs m0 a0 a (a.rip + BitVec.ofNat 64 n) v m' b' := by
  obtain ⟨rel, hd, htgt⟩ := S.code
  have hh := hP.hi
  have hgl := hP.low
  have hhi := E.high
  have hlo := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have s1 := S.down
  have s2 := S.size
  have s3 := S.near
  have hmc := F.slots.shut
  have h8 : (sp a - 8#64).toNat = (sp a).toNat - 8 := sub_toNat (k := 8) (by omega)
  by_cases hs : P.lo + 8 ≤ (sp a).toNat
  case neg =>
    have hx : P.InGuard (sp a - 8#64) := by unfold Prog.InGuard; omega
    exact .inl ⟨by omega, Fault.of (no_call hmc.code rfl hd (hmc.unmapped hx.1 hx.2)) hx⟩
  refine .inr ?_
  obtain ⟨b, D⟩ := do_call hmc.code rfl hd (X64Leaf.mapped_iff.mpr (hmc.mapped (by omega) (by omega) hh))
  have sb : sp b = sp a - 8#64 := by show b.gprs X64.Reg.rsp = _; rw [D.gprs, upd_same]
  have hregs : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r := by rw [D.gprs]; exact upd_saved (by decide)
  have Fb : SlotFrame P M f sv rs m0 a0 m b :=
    F.store hP hhi (by omega) (by omega) (fun p hp => by have := S.saved p hp; omega)
      (fun r hr => by have := hu r hr; omega) D.mem hregs D.fs
  have hl : X64.load64 b.mem (sp b) = some (a.rip + BitVec.ofNat 64 n) := by rw [sb, D.mem]; exact load64_same _ _ _
  have htg : P.top g (sp b).toNat = (sp a).toNat + (P.abi g).stack := by unfold Prog.top; rw [sb]; omega
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, sent a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (a.gprs r) = some (b.gprs r)
      rw [D.gprs, upd_other]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      have h1 := hq.mems q hq1 off hp
      have e1 : sp b + BitVec.ofNat 64 (8 + off) = sp a + BitVec.ofNat 64 off := by
        rw [sb]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have e2 : (sp a + BitVec.ofNat 64 off).toNat = (sp a).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      show X64.load64 a.mem _ = X64.load64 b.mem _
      rw [e1, D.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
  refine ⟨b, D.step, ?_, by rw [sb]; omega, by rw [sb]; omega, fun v m' b' L => ?_⟩
  · obtain ⟨h, b0, h1, h2, h3, h4, h6, h7⟩ := A.head
    refine ⟨⟨h, b0, h1, h2, h3, h4, h6, args_congr h7 hsent⟩, A.typed, D.rip.trans htgt, by rw [sb]; have := S.align; omega,
      by rw [sb]; omega, by rw [htg]; omega, Fb.mem_at hP hhi (by rw [htg]; omega) (by rw [htg]; exact hu), fun hq1 r hr => ?_, ⟨fun r hr => (by rw [ho] at hr; cases hr), fun x hx => ?_⟩,
      Fb.shut.block E.block⟩
    · rw [hl] at hr
      cases hr
      exact S.back hq1
    · obtain ⟨r, hr, _⟩ := hx
      rw [ho] at hr
      cases hr
  · have hs' : P.lo ≤ (sp b).toNat := by rw [sb]; omega
    refine ⟨?_, ?_, fun r hr => (L.regs r hr).trans (hregs r hr), Fb.call hP hhi L ho hs' (by omega)
      (fun p hp => by have := S.saved p hp; omega), fun x hx1 hx2 hx3 => ?_, ?_⟩
    · have h1 := L.pc
      rw [hl] at h1
      exact (Option.some.inj h1).symm
    · rw [L.sp, sb, BitVec.sub_add_cancel]
    · rw [L.word_slots hP Fb.slots hhi ho hs' (by omega) hx2 hx3, D.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
    · obtain ⟨h, h1, h2⟩ := L.value
      refine ⟨h, h1, ?_⟩
      rw [ho] at h2
      exact h2

theorem copy_leave {h : Ir.Head} {b b' : X64.State} {to src : BitVec 64} {k : Nat} (hP : P.Ok) (hh : M.head? g = some h)
    (hn : h.ret = none) (ht : P.top g (sp b).toNat ≤ P.hi) (hm : MemOk P (P.top g (sp b).toNat) m b.mem)
    (hs : m.reach src k false = none) (hd : m.reach to k true = none)
    (hc : Copied P (P.top g (sp b).toNat) to src k b.mem b'.mem) (hpc : X64.load64 b.mem (sp b) = some b'.rip)
    (hsp : sp b' = sp b + 8#64) (hr : ∀ r ∈ calleeSaved, b'.gprs r = b.gprs r) (hfs : b'.fs = b.fs) :
    Leave P M g m b none (m.write to (m.cells src k)) b' where
  pc := hpc
  sp := hsp
  regs := hr
  mem := hm.copy hP ht hs hd hc
  live := write_fresh
  slots _ h1 _ := write_live.mpr h1
  maps := copy_maps hm hd hc
  value := ⟨h, hh, by rw [hn]; trivial⟩
  kept _ _ h1 h2 h3 _ := (copy_kept hm hd hc h2 h3).trans h1
  fs := hfs
  thread := write_thread _ m to

theorem turn_slots {W : World} {calls : FnId → List FnId} {R : Ir.State → X64.State → Prop} {s t : Ir.State}
    {args as : List Val} {n : Nat} {a1 : X64.State} {d : Dest} {fr : Ir.Frame} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [fr]) (hf : fr.fn = f) (hg : g ∈ calls f)
    (hm : Reach (contract P M) a1 a) (F : SlotFrame P M f sv rs m0 a0 t.mem a) (S : Site P f g sv a0 a n)
    (hu : ∀ r ∈ rs, (sp a).toNat + (P.abi g).stack ≤ r.base.toNat) (hq : Places (P.abi g)) (ho : (P.abi g).out = none)
    (A : Takes M (P.abi g) g as a)
    (hR : ∀ v m' b, SlotBack P M f g sv rs m0 a0 a (a.rip + BitVec.ofNat 64 n) v m' b →
      R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b) : Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  rcases call_slots hP E F S hu hq ho A with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · exact .full t g as d fr a hr hc hf h1 hm h2
  · exact .call t g as d fr b hr hc hf hg (Moves.of_goes hm h1) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

end Slot

end Leaf.X
