import Leaf.SlotCopy
import Leaf.CallA64

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Dest Region Lay)
open A64Leaf (Code readReg calleeSavedNoLr)
open X64Leaf (CodeLoaded)

structure SlotFrame (P : Prog A64.Reg) (M : Module) (f : FnId) (sv : List (A64.Reg × Nat)) (rs : List Region) (m0 : Mem)
    (a0 : A64.State) (m : Mem) (a : A64.State) : Prop where
  shut : InFrame P M f sv m0 a0 (m.close rs) a
  slots : Slots P (P.edge f a0.sp.toNat) rs m0 m a.mem
  under : ∀ r ∈ rs, r.base.toNat + r.size + 16 ≤ a0.sp.toNat
  clear : ∀ p ∈ sv, ∀ r ∈ rs, r.base.toNat + r.size + 16 + p.2 ≤ a0.sp.toNat ∨ a0.sp.toNat ≤ r.base.toNat + 8 + p.2

theorem down_toNat {s : BitVec 64} {k : Nat} (h : k ≤ s.toNat) : (s - BitVec.ofNat 64 k).toNat = s.toNat - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

section Slot

variable {P : Prog A64.Reg} {M : Module} {f g : FnId} {sv : List (A64.Reg × Nat)} {rs : List Region} {m0 m m' : Mem}
  {a0 a : A64.State}

theorem SlotFrame.nil (F : InFrame P M f sv m0 a0 m a) : SlotFrame P M f sv [] m0 a0 m a where
  shut := by rw [close_none]; exact F
  slots := .nil F.mem
  under _ h := nomatch h
  clear _ _ _ h := nomatch h

theorem SlotFrame.bare (F : SlotFrame P M f sv [] m0 a0 m a) : InFrame P M f sv m0 a0 m a := by
  have h := F.shut
  rwa [close_none] at h

theorem SlotFrame.open {room : Nat} {ls : List Lay} {os : List Nat} (hP : P.Ok) (F : InFrame P M f sv m0 a0 m0 a)
    (hhi : P.edge f a0.sp.toNat ≤ P.hi) (h16 : a0.sp.toNat % 16 = 0) (hr : P.lo + room + 16 ≤ a0.sp.toNat)
    (h : spotsOk room (sv.map Prod.snd) ls os = true) :
    SlotFrame P M f sv (spots (a0.sp - 16#64) ls os) m0 a0 (m0.open (spots (a0.sp - 16#64) ls os)) a ∧
      Ir.place ls (seats (a0.sp - 16#64) os) m0.live = some (spots (a0.sp - 16#64) ls os) := by
  have hg := hP.guard
  have hl := hP.low
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h8 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := down_toNat (k := 16) (by omega)
  obtain ⟨S, hp⟩ := Slots.open F.mem hhi (by rw [h8]; omega) (by omega) (by rw [h8]; omega) (by rw [h8]; omega) h
  have hspot : ∀ r ∈ spots (a0.sp - 16#64) ls os, ∃ l o, SpotIn room (sv.map Prod.snd) l o ∧ r.size = l.size ∧
      r.base.toNat = a0.sp.toNat - 16 - o := by
    intro r hr'
    obtain ⟨p, hp, rfl⟩ := mem_spots hr'
    have h1 := zip_in h p hp
    have h2 := h1.room
    refine ⟨p.1, p.2, h1, rfl, ?_⟩
    show (a0.sp - 16#64 - BitVec.ofNat 64 p.2).toNat = _
    rw [spot_toNat (by rw [h8]; omega), h8]
  refine ⟨⟨?_, S, fun r hr' => ?_, fun p hp' r hr' => ?_⟩, hp⟩
  · have hc : ∀ r ∈ ((m0.open (spots (a0.sp - 16#64) ls os)).close (spots (a0.sp - 16#64) ls os)).live, r ∈ m0.live := fun r hr' =>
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
    (hb : M.block? f 0 = some b) (hr : room + 16 < P.guard / 2) (h : spotsOk room sv (Ir.slotLays M.tab.types b) os = true)
    (o : Bool) (fill : Ir.Raw) :
    Ir.start M ⟨o, seats (a0.sp - 16#64) os, fill⟩ f args m0 =
      some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, spots (a0.sp - 16#64) (Ir.slotLays M.tab.types b) os, .none⟩],
        m0.open (spots (a0.sp - 16#64) (Ir.slotLays M.tab.types b) os)⟩ := by
  have hl := hP.low
  have h1 := E.low
  have h2 := E.align
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h8 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := down_toNat (k := 16) (by omega)
  obtain ⟨hd, b', _, hb', _, _, h3, h4⟩ := E.head
  rw [hb] at hb'
  cases hb'
  refine start_slots hb ?_ (place_free E.mem (by omega) (by omega) (by omega) (by omega) h) o fill
  have h5 := congrArg List.length h3
  rw [List.length_map] at h5
  have h6 := h4.1
  omega

theorem SlotFrame.mem_at (hP : P.Ok) (F : SlotFrame P M f sv rs m0 a0 m a) (hhi : P.edge f a0.sp.toNat ≤ P.hi) {t : Nat}
    (ht : t ≤ P.edge f a0.sp.toNat) (hb : ∀ r ∈ rs, t ≤ r.base.toNat) : MemOk P t m a.mem := F.slots.below hP hhi ht hb

theorem Leave.word_slots (hP : P.Ok) {t : Nat} {b0 b : A64.State} {v : Option Val} (S : Slots P t rs m0 m b0.mem)
    (ht : t ≤ P.hi) (L : Leave P M g m b0 v m' b) (ho : (P.abi g).out = none) {x : BitVec 64} (hs : P.lo ≤ x.toNat)
    (h1 : P.edge g b0.sp.toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ t)
    (hc : ∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat) :
    X64.load64 b.mem x = X64.load64 b0.mem x := by
  have hh := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := x) (by omega) hj
  unfold Prog.edge at h1
  obtain ⟨c, hc'⟩ := S.shut.stack (x + BitVec.ofNat 64 j) (by omega) (by omega)
  rw [hc']
  refine L.kept _ _ hc' (fun hb => ?_) (fun r hr => ?_) (fun hx => ?_)
  · have := hb.2
    unfold Prog.edge at this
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

theorem SlotFrame.call (hP : P.Ok) {a' : A64.State} {v : Option Val} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.edge f a0.sp.toNat ≤ P.hi) (L : Leave P M g m a v m' a') (ho : (P.abi g).out = none)
    (hl : P.lo ≤ a0.sp.toNat) (hd : P.edge g a.sp.toNat + 16 ≤ a0.sp.toNat)
    (hv : ∀ p ∈ sv, P.edge g a.sp.toNat + 16 + p.2 ≤ a0.sp.toNat) (hn : ∀ p ∈ sv, 16 + p.2 ≤ P.guard) :
    SlotFrame P M f sv rs m0 a0 m' a' := by
  have hh := hP.hi
  have hgg := hP.guard
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hg : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have hsub : ∀ k : Nat, k ≤ a0.sp.toNat → (a0.sp - BitVec.ofNat 64 k).toNat = a0.sp.toNat - k := fun k hk => down_toNat hk
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := hsub 8 (by omega)
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := hsub 16 (by omega)
  have l16 := F.shut.mem.load_low F.shut.old (by omega)
  have hbp : A64.Reg.fp ∈ calleeSavedNoLr := by decide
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
  refine ⟨⟨(L.regs _ hbp).trans F.shut.fp, ?_, ?_, ?_, ?_, S.shut, ?_, ?_, ?_, ?_, L.sys.trans F.shut.sys, L.thread.trans F.shut.thread⟩, S, F.under, F.clear⟩
  · rw [L.word_slots hP F.slots hhi ho l16 (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.old
  · rw [L.word_slots hP F.slots hhi ho (by omega) (by omega) (by omega) fun r hr => by have := F.under r hr; omega]
    exact F.shut.link
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (16 + p.2) (by omega)
    have h3 := F.shut.mem.load_low (F.shut.saved p hp) (by have := hn p hp; omega)
    rw [L.word_slots hP F.slots hhi ho h3 (by omega) (by omega) fun r hr => by have := F.clear p hp r hr; omega]
    exact F.shut.saved p hp
  · intro r hr hne hn
    rw [L.regs r hr]
    exact F.shut.regs r hr hne hn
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

theorem InFrame.regs_only {b : A64.State} (F : InFrame P M f sv m0 a0 m a) (hm : b.mem = a.mem)
    (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r) (hs : b.sysregs = a.sysregs) : InFrame P M f sv m0 a0 m b :=
  ⟨(hr _ (by decide)).trans F.fp, hm ▸ F.old, hm ▸ F.link, fun p hp => hm ▸ F.saved p hp,
    fun r h1 h2 h3 => (hr r h1).trans (F.regs r h1 h2 h3), hm ▸ F.mem, F.live, F.slots, hm ▸ F.maps, hm ▸ F.kept,
    (SysSame.of hs).trans F.sys, F.thread⟩

theorem SlotFrame.wrote (hP : P.Ok) {b : A64.State} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.edge f a0.sp.toNat ≤ P.hi) (hl : P.lo + 16 ≤ a0.sp.toNat) (hv : ∀ p ∈ sv, P.lo + 16 + p.2 ≤ a0.sp.toNat)
    {to : BitVec 64} {k : Nat} {cs : Ir.Cells} (hd : m.reach to k true = none) (hk : cs.length ≤ k)
    (hw : Wrote P 0 to cs a.mem b.mem) (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r) (hs : b.sysregs = a.sysregs) :
    SlotFrame P M f sv rs m0 a0 (m.write to cs) b := by
  have hh := hP.hi
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hsub : ∀ k : Nat, k ≤ a0.sp.toNat → (a0.sp - BitVec.ofNat 64 k).toNat = a0.sp.toNat - k := fun k hk => down_toNat hk
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := hsub 8 (by omega)
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := hsub 16 (by omega)
  have hbp : A64.Reg.fp ∈ calleeSavedNoLr := by decide
  have S := F.slots.wrote hP hhi (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hd hk hw
  have far : ∀ x : BitVec 64, (∀ r ∈ m.live, r.has x 1 = false) → b.mem x = a.mem x := fun x hx =>
    hw.rest x (fun j hj => reach_far F.slots.ok hd hx j (by omega)) no_below
  refine ⟨⟨(hr _ hbp).trans F.shut.fp, ?_, ?_, ?_, ?_, S.shut, ?_, ?_, ?_, ?_, (SysSame.of hs).trans F.shut.sys,
    (write_thread cs m to).trans F.shut.thread⟩, S, F.under, F.clear⟩
  · rw [F.slots.word hP hhi hd hk hw (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.old
  · rw [F.slots.word hP hhi hd hk hw (by omega) (by omega) fun r hr => by have := F.under r hr; omega]; exact F.shut.link
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (16 + p.2) (by omega)
    rw [F.slots.word hP hhi hd hk hw (by omega) (by omega) fun r hr => by have := F.clear p hp r hr; omega]
    exact F.shut.saved p hp
  · intro r h1 h2 hn
    rw [hr r h1]
    exact F.shut.regs r h1 h2 hn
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

theorem SlotFrame.regs_only {b : A64.State} (F : SlotFrame P M f sv rs m0 a0 m a) (hm : b.mem = a.mem)
    (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r) (hs : b.sysregs = a.sysregs) : SlotFrame P M f sv rs m0 a0 m b :=
  ⟨F.shut.regs_only hm hr hs, by rw [hm]; exact F.slots, F.under, F.clear⟩

theorem InFrame.leave {b : A64.State} {v : Option Val} (F : InFrame P M f sv m0 a0 m a) (hm : b.mem = a.mem)
    (hpc : b.pc = readReg a0 A64.Reg.lr) (hsp : b.sp = a0.sp) (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a0 r)
    (hs : b.sysregs = a.sysregs)
    (hv : ∃ h, M.head? f = some h ∧ match h.ret, v with
      | none, none => True
      | some t, some v => match (P.abi f).out with
        | none => Held (fun r => some (readReg b r)) M.tab.types t v (P.abi f).ret
        | some r => M.tab.types.ok t v ∧ ImageAt b.mem (M.tab.types.store t v) (readReg a0 r)
      | _, _ => False) : Leave P M f m0 a0 v m b where
  pc := hpc
  sp := hsp
  regs := hr
  mem := hm ▸ F.mem
  live := F.live
  slots := F.slots
  maps := hm ▸ F.maps
  value := hv
  kept := hm ▸ F.kept
  sys := (SysSame.of hs).trans F.sys
  thread := F.thread

theorem SlotFrame.leave {b : A64.State} {v : Option Val} (F : SlotFrame P M f sv rs m0 a0 m a) (hm : b.mem = a.mem)
    (hpc : b.pc = readReg a0 A64.Reg.lr) (hsp : b.sp = a0.sp) (hr : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a0 r)
    (hs : b.sysregs = a.sysregs)
    (hv : ∃ h, M.head? f = some h ∧ match h.ret, v with
      | none, none => True
      | some t, some v => match (P.abi f).out with
        | none => Held (fun r => some (readReg b r)) M.tab.types t v (P.abi f).ret
        | some r => M.tab.types.ok t v ∧ ImageAt b.mem (M.tab.types.store t v) (readReg a0 r)
      | _, _ => False) : Leave P M f m0 a0 v (m.close rs) b :=
  F.shut.leave hm hpc hsp hr hs hv

structure SlotBack (P : Prog A64.Reg) (M : Module) (f g : FnId) (sv : List (A64.Reg × Nat)) (rs : List Region) (m0 : Mem)
    (a0 a : A64.State) (v : Option Val) (m : Mem) (b : A64.State) : Prop where
  pc : b.pc = a.pc + 4#64
  sp : b.sp = a.sp
  regs : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r
  frame : SlotFrame P M f sv rs m0 a0 m b
  words : ∀ x : BitVec 64, P.lo ≤ x.toNat → P.edge g a.sp.toNat ≤ x.toNat → x.toNat + 8 ≤ P.edge f a0.sp.toNat →
    (∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat) → X64.load64 b.mem x = X64.load64 a.mem x
  value : ∃ h, M.head? g = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => Held (fun r => some (readReg b r)) M.tab.types t v (P.abi g).ret
    | _, _ => False

theorem call_slots {as : List Val} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (hlo : P.lo ≤ a0.sp.toNat)
    (F : SlotFrame P M f sv rs m0 a0 m a) (S : Site P f g sv a0 a) (hu : ∀ r ∈ rs, P.edge g a.sp.toNat ≤ r.base.toNat)
    (hq : Places (P.abi g)) (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a) (hb : Block M m0 a0)
    (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst) :
    ∃ b, A64.step a = .next b ∧ Enter P M g as m b ∧ b.sp.toNat - P.lo < a0.sp.toNat - P.lo ∧
      a0.sp.toNat - P.lo ≤ b.sp.toNat - P.lo + P.size f ∧
      ∀ v m' b', Leave P M g m b v m' b' → SlotBack P M f g sv rs m0 a0 a v m' b' := by
  obtain ⟨w, imm, hd, htgt⟩ := S.code
  have hgg := hP.guard
  have hgl := hP.low
  have s1 := S.down
  have s2 := S.size
  have hge : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have hfe : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := down_toNat (k := 16) (by omega)
  have l16 := F.shut.mem.load_low F.shut.old (by omega)
  have hs := A64Leaf.code_step_eq_execInstr (a := a) F.shut.mem.code S.aligned S.inside hd
  obtain ⟨w1, w2⟩ := write_same (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  let b : A64.State := (a.writeGpr A64.Reg.lr .x (a.pc + 4#64)).setPc (a.pc + (imm.signExtend 64 <<< 2))
  have b1 : b.sp = a.sp := w1
  have b2 : b.mem = a.mem := w2
  have b3 : ∀ r, r ≠ A64.Reg.lr → readReg b r = readReg a r := fun r hr => reg_write hr
  have b4 : readReg b A64.Reg.lr = a.pc + 4#64 := reg_same (a := a) (by decide)
  have b5 : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r := fun r hr => b3 r (by rintro rfl; revert hr; decide)
  have Fb : SlotFrame P M f sv rs m0 a0 m b := F.regs_only b2 b5 (write_sys (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64))
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, place a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (readReg a r) = some (readReg b r)
      rw [b3 r]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      show X64.load64 a.mem (a.sp + _) = X64.load64 b.mem (b.sp + _)
      rw [b1, b2]
  refine ⟨b, hs, ?_, by rw [b1]; omega, by rw [b1]; omega, fun v m' b' L => ?_⟩
  · obtain ⟨h, b0, h1, h2, h3, h4, h6, h7⟩ := A.head
    refine ⟨⟨h, b0, h1, h2, h3, h4, h6, args_congr h7 hsent⟩, A.typed, htgt, by rw [b1]; exact S.align, by rw [b1]; exact S.near,
      by rw [b1]; omega, by rw [b1]; exact Fb.mem_at hP hhi (by omega) hu, fun hq1 => by rw [b4]; exact S.back hq1,
      ⟨fun r hr => (by rw [ho] at hr; cases hr), fun x hx => ?_⟩,
      Fb.shut.block hb hv⟩
    obtain ⟨r, hr, _⟩ := hx
    rw [ho] at hr
    cases hr
  · refine ⟨L.pc.trans b4, L.sp.trans b1, fun r hr => (L.regs r hr).trans (b5 r hr),
      Fb.call hP hhi L ho hlo (by rw [b1]; exact s1) (fun p hp => by rw [b1]; exact (S.saved p hp).1) fun p hp => (S.saved p hp).2,
      fun x h1 h2 h3 h4 => ?_, ?_⟩
    · rw [L.word_slots hP Fb.slots hhi ho h1 (by rw [b1]; exact h2) h3 h4, b2]
    · obtain ⟨h, h1, h2⟩ := L.value
      refine ⟨h, h1, ?_⟩
      rw [ho] at h2
      exact h2

theorem copy_leave {h : Ir.Head} {b b' : A64.State} {to src : BitVec 64} {k : Nat} (hP : P.Ok) (hh : M.head? g = some h)
    (hn : h.ret = none) (ht : P.edge g b.sp.toNat ≤ P.hi) (hm : MemOk P (P.edge g b.sp.toNat) m b.mem)
    (hs : m.reach src k false = none) (hd : m.reach to k true = none)
    (hc : Copied P (P.edge g b.sp.toNat) to src k b.mem b'.mem) (hpc : b'.pc = readReg b A64.Reg.lr)
    (hsp : b'.sp = b.sp) (hr : ∀ r ∈ calleeSavedNoLr, readReg b' r = readReg b r) (hs' : b'.sysregs = b.sysregs) :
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
  sys := SysSame.of hs'
  thread := write_thread _ m to

theorem turn_slots {W : World} {calls : FnId → List FnId} {R : Ir.State → A64.State → Prop} {s t : Ir.State}
    {args as : List Val} {a1 : A64.State} {d : Dest} {fr : Ir.Frame} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi)
    (hlo : P.lo ≤ a0.sp.toNat) (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [fr]) (hf : fr.fn = f)
    (hg : g ∈ calls f) (hm : Reach (contract P M) a1 a) (F : SlotFrame P M f sv rs m0 a0 t.mem a) (S : Site P f g sv a0 a)
    (hu : ∀ r ∈ rs, P.edge g a.sp.toNat ≤ r.base.toNat) (hq : Places (P.abi g)) (ho : (P.abi g).out = none)
    (A : Takes M (P.abi g) g as a) (hb : Block M m0 a0)
    (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst)
    (hR : ∀ v m' b, SlotBack P M f g sv rs m0 a0 a v m' b → R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b) :
    Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := call_slots hP hhi hlo F S hu hq ho A hb hv
  exact .call t g as d fr b hr hc hf hg (Moves.of_goes hm h1) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

end Slot

end Leaf.A
