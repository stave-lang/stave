import X64Leaf.SlotCheck
import X64Leaf.AggSound

set_option autoImplicit false

namespace X64Leaf.Slot

open A64Leaf (Code TrapEnv CheckConfig IrEndsInit IrForeverInit initLeafIrState closeFn Span)
open Leaf (spotsOk spots ArgsHeld)
open Leaf.SlotFn (slotFn slot_goal lead seat seats openHead Slotted shut start_of thin)
open Leaf.Seat (seatAll holesOf movedAll Room Placed placed holeOf)
open Leaf.Agg (tame_fn allTame plain flatArgs hidden)
open Agg (AggEntry AggExit AggReached SpotEntry abiOf)

def seatTop (L : Layout) : BitVec 64 := L.frameSpan.base + BitVec.ofNat 64 (16 + L.frame.locals)

def spotsOf (L : Layout) (ls : List Ir.Lay) (os : List Nat) : List Ir.Region := spots (seatTop L) ls os

def holedLayout (L : Layout) (ls : List Ir.Lay) (os : List Nat) : Layout :=
  { L with
    frameSpan := { L.frameSpan with holes := holesOf (16 + L.frame.locals) ls os }
    frame := { L.frame with holes := holesOf (16 + L.frame.locals) ls os } }

abbrev Core := Ir.Module → A64Leaf.FnHint → Except Refusal Unit

structure CoreOk (W : Ir.World) (M : Ir.Module) (c : Code) (h : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Prop where
  head : ∀ hd, M.head? f = some hd → flatArgs M.tab.types hd = true ∧ hidden M.tab.types 17 hd = false
  tame : allTame M f
  ends : ∀ {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State} {x : Ir.End}, L.frame = frameOfHint h → SpotEntry M f L c args m0 a0 →
    IrEndsInit W M (initLeafIrState M f args m0) x → AggReached M f L c tenv a0 x
  forever : ∀ {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}, L.frame = frameOfHint h → SpotEntry M f L c args m0 a0 →
    IrForeverInit W M (initLeafIrState M f args m0) → ForeverStop (leafStop c tenv (retAddr L a0)) a0

theorem plain_core {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {h : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (hk : Agg.checkPlain cfg M c h tenv f = .ok ()) : CoreOk W M c h tenv f := by
  obtain ⟨hd, _, h1, h2, _, h4, _⟩ := Agg.accepted_plain hk
  refine ⟨fun hd' e => ?_, tame_fn h4, fun hm hE hI => Agg.plain_sound hk hm hE hI, fun hm hE hI => Agg.plain_forever hk hm hE hI⟩
  cases h1.symm.trans e
  refine ⟨?_, Leaf.Agg.not_hidden h2⟩
  simp only [plain, Bool.and_eq_true] at h2
  exact h2.1

theorem abi_regs {M : Ir.Module} {f : Ir.FnId} {hd : Ir.Head} (hh : M.head? f = some hd) (hp : hidden M.tab.types 17 hd = false) :
    (abiOf M f).args = Leaf.Agg.argLocs M.tab.types argRegs hd.params ∧
      (abiOf M f).ret = Agg.retRegs.take (Leaf.Agg.retLen M.tab.types hd) := by
  unfold abiOf
  rw [hh]
  dsimp only
  rw [hp, ite_eq_right (by decide)]
  unfold Leaf.Agg.abiFrom
  rw [hh]
  exact ⟨rfl, rfl⟩

structure Accepted (core : Core) (M : Ir.Module) (hint : A64Leaf.FnHint) (f : Ir.FnId) (M1 : Ir.Module)
    (b : Ir.Block) (os : List Nat) : Prop where
  fn : slotFn M f = some (M1, b)
  clean : hint.frame.holes = []
  spots : spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true
  frame : (frameOfHint (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os)).ok = true
  check : core M1 (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os) = .ok ()

theorem accepted_slots {core : Core} {M : Ir.Module} {hint : A64Leaf.FnHint} {f : Ir.FnId} (h : slotsBy core M hint f = .ok ()) :
    ∃ M1 b os, Accepted core M hint f M1 b os := by
  unfold slotsBy at h
  split at h
  · cases h
  · rename_i M1 b hs
    split at h
    · cases h
    · rename_i os _
      split at h
      · rename_i hk
        simp only [Bool.and_eq_true] at hk
        exact ⟨M1, b, os, hs, List.isEmpty_iff.mp hk.1.1, hk.1.2, hk.2, h⟩
      · cases h

theorem slots_count {T : Ir.Types} {b : Ir.Block} : (Ir.slotLays T b).length = (lead b).length := by
  unfold Ir.slotLays lead
  rw [List.length_map]

structure SlotRoom (L : Layout) (m0 : Ir.Mem) : Prop where
  low : 0 < L.frameSpan.base.toNat
  bare : ∀ r ∈ m0.live, r.size = 0 → L.frameSpan.contains r.base 1 = false

structure Seated (L : Layout) (c : Code) (m0 : Ir.Mem) (ls : List Ir.Lay) (os : List Nat) : Prop where
  top : (seatTop L).toNat = L.frameSpan.base.toNat + (16 + L.frame.locals)
  layout : (holedLayout L ls os).Ok c
  put : Placed (seatTop L) L.frame.locals ls os m0 (spotsOf L ls os)
  bases : (holesOf (16 + L.frame.locals) ls os).map (fun h => L.at (L.frame.low + (h.1 : Int))) = (spotsOf L ls os).map (·.base)
  apart : DisjointMem (holedLayout L ls os) (m0.open (spotsOf L ls os))

theorem at_low {L : Layout} {c : Code} (hk : L.Ok c) (off : Nat) :
    L.at (L.frame.low + (off : Int)) = L.frameSpan.base + BitVec.ofNat 64 off := by
  have h1 := hk.base
  have h2 : L.entrySp = L.frameSpan.base + BitVec.ofNat 64 (24 + L.frame.locals) := by
    apply BitVec.eq_of_toNat_eq
    have := L.entrySp.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Layout.at Frame.low
  rw [h2, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofInt_natCast, BitVec.add_assoc,
    ← BitVec.add_assoc (BitVec.ofNat 64 (24 + L.frame.locals)), ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

theorem seated {L : Layout} {c : Code} {m0 : Ir.Mem} {os sv : List Nat} {ls : List Ir.Lay}
    (hm : L.frame.holes = []) (hk : L.Ok c) (hok : m0.Ok) (hd : DisjointMem L m0) (hb : SlotRoom L m0)
    (hs : spotsOk L.frame.locals sv ls os = true) (hf : (holedLayout L ls os).frame.ok = true) : Seated L c m0 ls os := by
  have g6 : L.frameSpan.holes = [] := hk.holes.trans hm
  have g1 := hk.size
  have g2 := hk.base
  have g3 := hk.align
  have g4 := hk.top
  unfold Frame.bytes at g1
  have ht : (seatTop L).toNat = L.frameSpan.base.toNat + (16 + L.frame.locals) := by
    unfold seatTop
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlow := hb.low
  have hsolid : ∀ s : Span, s.disjoint L.frameSpan = true → s.disjoint (holedLayout L ls os).frameSpan = true := by
    intro s h
    refine Span.solid_disjoint ?_
    rw [show (holedLayout L ls os).frameSpan.solid = L.frameSpan from by
      show (⟨L.frameSpan.base, L.frameSpan.size, []⟩ : Span) = L.frameSpan
      rw [← g6]]
    exact h
  have P := placed (Leaf.Seat.room_of (e := seatTop L) (room := L.frame.locals) g6 hok (fun r hr => (hd r hr).1) hb.bare (by omega)
    (by omega) (by omega)) (by omega) (by omega) hs
  refine ⟨ht, ⟨hk.code, hk.codeAlign, hk.codeFits, hk.frameFits, hk.guardFits, hsolid _ hk.codeFrame, hk.codeGuard, hk.frameGuard,
    hk.align, hf, hk.size, rfl, hk.base, hk.top⟩, P, ?_, fun r hr => ?_⟩
  · rw [show (fun h : Nat × Nat => L.at (L.frame.low + (h.1 : Int))) = fun h => L.frameSpan.base + BitVec.ofNat 64 h.1 from
      funext fun h => at_low hk h.1]
    exact Leaf.Seat.bases_of (Nat.le_add_left _ _) (by omega) hs
  · rcases P.live.mp hr with h1 | h1
    · obtain ⟨q, hq, h3, h4⟩ := Leaf.Seat.in_hole (Nat.le_add_left _ _) (by omega) hs h1
      obtain ⟨i1, i2, i3, _⟩ := P.inside r h1
      exact ⟨Leaf.Seat.hole_disjoint (q := q) hq h3 h4, Leaf.Seat.sub_disjoint hk.frameGuard (by omega) (by omega),
        fun _ => Leaf.Seat.flip_disjoint hk.codeFrame g6 (by omega) (by omega)⟩
    · obtain ⟨h2, h3, h4⟩ := hd r h1
      exact ⟨hsolid _ h2, h3, h4⟩

def SlotReached (M : Ir.Module) (f : Ir.FnId) (L L' : Layout) (c : Code) (tenv : TrapEnv) (a0 : X64.State) : Ir.End → Prop
  | .ret v m => ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ AggExit M f L c a0 v m a'
  | .trap kind site m => Sim.ReachTrap L' c tenv a0 a0 kind site m
  | .wrong _ => True

section Sound

variable {cfg : CheckConfig} {core : Core} {W : Ir.World} {M M1 : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State} {b : Ir.Block} {os : List Nat}

theorem open_entry (A : Accepted core M hint f M1 b os)
    (K : CoreOk W M1 c (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os) tenv f) (hm : L.frame = frameOfHint hint)
    (E : AggEntry M f L c args m0 a0) (G : Slotted W M M1 f b)
    (S : Seated L c m0 (Ir.slotLays M.tab.types b) os) :
    SpotEntry M1 f (holedLayout L (Ir.slotLays M.tab.types b) os) c
        (args ++ (spotsOf L (Ir.slotLays M.tab.types b) os).map fun r => .addr r.base)
        (m0.open (spotsOf L (Ir.slotLays M.tab.types b) os)) a0 ∧
      args.length = b.params.length := by
  obtain ⟨hd, b0, h1, h2, h3, h14⟩ := E.head
  cases G.old.symm.trans h2
  have hh1 : M1.head? f = some (openHead hd b) := by rw [G.head, h1]; rfl
  obtain ⟨i2, i4⟩ := K.head _ hh1
  rw [G.tab] at i2 i4
  simp only [flatArgs, openHead, List.all_eq_true] at i2
  have hflat : ∀ t ∈ hd.params, (Leaf.Agg.flatOf M.tab.types t).isSome = true := fun t ht => i2 t (List.mem_append.mpr (.inl ht))
  have habi := (abi_regs h1 (show hidden M.tab.types 17 hd = false from i4)).1
  rw [habi] at h14
  have hthin : ∀ t ∈ (seats b).map Prod.snd, thin M.tab.types t = true := by
    intro t ht
    simp only [seats, List.map_map, List.mem_map, Function.comp_apply] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have := G.seated i hi
    unfold Leaf.SlotFn.seatOk at this
    simp only [Bool.and_eq_true] at this
    exact this.2
  have hcount := Leaf.Seat.spots_count A.spots
  have hls : (Ir.slotLays M.tab.types b).length = (lead b).length := slots_count
  have hhl : (holesOf (16 + L.frame.locals) (Ir.slotLays M.tab.types b) os).length = (Ir.slotLays M.tab.types b).length :=
    Leaf.Seat.holes_length hcount
  have hsl : ((seats b).map Prod.snd).length = (lead b).length := by simp [seats]
  have ha := Leaf.Seat.thin_held (T := M.tab.types) (g := Agg.spotRead (holedLayout L (Ir.slotLays M.tab.types b) os) a0)
    (ps := (seats b).map Prod.snd) (ws := (spotsOf L (Ir.slotLays M.tab.types b) os).map (·.base))
    (tail := (holesOf (16 + L.frame.locals) (Ir.slotLays M.tab.types b) os).map fun h => .inr h.1) hthin
    (by rw [hsl, ← S.bases, List.length_map, hhl, hls])
    (by rw [List.map_map]; exact S.bases)
  have hargs := Leaf.Seat.held_more (g := a0.gprs) (g' := Agg.spotRead (holedLayout L (Ir.slotLays M.tab.types b) os) a0)
    (i := .inl) (fun _ => rfl) ha h14 hflat
  have E2 := E.mem
  refine ⟨⟨⟨openHead hd b, _, hh1, G.new, ?_, ?_⟩, S.layout, ⟨S.put.ok, S.apart, E2.code, S.put.text E2.text, E2.frame, ?_, E2.thread⟩,
    E.pc, E.sp, E.retOut, E.fs⟩, ?_⟩
  · show (b.params ++ seats b).map Prod.snd = hd.params ++ (seats b).map Prod.snd
    rw [List.map_append, h3]
  · rw [G.tab]
    show ArgsHeld _ _ (hd.params ++ (seats b).map Prod.snd) _ (Leaf.Agg.argLocs M.tab.types (Agg.spotSrcs
      (holesOf (16 + L.frame.locals) (Ir.slotLays M.tab.types b) os) (Leaf.Seat.wordsOf M.tab.types (hd.params ++ (seats b).map Prod.snd) -
        (holesOf (16 + L.frame.locals) (Ir.slotLays M.tab.types b) os).length)) (hd.params ++ (seats b).map Prod.snd))
    rw [Leaf.Seat.words_append, Leaf.Seat.words_thin hthin, hhl, hls, hsl, Nat.add_sub_cancel]
    rw [List.map_map] at hargs
    exact hargs
  · refine S.put.agree E2.agree fun x hx1 hx2 => ?_
    have h15 := S.top
    have h16 := E.layout.size
    unfold Frame.bytes at h16
    have h17 := E2.frame (x.toNat - L.frameSpan.base.toNat) (by omega)
    rw [show L.frameSpan.base + BitVec.ofNat 64 (x.toNat - L.frameSpan.base.toNat) = x from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := x.isLt
      omega] at h17
    exact h17
  · have := h14.1
    rw [← this, ← h3, List.length_map]

theorem slots_sound (hK : ∀ M1 b h, slotFn M f = some (M1, b) → core M1 h = .ok () → CoreOk W M1 c h tenv f)
    (hCheck : slotsBy core M hint f = .ok ()) (hm : L.frame = frameOfHint hint)
    (E : AggEntry M f L c args m0 a0) (B : SlotRoom L m0) :
    ∃ (b : Ir.Block) (os : List Nat) (rs : List Ir.Region),
      M.block? f 0 = some b ∧ rs = spotsOf L (Ir.slotLays M.tab.types b) os ∧
      spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true ∧
      (∀ ch : Ir.Choice, ch.slots = Leaf.seats (seatTop L) os →
        Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩) ∧
      (∀ x, IrEndsInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ x →
        SlotReached M f L (holedLayout L (Ir.slotLays M.tab.types b) os) c tenv a0 x) ∧
      (IrForeverInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ →
        ForeverStop (leafStop c tenv (retAddr L a0)) a0) := by
  obtain ⟨M1, b, os, A⟩ := accepted_slots hCheck
  have G := slot_goal W A.fn
  have K := hK _ _ _ A.fn A.check
  have hl : L.frame.locals = hint.frame.locals := by rw [hm]; rfl
  have hfm : (holedLayout L (Ir.slotLays M.tab.types b) os).frame =
      frameOfHint (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os) := by
    show ({ L.frame with holes := holesOf (16 + L.frame.locals) (Ir.slotLays M.tab.types b) os } : Frame) = _
    rw [hm]
    rfl
  obtain ⟨hd, b0, h1, h2, h3, h14⟩ := E.head
  have S := seated (by rw [hm]; exact A.clean) E.layout E.mem.ok E.mem.disjoint B (by rw [hl]; exact A.spots) (by rw [hfm]; exact A.frame)
  obtain ⟨E1, hlen⟩ := open_entry A K hm E G S
  have hcount := Leaf.Seat.spots_count A.spots
  have hrs : (spotsOf L (Ir.slotLays M.tab.types b) os).length = (lead b).length := by
    unfold spotsOf
    rw [Leaf.Seat.spots_length hcount, slots_count]
  refine ⟨b, os, _, G.old, rfl, A.spots, fun ch hc => start_of G.old hlen (by rw [hc]; exact S.put.place), fun x hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, rfl, hy⟩ := G.ends args _ _ x hlen hrs hx
    have R := K.ends hfm E1 hy
    cases y with
    | wrong w => trivial
    | trap k st m => exact R
    | ret v m =>
      obtain ⟨a', hs, hx'⟩ := R
      have hl2 := Leaf.Seat.live_kept K.tame G.new S.put.ok hy
      have hh1 : M1.head? f = some (openHead hd b) := by rw [G.head, h1]; rfl
      have g := hx'.mem
      refine ⟨a', hs, hx'.pc, hx'.sp, hx'.regs, ⟨Leaf.close_ok g.ok _, fun r hr => E.mem.disjoint r (Leaf.Seat.shut_live S.put hl2 hr),
        g.code, Leaf.Seat.shut_text S.put hl2 g.ok g.text, g.frame, Leaf.Seat.shut_agree g.agree, g.thread⟩, hx'.fs, hd, h1, ?_⟩
      obtain ⟨hd', g1, g11⟩ := hx'.value
      cases g1.symm.trans hh1
      have i4 := (K.head _ hh1).2
      have habi : (abiOf M1 f).ret = (abiOf M f).ret := by
        rw [(abi_regs hh1 i4).2]
        rw [G.tab] at i4 ⊢
        exact (abi_regs h1 (show hidden M.tab.types 17 hd = false from i4)).2.symm
      rw [habi, G.tab] at g11
      exact g11
  · exact K.forever (L := holedLayout L (Ir.slotLays M.tab.types b) os) hfm E1 (G.forever args _ _ hlen hrs hx)

theorem checkSlots_sound (hCheck : checkSlots cfg M c hint tenv f = .ok ()) (hm : L.frame = frameOfHint hint)
    (E : AggEntry M f L c args m0 a0) (B : SlotRoom L m0) :
    ∃ (b : Ir.Block) (os : List Nat) (rs : List Ir.Region),
      M.block? f 0 = some b ∧ rs = spotsOf L (Ir.slotLays M.tab.types b) os ∧
      spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true ∧
      (∀ ch : Ir.Choice, ch.slots = Leaf.seats (seatTop L) os →
        Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩) ∧
      (∀ x, IrEndsInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ x →
        SlotReached M f L (holedLayout L (Ir.slotLays M.tab.types b) os) c tenv a0 x) ∧
      (IrForeverInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ →
        ForeverStop (leafStop c tenv (retAddr L a0)) a0) :=
  slots_sound (core := fun M1 h => Agg.checkPlain cfg M1 c h tenv f) (fun _ _ _ _ h => plain_core h) hCheck hm E B

end Sound

end X64Leaf.Slot
