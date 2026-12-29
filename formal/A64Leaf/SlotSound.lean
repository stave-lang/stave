import A64Leaf.SlotCheck
import A64Leaf.AggSound

set_option autoImplicit false

namespace A64Leaf.Slot

open Leaf (spotsOk spots ArgsHeld)
open Leaf.SlotFn (slotFn slot_goal lead seat seats openHead Slotted shut start_of thin)
open Leaf.Seat (seatAll holesOf movedAll Room Placed placed holeOf)
open Leaf.Agg (tame_fn allTame plain flatArgs hidden)
open Agg (AggEntry AggExit AggReached SpotEntry abiOf)

def seatTop (L : Layout) : BitVec 64 := L.savedFpAddr

def spotsOf (L : Layout) (ls : List Ir.Lay) (os : List Nat) : List Ir.Region := spots (seatTop L) ls os

def holedLayout (L : Layout) (ls : List Ir.Lay) (os : List Nat) : Layout :=
  { L with
    frameSpan := { L.frameSpan with holes := holesOf L.frameMode.locals ls os }
    frameMode := .leafFrame L.frameMode.locals (holesOf L.frameMode.locals ls os) }

abbrev Core := Ir.Module → FnHint → Except Refusal Unit

structure CoreOk (W : Ir.World) (M : Ir.Module) (c : Code) (h : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Prop where
  head : ∀ hd, M.head? f = some hd → flatArgs M.tab.types hd = true ∧ hidden M.tab.types 1 hd = false
  tame : allTame M f
  ends : ∀ {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} {x : Ir.End}, L.frameMode = h.frameMode → SpotEntry M f L c args m0 a0 →
    IrEndsInit W M (initLeafIrState M f args m0) x → AggReached M f L c tenv a0 x
  forever : ∀ {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}, L.frameMode = h.frameMode → SpotEntry M f L c args m0 a0 →
    IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0

theorem plain_core {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {h : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (hk : Agg.checkPlain cfg M c h tenv f = .ok ()) : CoreOk W M c h tenv f := by
  obtain ⟨hd, _, h1, h2, _, h4, _⟩ := Agg.accepted_plain hk
  refine ⟨fun hd' e => ?_, tame_fn h4, fun hm hE hI => Agg.plain_sound hk hm hE hI, fun hm hE hI => Agg.plain_forever hk hm hE hI⟩
  cases h1.symm.trans e
  refine ⟨?_, Leaf.Agg.not_hidden h2⟩
  simp only [plain, Bool.and_eq_true] at h2
  exact h2.1

theorem abi_regs {M : Ir.Module} {f : Ir.FnId} {hd : Ir.Head} (hh : M.head? f = some hd) (hp : hidden M.tab.types 1 hd = false) :
    (abiOf M f).args = Leaf.Agg.argLocs M.tab.types Agg.argRegs hd.params ∧
      (abiOf M f).ret = Agg.retRegs.take (Leaf.Agg.retLen M.tab.types hd) := by
  unfold abiOf
  rw [hh]
  dsimp only
  rw [hp, ite_eq_right (by decide)]
  unfold Leaf.Agg.abiFrom
  rw [hh]
  exact ⟨rfl, rfl⟩

structure Accepted (core : Core) (M : Ir.Module) (hint : FnHint) (f : Ir.FnId) (M1 : Ir.Module)
    (b : Ir.Block) (os : List Nat) : Prop where
  fn : slotFn M f = some (M1, b)
  framed : hint.frameless = false
  clean : hint.frame.holes = []
  spots : spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true
  check : core M1 (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os) = .ok ()

theorem accepted_slots {core : Core} {M : Ir.Module} {hint : FnHint} {f : Ir.FnId} (h : slotsBy core M hint f = .ok ()) :
    ∃ M1 b os, Accepted core M hint f M1 b os := by
  unfold slotsBy at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i M1 b hs
      split at h
      · cases h
      · rename_i os _
        split at h
        · rename_i hk
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
          exact ⟨M1, b, os, hs, hk.1.1, List.isEmpty_iff.mp hk.1.2, hk.2, h⟩
        · cases h

theorem slots_count {T : Ir.Types} {b : Ir.Block} : (Ir.slotLays T b).length = (lead b).length := by
  unfold Ir.slotLays lead
  rw [List.length_map]

structure SlotRoom (L : Layout) (m0 : Ir.Mem) : Prop where
  low : 0 < L.frameSpan.base.toNat
  bare : ∀ r ∈ m0.live, r.size = 0 → L.frameSpan.contains r.base 1 = false

structure Seated (L : Layout) (c : Code) (m0 : Ir.Mem) (ls : List Ir.Lay) (os : List Nat) (locals : Nat) : Prop where
  size : L.frameSpan.size = 16 + locals
  top : (seatTop L).toNat = L.frameSpan.base.toNat + locals
  layout : (holedLayout L ls os).Ok c
  put : Placed (seatTop L) locals ls os m0 (spotsOf L ls os)
  bases : (holesOf locals ls os).map (fun h => L.frameSpan.base + BitVec.ofNat 64 h.1) = (spotsOf L ls os).map (·.base)
  apart : DisjointMem (holedLayout L ls os) (m0.open (spotsOf L ls os))

theorem seated {L : Layout} {c : Code} {m0 : Ir.Mem} {os sv : List Nat} {ls : List Ir.Lay} {locals : Nat}
    (hm : L.frameMode = .leafFrame locals []) (hk : L.Ok c) (hok : m0.Ok) (hd : DisjointMem L m0) (hb : SlotRoom L m0)
    (hs : spotsOk locals sv ls os = true) : Seated L c m0 ls os locals := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := layoutOk_leaf_props hk hm
  have g6 : L.frameSpan.holes = [] := by
    have := (layoutOk_holes hk (by rw [hm]; nofun)).1
    rw [hm] at this
    exact this
  have hsp := L.entrySp.isLt
  have h16 := layoutOk_sp_align16 hk
  have hl : L.frameMode.locals = locals := by rw [hm]; rfl
  have htop : seatTop L = L.frameSpan.base + BitVec.ofNat 64 locals := by
    unfold seatTop Layout.savedFpAddr
    rw [hl]
  have ht : (seatTop L).toNat = L.frameSpan.base.toNat + locals := by
    rw [htop, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlow := hb.low
  have hsolid : ∀ s : Span, s.disjoint L.frameSpan = true → s.disjoint (holedLayout L ls os).frameSpan = true := by
    intro s h
    refine Span.solid_disjoint ?_
    rw [show (holedLayout L ls os).frameSpan.solid = L.frameSpan from by
      show (⟨L.frameSpan.base, L.frameSpan.size, []⟩ : Span) = L.frameSpan
      rw [← g6]]
    exact h
  have P := placed (Leaf.Seat.room_of (e := seatTop L) (room := locals) g6 hok (fun r hr => (hd.apart r hr).1) hb.bare (by omega) (by omega) (by omega))
    (by omega) (by omega) hs
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, _⟩ := hk
  refine ⟨g3, ht, ⟨k1, k2, k3, k4, k5, hsolid _ k6, k7, k8, k9, k10, ?_⟩, P, ?_, ⟨hd.thread, fun r hr => ?_⟩⟩
  · show L.frameMode.locals % 16 = 0 ∧ L.frameMode.locals ≤ 2 ^ 30 ∧ L.frameSpan.size = 16 + L.frameMode.locals ∧
      L.frameSpan.base.toNat + 16 + L.frameMode.locals = L.entrySp.toNat ∧ 16 + L.frameMode.locals ≤ L.entrySp.toNat ∧
      holesOf L.frameMode.locals ls os = holesOf L.frameMode.locals ls os ∧
      ∀ h ∈ holesOf L.frameMode.locals ls os, h.1 + h.2 ≤ L.frameMode.locals
    rw [hl]
    exact ⟨g1, g2, g3, g4, g5, rfl, fun h hh => (Leaf.Seat.holes_in (Nat.le_refl _) hs hh).2⟩
  · unfold spotsOf
    rw [htop]
    exact Leaf.Seat.bases_of (Nat.le_refl _) (by omega) hs
  · rcases P.live.mp hr with h1 | h1
    · have h2 : r ∈ spots (L.frameSpan.base + BitVec.ofNat 64 locals) ls os := htop ▸ h1
      obtain ⟨q, hq, h3, h4⟩ := Leaf.Seat.in_hole (Nat.le_refl _) (by omega) hs h2
      obtain ⟨i1, i2, i3, _⟩ := P.inside r h1
      refine ⟨Leaf.Seat.hole_disjoint (q := q) ?_ h3 h4, Leaf.Seat.sub_disjoint k8 (by omega) (by omega),
        fun _ => Leaf.Seat.flip_disjoint k6 g6 (by omega) (by omega)⟩
      show q ∈ holesOf L.frameMode.locals ls os
      rw [hl]
      exact hq
    · obtain ⟨h2, h3, h4⟩ := hd.apart r h1
      exact ⟨hsolid _ h2, h3, h4⟩

def SlotReached (M : Ir.Module) (f : Ir.FnId) (L L' : Layout) (c : Code) (tenv : TrapEnv) (a0 : A64.State) : Ir.End → Prop
  | .ret v m => ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ AggExit M f L c a0 v m a'
  | .trap kind site m => ∃ (k : Nat) (t : A64Term),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t ∧ TrapRel tenv L' c a0 kind site m t
  | .wrong _ => True

section Sound

variable {cfg : CheckConfig} {core : Core} {W : Ir.World} {M M1 : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} {b : Ir.Block} {os : List Nat}

theorem frame_plain (hm : L.frameMode = hint.frameMode) (h1 : hint.frameless = false) (h2 : hint.frame.holes = []) :
    L.frameMode = .leafFrame hint.frame.locals [] := by
  rw [hm]
  unfold FnHint.frameMode
  rw [h1, h2]
  rfl

theorem open_entry (A : Accepted core M hint f M1 b os)
    (K : CoreOk W M1 c (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os) tenv f) (hm : L.frameMode = hint.frameMode)
    (E : AggEntry M f L c args m0 a0) (B : SlotRoom L m0) (G : Slotted W M M1 f b)
    (S : Seated L c m0 (Ir.slotLays M.tab.types b) os hint.frame.locals) :
    SpotEntry M1 f (holedLayout L (Ir.slotLays M.tab.types b) os) c
        (args ++ (spotsOf L (Ir.slotLays M.tab.types b) os).map fun r => .addr r.base)
        (m0.open (spotsOf L (Ir.slotLays M.tab.types b) os)) a0 ∧
      args.length = b.params.length := by
  have hfp := frame_plain hm A.framed A.clean
  have hl : L.frameMode.locals = hint.frame.locals := by rw [hfp]; rfl
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := E
  cases G.old.symm.trans h2
  have hh1 : M1.head? f = some (openHead hd b) := by rw [G.head, h1]; rfl
  obtain ⟨i2, i4⟩ := K.head _ hh1
  rw [G.tab] at i2 i4
  simp only [flatArgs, openHead, List.all_eq_true] at i2
  have hflat : ∀ t ∈ hd.params, (Leaf.Agg.flatOf M.tab.types t).isSome = true := fun t ht => i2 t (List.mem_append.mpr (.inl ht))
  have habi := (abi_regs h1 (show hidden M.tab.types 1 hd = false from i4)).1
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
  have hhl : (holesOf hint.frame.locals (Ir.slotLays M.tab.types b) os).length = (Ir.slotLays M.tab.types b).length :=
    Leaf.Seat.holes_length hcount
  have hsl : ((seats b).map Prod.snd).length = (lead b).length := by simp [seats]
  have ha := Leaf.Seat.thin_held (T := M.tab.types) (g := Agg.spotRead (holedLayout L (Ir.slotLays M.tab.types b) os) a0)
    (ps := (seats b).map Prod.snd) (ws := (spotsOf L (Ir.slotLays M.tab.types b) os).map (·.base))
    (tail := (holesOf hint.frame.locals (Ir.slotLays M.tab.types b) os).map fun h => .inr h.1) hthin
    (by rw [hsl, ← S.bases, List.length_map, hhl, hls])
    (by rw [List.map_map]; exact S.bases)
  have hargs := Leaf.Seat.held_more (g := readReg a0) (g' := Agg.spotRead (holedLayout L (Ir.slotLays M.tab.types b) os) a0)
    (i := .inl) (fun _ => rfl) ha h14 hflat
  refine ⟨⟨openHead hd b, _, hh1, G.new, ?_, h4, S.put.ok, S.layout, S.apart, h8, S.put.text h9, ⟨⟨h10.mapped, h10.block⟩, by rw [G.tab]; exact h10.seat⟩, ?_, h12, h13, ?_⟩, ?_⟩
  · show (b.params ++ seats b).map Prod.snd = hd.params ++ (seats b).map Prod.snd
    rw [List.map_append, h3]
  · refine S.put.agree (g := a0.mem) h11 fun x hx1 hx2 => ?_
    have h15 := S.top
    have h16 := S.size
    have h17 := h10.mapped (x.toNat - L.frameSpan.base.toNat) (by omega)
    rw [show L.frameSpan.base + BitVec.ofNat 64 (x.toNat - L.frameSpan.base.toNat) = x from by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := x.isLt
      omega] at h17
    exact h17
  · rw [G.tab]
    show ArgsHeld _ _ (hd.params ++ (seats b).map Prod.snd) _ (Leaf.Agg.argLocs M.tab.types (Agg.spotSrcs
      (holesOf L.frameMode.locals (Ir.slotLays M.tab.types b) os) (Leaf.Seat.wordsOf M.tab.types (hd.params ++ (seats b).map Prod.snd) -
        (holesOf L.frameMode.locals (Ir.slotLays M.tab.types b) os).length)) (hd.params ++ (seats b).map Prod.snd))
    rw [hl, Leaf.Seat.words_append, Leaf.Seat.words_thin hthin, hhl, hls, hsl, Nat.add_sub_cancel]
    rw [List.map_map] at hargs
    exact hargs
  · have := h14.1
    rw [← this, ← h3, List.length_map]

theorem slots_sound (hK : ∀ M1 b h, slotFn M f = some (M1, b) → core M1 h = .ok () → CoreOk W M1 c h tenv f)
    (hCheck : slotsBy core M hint f = .ok ()) (hm : L.frameMode = hint.frameMode)
    (E : AggEntry M f L c args m0 a0) (B : SlotRoom L m0) :
    ∃ (b : Ir.Block) (os : List Nat) (rs : List Ir.Region),
      M.block? f 0 = some b ∧ rs = spotsOf L (Ir.slotLays M.tab.types b) os ∧
      spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true ∧
      (∀ ch : Ir.Choice, ch.slots = Leaf.seats (seatTop L) os →
        Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩) ∧
      (∀ x, IrEndsInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ x →
        SlotReached M f L (holedLayout L (Ir.slotLays M.tab.types b) os) c tenv a0 x) ∧
      (IrForeverInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ → RunsForever c tenv a0 a0) := by
  obtain ⟨M1, b, os, A⟩ := accepted_slots hCheck
  have G := slot_goal W A.fn
  have K := hK _ _ _ A.fn A.check
  have hfp := frame_plain hm A.framed A.clean
  have E0 := E
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := E0
  have S := seated hfp h6 h5 h7 B A.spots
  obtain ⟨E1, hlen⟩ := open_entry A K hm E B G S
  have hcount := Leaf.Seat.spots_count A.spots
  have hrs : (spotsOf L (Ir.slotLays M.tab.types b) os).length = (lead b).length := by
    unfold spotsOf
    rw [Leaf.Seat.spots_length hcount, slots_count]
  have hfm : (holedLayout L (Ir.slotLays M.tab.types b) os).frameMode =
      (holed hint ((lead b).map (seat · |>.1)) (Ir.slotLays M.tab.types b) os).frameMode := by
    unfold holedLayout holed FnHint.frameMode
    dsimp only
    rw [A.framed, hfp]
    rfl
  refine ⟨b, os, _, G.old, rfl, A.spots, fun ch hc => start_of G.old hlen (by rw [hc]; exact S.put.place), fun x hx => ?_, fun hx => ?_⟩
  · obtain ⟨y, rfl, hy⟩ := G.ends args _ _ x hlen hrs hx
    have R := K.ends hfm E1 hy
    cases y with
    | wrong w => trivial
    | trap k st m => exact R
    | ret v m =>
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := R
      have hl := Leaf.Seat.live_kept K.tame G.new S.put.ok hy
      have hh1 : M1.head? f = some (openHead hd b) := by rw [G.head, h1]; rfl
      cases g1.symm.trans hh1
      refine ⟨k, a', hs, hd, h1, g2, g3, g4, Leaf.close_ok g5 _, ⟨g6.thread, fun r hr => h7.apart r (Leaf.Seat.shut_live S.put hl hr)⟩,
        g7, Leaf.Seat.shut_text S.put hl g5 g8, ⟨g9.mapped, g9.block⟩, Leaf.Seat.shut_agree (g := a'.mem) g10, ?_⟩
      have i4 := (K.head _ hh1).2
      have habi : (abiOf M1 f).ret = (abiOf M f).ret := by
        rw [(abi_regs hh1 i4).2]
        rw [G.tab] at i4 ⊢
        exact (abi_regs h1 (show hidden M.tab.types 1 hd = false from i4)).2.symm
      rw [habi, G.tab] at g11
      exact g11
  · exact K.forever hfm E1 (G.forever args _ _ hlen hrs hx)

theorem checkSlots_sound (hCheck : checkSlots cfg M c hint tenv f = .ok ()) (hm : L.frameMode = hint.frameMode)
    (E : AggEntry M f L c args m0 a0) (B : SlotRoom L m0) :
    ∃ (b : Ir.Block) (os : List Nat) (rs : List Ir.Region),
      M.block? f 0 = some b ∧ rs = spotsOf L (Ir.slotLays M.tab.types b) os ∧
      spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true ∧
      (∀ ch : Ir.Choice, ch.slots = Leaf.seats (seatTop L) os →
        Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩) ∧
      (∀ x, IrEndsInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ x →
        SlotReached M f L (holedLayout L (Ir.slotLays M.tab.types b) os) c tenv a0 x) ∧
      (IrForeverInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ → RunsForever c tenv a0 a0) :=
  slots_sound (core := fun M1 h => Agg.checkPlain cfg M1 c h tenv f) (fun _ _ _ _ h => plain_core h) hCheck hm E B

end Sound

end A64Leaf.Slot
