import Leaf.Slot
import Leaf.SlotFn
import Leaf.AggHeld
import Leaf.AggGrow

set_option autoImplicit false

namespace Leaf.Seat

open Ir (Mem Region Lay Module)
open A64Leaf (Holes LocHint Place Span isScalarTy ValRep CodeMatchesText regionSpan)
open X64Leaf (MemAgree)
open Leaf (Loc Held ArgsHeld)
open Leaf.Agg (lenOf flatOf shapeOf argLocs regRead Cfg Shape allOf)
open Leaf.SlotFn (lead seat seats thin seatOk)

def seatOf (at_ : Place → Option (Nat × Nat)) (locs : List LocHint) (v : Ir.Vid) (l : Lay) : Option Nat :=
  locs.findSome? fun lh =>
    if lh.val == v then
      match at_ lh.place with
      | some (o, n) => if n == l.size then some o else none
      | none => none
    else none

def seatAll (at_ : Place → Option (Nat × Nat)) (locs : List LocHint) : List Ir.Vid → List Lay → Option (List Nat)
  | v :: vs, l :: ls =>
    match seatOf at_ locs v l, seatAll at_ locs vs ls with
    | some o, some os => some (o :: os)
    | _, _ => none
  | _, _ => some []

def holeOf (top : Nat) (l : Lay) (o : Nat) : Nat × Nat := (top - o, l.size)

def holesOf (top : Nat) : List Lay → List Nat → Holes
  | l :: ls, o :: os => holeOf top l o :: holesOf top ls os
  | _, _ => []

def moved (at_ : Place → Option (Nat × Nat)) (top : Nat) (vs : List (Ir.Vid × Lay × Nat)) (lh : LocHint) : LocHint :=
  match vs.find? (·.1 == lh.val) with
  | some (_, l, o) => if at_ lh.place == some (o, l.size) then { lh with place := .slotAddr (top - o) } else lh
  | none => lh

def movedAll (at_ : Place → Option (Nat × Nat)) (top : Nat) (vs : List Ir.Vid) (ls : List Lay) (os : List Nat)
    (locs : List LocHint) : List LocHint := locs.map (moved at_ top (vs.zip (ls.zip os)))

theorem holes_length {top : Nat} : ∀ {ls : List Lay} {os : List Nat}, ls.length = os.length → (holesOf top ls os).length = ls.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (holes_length (Nat.succ.inj h))

theorem mem_holes {top : Nat} : ∀ {ls : List Lay} {os : List Nat} {h : Nat × Nat}, h ∈ holesOf top ls os →
    ∃ p ∈ ls.zip os, h = holeOf top p.1 p.2
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | l :: ls, o :: os, x, h => by
    unfold holesOf at h
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp h with h1 | h1
    · exact ⟨(l, o), List.mem_cons_self, h1⟩
    · obtain ⟨p, hp, h2⟩ := mem_holes h1
      exact ⟨p, List.mem_cons_of_mem _ hp, h2⟩

theorem spots_length {e : BitVec 64} : ∀ {ls : List Lay} {os : List Nat}, ls.length = os.length → (spots e ls os).length = ls.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (spots_length (Nat.succ.inj h))

theorem spots_count {room : Nat} {sv : List Nat} : ∀ {ls : List Lay} {os : List Nat}, spotsOk room sv ls os = true →
    ls.length = os.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => congrArg (· + 1) (spots_count (spots_cons h).2.2)

theorem spots_bases {e : BitVec 64} : ∀ {ls : List Lay} {os : List Nat}, ls.length = os.length →
    (spots e ls os).map (·.base) = Leaf.seats e os
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (_ :: ·) (spots_bases (Nat.succ.inj h))

theorem spot_hole {b : BitVec 64} {top o : Nat} (l : Lay) (h : o ≤ top) (h1 : b.toNat + top < 2 ^ 64) :
    b + BitVec.ofNat 64 top - BitVec.ofNat 64 o = b + BitVec.ofNat 64 (holeOf top l o).1 := by
  apply BitVec.eq_of_toNat_eq
  unfold holeOf
  dsimp only
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem holes_mem {top : Nat} : ∀ {ls : List Lay} {os : List Nat} {p : Lay × Nat}, p ∈ ls.zip os → holeOf top p.1 p.2 ∈ holesOf top ls os
  | [], _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | l :: ls, o :: os, p, h => by
    rw [List.zip_cons_cons] at h
    unfold holesOf
    rcases List.mem_cons.mp h with rfl | h1
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (holes_mem h1)

theorem bases_of {b : BitVec 64} {top room : Nat} (ht : room ≤ top) (h1 : b.toNat + top < 2 ^ 64) :
    ∀ {ls : List Lay} {os : List Nat} {sv : List Nat}, spotsOk room sv ls os = true →
    (holesOf top ls os).map (fun h => b + BitVec.ofNat 64 h.1) = (spots (b + BitVec.ofNat 64 top) ls os).map (·.base)
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | l :: ls, o :: os, sv, h => by
    obtain ⟨h2, _, h3⟩ := spots_cons h
    unfold holesOf spots
    rw [List.map_cons, List.map_cons, bases_of ht h1 h3]
    exact congrArg (· :: _) (spot_hole l (Nat.le_trans h2.room ht) h1).symm

theorem in_hole {b : BitVec 64} {top room : Nat} {sv : List Nat} {ls : List Lay} {os : List Nat} (ht : room ≤ top)
    (h1 : b.toNat + top < 2 ^ 64) (h : spotsOk room sv ls os = true) {r : Region} (hr : r ∈ spots (b + BitVec.ofNat 64 top) ls os) :
    ∃ q ∈ holesOf top ls os, b.toNat + q.1 = r.base.toNat ∧ q.2 = r.size := by
  obtain ⟨p, hp, rfl⟩ := mem_spots hr
  refine ⟨_, holes_mem hp, ?_, rfl⟩
  have h2 := (zip_in h p hp).room
  unfold spotAt
  dsimp only
  rw [spot_hole p.1 (Nat.le_trans h2 ht) h1, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold holeOf
  dsimp only
  omega

theorem holes_in {top room : Nat} {sv : List Nat} {ls : List Lay} {os : List Nat} (ht : room ≤ top) (h : spotsOk room sv ls os = true)
    {q : Nat × Nat} (hq : q ∈ holesOf top ls os) : top - room ≤ q.1 ∧ q.1 + q.2 ≤ top := by
  obtain ⟨p, hp, rfl⟩ := mem_holes hq
  have h1 := zip_in h p hp
  have h2 := h1.room
  have h3 := h1.size
  unfold holeOf
  dsimp only
  omega

theorem sub_disjoint {a b : Span} {r : Region} (h : a.disjoint b = true) (h1 : a.base.toNat ≤ r.base.toNat)
    (h2 : r.base.toNat + r.size ≤ a.base.toNat + a.size) : (regionSpan r).disjoint b = true := by
  unfold Span.disjoint at h ⊢
  unfold regionSpan
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  rcases h with ((h | h) | h) | h | h
  · omega
  · omega
  · omega
  · omega
  · refine .inr (.inr ?_)
    obtain ⟨p, hp, h3⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3 ⊢
    omega

theorem flip_disjoint {a b : Span} {r : Region} (h : a.disjoint b = true) (hb : b.holes = []) (h1 : b.base.toNat ≤ r.base.toNat)
    (h2 : r.base.toNat + r.size ≤ b.base.toNat + b.size) : (regionSpan r).disjoint a = true := by
  unfold Span.disjoint at h ⊢
  rw [hb] at h
  unfold regionSpan
  simp only [Holes.within, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  omega

theorem hole_disjoint {s : Span} {r : Region} {q : Nat × Nat} (hq : q ∈ s.holes) (h1 : s.base.toNat + q.1 = r.base.toNat)
    (h2 : q.2 = r.size) : (regionSpan r).disjoint s = true := by
  unfold Span.disjoint regionSpan
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine .inr (.inr (List.any_eq_true.mpr ⟨q, hq, ?_⟩))
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

structure Room (e : BitVec 64) (room : Nat) (m : Mem) : Prop where
  ok : m.Ok
  out : ∀ r ∈ m.live, r.base.toNat + r.size ≤ e.toNat - room ∨ e.toNat ≤ r.base.toNat
  start : ∀ r ∈ m.live, r.base.toNat < e.toNat - room ∨ e.toNat ≤ r.base.toNat

theorem room_of {s : Span} {m : Mem} {e : BitVec 64} {room : Nat} (hs : s.holes = []) (hok : m.Ok)
    (hd : ∀ r ∈ m.live, (regionSpan r).disjoint s = true) (hb : ∀ r ∈ m.live, r.size = 0 → s.contains r.base 1 = false)
    (h1 : s.base.toNat ≤ e.toNat - room) (h2 : e.toNat ≤ s.base.toNat + s.size) (h3 : 0 < s.size) : Room e room m := by
  have key : ∀ r ∈ m.live, (r.base.toNat + r.size ≤ s.base.toNat ∧ r.base.toNat < s.base.toNat) ∨
      s.base.toNat + s.size ≤ r.base.toNat := by
    intro r hr
    by_cases h0 : r.size = 0
    · have h4 := hb r hr h0
      have h5 := r.base.isLt
      unfold Span.contains at h4
      rw [hs] at h4
      simp only [Holes.apart, List.all_nil, Bool.and_true, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h4
      omega
    · have h4 := hd r hr
      unfold Span.disjoint regionSpan at h4
      rw [hs] at h4
      simp only [Holes.within, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
      omega
  exact ⟨hok, fun r hr => by have := key r hr; omega, fun r hr => by have := key r hr; omega⟩

structure Placed (e : BitVec 64) (room : Nat) (ls : List Lay) (os : List Nat) (m0 : Mem) (rs : List Region) : Prop where
  all : rs = spots e ls os
  place : Ir.place ls (Leaf.seats e os) m0.live = some rs
  ok : (m0.open rs).Ok
  apart : ∀ r ∈ rs, ∀ q ∈ m0.live, r.apart q = true
  bare : ∀ r ∈ rs, ∀ x : BitVec 64, r.has x 1 = true → m0.byte x = none
  inside : ∀ r ∈ rs, e.toNat - room ≤ r.base.toNat ∧ r.base.toNat < e.toNat ∧ r.base.toNat + r.size ≤ e.toNat ∧ r.kind = .slot

theorem placed {e : BitVec 64} {room : Nat} {sv : List Nat} {ls : List Lay} {os : List Nat} {m0 : Mem} (R : Room e room m0)
    (h16 : e.toNat % 16 = 0) (hr : room < e.toNat) (h : spotsOk room sv ls os = true) : Placed e room ls os m0 (spots e ls os) := by
  have hin : ∀ r ∈ spots e ls os, e.toNat - room ≤ r.base.toNat ∧ r.base.toNat < e.toNat ∧ r.base.toNat + r.size ≤ e.toNat ∧
      r.kind = .slot := by
    intro r hr'
    obtain ⟨p, hp, rfl⟩ := mem_spots hr'
    have h1 := zip_in h p hp
    have h2 := h1.pos
    have h3 := h1.size
    have h4 := h1.room
    have h5 := spot_toNat (e := e) (o := p.2) (by omega)
    unfold spotAt
    dsimp only
    exact ⟨by omega, by omega, by omega, rfl⟩
  have hap : ∀ r ∈ spots e ls os, ∀ q ∈ m0.live, r.apart q = true := fun r hr' q hq => by
    obtain ⟨h1, h2, h3, _⟩ := hin r hr'
    have h4 := R.out q hq
    have h5 := R.start q hq
    refine apart_iff.mpr ⟨fun h6 => ?_, by omega⟩
    rw [h6] at h1 h2
    omega
  have hfree : ∀ r ∈ spots e ls os, ∀ x : BitVec 64, r.has x 1 = true → m0.byte x = none := by
    intro r hr' x hx
    cases hb : m0.byte x with
    | none => rfl
    | some b =>
      obtain ⟨q, hq, h1⟩ := R.ok.tidy x b hb
      exact (apart_touch (hap r hr' q hq) (.inl hx) h1).elim
  refine ⟨rfl, place_spots h16 hr ls os m0.live h hap,
    ⟨List.pairwise_append.mpr ⟨spots_apart hr ls os h, R.ok.apart, hap⟩, fun r hr' => ?_, fun x b hb => ?_⟩, hap, hfree, hin⟩
  · rcases List.mem_append.mp hr' with h1 | h1
    · have h2 := hin r h1
      have h6 := e.isLt
      omega
    · exact R.ok.fits r h1
  · obtain ⟨r, hr', h1⟩ := R.ok.tidy x b hb
    exact ⟨r, List.mem_append.mpr (.inr hr'), h1⟩

section Mem

variable {e : BitVec 64} {room : Nat} {ls : List Lay} {os : List Nat} {m0 : Mem} {rs : List Region}

theorem Placed.live (P : Placed e room ls os m0 rs) {r : Region} : r ∈ (m0.open rs).live ↔ r ∈ rs ∨ r ∈ m0.live := List.mem_append

theorem Placed.agree (P : Placed e room ls os m0 rs) {g : X64.MemFn} (h : MemAgree m0 g)
    (hm : ∀ x : BitVec 64, e.toNat - room ≤ x.toNat → x.toNat < e.toNat → ∃ b : BitVec 8, g x = some b) :
    MemAgree (m0.open rs) g := by
  intro r hr i hi
  have h1 := has_byte P.ok hr hi
  rcases P.live.mp hr with h2 | h2
  · obtain ⟨h3, h4, h5, _⟩ := P.inside r h2
    have h6 := has_one.mp h1
    refine ⟨hm _ (by omega) (by omega), fun b hb => ?_⟩
    have h7 := P.bare r h2 _ h1
    rw [show m0.byte (r.base + BitVec.ofNat 64 i) = some b from hb] at h7
    cases h7
  · exact h r h2 i hi

theorem Placed.text (P : Placed e room ls os m0 rs) {c : A64Leaf.Code} (h : CodeMatchesText c m0) : CodeMatchesText c (m0.open rs) := by
  intro r hr hk i hi x hx
  rcases P.live.mp hr with h2 | h2
  · rw [(P.inside r h2).2.2.2] at hk
    cases hk
  · exact h r h2 hk i hi hx

theorem shut_live (P : Placed e room ls os m0 rs) {m : Mem} (hl : m.live = (m0.open rs).live) {r : Region}
    (h : r ∈ (m.close rs).live) : r ∈ m0.live := by
  obtain ⟨h1, h2⟩ := close_live.mp h
  rw [hl] at h1
  exact (P.live.mp h1).resolve_left h2

theorem shut_agree {m : Mem} {g : X64.MemFn} (h : MemAgree m g) : MemAgree (m.close rs) g := by
  intro r hr i hi
  obtain ⟨h1, h2⟩ := h r (close_live.mp hr).1 i hi
  exact ⟨h1, fun b hb => h2 b (close_some hb).1⟩

theorem shut_text (P : Placed e room ls os m0 rs) {m : Mem} (hl : m.live = (m0.open rs).live) (hok : m.Ok) {c : A64Leaf.Code}
    (h : CodeMatchesText c m) : CodeMatchesText c (m.close rs) := by
  intro r hr hk i hi x hx
  have h1 := (close_live.mp hr).1
  have h2 := shut_live P hl hr
  rw [close_same fun q hq => ?_]
  · exact h r h1 hk i hi hx
  · cases h3 : q.has x 1 with
    | false => rfl
    | true => exact (apart_touch (P.apart q hq r h2) (.inl h3) (has_byte hok h1 hi)).elim

end Mem

theorem live_kept {W : Ir.World} {M : Module} {f : Ir.FnId} {b : Ir.Block} {args : List Ir.Val} {m n : Mem} {v : Option Ir.Val}
    (ht : Leaf.Agg.allTame M f) (hb : M.block? f 0 = some b) (hm : m.Ok)
    (h : A64Leaf.IrEndsInit W M (A64Leaf.initLeafIrState M f args m) (.ret v n)) : n.live = m.live := by
  rw [Leaf.Agg.init_one hb] at h
  obtain ⟨x, _, _, _, hs⟩ := Leaf.Agg.grow_ends ht
    (.mk (Leaf.Agg.Over.side (n0 := m) (m0 := m) ⟨fun _ h _ => h, fun _ _ => rfl, rfl⟩ hm)) h nofun
  exact hs.live

def wordsOf (T : Ir.Types) (ts : List Ir.Ty) : Nat := (ts.map fun t => lenOf T t).sum

theorem words_append (T : Ir.Types) (ts us : List Ir.Ty) : wordsOf T (ts ++ us) = wordsOf T ts + wordsOf T us := by
  unfold wordsOf
  rw [List.map_append, List.sum_append]

theorem words_cons (T : Ir.Types) (t : Ir.Ty) (ts : List Ir.Ty) : wordsOf T (t :: ts) = lenOf T t + wordsOf T ts := by
  unfold wordsOf
  rw [List.map_cons, List.sum_cons]

theorem thin_scalar {T : Ir.Types} {t : Ir.Ty} (h : thin T t = true) : isScalarTy T t = true := by
  unfold thin at h
  unfold isScalarTy
  split at h <;> simp_all

theorem thin_flat {T : Ir.Types} {t : Ir.Ty} (h : thin T t = true) : flatOf T t = some 1 := by
  unfold flatOf shapeOf
  rw [thin_scalar h]
  rfl

theorem thin_rep {T : Ir.Types} {t : Ir.Ty} (h : thin T t = true) (a : BitVec 64) : ValRep T t (.addr a) a := by
  unfold thin at h
  unfold ValRep
  split at h <;> simp_all

theorem thin_len {T : Ir.Types} {t : Ir.Ty} (h : thin T t = true) : lenOf T t = 1 := by
  unfold lenOf
  rw [thin_flat h]
  rfl

theorem words_thin {T : Ir.Types} : ∀ {ps : List Ir.Ty}, (∀ t ∈ ps, thin T t = true) → wordsOf T ps = ps.length
  | [], _ => rfl
  | t :: ps, h => by
    rw [words_cons, thin_len (h t List.mem_cons_self), words_thin fun t ht => h t (List.mem_cons_of_mem _ ht)]
    exact Nat.add_comm _ _

theorem flat_len {T : Ir.Types} (C : Cfg) : ∀ {ts : List Ir.Ty} {ss : List Shape}, allOf (shapeOf T 6) ts = some ss →
    (∀ t ∈ ts, (flatOf T t).isSome = true) → (ss.flatMap (·.types C)).length = wordsOf T ts
  | [], ss, h, _ => by cases h; rfl
  | t :: ts, ss, h, hf => by
    simp only [allOf] at h
    split at h
    · rename_i s ss' h1 h2
      cases h
      rw [List.flatMap_cons, List.length_append, words_cons, flat_len C h2 fun t ht => hf t (List.mem_cons_of_mem _ ht)]
      rcases Leaf.Agg.flat_cases (hf t List.mem_cons_self) with ⟨f1, f2, _⟩ | ⟨f1, f2⟩ <;>
        (cases h1.symm.trans f2; unfold lenOf; rw [f1]; rfl)
    · cases h

theorem held_len {Reg : Type} {T : Ir.Types} {g : Reg → BitVec 64} {t : Ir.Ty} {v : Ir.Val} {rs : List Reg}
    (hf : (flatOf T t).isSome = true) (h : Held (regRead g) T t v (rs.map .reg)) : rs.length = lenOf T t := by
  obtain ⟨xs, hx1, hx2⟩ := h
  rw [Leaf.Agg.read_regs] at hx1
  cases hx1
  rcases Leaf.Agg.flat_cases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2⟩
  · unfold Words at hx2
    rw [ite_eq_left f3] at hx2
    obtain ⟨w, hw, _⟩ := hx2
    have := congrArg List.length hw
    rw [List.length_map] at this
    unfold lenOf
    rw [f1, this]
    rfl
  · obtain ⟨s, u, hk, hw, hz⟩ := Leaf.Agg.shape_fat f2
    obtain ⟨a, n, _, hw⟩ := Leaf.Agg.fat_words hk hw hz hx2
    have := congrArg List.length hw
    rw [List.length_map] at this
    unfold lenOf
    rw [f1, this]
    rfl

theorem held_move {R S : Type} {T : Ir.Types} {g : R → BitVec 64} {g' : S → BitVec 64} {i : R → S} (hi : ∀ r, g' (i r) = g r)
    {t : Ir.Ty} {v : Ir.Val} {rs : List R} (h : Held (regRead g) T t v (rs.map .reg)) :
    Held (regRead g') T t v ((rs.map i).map .reg) := by
  obtain ⟨xs, hx1, hx2⟩ := h
  rw [Leaf.Agg.read_regs] at hx1
  cases hx1
  refine ⟨_, Leaf.Agg.read_regs _ _, ?_⟩
  rw [List.map_map, show g' ∘ i = g from funext hi]
  exact hx2

theorem held_more {R S : Type} {T : Ir.Types} {g : R → BitVec 64} {g' : S → BitVec 64} {i : R → S} (hi : ∀ r, g' (i r) = g r)
    {ps : List Ir.Ty} {as : List Ir.Val} {tail : List S} (ht : ArgsHeld (regRead g') T ps as (argLocs T tail ps)) :
    ∀ {ts : List Ir.Ty} {vs : List Ir.Val} {rs : List R}, ArgsHeld (regRead g) T ts vs (argLocs T rs ts) →
      (∀ t ∈ ts, (flatOf T t).isSome = true) →
      ArgsHeld (regRead g') T (ts ++ ps) (vs ++ as) (argLocs T ((rs.take (wordsOf T ts)).map i ++ tail) (ts ++ ps))
  | [], [], rs, _, _ => by
    show ArgsHeld _ T ps as (argLocs T ((rs.take 0).map i ++ tail) ps)
    rw [List.take_zero]
    exact ht
  | [], _ :: _, _, h, _ => by cases h.1
  | _ :: _, [], _, h, _ => by cases h.1
  | t :: ts, v :: vs, rs, H, hf => by
    have h0 : Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg) := H.2.2 0 t v _ rfl rfl rfl
    have Hr : ArgsHeld (regRead g) T ts vs (argLocs T (rs.drop (lenOf T t)) ts) :=
      ⟨Nat.succ.inj H.1, Nat.succ.inj H.2.1, fun k t v p a b c => H.2.2 (k + 1) t v p a b c⟩
    have ih := held_more hi ht Hr fun t ht => hf t (List.mem_cons_of_mem _ ht)
    have hn := held_len (hf t List.mem_cons_self) h0
    have hle : lenOf T t ≤ rs.length := by rw [List.length_take] at hn; omega
    have e1 : ((rs.take (wordsOf T (t :: ts))).map i ++ tail).take (lenOf T t) = (rs.take (lenOf T t)).map i := by
      rw [List.take_append_of_le_length (by rw [List.length_map, List.length_take, words_cons]; omega), ← List.map_take,
        List.take_take, words_cons, Nat.min_eq_left (Nat.le_add_right _ _)]
    have e2 : ((rs.take (wordsOf T (t :: ts))).map i ++ tail).drop (lenOf T t) =
        ((rs.drop (lenOf T t)).take (wordsOf T ts)).map i ++ tail := by
      rw [List.drop_append_of_le_length (by rw [List.length_map, List.length_take, words_cons]; omega), ← List.map_drop,
        List.drop_take, words_cons, Nat.add_sub_cancel_left]
    refine ⟨congrArg (· + 1) ih.1, ?_, fun k t' v' p a b c => ?_⟩
    · show (ts ++ ps).length + 1 = (argLocs T _ (ts ++ ps)).length + 1
      rw [e2]
      exact congrArg (· + 1) ih.2.1
    · cases k with
      | zero =>
        cases a; cases b
        have c : some (((((rs.take (wordsOf T (t :: ts))).map i ++ tail).take (lenOf T t))).map Loc.reg) = some p := c
        rw [e1] at c
        cases c
        exact held_move hi h0
      | succ k =>
        have c : (argLocs T (((rs.take (wordsOf T (t :: ts))).map i ++ tail).drop (lenOf T t)) (ts ++ ps))[k]? = some p := c
        rw [e2] at c
        exact ih.2.2 k t' v' p a b c

theorem thin_held {S : Type} {T : Ir.Types} {g : S → BitVec 64} : ∀ {ps : List Ir.Ty} {ws : List (BitVec 64)} {tail : List S},
    (∀ t ∈ ps, thin T t = true) → ps.length = ws.length → tail.map g = ws →
    ArgsHeld (regRead g) T ps (ws.map .addr) (argLocs T tail ps)
  | [], [], _, _, _, _ => ⟨rfl, rfl, fun k t v p h => by cases h⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | _ :: _, _ :: _, [], _, _, h => by cases h
  | t :: ps, w :: ws, s :: tail, ht, hl, hm => by
    obtain ⟨h1, h2⟩ := List.cons.inj hm
    have ih := thin_held (g := g) (fun t h => ht t (List.mem_cons_of_mem _ h)) (Nat.succ.inj hl) h2
    have hf := thin_len (ht t List.mem_cons_self)
    have e : argLocs T (s :: tail) (t :: ps) = [Loc.reg s] :: argLocs T tail ps := by
      show (List.take (lenOf T t) (s :: tail)).map Loc.reg :: argLocs T (List.drop (lenOf T t) (s :: tail)) ps = _
      rw [hf]
      rfl
    rw [e]
    refine ⟨congrArg (· + 1) ih.1, congrArg (· + 1) ih.2.1, fun k t' v' p a b c => ?_⟩
    cases k with
    | zero =>
      cases a; cases b; cases c
      refine (held_scalar (thin_scalar (ht t List.mem_cons_self))).mpr ⟨w, by rw [← h1]; rfl, thin_rep (ht t List.mem_cons_self) w⟩
    | succ k => exact ih.2.2 k t' v' p a b c

end Leaf.Seat
