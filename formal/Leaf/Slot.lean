import Leaf.Stack

set_option autoImplicit false

namespace Leaf

open Ir (Module Mem Region FnId Lay)
open A64Leaf (Code CodeMatchesText)
open X64Leaf (CodeLoaded MemAgree)

theorem has_one {r : Region} {x : BitVec 64} :
    r.has x 1 = true ↔ r.base.toNat ≤ x.toNat ∧ x.toNat + 1 ≤ r.base.toNat + r.size := by
  unfold Region.has
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem erase_range (b : Ir.Bytes) (lo x : Nat) : ∀ n : Nat,
    ((List.range n).foldl (fun b i => b.erase (lo + i)) b)[x]? = if lo ≤ x ∧ x < lo + n then none else b[x]?
  | 0 => by
    rw [ite_eq_right (by omega)]
    rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Ir.Bytes.getElem?_erase, erase_range b lo x n]
    by_cases h : lo + n = x
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h]
      by_cases h1 : lo ≤ x ∧ x < lo + n
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem close_bytes (x : BitVec 64) : ∀ (rs : List Region) (b : Ir.Bytes),
    (rs.foldl (fun b r => (List.range r.size).foldl (fun b i => b.erase (r.base.toNat + i)) b) b)[x.toNat]? =
      if rs.any (·.has x 1) = true then none else b[x.toNat]?
  | [], b => rfl
  | r :: rs, b => by
    rw [List.foldl_cons, close_bytes x rs, erase_range, List.any_cons]
    cases h : r.has x 1 with
    | true =>
      have h1 := has_one.mp h
      rw [Bool.true_or, ite_eq_left (rfl : true = true), ite_eq_left (by omega : r.base.toNat ≤ x.toNat ∧ _)]
      split <;> rfl
    | false =>
      have h1 : ¬ (r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size) := by
        intro h2
        rw [has_one.mpr (by omega)] at h
        cases h
      rw [Bool.false_or, ite_eq_right h1]

theorem close_byte (m : Mem) (rs : List Region) (x : BitVec 64) :
    (m.close rs).byte x = if rs.any (·.has x 1) = true then none else m.byte x := close_bytes x rs m.bytes

theorem close_some {m : Mem} {rs : List Region} {x : BitVec 64} {b : UInt8} (h : (m.close rs).byte x = some b) :
    m.byte x = some b ∧ ∀ r ∈ rs, r.has x 1 = false := by
  rw [close_byte] at h
  split at h
  · cases h
  · rename_i h1
    refine ⟨h, fun r hr => ?_⟩
    cases h2 : r.has x 1 with
    | false => rfl
    | true => exact absurd (List.any_eq_true.mpr ⟨r, hr, h2⟩) h1

theorem close_same {m : Mem} {rs : List Region} {x : BitVec 64} (h : ∀ r ∈ rs, r.has x 1 = false) :
    (m.close rs).byte x = m.byte x := by
  rw [close_byte, ite_eq_right]
  intro h1
  obtain ⟨r, hr, h2⟩ := List.any_eq_true.mp h1
  rw [h r hr] at h2
  cases h2

theorem close_live {m : Mem} {rs : List Region} {r : Region} : r ∈ (m.close rs).live ↔ r ∈ m.live ∧ r ∉ rs := by
  unfold Mem.close
  rw [List.mem_filter, decide_eq_true_eq]

theorem close_none (m : Mem) : m.close [] = m := by
  rw [Ir.Mem.close_quick]
  rfl

theorem close_ok {m : Mem} (h : m.Ok) (rs : List Region) : (m.close rs).Ok where
  apart := h.apart.sublist List.filter_sublist
  fits r hr := h.fits r (close_live.mp hr).1
  tidy x b hb := by
    obtain ⟨h1, h2⟩ := close_some hb
    obtain ⟨r, hr, h3⟩ := h.tidy x b h1
    refine ⟨r, close_live.mpr ⟨hr, fun h4 => ?_⟩, h3⟩
    rw [h2 r h4] at h3
    cases h3

theorem apart_iff {a b : Region} : a.apart b = true ↔
    a.base ≠ b.base ∧ (a.base.toNat + a.size ≤ b.base.toNat ∨ b.base.toNat + b.size ≤ a.base.toNat) := by
  unfold Region.apart
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]

theorem apart_comm {a b : Region} (h : a.apart b = true) : b.apart a = true := by
  have h1 := apart_iff.mp h
  exact apart_iff.mpr ⟨Ne.symm h1.1, h1.2.symm⟩

theorem apart_in {l : List Region} (h : l.Pairwise fun a b => a.apart b = true) {a b : Region} (ha : a ∈ l) (hb : b ∈ l)
    (hn : a ≠ b) : a.apart b = true := by
  induction h with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.mp ha with ea | h2 <;> rcases List.mem_cons.mp hb with eb | h3
    · exact absurd (ea.trans eb.symm) hn
    · exact ea ▸ h1 _ h3
    · exact eb ▸ apart_comm (h1 _ h2)
    · exact ih h2 h3

theorem apart_touch {r q : Region} {x : BitVec 64} (h : r.apart q = true) (h1 : Touch r x) (h2 : q.has x 1 = true) : False := by
  obtain ⟨h3, h4⟩ := apart_iff.mp h
  have h5 := has_one.mp h2
  rcases h1 with h1 | ⟨h1, rfl⟩
  · have h6 := has_one.mp h1
    omega
  · refine h3 (BitVec.eq_of_toNat_eq ?_)
    omega

structure Slots {Reg : Type} (P : Prog Reg) (top : Nat) (rs : List Region) (m0 m : Mem) (g : X64.MemFn) : Prop where
  shut : MemOk P top (m.close rs) g
  ok : m.Ok
  agree : MemAgree m g
  held : ∀ r ∈ rs, r ∈ m.live ∧ r.kind = .slot ∧ r ∉ m0.live
  inside : ∀ r ∈ rs, P.lo ≤ r.base.toNat ∧ r.base.toNat < top ∧ r.base.toNat + r.size ≤ top

section Generic

variable {Reg : Type} {P : Prog Reg}

theorem code_off (hP : P.Ok) {x : BitVec 64} (h1 : P.lo ≤ x.toNat) (h2 : x.toNat < P.hi) : P.code.inBounds x 1 = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  unfold A64Leaf.Code.inBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h6 : P.code.size = P.code.bytes.size := rfl
  have h3 := hP.fits
  have h4 := hP.low
  rcases hP.apart with h5 | h5 <;> omega

theorem Slots.text {top : Nat} {rs : List Region} {m0 m : Mem} {g : X64.MemFn} (S : Slots P top rs m0 m g) :
    CodeMatchesText P.code m := by
  intro r hr hk i hi x hx
  have h1 : r ∉ rs := fun h => by
    rw [(S.held r h).2.1] at hk
    cases hk
  have h2 := S.shut.text r (close_live.mpr ⟨hr, h1⟩) hk i hi hx
  rw [← h2]
  refine (close_same fun q hq => ?_).symm
  cases h3 : q.has x 1 with
  | false => rfl
  | true =>
    exact (apart_touch (apart_in S.ok.apart hr (S.held q hq).1 fun e => h1 (e ▸ hq)) (.inl (has_byte S.ok hr hi)) h3).elim

theorem Slots.below (hP : P.Ok) {top t : Nat} {rs : List Region} {m0 m : Mem} {g : X64.MemFn} (S : Slots P top rs m0 m g)
    (hh : top ≤ P.hi) (ht : t ≤ top) (hb : ∀ r ∈ rs, t ≤ r.base.toNat) : MemOk P t m g where
  ok := S.ok
  code := S.shut.code
  text := S.text
  agree := S.agree
  stack := S.shut.stack
  guard := S.shut.guard
  off r hr x hx := by
    by_cases h : r ∈ rs
    · have h1 := has_one.mp hx
      have h2 := hb r h
      have h3 := S.inside r h
      exact ⟨fun h4 => by have := h4.2; omega, fun _ => code_off hP (by omega) (by omega)⟩
    · have h1 := S.shut.off r (close_live.mpr ⟨hr, h⟩) x hx
      exact ⟨fun h2 => h1.1 ⟨h2.1, Nat.lt_of_lt_of_le h2.2 ht⟩, h1.2⟩
  bare r hr hz hl := by
    by_cases h : r ∈ rs
    · have h2 := hb r h
      have h3 := S.inside r h
      rcases hl.2 with h4 | h4 <;> omega
    · exact S.shut.bare r (close_live.mpr ⟨hr, h⟩) hz ⟨hl.1, hl.2.imp_right fun h1 => Nat.lt_of_lt_of_le h1 ht⟩

theorem Slots.fresh {top : Nat} {rs : List Region} {m0 m m' : Mem} {g : X64.MemFn} (S : Slots P top rs m0 m g)
    (hok : m'.Ok) (hf : Fresh m g m') (hs : ∀ r ∈ m.live, r.kind = .slot → r ∈ m'.live) {r : Region} (hr : r ∈ m'.live)
    (hn : r ∉ rs) : r ∈ (m.close rs).live ∨
      ∀ x : BitVec 64, Touch r x → g x = none ∨ ∃ q ∈ (m.close rs).live, q.has x 1 = true := by
  rcases hf r hr with h1 | h1
  · exact .inl (close_live.mpr ⟨h1, hn⟩)
  · refine .inr fun x hx => ?_
    rcases h1 x hx with h2 | ⟨q, hq, h2⟩
    · exact .inl h2
    · by_cases h3 : q ∈ rs
      · have h4 := hs q hq (S.held q h3).2.1
        exact (apart_touch (apart_in hok.apart hr h4 fun e => hn (e ▸ h3)) hx h2).elim
      · exact .inr ⟨q, close_live.mpr ⟨hq, h3⟩, h2⟩

theorem Slots.call {top u : Nat} {rs : List Region} {m0 m m' : Mem} {g g' : X64.MemFn} (S : Slots P top rs m0 m g)
    (hh : top ≤ P.hi) (k : MemOk P u m' g') (hf : Fresh m g m') (hs : ∀ r ∈ m.live, r.kind = .slot → r ∈ m'.live) :
    Slots P top rs m0 m' g' where
  ok := k.ok
  agree := k.agree
  held r hr := ⟨hs r (S.held r hr).1 (S.held r hr).2.1, (S.held r hr).2⟩
  inside := S.inside
  shut := by
    have hc : MemOk P u (m'.close rs) g' := by
      refine ⟨close_ok k.ok rs, k.code, ?_, fun r hr i hi => ?_, k.stack, k.guard,
        fun r hr => k.off r (close_live.mp hr).1, fun r hr => k.bare r (close_live.mp hr).1⟩
      · intro r hr hk i hi x hx
        obtain ⟨h1, h2⟩ := close_live.mp hr
        rw [← k.text r h1 hk i hi hx]
        refine close_same fun q hq => ?_
        cases h3 : q.has x 1 with
        | false => rfl
        | true =>
          have h4 := hs q (S.held q hq).1 (S.held q hq).2.1
          exact (apart_touch (apart_in k.ok.apart h1 h4 fun e => h2 (e ▸ hq)) (.inl (has_byte k.ok h1 hi)) h3).elim
      · obtain ⟨h1, h2⟩ := k.agree r (close_live.mp hr).1 i hi
        exact ⟨h1, fun b hb => h2 b (close_some hb).1⟩
    refine S.shut.fresh hh hc fun r hr => ?_
    obtain ⟨h1, h2⟩ := close_live.mp hr
    exact S.fresh k.ok hf hs h1 h2

theorem Slots.store (hP : P.Ok) {top t : Nat} {rs : List Region} {m0 m : Mem} {g : X64.MemFn} (S : Slots P top rs m0 m g)
    (hh : top ≤ P.hi) (ht : t ≤ top) (hb : ∀ r ∈ rs, t ≤ r.base.toNat) {a v : BitVec 64} (h1 : P.lo ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ t) : Slots P top rs m0 m (X64.storeRaw g .q a v) :=
  { S with
    shut := S.shut.store hP hh h1 (by omega)
    agree := ((S.below hP hh ht hb).store hP (by omega) h1 h2).agree }

theorem Slots.nil {top : Nat} {m0 m : Mem} {g : X64.MemFn} (h : MemOk P top m g) : Slots P top [] m0 m g where
  shut := by rw [close_none]; exact h
  ok := h.ok
  agree := h.agree
  held _ h := nomatch h
  inside _ h := nomatch h

end Generic

def spotAt (e : BitVec 64) (l : Lay) (o : Nat) : Region := ⟨e - BitVec.ofNat 64 o, l.size, .slot⟩

def spotOk (room : Nat) (sv : List Nat) (l : Lay) (o : Nat) : Bool :=
  decide (0 < o) && decide (l.size ≤ o) && decide (o ≤ room) && decide (o % l.align = 0) && decide (16 % l.align = 0) &&
    sv.all fun s => decide (o + 8 ≤ s) || decide (s + l.size ≤ o)

def gapOk (l : Lay) (o : Nat) (k : Lay) (u : Nat) : Bool :=
  decide (o ≠ u) && (decide (u + l.size ≤ o) || decide (o + k.size ≤ u))

def spotsOk (room : Nat) (sv : List Nat) : List Lay → List Nat → Bool
  | [], [] => true
  | l :: ls, o :: os => spotOk room sv l o && ((ls.zip os).all fun p => gapOk l o p.1 p.2) && spotsOk room sv ls os
  | _, _ => false

def spots (e : BitVec 64) : List Lay → List Nat → List Region
  | l :: ls, o :: os => spotAt e l o :: spots e ls os
  | _, _ => []

def seats (e : BitVec 64) (os : List Nat) : List Ir.Word := os.map fun o => e - BitVec.ofNat 64 o

theorem spot_toNat {e : BitVec 64} {o : Nat} (h : o ≤ e.toNat) : (e - BitVec.ofNat 64 o).toNat = e.toNat - o := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := e.isLt
  omega

structure SpotIn (room : Nat) (sv : List Nat) (l : Lay) (o : Nat) : Prop where
  pos : 0 < o
  size : l.size ≤ o
  room : o ≤ room
  align : o % l.align = 0
  small : 16 % l.align = 0
  saved : ∀ s ∈ sv, o + 8 ≤ s ∨ s + l.size ≤ o

theorem spot_in {room : Nat} {sv : List Nat} {l : Lay} {o : Nat} (h : spotOk room sv l o = true) : SpotIn room sv l o := by
  unfold spotOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem spots_cons {room : Nat} {sv : List Nat} {l : Lay} {ls : List Lay} {o : Nat} {os : List Nat}
    (h : spotsOk room sv (l :: ls) (o :: os) = true) :
    SpotIn room sv l o ∧ (∀ p ∈ ls.zip os, gapOk l o p.1 p.2 = true) ∧ spotsOk room sv ls os = true := by
  unfold spotsOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨spot_in h.1.1, h.1.2, h.2⟩

theorem mem_spots {e : BitVec 64} {r : Region} : ∀ {ls : List Lay} {os : List Nat}, r ∈ spots e ls os →
    ∃ p ∈ ls.zip os, r = spotAt e p.1 p.2
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | l :: ls, o :: os, h => by
    unfold spots at h
    rw [List.zip_cons_cons]
    rcases List.mem_cons.mp h with h1 | h1
    · exact ⟨(l, o), List.mem_cons_self, h1⟩
    · obtain ⟨p, hp, h2⟩ := mem_spots h1
      exact ⟨p, List.mem_cons_of_mem _ hp, h2⟩

theorem zip_in {room : Nat} {sv : List Nat} : ∀ {ls : List Lay} {os : List Nat}, spotsOk room sv ls os = true →
    ∀ p ∈ ls.zip os, SpotIn room sv p.1 p.2
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | l :: ls, o :: os, h, p, hp => by
    obtain ⟨h1, _, h3⟩ := spots_cons h
    rw [List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | h4
    · exact h1
    · exact zip_in h3 p h4

theorem gap_apart {e : BitVec 64} {l k : Lay} {o u : Nat} (h : gapOk l o k u = true) (h1 : o ≤ e.toNat) (h2 : u ≤ e.toNat) :
    (spotAt e k u).apart (spotAt e l o) = true := by
  unfold gapOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have e1 := spot_toNat h1
  have e2 := spot_toNat h2
  refine apart_iff.mpr ⟨fun h3 => ?_, ?_⟩
  · have h4 := congrArg BitVec.toNat h3
    unfold spotAt at h4
    dsimp only at h4
    omega
  · unfold spotAt
    dsimp only
    omega

theorem place_spots {room : Nat} {sv : List Nat} {e : BitVec 64} (he : e.toNat % 16 = 0) (hr : room < e.toNat) :
    ∀ (ls : List Lay) (os : List Nat) (live : List Region), spotsOk room sv ls os = true →
      (∀ r ∈ spots e ls os, ∀ q ∈ live, r.apart q = true) → Ir.place ls (seats e os) live = some (spots e ls os)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | l :: ls, o :: os, live, h, ha => by
    obtain ⟨h1, h2, h3⟩ := spots_cons h
    have hs := h1.size
    have hro := h1.room
    have hpo := h1.pos
    have e1 := spot_toNat (e := e) (o := o) (by omega)
    have hlt := e.isLt
    have ih := place_spots he hr ls os (spotAt e l o :: live) h3 fun r hr' q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨p, hp, rfl⟩ := mem_spots hr'
        have h5 := (zip_in h3 p hp).room
        exact gap_apart (h2 p hp) (by omega) (by omega)
      · exact ha r (by unfold spots; exact List.mem_cons_of_mem _ hr') q hq
    show Ir.place (l :: ls) ((e - BitVec.ofNat 64 o) :: seats e os) live = _
    unfold Ir.place
    dsimp only
    rw [ite_eq_left]
    · show (Ir.place ls (seats e os) (spotAt e l o :: live)).map _ = _
      rw [ih]
      rfl
    · refine ⟨fun h4 => ?_, ?_, by rw [e1]; omega, List.all_eq_true.mpr fun q hq =>
        ha (spotAt e l o) (by unfold spots; exact List.mem_cons_self) q hq⟩
      · have h5 := congrArg BitVec.toNat h4
        rw [e1] at h5
        have : (0 : Ir.Word).toNat = 0 := rfl
        omega
      · rw [e1]
        have d1 : l.align ∣ e.toNat :=
          Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h1.small) (Nat.dvd_of_mod_eq_zero he)
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub d1 (Nat.dvd_of_mod_eq_zero h1.align))

theorem spots_apart {room : Nat} {sv : List Nat} {e : BitVec 64} (hr : room < e.toNat) :
    ∀ (ls : List Lay) (os : List Nat), spotsOk room sv ls os = true →
      (spots e ls os).Pairwise fun a b => a.apart b = true
  | [], _, _ => .nil
  | _ :: _, [], _ => .nil
  | l :: ls, o :: os, h => by
    obtain ⟨h1, h2, h3⟩ := spots_cons h
    refine .cons (fun r hr' => ?_) (spots_apart hr ls os h3)
    obtain ⟨p, hp, rfl⟩ := mem_spots hr'
    have h5 := (zip_in h3 p hp).room
    have h6 := h1.room
    exact apart_comm (gap_apart (h2 p hp) (by omega) (by omega))

section Open

variable {Reg : Type} {P : Prog Reg}

theorem MemOk.apart {top : Nat} {m0 : Mem} {g : X64.MemFn} (k : MemOk P top m0 g) {q r : Region} (hq : q ∈ m0.live)
    (h1 : P.lo ≤ r.base.toNat + P.guard) (h2 : r.base.toNat < top) (h3 : r.base.toNat + r.size ≤ top) : r.apart q = true := by
  have hb := k.bare q hq
  have ho := k.off q hq
  unfold Low at hb
  refine apart_iff.mpr ?_
  by_cases hz : q.size = 0
  · have h4 := hb hz
    refine ⟨fun h5 => ?_, by omega⟩
    rw [h5] at h1 h2
    omega
  · by_cases h5 : q.base.toNat ≤ r.base.toNat
    · by_cases h6 : r.base.toNat < q.base.toNat + q.size
      · exact absurd (⟨by omega, h2⟩ : Below P top r.base) (ho r.base (has_one.mpr ⟨h5, h6⟩)).1
      · refine ⟨fun h7 => ?_, by omega⟩
        rw [h7] at h6
        omega
    · by_cases h6 : r.base.toNat + r.size ≤ q.base.toNat
      · refine ⟨fun h7 => ?_, .inl h6⟩
        rw [h7] at h5
        omega
      · exact absurd (⟨by omega, by omega⟩ : Below P top q.base) (ho q.base (has_one.mpr (by omega))).1

theorem place_free {top room : Nat} {sv : List Nat} {m0 : Mem} {g : X64.MemFn} {e : BitVec 64} {ls : List Lay}
    {os : List Nat} (k : MemOk P top m0 g) (h16 : e.toNat % 16 = 0) (hr : P.lo + room ≤ e.toNat + P.guard)
    (hs : room < e.toNat) (ht : e.toNat ≤ top) (h : spotsOk room sv ls os = true) :
    Ir.place ls (seats e os) m0.live = some (spots e ls os) := by
  refine place_spots h16 hs ls os m0.live h fun r hr' q hq => ?_
  obtain ⟨p, hp, rfl⟩ := mem_spots hr'
  have h1 := zip_in h p hp
  have h2 := h1.pos
  have h3 := h1.size
  have h4 := h1.room
  have h5 := spot_toNat (e := e) (o := p.2) (by omega)
  refine k.apart hq ?_ ?_ ?_ <;> unfold spotAt <;> dsimp only <;> omega

theorem MemOk.same {top : Nat} {m m' : Mem} {g : X64.MemFn} (k : MemOk P top m g) (hok : m'.Ok)
    (hl : ∀ r ∈ m'.live, r ∈ m.live) (hb : ∀ x, m'.byte x = m.byte x) : MemOk P top m' g := by
  refine ⟨hok, k.code, ?_, fun r hr i hi => ?_, k.stack, k.guard, fun r hr => k.off r (hl r hr), fun r hr => k.bare r (hl r hr)⟩
  · intro r hr hk i hi x hx
    rw [hb]
    exact k.text r (hl r hr) hk i hi hx
  · dsimp only
    rw [hb]
    exact k.agree r (hl r hr) i hi

theorem Slots.open {top room : Nat} {sv : List Nat} {m0 : Mem} {g : X64.MemFn} {e : BitVec 64} {ls : List Lay}
    {os : List Nat} (k : MemOk P top m0 g) (hh : top ≤ P.hi) (h16 : e.toNat % 16 = 0) (hg : 0 < P.lo)
    (hr : P.lo + room ≤ e.toNat) (ht : e.toNat ≤ top) (h : spotsOk room sv ls os = true) :
    Slots P top (spots e ls os) m0 (m0.open (spots e ls os)) g ∧
      Ir.place ls (seats e os) m0.live = some (spots e ls os) := by
  have hin : ∀ r ∈ spots e ls os, P.lo ≤ r.base.toNat ∧ r.base.toNat < top ∧ r.base.toNat + r.size ≤ top ∧ r.kind = .slot := by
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
    exact k.apart hq (by omega) h2 h3
  have hfree : ∀ r ∈ spots e ls os, ∀ x : BitVec 64, r.has x 1 = true → m0.byte x = none := by
    intro r hr' x hx
    cases hb : m0.byte x with
    | none => rfl
    | some b =>
      obtain ⟨q, hq, h1⟩ := k.ok.tidy x b hb
      exact (apart_touch (hap r hr' q hq) (.inl hx) h1).elim
  have hok : (m0.open (spots e ls os)).Ok := by
    refine ⟨List.pairwise_append.mpr ⟨spots_apart (by omega) ls os h, k.ok.apart, hap⟩, fun r hr' => ?_, fun x b hb => ?_⟩
    · rcases List.mem_append.mp hr' with h1 | h1
      · obtain ⟨p, hp, rfl⟩ := mem_spots h1
        have h2 := zip_in h p hp
        have h3 := h2.size
        have h4 := h2.room
        have h5 := spot_toNat (e := e) (o := p.2) (by omega)
        have h6 := e.isLt
        unfold spotAt
        dsimp only
        omega
      · exact k.ok.fits r h1
    · obtain ⟨r, hr', h1⟩ := k.ok.tidy x b hb
      exact ⟨r, List.mem_append.mpr (.inr hr'), h1⟩
  refine ⟨⟨k.same (close_ok hok _) (fun r hr' => ?_) (fun x => ?_), hok, fun r hr' i hi => ?_, fun r hr' => ?_, fun r hr' => ?_⟩,
    place_spots h16 (by omega) ls os m0.live h hap⟩
  · obtain ⟨h1, h2⟩ := close_live.mp hr'
    exact (List.mem_append.mp h1).resolve_left h2
  · rw [close_byte]
    split
    · rename_i h1
      obtain ⟨r, hr', h2⟩ := List.any_eq_true.mp h1
      exact (hfree r hr' x h2).symm
    · rfl
  · have h1 := has_byte hok hr' hi
    rcases List.mem_append.mp hr' with h2 | h2
    · obtain ⟨h3, h4, h5, _⟩ := hin r h2
      have h6 := has_one.mp h1
      refine ⟨k.stack _ (by omega) (by omega), fun b hb => ?_⟩
      have h7 := hfree r h2 _ h1
      rw [show m0.byte (r.base + BitVec.ofNat 64 i) = some b from hb] at h7
      cases h7
    · exact k.agree r h2 i hi
  · refine ⟨List.mem_append.mpr (.inl hr'), (hin r hr').2.2.2, fun h1 => ?_⟩
    exact (apart_iff.mp (hap r hr' r h1)).1 rfl
  · obtain ⟨h1, h2, h3, _⟩ := hin r hr'
    exact ⟨h1, h2, h3⟩

theorem start_slots {M : Module} {f : FnId} {b : Ir.Block} {args : List Ir.Val} {m0 : Mem} {rs : List Region} {as : List Ir.Word}
    (hb : M.block? f 0 = some b) (hl : b.params.length ≤ args.length)
    (hp : Ir.place (Ir.slotLays M.tab.types b) as m0.live = some rs) (o : Bool) (fill : Ir.Raw) :
    Ir.start M ⟨o, as, fill⟩ f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ := by
  unfold Ir.start Ir.enter
  rw [hb]
  dsimp only
  rw [ite_eq_right (by omega), hp]

theorem ret_slots {F : Ir.Fixed} {M : Module} {c : Ir.Choice} {fr : Ir.Frame} {m : Mem} {b : Ir.Block} {o : Option Ir.Opnd}
    (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = none) (ht : b.term = .ret o) :
    Ir.step F M c ⟨[fr], m⟩ = .fin (.ret (o.map (Ir.opnd F M.tab fr.env)) (m.close fr.slots)) := by
  unfold Ir.step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]
  dsimp only
  rw [ht]
  rfl

theorem slot_step {F : Ir.Fixed} {M : Module} {c : Ir.Choice} {fr : Ir.Frame} {rest : List Ir.Frame} {m : Mem} {b : Ir.Block}
    {i : Ir.Inst} {r : Region} (hb : M.block? fr.fn fr.blk = some b) (hi : b.insts[fr.pos]? = some i) (ho : i.op = .slot)
    (hr : fr.slots[fr.pos]? = some r) :
    Ir.step F M c ⟨fr :: rest, m⟩ = .next ⟨fr.after i.res (some (.addr r.base)) :: rest, m⟩ := by
  unfold Ir.step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]
  dsimp only
  unfold Ir.stepInst
  rw [ite_eq_left ho, hr]

end Open

end Leaf
