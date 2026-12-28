import Leaf.Slot
import Ir.Less

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId Region Lay)
open A64Leaf (Code TrapEnv CodeMatchesText)
open X64Leaf (CodeLoaded MemAgree)

variable {Reg : Type} {P : Prog Reg}

theorem copy_act {F : Ir.Fixed} {B : Ir.Tables} {m m' : Mem} {fill : Ir.Raw} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)}
    {a b c : Val} {v : Option Val} (h : Ir.act F B m fill .copyBytes ty tys [a, b, c] = .val v m') :
    v = none ∧ m' = m.write a.word (m.cells b.word c.toInt.toNat) ∧ m.reach b.word c.toInt.toNat false = none ∧
      m.reach a.word c.toInt.toNat true = none := by
  have hp : ∀ t ks, B.types.param .copyBytes t ks = false := fun _ _ => rfl
  unfold Ir.act at h
  simp only [hp, Bool.false_eq_true, ite_false, List.getD_cons_zero, List.getD_cons_succ] at h
  split at h
  · rename_i h1 h2
    split at h
    · cases h
    · cases h; exact ⟨rfl, rfl, h1, h2⟩
  · cases h
  · cases h

theorem write_far (cs : Ir.Cells) : ∀ (m : Mem) (a x : BitVec 64), (∀ j, j < cs.length → x ≠ a + BitVec.ofNat 64 j) →
    (m.write a cs).byte x = m.byte x := by
  induction cs with
  | nil => intro m a x _; rfl
  | cons c cs ih =>
    intro m a x h
    have h0 : a ≠ x := fun e => h 0 (Nat.zero_lt_succ _) (e.symm.trans (BitVec.add_zero a).symm)
    rw [Ir.Mem.write, ih, Ir.Mem.poke_byte, ite_eq_right h0]
    intro j hj e
    refine h (j + 1) (Nat.succ_lt_succ hj) (e.trans ?_)
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    omega

theorem write_at (cs : Ir.Cells) : ∀ (m : Mem) (a : BitVec 64), cs.length ≤ 2 ^ 64 → ∀ (j : Nat) (hj : j < cs.length),
    (m.write a cs).byte (a + BitVec.ofNat 64 j) = cs[j] := by
  induction cs with
  | nil => intro m a _ j hj; cases hj
  | cons c cs ih =>
    intro m a hl j hj
    have hl' : cs.length + 1 ≤ 2 ^ 64 := hl
    cases j with
    | zero =>
      rw [Ir.Mem.write, write_far, Ir.Mem.poke_byte, ite_eq_left (BitVec.add_zero a).symm]
      · rfl
      · intro i hi e
        have e := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl] at e
        have := a.isLt
        omega
    | succ j =>
      have e : a + BitVec.ofNat 64 (j + 1) = a + 1 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
        omega
      rw [e, Ir.Mem.write]
      exact ih _ _ (by omega) j (Nat.lt_of_succ_lt_succ hj)

theorem cells_length (m : Mem) (b : BitVec 64) (n : Nat) : (m.cells b n).length = n := by
  unfold Ir.Mem.cells
  rw [List.length_map, List.length_range]

structure Wrote (P : Prog Reg) (t : Nat) (a : BitVec 64) (cs : Ir.Cells) (g g' : X64.MemFn) : Prop where
  put : ∀ (j : Nat) (hj : j < cs.length), (∃ c : BitVec 8, g' (a + BitVec.ofNat 64 j) = some c) ∧
    ∀ c : UInt8, cs[j] = some c → g' (a + BitVec.ofNat 64 j) = some (A64Leaf.u8ToBv c)
  rest : ∀ x, (∀ j, j < cs.length → x ≠ a + BitVec.ofNat 64 j) → ¬ Below P t x → g' x = g x
  low : ∀ x : BitVec 64, P.lo ≤ x.toNat → x.toNat < t → ∃ b : BitVec 8, g' x = some b
  guard : ∀ x, P.InGuard x → g' x = none

structure Copied (P : Prog Reg) (t : Nat) (a b : BitVec 64) (n : Nat) (g g' : X64.MemFn) : Prop where
  moved : ∀ j, j < n → g' (a + BitVec.ofNat 64 j) = g (b + BitVec.ofNat 64 j)
  rest : ∀ x, (∀ j, j < n → x ≠ a + BitVec.ofNat 64 j) → ¬ Below P t x → g' x = g x
  low : ∀ x : BitVec 64, P.lo ≤ x.toNat → x.toNat < t → ∃ b : BitVec 8, g' x = some b
  guard : ∀ x, P.InGuard x → g' x = none

theorem reach_kind {m : Mem} {a : BitVec 64} {n : Nat} (h : m.reach a n true = none) (hn : n ≠ 0) :
    ∃ r ∈ m.live, r.has a n = true ∧ r.kind ≠ .text := by
  unfold Ir.Mem.reach at h
  rw [ite_eq_right hn] at h
  split at h
  · rename_i hr
    obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hr
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne] at hp
    exact ⟨r, hr, hp⟩
  · split at h <;> cases h

theorem part_has {m : Mem} (hm : m.Ok) {r : Region} (hr : r ∈ m.live) {a : BitVec 64} {n j : Nat} (h : r.has a n = true)
    (hj : j < n) : r.has (a + BitVec.ofNat 64 j) 1 = true ∧
      a + BitVec.ofNat 64 j = r.base + BitVec.ofNat 64 (a.toNat - r.base.toNat + j) ∧ a.toNat - r.base.toNat + j < r.size := by
  have h1 := hm.fits r hr
  unfold Ir.Region.has at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have e : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by rw [e]; omega, ?_, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem live_one {m : Mem} (hm : m.Ok) {r q : Region} (hr : r ∈ m.live) (hq : q ∈ m.live) {x : BitVec 64}
    (h1 : r.has x 1 = true) (h2 : q.has x 1 = true) : r = q :=
  Classical.byContradiction fun e => apart_touch (apart_in hm.apart hr hq e) (.inl h1) h2

theorem reach_len {m : Mem} (hm : m.Ok) {a : BitVec 64} {n : Nat} (h : m.reach a n true = none) : n ≤ 2 ^ 64 := by
  by_cases h0 : n = 0
  · omega
  · obtain ⟨r, hr, h1, _⟩ := reach_kind h h0
    have := hm.fits r hr
    unfold Ir.Region.has at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    omega

theorem write_live {m : Mem} {a : BitVec 64} {cs : Ir.Cells} {r : Region} : r ∈ (m.write a cs).live ↔ r ∈ m.live := by
  rw [Ir.Mem.write_live]

theorem write_fresh {m : Mem} {g : X64.MemFn} {a : BitVec 64} {cs : Ir.Cells} : Fresh m g (m.write a cs) :=
  fun _ hr => .inl (write_live.mp hr)

theorem reach_far {m : Mem} (hm : m.Ok) {a : BitVec 64} {n : Nat} (hd : m.reach a n true = none) {x : BitVec 64}
    (hr : ∀ r ∈ m.live, r.has x 1 = false) : ∀ j, j < n → x ≠ a + BitVec.ofNat 64 j := by
  intro j hj e
  obtain ⟨r, h1, h2, _⟩ := reach_kind hd (by omega)
  have h3 := (part_has hm h1 h2 hj).1
  rw [← e, hr r h1] at h3
  cases h3

theorem MemOk.wrote (hP : P.Ok) {t : Nat} (ht : t ≤ P.hi) {m : Mem} {g g' : X64.MemFn} (h : MemOk P t m g) {a : BitVec 64}
    {n : Nat} {cs : Ir.Cells} (hd : m.reach a n true = none) (hn : cs.length ≤ n) (hc : Wrote P t a cs g g') :
    MemOk P t (m.write a cs) g' := by
  have hl64 := reach_len h.ok hd
  have to : ∀ j, j < cs.length → ∃ r ∈ m.live, r.has (a + BitVec.ofNat 64 j) 1 = true ∧ r.kind ≠ .text := by
    intro j hj
    obtain ⟨r, hr, h1, h2⟩ := reach_kind hd (by omega)
    exact ⟨r, hr, (part_has h.ok hr h1 (by omega)).1, h2⟩
  have hl : (m.write a cs).live = m.live := Ir.Mem.write_live _ _ _
  refine ⟨Ir.Mem.reach_write h.ok hd hn, ?_, ?_, ?_, ?_, hc.guard, ?_, ?_⟩
  · intro i hi
    have hp := hP.fits
    have hg := hP.guard
    have e := code_addr hP hi
    have h1 : P.code.inBounds (P.code.base + BitVec.ofNat 64 i) 1 = true := by
      unfold Code.inBounds
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [e]
      have : P.code.size = P.code.bytes.size := rfl
      omega
    rw [hc.rest]
    · exact h.code i hi
    · intro j hj e2
      obtain ⟨r, hr, h2, h3⟩ := to j hj
      rw [← e2] at h2
      rw [(h.off r hr _ h2).2 h3] at h1
      cases h1
    · intro hb
      have h2 := hb.1
      have h3 := hb.2
      rw [e] at h2 h3
      rcases hP.apart with h4 | h4 <;> omega
  · intro r hr hk i hi x hx
    rw [hl] at hr
    rw [← h.text r hr hk i hi hx]
    refine write_far _ _ _ _ fun j hj e => ?_
    obtain ⟨q, hq, h2, h3⟩ := to j hj
    rw [← e] at h2
    exact h3 (live_one h.ok hq hr h2 (has_byte h.ok hr hi) ▸ hk)
  · intro r hr i hi
    rw [hl] at hr
    dsimp only
    by_cases hx : ∃ j, j < cs.length ∧ r.base + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j
    · obtain ⟨j, hj, e⟩ := hx
      rw [e, write_at _ _ _ (by omega) j hj]
      exact hc.put j hj
    · have hx : ∀ j, j < cs.length → r.base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := fun j hj e => hx ⟨j, hj, e⟩
      rw [write_far _ _ _ _ hx, hc.rest _ hx (h.off r hr _ (has_byte h.ok hr hi)).1]
      exact h.agree r hr i hi
  · intro x h1 h2
    by_cases h3 : x.toNat < t
    · exact hc.low x h1 h3
    · by_cases hx : ∃ j, j < cs.length ∧ x = a + BitVec.ofNat 64 j
      · obtain ⟨j, hj, e⟩ := hx
        rw [e]
        exact (hc.put j hj).1
      · rw [hc.rest x (fun j hj e => hx ⟨j, hj, e⟩) fun hb => h3 hb.2]
        exact h.stack x h1 h2
  · rw [hl]; exact h.off
  · rw [hl]; exact h.bare

theorem Slots.wrote (hP : P.Ok) {top t : Nat} {rs : List Region} {m0 m : Mem} {g g' : X64.MemFn} (S : Slots P top rs m0 m g)
    (hh : top ≤ P.hi) (ht : t ≤ top) (hb : ∀ r ∈ rs, t ≤ r.base.toNat) {a : BitVec 64} {n : Nat} {cs : Ir.Cells}
    (hd : m.reach a n true = none) (hn : cs.length ≤ n) (hc : Wrote P t a cs g g') :
    Slots P top rs m0 (m.write a cs) g' :=
  S.call hh ((S.below hP hh ht hb).wrote hP (Nat.le_trans ht hh) hd hn hc) write_fresh fun _ hr _ => write_live.mpr hr

theorem no_below {x : BitVec 64} : ¬ Below P 0 x := fun h => Nat.not_lt_zero _ h.2

theorem Slots.word (hP : P.Ok) {top : Nat} {rs : List Region} {m0 m : Mem} {g g' : X64.MemFn} (S : Slots P top rs m0 m g)
    (hh : top ≤ P.hi) {a : BitVec 64} {n : Nat} {cs : Ir.Cells} (hd : m.reach a n true = none) (hn : cs.length ≤ n)
    (hc : Wrote P 0 a cs g g') {x : BitVec 64} (h1 : P.lo ≤ x.toNat) (h2 : x.toNat + 8 ≤ top)
    (hr : ∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat) : X64.load64 g' x = X64.load64 g x := by
  have hi := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := x) (by omega) hj
  refine hc.rest _ (fun i hi' => reach_far S.ok hd (fun r hl => ?_) i (by omega)) no_below
  cases hq : r.has (x + BitVec.ofNat 64 j) 1 with
  | false => rfl
  | true =>
    by_cases h3 : r ∈ rs
    · have h4 := has_one.mp hq
      have h5 := hr r h3
      omega
    · exact absurd (⟨by omega, by omega⟩ : Below P top (x + BitVec.ofNat 64 j)) (S.shut.off r (close_live.mpr ⟨hl, h3⟩) _ hq).1

theorem Copied.wrote {t : Nat} {m : Mem} {g g' : X64.MemFn} (h : MemOk P t m g) {a b : BitVec 64} {n : Nat}
    (hs : m.reach b n false = none) (hc : Copied P t a b n g g') : Wrote P t a (m.cells b n) g g' where
  put j hj := by
    have hj' : j < n := by rwa [cells_length] at hj
    obtain ⟨r, hr, h1⟩ := Ir.Mem.reach_region hs (by omega)
    obtain ⟨_, e, h2⟩ := part_has h.ok hr h1 hj'
    rw [hc.moved j hj', e]
    refine ⟨(h.agree r hr _ h2).1, fun c hx => (h.agree r hr _ h2).2 c ?_⟩
    rw [← hx, ← e]
    simp only [Ir.Mem.cells, List.getElem_map, List.getElem_range]
  rest x hx := hc.rest x (by rwa [cells_length] at hx)
  low := hc.low
  guard := hc.guard

theorem MemOk.copy (hP : P.Ok) {t : Nat} (ht : t ≤ P.hi) {m : Mem} {g g' : X64.MemFn} (h : MemOk P t m g) {a b : BitVec 64}
    {n : Nat} (hs : m.reach b n false = none) (hd : m.reach a n true = none) (hc : Copied P t a b n g g') :
    MemOk P t (m.write a (m.cells b n)) g' :=
  h.wrote hP ht hd (Nat.le_of_eq (cells_length _ _ _)) (hc.wrote h hs)

theorem write_thread (cs : Ir.Cells) : ∀ (m : Mem) (a : BitVec 64), (m.write a cs).thread = m.thread := by
  induction cs with
  | nil => intro m a; rfl
  | cons c cs ih => intro m a; exact (ih _ _).trans (Ir.Mem.poke_thread m a c)

theorem copy_kept {t : Nat} {m : Mem} {g g' : X64.MemFn} (h : MemOk P t m g) {a b : BitVec 64} {n : Nat}
    (hd : m.reach a n true = none) (hc : Copied P t a b n g g') {x : BitVec 64} (hx : ¬ Below P t x)
    (hr : ∀ r ∈ m.live, r.has x 1 = false) : g' x = g x :=
  hc.rest x (reach_far h.ok hd hr) hx

theorem copy_maps {t : Nat} {m : Mem} {g g' : X64.MemFn} (h : MemOk P t m g) {a b : BitVec 64} {n : Nat}
    (hd : m.reach a n true = none) (hc : Copied P t a b n g g') : Maps m g g' := by
  intro x c hx hr
  by_cases hb : Below P t x
  · by_cases h1 : P.lo ≤ x.toNat
    · exact hc.low x h1 hb.2
    · rw [h.guard x ⟨hb.1, by omega⟩] at hx
      cases hx
  · exact ⟨c, by rw [copy_kept h hd hc hb hr]; exact hx⟩

theorem Slots.copy (hP : P.Ok) {top t : Nat} {rs : List Region} {m0 m : Mem} {g g' : X64.MemFn} (S : Slots P top rs m0 m g)
    (hh : top ≤ P.hi) (ht : t ≤ top) (hb : ∀ r ∈ rs, t ≤ r.base.toNat) {a b : BitVec 64} {n : Nat}
    (hs : m.reach b n false = none) (hd : m.reach a n true = none) (hc : Copied P t a b n g g') :
    Slots P top rs m0 (m.write a (m.cells b n)) g' :=
  S.wrote hP hh ht hb hd (Nat.le_of_eq (cells_length _ _ _)) (hc.wrote (S.below hP hh ht hb) hs)

end Leaf
