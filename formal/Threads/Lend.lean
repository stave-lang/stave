import Threads.Races

open Model

namespace Threads

section Lend

def extent (m : Mem) (b : Nat) : Option Nat := (m.blocks[b]?).bind fun B => if B.live then some B.slots.length else none

theorem extent_putSlot {m : Mem} {b o b' : Nat} {s : Slot} : extent (m.putSlot b o s) b' = extent m b' := by
  unfold extent Mem.putSlot
  simp only [List.getElem?_modify]
  cases m.blocks[b']? with
  | none => rfl
  | some B => by_cases e : b = b' <;> simp [e]

theorem extent_read {m m' : Mem} {p : Ptr} {v b : Nat} (h : m.read p = some (v, m')) : extent m' b = extent m b := by
  obtain ⟨_, _, _, _, _, rfl⟩ := read_inv h
  exact extent_putSlot

theorem extent_write {m m' : Mem} {p : Ptr} {v b : Nat} (h : m.write p v = some m') : extent m' b = extent m b := by
  obtain ⟨_, _, _, _, rfl⟩ := write_inv h
  exact extent_putSlot

theorem extent_borrowSlots {p : Ptr} {q : Perm} {b : Nat} : ∀ {n : Nat} {m m' : Mem}, m.borrowSlots p q n = some m' → extent m' b = extent m b
  | 0, m, m', h => by cases h; rfl
  | n + 1, m, m', h => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · split at h
      · exact (extent_borrowSlots h).trans extent_putSlot
      · cases h

theorem extent_borrow {m : Mem} {p : Ptr} {n b : Nat} {q : Perm} {x : Ptr × Mem} (h : m.borrow p n q = some x) : extent x.2 b = extent m b := by
  unfold Mem.borrow at h
  cases hs : m.borrowSlots p q n with
  | none => rw [hs] at h; cases h
  | some m₁ => rw [hs] at h; cases h; exact (rfl : _ = extent m₁ b).trans (extent_borrowSlots hs)

theorem extent_free {m m' : Mem} {p : Ptr} {b : Nat} (h : m.free p = some m') (hb : b ≠ p.block) : extent m' b = extent m b := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h
      unfold extent
      simp only [List.getElem?_modify, hb.symm, ite_false]
      simp
    · cases h

theorem next_read {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) : m'.next = m.next := by
  obtain ⟨_, _, _, _, _, rfl⟩ := read_inv h; rfl

theorem next_write {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') : m'.next = m.next := by
  obtain ⟨_, _, _, _, rfl⟩ := write_inv h; rfl

theorem next_free {m m' : Mem} {p : Ptr} (h : m.free p = some m') : m'.next = m.next := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h

theorem free_works {m : Mem} {p : Ptr} {n : Nat} (h0 : p.off = 0) (h1 : p.tag.length = 1) (he : extent m p.block = some n)
    (ho : ∀ o, o < n → m.Owns p.block o p.tag) : ∃ m', m.free p = some m' := by
  unfold extent at he
  cases hB : m.blocks[p.block]? with
  | none => rw [hB] at he; cases he
  | some B =>
    rw [hB] at he
    by_cases hl : B.live = true
    · simp only [Option.bind_some, hl, ite_true, Option.some.injEq] at he
      refine (?_ : B.slots.all (fun s => (permOf s.perms p.tag).any (· ≠ .dead)) = true → _) ?_
      · intro hall
        unfold Mem.free
        rw [hB]
        simp only
        rw [ite_eq_left (show B.live = true ∧ p.off = 0 ∧ p.tag.length = 1 ∧ _ from ⟨hl, h0, h1, hall⟩)]
        exact ⟨_, rfl⟩
      rw [List.all_eq_true]
      intro s hs
      obtain ⟨o, hat⟩ := at_of_mem hs
      have hlt := (List.getElem?_eq_some_iff.mp hat).1
      obtain ⟨s', hs', hp, ha⟩ := ho o (by omega)
      have : m.slotAt p.block o = some s := by simp [Mem.slotAt, hB, hl, hat]
      rw [this] at hs'; cases hs'
      cases hq : permOf s.perms p.tag with
      | none => rw [hq] at hp; cases hp
      | some q =>
        have hmem : (p.tag, q) ∈ s.perms := by
          unfold permOf at hq
          cases hf : s.perms.find? (fun e => e.1 = p.tag) with
          | none => rw [hf] at hq; cases hq
          | some e =>
            rw [hf] at hq
            have h2 := List.find?_some hf
            have h3 := List.mem_of_find?_eq_some hf
            simp only [Option.map_some, Option.some.injEq] at hq
            have h2' : e.1 = p.tag := of_decide_eq_true h2
            rw [← hq, ← h2']; exact h3
        have := ha _ hmem (Above.refl _)
        cases q <;> first | rfl | cases this
    · simp [hl] at he

def lend (q : Perm) : Part → Mem → Option (Part × Mem)
  | [], m => some ([], m)
  | r :: P, m => (m.borrow ⟨r.block, r.off, r.tag⟩ r.len q).bind fun x =>
      (lend q P x.2).map fun y => (⟨r.block, r.off, r.len, x.1.tag⟩ :: y.1, y.2)

def relabel (n : Nat) : Part → Part
  | [] => []
  | r :: P => ⟨r.block, r.off, r.len, n :: r.tag⟩ :: relabel (n + 1) P

theorem relabel_mem {r : Region} : ∀ {P : Part} {n : Nat}, r ∈ relabel n P →
    ∃ s ∈ P, Above s.tag r.tag ∧ ∀ b o, r.holds b o ↔ s.holds b o
  | [], _, h => by cases h
  | s :: P, n, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨s, List.mem_cons_self, List.suffix_cons _ _, fun _ _ => .rfl⟩
    · obtain ⟨s', hs, h'⟩ := relabel_mem h
      exact ⟨s', List.mem_cons_of_mem _ hs, h'⟩

theorem relabel_apart : ∀ {P : Part} {n : Nat}, P.Pairwise Region.apart → (relabel n P).Pairwise Region.apart
  | [], _, _ => .nil
  | s :: P, n, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, relabel_apart h2⟩
    obtain ⟨s', hs, _, hh⟩ := relabel_mem hr
    exact fun b o h3 h4 => h1 s' hs b o h3 ((hh b o).mp h4)

theorem permOf_cons_some {ps : Perms} {t u : Tag} {q : Perm} (h : (permOf ps t).isSome) : (permOf ((u, q) :: ps) t).isSome := by
  rw [permOf_isSome] at h ⊢
  exact List.mem_cons_of_mem _ h

theorem lend_one {m : Mem} {r : Region} {q : Perm} (hq : (q.child .read).isSome) (hf : m.Fresh) (hr : r.Ready m) :
    ∃ m', m.borrow ⟨r.block, r.off, r.tag⟩ r.len q = some (⟨r.block, r.off, m.next :: r.tag⟩, m') ∧ m'.Fresh ∧ m'.next = m.next + 1 ∧
      m'.valAt = m.valAt ∧ (∀ b o t, m.Owns b o t → m'.Owns b o t) ∧ (∀ s : Region, s.Shown m → s.Shown m') ∧
      ((q.child .write).isSome → (Region.mk r.block r.off r.len (m.next :: r.tag)).Ready m') ∧
      (Region.mk r.block r.off r.len (m.next :: r.tag)).Shown m' := by
  have ho : ∀ i, i < r.len → m.Owns r.block (r.off + i) r.tag := fun i hi => hr _ _ ⟨rfl, Nat.le_add_right _ _, by omega⟩
  obtain ⟨m', h1, h2, h3, _, h5, h6, h7, h8, h9⟩ := Mem.borrow_owned (p := ⟨r.block, r.off, r.tag⟩) (q := q) hf ho
  have hin : ∀ {b o : Nat}, r.holds b o → ∃ s, m.slotAt b o = some s ∧ m'.slotAt b o = some (s.lend (m.next :: r.tag) q) := by
    rintro b o ⟨rfl, h10, h11⟩
    have := h8 (o - r.off) (show o - r.off < r.len by omega)
    simp only [show r.off + (o - r.off) = o by omega] at this
    exact this
  have hout : ∀ {b o : Nat}, ¬ r.holds b o → m'.slotAt b o = m.slotAt b o := by
    intro b o hn
    refine h9 b o ?_
    by_cases hb : b = r.block
    · by_cases h10 : r.off ≤ o
      · exact .inr (.inr (Nat.le_of_not_lt fun h11 => hn ⟨hb.symm, h10, h11⟩))
      · exact .inr (.inl (by show o < r.off; omega))
    · exact .inl hb
  refine ⟨m', h1, h2, h3, funext fun b => funext fun o => h5 b o, h6, ?_, ?_, ?_⟩
  · intro s hs b o hh
    obtain ⟨x, h10, h11, h12⟩ := hs b o hh
    by_cases hr' : r.holds b o
    · obtain ⟨y, h13, h14⟩ := hin hr'
      rw [h10] at h13; cases h13
      refine ⟨_, h14, permOf_cons_some h11, fun e he ha => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact hq
      · exact h12 e he ha
    · exact ⟨x, (hout hr').trans h10, h11, h12⟩
  · rintro hw b o ⟨rfl, h10, h11⟩
    have h10' : r.off ≤ o := h10
    have h11' : o < r.off + r.len := h11
    have := h7 hw (o - r.off) (show o - r.off < r.len by omega)
    simp only [show r.off + (o - r.off) = o by omega] at this
    exact this
  · intro b o hh
    have hh' : r.holds b o := hh
    obtain ⟨y, h13, h14⟩ := hin hh'
    obtain ⟨y', h15, h16, h17⟩ := hr b o hh'
    rw [h13] at h15; cases h15
    refine ⟨_, h14, ?_, fun e he ha => ?_⟩
    · rw [permOf_isSome]; exact List.mem_cons_self
    · rcases List.mem_cons.mp he with rfl | he
      · exact hq
      · rcases List.suffix_cons_iff.mp ha with h18 | h18
        · have h19 := hf _ _ _ h13 e he m.next (by rw [h18]; exact List.mem_cons_self)
          omega
        · exact Mem.child_write_read (h17 e he h18)

theorem lend_works {q : Perm} (hq : (q.child .read).isSome) : ∀ {P : Part} {m : Mem}, m.Fresh → (∀ r ∈ P, r.Ready m) →
    ∃ m', lend q P m = some (relabel m.next P, m') ∧ m'.Fresh ∧ m'.next = m.next + P.length ∧ m'.valAt = m.valAt ∧
      (∀ b, extent m' b = extent m b) ∧ (∀ b o t, m.Owns b o t → m'.Owns b o t) ∧ (∀ s : Region, s.Shown m → s.Shown m') ∧
      ((q.child .write).isSome → ∀ r ∈ relabel m.next P, r.Ready m') ∧ ∀ r ∈ relabel m.next P, r.Shown m'
  | [], m, hf, _ => ⟨m, rfl, hf, rfl, rfl, fun _ => rfl, fun _ _ _ h => h, fun _ h => h, fun _ _ h => (by cases h), fun _ h => (by cases h)⟩
  | r :: P, m, hf, hr => by
    obtain ⟨m₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := lend_one hq hf (hr r List.mem_cons_self)
    obtain ⟨m', g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := lend_works hq (P := P) h2
      (fun s hs b o hh => h5 b o _ (hr s (List.mem_cons_of_mem _ hs) b o hh))
    rw [h3] at g1 g3 g8 g9
    refine ⟨m', by simp only [lend, h1, Option.bind_some, g1, Option.map_some, relabel], g2, by rw [g3, List.length_cons]; omega,
      g4.trans h4, fun b => (g5 b).trans (extent_borrow h1), fun b o t h => g6 b o t (h5 b o t h), fun s h => g7 s (h6 s h), ?_, ?_⟩
    · intro hw s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact fun b o hh => g6 b o _ (h7 hw b o hh)
      · exact g8 hw s hs
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact g7 _ h8
      · exact g9 s hs

end Lend

end Threads
