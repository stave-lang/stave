import Model

open Model

namespace Invariants

inductive Deed where
  | access (a : Access)
  | borrow (p : Ptr) (n : Nat) (q : Perm)
  | alloc (n : Nat)
  | free (p : Ptr)
  | outside (p : Ptr) (v : Nat)
deriving Repr

def deed (m : Mem) : Deed → Option Mem
  | .access a => m.access a
  | .borrow p n q => (m.borrow p n q).map (·.2)
  | .alloc n => some (m.alloc n).2
  | .free p => m.free p
  | .outside p v => m.poke p v

def deeds (m : Mem) : List Deed → Option Mem
  | [] => some m
  | d :: ds => (deed m d).bind (fun m' => deeds m' ds)

def Spares (t : Tag) (b o : Nat) (d : Deed) : Prop :=
  ∀ p v, (d = .access (.write p v) ∨ d = .outside p v) → p.block = b → p.off = o → ¬ Above t p.tag

theorem here_or_other (b o b' o' : Nat) : (b' = b ∧ o' = o) ∨ (b ≠ b' ∨ o ≠ o') := by
  rcases Decidable.em (b' = b) with h | h
  · rcases Decidable.em (o' = o) with h' | h'
    · exact .inl ⟨h, h'⟩
    · exact .inr (.inr (fun e => h' e.symm))
  · exact .inr (.inl (fun e => h e.symm))

theorem slotAt_touch {m : Mem} {b o b' o' : Nat} {s s' s₁ : Slot} (hs : m.slotAt b o = some s)
    (hb : m.slotAt b' o' = some s₁) :
    ((b' = b ∧ o' = o) ∧ s₁ = s ∧ (m.putSlot b' o' s').slotAt b o = some s') ∨
      (m.putSlot b' o' s').slotAt b o = some s := by
  rcases here_or_other b o b' o' with h | h
  · refine .inl ⟨h, ?_⟩
    obtain ⟨rfl, rfl⟩ := h
    rw [hs] at hb
    exact ⟨(Option.some.inj hb).symm, Mem.slotAt_putSlot_same hs⟩
  · exact .inr ((Mem.slotAt_putSlot_other h).trans hs)

theorem putSlot_length {m : Mem} {b o : Nat} {s : Slot} :
    (m.putSlot b o s).blocks.length = m.blocks.length := by simp [Mem.putSlot]

theorem free_length {m m' : Mem} {p : Ptr} (h : m.free p = some m') : m'.blocks.length = m.blocks.length := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; simp
    · cases h

theorem borrowSlots_same_length {p : Ptr} {q : Perm} : ∀ {n : Nat} {m m' : Mem},
    m.borrowSlots p q n = some m' → m'.blocks.length = m.blocks.length
  | 0, m, m', h => by simp only [Mem.borrowSlots, Option.some.injEq] at h; rw [h]
  | n + 1, m, m', h => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · split at h
      · rw [borrowSlots_same_length h, putSlot_length]
      · cases h

theorem borrowSlots_lends {p : Ptr} {q : Perm} {b o : Nat} : ∀ {n : Nat} {m m' : Mem} {s : Slot},
    m.borrowSlots p q n = some m' → m.slotAt b o = some s →
    m'.slotAt b o = some s ∨
      (p.block = b ∧ p.off ≤ o ∧ o < p.off + n ∧ m'.slotAt b o = some ⟨s.val, (m.next :: p.tag, q) :: s.perms⟩)
  | 0, m, m', s, h, hs => by
    simp only [Mem.borrowSlots, Option.some.injEq] at h
    exact .inl (h ▸ hs)
  | n + 1, m, m', s, h, hs => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · rename_i s₁ hs₁
      split at h
      · rcases slotAt_touch (s' := { s₁ with perms := (m.next :: p.tag, q) :: s₁.perms }) hs hs₁ with
          ⟨⟨hb, ho⟩, he, hn⟩ | hn
        · subst he
          rcases borrowSlots_lends h hn with h2 | ⟨_, h3, h4, _⟩
          · exact .inr ⟨hb, by omega, by omega, h2⟩
          · omega
        · rcases borrowSlots_lends h hn with h2 | ⟨h1, h3, h4, h5⟩
          · exact .inl h2
          · exact .inr ⟨h1, h3, by omega, h5⟩
      · cases h

theorem borrow_inv {m m' : Mem} {p p' : Ptr} {n : Nat} {q : Perm} (h : m.borrow p n q = some (p', m')) :
    ∃ m₁, m.borrowSlots p q n = some m₁ ∧ p' = { p with tag := m.next :: p.tag } ∧
      m' = { m₁ with next := m.next + 1 } := by
  unfold Mem.borrow at h
  cases hb : m.borrowSlots p q n with
  | none => rw [hb] at h; cases h
  | some m₁ => rw [hb] at h; cases h; exact ⟨m₁, rfl, rfl, rfl⟩

theorem borrowSlots_next {p : Ptr} {q : Perm} : ∀ {n : Nat} {m m' : Mem},
    m.borrowSlots p q n = some m' → m'.next = m.next
  | 0, m, m', h => by simp only [Mem.borrowSlots, Option.some.injEq] at h; rw [h]
  | n + 1, m, m', h => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · split at h
      · have h' := borrowSlots_next h
        exact h'
      · cases h

theorem borrow_next {m m' : Mem} {p p' : Ptr} {n : Nat} {q : Perm} (h : m.borrow p n q = some (p', m')) :
    m'.next = m.next + 1 := by
  obtain ⟨m₁, _, _, rfl⟩ := borrow_inv h; rfl

theorem borrow_change {m m' : Mem} {p p' : Ptr} {n b o : Nat} {q : Perm} {s : Slot}
    (h : m.borrow p n q = some (p', m')) (hs : m.slotAt b o = some s) :
    m'.slotAt b o = some s ∨
      (p.block = b ∧ p.off ≤ o ∧ o < p.off + n ∧ m'.slotAt b o = some ⟨s.val, (m.next :: p.tag, q) :: s.perms⟩) := by
  obtain ⟨m₁, h1, _, rfl⟩ := borrow_inv h
  exact borrowSlots_lends (m' := m₁) h1 hs

theorem borrowSlots_knows {p : Ptr} {q : Perm} {o : Nat} : ∀ {n : Nat} {m m' : Mem} {s : Slot},
    m.borrowSlots p q n = some m' → m.slotAt p.block o = some s → p.off ≤ o → o < p.off + n →
    ∃ k, (p.tag, k) ∈ s.perms
  | 0, m, m', s, h, hs, h1, h2 => by omega
  | n + 1, m, m', s, h, hs, h1, h2 => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · rename_i s₁ hs₁
      split at h
      · rename_i hc
        rcases Decidable.em (o = p.off + n) with e | e
        · subst e
          rw [hs] at hs₁
          cases hs₁
          exact Mem.permOf_mem hc.1
        · exact borrowSlots_knows h ((Mem.slotAt_putSlot_other (.inr e)).trans hs) h1 (by omega)
      · cases h

theorem borrow_knows {m m' : Mem} {p p' : Ptr} {n o : Nat} {q : Perm} {s : Slot}
    (h : m.borrow p n q = some (p', m')) (hs : m.slotAt p.block o = some s) (h1 : p.off ≤ o) (h2 : o < p.off + n) :
    ∃ k, (p.tag, k) ∈ s.perms := by
  obtain ⟨m₁, h3, _, _⟩ := borrow_inv h
  exact borrowSlots_knows h3 hs h1 h2

theorem write_knows {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') :
    ∃ s k, m.slotAt p.block p.off = some s ∧ (p.tag, k) ∈ s.perms := by
  unfold Mem.write at h
  cases hs : m.slotAt p.block p.off with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    cases ht : s.touch p.tag .write with
    | none => simp [ht] at h
    | some ps =>
      unfold Slot.touch at ht
      split at ht
      · rename_i hc
        obtain ⟨k, hk⟩ := Mem.permOf_mem hc
        exact ⟨s, k, rfl, hk⟩
      · cases ht

theorem borrow_length {m m' : Mem} {p p' : Ptr} {n : Nat} {q : Perm} (h : m.borrow p n q = some (p', m')) :
    m'.blocks.length = m.blocks.length := by
  obtain ⟨m₁, h1, _, rfl⟩ := borrow_inv h
  exact borrowSlots_same_length (m' := m₁) h1

theorem deed_length {m m' : Mem} {d : Deed} (h : deed m d = some m') : m.blocks.length ≤ m'.blocks.length := by
  cases d with
  | access a =>
    cases a with
    | read p =>
      obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s, ps, _, _, _, rfl⟩ := read_inv hr
      exact Nat.le_of_eq putSlot_length.symm
    | write p v =>
      obtain ⟨s, ps, _, _, rfl⟩ := write_inv h
      exact Nat.le_of_eq putSlot_length.symm
  | borrow p n q =>
    obtain ⟨⟨p', m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Nat.le_of_eq (borrow_length hr).symm
  | alloc n => cases h; simp [Mem.alloc]
  | free p => exact Nat.le_of_eq (free_length h).symm
  | outside p v =>
    obtain ⟨s, ps, _, _, rfl⟩ := poke_inv h
    exact Nat.le_of_eq putSlot_length.symm

theorem deed_change {m m' : Mem} {d : Deed} {b o : Nat} {s : Slot} (h : deed m d = some m')
    (hs : m.slotAt b o = some s) :
    (∃ p v ps, (d = .access (.write p v) ∨ d = .outside p v) ∧ p.block = b ∧ p.off = o ∧
      judge p.tag .write s.perms = some ps ∧ m'.slotAt b o = some ⟨some v, ps⟩) ∨
    (∃ p ps, d = .access (.read p) ∧ p.block = b ∧ p.off = o ∧
      judge p.tag .read s.perms = some ps ∧ m'.slotAt b o = some ⟨s.val, ps⟩) ∨
    (∃ p n q, d = .borrow p n q ∧ p.block = b ∧ p.off ≤ o ∧ o < p.off + n ∧
      m'.slotAt b o = some ⟨s.val, (m.next :: p.tag, q) :: s.perms⟩) ∨
    m'.slotAt b o = some s ∨ m'.slotAt b o = none := by
  cases d with
  | access a =>
    cases a with
    | read p =>
      obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s₁, ps, h1, h2, h3, rfl⟩ := read_inv hr
      rcases slotAt_touch (s' := ⟨some v, ps⟩) hs h1 with ⟨⟨hb, ho⟩, rfl, h4⟩ | h4
      · exact .inr (.inl ⟨p, ps, rfl, hb, ho, h3, by rw [h2]; exact h4⟩)
      · exact .inr (.inr (.inr (.inl h4)))
    | write p v =>
      obtain ⟨s₁, ps, h1, h3, rfl⟩ := write_inv h
      rcases slotAt_touch (s' := ⟨some v, ps⟩) hs h1 with ⟨⟨hb, ho⟩, rfl, h4⟩ | h4
      · exact .inl ⟨p, v, ps, .inl rfl, hb, ho, h3, h4⟩
      · exact .inr (.inr (.inr (.inl h4)))
  | borrow p n q =>
    obtain ⟨⟨p', m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases borrow_change hr hs with h1 | ⟨h1, h2, h3, h4⟩
    · exact .inr (.inr (.inr (.inl h1)))
    · exact .inr (.inr (.inl ⟨p, n, q, rfl, h1, h2, h3, h4⟩))
  | alloc n =>
    cases h
    exact .inr (.inr (.inr (.inl ((Mem.alloc_other (Mem.slotAt_lt hs)).trans hs))))
  | free p =>
    rcases Decidable.em (b = p.block) with hb | hb
    · subst hb; exact .inr (.inr (.inr (.inr (Mem.free_gone h))))
    · exact .inr (.inr (.inr (.inl ((Mem.free_other h hb).trans hs))))
  | outside p v =>
    obtain ⟨s₁, ps, h1, h3, rfl⟩ := poke_inv h
    rcases slotAt_touch (s' := ⟨some v, ps⟩) hs h1 with ⟨⟨hb, ho⟩, rfl, h4⟩ | h4
    · exact .inl ⟨p, v, ps, .inr rfl, hb, ho, h3, h4⟩
    · exact .inr (.inr (.inr (.inl h4)))

theorem slotAt_none_cases {m : Mem} {b o : Nat} (h : m.slotAt b o = none) (hb : b < m.blocks.length) :
    ∃ B, m.blocks[b]? = some B ∧ (B.live = false ∨ B.slots.length ≤ o) := by
  unfold Mem.slotAt at h
  rw [List.getElem?_eq_getElem hb] at h
  refine ⟨m.blocks[b], List.getElem?_eq_getElem hb, ?_⟩
  cases hl : m.blocks[b].live with
  | false => exact .inl rfl
  | true =>
    simp only [hl, ite_true] at h
    exact .inr (List.getElem?_eq_none_iff.mp h)

theorem borrowSlots_none {p : Ptr} {q : Perm} {b o : Nat} : ∀ {n : Nat} {m m' : Mem},
    m.borrowSlots p q n = some m' → m.slotAt b o = none → m'.slotAt b o = none
  | 0, m, m', h, hs => by simp only [Mem.borrowSlots, Option.some.injEq] at h; exact h ▸ hs
  | n + 1, m, m', h, hs => by
    simp only [Mem.borrowSlots] at h
    split at h
    · cases h
    · split at h
      · exact borrowSlots_none h (Mem.slotAt_putSlot_none hs)
      · cases h

theorem free_none {m m' : Mem} {p : Ptr} {b o : Nat} (h : m.free p = some m') (hs : m.slotAt b o = none) :
    m'.slotAt b o = none := by
  rcases Decidable.em (b = p.block) with hb | hb
  · subst hb; exact Mem.free_gone h
  · exact (Mem.free_other h hb).trans hs

theorem deed_none {m m' : Mem} {d : Deed} {b o : Nat} (h : deed m d = some m') (hb : b < m.blocks.length)
    (hs : m.slotAt b o = none) : m'.slotAt b o = none := by
  cases d with
  | access a =>
    cases a with
    | read p =>
      obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s₁, ps, h1, h2, h3, rfl⟩ := read_inv hr
      exact Mem.slotAt_putSlot_none hs
    | write p v =>
      obtain ⟨s₁, ps, h1, h3, rfl⟩ := write_inv h
      exact Mem.slotAt_putSlot_none hs
  | borrow p n q =>
    obtain ⟨⟨p', m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨m₂, h1, _, rfl⟩ := borrow_inv hr
    exact borrowSlots_none (m' := m₂) h1 hs
  | alloc n => cases h; exact (Mem.alloc_other hb).trans hs
  | free p => exact free_none h hs
  | outside p v =>
    obtain ⟨s₁, ps, h1, h3, rfl⟩ := poke_inv h
    exact Mem.slotAt_putSlot_none hs

theorem judge_member {t u : Tag} {k : Kind} {p : Perm} : ∀ {ps ps' : Perms}, judge t k ps = some ps' →
    (u, p) ∈ ps → ∃ p', (u, p') ∈ ps' ∧
      ((Above u t ∧ p.child k = some p') ∨ (¬ Above u t ∧ p' = p.foreign k))
  | [], _, _, he => by cases he
  | (a, q) :: rest, ps', h, he => by
    simp only [judge] at h
    cases hr : judge t k rest with
    | none => rw [hr] at h; cases h
    | some r' =>
      rw [hr] at h
      by_cases ha : Above a t
      · simp only [ha, ite_true] at h
        cases hc : q.child k with
        | none => rw [hc] at h; cases h
        | some q' =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          rcases List.mem_cons.mp he with e | he
          · cases e; exact ⟨q', List.mem_cons_self, .inl ⟨ha, hc⟩⟩
          · obtain ⟨p', h1, h2⟩ := judge_member hr he
            exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩
      · simp only [ha, ite_false, Option.some.injEq] at h; subst h
        rcases List.mem_cons.mp he with e | he
        · cases e; exact ⟨p.foreign k, List.mem_cons_self, .inr ⟨ha, rfl⟩⟩
        · obtain ⟨p', h1, h2⟩ := judge_member hr he
          exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩

theorem permOf_member {ps : Perms} {t : Tag} {k : Perm} (h : permOf ps t = some k) : (t, k) ∈ ps := by
  unfold permOf at h
  cases hf : ps.find? (fun e => e.1 = t) with
  | none => simp [hf] at h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have h1 : e.1 = t := by simpa using List.find?_some hf
    subst h1; subst h
    exact List.mem_of_find?_eq_some hf

end Invariants
