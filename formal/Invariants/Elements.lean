import Invariants.Reload

open Model

namespace Invariants

def AllBelow (m : Mem) (b lo len n : Nat) : Prop :=
  ∀ i, i < len → ∀ v, m.valAt b (lo + i) = some v → v < n

theorem load_below {m m' : Mem} {p : Ptr} {b lo len n v : Nat} (h : AllBelow m b lo len n)
    (hr : m.read p = some (v, m')) (hb : p.block = b) (hl : lo ≤ p.off) (hu : p.off < lo + len) : v < n := by
  obtain ⟨s, ps, hs, hv, _, _⟩ := read_inv hr
  refine h (p.off - lo) (by omega) v ?_
  rw [show lo + (p.off - lo) = p.off by omega, ← hb, Mem.valAt, hs]
  exact hv

theorem valAt_slot {m : Mem} {b o v : Nat} (h : m.valAt b o = some v) :
    ∃ s, m.slotAt b o = some s ∧ s.val = some v := Option.bind_eq_some_iff.mp h

theorem alloc_slot_empty {m : Mem} {n b o : Nat} {s : Slot} (h : (m.alloc n).2.slotAt b o = some s)
    (hs : m.slotAt b o = none) : s.val = none := by
  rcases Mem.slotAt_alloc_cases h with h | ⟨_, _, rfl⟩
  · rw [hs] at h; cases h
  · rfl

theorem deed_new_slot {m m' : Mem} {d : Deed} {b o : Nat} {s : Slot} (h : deed m d = some m')
    (hs : m.slotAt b o = none) (hs' : m'.slotAt b o = some s) : s.val = none := by
  rcases Nat.lt_or_ge b m.blocks.length with hb | hb
  · rw [deed_none h hb hs] at hs'; cases hs'
  · cases d with
    | alloc n => cases h; exact alloc_slot_empty hs' hs
    | access a =>
      cases a with
      | read p =>
        obtain ⟨⟨v, m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨s₁, ps, _, _, _, rfl⟩ := read_inv hr
        have := Mem.slotAt_lt hs'; rw [putSlot_length] at this; omega
      | write p v =>
        obtain ⟨s₁, ps, _, _, rfl⟩ := write_inv h
        have := Mem.slotAt_lt hs'; rw [putSlot_length] at this; omega
    | borrow p n q =>
      obtain ⟨⟨p', m₁⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      have := Mem.slotAt_lt hs'; rw [borrow_length hr] at this; omega
    | free p => have := Mem.slotAt_lt hs'; rw [free_length h] at this; omega
    | outside p v =>
      obtain ⟨s₁, ps, _, _, rfl⟩ := poke_inv h
      have := Mem.slotAt_lt hs'; rw [putSlot_length] at this; omega

theorem deed_value {m m' : Mem} {d : Deed} {b o v : Nat} (h : deed m d = some m') (hv : m'.valAt b o = some v) :
    m.valAt b o = some v ∨
      ∃ p, (d = .access (.write p v) ∨ d = .outside p v) ∧ p.block = b ∧ p.off = o := by
  obtain ⟨s', hs', hv'⟩ := valAt_slot hv
  cases hs : m.slotAt b o with
  | none => rw [deed_new_slot h hs hs'] at hv'; cases hv'
  | some s =>
    have hold : s.val = some v → m.valAt b o = some v := fun g => by rw [Mem.valAt, hs]; exact g
    rcases deed_change h hs with ⟨p, w, ps, h1, h2, h3, _, h5⟩ | ⟨p, ps, _, _, _, _, h5⟩ |
        ⟨p, n, q, _, _, _, _, h5⟩ | h5 | h5 <;> rw [hs'] at h5 <;> cases h5
    · cases hv'; exact .inr ⟨p, h1, h2, h3⟩
    · exact .inl (hold hv')
    · exact .inl (hold hv')
    · exact .inl (hold hv')

theorem deed_keeps_below_anywhere {m m' : Mem} {d : Deed} {b lo len n : Nat} (h : AllBelow m b lo len n)
    (hd : deed m d = some m')
    (hw : ∀ p v, (d = .access (.write p v) ∨ d = .outside p v) → p.block = b → lo ≤ p.off → p.off < lo + len →
      v < n) : AllBelow m' b lo len n := by
  intro i hi v hv
  rcases deed_value hd hv with h1 | ⟨p, h1, h2, h3⟩
  · exact h i hi v h1
  · exact hw p v h1 h2 (by omega) (by omega)

theorem deed_keeps_below {m m' : Mem} {d : Deed} {b lo len n : Nat} (h : AllBelow m b lo len n)
    (hd : deed m d = some m')
    (hw : ∀ p v, (d = .access (.write p v) ∨ d = .outside p v) → p.block = b → lo ≤ p.off → p.off < lo + len → v < n)
    (hn : b < m.blocks.length) : AllBelow m' b lo len n := by
  have _ := hn
  exact deed_keeps_below_anywhere h hd hw

theorem deeds_keep_below {b lo len n : Nat} : ∀ {ds : List Deed} {m m' : Mem}, AllBelow m b lo len n →
    deeds m ds = some m' →
    (∀ d ∈ ds, ∀ p v, (d = .access (.write p v) ∨ d = .outside p v) → p.block = b → lo ≤ p.off →
      p.off < lo + len → v < n) → AllBelow m' b lo len n
  | [], m, m', h, hd, _ => by cases hd; exact h
  | d :: ds, m, m', h, hd, hw => by
    obtain ⟨m₁, h1, h2⟩ := Option.bind_eq_some_iff.mp hd
    exact deeds_keep_below (deed_keeps_below_anywhere h h1 (hw d List.mem_cons_self)) h2
      (fun d' hd' => hw d' (List.mem_cons_of_mem _ hd'))

theorem below_grows {m : Mem} {b lo len n n' : Nat} (h : AllBelow m b lo len n) (hn : n ≤ n') :
    AllBelow m b lo len n' := fun i hi v hv => Nat.lt_of_lt_of_le (h i hi v hv) hn

theorem below_append {m : Mem} {b lo len n v : Nat} (h : AllBelow m b lo len n)
    (hv : m.valAt b (lo + len) = some v) (hn : v < n) : AllBelow m b lo (len + 1) n := by
  intro i hi w hw
  rcases Nat.lt_or_ge i len with g | g
  · exact h i g w hw
  · rw [show i = len by omega, hv] at hw
    cases hw; exact hn

theorem below_empty {m : Mem} {b lo n : Nat} : AllBelow m b lo 0 n := fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem below_prefix {m : Mem} {b lo len len' n : Nat} (h : AllBelow m b lo len n) (hl : len' ≤ len) :
    AllBelow m b lo len' n := fun i hi => h i (Nat.lt_of_lt_of_le hi hl)

theorem below_part {m : Mem} {b lo len n k len' : Nat} (h : AllBelow m b lo len n) (hl : k + len' ≤ len) :
    AllBelow m b (lo + k) len' n := fun i hi v hv =>
  h (k + i) (by omega) v (by rw [← Nat.add_assoc]; exact hv)

def tableMem : Mem := ⟨[⟨true, [⟨some 0, [([0], .active)]⟩, ⟨some 1, [([0], .active)]⟩, ⟨none, [([0], .active)]⟩]⟩], 1⟩

theorem tableMem_below : AllBelow tableMem 0 0 3 2 := by
  intro i hi v hv
  match i, hi with
  | 0, _ => cases hv; decide
  | 1, _ => cases hv; decide
  | 2, _ => cases hv

theorem below_shrunk_fails : ∃ (m : Mem) (b lo len n n' : Nat), AllBelow m b lo len n ∧ n' < n ∧
    ¬ AllBelow m b lo len n' :=
  ⟨tableMem, 0, 0, 3, 2, 1, tableMem_below, by decide, fun h => absurd (h 1 (by decide) 1 rfl) (by decide)⟩

end Invariants
