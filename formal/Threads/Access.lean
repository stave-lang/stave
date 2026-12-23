import Model

open Model

namespace Threads

abbrev Vals := Nat → Nat → Option Nat

def put (f : Vals) (p : Ptr) (v : Nat) : Vals := fun b o => if b = p.block ∧ o = p.off then some v else f b o

theorem place_ne {b o b' o' : Nat} (h : ¬ (b' = b ∧ o' = o)) : b' ≠ b ∨ o' ≠ o := by
  rcases Decidable.em (b' = b) with e | e
  · exact .inr (fun g => h ⟨e, g⟩)
  · exact .inl e

theorem read_other {m m' : Mem} {p : Ptr} {v b o : Nat} (h : m.read p = some (v, m'))
    (hn : ¬ (b = p.block ∧ o = p.off)) : m'.slotAt b o = m.slotAt b o := by
  obtain ⟨s, ps, _, _, _, rfl⟩ := read_inv h
  exact Mem.slotAt_putSlot_other (place_ne hn)

theorem write_other {m m' : Mem} {p : Ptr} {v b o : Nat} (h : m.write p v = some m')
    (hn : ¬ (b = p.block ∧ o = p.off)) : m'.slotAt b o = m.slotAt b o := by
  obtain ⟨s, ps, _, _, rfl⟩ := write_inv h
  exact Mem.slotAt_putSlot_other (place_ne hn)

theorem read_vals {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) : m'.valAt = m.valAt := by
  funext b o
  by_cases hn : b = p.block ∧ o = p.off
  · obtain ⟨s, ps, hs, hv, _, rfl⟩ := read_inv h
    obtain ⟨rfl, rfl⟩ := hn
    simp [Mem.valAt, Mem.slotAt_putSlot_same hs, hs, hv]
  · simp [Mem.valAt, read_other h hn]

theorem read_gives {m m' : Mem} {p : Ptr} {v : Nat} (h : m.read p = some (v, m')) :
    m.valAt p.block p.off = some v := by
  obtain ⟨s, ps, hs, hv, _, _⟩ := read_inv h
  simp [Mem.valAt, hs, hv]

theorem write_vals {m m' : Mem} {p : Ptr} {v : Nat} (h : m.write p v = some m') : m'.valAt = put m.valAt p v := by
  funext b o
  unfold put
  by_cases hn : b = p.block ∧ o = p.off
  · obtain ⟨s, ps, hs, _, rfl⟩ := write_inv h
    obtain ⟨rfl, rfl⟩ := hn
    simp [Mem.valAt, Mem.slotAt_putSlot_same hs]
  · simp [Mem.valAt, write_other h hn, hn]

theorem judge_tags {t : Tag} {k : Kind} : ∀ {ps ps' : Perms}, judge t k ps = some ps' →
    ps'.map (·.1) = ps.map (·.1)
  | [], ps', h => by simp only [judge, Option.some.injEq] at h; subst h; rfl
  | (a, p) :: rest, ps', h => by
    simp only [judge] at h
    cases hr : judge t k rest with
    | none => rw [hr] at h; cases h
    | some r' =>
      rw [hr] at h
      by_cases ha : Above a t
      · simp only [ha, ite_true] at h
        cases hc : p.child k with
        | none => rw [hc] at h; cases h
        | some q =>
          rw [hc] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          simp [judge_tags hr]
      · simp only [ha, ite_false, Option.some.injEq] at h; subst h
        simp [judge_tags hr]

theorem permOf_isSome {ps : Perms} {t : Tag} : (permOf ps t).isSome ↔ t ∈ ps.map (·.1) := by
  simp [permOf, List.find?_isSome]

def Holds (s : Slot) (t : Tag) : Prop :=
  (permOf s.perms t).isSome ∧ ∀ e ∈ s.perms, Above e.1 t → (e.2.child .write).isSome

theorem holds_judge {s : Slot} {t u : Tag} {k : Kind} {ps : Perms} {v : Option Nat} (h : Holds s t)
    (hj : judge u k s.perms = some ps) (ha : Above t u) : Holds ⟨v, ps⟩ t := by
  refine ⟨?_, ?_⟩
  · rw [permOf_isSome, judge_tags hj, ← permOf_isSome]; exact h.1
  · intro e' he' hab
    obtain ⟨e, he, h1, h2⟩ := judge_mem hj e' he'
    rw [← h1] at hab
    rcases h2 with ⟨_, hc⟩ | ⟨hn, _⟩
    · exact Mem.child_keeps (h.2 e he hab) hc
    · exact absurd (hab.trans ha) hn

theorem owns_read {m m' : Mem} {p : Ptr} {v b o : Nat} {t : Tag} (h : m.Owns b o t) (hr : m.read p = some (v, m'))
    (ha : b = p.block → o = p.off → Above t p.tag) : m'.Owns b o t := by
  by_cases hn : b = p.block ∧ o = p.off
  · obtain ⟨s, ps, hs, _, hj, rfl⟩ := read_inv hr
    obtain ⟨s', hs', h'⟩ := h
    obtain ⟨rfl, rfl⟩ := hn
    rw [hs] at hs'; cases hs'
    exact ⟨_, Mem.slotAt_putSlot_same hs, holds_judge h' hj (ha rfl rfl)⟩
  · exact h.of_slot (read_other hr hn)

theorem owns_write {m m' : Mem} {p : Ptr} {v b o : Nat} {t : Tag} (h : m.Owns b o t) (hr : m.write p v = some m')
    (ha : b = p.block → o = p.off → Above t p.tag) : m'.Owns b o t := by
  by_cases hn : b = p.block ∧ o = p.off
  · obtain ⟨s, ps, hs, hj, rfl⟩ := write_inv hr
    obtain ⟨s', hs', h'⟩ := h
    obtain ⟨rfl, rfl⟩ := hn
    rw [hs] at hs'; cases hs'
    exact ⟨_, Mem.slotAt_putSlot_same hs, holds_judge h' hj (ha rfl rfl)⟩
  · exact h.of_slot (write_other hr hn)

end Threads
