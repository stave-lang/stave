import Buffers.Defs

namespace Buffers

theorem takeN_some {a a' : Arena} {al total o : Nat} (h : takeN a al total = some (o, a')) :
    o = a.used + pad a al ∧ a' = { a with used := a.used + pad a al + total } ∧ pad a al ≤ a.cap - a.used ∧
      total ≤ a.cap - a.used - pad a al := by
  unfold takeN at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, by omega, by omega⟩

theorem takeN_accepts (a : Arena) (al total : Nat) :
    takeN a al total = some (a.used + pad a al, { a with used := a.used + pad a al + total }) ↔
      pad a al + total ≤ a.cap - a.used := by
  constructor
  · intro h
    obtain ⟨_, _, h1, h2⟩ := takeN_some h
    omega
  · intro h
    unfold takeN
    rw [ite_eq_right (by omega)]

theorem takeN_refuses (a : Arena) (al total : Nat) :
    takeN a al total = none ↔ a.cap - a.used < pad a al + total := by
  constructor
  · intro h
    refine Nat.lt_of_not_le (fun hn => ?_)
    rw [(takeN_accepts a al total).mpr hn] at h
    cases h
  · intro h
    cases ht : takeN a al total with
    | none => rfl
    | some r => obtain ⟨_, _, h1, h2⟩ := takeN_some (o := r.1) (a' := r.2) ht; omega

theorem takeN_bounds {a a' : Arena} (hu : a.used ≤ a.cap) {al total o : Nat} (h : takeN a al total = some (o, a')) :
    a.used ≤ o ∧ a'.used = o + total ∧ a'.used ≤ a'.cap ∧ a'.cap = a.cap ∧ a'.base = a.base := by
  obtain ⟨rfl, rfl, h1, h2⟩ := takeN_some h
  exact ⟨by omega, rfl, by simp only; omega, rfl, rfl⟩

theorem takes_grow {a : Arena} (h : a.used ≤ a.cap) (rs : List (Nat × Nat)) :
    (∀ q ∈ (takes a rs).1, a.used ≤ q.1 ∧ q.1 + q.2 ≤ (takes a rs).2.used) ∧ a.used ≤ (takes a rs).2.used ∧
      (takes a rs).2.used ≤ a.cap ∧ (takes a rs).2.cap = a.cap := by
  induction rs generalizing a with
  | nil => exact ⟨by simp [takes], Nat.le_refl _, h, rfl⟩
  | cons r rs ih =>
    obtain ⟨al, total⟩ := r
    unfold takes
    cases ht : takeN a al total with
    | none => exact ih h
    | some r =>
      obtain ⟨o, a'⟩ := r
      obtain ⟨h1, h2, h3, h4, _⟩ := takeN_bounds h ht
      obtain ⟨g1, g2, g3, g4⟩ := ih h3
      refine ⟨fun q hq => ?_, by simp only; omega, by simp only; omega, by simp only; omega⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨h1, by simp only; omega⟩
      · have := g1 q hq; exact ⟨by omega, this.2⟩

theorem takes_inside {a : Arena} (h : a.used ≤ a.cap) (rs : List (Nat × Nat)) :
    ∀ q ∈ (takes a rs).1, a.used ≤ q.1 ∧ q.1 + q.2 ≤ a.cap := by
  intro q hq
  obtain ⟨h1, _, h3, _⟩ := takes_grow h rs
  have := h1 q hq
  exact ⟨this.1, by omega⟩

theorem takes_apart {a : Arena} (h : a.used ≤ a.cap) (rs : List (Nat × Nat)) :
    (takes a rs).1.Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  induction rs generalizing a with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    obtain ⟨al, total⟩ := r
    unfold takes
    cases ht : takeN a al total with
    | none => exact ih h
    | some r =>
      obtain ⟨o, a'⟩ := r
      obtain ⟨h1, h2, h3, _, _⟩ := takeN_bounds h ht
      refine List.Pairwise.cons (fun q hq => ?_) (ih h3)
      have := (takes_inside h3 rs q hq).1
      simp only; omega

theorem pad_aligned (s al : Nat) (hal : 0 < al) : (s + (al - s % al) % al) % al = 0 := by
  have h1 := Nat.mod_lt s hal
  rcases Nat.eq_zero_or_pos (s % al) with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h
  · rw [Nat.mod_eq_of_lt (by omega : al - s % al < al)]
    have h2 := Nat.div_add_mod s al
    have h3 : s + (al - s % al) = al * (s / al) + al := by omega
    rw [h3, Nat.add_mod_right, Nat.mul_mod_right]

theorem takeN_aligned {a a' : Arena} {al total o : Nat} (hal : 0 < al) (h : takeN a al total = some (o, a')) :
    (a.base + o) % al = 0 := by
  obtain ⟨rfl, _, _, _⟩ := takeN_some h
  rw [← Nat.add_assoc]
  exact pad_aligned _ _ hal

theorem takes_aligned {a : Arena} (rs : List (Nat × Nat)) (hal : ∀ r ∈ rs, 0 < r.1) :
    ∀ q ∈ (takes a rs).1, ∃ r ∈ rs, q.2 = r.2 ∧ (a.base + q.1) % r.1 = 0 := by
  induction rs generalizing a with
  | nil => simp [takes]
  | cons r rs ih =>
    obtain ⟨al, total⟩ := r
    unfold takes
    cases ht : takeN a al total with
    | none =>
      intro q hq
      obtain ⟨r, hr, h1⟩ := ih (fun r hr => hal r (List.mem_cons_of_mem _ hr)) q hq
      exact ⟨r, List.mem_cons_of_mem _ hr, h1⟩
    | some r =>
      obtain ⟨o, a'⟩ := r
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨_, List.mem_cons_self, rfl, takeN_aligned (hal _ List.mem_cons_self) ht⟩
      · obtain ⟨r, hr, h1, h2⟩ := ih (fun r hr => hal r (List.mem_cons_of_mem _ hr)) q hq
        have hb : a'.base = a.base := by rw [(takeN_some ht).2.1]
        exact ⟨r, List.mem_cons_of_mem _ hr, h1, by rw [← hb]; exact h2⟩

end Buffers
