import PtxThreads.Kernel

namespace PtxThreads.Kernel

open Ptx

def grid (blocks size : Nat) (rule : Exits) : Layout (blocks * size) where
  block i := i.val / size
  warp i := i.val / size * (size / 32 + 1) + i.val % size / 32
  lane i := i.val % size % 32
  size := size
  rule := rule
  low _ := Nat.mod_lt _ (by decide)
  within := by
    intro i j h
    have hs : 0 < size := by
      rcases Nat.eq_zero_or_pos size with e | e
      · subst e; exact absurd i.isLt (by simp)
      · exact e
    have li := Nat.div_le_div_right (c := 32) (Nat.le_of_lt (Nat.mod_lt i.val hs))
    have lj := Nat.div_le_div_right (c := 32) (Nat.le_of_lt (Nat.mod_lt j.val hs))
    exact (pair_inj (by omega) (by omega) h).2
  single := by
    intro i j h h'
    have hs : 0 < size := by
      rcases Nat.eq_zero_or_pos size with e | e
      · subst e; exact absurd i.isLt (by simp)
      · exact e
    have li := Nat.div_le_div_right (c := 32) (Nat.le_of_lt (Nat.mod_lt i.val hs))
    have lj := Nat.div_le_div_right (c := 32) (Nat.le_of_lt (Nat.mod_lt j.val hs))
    obtain ⟨e1, e2⟩ := pair_inj (by omega) (by omega) h
    have e3 : i.val % size = j.val % size := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod i.val size, ← Nat.div_add_mod j.val size, e2, e3])

namespace Layout

variable {n : Nat} (Y : Layout n)

def At (e : Env) (b : Block (Y.core e).machine) (i : Fin n) (q : Ask) : Prop :=
  ∃ l : Fin n × Thread, b.thr i = some l ∧ l.1 = i ∧ ∃ s, step e (on l.2 dummy) = .ask q s

theorem at_view {e : Env} {l : Fin n × Thread} {q : Ask} {s : State} {r : Req n Key Ask}
    (h : step e (on l.2 dummy) = .ask q s) (hr : Y.coop l.1 l.2 q = some r) : (Y.core e).view l = .ask r :=
  (Y.view_ask dummy).2 ⟨q, s, h, hr⟩

theorem two_barriers {e : Env} {b c : Block (Y.core e).machine} {ks : List (Lab n)}
    (h : Run (Y.core e).machine b ks c) {i j : Fin n} {t u : Thread} {x y : BitVec 32} {s s' : State}
    (ti : b.thr i = some (i, t)) (tj : b.thr j = some (j, u)) (hb : Y.block j = Y.block i)
    (hi : step e (on t dummy) = .ask (.barSync x none) s) (hj : step e (on u dummy) = .ask (.barSync y none) s')
    (ne : (t.fn.head.name, t.pc, x) ≠ (u.fn.head.name, u.pc, y)) : ¬ Final c := by
  have vi := Y.at_view (l := (i, t)) (r := ⟨Y.blockOf i, true, .bar t.fn.head.name t.pc x, .barSync x none⟩) hi rfl
  have vj := Y.at_view (l := (j, u)) (r := ⟨Y.blockOf j, true, .bar u.fn.head.name u.pc y, .barSync y none⟩) hj rfl
  refine Core.not_final (Core.waits_elsewhere h ti vi tj vj ?_ ?_ (.inr (.inr ?_))).1
  · simp [blockOf, hb]
  · simp [blockOf, hb]
  · intro hk
    injection hk with h1 h2 h3
    exact ne (by rw [h1, h2, h3])

theorem barrier_held {e : Env} {b c : Block (Y.core e).machine} {ks : List (Lab n)}
    (h : Run (Y.core e).machine b ks c) (hold : Y.rule = .hold) {i j : Fin n} {t : Thread} {x : BitVec 32} {s : State}
    (ti : b.thr i = some (i, t)) (tj : b.thr j = none) (hb : Y.block j = Y.block i)
    (hi : step e (on t dummy) = .ask (.barSync x none) s) : ¬ Final c := by
  have vi := Y.at_view (l := (i, t)) (r := ⟨Y.blockOf i, true, .bar t.fn.head.name t.pc x, .barSync x none⟩) hi rfl
  exact Core.not_final (Core.waits_for_ended h ti vi hold (by simp [blockOf, hb]) tj)

theorem barrier_released {e : Env} {b : Block (Y.core e).machine} (free : Y.rule = .free) {i : Fin n} {t : Thread}
    {x : BitVec 32} {s : State} (ti : b.thr i = some (i, t)) (hi : step e (on t dummy) = .ask (.barSync x none) s)
    (rest : ∀ j, j ≠ i → Y.block j = Y.block i → b.thr j = none) : ∃ c, Step (Y.core e).machine b (.meet i) c := by
  have vi := Y.at_view (l := (i, t)) (r := ⟨Y.blockOf i, true, .bar t.fn.head.name t.pc x, .barSync x none⟩) hi rfl
  have alone : ∀ j l', Y.blockOf i j = true → b.thr j = some l' → j = i ∧ l' = (i, t) := by
    intro j l' hj tj
    rcases Classical.em (j = i) with e | e
    · subst e; exact ⟨rfl, Option.some.inj (tj.symm.trans ti)⟩
    · rw [rest j e (by simpa [blockOf] using hj)] at tj; cases tj
  refine ⟨_, Core.meets ti vi (by simp [blockOf]) ?_ ?_ (.inl free)⟩
  · intro j l' hj tj
    obtain ⟨rfl, rfl⟩ := alone j l' hj tj
    exact ⟨_, vi, rfl, rfl, rfl⟩
  · intro j l' hj tj
    obtain ⟨rfl, rfl⟩ := alone j l' hj tj
    have hf : only (Y.blockOf j) b.thr j = some (j, t) := (over_same hj).trans tj
    have hg := Core.gives_ask (C := Y.core e) hf vi
    have ht : ((Y.core e).answer (.bar t.fn.head.name t.pc x) ((Y.core e).words (only (Y.blockOf j) b.thr)) j).bind
        ((Y.core e).take (j, t)) = take e (j, t) .ok := rfl
    intro h
    have h' := (hg.trans ht).symm.trans h
    simp only [take, hi] at h'
    cases h'

end Layout

end PtxThreads.Kernel
