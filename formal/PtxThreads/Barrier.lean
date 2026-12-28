import PtxThreads.Bytes

namespace PtxThreads

variable {n : Nat} {Loc Byte Key W A : Type}

namespace Core

variable {C : Core n Loc Byte Key W A}

theorem run_app {K : Machine n} {b c d : Block K} {ks ls : List (Lab n)} (h1 : Run K b ks c) (h2 : Run K c ls d) :
    Run K b (ks ++ ls) d := by
  induction h1 with
  | nil => exact h2
  | cons s _ ih => exact .cons s (ih h2)

theorem ended_stays {K : Machine n} {b c : Block K} {ks : List (Lab n)} (h : Run K b ks c) {j : Fin n}
    (hj : b.thr j = none) : c.thr j = none := by
  induction h with
  | nil => exact hj
  | cons s _ ih => exact ih ((step_other s (fun hin => in_live s hin hj)).trans hj)

theorem met {b b' : Block C.machine} {a : Lab n} (s : Step C.machine b a b') {i : Fin n} {l : C.L}
    {r : Req n Key W} (t : b.thr i = some l) (v : C.view l = .ask r) (hin : In b a i) :
    r.who i = true ∧ C.Fits r.who (only r.who b.thr) ∧
      ∀ j l', r.who j = true → b.thr j = some l' →
        ∃ r', C.view l' = .ask r' ∧ r'.who = r.who ∧ r'.clear = r.clear ∧ r'.key = r.key := by
  cases s with
  | own t' s' o =>
    cases hin
    have e := t.symm.trans t'
    cases Option.some.inj e
    rw [stand_go, v] at s'; cases s'
  | fin t' s' =>
    cases hin
    have e := t.symm.trans t'
    cases Option.some.inj e
    rw [stand_fin, v] at s'; cases s'
  | @meet k lk who c g t' s' w hr hg =>
    obtain ⟨lk', who', c', e1, e2, e3⟩ := hin
    have e := t'.symm.trans e1
    cases Option.some.inj e
    have e4 := s'.symm.trans e2
    injection e4 with e4 e5
    subst e4 e5
    have wi := (alive_iff.1 e3).1
    obtain ⟨r1, v1, w1, c1⟩ := stand_meet.1 (hr i l wi t)
    have e6 := v.symm.trans v1
    injection e6 with e6
    subst e6 w1
    have fits : C.Fits r.who (only r.who b.thr) := by
      have hg' : C.meet r.who (only r.who b.thr) = some g := hg
      unfold meet at hg'
      split at hg'
      · assumption
      · cases hg'
    refine ⟨wi, fits, fun j l' wj tj => ?_⟩
    obtain ⟨r2, v2, w2, c2⟩ := stand_meet.1 (hr j l' wj tj)
    refine ⟨r2, v2, w2, c2.trans c1.symm, ?_⟩
    exact fits.1 j i l' l r2 r ((over_same wj).trans tj) ((over_same wi).trans t) v2 v

def Unlike (r r' : Req n Key W) : Prop := r'.who ≠ r.who ∨ r'.clear ≠ r.clear ∨ r'.key ≠ r.key

theorem waits_elsewhere {b c : Block C.machine} {ks : List (Lab n)} (h : Run C.machine b ks c)
    {i j : Fin n} {l l' : C.L} {r r' : Req n Key W} (ti : b.thr i = some l) (vi : C.view l = .ask r)
    (tj : b.thr j = some l') (vj : C.view l' = .ask r') (hj : r.who j = true) (hi : r'.who i = true)
    (hu : Unlike r r') : c.thr i = some l ∧ c.thr j = some l' := by
  induction h with
  | nil => exact ⟨ti, tj⟩
  | cons s _ ih =>
    refine ih ((step_other s ?_).trans ti) ((step_other s ?_).trans tj)
    · intro hin
      obtain ⟨_, _, hall⟩ := met s ti vi hin
      obtain ⟨r2, v2, w2, c2, k2⟩ := hall j l' hj tj
      cases vj.symm.trans v2
      rcases hu with h | h | h
      · exact h w2
      · exact h c2
      · exact h k2
    · intro hin
      obtain ⟨_, _, hall⟩ := met s tj vj hin
      obtain ⟨r2, v2, w2, c2, k2⟩ := hall i l hi ti
      cases vi.symm.trans v2
      rcases hu with h | h | h
      · exact h w2.symm
      · exact h c2.symm
      · exact h k2.symm

theorem waits_for_ended {b c : Block C.machine} {ks : List (Lab n)} (h : Run C.machine b ks c)
    {i j : Fin n} {l : C.L} {r : Req n Key W} (ti : b.thr i = some l)
    (vi : C.view l = .ask r) (hold : C.exits r.key = .hold) (hj : r.who j = true) (tj : b.thr j = none) : c.thr i = some l := by
  induction h with
  | nil => exact ti
  | cons s r1 ih =>
    refine ih ((step_other s ?_).trans ti) (ended_stays (.cons s .nil) tj)
    intro hin
    obtain ⟨wi, fits, _⟩ := met s ti vi hin
    exact fits.2.2 i l r ((over_same wi).trans ti) vi hold j hj ((over_same hj).trans tj)

theorem not_final {c : Block C.machine} {i : Fin n} {l : C.L} (hc : c.thr i = some l) : ¬ Final c := by
  intro hf; rw [hf i] at hc; cases hc

theorem meets {b : Block C.machine} {i : Fin n} {l : C.L} {r : Req n Key W} (ti : b.thr i = some l)
    (vi : C.view l = .ask r) (wi : r.who i = true)
    (hall : ∀ j l', r.who j = true → b.thr j = some l' →
      ∃ r', C.view l' = .ask r' ∧ r'.who = r.who ∧ r'.clear = r.clear ∧ r'.key = r.key)
    (hg : ∀ j l', r.who j = true → b.thr j = some l' → C.gives (only r.who b.thr) j ≠ none)
    (he : C.exits r.key = .free ∨ ∀ j, r.who j = true → b.thr j ≠ none) :
    Step C.machine b (.meet i)
      ⟨over (alive r.who b.thr) (C.gives (only r.who b.thr)) b.thr, b.mem⟩ := by
  have mem : ∀ j l', only r.who b.thr j = some l' → r.who j = true ∧ b.thr j = some l' := by
    intro j l' h
    cases wj : r.who j
    · simp [only, over, wj] at h
    · exact ⟨rfl, by simpa [only, over, wj] using h⟩
  refine .meet ti (stand_meet.2 ⟨r, vi, rfl, rfl⟩) wi ?_ ?_
  · intro j l' wj tj
    obtain ⟨r', v, w, c, _⟩ := hall j l' wj tj
    exact stand_meet.2 ⟨r', v, w, c⟩
  · have fits : C.Fits r.who (only r.who b.thr) := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y lx ly rx ry hx hy vx vy
        obtain ⟨wx, tx⟩ := mem x lx hx
        obtain ⟨wy, ty⟩ := mem y ly hy
        obtain ⟨r1, v1, _, _, k1⟩ := hall x lx wx tx
        obtain ⟨r2, v2, _, _, k2⟩ := hall y ly wy ty
        cases vx.symm.trans v1
        cases vy.symm.trans v2
        exact k1.trans k2.symm
      · intro j l' h
        obtain ⟨wj, tj⟩ := mem j l' h
        exact hg j l' wj tj
      · intro x lx rx hx vx h j wj
        obtain ⟨wx, tx⟩ := mem x lx hx
        obtain ⟨r1, v1, _, _, k1⟩ := hall x lx wx tx
        cases vx.symm.trans v1
        rw [k1] at h
        rcases he with he | he
        · rw [he] at h; cases h
        · exact fun e => he j wj ((over_same wj).symm.trans e)
    show C.meet r.who (only r.who b.thr) = _
    unfold meet
    exact ite_eq_left fits

end Core

end PtxThreads
