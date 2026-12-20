import Checked.IR

/-!
# Paths and dominance

Dominance is the path notion: `Dom bs d b` when every CFG path from block 0 to `b` passes
through `d`. The checker's certificate is only shown to imply it (`Checked.CxFacts`).
-/

namespace Checked

section
variable (bs : List Block)

def Edge (u v : Nat) : Prop := u < bs.length ∧ v ∈ (blockAt bs u).term.succs

/-- A path from block 0 to `b`, newest block first. -/
inductive PathTo : Nat → List Nat → Prop
  | start : PathTo 0 [0]
  | step {u v p} : PathTo u p → Edge bs u v → PathTo v (v :: p)

def Reachable (b : Nat) : Prop := ∃ p, PathTo bs b p

def Dom (d b : Nat) : Prop := ∀ p, PathTo bs b p → d ∈ p
end

variable {bs : List Block}

theorem PathTo.head_mem {b : Nat} {p : List Nat} (h : PathTo bs b p) : b ∈ p := by
  cases h <;> simp

theorem PathTo.ne_nil {b : Nat} {p : List Nat} (h : PathTo bs b p) : p ≠ [] := by
  cases h <;> simp

/-- A block on a path has a path that is a suffix, on which it occurs only at the head. -/
theorem PathTo.suffix {b x : Nat} {p : List Nat} (h : PathTo bs b p) (hx : x ∈ p) :
    ∃ l q, p = l ++ q ∧ PathTo bs x q ∧ x ∉ q.tail := by
  induction h with
  | start =>
    simp at hx; subst hx
    exact ⟨[], [0], rfl, .start, by simp⟩
  | @step u v p hp he ih =>
    by_cases hm : x ∈ p
    · obtain ⟨l, q, e, hq, hn⟩ := ih hm
      exact ⟨v :: l, q, by simp [e], hq, hn⟩
    · simp at hx
      rcases hx with hx | hx
      · subst hx; exact ⟨[], x :: p, rfl, .step hp he, by simpa using hm⟩
      · exact absurd hx hm

theorem PathTo.reachable_of_mem {b x : Nat} {p : List Nat} (h : PathTo bs b p) (hx : x ∈ p) :
    Reachable bs x := by
  obtain ⟨_, q, _, hq, _⟩ := h.suffix hx
  exact ⟨q, hq⟩

theorem Reachable.zero (_hne : bs ≠ []) : Reachable bs 0 := ⟨[0], .start⟩

theorem Reachable.step {u v : Nat} (h : Reachable bs u) (he : Edge bs u v) : Reachable bs v := by
  obtain ⟨p, hp⟩ := h; exact ⟨_, .step hp he⟩

theorem Dom.refl (b : Nat) : Dom bs b b := fun _ h => h.head_mem

theorem Dom.zero {d : Nat} (h : Dom bs d 0) : d = 0 := by
  have := h [0] .start; simpa using this

theorem Dom.edge {d u v : Nat} (h : Dom bs d v) (hne : d ≠ v) (he : Edge bs u v) : Dom bs d u := by
  intro p hp
  have := h _ (.step hp he)
  simp at this
  rcases this with e | e
  · exact absurd e hne
  · exact e

theorem Dom.trans {a b c : Nat} (h1 : Dom bs a b) (h2 : Dom bs b c) : Dom bs a c := by
  intro p hp
  obtain ⟨l, q, e, hq, _⟩ := hp.suffix (h2 p hp)
  have := h1 q hq
  rw [e]; exact List.mem_append_right l this

theorem Dom.reachable {d b : Nat} (h : Dom bs d b) (hb : Reachable bs b) : Reachable bs d := by
  obtain ⟨p, hp⟩ := hb
  exact hp.reachable_of_mem (h p hp)

theorem Dom.antisymm {a b : Nat} (ha : Reachable bs a) (h1 : Dom bs a b) (h2 : Dom bs b a) : a = b := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨l, q, _, hq, hnq⟩ := hp.suffix (h2 p hp)
  by_cases hab : a = b
  · exact hab
  · exfalso
    have haq := h1 q hq
    cases hq with
    | start =>
      simp at haq; exact hab haq
    | @step u v r hr he =>
      simp at haq hnq
      rcases haq with haq | haq
      · exact hab haq
      · obtain ⟨l', q', e', hq', _⟩ := hr.suffix haq
        have := h2 q' hq'
        apply hnq
        rw [e']; exact List.mem_append_right l' this

/-- A block other than 0 whose only reachable predecessor is `u` cannot dominate `u` and
still be reachable. -/
theorem not_dom_pred {t u : Nat} (h0 : t ≠ 0) (hu : ∀ w, Reachable bs w → Edge bs w t → w = u)
    (hd : Dom bs t u) : ¬ Reachable bs t := by
  intro ⟨p, hp⟩
  suffices ∀ n p, p.length ≤ n → ¬ PathTo bs t p from this p.length p (Nat.le_refl _) hp
  intro n
  induction n with
  | zero => intro p hl hp; have := hp.ne_nil; cases p <;> simp_all
  | succ n ih =>
    intro p hl hp
    cases hp with
    | start => exact h0 rfl
    | @step w _ r hr he =>
      have hw := hu w ⟨r, hr⟩ he
      subst hw
      obtain ⟨l, q, e, hq, _⟩ := hr.suffix (hd r hr)
      apply ih q _ hq
      have : r.length = l.length + q.length := by rw [e]; simp
      simp at hl; omega

/-- With a unique reachable predecessor `u`, every path to `t` enters from `u`. -/
theorem dom_of_pred {t u : Nat} (h0 : t ≠ 0) (hu : ∀ w, Reachable bs w → Edge bs w t → w = u) :
    Dom bs u t := by
  intro p hp
  cases hp with
  | start => exact absurd rfl h0
  | @step w _ r hr he =>
    have := hu w ⟨r, hr⟩ he
    subst this
    exact List.mem_cons_of_mem _ hr.head_mem

/-- A block that dominates (or is) the unique predecessor of `t` strictly dominates `t`. -/
theorem sdom_of_pred {t u d : Nat} (h0 : t ≠ 0) (hu : ∀ w, Reachable bs w → Edge bs w t → w = u)
    (ht : Reachable bs t) (hd : Dom bs d u) : Dom bs d t ∧ d ≠ t := by
  refine ⟨hd.trans (dom_of_pred h0 hu), ?_⟩
  intro e; subst e
  exact not_dom_pred h0 hu hd ht

end Checked
