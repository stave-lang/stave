import Leaf.Close

set_option autoImplicit false

namespace Leaf

open Ir (World Module Frame Dest Mem Val FnId Fixed Choice)

inductive Sure (F : Fixed) (M : Module) : Nat → (Ir.End → Prop) → Ir.State → Prop
  | mk {b : Nat} {P : Ir.End → Prop} {s : Ir.State} : s.frames.length ≤ b →
      (∀ c s', Ir.step F M c s = .next s' → Sure F M b P s') → (∀ c e, Ir.step F M c s = .fin e → P e) →
      (∀ c q as k, Ir.step F M c s ≠ .ask q as k) → Sure F M b P s

section Runs

variable {F : Fixed} {M : Module} {b : Nat} {P Q : Ir.End → Prop} {s : Ir.State}

theorem Sure.fits (h : Sure F M b P s) : s.frames.length ≤ b := by cases h; assumption

theorem Sure.step {W : World} {tr : List Ir.Event} {s t : Ir.State} (h : Sure W.toFixed M b P s) (k : Ir.Step W M s tr t) :
    Sure W.toFixed M b P t := by
  cases h with
  | mk _ h1 _ h3 =>
    cases k with
    | silent h => exact h1 _ _ h
    | outside h _ => exact absurd h (h3 _ _ _ _)

theorem Sure.runs {W : World} {tr : List Ir.Event} {s t : Ir.State} (h : Sure W.toFixed M b P s) (k : Ir.Runs W M s tr t) :
    Sure W.toFixed M b P t := by
  induction k with
  | here => exact h
  | more h1 _ ih => exact ih (h.step h1)

theorem Sure.ends {W : World} {tr : List Ir.Event} {e : Ir.End} (h : Sure W.toFixed M b P s) (k : Ir.Ends W M s tr e) : P e := by
  obtain ⟨t, c, h1, h2⟩ := k
  cases h.runs h1 with
  | mk _ _ h3 _ => exact h3 _ _ h2

theorem Sure.stops {W : World} (h : Sure W.toFixed M b P s) :
    ¬ ∃ (f : Nat → Ir.State) (t : Nat → List Ir.Event), f 0 = s ∧ ∀ i, Passes W M (f i) (t i) (f (i + 1)) := by
  rintro ⟨f, t, h0, hf⟩
  induction h generalizing f t with
  | mk _ _ _ h3 ih =>
    obtain ⟨x, t1, t2, h4, h5, _⟩ := hf 0
    rw [h0] at h4
    cases h4 with
    | silent h =>
      refine ih _ _ h (fun i => match i with | 0 => x | i + 1 => f (i + 2))
        (fun i => match i with | 0 => t2 ++ t 1 | i + 1 => t (i + 2)) rfl fun i => ?_
      cases i with
      | zero => exact .pre h5 (hf 1)
      | succ i => exact hf (i + 2)
    | outside h _ => exact h3 _ _ _ _ h

theorem under_length (d : Dest) (rest : List Frame) : ∀ l : List Frame, (under d rest l).length = l.length + rest.length := by
  intro l
  have h := congrArg List.length (under_fns d rest l)
  simpa using h

theorem Sure.lift {d : Dest} {g : Frame} {tl : List Frame} (h : Sure F M b Q s) (hs : s.frames ≠ [])
    (hr : ∀ v m, Q (.ret v m) → Sure F M (b + (g :: tl).length) P ⟨{ g with env := Ir.give g.env d v } :: tl, m⟩)
    (ht : ∀ k st m, Q (.trap k st m) → P (.trap k st m)) (hw : ∀ w, Q (.wrong w) → P (.wrong w)) :
    Sure F M (b + (g :: tl).length) P (lift d (g :: tl) s) := by
  induction h with
  | mk hb h1 h2 h3 ih =>
    refine .mk (by unfold Leaf.lift; rw [under_length]; omega) (fun c s' e => ?_) (fun c e' e => ?_) (fun c q as k e => ?_)
    all_goals
      have L := step_lift (F := F) (M := M) (c := c) (d := d) (rest := g :: tl) hs
      cases ho : Ir.step F M c _ with
      | next t =>
        have h4 := L.same (by rw [ho]; exact fun _ _ h => nomatch h)
        rw [ho] at h4
        rw [h4] at e
        cases e
        try exact ih c t ho (L.next t ho)
      | noChoice =>
        have h4 := L.same (by rw [ho]; exact fun _ _ h => nomatch h)
        rw [ho] at h4
        rw [h4] at e
        cases e
      | ask q as k => exact absurd ho (h3 _ _ _ _)
      | fin o =>
        cases o with
        | ret v m =>
          have h4 := L.ret v m ho
          rw [h4] at e
          cases e
          try exact hr v m (h2 _ _ ho)
        | trap k st m =>
          have h4 := L.same (by rw [ho]; exact fun _ _ h => nomatch h)
          rw [ho] at h4
          rw [h4] at e
          cases e
          try exact ht _ _ _ (h2 _ _ ho)
        | wrong w =>
          have h4 := L.same (by rw [ho]; exact fun _ _ h => nomatch h)
          rw [ho] at h4
          rw [h4] at e
          cases e
          try exact hw _ (h2 _ _ ho)

end Runs

end Leaf
