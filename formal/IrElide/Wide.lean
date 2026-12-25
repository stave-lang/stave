import IrElide.Lift
set_option autoImplicit false

namespace Ir.Elide

section
variable {Z : Starts} {W : World} {A B : Module} {f : FnId}

def atDoor (Z : Starts) (A : Module) : Starts := fun f as m => Z f as m ∧ begins A f = true

def Held (Z : Starts) (W : World) (A : Module) : Prop := Steady (atDoor Z A) W A
def Aimed (Z : Starts) (W : World) (A : Module) : Prop := Aims (atDoor Z A) W A

def held : Assumption := ⟨"Held", Held⟩
def aimed : Assumption := ⟨"Aimed", Aimed⟩

def given (A B : Module) (f : FnId) : List Assumption := if lax A B f then [held, aimed] else if unfit check A B f then [held] else []

theorem Held.fewer {Y Z : Starts} (h : ∀ f as m, Y f as m → Z f as m) (k : Held Z W A) : Held Y W A :=
  Steady.fewer (fun f as m y => ⟨h f as m y.1, y.2⟩) k

theorem Aimed.fewer {Y Z : Starts} (h : ∀ f as m, Y f as m → Z f as m) (k : Aimed Z W A) : Aimed Y W A :=
  Aims.fewer (fun f as m y => ⟨h f as m y.1, y.2⟩) k

theorem wider_of (h : check A B f = .ok ()) : wider A B f = .ok () := by unfold wider; rw [check_judged h]

theorem wide_settled (held : Steady Z W A) (hA : Fine W A) (h : Pairwise wider A B) (f : FnId) : Settled (lax A B) Z W A B f := by
  rcases h.2.2 f with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .same (by simp [lax, h2]) h1 h2
  · unfold wider at h2
    split at h2
    · rename_i h3; exact judged_settled (wide := false) (fun e => by cases e) (by simp [lax, okay, h3, Except.toBool]) h3
    · split at h2
      · rename_i h3
        cases h4 : judged A B f true with
        | ok u => exact judged_settled (wide := true) (fun _ => held) (by simp [lax, okay, h4, Except.toBool]) h4
        | error w =>
          simp only [h4, Except.toBool, Bool.false_or, Bool.and_eq_true] at h3
          obtain ⟨has, h3⟩ := h3
          cases hI : lax A B f with
          | false =>
            have same : A.body? f = B.body? f := by
              rename_i h5
              simpa [lax, okay, h4, h5, has, Except.toBool] using hI
            refine .same hI ?_ same
            refine h1.resolve_left fun e => ?_
            obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp has
            simp only [Module.head?, hx, Option.map_some] at e
            cases e
          | true =>
            unfold loosely at h3
            split at h3
            · cases h3
            · rename_i c _
              simp only [Bool.and_eq_true] at h3
              obtain ⟨x, y, bs, S⟩ := verify_shown (I := lax A B) (fun _ => hI.symm) h3.1 (.inr held)
              have h3 := h3.2
              split at h3
              · cases h3
              · obtain ⟨h6, h7⟩ := tight_ok hA held h3
                exact .lax hI S h6 h7
      · cases h2

theorem wide_run (held : Steady Z W A) (aims : ∀ f, lax A B f = true → Aims Z W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise wider A B)
    {as : List Val} {m : Mem} {c : Choice} {t : State} (z : Z f as m) (own : lax A B f = false) (ha : ArgsOk A f as) (hm : m.Ok)
    (ht : start B c f as m = some t) : ∃ c' s, start A c' f as m = some s ∧ Follows W A s B t :=
  follows_from hA hB h.1 (wide_settled held hA h) aims z own ha hm ht

theorem begins_own (held : Steady Z W A) (hA : Fine W A) (h : Pairwise wider A B) (hm : begins A f = true) : lax A B f = false := by
  cases wide_settled held hA h f with
  | same h => exact h
  | shown h => exact h
  | copy _ hn _ => simp [lax, hn]
  | lax _ _ closed _ => simp [shut, hm] at closed

theorem given_lax (h : lax A B f = true) : aimed ∈ given A B f := by simp [given, h]

theorem given_held {f : FnId} (h : given A B f ≠ []) : held ∈ given A B f := by
  unfold given at h ⊢
  split
  · simp
  · rename_i e
    rw [ite_eq_right e] at h
    split
    · simp
    · rename_i e; rw [ite_eq_right e] at h; exact absurd rfl h

theorem given_none (h : Pairwise wider A B) (k : ∀ f, given A B f = []) : Pairwise check A B := by
  refine h.narrow fun f => ?_
  have := k f
  unfold given at this
  split at this
  · cases this
  · split at this
    · cases this
    · rename_i e; exact Bool.eq_false_iff.mpr e

theorem wide_sound (g : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise wider A B) :
    RefinesFrom (fun f as m => Z f as m ∧ (!begins A f) = false) W A B := by
  by_cases plain : ∀ f, given A B f = []
  · exact (sound hA hB (given_none h plain)).from_ fun _ _ _ _ => trivial
  · obtain ⟨f, hf⟩ := Classical.not_forall.mp plain
    have k : Steady (atDoor Z A) W A := g f held (given_held hf)
    exact (refines_from hA hB h.1 (wide_settled k hA h) (fun f e => g f aimed (given_lax e)) fun f _ _ z => begins_own k hA h z.2).fewer
      fun _ _ _ z => ⟨z.1, by simpa using z.2⟩

def wide : Stage := ⟨"elide", wider, given, fun A _ f => !begins A f, wide_sound⟩

theorem main_begins (h : A.tab.main = some f) : begins A f = true := by simp [begins, h]

theorem wide_of_plain (h : Pairwise check A B) : Pairwise wide.check A B ∧ ∀ Z W, wide.under Z W A B := by
  refine ⟨⟨h.1, h.2.1, fun f => (h.2.2 f).imp id fun ⟨a, b⟩ => ⟨a, wider_of b⟩⟩, fun Z W f a ha => ?_⟩
  have no : lax A B f = false := by
    rcases h.2.2 f with e | ⟨_, e⟩
    · simp [lax, e.2]
    · simp [lax, okay, check_judged e, Except.toBool]
  have ok : unfit check A B f = false := by
    rcases h.2.2 f with e | ⟨_, e⟩
    · simp [unfit, e]
    · simp [unfit, e, Except.toBool]
  rw [show wide.given A B f = [] by simp [wide, given, no, ok]] at ha
  cases ha

theorem wide_back (g : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (known : Known W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise wider A B) :
    RefinesFrom (fun f as m => (Z f as m ∧ begins A f = true) ∧ Had A f) W B A := by
  by_cases plain : ∀ f, given A B f = []
  · exact (back known hA hB (given_none h plain)).from_ fun _ _ _ z => z.2
  · obtain ⟨f, hf⟩ := Classical.not_forall.mp plain
    have k : Steady (atDoor Z A) W A := g f held (given_held hf)
    have less : ∀ f as m, (atDoor Z A f as m ∧ Had A f) → atDoor Z A f as m := fun _ _ _ z => z.1
    exact refined_from (Z := fun f as m => atDoor Z A f as m ∧ Had A f) (fun _ _ _ z _ => z.2) (fun w f e _ => known w f e) hA hB h.1
      (wide_settled (Steady.fewer less k) hA h) (fun f e => Aims.fewer less (g f aimed (given_lax e))) fun _ _ _ z => begins_own k hA h z.1.2

theorem wide_boot (g : wide.under (Loaded W A) W A B) (hA : Fine W A) (hB : Fine W B) (h : Pairwise wider A B)
    {as : List Val} {m : Mem} {c : Choice} {t : State} (first : begins A f = true) (hm : B.tab.Init W.toFixed m) (ha : ArgsOk A f as)
    (ht : start B c f as m = some t) : ∃ c' s, start A c' f as m = some s ∧ Follows W A s B t :=
  ((wide_sound g hA hB h).boot ⟨show A.tab.Init W.toFixed m from h.1 ▸ hm, by simp [first]⟩ hm ha ht).2

end

end Ir.Elide
