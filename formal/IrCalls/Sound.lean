import IrCalls.Search
set_option autoImplicit false

namespace Ir.Calls

theorem pairs : kit.pairs = (· == ·) := rfl

def check : Check := kit.check search

theorem sound {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) : Refines W A B :=
  Kit.sound kit pairs search hA hB h

def stage : Stage := .of "calls" check sound

theorem verified {A B : Module} {f : FnId} {x : Fn} (hx : A.fn? f = some x) (h : check A B f = .ok ()) :
    ∃ c, search A B f = .ok c ∧ verify kit A B f f c = true := by
  unfold check Kit.check at h
  simp only [hx, Option.isNone_some, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i c hc
    split at h
    · rename_i hv; exact ⟨c, hc, hv⟩
    · cases h
  · cases h

theorem features {A B : Module} {f : FnId} {x : Fn} (hx : A.fn? f = some x) (h : check A B f = .ok ()) :
    ∃ c, search A B f = .ok c ∧ verify kit A B f f c = true ∧ (∀ q ∈ c.homes, A.opens f q = true) ∧
      ∀ q, (bodiesOf A (f :: c.homes))[q]?.isSome = true → q = f ∨ A.opens f q = true := by
  obtain ⟨c, h1, h2⟩ := verified hx h
  refine ⟨c, h1, h2, Scheme.verify_opens h2, fun q hq => ?_⟩
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.mp hq
  have := mapOf_mem e
  simp only [List.mem_filterMap, Option.map_eq_some_iff] at this
  obtain ⟨g, hg, _, _, e⟩ := this
  cases e
  rcases List.mem_cons.mp hg with rfl | hg
  · exact .inl rfl
  · exact .inr (Scheme.verify_opens h2 _ hg)

end Ir.Calls
