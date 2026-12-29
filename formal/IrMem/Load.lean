import IrMem.LoadSeek
set_option autoImplicit false

namespace Ir.Opt.Load

def kit : Kit := { rules := getRule :: Arms.rules, sures := Arms.allSures }
def search : Search := lone (seek kit Arms.opts)
def check : Check := checkWith kit search

def lends (A B : Module) (f : FnId) : List Nat := if A.head? f = B.head? f ∧ A.body? f = B.body? f then [] else grants A B f

def given (A B : Module) (f : FnId) : List Assumption := (lends A B f).map (present f) ++ if (gift A B f).on then [unseen] else []

def inner (A B : Module) (f : FnId) : Bool := !Elide.begins A f && (List.range A.fns.size).any fun q => !(lends A B q).isEmpty || (gift A B q).on

theorem gift_on {A B : Module} {f : FnId} (h : (gift A B f).on = true) : A.body? f ≠ B.body? f := by
  have h : (!(secret A f).priv.isEmpty && decide (A.body? f ≠ B.body? f) && decide (tally (secret B f) B f < tally (secret A f) A f)) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem body_small {A : Module} {f : FnId} {bs : Array Block} (h : A.body? f = some bs) : f < A.fns.size := by
  unfold Module.body? at h
  obtain ⟨x, hx, _⟩ := Option.bind_eq_some_iff.mp h
  exact fn_small hx

theorem early_same {A B : Module} {f : FnId} (h : A.body? f = B.body? f) (k : Nat) : early A B f k = false := by
  unfold early
  rw [h]
  cases B.body? f with
  | none => rfl
  | some y =>
    dsimp only
    split
    · rename_i p q hp hq
      rw [hp] at hq
      cases hq
      rw [List.any_eq_false]
      intro b _
      simp
    · rfl

theorem grants_lends {A B : Module} {f : FnId} {k : Nat} (h : k ∈ grants A B f) : k ∈ lends A B f := by
  unfold lends
  split
  · rename_i e
    unfold grants at h
    split at h
    · have := (List.mem_filter.mp h).2
      simp only [Bool.and_eq_true, early_same e.2] at this
      cases this.1.2
    · cases h
  · exact h

theorem sound {Z : Starts} {W : World} {A B : Module} (says : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) :
    RefinesFrom (fun f as m => Z f as m ∧ inner A B f = false) W A B := by
  have door : ∀ f, f < A.fns.size → (lends A B f ≠ [] ∨ (gift A B f).on = true) → ∀ q as m, (Z q as m ∧ inner A B q = false) → Elide.atDoor Z A q as m :=
    fun f small w q as m z => ⟨z.1, by
      have h2 := z.2
      unfold inner at h2
      have : ((List.range A.fns.size).any fun q => !(lends A B q).isEmpty || (gift A B q).on) = true :=
        List.any_eq_true.mpr ⟨f, List.mem_range.mpr small, by
          rcases w with w | w
          · cases hl : lends A B f with | nil => exact absurd hl w | cons _ _ => rfl
          · rw [w, Bool.or_true]⟩
      rw [this, Bool.and_true, Bool.not_eq_false'] at h2
      exact h2⟩
  refine checkWith_sound kit search hA hB h fun s r f => ⟨fun k hk g hg e b hb p hp w u hu nw => ?_, fun on => ?_⟩
  · have hk' := grants_lends hk
    have small : f < A.fns.size := by
      have := grants_guarded hk
      unfold guarded at this
      split at this
      · rename_i x _ hx _; exact fn_small hx
      · cases this
    exact says f _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, hk', rfl⟩)) s (r.fewer (door f small (.inl fun e => by rw [e] at hk'; cases hk'))) g hg e b hb p hp w u hu nw
  · cases hb : A.body? f with
    | none =>
      have : (secret A f).priv.isEmpty = true := by unfold secret; rw [hb]; rfl
      have on : (!(secret A f).priv.isEmpty && decide (A.body? f ≠ B.body? f) && decide (tally (secret B f) B f < tally (secret A f) A f)) = true := on
      rw [this] at on; cases on
    | some bs =>
      have un : Unseen Z W A := says f unseen (List.mem_append_right _ (by rw [ite_eq_left on]; exact List.mem_singleton.mpr rfl))
      exact noted_from hA un (r.fewer (door f (body_small hb) (.inr on)))

def stage : Stage := ⟨"load", check, given, inner, sound⟩

theorem gift_same {A B : Module} {f : FnId} (h : A.body? f = B.body? f) : (gift A B f).on = false := by
  cases e : (gift A B f).on with
  | false => rfl
  | true => exact absurd h (gift_on e)

theorem sober : Sober stage.given stage.inner where
  equal A B f h1 h2 := by
    show (lends A B f).map (present f) ++ (if (gift A B f).on then [unseen] else []) = []
    rw [gift_same h2]; unfold lends; rw [ite_eq_left ⟨h1, h2⟩]; rfl
  only A B f h := by
    have h : inner A B f = true := h
    unfold inner at h
    rw [Bool.and_eq_true] at h
    obtain ⟨q, _, h⟩ := List.any_eq_true.mp h.2
    refine ⟨q, fun e => ?_⟩
    have e : (lends A B q).map (present q) ++ (if (gift A B q).on then [unseen] else []) = [] := e
    rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at e
    rw [e.1] at h
    have h : (gift A B q).on = true := h
    rw [h] at e
    cases e.2
  door A B f h := by show (!Elide.begins A f && _) = false; rw [h]; rfl

theorem fair (A B : Module) (f : FnId) (a : Assumption) (h : a ∈ stage.given A B f) : shows A a := by
  have h : a ∈ (lends A B f).map (present f) ++ (if (gift A B f).on then [unseen] else []) := h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    unfold lends at hk
    split at hk
    · cases hk
    · exact .inr (.inr ⟨f, k, grants_guarded hk, rfl⟩)
  · split at h
    · exact .inr (.inl (List.mem_singleton.mp h))
    · cases h

end Ir.Opt.Load
