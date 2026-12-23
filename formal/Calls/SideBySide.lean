import Calls.Value

open Checked Model
open StaveCore (Trap)

namespace Calls

abbrev Rule := Conf → Option Event → Conf → Prop

inductive Go (M : Module) (F : Foreign) : Rule
  | plain {c e c'} : (∀ f below P g ys, c = .run f below → progAt M f.fn = some P → ¬ ValueCallAt P f g ys) →
      Move M F c e c' → Go M F c e c'
  | enter {P f below g ys f'} : progAt M f.fn = some P → ValueCallAt P f g ys → Enter M g ys f' →
      Go M F (.run f below) none (.run f' (f :: below))
  | foreign {P f below g ys v f'} : progAt M f.fn = some P → ValueCallAt P f g ys → progAt M g = none →
      F g ys (.ret v) → Resume P f v f' → Go M F (.run f below) (some ⟨g, ys, .ret v⟩) (.run f' below)
  | foreignTrap {P f below g ys k} : progAt M f.fn = some P → ValueCallAt P f g ys → progAt M g = none →
      F g ys (.trap k) → Go M F (.run f below) (some ⟨g, ys, .trap k⟩) (.trap k)

def GStep (n : Nat) (M : Module) (F : Foreign) : Rule := fun c e c' => Go M F c e c' ∧ NamedConf n c'

inductive Runs (S : Rule) (c₀ : Conf) : List Event → Conf → Prop
  | init : Runs S c₀ [] c₀
  | step {tr c e c'} : Runs S c₀ tr c → S c e c' → Runs S c₀ (tr ++ e.toList) c'

def Endless (S : Rule) (c₀ : Conf) : Prop := ∃ s : Nat → Conf, s 0 = c₀ ∧ ∀ i, ∃ e, S (s i) e (s (i + 1))

def Lockstep (n : Nat) (S S' : Rule) (c c' : Conf) : Prop :=
  ∃ R : Conf → Conf → Prop, R c c' ∧ ∀ a a', R a a' → SameConf n a a' ∧
    (∀ e d, S a e d → ∃ d', S' a' e d' ∧ R d d') ∧ (∀ e d', S' a' e d' → ∃ d, S a e d ∧ R d d')

def MustTrap (S : Rule) (c : Conf) (k : Trap) : Prop := (∃ e, S c e (.trap k)) ∧ ∀ e d, S c e d → d = .trap k

def FailsAt (M : Module) (c : Conf) (k : Trap) : Prop :=
  ∃ f below P B I xs, c = .run f below ∧ progAt M f.fn = some P ∧ P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧
    evalArgs P.fn f.env I.args = some xs ∧ instSem P.M P.fn I xs = .trap k

theorem same_ret {n : Nat} {v : Option Val} {c c' : Conf} (h : SameConf n c c') : c = .ret v [] ↔ c' = .ret v [] := by
  cases c <;> cases c' <;> first
    | exact h.elim
    | (constructor <;> intro e <;> cases e; done)
    | skip
  rename_i v₁ fs v₂ fs'
  obtain ⟨rfl, hs⟩ := h
  cases fs <;> cases fs' <;> first
    | exact hs.elim
    | exact Iff.rfl
    | (constructor <;> intro e <;> cases e)

theorem same_trap {n : Nat} {k : Trap} {c c' : Conf} (h : SameConf n c c') : c = .trap k ↔ c' = .trap k := by
  cases c <;> cases c' <;> first
    | exact h.elim
    | (constructor <;> intro e <;> cases e; done)
    | skip
  have e : _ = _ := h
  subst e; exact Iff.rfl

theorem follow {A B : Type} {R : A → B → Prop} {sa : A → A → Prop} {sb : B → B → Prop}
    (hsim : ∀ a b a', R a b → sa a a' → ∃ b', sb b b' ∧ R a' b') {s : Nat → A} (hs : ∀ i, sa (s i) (s (i + 1)))
    {b₀ : B} (h₀ : R (s 0) b₀) : ∃ t : Nat → B, t 0 = b₀ ∧ ∀ i, sb (t i) (t (i + 1)) := by
  let next : (i : Nat) → { b : B // R (s i) b } → { b : B // R (s (i + 1)) b } := fun i b =>
    ⟨Classical.choose (hsim _ _ _ b.2 (hs i)), (Classical.choose_spec (hsim _ _ _ b.2 (hs i))).2⟩
  let t : (i : Nat) → { b : B // R (s i) b } := fun i => Nat.rec ⟨b₀, h₀⟩ next i
  exact ⟨fun i => (t i).1, rfl, fun i => (Classical.choose_spec (hsim _ _ _ (t i).2 (hs i))).1⟩

section
variable {n : Nat} {S S' : Rule} {c c' : Conf}

theorem Lockstep.same (h : Lockstep n S S' c c') : SameConf n c c' := by
  obtain ⟨R, hr, hR⟩ := h; exact (hR _ _ hr).1

theorem Lockstep.step (h : Lockstep n S S' c c') :
    (∀ e d, S c e d → ∃ d', S' c' e d' ∧ Lockstep n S S' d d') ∧
    (∀ e d', S' c' e d' → ∃ d, S c e d ∧ Lockstep n S S' d d') := by
  obtain ⟨R, hr, hR⟩ := h
  constructor
  · intro e d hd
    obtain ⟨d', hd', hr'⟩ := (hR _ _ hr).2.1 e d hd
    exact ⟨d', hd', R, hr', hR⟩
  · intro e d' hd
    obtain ⟨d, hd', hr'⟩ := (hR _ _ hr).2.2 e d' hd
    exact ⟨d, hd', R, hr', hR⟩

theorem Lockstep.runs (h : Lockstep n S S' c c') (tr : List Event) :
    (∀ d, Runs S c tr d → ∃ d', Runs S' c' tr d' ∧ Lockstep n S S' d d') ∧
    (∀ d', Runs S' c' tr d' → ∃ d, Runs S c tr d ∧ Lockstep n S S' d d') := by
  constructor
  · intro d hr
    induction hr with
    | init => exact ⟨_, .init, h⟩
    | step _ hs ih =>
      obtain ⟨a', hr', hl⟩ := ih
      obtain ⟨d', hd', hl'⟩ := hl.step.1 _ _ hs
      exact ⟨d', .step hr' hd', hl'⟩
  · intro d hr
    induction hr with
    | init => exact ⟨_, .init, h⟩
    | step _ hs ih =>
      obtain ⟨a', hr', hl⟩ := ih
      obtain ⟨d', hd', hl'⟩ := hl.step.2 _ _ hs
      exact ⟨d', .step hr' hd', hl'⟩

theorem Lockstep.results (h : Lockstep n S S' c c') (tr : List Event) :
    (∀ v, Runs S c tr (.ret v []) ↔ Runs S' c' tr (.ret v [])) ∧ (∀ k, Runs S c tr (.trap k) ↔ Runs S' c' tr (.trap k)) := by
  have ⟨h₁, h₂⟩ := h.runs tr
  refine ⟨fun v => ⟨fun h => ?_, fun h => ?_⟩, fun k => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨d', h', hl⟩ := h₁ _ h; rw [(same_ret hl.same).mp rfl] at h'; exact h'
  · obtain ⟨d, h', hl⟩ := h₂ _ h; rw [(same_ret hl.same).mpr rfl] at h'; exact h'
  · obtain ⟨d', h', hl⟩ := h₁ _ h; rw [(same_trap hl.same).mp rfl] at h'; exact h'
  · obtain ⟨d, h', hl⟩ := h₂ _ h; rw [(same_trap hl.same).mpr rfl] at h'; exact h'

theorem Lockstep.endless (h : Lockstep n S S' c c') : Endless S c ↔ Endless S' c' := by
  constructor
  · intro ⟨s, e, hs⟩
    refine follow (R := fun a a' => Lockstep n S S' a a') (sa := fun a d => ∃ e, S a e d) (sb := fun a d => ∃ e, S' a e d)
      ?_ hs (by rw [e]; exact h)
    intro a b a' hl ⟨ev, hst⟩
    obtain ⟨b', hb, hl'⟩ := hl.step.1 ev a' hst
    exact ⟨b', ⟨ev, hb⟩, hl'⟩
  · intro ⟨s, e, hs⟩
    refine follow (R := fun a' a => Lockstep n S S' a a') (sa := fun a d => ∃ e, S' a e d) (sb := fun a d => ∃ e, S a e d)
      ?_ hs (by rw [e]; exact h)
    intro a b a' hl ⟨ev, hst⟩
    obtain ⟨b', hb, hl'⟩ := hl.step.2 ev a' hst
    exact ⟨b', ⟨ev, hb⟩, hl'⟩

theorem Lockstep.mustTrap (h : Lockstep n S S' c c') {k : Trap} : MustTrap S c k ↔ MustTrap S' c' k := by
  constructor
  · intro ⟨⟨e, he⟩, ha⟩
    obtain ⟨d', hd', hl⟩ := h.step.1 e _ he
    refine ⟨⟨e, by rw [(same_trap hl.same).mp rfl] at hd'; exact hd'⟩, fun e d hd => ?_⟩
    obtain ⟨a, ha', hl⟩ := h.step.2 e d hd
    exact (same_trap hl.same).mp (ha e a ha')
  · intro ⟨⟨e, he⟩, ha⟩
    obtain ⟨d', hd', hl⟩ := h.step.2 e _ he
    refine ⟨⟨e, by rw [(same_trap hl.same).mpr rfl] at hd'; exact hd'⟩, fun e d hd => ?_⟩
    obtain ⟨a, ha', hl⟩ := h.step.1 e d hd
    exact (same_trap hl.same).mpr (ha e a ha')

end

theorem istep_trap {P : Prog} {C : CallRel} {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {k : Trap} {s : St}
    (h : instSem P.M P.fn I xs = .trap k) (hs : IStep P C b i σ I xs s) : s = .trap k := by
  cases hs with
  | trap h1 => rw [h] at h1; cases h1; rfl
  | val h1 => rw [h] at h1; cases h1
  | unit h1 => rw [h] at h1; cases h1
  | anyVal h1 => rw [h] at h1; cases h1
  | anyUnit h1 => rw [h] at h1; cases h1
  | anyTrap h1 => rw [h] at h1; cases h1
  | callVal h1 => rw [h] at h1; cases h1
  | callUnit h1 => rw [h] at h1; cases h1
  | callTrap h1 => rw [h] at h1; cases h1

theorem fails_must_trap {n : Nat} {M : Module} {F : Foreign} {c : Conf} {k : Trap} (h : FailsAt M c k) :
    MustTrap (GStep n M F) c k := by
  obtain ⟨f, fs, P, B, I, xs, rfl, hP, hB, hI, hx, hs⟩ := h
  have hcall : ∀ g ys, ¬ CallAt P f g ys := by
    intro g ys ⟨B', I', xs', hB', hI', hx', hs'⟩
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    rw [hx] at hx'; cases hx'
    rw [hs] at hs'; cases hs'
  have hvalue : ∀ g ys, ¬ ValueCallAt P f g ys := by
    intro g ys ⟨B', I', _, hB', hI', hop, _⟩
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    rw [instSem_other hop] at hs; cases hs
  have hexact : Exact P (.run f.blk f.ix f.env) (.trap k) := by
    intro b i σ B' I' n x y t r d e hB' hI' hop _ _ _ _
    cases e
    rw [hB] at hB'; cases hB'
    rw [hI] at hI'; cases hI'
    rw [instSem_other hop] at hs; cases hs
  constructor
  · refine ⟨none, .plain ?_ (.inner (s := .trap k) hP hcall ⟨.inst hB hI hx (.trap hs), hexact⟩), trivial⟩
    intro f' fs' P' g ys e hP'
    cases e
    rw [hP] at hP'; cases hP'
    exact hvalue g ys
  · intro e d ⟨hd, _⟩
    cases hd with
    | plain _ hm =>
      cases hm with
      | inner hP' _ hx' =>
        rw [hP] at hP'; cases hP'
        have hstep := hx'.1
        have hlt := (List.getElem?_eq_some_iff.mp hI).1
        obtain ⟨g, b, i, σ⟩ := f
        have : ∀ s, Step P noCall (.run b i σ) s → s = .trap k := by
          intro s hs'
          cases hs' with
          | inst hB' hI' hx' hi =>
            rw [hB] at hB'; cases hB'
            rw [hI] at hI'; cases hI'
            rw [hx] at hx'; cases hx'
            exact istep_trap hs hi
          | br hB' => rw [hB] at hB'; cases hB'; exact absurd hlt (Nat.lt_irrefl _)
          | cbrT hB' => rw [hB] at hB'; cases hB'; exact absurd hlt (Nat.lt_irrefl _)
          | cbrF hB' => rw [hB] at hB'; cases hB'; exact absurd hlt (Nat.lt_irrefl _)
          | sw hB' => rw [hB] at hB'; cases hB'; exact absurd hlt (Nat.lt_irrefl _)
          | ret hB' => rw [hB] at hB'; cases hB'; exact absurd hlt (Nat.lt_irrefl _)
        rw [this _ hstep]; rfl
      | enter hP' hc _ => rw [hP] at hP'; cases hP'; exact absurd hc (hcall _ _)
      | foreign hP' hc _ _ _ => rw [hP] at hP'; cases hP'; exact absurd hc (hcall _ _)
      | foreignTrap hP' hc _ _ => rw [hP] at hP'; cases hP'; exact absurd hc (hcall _ _)
    | enter hP' hc _ => rw [hP] at hP'; cases hP'; exact absurd hc (hvalue _ _)
    | foreign hP' hc _ _ _ => rw [hP] at hP'; cases hP'; exact absurd hc (hvalue _ _)
    | foreignTrap hP' hc _ _ => rw [hP] at hP'; cases hP'; exact absurd hc (hvalue _ _)

end Calls
