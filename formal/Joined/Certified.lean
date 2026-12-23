import Joined.Program

open Checked Model Calls Linear

namespace Joined

inductive Filed (book : Nat → Option (Prog × Cert)) (g : Nat) (P : Prog) : FnPlan → Prop
  | own {m : Level} {c : Cert} : book g = some (P, c) → c.pre = [] → (acceptAt m P (promisesOf book) c).val = true →
      Filed book g P c.alwaysAll
  | inside {m : Level} {c : Cert} : book g = some (P, c) → (acceptAt m P (promisesOf book) c).val = true →
      Filed book g P c.insideAll
  | both {m : Level} {c c' : Cert} : book g = some (P, c) → c'.pre = [] → (acceptAt m P (promisesOf book) c').val = true →
      (acceptAt m P (promisesOf book) c).val = true → Filed book g P (both c'.alwaysAll c.insideAll)

theorem filed_planOk {M : Module} {book : Nat → Option (Prog × Cert)} {pl : Plan}
    (h : ∀ g P, progAt M g = some P → Filed book g P (pl g)) : PlanOk M (pactsOf book) pl := by
  intro g P hP
  have hb : ∀ {c}, book g = some (P, c) → pactsOf book g = c.contract P := fun e => by unfold pactsOf; rw [e]
  generalize hp : pl g = p
  have hf := h g P hP
  rw [hp] at hf
  cases hf with
  | own h1 h2 h3 => exact fnOk_of (own_fnOk h3 h2 hP (book_agreed book) (hb h1))
  | inside h1 h3 => exact fnOk_of (inside_fnOk h3 hP (book_agreed book) (hb h1))
  | both h1 h2 h3 h4 => exact fnOk_of (two_entries_fnOk h3 h2 h4 hP (book_agreed book) (hb h1))

theorem certified_lockstep {M : Module} {book : Nat → Option (Prog × Cert)} {pl : Plan} {F : Foreign} (hc : Closed M)
    (h : ∀ g P, progAt M g = some P → Filed book g P (pl g)) (hF : ForeignKeeps M (pactsOf book) F) {g : Nat}
    {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length (apply M pl) F) (.run f₀ []) (.run f₀ []) :=
  removal_lockstep hc (filed_planOk h) hF h₀ hn

def single (P : Prog) (c : Cert) : Nat → Option (Prog × Cert) := fun g => if g = 0 then some (P, c) else none

theorem single_lockstep {params valTy : List Nat} {consts : List Const} {bs : List Checked.Block} {m : Level} {c : Cert}
    (hc : Closed (progOf params valTy consts bs).M) (hn : c.pre = [])
    (ha : (acceptAt m (progOf params valTy consts bs) (promisesOf (single (progOf params valTy consts bs) c)) c).val = true)
    {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter (progOf params valTy consts bs).M 0 ys f₀)
    (hf : NamedConf 1 (.run f₀ [])) :
    Lockstep 1 (GStep 1 (progOf params valTy consts bs).M F)
      (GStep 1 (apply (progOf params valTy consts bs).M (fun _ => c.alwaysAll)) F) (.run f₀ []) (.run f₀ []) := by
  refine certified_lockstep (book := single (progOf params valTy consts bs) c) hc (fun g P hP => ?_) (fun g ys v hg _ => ?_) h₀ hf
  · cases g with
    | zero => cases hP; exact .own rfl hn ha
    | succ g => simp [progAt, Linear.progOf] at hP
  · cases g with
    | zero => cases hg
    | succ g => trivial

theorem pack_keeps_step_in_whole_programs {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter packProg.M 0 ys f₀)
    (hf : NamedConf 1 (.run f₀ [])) :
    Lockstep 1 (GStep 1 packProg.M F) (GStep 1 (apply packProg.M (fun _ => packCert.alwaysAll)) F) (.run f₀ []) (.run f₀ []) :=
  single_lockstep (moduleOk_sound (by decide)).1 pack_accepted.2.1 (m := .full) (by decide) h₀ hf

theorem find_keeps_step_in_whole_programs {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter findProg.M 0 ys f₀)
    (hf : NamedConf 1 (.run f₀ [])) :
    Lockstep 1 (GStep 1 findProg.M F) (GStep 1 (apply findProg.M (fun _ => findCert.alwaysAll)) F) (.run f₀ []) (.run f₀ []) :=
  single_lockstep (moduleOk_sound (by decide)).1 find_accepted.2.1 (m := .full) (by decide) h₀ hf

theorem joint_access_stays_in_bounds {S : Type} {H : Host S} {n : Nat} {N : Module} {cs : List FnCert}
    (h : auditModule n N cs = true) {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter N g ys f₀) (hg : g < n)
    (hn : NamedConf n (.run f₀ [])) {tr : List Event} {f : Frame} {fs : List Frame} {s₀ s : S}
    (hr : JRuns n N H (.live (.run f₀ []) s₀) tr (.live (.run f fs) s)) {len : Nat} {i : Int} (ha : ElemAt N f len i) :
    0 ≤ i ∧ i < len := audited_access_stays_in_bounds h h₀ hg hn (joint_projects hr) ha

section
variable {S : Type} {n : Nat} {A B : Joint S → Option Event → Joint S → Prop} {j j' : Joint S}

theorem JLockstep.same (h : JLockstep n A B j j') : JSame n j j' := by
  obtain ⟨R, hr, hR⟩ := h; exact (hR _ _ hr).1

theorem JLockstep.step (h : JLockstep n A B j j') :
    (∀ e d, A j e d → ∃ d', B j' e d' ∧ JLockstep n A B d d') ∧ (∀ e d', B j' e d' → ∃ d, A j e d ∧ JLockstep n A B d d') := by
  obtain ⟨R, hr, hR⟩ := h
  refine ⟨fun e d hd => ?_, fun e d hd => ?_⟩
  · obtain ⟨d', h1, h2⟩ := (hR _ _ hr).2.1 e d hd; exact ⟨d', h1, R, h2, hR⟩
  · obtain ⟨d', h1, h2⟩ := (hR _ _ hr).2.2 e d hd; exact ⟨d', h1, R, h2, hR⟩

end

theorem same_ends {S : Type} {n : Nat} {M N : Module} {H : Host S} {j₀ j₀' : Joint S}
    (h : JLockstep n (JStep n M H) (JStep n N H) j₀ j₀') (tr : List Event) (v : Option Val) (s : S) :
    JRuns n M H j₀ tr (.live (.ret v []) s) ↔ JRuns n N H j₀' tr (.live (.ret v []) s) := by
  have fwd : ∀ {j}, JRuns n M H j₀ tr j → ∃ j', JRuns n N H j₀' tr j' ∧ JLockstep n (JStep n M H) (JStep n N H) j j' := by
    intro j hr
    induction hr with
    | init => exact ⟨_, .init, h⟩
    | step _ hs ih =>
      obtain ⟨a, h1, h2⟩ := ih
      obtain ⟨b, h3, h4⟩ := h2.step.1 _ _ hs
      exact ⟨b, .step h1 h3, h4⟩
  have bwd : ∀ {j'}, JRuns n N H j₀' tr j' → ∃ j, JRuns n M H j₀ tr j ∧ JLockstep n (JStep n M H) (JStep n N H) j j' := by
    clear fwd
    intro j hr
    induction hr with
    | init => exact ⟨_, .init, h⟩
    | step _ hs ih =>
      obtain ⟨a, h1, h2⟩ := ih
      obtain ⟨b, h3, h4⟩ := h2.step.2 _ _ hs
      exact ⟨b, .step h1 h3, h4⟩
  constructor
  · intro hr
    obtain ⟨j', h1, h2⟩ := fwd hr
    have := h2.same
    cases j' with
    | broken => exact this.elim
    | live c s' => obtain ⟨h3, rfl⟩ := this; rw [(same_ret h3).mp rfl] at h1; exact h1
  · intro hr
    obtain ⟨j', h1, h2⟩ := bwd hr
    have := h2.same
    cases j' with
    | broken => exact this.elim
    | live c s' => obtain ⟨h3, rfl⟩ := this; rw [(same_ret h3).mpr rfl] at h1; exact h1

end Joined
