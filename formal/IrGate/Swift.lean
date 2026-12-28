import IrGate.Kin
import IrLate.Stage
import IrLoops.Seek
import IrMem.Load
import IrScalar.Goal
set_option autoImplicit false

namespace Ir

namespace Scalar

open Arms (Court Trial)

theorem run_out (J : Court) (C : Module) (ps : Array Place) : ∀ (s : Deed) (x : Cfg) (i o : Bool), run (J.out C) ps s x i o = run J ps s x i o
  | .top s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .out s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .both s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .drop s, x, i, o => by simp only [run, run_out J C ps s]
  | .enter qs s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .leave s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .infer k s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .bring l r s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .forkTop s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .forkOut s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .split j s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .case j z s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]
  | .call k, x, i, o => by simp only [run]; rfl
  | .cut k, x, i, o => by simp only [run]; rfl
  | .ret, x, i, o => by simp only [run]; rfl
  | .dead, x, i, o => by simp only [run]

theorem verify_near {B C : Module} {f : FnId} (kit : Kit) (A : Module) (c : Proof) (soft : Bool) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    verify kit A B f c soft = verify kit A C f c soft := by
  have e : ∀ (hs : List FnId) (ps : Array Place) (s : Deed) (x : Cfg), run (judge kit A B f hs soft) ps s x false false =
      run (judge kit A C f hs soft) ps s x false false := fun hs ps s x => run_out (judge kit A C f hs soft) B ps s x false false
  unfold verify
  simp only [(Gate.mix_body h).2, bodies_near h, sig_near h, t, e]

theorem with_near (kit : Kit) (search : Finder) (soft : Bool)
    (s : ∀ A B C f, B.tab = C.tab → B.fn? f = C.fn? f → search A B f = search A C f) : Gate.Near (checkWith kit search soft) := by
  intro A B C f t h
  unfold checkWith onlyOut
  simp only [s A B C f t h, h, verify_near kit A _ soft t h]

theorem plain_near : Gate.Near plain := with_near kit search false (lone_near _)

theorem check_near : Gate.Near check := by
  intro A B C f t h
  unfold check eitherWith
  rw [with_near kit search false (lone_near _) A B C f t h, with_near kit softSearch true (lone_near _) A B C f t h]

theorem plain_over (A B : Module) (f : FnId) (h : plain A B f = .ok ()) : check A B f = .ok () := by
  unfold check eitherWith
  rw [show checkWith kit search false A B f = .ok () from h]

theorem plain_bare (A B : Module) (f : FnId) (h : plain A B f = .ok ()) : given A B f = [] := by
  simp [given, unfit, h, Except.toBool]

def firm : Stage := .of "scalar" plain plain_sound

theorem kin : Gate.Kin firm stage := ⟨plain_near, check_near, plain_over, plain_bare⟩

end Scalar

namespace Loops

open Arms (Court Trial)

theorem aheads_out (J : Court) (C : Module) : ∀ (c : Nat) (x : Cfg), aheads (J.out C) c x = aheads J c x
  | 0, _ => rfl
  | c + 1, x => by
    simp only [aheads, show aheads (J.out C) c = aheads J c from funext (aheads_out J C c)]
    rfl

theorem early_out (J : Court) (C : Module) (x : Cfg) (c : Nat) : early (J.out C) x c = early J x c := by
  unfold early traps
  simp only [aheads_out]
  rfl

theorem run_out (J : Court) (C : Module) (ps : Array Place) : ∀ (s : Script) (x : Cfg) (i o : Bool), run (J.out C) ps s x i o = run J ps s x i o
  | .top s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .out s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .both s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .drop s, x, i, o => by simp only [run, run_out J C ps s]
  | .early c s, x, i, o => by simp only [run, run_out J C ps s, early_out]
  | .enter qs s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .leave s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .forkTop s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .forkOut s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .split j s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .case j z s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]
  | .call k, x, i, o => by simp only [run]; rfl
  | .cut k, x, i, o => by simp only [run]; rfl
  | .ret, x, i, o => by simp only [run]; rfl
  | .dead, x, i, o => by simp only [run]

theorem verify_near {B C : Module} {f : FnId} (kit : Kit) (A : Module) (c : Cert) (soft : Bool) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    verify kit A B f c soft = verify kit A C f c soft := by
  have e : ∀ (hs : List FnId) (ps : Array Place) (s : Script) (x : Cfg), run (judge kit A B f hs soft) ps s x false false =
      run (judge kit A C f hs soft) ps s x false false := fun hs ps s x => run_out (judge kit A C f hs soft) B ps s x false false
  unfold verify
  simp only [(Gate.mix_body h).2, bodies_near h, sig_near h, t, e]

theorem check_near : Gate.Near check := by
  intro A B C f t h
  unfold check checkWith onlyOut
  simp only [show seek false A B f = seek false A C f from lone_near (seekWith false) A B C f t h, h, verify_near Arms.kit A _ false t h]

end Loops

namespace Late

open Elide (rowsOf)

theorem agree_near {A B C : Module} {gone : Nat → Bool} {to : Nat → Option FnId} (h : ∀ k, to k = none) :
    ∀ (as bs : List Inst) (k q : Nat), Elide.agree A B gone to k q as bs = Elide.agree A C gone to k q as bs
  | [], [], _, _ => by simp only [Elide.agree]
  | [], _ :: _, _, _ => by simp only [Elide.agree]
  | a :: as, [], k, q => by simp only [Elide.agree, agree_near (A := A) (B := B) (C := C) h as]
  | a :: as, b :: bs, k, q => by simp only [Elide.agree, h, Elide.swapped, agree_near (A := A) (B := B) (C := C) h as]

section
variable {A B C : Module} {f : FnId}

theorem rows_near (h : B.fn? f = C.fn? f) : rowsOf B f = rowsOf C f := by unfold rowsOf; rw [h]

theorem verify_near {loose : Bool} {c : Elide.Cert} (hs : c.swaps.isEmpty = true) (h : B.fn? f = C.fn? f) :
    Elide.verify loose A B f f c = Elide.verify loose A C f f c := by
  have e := List.isEmpty_iff.mp hs
  have to : ∀ b k, c.to b k = none := fun b k => by unfold Elide.Cert.to; rw [e]; rfl
  have s : ∀ n m b x y, Elide.sameBlock A B c n m b x y = Elide.sameBlock A C c n m b x y := fun n m b x y => by
    unfold Elide.sameBlock
    rw [agree_near (to b)]
  unfold Elide.verify
  simp only [(Gate.mix_body h).1, (Gate.mix_body h).2, sig_near h, rows_near h, s, e, List.all_nil]

theorem one_near {ρ : Past} (h : B.fn? f = C.fn? f) : (one B f ρ).fn? f = (one C f ρ).fn? f := by rw [one_fn, one_fn, h]

theorem proves_near {M N : Module} {loose wide : Bool} {ρ : Past} {p : Seek.Proof} (h : M.fn? f = N.fn? f) :
    proves loose A M f ρ p wide = proves loose A N f ρ p wide := by
  unfold proves
  cases hs : p.cert.swaps.isEmpty with
  | false => simp only [Bool.false_and]
  | true => rw [verify_near hs h, rows_near h]

theorem alone_one (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) (ρ : Past) : A.alone (one B f ρ) f = A.alone (one C f ρ) f :=
  Module.alone_near (show (one B f ρ).tab = (one C f ρ).tab from t) (one_near h)

theorem changes_near (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) : changes A B f = changes A C f := by
  have e1 : ∀ ρ, (one B f ρ).body? f = (one C f ρ).body? f := fun ρ => (Gate.mix_body (one_near h)).2
  unfold changes
  simp only [(Gate.mix_body h).2, e1, alone_one t h]

theorem judged_near (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) (wide : Bool) : judged A B f wide = judged A C f wide := by
  have r : ∀ ρ, rowsOf (one B f ρ) f = rowsOf (one C f ρ) f := fun ρ => rows_near (one_near h)
  have q : ∀ ρ p, proves false A (one B f ρ) f ρ p wide = proves false A (one C f ρ) f ρ p wide := fun ρ p => proves_near (one_near h)
  unfold judged search
  simp only [changes_near t h, alone_one t h, r, q]

theorem loosely_near (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) : loosely A B f = loosely A C f := by
  have r : ∀ ρ, rowsOf (one B f ρ) f = rowsOf (one C f ρ) f := fun ρ => rows_near (one_near h)
  have q : ∀ ρ p, proves true A (one B f ρ) f ρ p true = proves true A (one C f ρ) f ρ p true := fun ρ p => proves_near (one_near h)
  have g : ∀ ρ gs, Elide.tight A (one B f ρ) f gs = Elide.tight A (one C f ρ) f gs := fun ρ gs => by unfold Elide.tight; rw [r]
  unfold loosely search
  simp only [changes_near t h, alone_one t h, r, q, g]

end

def sure : Check := fun A B f => judged A B f false

theorem sure_over (A B : Module) (f : FnId) (h : sure A B f = .ok ()) : check A B f = .ok () := by
  unfold check
  rw [show judged A B f false = .ok () from h]

theorem sure_bare (A B : Module) (f : FnId) (h : sure A B f = .ok ()) : given A B f = [] := by
  have h : judged A B f false = .ok () := h
  have l : lax A B f = false := by simp [lax, okay, h, Except.toBool]
  unfold given
  split
  · rfl
  · rw [ite_eq_right (by rw [l]; simp), ite_eq_left (by rw [h]; rfl)]

theorem sure_sound {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B) (p : Pairwise sure A B) : Refines W A B :=
  Opt.Stage.bare_sound (s := stage) sober hA hB ⟨p.1, p.2.1, fun f => (p.2.2 f).imp_right fun ⟨a, k⟩ => ⟨a, by
    show Opt.Stage.bare stage A B f = .ok ()
    unfold Opt.Stage.bare
    rw [show stage.given A B f = [] from sure_bare A B f k]
    exact sure_over A B f k⟩⟩

def sureStage : Stage := .of "late" sure sure_sound

theorem sure_near : Gate.Near sure := fun _ _ _ _ t h => judged_near t h false

theorem check_near : Gate.Near check := by
  intro A B C f t h
  unfold check
  simp only [judged_near t h, loosely_near t h]

theorem kin : Gate.Kin sureStage stage := ⟨sure_near, check_near, sure_over, sure_bare⟩

end Late

namespace Opt.Load

open Arms (Court Trial judge)

theorem run_out (J : Court) (C : Module) (ps : Array Site) : ∀ (s : Script) (x : Sit) (i o : Bool), run (J.out C) ps s x i o = run J ps s x i o
  | .top s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .out s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .both s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .drop s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .enter qs s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .leave s, x, i, o => by simp only [run, run_out J C ps s]; rfl
  | .forkTop s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .forkOut s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .split j s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]; rfl
  | .case j z s t, x, i, o => by simp only [run, run_out J C ps s, run_out J C ps t]
  | .call k, x, i, o => by simp only [run]; rfl
  | .cut k, x, i, o => by simp only [run]; rfl
  | .ret, x, i, o => by simp only [run]; rfl
  | .dead, x, i, o => by simp only [run]

section
variable {A B C : Module} {f : FnId}

theorem secret_near (h : B.fn? f = C.fn? f) : secret B f = secret C f := by
  have b := (Gate.mix_body h).2
  unfold secret privates
  rw [b]

theorem grants_near (h : B.fn? f = C.fn? f) : grants A B f = grants A C f := by
  have b := (Gate.mix_body h).2
  unfold grants early
  rw [b]

theorem gift_near (h : B.fn? f = C.fn? f) : gift A B f = gift A C f := by
  have b := (Gate.mix_body h).2
  unfold gift tally
  simp only [b, secret_near h, grants_near h]

theorem given_near (h : B.fn? f = C.fn? f) : given A B f = given A C f := by
  unfold given lends
  simp only [(Gate.mix_body h).1, (Gate.mix_body h).2, gift_near h, grants_near h]

end

theorem verify_near {B C : Module} {f : FnId} (kit : Kit) (A : Module) (c : Cert) (soft : Bool) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    verify kit A B f c soft = verify kit A C f c soft := by
  have e : ∀ (hs : List FnId) (ps : Array Site) (s : Script) (x : Sit), run (judge kit A B f hs soft) ps s x false false =
      run (judge kit A C f hs soft) ps s x false false := fun hs ps s x => run_out (judge kit A C f hs soft) B ps s x false false
  unfold verify
  simp only [(Gate.mix_body h).2, bodies_near h, sig_near h, gift_near h, t, e]

theorem check_near : Gate.Near check := by
  intro A B C f t h
  unfold check checkWith onlyOut
  simp only [show search A B f = search A C f from lone_near (seek kit Arms.opts) A B C f t h, h, verify_near kit A _ false t h]

theorem strict_near : Gate.Near (Opt.Stage.strict stage sober).check := by
  intro A B C f t h
  show Opt.Stage.bare stage A B f = Opt.Stage.bare stage A C f
  unfold Opt.Stage.bare
  rw [show stage.given A B f = stage.given A C f from given_near h, show stage.check A B f = stage.check A C f from check_near A B C f t h]

theorem kin : Gate.Kin (Opt.Stage.strict stage sober) stage where
  near := strict_near
  far := check_near
  over A B f h := by
    have h : Opt.Stage.bare stage A B f = .ok () := h
    unfold Opt.Stage.bare at h
    split at h
    · exact h
    · cases h
  bare A B f h := by
    have h : Opt.Stage.bare stage A B f = .ok () := h
    unfold Opt.Stage.bare at h
    split at h
    · assumption
    · cases h

end Opt.Load

end Ir
