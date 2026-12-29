import A64Stave.Statement

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Prog Env Blocks Calls Eqs iter noMem AllArgs)
open Ir (Module FnId)

abbrev Quick := (w : Width) → List A64Run.Val → Option (BitVec w.bits)

def Below (C' C : Calls) : Prop :=
  (∀ w g as, C'.t w g as = C.t w g as) ∧ ∀ w g as v, C'.p w g as = some v → C.p w g as = some v

theorem Below.refl (C : Calls) : Below C C := ⟨fun _ _ _ => rfl, fun _ _ _ _ h => h⟩

theorem run_mono {rw : Width} {C' C : Calls} (hc : Below C' C) {F' F : Blocks rw} (hF : ∀ h as m r, F' h as m = some r → F h as m = some r)
    (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : A64Run.Mem) (r : BitVec rw.bits), p.run C' F' n ρ m = some r → p.run C F n ρ m = some r := by
  induction p with
  | ret e => exact fun n ρ m r h => h
  | bind w q k ih => exact fun n ρ m r h => ih _ _ _ r h
  | ite c a b iha ihb =>
    intro n ρ m r h
    simp only [Prog.run] at h ⊢
    cases hq : c.ev ρ <;> simp only [hq, Bool.false_eq_true, ite_false, ite_true] at h ⊢
    · exact ihb _ _ _ r h
    · exact iha _ _ _ r h
  | jump h as => exact fun n ρ m r hr => hF _ _ _ r hr
  | callT w g as k ih =>
    intro n ρ m r h
    simp only [Prog.run, A64Run.onTop_eq] at h ⊢
    rw [← hc.1]
    exact ih _ _ _ r h
  | callP w g as k ih =>
    intro n ρ m r h
    simp only [Prog.run, A64Run.onTop_eq, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, hc.2 _ _ _ _ h1, ih _ _ _ r h2⟩
  | load w o k ih =>
    intro n ρ m r h
    simp only [Prog.run, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, h1, ih _ _ _ r h2⟩
  | store w s o v k ih =>
    intro n ρ m r h
    simp only [Prog.run, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m', h1, h2⟩ := h
    exact ⟨m', h1, ih _ _ _ r h2⟩
  | loadN hf o k ih =>
    intro n ρ m r h
    simp only [Prog.run, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, h1, ih _ _ _ r h2⟩
  | storeN hf s o v k ih =>
    intro n ρ m r h
    simp only [Prog.run, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨m', h1, h2⟩ := h
    exact ⟨m', h1, ih _ _ _ r h2⟩

theorem iter_mono {u : A64Run.Fn} {ps : List Prog} {C' C : Calls} (hc : Below C' C) (k : Nat) :
    ∀ h as m r, iter u ps C' k h as m = some r → iter u ps C k h as m = some r := by
  induction k with
  | zero => intro h as m r hr; cases hr
  | succ k ih => exact fun h as m r hr => run_mono hc ih _ _ _ _ r hr

def quick (u : A64Run.Fn) (ps : List Prog) (C : Calls) (k : Nat) (as : List A64Run.Val) : Option (BitVec u.sig.ret.bits) :=
  bif wdsAre as u.sig.args then iter u ps C k 0 as noMem else none

theorem quick_ok {fl : Bool} {M : Module} {f : FnId} {u : A64Run.Fn} {ps : List Prog} {C' C : Calls} {cert : Cert} {F : Blocks u.sig.ret} (hb : Below C' C)
    (hu : u.check ps = true) (hc : checkK fl M f u ps cert = true) (he : Eqs u ps C F) {k : Nat} {as : List A64Run.Val} {r : BitVec u.sig.ret.bits}
    (h : quick u ps C' k as = some r) : as.map A64Run.Val.wd = u.sig.args ∧ F 0 as noMem = some r := by
  unfold quick at h
  cases hw : wdsAre as u.sig.args <;> rw [hw] at h
  · cases h
  have hw := wdsAre_ok hw
  have h0 := check_sig hc
  exact ⟨hw, some_of_iter hu (parts hc).range he k 0 as noMem r h0.1 (hw.trans h0.2.symm) (iter_mono hb k _ _ _ _ h)⟩

def toWidth (v : Width) (d : List A64Run.Val → Option (BitVec v.bits)) : Quick := fun w as =>
  match v, w, d with
  | .w, .w, d => d as
  | .x, .x, d => d as
  | _, _, _ => none

def never : Quick := fun _ _ => none

def withQuick (C : Calls) (qs : List Quick) : Calls := ⟨C.t, fun w g as => match qs[g]? with
  | some q => q w as
  | none => none⟩

def Fits (C : Calls) (g : Nat) (q : Quick) : Prop := ∀ w as v, q w as = some v → C.p w g as = some v

def AllFit (C : Calls) : List Quick → Nat → Prop
  | [], _ => True
  | q :: qs, g => Fits C g q ∧ AllFit C qs (g + 1)

theorem fits_never (C : Calls) (g : Nat) : Fits C g never := fun _ _ _ h => by cases h

theorem fits_quick {C : Calls} {g : Nat} {u : A64Run.Fn} {ps : List Prog} {C' : Calls} {k : Nat} {F : List A64Run.Val → Option (BitVec u.sig.ret.bits)}
    (h : ∀ as r, quick u ps C' k as = some r → as.map A64Run.Val.wd = u.sig.args ∧ F as = some r)
    (he : AllArgs u.sig.args fun as => C.p u.sig.ret g as = F as) : Fits C g (toWidth u.sig.ret (quick u ps C' k)) := by
  have key (v : Width) (d : List A64Run.Val → Option (BitVec v.bits)) (hd : ∀ as r, d as = some r → C.p v g as = some r) : Fits C g (toWidth v d) := by
    intro w as r hr
    cases v <;> cases w
    · exact hd as r hr
    · cases hr
    · cases hr
    · exact hd as r hr
  exact key _ _ fun as r hr => (he.use (h as r hr).1).trans (h as r hr).2

theorem below_of {C : Calls} {qs : List Quick} (h : AllFit C qs 0) : Below (withQuick C qs) C := by
  have look (l : List Quick) (j : Nat) (h : AllFit C l j) (g : Nat) (q : Quick) (hq : l[g]? = some q) : Fits C (j + g) q := by
    induction l generalizing j g with
    | nil => cases hq
    | cons a t ih =>
      cases g with
      | zero => cases hq; exact h.1
      | succ g => rw [show j + (g + 1) = j + 1 + g by omega]; exact ih (j + 1) h.2 g hq
  refine ⟨fun _ _ _ => rfl, fun w g as v hv => ?_⟩
  have hv : (match qs[g]? with | some q => q w as | none => none) = some v := hv
  split at hv
  · rename_i q hq
    have := look qs 0 h g q hq
    rw [Nat.zero_add] at this
    exact this w as v hv
  · cases hv

def answer {n : Nat} (o : Option (BitVec n)) : Nat :=
  match o with
  | some r => r.toNat + 1
  | none => 0

theorem live_of {n k : Nat} {o : Option (BitVec n)} {d : Option (BitVec n)} (h : ∀ r, o = some r → d = some r) (ha : Nat.beq (answer o) (k + 1) = true) :
    d = some (BitVec.ofNat n k) := by
  have h1 := Nat.eq_of_beq_eq_true ha
  cases o with
  | none => cases h1
  | some r =>
    rw [h r rfl, ← Nat.succ.inj h1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end A64Stave
