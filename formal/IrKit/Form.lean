import IrKit.Config
set_option autoImplicit false

namespace Ir

open Tab

structure Form where
  run : Tables → Op → Option Ty → List (Option Ty) → List Tm → Option (List (Option Ty) × List Tm)
  sound : ∀ {F : Fixed} {T : Tables} {φ : Nat → Val} {op : Op} {ty : Option Ty} {tys us : List (Option Ty)} {as bs : List Tm},
    run T op ty tys as = some (us, bs) → ∀ (m : Mem) (fill : Raw),
      act F T m fill op ty tys (Tm.evals F T φ as) = act F T m fill op ty us (Tm.evals F T φ bs)

def formOf (fs : List Form) (T : Tables) (tab : Tab) (a : Inst) (as : List Tm) : Tab × List (Option Ty) × List Tm :=
  match fs.findSome? fun f => f.run T a.op a.ty a.tys (tab.peek 1 as) with
  | some (us, bs) => if Tm.uptos tab.size bs then let r := puts tab bs; (r.1, us, r.2) else (tab, a.tys, as)
  | none => (tab, a.tys, as)

structure Formed (F : Fixed) (T : Tables) (tab : Tab) (φ : Nat → Val) (a : Inst) (as : List Tm)
    (r : Tab × List (Option Ty) × List Tm) (ψ : Nat → Val) : Prop where
  fit : Fit F T r.1 ψ
  agree : Agree tab.size φ ψ
  size : tab.size ≤ r.1.size
  uptos : Tm.uptos r.1.size r.2.2 = true
  same : ∀ (m : Mem) (fill : Raw), act F T m fill a.op a.ty a.tys (Tm.evals F T φ as) =
    act F T m fill a.op a.ty r.2.1 (Tm.evals F T ψ r.2.2)

theorem formOf_spec {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val} (fs : List Form) (a : Inst) {as : List Tm}
    (h : Fit F T tab φ) (ha : Tm.uptos tab.size as = true) : ∃ ψ, Formed F T tab φ a as (formOf fs T tab a as) ψ := by
  have keep : ∃ ψ, Formed F T tab φ a as (tab, a.tys, as) ψ := ⟨φ, h, fun _ _ => rfl, Nat.le_refl _, ha, fun _ _ => rfl⟩
  unfold formOf
  split
  · rename_i us bs e
    split
    · rename_i hu
      obtain ⟨f, _, hf⟩ := List.exists_of_findSome?_eq_some e
      obtain ⟨ψ, g⟩ := puts_spec bs h hu
      refine ⟨ψ, g.fit, g.agree, g.size, g.uptos, fun m fill => ?_⟩
      rw [← (peek_spec h 1 as ha).1, f.sound hf m fill, g.evals]
    · exact keep
  · exact keep

section
variable {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {ty : Option Ty}

theorem act_load (tys : List (Option Ty)) (as : List Val) :
    act F T m fill .load ty tys as = loadAt T.types m fill (as.getD 0 (.int 0)).word (ty.getD 0) := rfl

theorem act_store (tys : List (Option Ty)) (as : List Val) :
    act F T m fill .store ty tys as =
      storeAt T.types m (as.getD 0 (.int 0)).word (T.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)) := rfl

theorem act_vecMem (o : VecMem) (tys : List (Option Ty)) (as : List Val) :
    act F T m fill (.vecMem o) ty tys as = vecMem T.types m fill o ty tys as := rfl

theorem vecPlan_word {T : Types} {o : VecMem} (h : o.tests = false) {tys us : List (Option Ty)} {a b : Val} {vs : List Val}
    (hw : a.word = b.word) (ht : o.loads = true ∨ tys.getD 2 none = us.getD 2 none) :
    vecPlan T o ty tys (a :: vs) = vecPlan T o ty us (b :: vs) := by
  unfold vecPlan
  have e : (if o.loads then ty.getD 0 else (tys.getD 2 none).getD 0) = (if o.loads then ty.getD 0 else (us.getD 2 none).getD 0) := by
    rcases ht with ht | ht
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ht]
  dsimp only
  rw [e]
  cases o <;> first | (cases h; done) | simp only [VecMem.tests, Bool.false_and, List.getD_cons_zero, hw, List.getD_cons_succ]

end

def bareRun (T : Tables) (op : Op) (_ : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option (List (Option Ty) × List Tm) :=
  match op, as with
  | .load, a :: as => some ([], a.strip T.types :: as)
  | .store, a :: as => some ([tys.getD 0 none], a.strip T.types :: as)
  | .vecMem o, a :: as => if o.tests then none else some (if o.loads then [] else [none, none, tys.getD 2 none], a.strip T.types :: as)
  | _, _ => none

def bareForm : Form where
  run := bareRun
  sound {F T φ op ty tys us as bs} h m fill := by
    unfold bareRun at h
    split at h
    · rename_i a as; cases h
      simp only [act_load, Tm.evals, List.getD_cons_zero, strip_word]
    · rename_i a as; cases h
      simp only [act_store, Tm.evals, List.getD_cons_zero, strip_word, List.getD_cons_succ]
    · rename_i o a as
      split at h
      · cases h
      · rename_i ho
        cases h
        have ho : o.tests = false := by simpa using ho
        have hw := (strip_word (F := F) (T := T) (φ := φ) a).symm
        simp only [act_vecMem, Tm.evals]
        unfold vecMem
        rw [vecPlan_word ho hw (us := if o.loads then [] else [none, none, tys.getD 2 none]) (by cases o.loads <;> simp)]
        rfl
    · cases h

def baseForms : List Form := [bareForm]

end Ir
