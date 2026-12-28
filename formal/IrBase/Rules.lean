import IrKit
set_option autoImplicit false

namespace Ir.Base

open Tab

def makeRun (T : Tables) (op : Op) (_ : Option Ty) (_ : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .sliceMake, [a, n] => if (a.strip T.types).same a then none else some (.app .sliceMake none [] [a.strip T.types, n])
  | _, _ => none

def makeRule : Rule where
  run := makeRun
  sound {F T φ op ty tys as t} _ty h := by
    unfold makeRun at h
    split at h
    · rename_i a n
      split at h
      · cases h
      · cases h
        show Got.val (some (.fat (a.eval F T φ).word (n.eval F T φ).word)) =
          .val (some (.fat ((a.strip T.types).eval F T φ).word (n.eval F T φ).word))
        rw [strip_word]
    · cases h

def wordRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, tys, as with
  | .cast .exact, some u :: tl, [a] =>
    if T.types.plain (.cast .exact) ty (some u :: tl) && T.types.thin u && (T.types.key (ty.getD 0)).isInt then
      some (.app (.cast .exact) ty (some u :: tl) [mkOff (a.strip T.types) 0])
    else none
  | _, _, _ => none

def wordRule : Rule where
  run := wordRun
  sound {F T φ op ty tys as t} h k := by
    unfold wordRun at k
    split at k
    · rename_i u tl a
      split at k
      · rename_i hc
        cases k
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hp, hu⟩, _⟩ := hc
        obtain ⟨w, hw⟩ := ok_thin (h 0 u (a.eval F T φ) rfl rfl) hu
        have e : (mkOff (a.strip T.types) 0).eval F T φ = a.eval F T φ := by
          rw [mkOff_eval, strip_word, BitVec.add_zero, hw]; rfl
        simp only [Tm.eval, Tm.evals, e, got_plain hp rfl, runScalar, Got.out]
      · cases k
    · cases k

def kit : Kit := { rules := makeRule :: baseRules ++ [wordRule] }

def opts : Seek.Options := {}

theorem pairs : kit.pairs = (· == ·) := rfl

end Ir.Base
