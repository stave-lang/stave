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

def kit : Kit := { rules := makeRule :: baseRules }

def opts : Seek.Options := {}

theorem pairs : kit.pairs = (· == ·) := rfl

end Ir.Base
