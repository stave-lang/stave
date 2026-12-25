import IrKit
set_option autoImplicit false

namespace Ir.Calls

def anyInt (T : Types) (u : Option Ty) : Option Ty :=
  match u with
  | some t => match T.key t with | .int _ _ => none | _ => some t
  | none => none

def castRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op with
  | .cast c => if T.types.param (.cast c) (ty.getD 0) (T.types.keysOf tys) && tys.any (fun u => u != anyInt T.types u) then
      some (.app (.cast c) ty (tys.map (anyInt T.types)) as) else none
  | _ => none

theorem keys_anyInt (T : Types) (tys : List (Option Ty)) :
    (T.keysOf tys).map Key.plain = (T.keysOf (tys.map (anyInt T))).map Key.plain := by
  unfold Types.keysOf
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  cases u with
  | none => rfl
  | some t =>
    simp only [Function.comp_apply, anyInt]
    cases h : T.key t <;> simp only [Key.plain, h]

def castRule : Rule where
  run := castRun
  sound {F T φ op ty tys as t} _ k := by
    unfold castRun at k
    split at k
    · rename_i c
      split at k
      · rename_i hp
        rw [Bool.and_eq_true] at hp
        cases k
        obtain ⟨v, hv⟩ := got_sure (op := .cast c) rfl F T ty tys (Tm.evals F T φ as)
        have same : got F T (.cast c) ty tys (Tm.evals F T φ as) =
            got F T (.cast c) ty (tys.map (anyInt T.types)) (Tm.evals F T φ as) := by
          unfold got
          rw [act_plain F T _ _ (.cast c) ty tys _ _ (keys_anyInt T.types tys) hp.1]
        rw [Tm.eval, ← same, hv]; rfl
      · cases k
    · cases k

end Ir.Calls
