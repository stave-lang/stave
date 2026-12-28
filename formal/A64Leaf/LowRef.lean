import A64Leaf.Low

set_option autoImplicit false

namespace A64Leaf.Low

open Leaf.Lower (Cfg lowerRef blame byRef noStray regsOf mildFn)
open Leaf.Agg (hidden flatArgs)
open A64Leaf.Agg (tryHints retRegs)

def refWord (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    (w : Nat) (rr : A64.Reg) : Except Refusal Unit :=
  match lowerRef M r f w (false, false) fun _ => ([], []) with
  | none => .error (.unsupportedAbi (blame M r f (false, false)))
  | some (C, M') => tryHints (fun h => checkClosedAt rr cfg M' c h tenv f) (ways C M' c hint tenv f)

def refWords (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Nat → List A64.Reg → Except Refusal Unit
  | _, [] => .ok ()
  | w, x :: xs =>
    match refWord cfg M r c hint tenv f w x with
    | .error e => .error e
    | .ok () => refWords cfg M r c hint tenv f (w + 1) xs

def refOut (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) (n : Nat) :
    Except Refusal Unit :=
  match lowerRef M r f 0 (true, false) (fillers n) with
  | none => .error (.unsupportedAbi (blame M r f (true, false)))
  | some (C, M1) =>
    match closeFn M1 f with
    | .error e => .error e
    | .ok M2 => tryHints (fun h => checkClosedAt 0#5 cfg M2 c { h with wide := true } tenv f) (ways C M2 c hint tenv f)

def refLen (T : Ir.Types) (t : Ir.Ty) : Nat := if byRef T t then 1 else regsOf T t

def checkRef (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.missingFn f)
  | some h =>
    let T := M.tab.types
    if !noStray tenv c then .error (.unsupportedAbi "a trap without a place")
    else if !mildFn M f then .error (.unsupportedAbi "an operation that does not split into words")
    else if 8 < (h.params.map (refLen T)).sum then .error (.unsupportedAbi "an argument that is not held in registers")
    else match closeFn M f with
      | .error e => .error e
      | .ok M' =>
        if hidden T 1 h then refOut cfg M' r c hint tenv f (h.params.map (refLen T)).sum
        else refWords cfg M' r c hint tenv f 0 (retRegs.take (max 1 (Leaf.Agg.retLen T h)))

def checkEvery (cfg : CheckConfig) (M : Ir.Module) (rs : Option (Array Nat)) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
    (f : Ir.FnId) : Except Refusal Unit :=
  match checkMore cfg M rs c hint tenv f with
  | .ok () => .ok ()
  | .error e =>
    match rs, M.head? f with
    | some r, some h =>
      if flatArgs M.tab.types h || !hint.frame.holes.isEmpty then .error e
      else match checkRef cfg M r c hint tenv f with
      | .ok () => .ok ()
      | .error e => .error e
    | _, _ => .error e

end A64Leaf.Low
