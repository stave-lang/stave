import X64Leaf.Agg
import Leaf.LowerWay
import Leaf.LowerKeep

set_option autoImplicit false

namespace X64Leaf.Low

open A64Leaf (Code TrapEnv CheckConfig)
open Leaf.Lower (Cfg lowerFn lowHint blame noStray regsOf allRegs mildFn)
open Leaf.Agg (loopHint hidden)
open X64Leaf.Agg (bodyOf tryHints retRegs)

def ways (C : Cfg) (M : Ir.Module) (hint : A64Leaf.FnHint) (f : Ir.FnId) : List A64Leaf.FnHint :=
  let h := lowHint C hint
  [loopHint (bodyOf M f) h, h, { h with facts := true }]

def runWord (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    (w : Nat) (rr : X64.Reg) : Except Refusal Unit :=
  match lowerFn M r f w (false, false) fun _ => ([], []) with
  | none => .error (.fn "words" (blame M r f (false, false)))
  | some (C, M') =>
    match checkHead M' f hint.frame.holes.length with
    | .error e => .error e
    | .ok () => tryHints (fun h => checkClosedAtX64 rr cfg M' c h tenv f) (ways C M' hint f)

def runWords (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Nat → List X64.Reg → Except Refusal Unit
  | _, [] => .ok ()
  | w, x :: xs =>
    match runWord cfg M r c hint tenv f w x with
    | .error e => .error e
    | .ok () => runWords cfg M r c hint tenv f (w + 1) xs

def runOut (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match lowerFn M r f 0 (true, true) fun C => (C.out.toList.map fun O => (O.ptr, C.tools.kit.ptr), []) with
  | none => .error (.fn "words" (blame M r f (true, true)))
  | some (C, M1) =>
    match closeFn M1 f with
    | .error e => .error e
    | .ok M2 =>
      match checkHead M2 f hint.frame.holes.length with
      | .error e => .error e
      | .ok () => tryHints (fun h => checkClosedAtX64 X64.Reg.rax cfg M2 c h tenv f) (ways C M2 hint f)

def checkLow (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.ir (.missingFn f))
  | some h =>
    let T := M.tab.types
    let out := hidden T 17 h
    if !noStray tenv c then .error (.fn "words" "a trap without a place")
    else if !mildFn M f then .error (.fn "words" "an operation that does not split into words")
    else if !allRegs T (if out then 5 else 6) h then .error (.fn "words" "an argument that is not held in registers")
    else match closeFn M f with
      | .error e => .error e
      | .ok M' =>
        if out then runOut cfg M' r c hint tenv f
        else runWords cfg M' r c hint tenv f 0 (retRegs.take (max 1 (Leaf.Agg.retLen T h)))

def checkMore (cfg : CheckConfig) (M : Ir.Module) (r : Option (Array Nat)) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
    (f : Ir.FnId) : Except Refusal Unit :=
  match X64Leaf.Agg.checkAll cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e =>
    match r with
    | none => .error e
    | some r =>
      if !Leaf.Agg.splits M f || !hint.frame.holes.isEmpty then .error e
      else match checkLow cfg M r c hint tenv f with
      | .ok () => .ok ()
      | .error e => .error e

end X64Leaf.Low
