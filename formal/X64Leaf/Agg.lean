import X64Leaf.Check
import Leaf.Agg
import Leaf.Value

set_option autoImplicit false

namespace X64Leaf.Agg

open A64Leaf (Code TrapEnv CheckConfig)
open Leaf (Loc Abi)
open Leaf.Agg (Cfg splitFn splitHint loopHint abiFrom retLen argLocs hidden flatArgs tameFn splitOut outOf Out Params)

def retRegs : List X64.Reg := [X64.Reg.rax, X64.Reg.rdx]

def outAbi (M : Ir.Module) (h : Ir.Head) : Abi X64.Reg :=
  ⟨argLocs M.tab.types (argRegs.drop 1) h.params, [X64.Reg.rax], 0, some X64.Reg.rdi⟩

def abiOf (M : Ir.Module) (f : Ir.FnId) : Abi X64.Reg :=
  match M.head? f with
  | none => abiFrom argRegs retRegs M f
  | some h => if hidden M.tab.types 17 h then outAbi M h else abiFrom argRegs retRegs M f

def bodyOf (M : Ir.Module) (f : Ir.FnId) : Array Ir.Block := (M.body? f).getD #[]

def hintsFor (C : Cfg) (M : Ir.Module) (hint : A64Leaf.FnHint) (f : Ir.FnId) : List A64Leaf.FnHint :=
  let h := splitHint C hint
  [h, { h with facts := true }, loopHint (bodyOf M f) h]

def tryHints (check : A64Leaf.FnHint → Except Refusal Unit) : List A64Leaf.FnHint → Except Refusal Unit
  | [] => .error (.fn "abi" "no hint")
  | [h] => check h
  | h :: hs =>
    match check h with
    | .ok () => .ok ()
    | .error e => if e.inBlock then tryHints check hs else .error e

def checkWord (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    (w : Nat) (rr : X64.Reg) : Except Refusal Unit :=
  match splitFn M f w with
  | none => .error (.fn "words" "a value of this type or an operation on it does not split into words")
  | some (C, M') =>
    match checkHead M' f hint.frame.holes.length with
    | .error e => .error e
    | .ok () => tryHints (fun h => checkClosedAtX64 rr cfg M' c h tenv f) (hintsFor C M' hint f)

def checkWords (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Nat → List X64.Reg → Except Refusal Unit
  | _, [] => .ok ()
  | w, r :: rs =>
    match checkWord cfg M c hint tenv f w r with
    | .error e => .error e
    | .ok () => checkWords cfg M c hint tenv f (w + 1) rs

def checkPlain (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.ir (.missingFn f))
  | some h =>
    if Leaf.Agg.plain M.tab.types h && tameFn M f then
      match closeFn M f with
      | .error e => .error e
      | .ok M' => checkWords cfg M' c hint tenv f 0 (retRegs.take (max 1 (retLen M.tab.types h)))
    else .error (.fn "words" "an argument or a result that is not held in one or two registers")

def checkAgg (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  if hint.frame.holes.isEmpty then checkPlain cfg M c hint tenv f
  else .error (.fn "words" "slots of the program without their function")

def mkOut (T : Ir.Types) (overlap : Bool) (C : Cfg) (t : Ir.Ty) : Option (Out × Params × Params) :=
  (outOf T C t true overlap).map fun O => (O, [(O.ptr, C.kit.ptr)], [])

def checkStored (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    (overlap : Bool) : Except Refusal Unit :=
  match splitOut M f (mkOut M.tab.types overlap) with
  | none => .error (.fn "words" "the result does not split into scalars that can be stored")
  | some (C, M1) =>
    match closeFn M1 f with
    | .error e => .error e
    | .ok M2 =>
      match checkHead M2 f hint.frame.holes.length with
      | .error e => .error e
      | .ok () => tryHints (fun h => checkClosedAtX64 X64.Reg.rax cfg M2 c h tenv f) (hintsFor C M2 hint f)

def checkOut (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.ir (.missingFn f))
  | some h =>
    if hint.frame.holes.isEmpty && flatArgs M.tab.types h && hidden M.tab.types 17 h && tameFn M f then
      match closeFn M f with
      | .error e => .error e
      | .ok M' =>
        match checkStored cfg M' c hint tenv f false with
        | .ok () => .ok ()
        | .error e =>
          match checkStored cfg M' c hint tenv f true with
          | .ok () => .ok ()
          | .error _ => .error e
    else .error (.fn "words" "an argument or a result that is not held in one or two registers")

def checkAll (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match checkBoth cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e =>
    if !Leaf.Agg.splits M f then .error e
    else match checkAgg cfg M c hint tenv f with
    | .ok () => .ok ()
    | .error (.fn "words" _) =>
      match checkOut cfg M c hint tenv f with
      | .ok () => .ok ()
      | .error (.fn "words" _) => .error e
      | .error e => .error e
    | .error e => .error e

end X64Leaf.Agg
