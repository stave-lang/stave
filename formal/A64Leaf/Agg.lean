import A64Leaf.Leaf
import Leaf.Agg
import Leaf.Value

set_option autoImplicit false

namespace A64Leaf.Agg

open Leaf (Loc Abi)
open Leaf.Agg (tameFn Cfg splitFn plain splits splitHint loopHint abiFrom retLen argLocs hidden flatArgs splitOut outOf Out Params)

def argRegs : List A64.Reg := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5]

def retRegs : List A64.Reg := [0#5, 1#5]

def outAbi (M : Ir.Module) (h : Ir.Head) : Abi A64.Reg := ⟨argLocs M.tab.types argRegs h.params, [], 0, some 8#5⟩

def abiOf (M : Ir.Module) (f : Ir.FnId) : Abi A64.Reg :=
  match M.head? f with
  | none => abiFrom argRegs retRegs M f
  | some h => if hidden M.tab.types 1 h then outAbi M h else abiFrom argRegs retRegs M f

def hintsFor (C : Cfg) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : List FnHint :=
  let h := splitHint C hint
  [h, followHint M c tenv f h, loopHint (bodyOf M f) h]

def tryHints (check : FnHint → Except Refusal Unit) : List FnHint → Except Refusal Unit
  | [] => .error (.unsupportedAbi "no hint")
  | [h] => check h
  | h :: hs =>
    match check h with
    | .ok () => .ok ()
    | .error e => if e.inBlock then tryHints check hs else .error e

def checkWord (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) (w : Nat)
    (rr : A64.Reg) : Except Refusal Unit :=
  match splitFn M f w with
  | none => .error (.unsupportedAbi "a value of this type or an operation on it does not split into words")
  | some (C, M') =>
    tryHints (fun h => checkClosedAt rr cfg M' c h tenv f) (hintsFor C M' c hint tenv f)

def checkWords (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Nat → List A64.Reg → Except Refusal Unit
  | _, [] => .ok ()
  | w, r :: rs =>
    match checkWord cfg M c hint tenv f w r with
    | .error e => .error e
    | .ok () => checkWords cfg M c hint tenv f (w + 1) rs

def checkPlain (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.missingFn f)
  | some h =>
    if plain M.tab.types h && tameFn M f then
      match closeFn M f with
      | .error e => .error e
      | .ok M' => checkWords cfg M' c hint tenv f 0 (retRegs.take (max 1 (retLen M.tab.types h)))
    else .error (.unsupportedAbi "an argument or a result that is not held in one or two registers")

def checkAgg (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  if hint.frame.holes.isEmpty then checkPlain cfg M c hint tenv f
  else .error (.unsupportedAbi "slots of the program without their function")

def fillers (C : Cfg) (O : Out) (n : Nat) : Params := (List.range n).map fun i => (O.ptr + 1 + i, C.kit.len)

def wordsIn (C : Cfg) : Nat := ((C.shapes[0]?.getD []).flatMap (·.types C)).length

def mkOut (T : Ir.Types) (overlap : Bool) (C : Cfg) (t : Ir.Ty) : Option (Out × Params × Params) :=
  if wordsIn C ≤ 8 then
    (outOf T C t false overlap).map fun O => (O, [], fillers C O (8 - wordsIn C) ++ [(O.ptr, C.kit.ptr)])
  else none

def checkStored (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    (overlap : Bool) : Except Refusal Unit :=
  match splitOut M f (mkOut M.tab.types overlap) with
  | none => .error (.unsupportedAbi "the result does not split into scalars that can be stored")
  | some (C, M1) =>
    match closeFn M1 f with
    | .error e => .error e
    | .ok M2 =>
      tryHints (fun h => checkClosedAt 0#5 cfg M2 c { h with wide := true } tenv f) (hintsFor C M2 c hint tenv f)

def checkOut (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.missingFn f)
  | some h =>
    if hint.frame.holes.isEmpty && flatArgs M.tab.types h && hidden M.tab.types 1 h && tameFn M f then
      match closeFn M f with
      | .error e => .error e
      | .ok M' =>
        match checkStored cfg M' c hint tenv f false with
        | .ok () => .ok ()
        | .error e =>
          match checkStored cfg M' c hint tenv f true with
          | .ok () => .ok ()
          | .error _ => .error e
    else .error (.unsupportedAbi "an argument or a result that is not held in one or two registers")

def checkAll (cfg : CheckConfig) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match checkBoth cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e =>
    if !splits M f then .error e
    else match misplaced (bodyOf M f) hint.blocks with
    | some e => .error e
    | none =>
      match checkAgg cfg M c hint tenv f with
      | .ok () => .ok ()
      | .error (.unsupportedAbi _) =>
        match checkOut cfg M c hint tenv f with
        | .ok () => .ok ()
        | .error (.unsupportedAbi _) => .error e
        | .error e => .error e
      | .error e => .error e

end A64Leaf.Agg
