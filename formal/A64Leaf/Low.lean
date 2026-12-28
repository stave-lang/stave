import A64Leaf.Agg
import Leaf.LowerWay
import Leaf.LowerKeep

set_option autoImplicit false

namespace A64Leaf.Low

open Leaf.Lower (Cfg lowerFn lowHint roundHints blame noStray regsOf allRegs mildFn)
open Leaf.Agg (loopHint hidden flatArgs)
open A64Leaf.Agg (tryHints retRegs)

def bodyAt (c : Code) (hint : FnHint) : Nat → Nat → Nat
  | 0, o => o
  | n + 1, o =>
    if hint.entryOff ≤ o then hint.entryOff
    else match c.decodeAt (c.base + BitVec.ofNat 64 o) with
      | some (_, .stp .x 29#5 30#5 (.preIdx 31#5 _)) | some (_, .addSubImm _ .x 31#5 31#5 _ _) | some (_, .addSubImm _ .x 29#5 31#5 _ _) =>
        bodyAt c hint n (o + 4)
      | some (_, i) => if isAllowedPrologueSetup i then bodyAt c hint n (o + 4) else o
      | none => o

def keepsOut (c : Code) (hint : FnHint) (v : Ir.Vid) : Nat → Nat → List LocHint
  | 0, _ => []
  | n + 1, o =>
    if hint.entryOff ≤ o then []
    else match c.decodeAt (c.base + BitVec.ofNat 64 o) with
      | some (_, .str .x 8#5 (.unsignedOff 31#5 i)) => [⟨v, .slotSp (8 * i.toNat) 8, 0, hint.size, false⟩]
      | some (_, .logicReg .orr .x rd 31#5 8#5 .lsl 0#6) => [⟨v, .regX rd.toNat, 0, hint.size, false⟩]
      | _ => keepsOut c hint v n (o + 4)

def outLocs (C : Cfg) (c : Code) (hint : FnHint) : List LocHint :=
  C.out.toList.flatMap fun O => keepsOut c hint O.ptr 24 0 ++ [⟨O.ptr, .regX 8, 0, hint.size, false⟩]

def ways (C : Cfg) (M : Ir.Module) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : List FnHint :=
  let l := lowHint C hint
  let h := { l with locs := l.locs ++ outLocs C c hint, entryOff := bodyAt c hint 24 0 }
  let loop := loopHint (bodyOf M f) h
  [h, followHint M c tenv f h, loop] ++ (roundHints (bodyOf M f) h).filter fun x => x.blocks != loop.blocks

def runWord (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId)
    (w : Nat) (rr : A64.Reg) : Except Refusal Unit :=
  match lowerFn M r f w (false, false) fun _ => ([], []) with
  | none => .error (.unsupportedAbi (blame M r f (false, false)))
  | some (C, M') => tryHints (fun h => checkClosedAt rr cfg M' c h tenv f) (ways C M' c hint tenv f)

def runWords (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Nat → List A64.Reg → Except Refusal Unit
  | _, [] => .ok ()
  | w, x :: xs =>
    match runWord cfg M r c hint tenv f w x with
    | .error e => .error e
    | .ok () => runWords cfg M r c hint tenv f (w + 1) xs

def fillers (n : Nat) (C : Cfg) : List (Ir.Vid × Ir.Ty) × List (Ir.Vid × Ir.Ty) :=
  ([], C.out.toList.flatMap fun O => ((List.range (8 - n)).map fun i => (O.ptr + 1 + i, C.tools.kit.len)) ++ [(O.ptr, C.tools.kit.ptr)])

def runOut (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) (n : Nat) :
    Except Refusal Unit :=
  match lowerFn M r f 0 (true, false) (fillers n) with
  | none => .error (.unsupportedAbi (blame M r f (true, false)))
  | some (C, M1) =>
    match closeFn M1 f with
    | .error e => .error e
    | .ok M2 => tryHints (fun h => checkClosedAt 0#5 cfg M2 c { h with wide := true } tenv f) (ways C M2 c hint tenv f)

def checkLow (cfg : CheckConfig) (M : Ir.Module) (r : Array Nat) (c : Code) (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) :
    Except Refusal Unit :=
  match M.head? f with
  | none => .error (.missingFn f)
  | some h =>
    let T := M.tab.types
    if !noStray tenv c then .error (.unsupportedAbi "a trap without a place")
    else if !mildFn M f then .error (.unsupportedAbi "an operation that does not split into words")
    else if !flatArgs T h || !allRegs T 8 h then .error (.unsupportedAbi "an argument that is not held in registers")
    else match closeFn M f with
      | .error e => .error e
      | .ok M' =>
        if hidden T 1 h then runOut cfg M' r c hint tenv f (h.params.map (regsOf T)).sum
        else runWords cfg M' r c hint tenv f 0 (retRegs.take (max 1 (Leaf.Agg.retLen T h)))

def checkMore (cfg : CheckConfig) (M : Ir.Module) (r : Option (Array Nat)) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv)
    (f : Ir.FnId) : Except Refusal Unit :=
  match A64Leaf.Agg.checkAll cfg M c hint tenv f with
  | .ok () => .ok ()
  | .error e =>
    match r with
    | none => .error e
    | some r =>
      if !Leaf.Agg.splits M f || !hint.frame.holes.isEmpty then .error e
      else match checkLow cfg M r c hint tenv f with
      | .ok () => .ok ()
      | .error e => .error e

end A64Leaf.Low
