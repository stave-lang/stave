import A64Leaf.Lane
import Leaf.Live

set_option autoImplicit false

namespace A64Leaf

def closeFn (M : Ir.Module) (f : Ir.FnId) : Except Refusal Ir.Module :=
  match Leaf.Live.closeFn M f with
  | .ok M' => .ok M'
  | .error (.body f) => .error (.missingBody f)
  | .error (.untyped i v) => .error (.badLocHint i v "a value without a type lives into this block")
  | .error .first => .error (.badBlockHint 0 "values live into the first block or arguments that do not fit")

def checkLeaf (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit :=
  if !hint.frame.holes.isEmpty then .error (.hasFrame "slots of the program without their function")
  else match closeFn M f with
  | .error e => .error e
  | .ok M' =>
    match checkClosed cfg M' c hint tenv f with
    | .ok () => .ok ()
    | .error e => if Lane.any cfg M' c hint tenv f then .ok () else .error e

def isHop (b : Ir.Block) : Bool :=
  match b.insts.toList, b.term with
  | [], .br _ | [], .ret _ | [], .unreachable => true
  | i :: _, _ =>
    match i.op with
    | .panic _ => true
    | _ => false
  | _, _ => false

def needsCut (c : Code) (tenv : TrapEnv) (blocks : Array Ir.Block) : BlockHint → Bool
  | .bypassed _ => false
  | .atPc bi off =>
    bi == 0 || !((blocks[bi]?.map isHop).getD false || (decodeTrapStub c tenv (c.base + BitVec.ofNat 64 off)).isSome)

def closer (off : Nat) (a b : LocHint) : LocHint :=
  if a.lo ≤ off && off < a.hi then a
  else if b.lo ≤ off && (off < b.hi || off < a.lo || a.lo < b.lo) then b
  else a

def nearLoc (locs : List LocHint) (off : Nat) (v : Ir.Vid) : Option LocHint :=
  locs.foldl (fun best lh => if lh.val == v then some (match best with
    | none => lh
    | some b => closer off b lh) else best) none

def guessLocs (blocks : Array Ir.Block) (locs : List LocHint) : BlockHint → List LocHint
  | .bypassed _ => []
  | .atPc bi off =>
    ((blocks[bi]?.map (·.params)).getD []).filterMap fun p =>
      if locs.any (fun lh => lh.val == p.1 && lh.lo ≤ off && off < lh.hi) then none
      else (nearLoc locs off p.1).map (fun lh => { lh with lo := off, hi := off + 1 })

def bodyOf (M : Ir.Module) (f : Ir.FnId) : Array Ir.Block := (M.body? f).getD #[]

def followHint (M : Ir.Module) (c : Code) (tenv : TrapEnv) (f : Ir.FnId) (hint : FnHint) : FnHint :=
  let cuts := hint.blocks.filter (needsCut c tenv (bodyOf M f))
  let closed := match closeFn M f with
    | .ok M' => bodyOf M' f
    | .error _ => #[]
  { hint with
    blocks := cuts
    locs := hint.locs ++ cuts.flatMap (guessLocs closed hint.locs)
    facts := true }

def Refusal.inBlock : Refusal → Bool
  | .unsupportedIrTerm .. | .badBlockHint .. | .badLocHint .. | .badBranchTarget .. | .clobberedCalleeSaved _
  | .badSp .. | .memAliasUnknown .. | .trapMismatch .. | .symMismatch .. | .stepLimit .. => true
  | _ => false

def noCode (b : Ir.Block) : Bool :=
  match b.insts.toList, b.term with
  | [], .br _ | [], .unreachable => true
  | _, _ => false

def BlockHint.isFor (bi : Ir.Bid) : BlockHint → Bool
  | .atPc b _ | .bypassed b => b == bi

def shared (blocks : Array Ir.Block) : List BlockHint → Option Ir.Bid
  | [] => none
  | .bypassed _ :: hs => shared blocks hs
  | .atPc bi off :: hs =>
    let empty (b : Ir.Bid) : Bool := (blocks[b]?.map noCode).getD false
    if !empty bi && hs.any (fun h => match h with
      | .atPc b o => o == off && !empty b
      | .bypassed _ => false) then some bi
    else shared blocks hs

def misplaced (blocks : Array Ir.Block) (hs : List BlockHint) : Option Refusal :=
  match (List.range blocks.size).find? (fun bi => bi != 0 && !hs.any (·.isFor bi)) with
  | some bi => some (.badBlockHint bi "the map does not name this block")
  | none => (shared blocks hs).map (.badBlockHint · "two blocks with code at one address")

def checkBoth (cfg : CheckConfig) (M : Ir.Module) (c : Code)
    (hint : FnHint) (tenv : TrapEnv) (f : Ir.FnId) : Except Refusal Unit :=
  match misplaced (bodyOf M f) hint.blocks with
  | some e => .error e
  | none =>
    match checkLeaf cfg M c hint tenv f with
    | .ok () => .ok ()
    | .error e =>
      if e.inBlock then
        match checkLeaf cfg M c (followHint M c tenv f hint) tenv f with
        | .ok () => .ok ()
        | .error e' => .error e'
      else .error e

end A64Leaf
