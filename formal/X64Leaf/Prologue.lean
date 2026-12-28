import X64Leaf.Spec

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code)

def framed (c : Code) (pc : BitVec 64) : Option (BitVec 64) :=
  match decodeAt c pc with
  | some (.mem (.push (.reg r)), n) =>
    match decodeAt c (pc + BitVec.ofNat 64 n) with
    | some (.alu (.mov .q (.reg p) (.reg q)), m) =>
      if r = X64.Reg.rbp ∧ p = X64.Reg.rbp ∧ q = X64.Reg.rsp then some (pc + BitVec.ofNat 64 n + BitVec.ofNat 64 m) else none
    | _ => none
  | _ => none

def lowers (c : Code) (v pc : BitVec 64) : Option (BitVec 64) :=
  match decodeAt c pc with
  | some (.alu (.bin .sub .q (.reg r) (.imm w)), n) => if r = X64.Reg.rsp ∧ w = v then some (pc + BitVec.ofNat 64 n) else none
  | _ => none

def touches (c : Code) (pc : BitVec 64) : Option (BitVec 64) :=
  match decodeAt c pc with
  | some (.alu (.bin .or .q (.mem ⟨.reg r, none, d⟩) (.imm w)), n) =>
    if r = X64.Reg.rsp ∧ d = 0#64 ∧ w = 0#64 then some (pc + BitVec.ofNat 64 n) else none
  | _ => none

def pagesDown (c : Code) : Nat → BitVec 64 → Option (BitVec 64)
  | 0, pc => some pc
  | k + 1, pc => ((lowers c 4096#64 pc).bind (touches c)).bind (pagesDown c k)

def Frame.entered (c : Code) (fr : Frame) : Bool :=
  ((framed c c.base).bind (pagesDown c (fr.locals / 4096))).any fun pc =>
    fr.locals % 4096 == 0 || (lowers c (BitVec.ofNat 64 (fr.locals % 4096)) pc).isSome

end X64Leaf
