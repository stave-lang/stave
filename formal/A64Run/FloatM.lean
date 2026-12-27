import A64Run.VecM
import Arm64.SimdFp

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def isScalarFp : Arm64.SimdFpInst → Bool
  | .fcmp .. => true
  | .fccmp .. => true
  | .fcsel .. => true
  | .fabs .. => true
  | .fneg .. => true
  | .fmovReg .. => true
  | .fmovGpr .. => true
  | .fmovImm .. => true
  | .fadd .. => true
  | .fsub .. => true
  | .fmul .. => true
  | .fdiv .. => true
  | .fnmul .. => true
  | .fmadd .. => true
  | .scvtf .. => true
  | .ucvtf .. => true
  | .fcvtzs .. => true
  | .fcvtzu .. => true
  | _ => false

def decodeFp (w : BitVec 32) : Option Arm64.SimdFpInst :=
  match Arm64.decodeSimdFp w with
  | some i => if isScalarFp i then some i else none
  | none => none

def toArch (s : State) : Arm64.ArchState :=
  { Arm64.ArchState.init with
    gprs := s.gprs
    pc := s.pc
    pstate := { Arm64.PState.default with
      n := s.nzcv.n
      z := s.nzcv.z
      c := s.nzcv.c
      v := s.nzcv.v
      el := .el0 }
    vregs := s.vregs
    sysregs := fun _ => 0x300000#64 }

def ofArch (s : State) (a : Arm64.ArchState) : State :=
  { s with
    gprs := a.gprs
    pc := a.pc
    nzcv := ⟨a.pstate.n, a.pstate.z, a.pstate.c, a.pstate.v⟩
    vregs := a.vregs }

def execFp (s : State) (i : Arm64.SimdFpInst) : Option State :=
  match Arm64.execSimdFp i (toArch s) with
  | .ok a => some (ofArch s a)
  | .error _ => none

inductive DM where
  | str (r : Reg) (addr : AddrMode)
  | ldr (r : Reg) (addr : AddrMode)
  | stp (r1 r2 : Reg) (addr : PairAddrMode)
  | ldp (r1 r2 : Reg) (addr : PairAddrMode)
  deriving DecidableEq, Repr

def decodeDM (w : BitVec 32) : Option DM :=
  if w &&& 0xfe000000#32 = 0xfc000000#32 then
    match decode (w &&& 0xfbffffff#32) with
    | some (.str .x r a) => some (.str r a)
    | some (.ldr .x r a) => some (.ldr r a)
    | _ => none
  else if w &&& 0xfc000000#32 = 0x6c000000#32 then
    match decode ((w &&& 0x03ffffff#32) ||| 0xa8000000#32) with
    | some (.stp .x r1 r2 a) => some (.stp r1 r2 a)
    | some (.ldp .x r1 r2 a) => some (.ldp r1 r2 a)
    | _ => none
  else none

def putD (s : State) (r : Reg) (x : BitVec 64) : State :=
  { s with vregs := fun i => if i.val = r.toNat then x.setWidth 128 else s.vregs i }

def getD64 (s : State) (r : Reg) : BitVec 64 := (vreg s r).setWidth 64

def execDM (s : State) : DM → Option State
  | .str r addr =>
    match evalAddr s .x addr with
    | .ok (eff, wb) =>
      if checkMapped s eff 8 then some (advance (writeMem (applyWb s wb) .x eff (getD64 s r))) else none
    | .error _ => none
  | .ldr r addr =>
    match evalAddr s .x addr with
    | .ok (eff, wb) => (readMem s .x eff).map fun v => advance (putD (applyWb s wb) r v)
    | .error _ => none
  | .stp r1 r2 addr =>
    match evalPairAddr s .x addr with
    | .ok (eff, wb) =>
      if checkMapped s eff 8 && checkMapped s (eff + 8#64) 8 then
        some (advance (writeMem (writeMem (applyWb s wb) .x eff (getD64 s r1)) .x (eff + 8#64) (getD64 s r2)))
      else none
    | .error _ => none
  | .ldp r1 r2 addr =>
    if r1 = r2 then none
    else
      match evalPairAddr s .x addr with
      | .ok (eff, wb) =>
        (readMem s .x eff).bind fun v1 => (readMem s .x (eff + 8#64)).map fun v2 =>
          advance (putD (putD (applyWb s wb) r1 v1) r2 v2)
      | .error _ => none

def execX (w : BitVec 32) (s : State) : Option State :=
  match decodeDM w with
  | some d => execDM s d
  | none =>
    match decodeV w with
    | some v => execV s v
    | none => (decodeFp w).bind (execFp s)

end A64Run
