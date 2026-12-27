import X64.State

set_option autoImplicit false

namespace X64

def execCall (s : State) (next target : BitVec 64) : Exec State := do
  let sp := s.gprs Reg.rsp - 8#64
  let s' ← s.writeMem .q sp next
  return (s'.setReg Reg.rsp sp).go target

def execRet (s : State) : Exec State := do
  let sp := s.gprs Reg.rsp
  let v ← s.readMem .q sp
  return (s.setReg Reg.rsp (sp + 8#64)).go v

def execFlow (s : State) (next : BitVec 64) (i : FlowInstr) : Exec State :=
  match i with
  | .jmp rel => .ok (s.go (next + rel))
  | .jcc c rel =>
    match holds c s.flags with
    | some b => .ok (s.go (if b then next + rel else next))
    | none => .error .unmodeled
  | .call rel => execCall s next (next + rel)
  | .ret => execRet s
  | .ud2 => .error (.fault .ud2)
  | .int3 => .error (.fault .int3)
  | .nop => .ok (s.go next)
  | .endbr64 => .ok (s.go next)

end X64
