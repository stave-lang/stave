import X64.State

set_option autoImplicit false

namespace X64

namespace State

def push64 (s : State) (v : BitVec 64) : Exec State :=
  match s.writeMem .q (s.gprs Reg.rsp - 8#64) v with
  | .ok s' => .ok (s'.setReg Reg.rsp (s.gprs Reg.rsp - 8#64))
  | .error e => .error e

def badAlign (aligned : Bool) (a : BitVec 64) : Bool := aligned && a.toNat % 16 != 0

def readX (s : State) (aligned : Bool) (a : BitVec 64) : Exec (BitVec 128) :=
  if badAlign aligned a then .error (.fault (.misaligned a))
  else
    match s.readMem .q a with
    | .error e => .error e
    | .ok lo =>
      match s.readMem .q (a + 8#64) with
      | .error e => .error e
      | .ok hi => .ok (joinX hi lo)

def writeX (s : State) (aligned : Bool) (a : BitVec 64) (v : BitVec 128) : Exec State :=
  if badAlign aligned a then .error (.fault (.misaligned a))
  else if mapped s.mem a 16 then
    .ok { s with mem := storeRaw (storeRaw s.mem .q a (lowX v)) .q (a + 8#64) (highX v) }
  else .error (.fault (.unmapped a))

def readXOpd (s : State) (next : BitVec 64) : XOpd → Exec (BitVec 128)
  | .reg r => .ok (s.xmm r)
  | .mem a => s.readX true (s.ea next a)

end State

def isWide : Width → Bool
  | .d => true
  | .q => true
  | _ => false

def execMem (s : State) (next : BitVec 64) (i : MemInstr) : Exec State :=
  match i with
  | .push src =>
    match s.readOpd next .q src with
    | .error e => .error e
    | .ok v => (s.push64 v).map (·.go next)
  | .pop dst =>
    match s.readMem .q (s.gprs Reg.rsp) with
    | .error e => .error e
    | .ok v => ((s.setReg Reg.rsp (s.gprs Reg.rsp + 8#64)).writeOpd next .q dst v).map (·.go next)
  | .leave =>
    match s.readMem .q (s.gprs Reg.rbp) with
    | .error e => .error e
    | .ok v => .ok (((s.setReg Reg.rsp (s.gprs Reg.rbp + 8#64)).setReg Reg.rbp v).go next)
  | .xload al dst a => (s.readX al (s.ea next a)).map (fun v => (s.setX dst v).go next)
  | .xstore al a src => (s.writeX al (s.ea next a) (s.xmm src)).map (·.go next)
  | .xmov dst src => .ok ((s.setX dst (s.xmm src)).go next)
  | .pxor dst src => (s.readXOpd next src).map (fun v => (s.setX dst (s.xmm dst ^^^ v)).go next)
  | .toX wd dst src =>
    if isWide wd then (s.readOpd next wd src).map (fun v => (s.setX dst (joinX 0#64 v)).go next)
    else .error .unmodeled
  | .ofX wd dst src =>
    if isWide wd then (s.writeOpd next wd dst (lowX (s.xmm src))).map (·.go next)
    else .error .unmodeled
  | .xmovLow dst src => .ok ((s.setX dst (joinX 0#64 (lowX (s.xmm src)))).go next)
  | .fsLoad dst disp => (s.readMem .q (s.fs + disp)).map (fun v => (s.setReg dst v).go next)

end X64
