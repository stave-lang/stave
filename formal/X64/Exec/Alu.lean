import X64.State

set_option autoImplicit false

namespace X64

def msb (wd : Width) (v : BitVec 64) : Bool := v.getLsbD (wd.bits - 1)

def parity (v : BitVec 64) : Bool :=
  !(v.getLsbD 0 ^^ v.getLsbD 1 ^^ v.getLsbD 2 ^^ v.getLsbD 3 ^^
    v.getLsbD 4 ^^ v.getLsbD 5 ^^ v.getLsbD 6 ^^ v.getLsbD 7)

def isZero (wd : Width) (v : BitVec 64) : Bool := trunc wd v == 0#64

def flagsAdd (wd : Width) (a b : BitVec 64) (c : Bool) : BitVec 64 × Flags :=
  let r := trunc wd (a + b + (if c then 1#64 else 0#64))
  (r, { cf := some (decide (2 ^ wd.bits ≤ (trunc wd a).toNat + (trunc wd b).toNat + c.toNat))
        pf := some (parity r)
        af := some ((a ^^^ b ^^^ r).getLsbD 4)
        zf := some (isZero wd r)
        sf := some (msb wd r)
        of := some (msb wd a == msb wd b && msb wd r != msb wd a) })

def flagsSub (wd : Width) (a b : BitVec 64) (c : Bool) : BitVec 64 × Flags :=
  let r := trunc wd (a - b - (if c then 1#64 else 0#64))
  (r, { cf := some (decide ((trunc wd a).toNat < (trunc wd b).toNat + c.toNat))
        pf := some (parity r)
        af := some ((a ^^^ b ^^^ r).getLsbD 4)
        zf := some (isZero wd r)
        sf := some (msb wd r)
        of := some (msb wd a != msb wd b && msb wd r != msb wd a) })

def flagsLogic (wd : Width) (r : BitVec 64) : Flags :=
  { cf := some false, pf := some (parity r), af := none
    zf := some (isZero wd r), sf := some (msb wd r), of := some false }

def AluOp.writes : AluOp → Bool
  | .cmp | .test => false
  | _ => true

def aluBin (op : AluOp) (wd : Width) (a b : BitVec 64) (cf : Option Bool) : Exec (BitVec 64 × Flags) :=
  match op with
  | .add => .ok (flagsAdd wd a b false)
  | .sub | .cmp => .ok (flagsSub wd a b false)
  | .and | .test => .ok (a &&& b, flagsLogic wd (a &&& b))
  | .or => .ok (a ||| b, flagsLogic wd (a ||| b))
  | .xor => .ok (a ^^^ b, flagsLogic wd (a ^^^ b))
  | .adc => match cf with
    | some c => .ok (flagsAdd wd a b c)
    | none => .error .unmodeled
  | .sbb => match cf with
    | some c => .ok (flagsSub wd a b c)
    | none => .error .unmodeled

def aluUn (op : UnOp) (wd : Width) (a : BitVec 64) (f : Flags) : BitVec 64 × Flags :=
  match op with
  | .not => (trunc wd (~~~a), f)
  | .neg => flagsSub wd 0#64 a false
  | .inc => let (r, g) := flagsAdd wd a 1#64 false; (r, { g with cf := f.cf })
  | .dec => let (r, g) := flagsSub wd a 1#64 false; (r, { g with cf := f.cf })

def execAlu (s : State) (next : BitVec 64) (i : AluInstr) : Exec State :=
  match i with
  | .mov wd dst src => do
    let v ← s.readOpd next wd src
    let s ← s.writeOpd next wd dst v
    pure (s.go next)
  | .movzx dw sw dst src => do
    let v ← s.readOpd next sw src
    pure ((s.writeReg dst dw v).go next)
  | .movsx dw sw dst src => do
    let v ← s.readOpd next sw src
    pure ((s.writeReg dst dw (sext sw v)).go next)
  | .lea wd dst a => pure ((s.writeReg dst wd (s.ea next a)).go next)
  | .bin op wd dst src => do
    let a ← s.readOpd next wd dst
    let b ← s.readOpd next wd src
    let (r, f) ← aluBin op wd a b s.flags.cf
    let s ← if op.writes then s.writeOpd next wd dst r else pure s
    pure ({ s with flags := f }.go next)
  | .un op wd dst => do
    let a ← s.readOpd next wd dst
    let (r, f) := aluUn op wd a s.flags
    let s ← s.writeOpd next wd dst r
    pure ({ s with flags := f }.go next)
  | .setcc c dst => do
    match holds c s.flags with
    | none => .error .unmodeled
    | some b =>
      let s ← s.writeOpd next .b dst (if b then 1#64 else 0#64)
      pure (s.go next)
  | .cmovcc c wd dst src => do
    let v ← s.readOpd next wd src
    match holds c s.flags with
    | none => .error .unmodeled
    | some b => pure ((s.writeReg dst wd (if b then v else s.readReg dst wd)).go next)
  | .xchg wd dst src =>
    match src with
    | .mem _ => .error .unmodeled
    | _ => do
      let a ← s.readOpd next wd dst
      let b ← s.readOpd next wd src
      let s1 ← s.writeOpd next wd dst b
      let s2 ← s1.writeOpd next wd src a
      pure (s2.go next)

end X64
