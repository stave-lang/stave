import X64Leaf.Sym.Cond
import X64Leaf.Sym.Mem

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymCond SymBin simpConst simpCanon entails)

namespace SymShift

def refuse {α : Type} (ss : SymState) (why : String) : Except Refusal α := .error (.code ss.pc "shift" why)

def armW : X64.Width → A64.Width
  | .q => .x
  | _ => .w

def countE (ss : SymState) (wd : X64.Width) : X64.Count → SymExpr
  | .imm n => .const (BitVec.ofNat 64 (X64.Shift.masked wd n))
  | .cl => ss.regs X64.Reg.rcx

def plainOp : X64.ShiftOp → Option SymBin
  | .shl => some .lsl
  | .shr => some .lsr
  | .sar => some .asr
  | _ => none

def signedRead (op : X64.ShiftOp) (wd : X64.Width) : Bool :=
  match op, wd with
  | .sar, .b | .sar, .w => true
  | _, _ => false

def resFlags (wd : X64.Width) (r : SymExpr) : SymFlags :=
  let z := simpConst (zextE wd r)
  { SymFlags.unknown with zf := some (.cmp .eq .x z (.const 0#64)), sf := some (.bit .x z (wd.bits - 1)) }

def shiftFlags (ss : SymState) (wd : X64.Width) (n : X64.Count) (r : SymExpr) : SymFlags :=
  match n with
  | .imm k => if X64.Shift.masked wd k = 0 then ss.flags else resFlags wd r
  | .cl => SymFlags.unknown

def writeBack (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Opd)
    (r : SymExpr) (f : SymFlags) : Except Refusal SymState :=
  match symWriteOpd fr ss next wd dst r with
  | .error e => .error e
  | .ok s2 => .ok ({ s2 with flags := f }.go next)

def plain (fr : Frame) (ss : SymState) (next : BitVec 64) (op : X64.ShiftOp) (bop : SymBin)
    (wd : X64.Width) (dst : X64.Opd) (n : X64.Count) : Except Refusal SymState :=
  match symReadOpd fr ss next wd (signedRead op wd) dst with
  | .error e => .error e
  | .ok (e, s1) =>
    let r := simpConst (.bin bop (armW wd) e (countE ss wd n))
    writeBack fr s1 next wd dst r (shiftFlags ss wd n r)

def mulLow (wd : X64.Width) (a b : SymExpr) : SymExpr := .bin .mul (armW wd) a b

def mulHigh (signed : Bool) (wd : X64.Width) (a b : SymExpr) : SymExpr :=
  match wd with
  | .q => if signed then .bin .smulh .x a b else .bin .umulh .x a b
  | _ => .bin .lsr .x (.bin .mul .x (extE signed wd a) (extE signed wd b)) (.const 32#64)

def writePair (ss : SymState) (wd : X64.Width) (hi lo : SymExpr) : SymState :=
  (ss.writeReg X64.Reg.rax wd lo).writeReg X64.Reg.rdx wd hi

def wide (wd : X64.Width) : Bool := wd == .d || wd == .q

def mulFlags (signed : Bool) (wd : X64.Width) (a b : SymExpr) : SymFlags :=
  let o := some (SymCond.mulOv signed wd.bits a b)
  { SymFlags.unknown with cf := o, of := o }

def mulA (fr : Frame) (ss : SymState) (next : BitVec 64) (signed : Bool) (wd : X64.Width)
    (src : X64.Opd) : Except Refusal SymState :=
  if wide wd then
    match symReadOpd fr ss next wd false src with
    | .error e => .error e
    | .ok (b, s1) =>
      let a := ss.regs X64.Reg.rax
      .ok ({ writePair s1 wd (mulHigh signed wd a b) (mulLow wd a b) with flags := mulFlags signed wd a b }.go next)
  else refuse ss "narrow multiply"

def imul (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (x y : X64.Opd) : Except Refusal SymState :=
  if wide wd then
    match symReadOpd fr ss next wd false x with
    | .error e => .error e
    | .ok (a, s1) =>
      match symReadOpd fr s1 next wd false y with
      | .error e => .error e
      | .ok (b, s2) =>
        .ok ({ s2.writeReg dst wd (mulLow wd a b) with flags := mulFlags true wd a b }.go next)
  else refuse ss "narrow multiply"

def signOf (wd : X64.Width) (a : SymExpr) : SymExpr :=
  .bin .asr (armW wd) a (.const (BitVec.ofNat 64 (wd.bits - 1)))

def signA (ss : SymState) (next : BitVec 64) (wd : X64.Width) : Except Refusal SymState :=
  if wide wd then .ok ((ss.writeReg X64.Reg.rdx wd (signOf wd (ss.regs X64.Reg.rax))).go next)
  else refuse ss "narrow sign fill"

def isCanon (ci : List (Nat × Bool × Nat)) (signed : Bool) (e : SymExpr) : Bool :=
  match e with
  | .const c => (if signed then (c.setWidth 32).signExtend 64 else (c.setWidth 32).setWidth 64) == c
  | .un (.sext k) .x _ => signed && decide (0 < k) && decide (k ≤ 32)
  | _ => simpCanon ci (simpConst (.un (if signed then .sext 32 else .zext 32) .x e)) == e

def differs (path : SymCond) (wd : A64.Width) (e : SymExpr) (v : BitVec 64) : Bool :=
  match e, wd with
  | .const c, .x => c != v
  | .const c, .w => c.setWidth 32 != v.setWidth 32
  | _, _ => entails path (.cmp .ne wd e (.const v)) || entails path (.not (.cmp .eq wd e (.const v)))

def underZext : SymExpr → SymExpr
  | .un (.zext 32) .x e => e
  | e => e

def differsLow (ss : SymState) (e : SymExpr) (v : BitVec 64) : Bool :=
  differs ss.path .w e v || (isCanon ss.ci true (underZext e) && differs ss.path .x (underZext e) v)

def divisorOk (ss : SymState) (wd : X64.Width) (b : SymExpr) : Bool :=
  match wd with
  | .q => differs ss.path .x b 0#64
  | .d => differs ss.path .w b 0#64 ||
      ((isCanon ss.ci false b || isCanon ss.ci true b) && differs ss.path .x b 0#64)
  | _ => false

def isSmall (ci : List (Nat × Bool × Nat)) (e : SymExpr) : Bool := simpCanon ci (simpConst (.un (.sext 16) .x e)) == e

def quotientFits (ss : SymState) (wd : X64.Width) (a b : SymExpr) : Bool :=
  match wd with
  | .q => differs ss.path .x b (-1#64) || differs ss.path .x a 0x8000_0000_0000_0000#64
  | .d => (differsLow ss b (-1#64) || differsLow ss a 0xffff_ffff_8000_0000#64) || isSmall ss.ci (underZext a)
  | _ => false

def highOk (ss : SymState) (signed : Bool) (wd : X64.Width) : Bool :=
  let d := ss.regs X64.Reg.rdx
  if signed then d == simpConst (zextE wd (signOf wd (ss.regs X64.Reg.rax)))
  else simpConst (zextE wd d) == .const 0#64

def divE (ss s1 : SymState) (next : BitVec 64) (signed : Bool) (wd : X64.Width) (b : SymExpr) :
    Except Refusal SymState :=
  let a := ss.regs X64.Reg.rax
  if !wide wd then refuse ss "narrow divide"
  else if !highOk ss signed wd then refuse ss "divide: high half"
  else if !divisorOk ss wd b then refuse ss "divide: divisor may be 0"
  else if signed && !quotientFits ss wd a b then refuse ss "divide: quotient may be too big"
  else
    let q : SymBin := if signed then .sdiv else .udiv
    let m : SymBin := if signed then .smod else .umod
    .ok ({ writePair s1 wd (.bin m (armW wd) a b) (.bin q (armW wd) a b) with flags := SymFlags.unknown }.go next)

def rotCount (ss : SymState) (left : Bool) (wd : X64.Width) (n : X64.Count) : SymExpr :=
  match left, n with
  | false, n => countE ss wd n
  | true, .imm k => .const (BitVec.ofNat 64 ((wd.bits - X64.Shift.masked wd k) % wd.bits))
  | true, .cl => .bin .sub (armW wd) (.const 0#64) (ss.regs X64.Reg.rcx)

def rotate (fr : Frame) (ss : SymState) (next : BitVec 64) (left : Bool) (wd : X64.Width)
    (dst : X64.Opd) (n : X64.Count) : Except Refusal SymState :=
  if wide wd then
    match symReadOpd fr ss next wd false dst with
    | .error e => .error e
    | .ok (e, s1) =>
      writeBack fr s1 next wd dst (simpConst (.bin .ror (armW wd) e (rotCount ss left wd n)))
        { ss.flags with cf := none, of := none }
  else refuse ss "narrow rotate"

def ofRead (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (src : X64.Opd)
    (k : SymExpr → SymState → Except Refusal SymState) : Except Refusal SymState :=
  if wide wd then
    match symReadOpd fr ss next wd false src with
    | .error e => .error e
    | .ok (e, s1) => k e s1
  else refuse ss "narrow operand"

def divA (fr : Frame) (ss : SymState) (next : BitVec 64) (signed : Bool) (wd : X64.Width) (src : X64.Opd) :
    Except Refusal SymState :=
  match src with
  | .reg r => divE ss ss next signed wd (ss.regs r)
  | src => ofRead fr ss next wd src fun e s1 => divE ss s1 next signed wd e

def shx (fr : Frame) (ss : SymState) (next : BitVec 64) (bop : SymBin) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) (n : X64.Reg) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    .ok ({ s1.writeReg dst wd (.bin bop (armW wd) e (ss.regs n)) with flags := ss.flags }.go next)

def rorx (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) (n : BitVec 8) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    .ok ({ s1.writeReg dst wd (.bin .ror (armW wd) e (countE ss wd (.imm n))) with flags := ss.flags }.go next)

def mulx (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (hi lo : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    let a := ss.regs X64.Reg.rdx
    .ok ({ (s1.writeReg lo wd (mulLow wd a e)).writeReg hi wd (mulHigh false wd a e) with flags := ss.flags }.go next)

def lzcnt (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    .ok ({ s1.writeReg dst wd (.un .clz (armW wd) e) with flags := SymFlags.unknown }.go next)

def popcnt (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    .ok ({ s1.writeReg dst wd (.un .ones (armW wd) e) with flags := SymFlags.unknown }.go next)

def scanOut (s1 : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg) (e v : SymExpr) : Except Refusal SymState :=
  if s1.draws < junkMax then
    let c := tidy s1.ci (.cmp .eq .x e (.const 0#64))
    .ok ({ s1.setReg dst (simpConst (.ite c (.var (junkVar s1.draws)) (zextE wd v))) with
      flags := { SymFlags.unknown with zf := some c }, draws := s1.draws + 1 }.go next)
  else refuse s1 "bit scan: too many"

def bsr (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    scanOut s1 next wd dst e (.bin .sub .x (.const (BitVec.ofNat 64 (wd.bits - 1))) (.un .clz (armW wd) e))

def lowZeros (wd : X64.Width) (e : SymExpr) : SymExpr := .un .clz (armW wd) (.un .rbit (armW wd) e)

def tzcnt (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    .ok ({ s1.writeReg dst wd (lowZeros wd e) with flags := SymFlags.unknown }.go next)

def bsf (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 => scanOut s1 next wd dst e (lowZeros wd e)

def andn (fr : Frame) (ss : SymState) (next : BitVec 64) (wd : X64.Width) (dst a : X64.Reg)
    (src : X64.Opd) : Except Refusal SymState :=
  ofRead fr ss next wd src fun e s1 =>
    let r := simpConst (.bin .and (armW wd) (.un .not (armW wd) (ss.regs a)) e)
    .ok ({ s1.writeReg dst wd r with flags := { resFlags wd r with cf := some .ff, of := some .ff } }.go next)

def pairE (left : Bool) (wd : X64.Width) (v x : SymExpr) (n : Nat) : SymExpr :=
  let k : SymExpr := .const (BitVec.ofNat 64 n)
  let m : SymExpr := .const (BitVec.ofNat 64 (wd.bits - n))
  if left then .bin .or (armW wd) (.bin .lsl (armW wd) v k) (.bin .lsr (armW wd) x m)
  else .bin .or (armW wd) (.bin .lsr (armW wd) v k) (.bin .lsl (armW wd) x m)

def pair (fr : Frame) (ss : SymState) (next : BitVec 64) (left : Bool) (wd : X64.Width) (dst : X64.Opd)
    (src : X64.Reg) (n : X64.Count) : Except Refusal SymState :=
  match n with
  | .cl => refuse ss "double shift by cl"
  | .imm k =>
    if wide wd && X64.Shift.masked wd k != 0 then
      match symReadOpd fr ss next wd false dst with
      | .error e => .error e
      | .ok (e, s1) =>
        let r := simpConst (pairE left wd e (ss.regs src) (X64.Shift.masked wd k))
        writeBack fr s1 next wd dst r (resFlags wd r)
    else refuse ss "double shift"

def bswap (ss : SymState) (next : BitVec 64) (wd : X64.Width) (r : X64.Reg) : Except Refusal SymState :=
  match wd with
  | .d => .ok ((ss.writeReg r .d (.un .rev32 .w (ss.regs r))).go next)
  | .q => .ok ((ss.writeReg r .q (.un .rev64 .x (ss.regs r))).go next)
  | _ => refuse ss "narrow bswap"

end SymShift

open SymShift in
def symShift (fr : Frame) (ss : SymState) (next : BitVec 64) (i : X64.ShiftInstr) :
    Except Refusal SymState :=
  match i with
  | .sh op wd dst n =>
    match plainOp op with
    | some bop => plain fr ss next op bop wd dst n
    | none => rotate fr ss next (op == .rol) wd dst n
  | .mulA signed wd src => mulA fr ss next signed wd src
  | .imul wd dst x y => imul fr ss next wd dst x y
  | .signA wd => signA ss next wd
  | .divA signed wd src => divA fr ss next signed wd src
  | .shx op wd dst src n =>
    match plainOp op with
    | some bop => shx fr ss next bop wd dst src n
    | none => refuse ss "not covered"
  | .rorx wd dst src n => rorx fr ss next wd dst src n
  | .mulx wd hi lo src => mulx fr ss next wd hi lo src
  | .scan .lzcnt wd dst src => lzcnt fr ss next wd dst src
  | .scan .bsr wd dst src => bsr fr ss next wd dst src
  | .scan .tzcnt wd dst src => tzcnt fr ss next wd dst src
  | .scan .bsf wd dst src => bsf fr ss next wd dst src
  | .scan .popcnt wd dst src => popcnt fr ss next wd dst src
  | .andn wd dst a src => andn fr ss next wd dst a src
  | .shld wd dst src n => pair fr ss next true wd dst src n
  | .shrd wd dst src n => pair fr ss next false wd dst src n
  | .bswap wd r => bswap ss next wd r
  | _ => refuse ss "not covered"

end X64Leaf
