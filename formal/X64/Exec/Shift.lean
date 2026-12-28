import X64.State

set_option autoImplicit false

namespace X64

namespace Shift

def msb (wd : Width) (v : BitVec 64) : Bool := v.getLsbD (wd.bits - 1)

def parity (v : BitVec 64) : Bool :=
  !(v.getLsbD 0 ^^ v.getLsbD 1 ^^ v.getLsbD 2 ^^ v.getLsbD 3 ^^
    v.getLsbD 4 ^^ v.getLsbD 5 ^^ v.getLsbD 6 ^^ v.getLsbD 7)

def isZero (wd : Width) (v : BitVec 64) : Bool := trunc wd v == 0#64

def countMod : Width → Nat
  | .q => 64
  | _ => 32

def masked (wd : Width) (n : BitVec 8) : Nat := n.toNat % countMod wd

def countOf (s : State) (wd : Width) : Count → Nat
  | .imm n => masked wd n
  | .cl => masked wd ((s.gprs Reg.rcx).setWidth 8)

def res (op : ShiftOp) (wd : Width) (v : BitVec 64) (n : Nat) : BitVec 64 :=
  let k := n % wd.bits
  match op with
  | .shl => trunc wd (v <<< n)
  | .shr => trunc wd v >>> n
  | .sar => trunc wd ((sext wd v).sshiftRight n)
  | .rol => trunc wd ((trunc wd v <<< k) ||| (trunc wd v >>> (wd.bits - k)))
  | .ror => trunc wd ((trunc wd v >>> k) ||| (trunc wd v <<< (wd.bits - k)))

def one (n : Nat) (b : Bool) : Option Bool := if n = 1 then some b else none

def resFlags (wd : Width) (r : BitVec 64) (cf ofl : Option Bool) : Flags :=
  { cf := cf, pf := some (parity r), af := none, zf := some (isZero wd r), sf := some (msb wd r), of := ofl }

def flags (op : ShiftOp) (wd : Width) (v : BitVec 64) (n : Nat) (f : Flags) : Flags :=
  if n = 0 then f
  else
    let r := res op wd v n
    match op with
    | .shl =>
      let c := v.getLsbD (wd.bits - n)
      resFlags wd r (if n < wd.bits then some c else none) (one n (msb wd r ^^ c))
    | .shr => resFlags wd r (if n < wd.bits then some (v.getLsbD (n - 1)) else none) (one n (msb wd v))
    | .sar => resFlags wd r (some ((sext wd v).sshiftRight (n - 1) |>.getLsbD 0)) (one n false)
    | .rol => { f with cf := some (r.getLsbD 0), of := one n (msb wd r ^^ r.getLsbD 0) }
    | .ror => { f with cf := some (msb wd r), of := one n (msb wd r ^^ r.getLsbD (wd.bits - 2)) }

def pair (left : Bool) (wd : Width) (v x : BitVec 64) (n : Nat) : BitVec 64 :=
  if left then trunc wd ((v <<< n) ||| (x >>> (wd.bits - n)))
  else trunc wd ((v >>> n) ||| (x <<< (wd.bits - n)))

def pairFlags (left : Bool) (wd : Width) (v r : BitVec 64) (n : Nat) : Flags :=
  resFlags wd r (some (if left then v.getLsbD (wd.bits - n) else v.getLsbD (n - 1)))
    (one n (msb wd r ^^ msb wd v))

def execPair (s : State) (next : BitVec 64) (left : Bool) (wd : Width) (dst : Opd) (src : Reg)
    (c : Count) : Exec State :=
  if wd = .b then .error .unmodeled else do
  let n := countOf s wd c
  let v ← s.readOpd next wd dst
  if n = 0 then
    let s' ← s.writeOpd next wd dst v
    pure (s'.go next)
  else if wd.bits < n then .error .unmodeled
  else
    let r := pair left wd v (s.readReg src wd) n
    let s' ← s.writeOpd next wd dst r
    pure ({ s' with flags := pairFlags left wd v r n }.go next)

def writeWide (s : State) (wd : Width) (hi lo : BitVec 64) : State :=
  match wd with
  | .b => s.writeReg Reg.rax .w ((trunc .b hi <<< 8) ||| trunc .b lo)
  | _ => (s.writeReg Reg.rax wd lo).writeReg Reg.rdx wd hi

def readWide (s : State) (wd : Width) : Nat :=
  match wd with
  | .b => (s.readReg Reg.rax .w).toNat
  | _ => (s.readReg Reg.rdx wd).toNat * 2 ^ wd.bits + (s.readReg Reg.rax wd).toNat

def mulFlags (over : Bool) : Flags := { Flags.unknown with cf := some over, of := some over }

def mulU (wd : Width) (a b : BitVec 64) : BitVec 64 × BitVec 64 × Bool :=
  let p := (trunc wd a).toNat * (trunc wd b).toNat
  (BitVec.ofNat 64 (p / 2 ^ wd.bits), BitVec.ofNat 64 p, decide (2 ^ wd.bits ≤ p))

def mulS (wd : Width) (a b : BitVec 64) : BitVec 64 × BitVec 64 × Bool :=
  let p := (sext wd a).toInt * (sext wd b).toInt
  let lo := BitVec.ofInt 64 p
  (BitVec.ofInt 64 (p / 2 ^ wd.bits), lo, (sext wd lo).toInt != p)

def mul (signed : Bool) (wd : Width) (a b : BitVec 64) : BitVec 64 × BitVec 64 × Bool :=
  if signed then mulS wd a b else mulU wd a b

def divU (wd : Width) (n : Nat) (b : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let d := (trunc wd b).toNat
  if d = 0 then none
  else if 2 ^ wd.bits ≤ n / d then none
  else some (BitVec.ofNat 64 (n / d), BitVec.ofNat 64 (n % d))

def divS (wd : Width) (n : Nat) (b : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  let x := (BitVec.ofNat (2 * wd.bits) n).toInt
  let d := (sext wd b).toInt
  if d = 0 then none
  else
    let q := x.tdiv d
    if q < -(2 ^ (wd.bits - 1)) ∨ 2 ^ (wd.bits - 1) ≤ q then none
    else some (BitVec.ofInt 64 q, BitVec.ofInt 64 (x.tmod d))

def div (signed : Bool) (wd : Width) (n : Nat) (b : BitVec 64) : Option (BitVec 64 × BitVec 64) :=
  if signed then divS wd n b else divU wd n b

def lowest (v : BitVec 64) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i => if v.getLsbD i then some i else lowest v k (i + 1)

def highest (v : BitVec 64) : Nat → Option Nat
  | 0 => none
  | k + 1 => if v.getLsbD k then some k else highest v k

def ones (v : BitVec 64) : Nat → Nat
  | 0 => 0
  | k + 1 => ones v k + (v.getLsbD k).toNat

def scan (op : ScanOp) (wd : Width) (v : BitVec 64) : Option (Nat × Flags) :=
  match op with
  | .bsf => (lowest v wd.bits 0).map (fun i => (i, { Flags.unknown with zf := some false }))
  | .bsr => (highest v wd.bits).map (fun i => (i, { Flags.unknown with zf := some false }))
  | .tzcnt =>
    let r := (lowest v wd.bits 0).getD wd.bits
    some (r, { Flags.unknown with cf := some (isZero wd v), zf := some (r == 0) })
  | .lzcnt =>
    let r := match highest v wd.bits with
      | some i => wd.bits - 1 - i
      | none => wd.bits
    some (r, { Flags.unknown with cf := some (isZero wd v), zf := some (r == 0) })
  | .popcnt =>
    some (ones v wd.bits, ⟨some false, some false, some false, some (isZero wd v), some false, some false⟩)

def skipJunk (s : State) : ScanOp → State
  | .bsf | .bsr => { s with junk := fun i => s.junk (i + 1) }
  | _ => s

def bswap32 (v : BitVec 32) : BitVec 32 :=
  ((v &&& 0xff#32) <<< 24) ||| ((v &&& 0xff00#32) <<< 8) |||
  ((v &&& 0xff0000#32) >>> 8) ||| ((v &&& 0xff000000#32) >>> 24)

def bswap64 (v : BitVec 64) : BitVec 64 :=
  ((bswap32 (v.setWidth 32)).setWidth 64 <<< 32) ||| (bswap32 ((v >>> 32).setWidth 32)).setWidth 64

def field (v ctl : BitVec 64) : BitVec 64 :=
  let start := (ctl.setWidth 8).toNat
  let len := ((ctl >>> 8).setWidth 8).toNat
  (v >>> start) &&& (if 64 ≤ len then BitVec.allOnes 64 else (1#64 <<< len) - 1#64)

end Shift

open Shift in
def execShift (s : State) (next : BitVec 64) (i : ShiftInstr) : Exec State :=
  match i with
  | .sh op wd dst c => do
    let n := countOf s wd c
    let v ← s.readOpd next wd dst
    let s' ← s.writeOpd next wd dst (res op wd v n)
    pure ({ s' with flags := flags op wd v n s'.flags }.go next)
  | .shld wd dst src c => execPair s next true wd dst src c
  | .shrd wd dst src c => execPair s next false wd dst src c
  | .mulA signed wd src => do
    let b ← s.readOpd next wd src
    let (hi, lo, over) := mul signed wd (s.gprs Reg.rax) b
    pure ({ writeWide s wd hi lo with flags := mulFlags over }.go next)
  | .imul wd dst x y =>
    if wd = .b then .error .unmodeled else do
    let a ← s.readOpd next wd x
    let b ← s.readOpd next wd y
    let (_, lo, over) := mulS wd a b
    pure ({ s.writeReg dst wd lo with flags := mulFlags over }.go next)
  | .divA signed wd src => do
    let b ← s.readOpd next wd src
    match div signed wd (readWide s wd) b with
    | none => .error (.fault .divide)
    | some (q, r) => pure ({ writeWide s wd r q with flags := Flags.unknown }.go next)
  | .signA wd =>
    if wd = .b then .error .unmodeled
    else .ok ((s.writeReg Reg.rdx wd (if msb wd (s.gprs Reg.rax) then BitVec.allOnes 64 else 0#64)).go next)
  | .scan op wd dst src =>
    if wd = .b then .error .unmodeled else do
    let v ← s.readOpd next wd src
    match scan op wd v with
    | none => pure ({ (skipJunk s op).setReg dst (s.junk 0) with flags := { Flags.unknown with zf := some true } }.go next)
    | some (r, f) => pure ({ (skipJunk s op).writeReg dst wd (BitVec.ofNat 64 r) with flags := f }.go next)
  | .bswap wd r =>
    match wd with
    | .d => .ok ((s.writeReg r .d ((bswap32 ((s.gprs r).setWidth 32)).setWidth 64)).go next)
    | .q => .ok ((s.writeReg r .q (bswap64 (s.gprs r))).go next)
    | _ => .error .unmodeled
  | .andn wd dst a b =>
    if wd = .d ∨ wd = .q then do
      let y ← s.readOpd next wd b
      let r := ~~~(s.readReg a wd) &&& y
      pure ({ s.writeReg dst wd r with flags := { resFlags wd r (some false) (some false) with pf := none } }.go next)
    else .error .unmodeled
  | .bextr wd dst src ctl =>
    if wd = .d ∨ wd = .q then do
      let v ← s.readOpd next wd src
      let r := field v (s.gprs ctl)
      pure ({ s.writeReg dst wd r with
        flags := { Flags.unknown with cf := some false, of := some false, zf := some (isZero wd r) } }.go next)
    else .error .unmodeled
  | .shx op wd dst src n =>
    if (wd = .d ∨ wd = .q) ∧ (op = .shl ∨ op = .shr ∨ op = .sar) then do
      let v ← s.readOpd next wd src
      pure ((s.writeReg dst wd (res op wd v (masked wd ((s.gprs n).setWidth 8)))).go next)
    else .error .unmodeled
  | .rorx wd dst src n =>
    if wd = .d ∨ wd = .q then do
      let v ← s.readOpd next wd src
      pure ((s.writeReg dst wd (res .ror wd v (masked wd n))).go next)
    else .error .unmodeled
  | .mulx wd hi lo src =>
    if wd = .d ∨ wd = .q then do
      let b ← s.readOpd next wd src
      let (h, l, _) := mulU wd (s.gprs Reg.rdx) b
      pure (((s.writeReg lo wd l).writeReg hi wd h).go next)
    else .error .unmodeled

end X64
