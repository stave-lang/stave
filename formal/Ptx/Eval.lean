import Ptx.State
import Ptx.Float

namespace Ptx

namespace Ty

def int : Ty → Bool
  | .u16 | .u32 | .u64 | .s16 | .s32 | .s64 => true
  | _ => false

def bit : Ty → Bool
  | .b8 | .b16 | .b32 | .b64 => true
  | _ => false

def logic : Ty → Bool
  | .pred | .b16 | .b32 | .b64 => true
  | _ => false

def count : Ty → Bool
  | .b32 | .b64 => true
  | _ => false

def conv : Ty → Bool
  | .u8 | .u16 | .u32 | .u64 | .s8 | .s16 | .s32 | .s64 => true
  | _ => false

def wide : Ty → Ty
  | .u16 => .u32
  | .s16 => .s32
  | .u32 => .u64
  | .s32 => .s64
  | t => t

def ext (t : Ty) (v : BitVec 64) : BitVec 64 :=
  if t.signed then (v.setWidth t.bits).signExtend 64 else keep t.bits v

end Ty

def Ty.fmt (t : Ty) : Ir.Soft.Fmt := Ir.Soft.fmt (if t = .f64 then .f64 else .f32)

def amount (n : Nat) (c : BitVec 64) : Nat := min (c.setWidth 32).toNat n

def mulHigh (t : Ty) (x y : BitVec 64) : BitVec 64 :=
  if t.signed then BitVec.ofInt 64 (x.toInt * y.toInt / 2 ^ t.bits)
  else BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ t.bits)

def mulFull (t : Ty) (x y : BitVec 64) : BitVec 64 :=
  if t.signed then BitVec.ofInt 64 (x.toInt * y.toInt) else BitVec.ofNat 64 (x.toNat * y.toNat)

def truncDiv (rem : Bool) (t : Ty) (x y : BitVec 64) : Option (BitVec 64) :=
  if y = 0#64 then none
  else if t.signed then
    if y.toInt = -1 ∧ x.toInt = -(2 ^ (t.bits - 1)) then none
    else some (BitVec.ofInt 64 (if rem then x.toInt.tmod y.toInt else x.toInt.tdiv y.toInt))
  else some (BitVec.ofNat 64 (if rem then x.toNat % y.toNat else x.toNat / y.toNat))

def roundsBothWays (t : Ty) (x y : BitVec 64) : Bool :=
  !t.signed || x.toInt.tmod y.toInt == 0 || (decide (x.toInt < 0) == decide (y.toInt < 0))

def divide (rem : Bool) (t : Ty) (x y : BitVec 64) : Option (BitVec 64) :=
  if roundsBothWays t x y then truncDiv rem t x y else none

def less (t : Ty) (x y : BitVec 64) : Bool := if t.signed then x.slt y else x.ult y

def evalBin (op : Bin) (t : Ty) (a b : BitVec 64) : Option (BitVec 64) :=
  let x := t.ext a
  let y := t.ext b
  match op with
  | .add => if t.int then some (t.ext (a + b)) else none
  | .sub => if t.int then some (t.ext (a - b)) else none
  | .mulLo => if t.int then some (t.ext (a * b)) else none
  | .mulHi => if t.int then some (t.ext (mulHigh t x y)) else none
  | .mulWide => if t.int && t.bits != 64 then some (t.wide.ext (mulFull t x y)) else none
  | .div => if t.int then (divide false t x y).map t.ext else none
  | .rem => if t.int then (divide true t x y).map t.ext else none
  | .min => if t.int then some (if less t y x then y else x)
      else if t.float then Float.lesser t.fmt x.toNat y.toNat else none
  | .max => if t.int then some (if less t x y then y else x)
      else if t.float then Float.greater t.fmt x.toNat y.toNat else none
  | .and => if t.logic then some (x &&& y) else none
  | .or => if t.logic then some (x ||| y) else none
  | .xor => if t.logic then some (x ^^^ y) else none
  | .shl => if t.logic && t.bits != 1 then some (t.ext (a <<< amount t.bits b)) else none
  | .shr => if (t.int || t.logic) && t.bits != 1 then
      some (if t.signed then x.sshiftRight (amount t.bits b) else x >>> amount t.bits b) else none
  | .addRn => if t.float then Float.real t.fmt (t.fmt.add x.toNat y.toNat) else none
  | .subRn => if t.float then Float.real t.fmt (t.fmt.sub x.toNat y.toNat) else none
  | .mulRn => if t.float then Float.real t.fmt (t.fmt.mul x.toNat y.toNat) else none
  | .divRn => if t.float then Float.real t.fmt (t.fmt.div x.toNat y.toNat) else none

def popCount (n : Nat) (v : BitVec 64) : Nat := (List.range n).countP fun i => v.getLsbD i

def leadZeros (n : Nat) (v : BitVec 64) : Nat := ((List.range n).takeWhile fun i => !v.getLsbD (n - 1 - i)).length

def bitReverse (n : Nat) (v : BitVec 64) : BitVec 64 :=
  (keep n v).reverse >>> (64 - n)

def evalUn (op : Un) (t : Ty) (a : BitVec 64) : Option (BitVec 64) :=
  let x := t.ext a
  match op with
  | .neg => if t.int && t.signed then some (t.ext (-a))
      else if t.float then Float.neg t.fmt x.toNat else none
  | .abs => if t.int && t.signed then some (t.ext (if x.slt 0#64 then -a else a))
      else if t.float then Float.abs t.fmt (t == .f64) x.toNat else none
  | .not => if t.logic then some (t.ext (~~~a)) else none
  | .popc => if t.count then some (BitVec.ofNat 64 (popCount t.bits x)) else none
  | .clz => if t.count then some (BitVec.ofNat 64 (leadZeros t.bits x)) else none
  | .brev => if t.count then some (bitReverse t.bits x) else none
  | .sqrtRn => if t.float then Float.real t.fmt (t.fmt.sqrt x.toNat) else none

def pair32 (lo hi : BitVec 64) : BitVec 64 := keep 32 lo ||| (hi <<< 32)

def pickByte (v : BitVec 64) (sel : BitVec 64) : BitVec 64 :=
  let b : BitVec 8 := (v >>> (8 * (sel.setWidth 3).toNat)).setWidth 8
  if sel.getLsbD 3 then (if b.msb then 0xff#64 else 0#64) else b.setWidth 64

def evalTern (op : Tern) (t : Ty) (a b c : BitVec 64) : Option (BitVec 64) :=
  match op with
  | .madLo => if t.int then some (t.ext (a * b + c)) else none
  | .shfL => if t = .b32 then some ((pair32 a b <<< (c.setWidth 5).toNat) >>> 32) else none
  | .shfR => if t = .b32 then some (keep 32 (pair32 a b >>> (c.setWidth 5).toNat)) else none
  | .prmt => if t = .b32 then
      let v := pair32 a b
      some (pickByte v c ||| (pickByte v (c >>> 4) <<< 8) ||| (pickByte v (c >>> 8) <<< 16)
        ||| (pickByte v (c >>> 12) <<< 24))
    else none
  | .fmaRn => if t.float then
      Float.real t.fmt (t.fmt.fma (t.ext a).toNat (t.ext b).toNat (t.ext c).toNat) else none

def cmpFloat (c : Cmp) (r : Option Ordering) : Bool :=
  match c, r with
  | .eq, r => r == some .eq
  | .ne, r => r == some .lt || r == some .gt
  | .lt, r => r == some .lt
  | .le, r => r == some .lt || r == some .eq
  | .gt, r => r == some .gt
  | .ge, r => r == some .gt || r == some .eq
  | .neu, r => r != some .eq
  | .nan, r => r == none

def cmpInt (c : Cmp) (t : Ty) (x y : BitVec 64) : Option Bool :=
  match c with
  | .eq => some (x == y)
  | .ne => some (x != y)
  | .lt => some (less t x y)
  | .le => some (!less t y x)
  | .gt => some (less t y x)
  | .ge => some (!less t x y)
  | .neu | .nan => none

def evalCmp (c : Cmp) (t : Ty) (a b : BitVec 64) : Option Bool :=
  let x := t.ext a
  let y := t.ext b
  if t.int then cmpInt c t x y
  else if t.float then some (cmpFloat c (t.fmt.order x.toNat y.toNat))
  else if t.bit && t.bits != 8 && (c == .eq || c == .ne) then cmpInt c t x y
  else none

def Rnd.whole : Rnd → Option Ir.FltOp
  | .rn => none
  | .rni => some .round
  | .rzi => some .trunc
  | .rmi => some .floor
  | .rpi => some .ceil

def nanInt (dt st : Ty) : Int :=
  if st = .f64 ∨ dt = .s64 ∨ dt = .u64 then (if dt.signed then -(2 ^ (dt.bits - 1)) else 2 ^ (dt.bits - 1)) else 0

def intOf (t : Ty) (x : BitVec 64) : Int := if t.signed then x.toInt else x.toNat

def evalCvt (r : Option Rnd) (dt st : Ty) (a : BitVec 64) : Option (BitVec 64) :=
  let x := st.ext a
  if dt.conv && st.conv then (if r = none then some (dt.ext x) else none)
  else if dt.float && st.conv then
    (if r = some .rn then some (BitVec.ofNat 64 (Float.ofInt dt.fmt (intOf st x))) else none)
  else if dt.conv && st.float then
    (r.bind Rnd.whole).map fun o =>
      BitVec.ofInt 64 (Float.toInt st.fmt o dt.signed dt.bits (nanInt dt st) x.toNat)
  else if dt.float && st.float then
    if dt = st then (r.bind Rnd.whole).bind fun o => Float.real dt.fmt (dt.fmt.whole o x.toNat)
    else if (if dt = .f32 then r = some .rn else r = none) then
      Float.real dt.fmt (st.fmt.convert dt.fmt x.toNat)
    else none
  else none

end Ptx
