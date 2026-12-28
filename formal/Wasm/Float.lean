import Wasm.VecExec

set_option autoImplicit false

namespace Ir.Soft.Fmt

def canonical (f : Fmt) (b : Nat) : Bool := f.isNan b && b % 2 ^ f.mant == 2 ^ (f.mant - 1)

def arithmetic (f : Fmt) (b : Nat) : Bool := f.isNan b && b.testBit (f.mant - 1)

def loose (f : Fmt) (xs : List Nat) : Bool := xs.any fun x => f.isNan x && !f.canonical x

def allowed (f : Fmt) (loose : Bool) (b : Nat) : Bool := if loose then f.arithmetic b else f.canonical b

end Ir.Soft.Fmt

namespace Wasm

open Ir.Soft (Fmt)

def FltTy.value : FltTy → Nat → Value | .f32, n => .f32 (BitVec.ofNat 32 n) | .f64, n => .f64 (BitVec.ofNat 64 n)

def FltTy.number? : FltTy → Value → Option Nat
  | .f32, .f32 b => some b.toNat
  | .f64, .f64 b => some b.toNat
  | _, _ => none

def FltTy.ofInt (t : FltTy) (z : Int) : Value := t.value (t.fmt.round (z < 0) z.natAbs 0)

def clamp (w : Nat) (signed : Bool) (z : Int) : BitVec w :=
  let lo : Int := if signed then -(2 ^ (w - 1) : Nat) else 0
  let hi : Int := if signed then (2 ^ (w - 1) : Nat) - 1 else (2 ^ w : Nat) - 1
  BitVec.ofInt w (max lo (min hi z))

def FltTy.sat {w : Nat} (t : FltTy) (signed : Bool) (x : Nat) : BitVec w :=
  match t.fmt.read x with
  | .nan => 0
  | .inf neg => clamp w signed (if neg then -(2 ^ w : Nat) else (2 ^ w : Nat))
  | .fin neg m e => clamp w signed (Ir.Soft.signed neg (if 0 ≤ e then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat))

def FltRel.eval (op : FltRel) (f : Fmt) (a b : Nat) : Bool :=
  match op, f.order a b with
  | .ne, o => o != some .eq
  | _, none => false
  | .eq, some o => o == .eq
  | .lt, some o => o == .lt
  | .gt, some o => o == .gt
  | .le, some o => o != .gt
  | .ge, some o => o != .lt

def FltUn.keeps : FltUn → Bool | .abs | .neg => true | _ => false
def FltBin.keeps : FltBin → Bool | .copysign => true | _ => false

def FltUn.eval (op : FltUn) (f : Fmt) (a : Nat) : Nat :=
  match op with
  | .abs => a % f.sign true
  | .neg => f.flip a
  | .ceil => f.whole .ceil a
  | .floor => f.whole .floor a
  | .trunc => f.whole .trunc a
  | .nearest => f.whole .round a
  | .sqrt => f.sqrt a

def FltBin.eval (op : FltBin) (f : Fmt) (a b : Nat) : Nat :=
  match op with
  | .add => f.add a b
  | .sub => f.sub a b
  | .mul => f.mul a b
  | .div => f.div a b
  | .min => f.bin .min a b
  | .max => f.bin .max a b
  | .copysign => f.bin .copysign a b

def FltTy.reply (t : FltTy) (loose : Bool) (st : List Value) (m : Memory) (v : Value) : Option (List Value × Memory) :=
  match t.number? v with
  | some b => if t.fmt.allowed loose b then some (v :: st, m) else none
  | none => none

def FltTy.result (t : FltTy) (keeps loose : Bool) (n : Nat) (st : List Value) (m : Memory) : Eff :=
  if keeps then .ok (t.value n :: st) m
  else if t.fmt.isNan n then .ask .number (t.reply loose st m)
  else .ok (t.value n :: st) m

def FltTy.nan (t : FltTy) : Value := t.value t.fmt.nan

theorem FltTy.reply_nan (t : FltTy) (loose : Bool) (st : List Value) (m : Memory) :
    t.reply loose st m t.nan = some (t.nan :: st, m) := by
  cases t <;> cases loose <;> rfl

end Wasm
