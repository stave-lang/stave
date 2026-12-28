import IrRun.Soft

namespace Ptx.Float

open Ir.Soft

def real (f : Fmt) (r : Nat) : Option (BitVec 64) :=
  if f.isNan r then none else some (BitVec.ofNat 64 r)

def neg (f : Fmt) (a : Nat) : Option (BitVec 64) :=
  if f.isNan a then none else some (BitVec.ofNat 64 (f.flip a))

def abs (f : Fmt) (keepQuiet : Bool) (a : Nat) : Option (BitVec 64) :=
  if f.isNan a then (if keepQuiet && a.testBit (f.mant - 1) then some (BitVec.ofNat 64 a) else none)
  else some (BitVec.ofNat 64 (a % f.sign true))

def lesser (f : Fmt) (a b : Nat) : Option (BitVec 64) := real f (f.bin .minNum a b)
def greater (f : Fmt) (a b : Nat) : Option (BitVec 64) := real f (f.bin .maxNum a b)

def lo (signed : Bool) (n : Nat) : Int := if signed then -(2 ^ (n - 1)) else 0
def hi (signed : Bool) (n : Nat) : Int := if signed then 2 ^ (n - 1) - 1 else 2 ^ n - 1

def ofInt (f : Fmt) (z : Int) : Nat := f.round (decide (z < 0)) z.natAbs 0

def toInt (f : Fmt) (o : Ir.FltOp) (signed : Bool) (n : Nat) (nan : Int) (a : Nat) : Int :=
  match f.read a with
  | .nan => nan
  | .inf neg => if neg then lo signed n else hi signed n
  | .fin _ _ _ => match f.trunc? (f.whole o a) with
    | some (z, _) => max (lo signed n) (min (hi signed n) z)
    | none => if f.neg? a then lo signed n else hi signed n

end Ptx.Float
