import StaveCore.Syntax

/-!
# Stave Core: integer operations

An integer of type `t` is a `BitVec (bits t)`; `toZ` reads it as a mathematical integer
(two's complement for signed types). Checked operations compute the exact result over `Int`
and trap when it leaves the type's range. The definitions follow the compiler's constant
evaluator, which is also the meaning the checked IR gives these operations.
-/

namespace StaveCore

/-- The four defined aborts. Anything else that goes wrong is `stuck`, which typing excludes. -/
inductive Trap where
  | overflow | divByZero | bounds | contract
  deriving DecidableEq, Repr

def modulus (t : IntTy) : Nat := 2 ^ bits t

def minZ (t : IntTy) : Int :=
  if signed t then -((2 ^ (bits t - 1) : Nat) : Int) else 0

def maxZ (t : IntTy) : Int :=
  if signed t then ((2 ^ (bits t - 1) : Nat) : Int) - 1 else ((2 ^ bits t : Nat) : Int) - 1

def inRange (t : IntTy) (z : Int) : Bool :=
  decide (minZ t ≤ z) && decide (z ≤ maxZ t)

def toZ (t : IntTy) (v : BitVec (bits t)) : Int :=
  if signed t then v.toInt else (v.toNat : Int)

/-- Reduction modulo `2 ^ bits t`. -/
def ofZ (t : IntTy) (z : Int) : BitVec (bits t) :=
  BitVec.ofInt (bits t) z

def clamp (t : IntTy) (z : Int) : Int :=
  if z < minZ t then minZ t else if maxZ t < z then maxZ t else z

def arithZ : ArOp → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

def arithW {w : Nat} : ArOp → BitVec w → BitVec w → BitVec w
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

def checkRange (t : IntTy) (z : Int) : Except Trap (BitVec (bits t)) :=
  if inRange t z then .ok (ofZ t z) else .error .overflow

/-- Saturation clamps the exact result, which is unbounded here. -/
def arithOp (o : ArOp) (m : Mode) (t : IntTy) (a b : BitVec (bits t)) :
    Except Trap (BitVec (bits t)) :=
  match m with
  | .chk => checkRange t (arithZ o (toZ t a) (toZ t b))
  | .wrap => .ok (arithW o a b)
  | .sat => .ok (ofZ t (clamp t (arithZ o (toZ t a) (toZ t b))))

/-- Division rounding toward zero. -/
def tdivZ : Int → Int → Int
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m / n)
  | Int.ofNat m, Int.negSucc n => -(Int.ofNat (m / (n + 1)))
  | Int.negSucc m, Int.ofNat n => -(Int.ofNat ((m + 1) / n))
  | Int.negSucc m, Int.negSucc n => Int.ofNat ((m + 1) / (n + 1))

/-- Remainder of `tdivZ`; it has the sign of the dividend. -/
def tmodZ : Int → Int → Int
  | Int.ofNat m, Int.ofNat n => Int.ofNat (m % n)
  | Int.ofNat m, Int.negSucc n => Int.ofNat (m % (n + 1))
  | Int.negSucc m, Int.ofNat n => -(Int.ofNat ((m + 1) % n))
  | Int.negSucc m, Int.negSucc n => -(Int.ofNat ((m + 1) % (n + 1)))

/-- A zero divisor is checked first; `MIN / -1` is the only other trap. -/
def divOp (t : IntTy) (a b : BitVec (bits t)) : Except Trap (BitVec (bits t)) :=
  if toZ t b = 0 then .error .divByZero
  else if signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1 then .error .overflow
  else .ok (ofZ t (tdivZ (toZ t a) (toZ t b)))

def remOp (t : IntTy) (a b : BitVec (bits t)) : Except Trap (BitVec (bits t)) :=
  if toZ t b = 0 then .error .divByZero
  else if signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1 then .error .overflow
  else .ok (ofZ t (tmodZ (toZ t a) (toZ t b)))

/-- The amount has the operand's type; a negative amount counts as too large. -/
def shiftAmt (t : IntTy) (b : BitVec (bits t)) : Option Nat :=
  if 0 ≤ toZ t b ∧ toZ t b < (bits t : Int) then some (toZ t b).toNat else none

def shlOp (t : IntTy) (a b : BitVec (bits t)) : Except Trap (BitVec (bits t)) :=
  match shiftAmt t b with
  | some k => .ok (a <<< k)
  | none => .error .overflow

def shrOp (t : IntTy) (a b : BitVec (bits t)) : Except Trap (BitVec (bits t)) :=
  match shiftAmt t b with
  | some k => .ok (if signed t then a.sshiftRight k else a >>> k)
  | none => .error .overflow

def shlwOp (t : IntTy) (a b : BitVec (bits t)) : BitVec (bits t) :=
  a <<< (b.toNat % bits t)

def negOp (t : IntTy) (a : BitVec (bits t)) : Except Trap (BitVec (bits t)) :=
  checkRange t (-(toZ t a))

def binOp : BinOp → (t : IntTy) → BitVec (bits t) → BitVec (bits t) →
    Except Trap (BitVec (bits t))
  | .arith o m, t, a, b => arithOp o m t a b
  | .div, t, a, b => divOp t a b
  | .rem, t, a, b => remOp t a b
  | .band, _, a, b => .ok (a &&& b)
  | .bor, _, a, b => .ok (a ||| b)
  | .bxor, _, a, b => .ok (a ^^^ b)
  | .shl, t, a, b => shlOp t a b
  | .shr, t, a, b => shrOp t a b
  | .shlw, t, a, b => .ok (shlwOp t a b)

def cmpZ : CmpOp → Int → Int → Bool
  | .eq, x, y => decide (x = y)
  | .ne, x, y => !decide (x = y)
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (y < x)
  | .ge, x, y => decide (y ≤ x)

/-- Signed types compare as integers, unsigned ones as naturals. -/
def cmpOp (op : CmpOp) (t : IntTy) (a b : BitVec (bits t)) : Bool :=
  cmpZ op (toZ t a) (toZ t b)

/-- `as` is only accepted where it cannot lose information (`castOk`), so there it equals `as%`. -/
def castZ (k : CastK) (t : IntTy) (z : Int) : BitVec (bits t) :=
  match k with
  | .exact => ofZ t z
  | .wrap => ofZ t z
  | .sat => ofZ t (clamp t z)

def castInt (k : CastK) (s t : IntTy) (a : BitVec (bits s)) : BitVec (bits t) :=
  castZ k t (toZ s a)

/-- Which int-to-int casts type-check: `as` needs every source value to fit the target. -/
def castOk : CastK → IntTy → IntTy → Bool
  | .exact, s, t =>
    (decide (signed s = signed t) && decide (bits s ≤ bits t)) ||
      (!signed s && signed t && decide (bits s < bits t))
  | .wrap, _, _ => true
  | .sat, _, _ => true

end StaveCore
