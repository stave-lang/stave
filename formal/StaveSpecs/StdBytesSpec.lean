set_option autoImplicit false

namespace StdBytesSpec

def alignTo (n al : UInt64) : UInt64 :=
  (n + (al - 1)) &&& ~~~(al - 1)

def isAsciiDigit (b : UInt8) : Bool :=
  decide (48 ≤ b.toNat ∧ b.toNat ≤ 57)

def isAsciiAlpha (b : UInt8) : Bool :=
  decide ((65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122))

def isAsciiWhitespace (b : UInt8) : Bool :=
  decide (b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 12 ∨ b.toNat = 13)

def isAsciiHexDigit (b : UInt8) : Bool :=
  isAsciiDigit b || decide ((65 ≤ b.toNat ∧ b.toNat ≤ 70) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 102))

def isAsciiAlphanumeric (b : UInt8) : Bool :=
  isAsciiAlpha b || isAsciiDigit b

theorem alignToMaskZero (n al : UInt64) :
    alignTo n al &&& (al - 1) = 0 := by
  unfold alignTo
  apply UInt64.toBitVec_inj.mp
  ext i hi
  simp [Bool.and_assoc]

end StdBytesSpec
