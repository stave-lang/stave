set_option autoImplicit false

namespace IrFormSpec

def isAlphaSpec (c : UInt8) : Bool :=
  decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def isDigitSpec (c : UInt8) : Bool :=
  decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def isLowerHexSpec (c : UInt8) : Bool :=
  decide ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102))

def isWsByteSpec (b : UInt8) : Bool :=
  decide (b.toNat = 32 ∨ b.toNat = 9 ∨ b.toNat = 13)

def isWordByteSpec (c : UInt8) : Bool :=
  isAlphaSpec c || isDigitSpec c || c == 95 || c == 46

def intWidthSpec (bits : UInt32) : Nat :=
  if bits.toNat = 0 then 8
  else if bits.toNat = 1 then 16
  else if bits.toNat = 2 then 32
  else 64

end IrFormSpec
