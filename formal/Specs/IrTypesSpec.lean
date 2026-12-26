set_option autoImplicit false

namespace IrTypesSpec

def isCharSpec (hi lo : UInt64) : Bool :=
  decide (hi = 0 ∧ lo.toNat ≤ 0x10FFFF ∧ ¬(0xD800 ≤ lo.toNat ∧ lo.toNat ≤ 0xDFFF))

def validLanesSpec (n : UInt32) : Bool :=
  decide (n.toNat = 2 ∨ n.toNat = 4 ∨ n.toNat = 8 ∨ n.toNat = 16 ∨ n.toNat = 32 ∨ n.toNat = 64)

def toBitsWidthSpec (n : UInt32) : Nat :=
  if n.toNat ≤ 8 then 8 else if n.toNat ≤ 16 then 16 else if n.toNat ≤ 32 then 32 else 64

def castKindSpec (op : UInt16) : Nat :=
  if op.toNat = 56 then 0
  else if op.toNat = 60 then 1
  else if op.toNat = 58 then 2
  else if op.toNat = 57 then 3
  else if op.toNat = 59 then 4
  else 255

def digitsSpec (f : UInt32) : Nat :=
  if f.toNat = 0 then 11
  else if f.toNat = 3 then 8
  else if f.toNat = 1 then 24
  else 53

end IrTypesSpec
