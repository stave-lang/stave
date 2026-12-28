set_option autoImplicit false

namespace StdNumSpec

def absDiffI32Spec (a b : Int32) : UInt32 :=
  UInt32.ofNat (a.toInt - b.toInt).natAbs

def absDiffI64Spec (a b : Int64) : UInt64 :=
  UInt64.ofNat (a.toInt - b.toInt).natAbs

def absDiffU32Spec (a b : UInt32) : UInt32 :=
  if a ≥ b then a - b else b - a

def absDiffU64Spec (a b : UInt64) : UInt64 :=
  if a ≥ b then a - b else b - a

def absDiffUsizeSpec (a b : UInt64) : UInt64 :=
  absDiffU64Spec a b

theorem absDiffI32SpecToInt (a b : Int32) :
    ((absDiffI32Spec a b).toNat : Int) =
      if b.toInt ≤ a.toInt then a.toInt - b.toInt else b.toInt - a.toInt := by
  have ha1 : (-2147483648 : Int) ≤ a.toInt := Int32.le_toInt a
  have ha2 : a.toInt ≤ 2147483647 := Int32.toInt_le a
  have hb1 : (-2147483648 : Int) ≤ b.toInt := Int32.le_toInt b
  have hb2 : b.toInt ≤ 2147483647 := Int32.toInt_le b
  unfold absDiffI32Spec
  rw [UInt32.toNat_ofNat']
  change ((((a.toInt - b.toInt).natAbs % 4294967296 : Nat) : Int)) = _
  omega

theorem absDiffI64SpecToInt (a b : Int64) :
    ((absDiffI64Spec a b).toNat : Int) =
      if b.toInt ≤ a.toInt then a.toInt - b.toInt else b.toInt - a.toInt := by
  have ha1 : (-9223372036854775808 : Int) ≤ a.toInt := Int64.le_toInt a
  have ha2 : a.toInt ≤ 9223372036854775807 := Int64.toInt_le a
  have hb1 : (-9223372036854775808 : Int) ≤ b.toInt := Int64.le_toInt b
  have hb2 : b.toInt ≤ 9223372036854775807 := Int64.toInt_le b
  unfold absDiffI64Spec
  rw [UInt64.toNat_ofNat']
  change ((((a.toInt - b.toInt).natAbs % 18446744073709551616 : Nat) : Int)) = _
  omega

end StdNumSpec
