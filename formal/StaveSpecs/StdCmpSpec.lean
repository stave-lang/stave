import StaveSpecs.StdNumSpec
import StaveSpecs.StdBytesSpec

set_option autoImplicit false

namespace StdCmpSpec

open StdNumSpec StdBytesSpec

theorem absDiffU32_symm (a b : UInt32) : absDiffU32Spec a b = absDiffU32Spec b a := by
  unfold absDiffU32Spec
  change (if b ≤ a then a - b else b - a) = (if a ≤ b then b - a else a - b)
  by_cases hab : b ≤ a <;> by_cases hba : a ≤ b
  · rw [ite_eq_left hab, ite_eq_left hba]
    have h1 := UInt32.le_iff_toNat_le.mp hab
    have h2 := UInt32.le_iff_toNat_le.mp hba
    have heq : a = b := UInt32.toNat_inj.mp (by omega)
    rw [heq]
  · rw [ite_eq_left hab, ite_eq_right hba]
  · rw [ite_eq_right hab, ite_eq_left hba]
  · exfalso
    have h1 := mt UInt32.le_iff_toNat_le.mpr hab
    have h2 := mt UInt32.le_iff_toNat_le.mpr hba
    omega

theorem absDiffU64_symm (a b : UInt64) : absDiffU64Spec a b = absDiffU64Spec b a := by
  unfold absDiffU64Spec
  change (if b ≤ a then a - b else b - a) = (if a ≤ b then b - a else a - b)
  by_cases hab : b ≤ a <;> by_cases hba : a ≤ b
  · rw [ite_eq_left hab, ite_eq_left hba]
    have h1 := UInt64.le_iff_toNat_le.mp hab
    have h2 := UInt64.le_iff_toNat_le.mp hba
    have heq : a = b := UInt64.toNat_inj.mp (by omega)
    rw [heq]
  · rw [ite_eq_left hab, ite_eq_right hba]
  · rw [ite_eq_right hab, ite_eq_left hba]
  · exfalso
    have h1 := mt UInt64.le_iff_toNat_le.mpr hab
    have h2 := mt UInt64.le_iff_toNat_le.mpr hba
    omega

theorem absDiffI32_symm (a b : Int32) : absDiffI32Spec a b = absDiffI32Spec b a := by
  unfold absDiffI32Spec
  have h : (a.toInt - b.toInt).natAbs = (b.toInt - a.toInt).natAbs := by omega
  rw [h]

theorem absDiffI64_symm (a b : Int64) : absDiffI64Spec a b = absDiffI64Spec b a := by
  unfold absDiffI64Spec
  have h : (a.toInt - b.toInt).natAbs = (b.toInt - a.toInt).natAbs := by omega
  rw [h]

theorem absDiffU32_self (a : UInt32) : absDiffU32Spec a a = 0 := by
  unfold absDiffU32Spec
  have hle : a ≤ a := UInt32.le_iff_toNat_le.mpr (Nat.le_refl _)
  change (if a ≤ a then a - a else a - a) = 0
  rw [ite_eq_left hle]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le a a hle]
  exact Nat.sub_self a.toNat

theorem absDiffU64_self (a : UInt64) : absDiffU64Spec a a = 0 := by
  unfold absDiffU64Spec
  have hle : a ≤ a := UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  change (if a ≤ a then a - a else a - a) = 0
  rw [ite_eq_left hle]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le a a hle]
  exact Nat.sub_self a.toNat

theorem absDiffI32_self (a : Int32) : absDiffI32Spec a a = 0 := by
  unfold absDiffI32Spec
  have h : (a.toInt - a.toInt).natAbs = 0 := by omega
  rw [h]
  rfl

theorem absDiffI64_self (a : Int64) : absDiffI64Spec a a = 0 := by
  unfold absDiffI64Spec
  have h : (a.toInt - a.toInt).natAbs = 0 := by omega
  rw [h]
  rfl

theorem absDiffU32_eq_zero_iff (a b : UInt32) : absDiffU32Spec a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold absDiffU32Spec at h
    change (if b ≤ a then a - b else b - a) = 0 at h
    by_cases hab : b ≤ a
    · rw [ite_eq_left hab] at h
      have hn : (a - b).toNat = 0 := congrArg UInt32.toNat h
      rw [UInt32.toNat_sub_of_le a b hab] at hn
      have hle := UInt32.le_iff_toNat_le.mp hab
      exact UInt32.toNat_inj.mp (by omega)
    · rw [ite_eq_right hab] at h
      have hgt := mt UInt32.le_iff_toNat_le.mpr hab
      have hba : a ≤ b := UInt32.le_iff_toNat_le.mpr (by omega)
      have hn : (b - a).toNat = 0 := congrArg UInt32.toNat h
      rw [UInt32.toNat_sub_of_le b a hba] at hn
      exact UInt32.toNat_inj.mp (by omega)
  · intro h
    subst h
    exact absDiffU32_self a

theorem absDiffU64_eq_zero_iff (a b : UInt64) : absDiffU64Spec a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold absDiffU64Spec at h
    change (if b ≤ a then a - b else b - a) = 0 at h
    by_cases hab : b ≤ a
    · rw [ite_eq_left hab] at h
      have hn : (a - b).toNat = 0 := congrArg UInt64.toNat h
      rw [UInt64.toNat_sub_of_le a b hab] at hn
      have hle := UInt64.le_iff_toNat_le.mp hab
      exact UInt64.toNat_inj.mp (by omega)
    · rw [ite_eq_right hab] at h
      have hgt := mt UInt64.le_iff_toNat_le.mpr hab
      have hba : a ≤ b := UInt64.le_iff_toNat_le.mpr (by omega)
      have hn : (b - a).toNat = 0 := congrArg UInt64.toNat h
      rw [UInt64.toNat_sub_of_le b a hba] at hn
      exact UInt64.toNat_inj.mp (by omega)
  · intro h
    subst h
    exact absDiffU64_self a

theorem isAsciiDigit_alphanumeric (b : UInt8) (h : isAsciiDigit b = true) :
    isAsciiAlphanumeric b = true := by
  unfold isAsciiAlphanumeric
  rw [h, Bool.or_true]

theorem isAsciiDigit_hexdigit (b : UInt8) (h : isAsciiDigit b = true) :
    isAsciiHexDigit b = true := by
  unfold isAsciiHexDigit
  rw [h, Bool.true_or]

theorem isAsciiAlpha_alphanumeric (b : UInt8) (h : isAsciiAlpha b = true) :
    isAsciiAlphanumeric b = true := by
  unfold isAsciiAlphanumeric
  rw [h, Bool.true_or]

theorem isAsciiDigit_not_alpha (b : UInt8) (h : isAsciiDigit b = true) :
    isAsciiAlpha b = false := by
  unfold isAsciiDigit at h
  unfold isAsciiAlpha
  rw [decide_eq_true_eq] at h
  rw [decide_eq_false_iff_not]
  omega

theorem isAsciiWhitespace_not_alphanumeric (b : UInt8) (h : isAsciiWhitespace b = true) :
    isAsciiAlphanumeric b = false := by
  unfold isAsciiWhitespace at h
  unfold isAsciiAlphanumeric isAsciiAlpha isAsciiDigit
  rw [decide_eq_true_eq] at h
  have h1 : decide ((65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122)) = false := by
    rw [decide_eq_false_iff_not]
    omega
  have h2 : decide (48 ≤ b.toNat ∧ b.toNat ≤ 57) = false := by
    rw [decide_eq_false_iff_not]
    omega
  rw [h1, h2]
  rfl

def clampU32 (x limit : UInt32) : UInt32 :=
  if x > limit then limit else x

theorem clampU32_le_limit (x limit : UInt32) : clampU32 x limit ≤ limit := by
  unfold clampU32
  change (if limit < x then limit else x) ≤ limit
  by_cases h : limit < x
  · rw [ite_eq_left h]
    exact UInt32.le_iff_toNat_le.mpr (Nat.le_refl _)
  · rw [ite_eq_right h]
    have hlt := mt UInt32.lt_iff_toNat_lt.mpr h
    exact UInt32.le_iff_toNat_le.mpr (by omega)

theorem clampU32_le_self (x limit : UInt32) : clampU32 x limit ≤ x := by
  unfold clampU32
  change (if limit < x then limit else x) ≤ x
  by_cases h : limit < x
  · rw [ite_eq_left h]
    have hlt := UInt32.lt_iff_toNat_lt.mp h
    exact UInt32.le_iff_toNat_le.mpr (by omega)
  · rw [ite_eq_right h]
    exact UInt32.le_iff_toNat_le.mpr (Nat.le_refl _)

def clampU64 (x limit : UInt64) : UInt64 :=
  if x > limit then limit else x

theorem clampU64_le_limit (x limit : UInt64) : clampU64 x limit ≤ limit := by
  unfold clampU64
  change (if limit < x then limit else x) ≤ limit
  by_cases h : limit < x
  · rw [ite_eq_left h]
    exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)
  · rw [ite_eq_right h]
    have hlt := mt UInt64.lt_iff_toNat_lt.mpr h
    exact UInt64.le_iff_toNat_le.mpr (by omega)

def windowFitU64 (offset len cap : UInt64) : Bool :=
  decide (offset ≤ cap ∧ len ≤ cap - offset)

theorem windowFitU64_iff (offset len cap : UInt64) :
    windowFitU64 offset len cap = true ↔ offset.toNat + len.toNat ≤ cap.toNat := by
  unfold windowFitU64
  rw [decide_eq_true_eq]
  constructor
  · intro ⟨ho, hl⟩
    have ho' := UInt64.le_iff_toNat_le.mp ho
    have hl' := UInt64.le_iff_toNat_le.mp hl
    rw [UInt64.toNat_sub_of_le cap offset ho] at hl'
    omega
  · intro h
    have ho : offset ≤ cap := UInt64.le_iff_toNat_le.mpr (by omega)
    refine ⟨ho, UInt64.le_iff_toNat_le.mpr ?_⟩
    rw [UInt64.toNat_sub_of_le cap offset ho]
    omega

end StdCmpSpec
