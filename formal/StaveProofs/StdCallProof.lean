import IrCode.Words
import StaveExtracted.StaveStdIr
import StaveProofs.StdNumProof
import StaveProofs.StdBytesProof

set_option autoImplicit false

namespace StdCallProof

open Ir Ir.Code StdNumSpec StdBytesSpec StdNumProof StdBytesProof

private theorem hasI32 (x : Int32) :
    staveStdIr.tab.types.has staveStdIr.tab.types.depth 0 (.int x.toInt) = true := by
  have h1 : (-2147483648 : Int) ≤ x.toInt := Int32.le_toInt x
  have h2 : x.toInt ≤ 2147483647 := Int32.toInt_le x
  show (IT.mk true 32).fits x.toInt = true
  unfold IT.fits IT.lo IT.hi
  dsimp only
  rw [if_pos rfl, if_pos rfl, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reduceSub, Int.reducePow]
  omega

private theorem hasI64 (x : Int64) :
    staveStdIr.tab.types.has staveStdIr.tab.types.depth 3 (.int x.toInt) = true := by
  have h1 : (-9223372036854775808 : Int) ≤ x.toInt := Int64.le_toInt x
  have h2 : x.toInt ≤ 9223372036854775807 := Int64.toInt_le x
  show (IT.mk true 64).fits x.toInt = true
  unfold IT.fits IT.lo IT.hi
  dsimp only
  rw [if_pos rfl, if_pos rfl, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reduceSub, Int.reducePow]
  omega

private theorem hasU32 (x : UInt32) :
    staveStdIr.tab.types.has staveStdIr.tab.types.depth 1 (.int (x.toNat : Int)) = true := by
  have hx := x.toNat_lt
  show (IT.mk false 32).fits (x.toNat : Int) = true
  unfold IT.fits IT.lo IT.hi
  dsimp only
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reducePow, Int.reducePow] at hx ⊢
  omega

private theorem hasU64 (x : UInt64) :
    staveStdIr.tab.types.has staveStdIr.tab.types.depth 4 (word x) = true := by
  have hx := x.toNat_lt
  show (IT.mk false 64).fits (x.toNat : Int) = true
  unfold IT.fits IT.lo IT.hi
  dsimp only
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reducePow, Int.reducePow] at hx ⊢
  omega

private theorem hasSize (x : UInt64) :
    staveStdIr.tab.types.has staveStdIr.tab.types.depth 5 (word x) = true := by
  have hx := x.toNat_lt
  show (IT.mk false 64).fits (x.toNat : Int) = true
  unfold IT.fits IT.lo IT.hi
  dsimp only
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reducePow, Int.reducePow] at hx ⊢
  omega

private theorem hasU8 (b : UInt8) :
    staveStdIr.tab.types.has staveStdIr.tab.types.depth 6 (.int (b.toNat : Int)) = true := by
  have hb := b.toNat_lt
  show (IT.mk false 8).fits (b.toNat : Int) = true
  unfold IT.fits IT.lo IT.hi
  dsimp only
  rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  simp only [Nat.reducePow, Int.reducePow] at hb ⊢
  omega

private theorem takesI32 (a b : Int32) :
    takes staveStdIr.tab.types [0, 0] [.int a.toInt, .int b.toInt] = true := by
  show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 0 (.int a.toInt) &&
    (staveStdIr.tab.types.has staveStdIr.tab.types.depth 0 (.int b.toInt) && true)) = true
  rw [hasI32 a, hasI32 b]
  rfl

private theorem takesI64 (a b : Int64) :
    takes staveStdIr.tab.types [3, 3] [.int a.toInt, .int b.toInt] = true := by
  show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 3 (.int a.toInt) &&
    (staveStdIr.tab.types.has staveStdIr.tab.types.depth 3 (.int b.toInt) && true)) = true
  rw [hasI64 a, hasI64 b]
  rfl

private theorem takesU32 (a b : UInt32) :
    takes staveStdIr.tab.types [1, 1] [.int (a.toNat : Int), .int (b.toNat : Int)] = true := by
  show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 1 (.int (a.toNat : Int)) &&
    (staveStdIr.tab.types.has staveStdIr.tab.types.depth 1 (.int (b.toNat : Int)) && true)) = true
  rw [hasU32 a, hasU32 b]
  rfl

private theorem takesU64 (a b : UInt64) :
    takes staveStdIr.tab.types [4, 4] [word a, word b] = true := by
  show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 4 (word a) &&
    (staveStdIr.tab.types.has staveStdIr.tab.types.depth 4 (word b) && true)) = true
  rw [hasU64 a, hasU64 b]
  rfl

private theorem takesSize (a b : UInt64) :
    takes staveStdIr.tab.types [5, 5] [word a, word b] = true := by
  show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 5 (word a) &&
    (staveStdIr.tab.types.has staveStdIr.tab.types.depth 5 (word b) && true)) = true
  rw [hasSize a, hasSize b]
  rfl

private theorem takesU8 (b : UInt8) :
    takes staveStdIr.tab.types [6] [.int (b.toNat : Int)] = true := by
  show (staveStdIr.tab.types.has staveStdIr.tab.types.depth 6 (.int (b.toNat : Int)) && true) = true
  rw [hasU8 b]
  rfl

theorem abs_diff_i32_named :
    staveStdIr.named "std.math.abs_diff_i32" [] = some staveStdIr.at.std.math.abs_diff_i32 := by
  decide +kernel

theorem abs_diff_i32_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (a b : Int32) (h : Fn.gives staveStdIr.std.math.abs_diff_i32 ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.math.abs_diff_i32
      [.int a.toInt, .int b.toInt] m K ↔
      K (some (.int ((absDiffI32Spec a b).toNat : Int))) m :=
  Callee.iff (abs_diff_i32_spec a b) (x := staveStdIr.std.math.abs_diff_i32) rfl rfl (takesI32 a b) h

theorem abs_diff_i64_named :
    staveStdIr.named "std.math.abs_diff_i64" [] = some staveStdIr.at.std.math.abs_diff_i64 := by
  decide +kernel

theorem abs_diff_i64_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (a b : Int64) (h : Fn.gives staveStdIr.std.math.abs_diff_i64 ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.math.abs_diff_i64
      [.int a.toInt, .int b.toInt] m K ↔
      K (some (word (absDiffI64Spec a b))) m :=
  Callee.iff (abs_diff_i64_spec a b) (x := staveStdIr.std.math.abs_diff_i64) rfl rfl (takesI64 a b) h

theorem abs_diff_u32_named :
    staveStdIr.named "std.math.abs_diff_u32" [] = some staveStdIr.at.std.math.abs_diff_u32 := by
  decide +kernel

theorem abs_diff_u32_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (a b : UInt32) (h : Fn.gives staveStdIr.std.math.abs_diff_u32 ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.math.abs_diff_u32
      [.int (a.toNat : Int), .int (b.toNat : Int)] m K ↔
      K (some (.int ((absDiffU32Spec a b).toNat : Int))) m :=
  Callee.iff (abs_diff_u32_spec a b) (x := staveStdIr.std.math.abs_diff_u32) rfl rfl (takesU32 a b) h

theorem abs_diff_u64_named :
    staveStdIr.named "std.math.abs_diff_u64" [] = some staveStdIr.at.std.math.abs_diff_u64 := by
  decide +kernel

theorem abs_diff_u64_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (a b : UInt64) (h : Fn.gives staveStdIr.std.math.abs_diff_u64 ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.math.abs_diff_u64
      [word a, word b] m K ↔
      K (some (word (absDiffU64Spec a b))) m :=
  Callee.iff (abs_diff_u64_spec a b) (x := staveStdIr.std.math.abs_diff_u64) rfl rfl (takesU64 a b) h

theorem abs_diff_usize_named :
    staveStdIr.named "std.math.abs_diff_usize" [] = some staveStdIr.at.std.math.abs_diff_usize := by
  decide +kernel

theorem abs_diff_usize_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (a b : UInt64) (h : Fn.gives staveStdIr.std.math.abs_diff_usize ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.math.abs_diff_usize
      [word a, word b] m K ↔
      K (some (word (absDiffUsizeSpec a b))) m :=
  Callee.iff (abs_diff_usize_spec a b) (x := staveStdIr.std.math.abs_diff_usize) rfl rfl (takesSize a b) h

theorem align_to_named :
    staveStdIr.named "std.mem.align_to" [] = some staveStdIr.at.std.mem.align_to := by
  decide +kernel

theorem align_to_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (n al : UInt64) (h : Fn.gives staveStdIr.std.mem.align_to ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.mem.align_to
      [word n, word al] m K ↔
      K (some (word (alignTo n al))) m :=
  Callee.iff (align_to_spec n al) (x := staveStdIr.std.mem.align_to) rfl rfl (takesSize n al) h

theorem is_ascii_digit_named :
    staveStdIr.named "std.string.is_ascii_digit" [] = some staveStdIr.at.std.string.is_ascii_digit := by
  decide +kernel

theorem is_ascii_digit_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (b : UInt8) (h : Fn.gives staveStdIr.std.string.is_ascii_digit ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.string.is_ascii_digit
      [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiDigit b))) m :=
  Callee.iff (is_ascii_digit_spec b) (x := staveStdIr.std.string.is_ascii_digit) rfl rfl (takesU8 b) h

theorem is_ascii_alpha_named :
    staveStdIr.named "std.string.is_ascii_alpha" [] = some staveStdIr.at.std.string.is_ascii_alpha := by
  decide +kernel

theorem is_ascii_alpha_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (b : UInt8) (h : Fn.gives staveStdIr.std.string.is_ascii_alpha ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.string.is_ascii_alpha
      [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiAlpha b))) m :=
  Callee.iff (is_ascii_alpha_spec b) (x := staveStdIr.std.string.is_ascii_alpha) rfl rfl (takesU8 b) h

theorem is_ascii_whitespace_named :
    staveStdIr.named "std.string.is_ascii_whitespace" [] = some staveStdIr.at.std.string.is_ascii_whitespace := by
  decide +kernel

theorem is_ascii_whitespace_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (b : UInt8) (h : Fn.gives staveStdIr.std.string.is_ascii_whitespace ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.string.is_ascii_whitespace
      [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiWhitespace b))) m :=
  Callee.iff (is_ascii_whitespace_spec b) (x := staveStdIr.std.string.is_ascii_whitespace) rfl rfl (takesU8 b) h

theorem is_ascii_hexdigit_named :
    staveStdIr.named "std.string.is_ascii_hexdigit" [] = some staveStdIr.at.std.string.is_ascii_hexdigit := by
  decide +kernel

theorem is_ascii_hexdigit_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (b : UInt8) (h : Fn.gives staveStdIr.std.string.is_ascii_hexdigit ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.string.is_ascii_hexdigit
      [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiHexDigit b))) m :=
  Callee.iff (is_ascii_hexdigit_spec b) (x := staveStdIr.std.string.is_ascii_hexdigit) rfl rfl (takesU8 b) h

theorem is_ascii_alphanumeric_named :
    staveStdIr.named "std.string.is_ascii_alphanumeric" [] = some staveStdIr.at.std.string.is_ascii_alphanumeric := by
  decide +kernel

theorem is_ascii_alphanumeric_callee {W : World} {m : Mem} {ty : Option Ty} {K : Post}
    (b : UInt8) (h : Fn.gives staveStdIr.std.string.is_ascii_alphanumeric ty = true) :
    Callee W staveStdIr ty staveStdIr.at.std.string.is_ascii_alphanumeric
      [.int (b.toNat : Int)] m K ↔
      K (some (.bool (isAsciiAlphanumeric b))) m :=
  Callee.iff (is_ascii_alphanumeric_spec b) (x := staveStdIr.std.string.is_ascii_alphanumeric) rfl rfl (takesU8 b) h

end StdCallProof
