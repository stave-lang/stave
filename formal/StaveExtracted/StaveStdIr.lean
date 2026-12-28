import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def staveStdIr.types : Types where
  keys := #[
    .int true .w32,
    .int false .w32,
    .bool,
    .int true .w64,
    .int false .w64,
    .int false .size,
    .int false .w8,
    .int false .w16]
  shapes := #[
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨4, 4, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩,
    ⟨2, 2, []⟩]

def staveStdIr.tables : Tables where
  target := "x86_64-linux-v2"
  release := true
  types := staveStdIr.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "std/math.stv" 0 8 "std.math.abs_diff_i32",
    site "std/math.stv" 0 8 "std.math.abs_diff_i64",
    site "std/math.stv" 0 8 "std.math.abs_diff_u32",
    site "std/math.stv" 1 29 "std.math.abs_diff_u32",
    site "std/math.stv" 1 40 "std.math.abs_diff_u32",
    site "std/math.stv" 0 8 "std.math.abs_diff_u64",
    site "std/math.stv" 1 29 "std.math.abs_diff_u64",
    site "std/math.stv" 1 40 "std.math.abs_diff_u64",
    site "std/math.stv" 0 8 "std.math.abs_diff_usize",
    site "std/math.stv" 1 12 "std.math.abs_diff_usize",
    site "std/mem.stv" 0 8 "std.mem.align_to",
    site "std/string.stv" 0 8 "std.string.is_ascii_digit",
    site "std/string.stv" 0 8 "std.string.is_ascii_alpha",
    site "std/string.stv" 0 8 "std.string.is_ascii_whitespace",
    site "std/string.stv" 0 8 "std.string.is_ascii_hexdigit",
    site "std/string.stv" 1 12 "std.string.is_ascii_hexdigit",
    site "std/string.stv" 0 8 "std.string.is_ascii_alphanumeric",
    site "std/string.stv" 1 12 "std.string.is_ascii_alphanumeric",
    site "std/string.stv" 1 33 "std.string.is_ascii_alphanumeric",
    site "../../../compiler/ir/src/vtypes.stv" 0 8 "ir.vtypes.is_char",
    site "../../../compiler/ir/src/vtypes.stv" 0 8 "ir.vtypes.valid_lanes",
    site "../../../compiler/ir/src/vtypes.stv" 1 41 "ir.vtypes.valid_lanes",
    site "../../../compiler/ir/src/vtypes.stv" 0 8 "ir.vtypes.to_bits_width",
    site "../../../compiler/ir/src/vtypes.stv" 0 8 "ir.vtypes.cast_kind",
    site "../../../compiler/ir/src/vtypes.stv" 0 8 "ir.vtypes.digits",
    site "../../../compiler/ir/src/bytes.stv" 0 8 "ir.bytes.is_alpha",
    site "../../../compiler/ir/src/bytes.stv" 0 8 "ir.bytes.is_digit",
    site "../../../compiler/ir/src/bytes.stv" 0 8 "ir.bytes.is_lower_hex",
    site "../../../compiler/ir/src/bytes.stv" 1 12 "ir.bytes.is_lower_hex",
    site "../../../compiler/ir/src/bytes.stv" 0 8 "ir.bytes.is_ws_byte",
    site "../../../compiler/ir/src/bytes.stv" 0 8 "ir.bytes.is_word_byte",
    site "../../../compiler/ir/src/bytes.stv" 1 12 "ir.bytes.is_word_byte",
    site "../../../compiler/ir/src/bytes.stv" 1 27 "ir.bytes.is_word_byte",
    site "../../../compiler/ir/src/wcheck.stv" 0 8 "ir.wcheck.int_width"]
  statics := #[]
  main := none
  init := none
  cell := none

def staveStdIr.std.math.abs_diff_i32 : Fn :=
  fn 0 "std.math.abs_diff_i32" [0, 0] (some 1) false 0 #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .val 1], [some 0, some 0], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .total .subWrap, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 4, .cast .wrap, some 1, [.val 3], [some 0], none⟩], .br ⟨3, [.val 4]⟩⟩,
    ⟨[], #[
      ⟨some 5, .total .subWrap, some 0, [.val 1, .val 0], [some 0, some 0], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.val 5], [some 0], none⟩], .br ⟨3, [.val 6]⟩⟩,
    ⟨[(7, 1)], #[], .ret (some (.val 7))⟩]

def staveStdIr.std.math.abs_diff_i64 : Fn :=
  fn 1 "std.math.abs_diff_i64" [3, 3] (some 4) false 1 #[
    ⟨[(0, 3), (1, 3)], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .val 1], [some 3, some 3], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .total .subWrap, some 3, [.val 0, .val 1], [some 3, some 3], none⟩,
      ⟨some 4, .cast .wrap, some 4, [.val 3], [some 3], none⟩], .br ⟨3, [.val 4]⟩⟩,
    ⟨[], #[
      ⟨some 5, .total .subWrap, some 3, [.val 1, .val 0], [some 3, some 3], none⟩,
      ⟨some 6, .cast .wrap, some 4, [.val 5], [some 3], none⟩], .br ⟨3, [.val 6]⟩⟩,
    ⟨[(7, 4)], #[], .ret (some (.val 7))⟩]

def staveStdIr.std.math.abs_diff_u32 : Fn :=
  fn 2 "std.math.abs_diff_u32" [1, 1] (some 1) false 2 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .val 1], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .arith .sub, some 1, [.val 0, .val 1], [some 1, some 1], some 3⟩], .br ⟨3, [.val 3]⟩⟩,
    ⟨[], #[
      ⟨some 4, .arith .sub, some 1, [.val 1, .val 0], [some 1, some 1], some 4⟩], .br ⟨3, [.val 4]⟩⟩,
    ⟨[(5, 1)], #[], .ret (some (.val 5))⟩]

def staveStdIr.std.math.abs_diff_u64 : Fn :=
  fn 3 "std.math.abs_diff_u64" [4, 4] (some 4) false 5 #[
    ⟨[(0, 4), (1, 4)], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .val 1], [some 4, some 4], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .arith .sub, some 4, [.val 0, .val 1], [some 4, some 4], some 6⟩], .br ⟨3, [.val 3]⟩⟩,
    ⟨[], #[
      ⟨some 4, .arith .sub, some 4, [.val 1, .val 0], [some 4, some 4], some 7⟩], .br ⟨3, [.val 4]⟩⟩,
    ⟨[(5, 4)], #[], .ret (some (.val 5))⟩]

def staveStdIr.std.math.abs_diff_usize : Fn :=
  fn 4 "std.math.abs_diff_usize" [5, 5] (some 5) false 8 #[
    ⟨[(0, 5), (1, 5)], #[
      ⟨some 2, .cast .exact, some 4, [.val 0], [some 5], none⟩,
      ⟨some 3, .cast .exact, some 4, [.val 1], [some 5], none⟩,
      ⟨some 4, .call 3, some 4, [.val 2, .val 3], [some 4, some 4], some 9⟩,
      ⟨some 5, .cast .exact, some 5, [.val 4], [some 4], none⟩], .ret (some (.val 5))⟩]

def staveStdIr.std.mem.align_to : Fn :=
  fn 5 "std.mem.align_to" [5, 5] (some 5) false 10 #[
    ⟨[(0, 5), (1, 5)], #[
      ⟨some 2, .total .subWrap, some 5, [.val 1, .int 1 (some 5)], [some 5, some 5], none⟩,
      ⟨some 3, .total .addWrap, some 5, [.val 0, .val 2], [some 5, some 5], none⟩,
      ⟨some 4, .total .not, some 5, [.val 2], [some 5], none⟩,
      ⟨some 5, .total .and, some 5, [.val 3, .val 4], [some 5, some 5], none⟩], .ret (some (.val 5))⟩]

def staveStdIr.std.string.is_ascii_digit : Fn :=
  fn 6 "std.string.is_ascii_digit" [6] (some 2) false 11 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .total .subWrap, some 6, [.val 0, .int 48 (some 6)], [some 6, some 6], none⟩,
      ⟨some 2, .total .lt, some 2, [.val 1, .int 10 (some 6)], [some 6, some 6], none⟩], .ret (some (.val 2))⟩]

def staveStdIr.std.string.is_ascii_alpha : Fn :=
  fn 7 "std.string.is_ascii_alpha" [6] (some 2) false 12 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .total .or, some 6, [.val 0, .int 32 (some 6)], [some 6, some 6], none⟩,
      ⟨some 2, .total .subWrap, some 6, [.val 1, .int 97 (some 6)], [some 6, some 6], none⟩,
      ⟨some 3, .total .lt, some 2, [.val 2, .int 26 (some 6)], [some 6, some 6], none⟩], .ret (some (.val 3))⟩]

def staveStdIr.std.string.is_ascii_whitespace : Fn :=
  fn 8 "std.string.is_ascii_whitespace" [6] (some 2) false 13 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .total .eq, some 2, [.val 0, .int 32 (some 6)], [some 6, some 6], none⟩], .cbr (.val 1) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .int 9 (some 6)], [some 6, some 6], none⟩], .cbr (.val 2) ⟨5, []⟩ ⟨6, [.int 0 (some 2)]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .ne, some 2, [.val 0, .int 11 (some 6)], [some 6, some 6], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .br ⟨2, [.val 5]⟩⟩,
    ⟨[], #[
      ⟨some 6, .total .le, some 2, [.val 0, .int 13 (some 6)], [some 6, some 6], none⟩], .br ⟨6, [.val 6]⟩⟩,
    ⟨[(7, 2)], #[], .cbr (.val 7) ⟨3, []⟩ ⟨4, [.int 0 (some 2)]⟩⟩]

def staveStdIr.std.string.is_ascii_hexdigit : Fn :=
  fn 9 "std.string.is_ascii_hexdigit" [6] (some 2) false 14 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .call 6, some 2, [.val 0], [some 6], some 15⟩], .cbr (.val 1) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .or, some 6, [.val 0, .int 32 (some 6)], [some 6, some 6], none⟩,
      ⟨some 3, .total .subWrap, some 6, [.val 2, .int 97 (some 6)], [some 6, some 6], none⟩,
      ⟨some 4, .total .lt, some 2, [.val 3, .int 6 (some 6)], [some 6, some 6], none⟩], .br ⟨2, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .ret (some (.val 5))⟩]

def staveStdIr.std.string.is_ascii_alphanumeric : Fn :=
  fn 10 "std.string.is_ascii_alphanumeric" [6] (some 2) false 16 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .call 7, some 2, [.val 0], [some 6], some 17⟩], .cbr (.val 1) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .call 6, some 2, [.val 0], [some 6], some 18⟩], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩]

def staveStdIr.ir.vtypes.is_char : Fn :=
  fn 11 "ir.vtypes.is_char" [4, 4] (some 2) false 19 #[
    ⟨[(0, 4), (1, 4)], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 0 (some 4)], [some 4, some 4], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 3, .total .ge, some 2, [.val 1, .int 55296 (some 4)], [some 4, some 4], none⟩], .cbr (.val 3) ⟨5, []⟩ ⟨6, [.int 0 (some 2)]⟩⟩,
    ⟨[(4, 2)], #[], .ret (some (.val 4))⟩,
    ⟨[], #[
      ⟨some 5, .total .le, some 2, [.val 1, .int 1114111 (some 4)], [some 4, some 4], none⟩], .br ⟨4, [.val 5]⟩⟩,
    ⟨[(6, 2)], #[], .cbr (.val 6) ⟨1, []⟩ ⟨2, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 7, .total .le, some 2, [.val 1, .int 57343 (some 4)], [some 4, some 4], none⟩], .br ⟨6, [.val 7]⟩⟩,
    ⟨[(8, 2)], #[
      ⟨some 9, .total .not, some 2, [.val 8], [some 2], none⟩], .br ⟨2, [.val 9]⟩⟩]

def staveStdIr.ir.vtypes.valid_lanes : Fn :=
  fn 12 "ir.vtypes.valid_lanes" [1] (some 2) false 20 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .ge, some 2, [.val 0, .int 2 (some 1)], [some 1, some 1], none⟩], .cbr (.val 1) ⟨3, []⟩ ⟨4, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 2, .arith .sub, some 1, [.val 0, .int 1 (some 1)], [some 1, some 1], some 21⟩,
      ⟨some 3, .total .and, some 1, [.val 0, .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .total .eq, some 2, [.val 3, .int 0 (some 1)], [some 1, some 1], none⟩], .br ⟨2, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .ret (some (.val 5))⟩,
    ⟨[], #[
      ⟨some 6, .total .le, some 2, [.val 0, .int 64 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 6]⟩⟩,
    ⟨[(7, 2)], #[], .cbr (.val 7) ⟨1, []⟩ ⟨2, [.int 0 (some 2)]⟩⟩]

def staveStdIr.ir.vtypes.to_bits_width : Fn :=
  fn 13 "ir.vtypes.to_bits_width" [1] (some 1) false 22 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .le, some 2, [.val 0, .int 8 (some 1)], [some 1, some 1], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 8 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .le, some 2, [.val 0, .int 16 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(3, 1)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[], .br ⟨6, [.int 16 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 4, .total .le, some 2, [.val 0, .int 32 (some 1)], [some 1, some 1], none⟩], .cbr (.val 4) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[(5, 1)], #[], .br ⟨3, [.val 5]⟩⟩,
    ⟨[], #[], .br ⟨9, [.int 32 (some 1)]⟩⟩,
    ⟨[], #[], .br ⟨9, [.int 64 (some 1)]⟩⟩,
    ⟨[(6, 1)], #[], .br ⟨6, [.val 6]⟩⟩]

def staveStdIr.ir.vtypes.cast_kind : Fn :=
  fn 14 "ir.vtypes.cast_kind" [7] (some 6) false 23 #[
    ⟨[(0, 7)], #[
      ⟨some 1, .total .eq, some 2, [.val 0, .int 56 (some 7)], [some 7, some 7], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 6)))⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 60 (some 7)], [some 7, some 7], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1 (some 6)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 2, [.val 0, .int 58 (some 7)], [some 7, some 7], none⟩], .cbr (.val 3) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 2 (some 6)))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 0, .int 57 (some 7)], [some 7, some 7], none⟩], .cbr (.val 4) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[], .ret (some (.int 3 (some 6)))⟩,
    ⟨[], #[
      ⟨some 5, .total .eq, some 2, [.val 0, .int 59 (some 7)], [some 7, some 7], none⟩], .cbr (.val 5) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .ret (some (.int 4 (some 6)))⟩,
    ⟨[], #[], .ret (some (.int 255 (some 6)))⟩]

def staveStdIr.ir.vtypes.digits : Fn :=
  fn 15 "ir.vtypes.digits" [1] (some 1) false 24 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .eq, some 2, [.val 0, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 11 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 3 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(3, 1)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[], .br ⟨6, [.int 8 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 0, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 4) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[(5, 1)], #[], .br ⟨3, [.val 5]⟩⟩,
    ⟨[], #[], .br ⟨9, [.int 24 (some 1)]⟩⟩,
    ⟨[], #[], .br ⟨9, [.int 53 (some 1)]⟩⟩,
    ⟨[(6, 1)], #[], .br ⟨6, [.val 6]⟩⟩]

def staveStdIr.ir.bytes.is_alpha : Fn :=
  fn 16 "ir.bytes.is_alpha" [6] (some 2) false 25 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .total .ge, some 2, [.val 0, .int 65 (some 6)], [some 6, some 6], none⟩], .cbr (.val 1) ⟨3, []⟩ ⟨4, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .int 97 (some 6)], [some 6, some 6], none⟩], .cbr (.val 2) ⟨5, []⟩ ⟨6, [.int 0 (some 2)]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .le, some 2, [.val 0, .int 90 (some 6)], [some 6, some 6], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .cbr (.val 5) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 6, .total .le, some 2, [.val 0, .int 122 (some 6)], [some 6, some 6], none⟩], .br ⟨6, [.val 6]⟩⟩,
    ⟨[(7, 2)], #[], .br ⟨2, [.val 7]⟩⟩]

def staveStdIr.ir.bytes.is_digit : Fn :=
  fn 17 "ir.bytes.is_digit" [6] (some 2) false 26 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .total .ge, some 2, [.val 0, .int 48 (some 6)], [some 6, some 6], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .le, some 2, [.val 0, .int 57 (some 6)], [some 6, some 6], none⟩], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩]

def staveStdIr.ir.bytes.is_lower_hex : Fn :=
  fn 18 "ir.bytes.is_lower_hex" [6] (some 2) false 27 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .call 17, some 2, [.val 0], [some 6], some 28⟩], .cbr (.val 1) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .ge, some 2, [.val 0, .int 97 (some 6)], [some 6, some 6], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, [.int 0 (some 2)]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .le, some 2, [.val 0, .int 102 (some 6)], [some 6, some 6], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .br ⟨2, [.val 5]⟩⟩]

def staveStdIr.ir.bytes.is_ws_byte : Fn :=
  fn 19 "ir.bytes.is_ws_byte" [6] (some 2) false 29 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .total .eq, some 2, [.val 0, .int 32 (some 6)], [some 6, some 6], none⟩], .cbr (.val 1) ⟨4, [.int 1 (some 2)]⟩ ⟨3, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 13 (some 6)], [some 6, some 6], none⟩], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 0, .int 9 (some 6)], [some 6, some 6], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .cbr (.val 5) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩]

def staveStdIr.ir.bytes.is_word_byte : Fn :=
  fn 20 "ir.bytes.is_word_byte" [6] (some 2) false 30 #[
    ⟨[(0, 6)], #[
      ⟨some 1, .call 16, some 2, [.val 0], [some 6], some 31⟩], .cbr (.val 1) ⟨6, [.int 1 (some 2)]⟩ ⟨5, []⟩⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 46 (some 6)], [some 6, some 6], none⟩], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 2)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 2, [.val 0, .int 95 (some 6)], [some 6, some 6], none⟩], .br ⟨4, [.val 4]⟩⟩,
    ⟨[(5, 2)], #[], .cbr (.val 5) ⟨2, [.int 1 (some 2)]⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 6, .call 17, some 2, [.val 0], [some 6], some 32⟩], .br ⟨6, [.val 6]⟩⟩,
    ⟨[(7, 2)], #[], .cbr (.val 7) ⟨4, [.int 1 (some 2)]⟩ ⟨3, []⟩⟩]

def staveStdIr.int_width : Fn :=
  fn 21 "ir.wcheck.int_width" [1] (some 1) false 33 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .eq, some 2, [.val 0, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 8 (some 1)))⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 2, [.val 0, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 16 (some 1)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 2, [.val 0, .int 2 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 32 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 64 (some 1)))⟩]

def staveStdIr : Module := ⟨staveStdIr.tables, .checked, #[
    some staveStdIr.std.math.abs_diff_i32,
    some staveStdIr.std.math.abs_diff_i64,
    some staveStdIr.std.math.abs_diff_u32,
    some staveStdIr.std.math.abs_diff_u64,
    some staveStdIr.std.math.abs_diff_usize,
    some staveStdIr.std.mem.align_to,
    some staveStdIr.std.string.is_ascii_digit,
    some staveStdIr.std.string.is_ascii_alpha,
    some staveStdIr.std.string.is_ascii_whitespace,
    some staveStdIr.std.string.is_ascii_hexdigit,
    some staveStdIr.std.string.is_ascii_alphanumeric,
    some staveStdIr.ir.vtypes.is_char,
    some staveStdIr.ir.vtypes.valid_lanes,
    some staveStdIr.ir.vtypes.to_bits_width,
    some staveStdIr.ir.vtypes.cast_kind,
    some staveStdIr.ir.vtypes.digits,
    some staveStdIr.ir.bytes.is_alpha,
    some staveStdIr.ir.bytes.is_digit,
    some staveStdIr.ir.bytes.is_lower_hex,
    some staveStdIr.ir.bytes.is_ws_byte,
    some staveStdIr.ir.bytes.is_word_byte,
    some staveStdIr.int_width]⟩

abbrev staveStdIr.at.std.math.abs_diff_i32 : FnId := 0
abbrev staveStdIr.at.std.math.abs_diff_i64 : FnId := 1
abbrev staveStdIr.at.std.math.abs_diff_u32 : FnId := 2
abbrev staveStdIr.at.std.math.abs_diff_u64 : FnId := 3
abbrev staveStdIr.at.std.math.abs_diff_usize : FnId := 4
abbrev staveStdIr.at.std.mem.align_to : FnId := 5
abbrev staveStdIr.at.std.string.is_ascii_digit : FnId := 6
abbrev staveStdIr.at.std.string.is_ascii_alpha : FnId := 7
abbrev staveStdIr.at.std.string.is_ascii_whitespace : FnId := 8
abbrev staveStdIr.at.std.string.is_ascii_hexdigit : FnId := 9
abbrev staveStdIr.at.std.string.is_ascii_alphanumeric : FnId := 10
abbrev staveStdIr.at.ir.vtypes.is_char : FnId := 11
abbrev staveStdIr.at.ir.vtypes.valid_lanes : FnId := 12
abbrev staveStdIr.at.ir.vtypes.to_bits_width : FnId := 13
abbrev staveStdIr.at.ir.vtypes.cast_kind : FnId := 14
abbrev staveStdIr.at.ir.vtypes.digits : FnId := 15
abbrev staveStdIr.at.ir.bytes.is_alpha : FnId := 16
abbrev staveStdIr.at.ir.bytes.is_digit : FnId := 17
abbrev staveStdIr.at.ir.bytes.is_lower_hex : FnId := 18
abbrev staveStdIr.at.ir.bytes.is_ws_byte : FnId := 19
abbrev staveStdIr.at.ir.bytes.is_word_byte : FnId := 20
abbrev staveStdIr.at.int_width : FnId := 21

end Ir.Code
