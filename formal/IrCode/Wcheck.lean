import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def wcheck.types : Types where
  keys := #[
    .int false .w64,
    .adt 0 [],
    .int false .size,
    .bool,
    .int true .w64,
    .int false .w8,
    .adt 1 [.ty 1, .ty 5],
    .int false .w32,
    .tuple [0, 0],
    .tuple [1, 1],
    .adt 2 [],
    .adt 3 [],
    .adt 4 [],
    .adt 1 [.ty 12, .ty 5],
    .adt 5 [],
    .ref true 14,
    .ref true 2,
    .array 10 4,
    .array 1 4,
    .ref true 17,
    .ref true 10,
    .ref true 18,
    .ref true 1,
    .adt 6 [],
    .ref false 23,
    .str,
    .ref false 25,
    .ref false 14,
    .ref false 2,
    .ref false 17,
    .ref false 10,
    .ref false 18,
    .ref false 1,
    .ref false 0,
    .adt 7 [],
    .ref false 34,
    .adt 8 [],
    .ref false 36,
    .adt 9 [.ty 0],
    .adt 10 [.ty 0],
    .adt 9 [.ty 2],
    .adt 10 [.ty 2],
    .adt 9 [.ty 7],
    .adt 10 [.ty 7],
    .array 7 32,
    .adt 9 [.ty 44],
    .adt 10 [.ty 44],
    .array 2 23,
    .adt 9 [.ty 47],
    .adt 10 [.ty 47],
    .adt 11 [],
    .array 5 23,
    .adt 9 [.ty 51],
    .adt 10 [.ty 51],
    .adt 9 [.ty 5],
    .adt 10 [.ty 5],
    .ref false 46,
    .array 43 32,
    .ref false 57,
    .ref false 43,
    .ptr false 34,
    .ref false 39,
    .ptr false 46,
    .ptr false 57,
    .ref false 42,
    .ptr true 7,
    .ref false 38,
    .ptr true 0,
    .ptr false 42,
    .ptr false 38]
  shapes := #[
    none,
    some (.struct [0, 0]),
    none,
    none,
    none,
    none,
    some (.enum [[1], [5]]),
    none,
    none,
    none,
    some (.struct [5, 7, 7]),
    some (.struct [10, 1]),
    some (.struct [10, 10, 1]),
    some (.enum [[12], [5]]),
    some (.struct [2, 17, 17, 18]),
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    some (.struct [41, 39, 43, 43, 36, 46, 41, 41, 43, 43, 50, 53, 55, 0]),
    none,
    some (.struct [39]),
    none,
    some (.struct [0]),
    some (.struct [38]),
    some (.struct [2]),
    some (.struct [40]),
    some (.struct [7]),
    some (.struct [42]),
    none,
    some (.struct [44]),
    some (.struct [45]),
    none,
    some (.struct [47]),
    some (.struct [48]),
    some (.struct [49]),
    none,
    some (.struct [51]),
    some (.struct [52]),
    some (.struct [5]),
    some (.struct [54]),
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨16, 8, [[0, 8]]⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩,
    ⟨24, 8, [[8], [4]]⟩,
    ⟨4, 4, []⟩,
    ⟨16, 8, [[0, 8]]⟩,
    ⟨32, 8, [[0, 16]]⟩,
    ⟨12, 4, [[0, 4, 8]]⟩,
    ⟨32, 8, [[0, 16]]⟩,
    ⟨40, 8, [[0, 12, 24]]⟩,
    ⟨48, 8, [[8], [4]]⟩,
    ⟨168, 8, [[0, 8, 56, 104]]⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨48, 4, []⟩,
    ⟨64, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨408, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨0, 0, []⟩,
    ⟨16, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨400, 8, [[0, 8, 16, 20, 24, 32, 160, 168, 176, 180, 184, 368, 391, 392]]⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, [[0]]⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, [[0]]⟩,
    ⟨8, 8, [[0]]⟩,
    ⟨8, 8, [[0]]⟩,
    ⟨8, 8, [[0]]⟩,
    ⟨4, 4, [[0]]⟩,
    ⟨4, 4, [[0]]⟩,
    ⟨128, 4, []⟩,
    ⟨128, 4, [[0]]⟩,
    ⟨128, 4, [[0]]⟩,
    ⟨184, 8, []⟩,
    ⟨184, 8, [[0]]⟩,
    ⟨184, 8, [[0]]⟩,
    ⟨184, 8, [[0]]⟩,
    ⟨23, 1, []⟩,
    ⟨23, 1, [[0]]⟩,
    ⟨23, 1, [[0]]⟩,
    ⟨1, 1, [[0]]⟩,
    ⟨1, 1, [[0]]⟩,
    ⟨8, 8, []⟩,
    ⟨128, 4, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩]

def wcheck.tables : Tables where
  target := "x86_64-linux-v2"
  release := true
  types := wcheck.types
  decls := [
    (0, false, "ir.wcheck.W128"),
    (1, true, "std.core.Result"),
    (2, false, "ir.wcheck.Node"),
    (3, false, "ir.wcheck.ValOff"),
    (4, false, "ir.wcheck.Goal"),
    (5, false, "ir.wcheck.Stated"),
    (6, false, "ir.wcheck.Cx"),
    (7, false, "runtime.block.Block"),
    (8, false, "runtime.block.Trail"),
    (9, false, "std.cell.UnsafeCell"),
    (10, false, "std.cell.Cell"),
    (11, false, "runtime_own.blocks.Bins")]
  strs := #[
    ascii "the dominance table does not fit the function",
    ascii "not a reachable check.bounds or contract check",
    ascii "an operand is not an int of the op's type",
    ascii "the check's condition has no such goal",
    ascii "the source is not what the edge names",
    ascii "the source does not state this inequality",
    ascii "the source does not dominate the check",
    ascii "the edges do not add up to the goal's two sides",
    ascii "the weights do not prove the goal",
    ascii "the weights overflow",
    ascii "the summary does not fit the function",
    ascii "not a call of a function with an unchecked entry",
    ascii "not one witness per function",
    ascii "a branch targets the entry block",
    ascii "invalid witness"]
  sites := #[
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_add_raw",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_neg_raw",
    site "ir/src/wcheck.stv" 0 40 "ir.wcheck.w_neg_raw",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_sub_raw",
    site "ir/src/wcheck.stv" 0 62 "ir.wcheck.w_sub_raw",
    site "ir/src/wcheck.stv" 0 49 "ir.wcheck.w_sub_raw",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_neg_bit",
    site "ir/src/wcheck.stv" 0 46 "ir.wcheck.w_neg_bit",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_lt",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 1 25 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 1 46 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 2 16 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 2 32 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 2 97 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 2 56 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 2 72 "ir.wcheck.w_add_sub",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_mul_u32",
    site "ir/src/wcheck.stv" 2 15 "ir.wcheck.w_mul_u32",
    site "ir/src/wcheck.stv" 3 26 "ir.wcheck.w_mul_u32",
    site "ir/src/wcheck.stv" 7 113 "ir.wcheck.w_mul_u32",
    site "ir/src/wcheck.stv" 9 34 "ir.wcheck.w_mul_u32",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.int_width",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 2 28 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 2 18 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 3 13 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 3 67 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 1 87 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 1 105 "ir.wcheck.int_range",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.w_fits",
    site "ir/src/wcheck.stv" 1 20 "ir.wcheck.w_fits",
    site "ir/src/wcheck.stv" 2 13 "ir.wcheck.w_fits",
    site "ir/src/wcheck.stv" 2 29 "ir.wcheck.w_fits",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.le_goal",
    site "ir/src/wcheck.stv" 0 121 "ir.wcheck.le_goal",
    site "ir/src/wcheck.stv" 0 166 "ir.wcheck.le_goal",
    site "ir/src/wcheck.stv" 0 111 "ir.wcheck.le_goal",
    site "ir/src/wcheck.stv" 0 200 "ir.wcheck.le_goal",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.node_eq",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.node_len",
    site "ir/src/wcheck.stv" 0 4 "ir.wcheck.node_val",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.Stated.push",
    site "ir/src/wcheck.stv" 3 15 "ir.wcheck.Stated.push",
    site "ir/src/wcheck.stv" 6 20 "ir.wcheck.Stated.push",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.Cx.push_eq_k",
    site "ir/src/wcheck.stv" 1 30 "ir.wcheck.Cx.push_eq_k",
    site "ir/src/wcheck.stv" 1 53 "ir.wcheck.Cx.push_eq_k",
    site "ir/src/wcheck.stv" 2 16 "ir.wcheck.Cx.push_eq_k",
    site "ir/src/wcheck.stv" 3 29 "ir.wcheck.Cx.push_eq_k",
    site "ir/src/wcheck.stv" 3 16 "ir.wcheck.Cx.push_eq_k",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.Cx.push_pair_eq",
    site "ir/src/wcheck.stv" 0 74 "ir.wcheck.Cx.push_pair_eq",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.reject_text",
    site "ir/src/wcheck.stv" 0 8 "ir.wcheck.Stated.has",
    site "ir/src/wcheck.stv" 1 47 "ir.wcheck.Stated.has",
    site "ir/src/wcheck.stv" 1 33 "ir.wcheck.Stated.has",
    site "ir/src/wcheck.stv" 1 58 "ir.wcheck.Stated.has",
    site "runtime/errtrace.stv" 0 8 "runtime.errtrace.restart",
    site "runtime/errtrace.stv" 1 11 "runtime.errtrace.restart",
    site "runtime/errtrace.stv" 1 22 "runtime.errtrace.restart",
    site "runtime/errtrace.stv" 0 8 "runtime.errtrace.push",
    site "runtime/errtrace.stv" 1 19 "runtime.errtrace.push",
    site "runtime/errtrace.stv" 2 21 "runtime.errtrace.push",
    site "runtime/errtrace.stv" 3 12 "runtime.errtrace.push",
    site "runtime/errtrace.stv" 3 46 "runtime.errtrace.push",
    site "runtime/errtrace.stv" 4 29 "runtime.errtrace.push",
    site "runtime/errtrace.stv" 4 13 "runtime.errtrace.push",
    site "runtime/block.stv" 0 8 "runtime.block.me",
    site "runtime/block.stv" 0 12 "runtime.block.Trail.renew",
    site "runtime/block.stv" 1 16 "runtime.block.Trail.renew",
    site "runtime/block.stv" 0 12 "runtime.block.Trail.vias",
    site "runtime/block.stv" 1 24 "runtime.block.Trail.vias",
    site "runtime/block.stv" 1 30 "runtime.block.Trail.vias",
    site "std/cell.stv" 0 12 "std.cell.Cell.cells",
    site "std/cell.stv" 0 12 "std.cell.Cell.set",
    site "std/cell.stv" 1 24 "std.cell.Cell.set",
    site "runtime/block.stv" 0 12 "runtime.block.Trail.err_site",
    site "runtime/block.stv" 1 23 "runtime.block.Trail.err_site",
    site "runtime/block.stv" 0 12 "runtime.block.Trail.retrace",
    site "runtime/block.stv" 1 16 "runtime.block.Trail.retrace",
    site "std/cell.stv" 0 12 "std.cell.Cell.set",
    site "std/cell.stv" 1 24 "std.cell.Cell.set",
    site "std/cell.stv" 0 12 "std.cell.Cell.get",
    site "std/cell.stv" 1 110 "std.cell.Cell.get",
    site "std/cell.stv" 0 12 "std.cell.UnsafeCell.get",
    site "std/cell.stv" 0 12 "std.cell.UnsafeCell.get"]
  statics := #[]
  main := none
  init := none
  cell := none

def wcheck.w_add_raw : Fn :=
  fn 0 "ir.wcheck.w_add_raw" [1, 1] (some 1) false 0 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .get, some 0, [.val 0, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 3, .get, some 0, [.val 1, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 4, .total .addWrap, some 0, [.val 2, .val 3], [some 0, some 0], none⟩,
      ⟨some 5, .get, some 0, [.val 0, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 6, .get, some 0, [.val 1, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 7, .total .addWrap, some 0, [.val 5, .val 6], [some 0, some 0], none⟩,
      ⟨some 8, .get, some 0, [.val 0, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 9, .total .lt, some 3, [.val 4, .val 8], [some 0, some 0], none⟩], .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 1 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 0)]⟩⟩,
    ⟨[(10, 0)], #[
      ⟨some 11, .total .addWrap, some 0, [.val 7, .val 10], [some 0, some 0], none⟩,
      ⟨some 12, .make, some 1, [.val 11, .val 4], [some 0, some 0], none⟩], .ret (some (.val 12))⟩]

def wcheck.w_neg_raw : Fn :=
  fn 1 "ir.wcheck.w_neg_raw" [1] (some 1) false 1 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .get, some 0, [.val 0, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 2, .total .not, some 0, [.val 1], [some 0], none⟩,
      ⟨some 3, .get, some 0, [.val 0, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 4, .total .not, some 0, [.val 3], [some 0], none⟩,
      ⟨some 5, .make, some 1, [.val 2, .val 4], [some 0, some 0], none⟩,
      ⟨some 6, .make, some 1, [.int 0 (some 0), .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .call 0, some 1, [.val 5, .val 6], [some 1, some 1], some 2⟩], .ret (some (.val 7))⟩]

def wcheck.w_sub_raw : Fn :=
  fn 2 "ir.wcheck.w_sub_raw" [1, 1] (some 1) false 3 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .call 1, some 1, [.val 1], [some 1], some 4⟩,
      ⟨some 3, .call 0, some 1, [.val 0, .val 2], [some 1, some 1], some 5⟩], .ret (some (.val 3))⟩]

def wcheck.w_neg_bit : Fn :=
  fn 3 "ir.wcheck.w_neg_bit" [1] (some 3) false 6 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .get, some 0, [.val 0, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 2, .arith .shr, some 0, [.val 1, .int 63 (some 0)], [some 0, some 0], some 7⟩,
      ⟨some 3, .total .eq, some 3, [.val 2, .int 1 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.w_lt : Fn :=
  fn 4 "ir.wcheck.w_lt" [1, 1] (some 3) false 8 #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .get, some 0, [.val 0, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 3, .get, some 0, [.val 1, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 4, .total .ne, some 3, [.val 2, .val 3], [some 0, some 0], none⟩], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 5, .get, some 0, [.val 0, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 6, .cast .wrap, some 4, [.val 5], [some 0], none⟩,
      ⟨some 7, .get, some 0, [.val 1, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 8, .cast .wrap, some 4, [.val 7], [some 0], none⟩,
      ⟨some 9, .total .lt, some 3, [.val 6, .val 8], [some 4, some 4], none⟩], .br ⟨3, [.val 9]⟩⟩,
    ⟨[], #[
      ⟨some 10, .get, some 0, [.val 0, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 11, .get, some 0, [.val 1, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 12, .total .lt, some 3, [.val 10, .val 11], [some 0, some 0], none⟩], .br ⟨3, [.val 12]⟩⟩,
    ⟨[(13, 3)], #[], .ret (some (.val 13))⟩]

def wcheck.w_add_sub : Fn :=
  fn 5 "ir.wcheck.w_add_sub" [1, 1, 3, 5] (some 6) false 9 #[
    ⟨[(0, 1), (1, 1), (2, 3), (3, 5)], #[], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 4, .call 2, some 1, [.val 0, .val 1], [some 1, some 1], some 10⟩], .br ⟨3, [.val 4]⟩⟩,
    ⟨[], #[
      ⟨some 5, .call 0, some 1, [.val 0, .val 1], [some 1, some 1], some 11⟩], .br ⟨3, [.val 5]⟩⟩,
    ⟨[(6, 1)], #[
      ⟨some 7, .call 3, some 3, [.val 0], [some 1], some 12⟩,
      ⟨some 8, .call 3, some 3, [.val 1], [some 1], some 13⟩,
      ⟨some 9, .total .ne, some 3, [.val 7, .val 8], [some 3, some 3], none⟩,
      ⟨some 10, .total .eq, some 3, [.val 9, .val 2], [some 3, some 3], none⟩], .cbr (.val 10) ⟨7, []⟩ ⟨8, [.int 0 (some 3)]⟩⟩,
    ⟨[], #[
      ⟨some 11, .enumMake 1, some 6, [.val 3], [some 5], none⟩,
      ⟨none, .call 19, none, [.int 14 (some 7)], [some 7], none⟩], .br ⟨6, [.val 11]⟩⟩,
    ⟨[], #[
      ⟨some 12, .enumMake 0, some 6, [.val 6], [some 1], none⟩], .br ⟨6, [.val 12]⟩⟩,
    ⟨[(13, 6)], #[], .ret (some (.val 13))⟩,
    ⟨[], #[
      ⟨some 14, .call 3, some 3, [.val 6], [some 1], some 15⟩,
      ⟨some 15, .call 3, some 3, [.val 0], [some 1], some 16⟩,
      ⟨some 16, .total .ne, some 3, [.val 14, .val 15], [some 3, some 3], none⟩], .br ⟨8, [.val 16]⟩⟩,
    ⟨[(17, 3)], #[], .cbr (.val 17) ⟨4, []⟩ ⟨5, []⟩⟩]

def wcheck.w_mul_u32 : Fn :=
  fn 6 "ir.wcheck.w_mul_u32" [1, 7, 5] (some 6) false 17 #[
    ⟨[(0, 1), (1, 7), (2, 5)], #[
      ⟨some 3, .total .eq, some 3, [.val 1, .int 0 (some 7)], [some 7, some 7], none⟩], .cbr (.val 3) ⟨4, [.int 1 (some 3)]⟩ ⟨3, []⟩⟩,
    ⟨[], #[
      ⟨some 4, .make, some 1, [.int 0 (some 0), .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .enumMake 0, some 6, [.val 4], [some 1], none⟩], .ret (some (.val 5))⟩,
    ⟨[], #[
      ⟨some 6, .call 3, some 3, [.val 0], [some 1], some 18⟩], .cbr (.val 6) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 7, .get, some 0, [.val 0, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 8, .total .eq, some 3, [.val 7, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 8) ⟨5, []⟩ ⟨6, [.int 0 (some 3)]⟩⟩,
    ⟨[(9, 3)], #[], .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 10, .get, some 0, [.val 0, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 11, .total .eq, some 3, [.val 10, .int 0 (some 0)], [some 0, some 0], none⟩], .br ⟨6, [.val 11]⟩⟩,
    ⟨[(12, 3)], #[], .br ⟨4, [.val 12]⟩⟩,
    ⟨[], #[
      ⟨some 13, .call 1, some 1, [.val 0], [some 1], some 19⟩], .br ⟨9, [.val 13]⟩⟩,
    ⟨[], #[], .br ⟨9, [.val 0]⟩⟩,
    ⟨[(14, 1)], #[
      ⟨some 15, .get, some 0, [.val 14, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 16, .cast .exact, some 0, [.val 1], [some 7], none⟩,
      ⟨some 17, .total .mulWide, some 8, [.val 15, .val 16], [some 0, some 0], none⟩,
      ⟨some 18, .get, some 0, [.val 17, .int 0 (some 2)], [some 8, some 2], none⟩,
      ⟨some 19, .get, some 0, [.val 17, .int 1 (some 2)], [some 8, some 2], none⟩,
      ⟨some 20, .get, some 0, [.val 14, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 21, .cast .exact, some 0, [.val 1], [some 7], none⟩,
      ⟨some 22, .total .mulWide, some 8, [.val 20, .val 21], [some 0, some 0], none⟩,
      ⟨some 23, .get, some 0, [.val 22, .int 0 (some 2)], [some 8, some 2], none⟩,
      ⟨some 24, .get, some 0, [.val 22, .int 1 (some 2)], [some 8, some 2], none⟩,
      ⟨some 25, .total .addWrap, some 0, [.val 24, .val 18], [some 0, some 0], none⟩,
      ⟨some 26, .total .ne, some 3, [.val 23, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 26) ⟨15, [.int 1 (some 3)]⟩ ⟨14, []⟩⟩,
    ⟨[], #[
      ⟨some 27, .enumMake 1, some 6, [.val 2], [some 5], none⟩,
      ⟨none, .call 19, none, [.int 20 (some 7)], [some 7], none⟩], .ret (some (.val 27))⟩,
    ⟨[], #[
      ⟨some 28, .make, some 1, [.val 25, .val 19], [some 0, some 0], none⟩], .cbr (.val 6) ⟨23, []⟩ ⟨24, []⟩⟩,
    ⟨[], #[], .cbr (.val 6) ⟨16, []⟩ ⟨17, []⟩⟩,
    ⟨[(29, 3)], #[], .cbr (.val 29) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[], #[
      ⟨some 30, .total .lt, some 3, [.val 25, .val 24], [some 0, some 0], none⟩], .br ⟨15, [.val 30]⟩⟩,
    ⟨[(31, 3)], #[], .cbr (.val 31) ⟨13, [.int 1 (some 3)]⟩ ⟨12, []⟩⟩,
    ⟨[], #[
      ⟨some 32, .total .lt, some 3, [.val 25, .int 9223372036854775808 (some 0)], [some 0, some 0], none⟩], .cbr (.val 32) ⟨20, [.int 1 (some 3)]⟩ ⟨19, []⟩⟩,
    ⟨[], #[
      ⟨some 33, .total .lt, some 3, [.val 25, .int 9223372036854775808 (some 0)], [some 0, some 0], none⟩], .br ⟨18, [.val 33]⟩⟩,
    ⟨[(34, 3)], #[
      ⟨some 35, .total .not, some 3, [.val 34], [some 3], none⟩], .br ⟨13, [.val 35]⟩⟩,
    ⟨[], #[
      ⟨some 36, .total .eq, some 3, [.val 25, .int 9223372036854775808 (some 0)], [some 0, some 0], none⟩], .cbr (.val 36) ⟨21, []⟩ ⟨22, [.int 0 (some 3)]⟩⟩,
    ⟨[(37, 3)], #[], .br ⟨18, [.val 37]⟩⟩,
    ⟨[], #[
      ⟨some 38, .total .eq, some 3, [.val 19, .int 0 (some 0)], [some 0, some 0], none⟩], .br ⟨22, [.val 38]⟩⟩,
    ⟨[(39, 3)], #[], .br ⟨20, [.val 39]⟩⟩,
    ⟨[], #[
      ⟨some 40, .call 1, some 1, [.val 28], [some 1], some 21⟩], .br ⟨25, [.val 40]⟩⟩,
    ⟨[], #[], .br ⟨25, [.val 28]⟩⟩,
    ⟨[(41, 1)], #[
      ⟨some 42, .enumMake 0, some 6, [.val 41], [some 1], none⟩], .ret (some (.val 42))⟩]

def wcheck.int_width : Fn :=
  fn 7 "ir.wcheck.int_width" [7] (some 7) false 22 #[
    ⟨[(0, 7)], #[
      ⟨some 1, .total .eq, some 3, [.val 0, .int 0 (some 7)], [some 7, some 7], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 8 (some 7)))⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 3, [.val 0, .int 1 (some 7)], [some 7, some 7], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 16 (some 7)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 3, [.val 0, .int 2 (some 7)], [some 7, some 7], none⟩], .cbr (.val 3) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 32 (some 7)))⟩,
    ⟨[], #[], .ret (some (.int 64 (some 7)))⟩]

def wcheck.int_range : Fn :=
  fn 8 "ir.wcheck.int_range" [3, 7] (some 9) false 23 #[
    ⟨[(0, 3), (1, 7)], #[
      ⟨some 2, .total .not, some 3, [.val 0], [some 3], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .make, some 1, [.int 0 (some 0), .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .ge, some 3, [.val 1, .int 64 (some 7)], [some 7, some 7], none⟩], .cbr (.val 4) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 5, .arith .sub, some 7, [.val 1, .int 1 (some 7)], [some 7, some 7], some 24⟩,
      ⟨some 6, .cast .exact, some 0, [.val 5], [some 7], none⟩,
      ⟨some 7, .arith .shl, some 0, [.int 1 (some 0), .val 6], [some 0, some 0], some 25⟩,
      ⟨some 8, .make, some 1, [.int 0 (some 0), .val 7], [some 0, some 0], none⟩,
      ⟨some 9, .call 1, some 1, [.val 8], [some 1], some 26⟩,
      ⟨some 10, .arith .sub, some 0, [.val 7, .int 1 (some 0)], [some 0, some 0], some 27⟩,
      ⟨some 11, .make, some 1, [.int 0 (some 0), .val 10], [some 0, some 0], none⟩,
      ⟨some 12, .make, some 9, [.val 9, .val 11], [some 1, some 1], none⟩], .ret (some (.val 12))⟩,
    ⟨[], #[], .br ⟨5, [.int 18446744073709551615 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 13, .cast .exact, some 0, [.val 1], [some 7], none⟩,
      ⟨some 14, .arith .shl, some 0, [.int 1 (some 0), .val 13], [some 0, some 0], some 28⟩,
      ⟨some 15, .arith .sub, some 0, [.val 14, .int 1 (some 0)], [some 0, some 0], some 29⟩], .br ⟨5, [.val 15]⟩⟩,
    ⟨[(16, 0)], #[
      ⟨some 17, .make, some 1, [.int 0 (some 0), .val 16], [some 0, some 0], none⟩,
      ⟨some 18, .make, some 9, [.val 3, .val 17], [some 1, some 1], none⟩], .ret (some (.val 18))⟩]

def wcheck.w_fits : Fn :=
  fn 9 "ir.wcheck.w_fits" [3, 7, 1] (some 3) false 30 #[
    ⟨[(0, 3), (1, 7), (2, 1)], #[
      ⟨some 3, .call 8, some 9, [.val 0, .val 1], [some 3, some 7], some 31⟩,
      ⟨some 4, .get, some 1, [.val 3, .int 0 (some 2)], [some 9, some 2], none⟩,
      ⟨some 5, .get, some 1, [.val 3, .int 1 (some 2)], [some 9, some 2], none⟩,
      ⟨some 6, .call 4, some 3, [.val 2, .val 4], [some 1, some 1], some 32⟩,
      ⟨some 7, .total .not, some 3, [.val 6], [some 3], none⟩], .cbr (.val 7) ⟨1, []⟩ ⟨2, [.int 0 (some 3)]⟩⟩,
    ⟨[], #[
      ⟨some 8, .call 4, some 3, [.val 5, .val 2], [some 1, some 1], some 33⟩,
      ⟨some 9, .total .not, some 3, [.val 8], [some 3], none⟩], .br ⟨2, [.val 9]⟩⟩,
    ⟨[(10, 3)], #[], .ret (some (.val 10))⟩]

def wcheck.le_goal : Fn :=
  fn 10 "ir.wcheck.le_goal" [11, 11, 1] (some 13) false 34 #[
    ⟨[(0, 11), (1, 11), (2, 1)], #[
      ⟨some 3, .get, some 10, [.val 0, .int 0 (some 2)], [some 11, some 2], none⟩,
      ⟨some 4, .get, some 10, [.val 1, .int 0 (some 2)], [some 11, some 2], none⟩,
      ⟨some 5, .get, some 1, [.val 1, .int 1 (some 2)], [some 11, some 2], none⟩,
      ⟨some 6, .get, some 1, [.val 0, .int 1 (some 2)], [some 11, some 2], none⟩,
      ⟨some 7, .call 5, some 6, [.val 5, .val 6, .int 1 (some 3), .int 2 (some 5)], [some 1, some 1, some 3, some 5], some 35⟩,
      ⟨some 8, .enumTag, some 7, [.val 7], [some 6], none⟩,
      ⟨some 9, .total .eq, some 3, [.val 8, .int 0 (some 7)], [some 7, some 7], none⟩], .cbr (.val 9) ⟨2, []⟩ ⟨1, []⟩⟩,
    ⟨[], #[
      ⟨some 10, .enumGet 1 0, some 5, [.val 7], [some 6], none⟩,
      ⟨some 11, .enumMake 1, some 13, [.val 10], [some 5], none⟩,
      ⟨none, .call 20, none, [.int 36 (some 7)], [some 7], none⟩], .ret (some (.val 11))⟩,
    ⟨[], #[
      ⟨some 12, .enumGet 0 0, some 1, [.val 7], [some 6], none⟩,
      ⟨some 13, .call 5, some 6, [.val 12, .val 2, .int 1 (some 3), .int 2 (some 5)], [some 1, some 1, some 3, some 5], some 37⟩,
      ⟨some 14, .enumTag, some 7, [.val 13], [some 6], none⟩,
      ⟨some 15, .total .eq, some 3, [.val 14, .int 0 (some 7)], [some 7, some 7], none⟩], .cbr (.val 15) ⟨4, []⟩ ⟨3, []⟩⟩,
    ⟨[], #[
      ⟨some 16, .enumGet 1 0, some 5, [.val 13], [some 6], none⟩,
      ⟨some 17, .enumMake 1, some 13, [.val 16], [some 5], none⟩,
      ⟨none, .call 20, none, [.int 38 (some 7)], [some 7], none⟩], .ret (some (.val 17))⟩,
    ⟨[], #[
      ⟨some 18, .enumGet 0 0, some 1, [.val 13], [some 6], none⟩,
      ⟨some 19, .make, some 12, [.val 3, .val 4, .val 18], [some 10, some 10, some 1], none⟩,
      ⟨some 20, .enumMake 0, some 13, [.val 19], [some 12], none⟩], .ret (some (.val 20))⟩]

def wcheck.node_eq : Fn :=
  fn 11 "ir.wcheck.node_eq" [10, 10] (some 3) false 39 #[
    ⟨[(0, 10), (1, 10)], #[
      ⟨some 2, .get, some 5, [.val 0, .int 0 (some 2)], [some 10, some 2], none⟩,
      ⟨some 3, .get, some 5, [.val 1, .int 0 (some 2)], [some 10, some 2], none⟩,
      ⟨some 4, .total .eq, some 3, [.val 2, .val 3], [some 5, some 5], none⟩], .cbr (.val 4) ⟨3, []⟩ ⟨4, [.int 0 (some 3)]⟩⟩,
    ⟨[], #[
      ⟨some 5, .get, some 7, [.val 0, .int 2 (some 2)], [some 10, some 2], none⟩,
      ⟨some 6, .get, some 7, [.val 1, .int 2 (some 2)], [some 10, some 2], none⟩,
      ⟨some 7, .total .eq, some 3, [.val 5, .val 6], [some 7, some 7], none⟩], .br ⟨2, [.val 7]⟩⟩,
    ⟨[(8, 3)], #[], .ret (some (.val 8))⟩,
    ⟨[], #[
      ⟨some 9, .get, some 7, [.val 0, .int 1 (some 2)], [some 10, some 2], none⟩,
      ⟨some 10, .get, some 7, [.val 1, .int 1 (some 2)], [some 10, some 2], none⟩,
      ⟨some 11, .total .eq, some 3, [.val 9, .val 10], [some 7, some 7], none⟩], .br ⟨4, [.val 11]⟩⟩,
    ⟨[(12, 3)], #[], .cbr (.val 12) ⟨1, []⟩ ⟨2, [.int 0 (some 3)]⟩⟩]

def wcheck.node_len : Fn :=
  fn 12 "ir.wcheck.node_len" [7] (some 10) false 40 #[
    ⟨[(0, 7)], #[
      ⟨some 1, .make, some 10, [.int 2 (some 5), .val 0, .int 0 (some 7)], [some 5, some 7, some 7], none⟩], .ret (some (.val 1))⟩]

def wcheck.node_val : Fn :=
  fn 13 "ir.wcheck.node_val" [7] (some 10) false 41 #[
    ⟨[(0, 7)], #[
      ⟨some 1, .make, some 10, [.int 1 (some 5), .val 0, .int 0 (some 7)], [some 5, some 7, some 7], none⟩], .ret (some (.val 1))⟩]

def wcheck.Stated.push : Fn :=
  fn 14 "ir.wcheck.Stated.push" [15, 10, 10, 1] none false 42 #[
    ⟨[(0, 15), (1, 10), (2, 10), (3, 1)], #[
      ⟨some 4, .addrField 0, some 16, [.val 0], [some 15], none⟩,
      ⟨some 5, .load, some 2, [.val 4], [some 16], none⟩,
      ⟨some 6, .total .ge, some 3, [.val 5, .int 4 (some 2)], [some 2, some 2], none⟩], .cbr (.val 6) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret none⟩,
    ⟨[], #[
      ⟨some 7, .addrField 0, some 16, [.val 0], [some 15], none⟩,
      ⟨some 8, .load, some 2, [.val 7], [some 16], none⟩,
      ⟨none, .checkBounds, none, [.val 8, .int 4 (some 0)], [some 2, some 0], some 43⟩,
      ⟨some 9, .addrField 1, some 19, [.val 0], [some 15], none⟩,
      ⟨some 10, .addrElem, some 20, [.val 9, .val 8], [some 19, some 2], none⟩,
      ⟨none, .store, none, [.val 10, .val 1], [some 20, some 10], none⟩,
      ⟨some 11, .addrField 2, some 19, [.val 0], [some 15], none⟩,
      ⟨some 12, .addrElem, some 20, [.val 11, .val 8], [some 19, some 2], none⟩,
      ⟨none, .store, none, [.val 12, .val 2], [some 20, some 10], none⟩,
      ⟨some 13, .addrField 3, some 21, [.val 0], [some 15], none⟩,
      ⟨some 14, .addrElem, some 22, [.val 13, .val 8], [some 21, some 2], none⟩,
      ⟨none, .store, none, [.val 14, .val 3], [some 22, some 1], none⟩,
      ⟨some 15, .arith .add, some 2, [.val 8, .int 1 (some 2)], [some 2, some 2], some 44⟩,
      ⟨some 16, .addrField 0, some 16, [.val 0], [some 15], none⟩,
      ⟨none, .store, none, [.val 16, .val 15], [some 16, some 2], none⟩], .ret none⟩]

def wcheck.Cx.push_eq_k : Fn :=
  fn 15 "ir.wcheck.Cx.push_eq_k" [24, 10, 11, 1, 3, 15] none false 45 #[
    ⟨[(0, 24), (1, 10), (2, 11), (3, 1), (4, 3), (5, 15)], #[], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 6, .get, some 1, [.val 2, .int 1 (some 2)], [some 11, some 2], none⟩,
      ⟨some 7, .call 2, some 1, [.val 6, .val 3], [some 1, some 1], some 46⟩], .br ⟨3, [.val 7]⟩⟩,
    ⟨[], #[
      ⟨some 8, .get, some 1, [.val 2, .int 1 (some 2)], [some 11, some 2], none⟩,
      ⟨some 9, .call 0, some 1, [.val 8, .val 3], [some 1, some 1], some 47⟩], .br ⟨3, [.val 9]⟩⟩,
    ⟨[(10, 1)], #[
      ⟨some 11, .get, some 10, [.val 2, .int 0 (some 2)], [some 11, some 2], none⟩,
      ⟨none, .call 14, none, [.val 5, .val 1, .val 11, .val 10], [some 15, some 10, some 10, some 1], some 48⟩,
      ⟨some 12, .get, some 10, [.val 2, .int 0 (some 2)], [some 11, some 2], none⟩,
      ⟨some 13, .call 1, some 1, [.val 10], [some 1], some 49⟩,
      ⟨none, .call 14, none, [.val 5, .val 12, .val 1, .val 13], [some 15, some 10, some 10, some 1], some 50⟩], .ret none⟩]

def wcheck.Cx.push_pair_eq : Fn :=
  fn 16 "ir.wcheck.Cx.push_pair_eq" [24, 10, 10, 15] none false 51 #[
    ⟨[(0, 24), (1, 10), (2, 10), (3, 15)], #[
      ⟨some 4, .make, some 1, [.int 0 (some 0), .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .make, some 11, [.val 2, .val 4], [some 10, some 1], none⟩,
      ⟨some 6, .make, some 1, [.int 0 (some 0), .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨none, .call 15, none, [.val 0, .val 1, .val 5, .val 6, .int 0 (some 3), .val 3], [some 24, some 10, some 11, some 1, some 3, some 15], some 52⟩], .ret none⟩]

def wcheck.reject_text : Fn :=
  fn 17 "ir.wcheck.reject_text" [5] (some 26) false 53 #[
    ⟨[(0, 5)], #[
      ⟨some 1, .total .eq, some 3, [.val 0, .int 0 (some 5)], [some 5, some 5], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.str 0))⟩,
    ⟨[], #[
      ⟨some 2, .total .eq, some 3, [.val 0, .int 1 (some 5)], [some 5, some 5], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.str 1))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 3, [.val 0, .int 2 (some 5)], [some 5, some 5], none⟩], .cbr (.val 3) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.str 2))⟩,
    ⟨[], #[
      ⟨some 4, .total .eq, some 3, [.val 0, .int 3 (some 5)], [some 5, some 5], none⟩], .cbr (.val 4) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[], .ret (some (.str 3))⟩,
    ⟨[], #[
      ⟨some 5, .total .eq, some 3, [.val 0, .int 4 (some 5)], [some 5, some 5], none⟩], .cbr (.val 5) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .ret (some (.str 4))⟩,
    ⟨[], #[
      ⟨some 6, .total .eq, some 3, [.val 0, .int 5 (some 5)], [some 5, some 5], none⟩], .cbr (.val 6) ⟨11, []⟩ ⟨12, []⟩⟩,
    ⟨[], #[], .ret (some (.str 5))⟩,
    ⟨[], #[
      ⟨some 7, .total .eq, some 3, [.val 0, .int 6 (some 5)], [some 5, some 5], none⟩], .cbr (.val 7) ⟨13, []⟩ ⟨14, []⟩⟩,
    ⟨[], #[], .ret (some (.str 6))⟩,
    ⟨[], #[
      ⟨some 8, .total .eq, some 3, [.val 0, .int 7 (some 5)], [some 5, some 5], none⟩], .cbr (.val 8) ⟨15, []⟩ ⟨16, []⟩⟩,
    ⟨[], #[], .ret (some (.str 7))⟩,
    ⟨[], #[
      ⟨some 9, .total .eq, some 3, [.val 0, .int 8 (some 5)], [some 5, some 5], none⟩], .cbr (.val 9) ⟨17, []⟩ ⟨18, []⟩⟩,
    ⟨[], #[], .ret (some (.str 8))⟩,
    ⟨[], #[
      ⟨some 10, .total .eq, some 3, [.val 0, .int 9 (some 5)], [some 5, some 5], none⟩], .cbr (.val 10) ⟨19, []⟩ ⟨20, []⟩⟩,
    ⟨[], #[], .ret (some (.str 9))⟩,
    ⟨[], #[
      ⟨some 11, .total .eq, some 3, [.val 0, .int 10 (some 5)], [some 5, some 5], none⟩], .cbr (.val 11) ⟨21, []⟩ ⟨22, []⟩⟩,
    ⟨[], #[], .ret (some (.str 10))⟩,
    ⟨[], #[
      ⟨some 12, .total .eq, some 3, [.val 0, .int 11 (some 5)], [some 5, some 5], none⟩], .cbr (.val 12) ⟨23, []⟩ ⟨24, []⟩⟩,
    ⟨[], #[], .ret (some (.str 11))⟩,
    ⟨[], #[
      ⟨some 13, .total .eq, some 3, [.val 0, .int 12 (some 5)], [some 5, some 5], none⟩], .cbr (.val 13) ⟨25, []⟩ ⟨26, []⟩⟩,
    ⟨[], #[], .ret (some (.str 12))⟩,
    ⟨[], #[
      ⟨some 14, .total .eq, some 3, [.val 0, .int 13 (some 5)], [some 5, some 5], none⟩], .cbr (.val 14) ⟨27, []⟩ ⟨28, []⟩⟩,
    ⟨[], #[], .ret (some (.str 13))⟩,
    ⟨[], #[], .ret (some (.str 14))⟩]

def wcheck.Stated.has : Fn :=
  fn 18 "ir.wcheck.Stated.has" [27, 10, 10, 1] (some 3) false 54 #[
    ⟨[(0, 27), (1, 10), (2, 10), (3, 1)], #[
      ⟨some 4, .addrField 0, some 28, [.val 0], [some 27], none⟩,
      ⟨some 5, .load, some 2, [.val 4], [some 28], none⟩], .br ⟨1, [.int 0 (some 2)]⟩⟩,
    ⟨[(6, 2)], #[
      ⟨some 7, .total .lt, some 3, [.val 6, .val 5], [some 2, some 2], none⟩], .cbr (.val 7) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], #[
      ⟨none, .checkBounds, none, [.val 6, .int 4 (some 0)], [some 2, some 0], some 55⟩,
      ⟨some 8, .addrField 1, some 29, [.val 0], [some 27], none⟩,
      ⟨some 9, .addrElem, some 30, [.val 8, .val 6], [some 29, some 2], none⟩,
      ⟨some 10, .load, some 10, [.val 9], [some 30], none⟩,
      ⟨some 11, .call 11, some 3, [.val 10, .val 1], [some 10, some 10], some 56⟩], .cbr (.val 11) ⟨10, []⟩ ⟨11, [.int 0 (some 3)]⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 3)))⟩,
    ⟨[], #[], .ret (some (.int 1 (some 3)))⟩,
    ⟨[], #[
      ⟨some 12, .total .addWrap, some 2, [.val 6, .int 1 (some 2)], [some 2, some 2], none⟩], .br ⟨1, [.val 12]⟩⟩,
    ⟨[], #[
      ⟨some 13, .addrField 3, some 31, [.val 0], [some 27], none⟩,
      ⟨some 14, .addrElem, some 32, [.val 13, .val 6], [some 31, some 2], none⟩,
      ⟨some 15, .addrField 1, some 33, [.val 14], [some 32], none⟩,
      ⟨some 16, .load, some 0, [.val 15], [some 33], none⟩,
      ⟨some 17, .get, some 0, [.val 3, .int 1 (some 2)], [some 1, some 2], none⟩,
      ⟨some 18, .total .eq, some 3, [.val 16, .val 17], [some 0, some 0], none⟩], .br ⟨7, [.val 18]⟩⟩,
    ⟨[(19, 3)], #[], .cbr (.val 19) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[
      ⟨some 20, .addrField 3, some 31, [.val 0], [some 27], none⟩,
      ⟨some 21, .addrElem, some 32, [.val 20, .val 6], [some 31, some 2], none⟩,
      ⟨some 22, .addrField 0, some 33, [.val 21], [some 32], none⟩,
      ⟨some 23, .load, some 0, [.val 22], [some 33], none⟩,
      ⟨some 24, .get, some 0, [.val 3, .int 0 (some 2)], [some 1, some 2], none⟩,
      ⟨some 25, .total .eq, some 3, [.val 23, .val 24], [some 0, some 0], none⟩], .br ⟨9, [.val 25]⟩⟩,
    ⟨[(26, 3)], #[], .cbr (.val 26) ⟨6, []⟩ ⟨7, [.int 0 (some 3)]⟩⟩,
    ⟨[], #[
      ⟨some 27, .addrField 2, some 29, [.val 0], [some 27], none⟩,
      ⟨some 28, .addrElem, some 30, [.val 27, .val 6], [some 29, some 2], none⟩,
      ⟨some 29, .load, some 10, [.val 28], [some 30], none⟩,
      ⟨some 30, .call 11, some 3, [.val 29, .val 2], [some 10, some 10], some 57⟩], .br ⟨11, [.val 30]⟩⟩,
    ⟨[(31, 3)], #[], .cbr (.val 31) ⟨8, []⟩ ⟨9, [.int 0 (some 3)]⟩⟩]

def wcheck.runtime.errtrace.restart : Fn :=
  fn 19 "runtime.errtrace.restart" [7] none true 58 #[
    ⟨[(0, 7)], #[
      ⟨some 1, .call 21, some 35, [], [], some 59⟩,
      ⟨some 2, .addrField 4, some 37, [.val 1], [some 35], none⟩,
      ⟨none, .call 22, none, [.val 2, .val 0], [some 37, some 7], some 60⟩], .ret none⟩]

def wcheck.runtime.errtrace.push : Fn :=
  fn 20 "runtime.errtrace.push" [7] none true 61 #[
    ⟨[(0, 7)], #[
      ⟨some 1, .call 21, some 35, [], [], some 62⟩,
      ⟨some 2, .addrField 4, some 37, [.val 1], [some 35], none⟩,
      ⟨some 3, .call 23, some 7, [.val 2], [some 37], some 63⟩,
      ⟨some 4, .addrField 5, some 56, [.val 1], [some 35], none⟩,
      ⟨some 5, .call 24, some 58, [.val 4], [some 56], some 64⟩,
      ⟨some 6, .cast .exact, some 2, [.val 3], [some 7], none⟩,
      ⟨some 7, .total .and, some 2, [.val 6, .int 31 (some 2)], [some 2, some 2], none⟩,
      ⟨some 8, .addrElem, some 59, [.val 5, .val 7], [some 58, some 2], none⟩,
      ⟨none, .call 25, none, [.val 8, .val 0], [some 59, some 7], some 65⟩,
      ⟨some 9, .addrField 4, some 37, [.val 1], [some 35], none⟩,
      ⟨some 10, .addrField 4, some 37, [.val 1], [some 35], none⟩,
      ⟨some 11, .call 26, some 7, [.val 10], [some 37], some 66⟩,
      ⟨some 12, .total .addWrap, some 7, [.val 3, .int 1 (some 7)], [some 7, some 7], none⟩,
      ⟨none, .call 27, none, [.val 9, .val 11, .val 12], [some 37, some 7, some 7], some 67⟩], .ret none⟩]

def wcheck.runtime.block.me : Fn :=
  fn 21 "runtime.block.me" [] (some 35) false 68 #[
    ⟨[], #[
      ⟨some 0, .threadBlock, some 2, [], [], none⟩,
      ⟨some 1, .cast .exact, some 60, [.val 0], [some 2], none⟩,
      ⟨some 2, .cast .exact, some 35, [.val 1], [some 60], none⟩], .ret (some (.val 2))⟩]

def wcheck.runtime.block.Trail.renew : Fn :=
  fn 22 "runtime.block.Trail.renew" [37, 7] none false 69 #[
    ⟨[(0, 37), (1, 7)], #[
      ⟨some 2, .addrField 0, some 61, [.val 0], [some 37], none⟩,
      ⟨some 3, .cast .exact, some 0, [.val 1], [some 7], none⟩,
      ⟨none, .call 28, none, [.val 2, .val 3], [some 61, some 0], some 70⟩], .ret none⟩]

def wcheck.runtime.block.Trail.vias : Fn :=
  fn 23 "runtime.block.Trail.vias" [37] (some 7) false 71 #[
    ⟨[(0, 37)], #[
      ⟨some 1, .addrField 0, some 61, [.val 0], [some 37], none⟩,
      ⟨some 2, .call 29, some 0, [.val 1], [some 61], some 72⟩,
      ⟨some 3, .arith .shr, some 0, [.val 2, .int 32 (some 0)], [some 0, some 0], some 73⟩,
      ⟨some 4, .cast .wrap, some 7, [.val 3], [some 0], none⟩], .ret (some (.val 4))⟩]

def wcheck.std.cell.Cell.cells_u32_32 : Fn :=
  made 24 "std.cell.Cell.cells" [.ty 7, .num 32] [56] (some 58) false 74 #[
    ⟨[(0, 56)], #[
      ⟨some 1, .cast .exact, some 62, [.val 0], [some 56], none⟩,
      ⟨some 2, .cast .exact, some 63, [.val 1], [some 62], none⟩,
      ⟨some 3, .cast .exact, some 58, [.val 2], [some 63], none⟩], .ret (some (.val 3))⟩]

def wcheck.std.cell.Cell.set_u32 : Fn :=
  made 25 "std.cell.Cell.set" [.ty 7] [59, 7] none false 75 #[
    ⟨[(0, 59), (1, 7)], #[
      ⟨some 2, .addrField 0, some 64, [.val 0], [some 59], none⟩,
      ⟨some 3, .call 30, some 65, [.val 2], [some 64], some 76⟩,
      ⟨none, .store, none, [.val 3, .val 1], [some 65, some 7], none⟩], .ret none⟩]

def wcheck.runtime.block.Trail.err_site : Fn :=
  fn 26 "runtime.block.Trail.err_site" [37] (some 7) false 77 #[
    ⟨[(0, 37)], #[
      ⟨some 1, .addrField 0, some 61, [.val 0], [some 37], none⟩,
      ⟨some 2, .call 29, some 0, [.val 1], [some 61], some 78⟩,
      ⟨some 3, .cast .wrap, some 7, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]

def wcheck.runtime.block.Trail.retrace : Fn :=
  fn 27 "runtime.block.Trail.retrace" [37, 7, 7] none false 79 #[
    ⟨[(0, 37), (1, 7), (2, 7)], #[
      ⟨some 3, .addrField 0, some 61, [.val 0], [some 37], none⟩,
      ⟨some 4, .cast .exact, some 0, [.val 1], [some 7], none⟩,
      ⟨some 5, .cast .exact, some 0, [.val 2], [some 7], none⟩,
      ⟨some 6, .total .shlWrap, some 0, [.val 5, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .total .or, some 0, [.val 4, .val 6], [some 0, some 0], none⟩,
      ⟨none, .call 28, none, [.val 3, .val 7], [some 61, some 0], some 80⟩], .ret none⟩]

def wcheck.std.cell.Cell.set_u64 : Fn :=
  made 28 "std.cell.Cell.set" [.ty 0] [61, 0] none false 81 #[
    ⟨[(0, 61), (1, 0)], #[
      ⟨some 2, .addrField 0, some 66, [.val 0], [some 61], none⟩,
      ⟨some 3, .call 31, some 67, [.val 2], [some 66], some 82⟩,
      ⟨none, .store, none, [.val 3, .val 1], [some 67, some 0], none⟩], .ret none⟩]

def wcheck.std.cell.Cell.get_u64 : Fn :=
  made 29 "std.cell.Cell.get" [.ty 0] [61] (some 0) false 83 #[
    ⟨[(0, 61)], #[
      ⟨some 1, .addrField 0, some 66, [.val 0], [some 61], none⟩,
      ⟨some 2, .call 31, some 67, [.val 1], [some 66], some 84⟩,
      ⟨some 3, .load, some 0, [.val 2], [some 67], none⟩], .ret (some (.val 3))⟩]

def wcheck.std.cell.UnsafeCell.get_u32 : Fn :=
  made 30 "std.cell.UnsafeCell.get" [.ty 7] [64] (some 65) false 85 #[
    ⟨[(0, 64)], #[
      ⟨some 1, .cast .exact, some 68, [.val 0], [some 64], none⟩,
      ⟨some 2, .cast .exact, some 65, [.val 1], [some 68], none⟩], .ret (some (.val 2))⟩]

def wcheck.std.cell.UnsafeCell.get_u64 : Fn :=
  made 31 "std.cell.UnsafeCell.get" [.ty 0] [66] (some 67) false 86 #[
    ⟨[(0, 66)], #[
      ⟨some 1, .cast .exact, some 69, [.val 0], [some 66], none⟩,
      ⟨some 2, .cast .exact, some 67, [.val 1], [some 69], none⟩], .ret (some (.val 2))⟩]

def wcheck : Module := ⟨wcheck.tables, .checked, #[
    some wcheck.w_add_raw,
    some wcheck.w_neg_raw,
    some wcheck.w_sub_raw,
    some wcheck.w_neg_bit,
    some wcheck.w_lt,
    some wcheck.w_add_sub,
    some wcheck.w_mul_u32,
    some wcheck.int_width,
    some wcheck.int_range,
    some wcheck.w_fits,
    some wcheck.le_goal,
    some wcheck.node_eq,
    some wcheck.node_len,
    some wcheck.node_val,
    some wcheck.Stated.push,
    some wcheck.Cx.push_eq_k,
    some wcheck.Cx.push_pair_eq,
    some wcheck.reject_text,
    some wcheck.Stated.has,
    some wcheck.runtime.errtrace.restart,
    some wcheck.runtime.errtrace.push,
    some wcheck.runtime.block.me,
    some wcheck.runtime.block.Trail.renew,
    some wcheck.runtime.block.Trail.vias,
    some wcheck.std.cell.Cell.cells_u32_32,
    some wcheck.std.cell.Cell.set_u32,
    some wcheck.runtime.block.Trail.err_site,
    some wcheck.runtime.block.Trail.retrace,
    some wcheck.std.cell.Cell.set_u64,
    some wcheck.std.cell.Cell.get_u64,
    some wcheck.std.cell.UnsafeCell.get_u32,
    some wcheck.std.cell.UnsafeCell.get_u64]⟩

abbrev wcheck.at.w_add_raw : FnId := 0
abbrev wcheck.at.w_neg_raw : FnId := 1
abbrev wcheck.at.w_sub_raw : FnId := 2
abbrev wcheck.at.w_neg_bit : FnId := 3
abbrev wcheck.at.w_lt : FnId := 4
abbrev wcheck.at.w_add_sub : FnId := 5
abbrev wcheck.at.w_mul_u32 : FnId := 6
abbrev wcheck.at.int_width : FnId := 7
abbrev wcheck.at.int_range : FnId := 8
abbrev wcheck.at.w_fits : FnId := 9
abbrev wcheck.at.le_goal : FnId := 10
abbrev wcheck.at.node_eq : FnId := 11
abbrev wcheck.at.node_len : FnId := 12
abbrev wcheck.at.node_val : FnId := 13
abbrev wcheck.at.Stated.push : FnId := 14
abbrev wcheck.at.Cx.push_eq_k : FnId := 15
abbrev wcheck.at.Cx.push_pair_eq : FnId := 16
abbrev wcheck.at.reject_text : FnId := 17
abbrev wcheck.at.Stated.has : FnId := 18
abbrev wcheck.at.runtime.errtrace.restart : FnId := 19
abbrev wcheck.at.runtime.errtrace.push : FnId := 20
abbrev wcheck.at.runtime.block.me : FnId := 21
abbrev wcheck.at.runtime.block.Trail.renew : FnId := 22
abbrev wcheck.at.runtime.block.Trail.vias : FnId := 23
abbrev wcheck.at.std.cell.Cell.cells_u32_32 : FnId := 24
abbrev wcheck.at.std.cell.Cell.set_u32 : FnId := 25
abbrev wcheck.at.runtime.block.Trail.err_site : FnId := 26
abbrev wcheck.at.runtime.block.Trail.retrace : FnId := 27
abbrev wcheck.at.std.cell.Cell.set_u64 : FnId := 28
abbrev wcheck.at.std.cell.Cell.get_u64 : FnId := 29
abbrev wcheck.at.std.cell.UnsafeCell.get_u32 : FnId := 30
abbrev wcheck.at.std.cell.UnsafeCell.get_u64 : FnId := 31

end Ir.Code
