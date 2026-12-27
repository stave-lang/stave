import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def straight.types : Types where
  keys := #[
    .int false .w64,
    .int false .w32,
    .bool,
    .tuple [0, 0],
    .int false .size]
  shapes := #[
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨16, 8, [[0, 8]]⟩,
    ⟨8, 8, []⟩]

def straight.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := straight.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "src/ops.stv" 0 8 "ops.f_6_14",
    site "src/ops.stv" 4 69 "ops.f_6_14",
    site "src/ops.stv" 0 8 "ops.f_58_27",
    site "src/ops.stv" 0 8 "ops.f_45_14",
    site "src/ops.stv" 23 55 "ops.f_45_14"]
  statics := #[]
  main := none
  init := none
  cell := none

def straight.ops.f_6_14 : Fn :=
  fn 0 "ops.f_6_14" [0] (some 1) false 0 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .addWrap, some 0, [.val 0, .int 8837336736755597647 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .xor, some 0, [.val 1, .int 16142 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .or, some 0, [.val 2, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .eq, some 2, [.val 3, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .eq, some 2, [.val 3, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .select, some 0, [.val 5, .int 1 (some 0), .val 3], [some 2, some 0, some 0], none⟩,
      ⟨some 7, .arith .div, some 0, [.int 16547014847212383452 (some 0), .val 6], [some 0, some 0], some 1⟩,
      ⟨some 8, .select, some 0, [.val 4, .int 0 (some 0), .val 7], [some 2, some 0, some 0], none⟩,
      ⟨some 9, .total .mulWrap, some 0, [.val 8, .val 3], [some 0, some 0], none⟩,
      ⟨some 10, .total .subWrap, some 0, [.int 16547014847212383452 (some 0), .val 9], [some 0, some 0], none⟩,
      ⟨some 11, .total .xor, some 0, [.val 10, .int 6220 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .cast .wrap, some 1, [.val 11], [some 0], none⟩,
      ⟨some 13, .total .addWrap, some 1, [.val 12, .int 1575 (some 1)], [some 1, some 1], none⟩,
      ⟨some 14, .cast .wrap, some 1, [.val 11], [some 0], none⟩,
      ⟨some 15, .total .xor, some 1, [.val 13, .val 14], [some 1, some 1], none⟩], .ret (some (.val 15))⟩]

def straight.ops.f_58_27 : Fn :=
  fn 1 "ops.f_58_27" [1, 0] (some 1) false 2 #[
    ⟨[(0, 1), (1, 0)], #[
      ⟨some 2, .total .xor, some 1, [.val 0, .int 4133 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .cast .exact, some 0, [.val 2], [some 1], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 3, .val 1], [some 0, some 0], none⟩,
      ⟨some 5, .total .addWrap, some 0, [.val 4, .int 4653 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 7, .total .addWrap, some 1, [.val 6, .int 4625 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .shlWrap, some 0, [.val 4, .val 1], [some 0, some 0], none⟩,
      ⟨some 9, .total .shlWrap, some 0, [.val 1, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .or, some 0, [.val 8, .val 9], [some 0, some 0], none⟩,
      ⟨some 11, .total .subWrap, some 0, [.val 1, .val 10], [some 0, some 0], none⟩,
      ⟨some 12, .total .ne, some 2, [.val 5, .val 1], [some 0, some 0], none⟩,
      ⟨some 13, .select, some 0, [.val 12, .val 1, .int 5501 (some 0)], [some 2, some 0, some 0], none⟩,
      ⟨some 14, .total .addWrap, some 0, [.val 11, .val 13], [some 0, some 0], none⟩,
      ⟨some 15, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 16, .total .xor, some 1, [.int 9498 (some 1), .val 15], [some 1, some 1], none⟩,
      ⟨some 17, .total .xor, some 0, [.val 14, .val 4], [some 0, some 0], none⟩,
      ⟨some 18, .total .or, some 1, [.val 7, .val 16], [some 1, some 1], none⟩,
      ⟨some 19, .total .shlWrap, some 0, [.val 17, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .addWrap, some 0, [.val 17, .val 19], [some 0, some 0], none⟩,
      ⟨some 21, .cast .exact, some 0, [.val 18], [some 1], none⟩,
      ⟨some 22, .total .shrWrap, some 0, [.val 1, .val 21], [some 0, some 0], none⟩,
      ⟨some 23, .total .shlWrap, some 0, [.val 20, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 24, .total .addWrap, some 0, [.val 17, .val 23], [some 0, some 0], none⟩,
      ⟨some 25, .total .xor, some 0, [.val 22, .val 24], [some 0, some 0], none⟩,
      ⟨some 26, .total .xor, some 1, [.val 0, .int 18628841 (some 1)], [some 1, some 1], none⟩,
      ⟨some 27, .total .mulWrap, some 0, [.val 25, .int 574655836002864049 (some 0)], [some 0, some 0], none⟩,
      ⟨some 28, .cast .exact, some 0, [.val 26], [some 1], none⟩,
      ⟨some 29, .total .mulWrap, some 0, [.val 28, .int 5135 (some 0)], [some 0, some 0], none⟩,
      ⟨some 30, .total .shlWrap, some 0, [.val 1, .int 30 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .xor, some 0, [.val 27, .val 30], [some 0, some 0], none⟩,
      ⟨some 32, .total .not, some 0, [.val 29], [some 0], none⟩,
      ⟨some 33, .total .and, some 0, [.val 1, .val 32], [some 0, some 0], none⟩,
      ⟨some 34, .total .shlWrap, some 0, [.val 33, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .total .addWrap, some 0, [.val 33, .val 34], [some 0, some 0], none⟩,
      ⟨some 36, .total .mulWrap, some 0, [.val 31, .int 3001 (some 0)], [some 0, some 0], none⟩,
      ⟨some 37, .total .shlWrap, some 0, [.val 35, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 38, .total .addWrap, some 0, [.val 33, .val 37], [some 0, some 0], none⟩,
      ⟨some 39, .total .xor, some 0, [.val 38, .int 18446744073709551603 (some 0)], [some 0, some 0], none⟩,
      ⟨some 40, .total .xor, some 0, [.val 36, .val 1], [some 0, some 0], none⟩,
      ⟨some 41, .total .xor, some 0, [.val 39, .val 40], [some 0, some 0], none⟩,
      ⟨some 42, .cast .wrap, some 1, [.val 41], [some 0], none⟩,
      ⟨some 43, .total .xor, some 1, [.val 0, .val 42], [some 1, some 1], none⟩,
      ⟨some 44, .total .xor, some 1, [.val 43, .int 9610 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 44))⟩]

def straight.ops.f_45_14 : Fn :=
  fn 2 "ops.f_45_14" [1, 0] (some 0) false 3 #[
    ⟨[(0, 1), (1, 0)], #[
      ⟨some 2, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 3, .total .xor, some 1, [.int 7853 (some 1), .val 2], [some 1, some 1], none⟩,
      ⟨some 4, .total .and, some 0, [.val 1, .int 7183 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .cast .exact, some 0, [.val 3], [some 1], none⟩,
      ⟨some 6, .total .shrWrap, some 0, [.val 1, .val 5], [some 0, some 0], none⟩,
      ⟨some 7, .total .xor, some 0, [.val 6, .val 4], [some 0, some 0], none⟩,
      ⟨some 8, .total .addWrap, some 0, [.val 1, .int 2727 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .mulWrap, some 0, [.val 7, .int 2928620207872451893 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .or, some 0, [.val 8, .val 1], [some 0, some 0], none⟩,
      ⟨some 11, .total .xor, some 0, [.val 9, .val 1], [some 0, some 0], none⟩,
      ⟨some 12, .total .xor, some 0, [.val 11, .int 8377 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .total .xor, some 0, [.val 10, .int 1495 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .mulWide, some 3, [.val 1, .int 5457805816665293515 (some 0)], [some 0, some 0], none⟩,
      ⟨some 15, .get, some 0, [.val 14, .int 0 (some 4)], [some 3, some 4], none⟩,
      ⟨some 16, .total .or, some 0, [.val 13, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .total .shlWrap, some 0, [.val 12, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .total .addWrap, some 0, [.val 12, .val 17], [some 0, some 0], none⟩,
      ⟨some 19, .total .shlWrap, some 0, [.val 18, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .addWrap, some 0, [.val 12, .val 19], [some 0, some 0], none⟩,
      ⟨some 21, .total .xor, some 1, [.val 0, .int 3793 (some 1)], [some 1, some 1], none⟩,
      ⟨some 22, .total .xor, some 1, [.val 0, .int 5095 (some 1)], [some 1, some 1], none⟩,
      ⟨some 23, .total .shrWrap, some 0, [.val 15, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 24, .total .shlWrap, some 0, [.val 20, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .total .and, some 1, [.val 22, .val 21], [some 1, some 1], none⟩,
      ⟨some 26, .total .subWrap, some 0, [.val 24, .val 12], [some 0, some 0], none⟩,
      ⟨some 27, .total .and, some 1, [.val 25, .int 7 (some 1)], [some 1, some 1], none⟩,
      ⟨some 28, .total .not, some 0, [.val 26], [some 0], none⟩,
      ⟨some 29, .total .and, some 0, [.val 1, .val 28], [some 0, some 0], none⟩,
      ⟨some 30, .total .eq, some 2, [.val 16, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .eq, some 2, [.val 16, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 32, .select, some 0, [.val 31, .int 1 (some 0), .val 16], [some 2, some 0, some 0], none⟩,
      ⟨some 33, .arith .div, some 0, [.int 7733 (some 0), .val 32], [some 0, some 0], some 4⟩,
      ⟨some 34, .select, some 0, [.val 30, .int 0 (some 0), .val 33], [some 2, some 0, some 0], none⟩,
      ⟨some 35, .total .shlWrap, some 0, [.val 29, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 36, .total .addWrap, some 0, [.val 29, .val 35], [some 0, some 0], none⟩,
      ⟨some 37, .total .mulWrap, some 0, [.val 23, .int 3461 (some 0)], [some 0, some 0], none⟩,
      ⟨some 38, .total .subWrap, some 0, [.val 1, .val 37], [some 0, some 0], none⟩,
      ⟨some 39, .total .not, some 0, [.val 1], [some 0], none⟩,
      ⟨some 40, .total .and, some 0, [.val 8, .val 39], [some 0, some 0], none⟩,
      ⟨some 41, .total .mulWrap, some 1, [.val 0, .val 27], [some 1, some 1], none⟩,
      ⟨some 42, .total .shlWrap, some 0, [.val 36, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .total .subWrap, some 0, [.val 42, .val 29], [some 0, some 0], none⟩,
      ⟨some 44, .total .subWrap, some 0, [.val 38, .val 34], [some 0, some 0], none⟩,
      ⟨some 45, .total .xor, some 0, [.val 43, .val 40], [some 0, some 0], none⟩,
      ⟨some 46, .total .subWrap, some 1, [.int 4350 (some 1), .val 27], [some 1, some 1], none⟩,
      ⟨some 47, .total .xor, some 0, [.val 45, .int 56 (some 0)], [some 0, some 0], none⟩,
      ⟨some 48, .total .xor, some 0, [.val 10, .val 40], [some 0, some 0], none⟩,
      ⟨some 49, .cast .exact, some 0, [.val 41], [some 1], none⟩,
      ⟨some 50, .total .mulWrap, some 0, [.val 44, .val 49], [some 0, some 0], none⟩,
      ⟨some 51, .total .shlWrap, some 1, [.val 46, .val 0], [some 1, some 1], none⟩,
      ⟨some 52, .total .xor, some 0, [.val 48, .int 6531 (some 0)], [some 0, some 0], none⟩,
      ⟨some 53, .total .mulWrap, some 0, [.val 47, .int 2221 (some 0)], [some 0, some 0], none⟩,
      ⟨some 54, .total .not, some 1, [.val 51], [some 1], none⟩,
      ⟨some 55, .total .and, some 0, [.val 13, .int 4294967295 (some 0)], [some 0, some 0], none⟩,
      ⟨some 56, .cast .exact, some 0, [.val 54], [some 1], none⟩,
      ⟨some 57, .total .addWrap, some 0, [.val 56, .val 52], [some 0, some 0], none⟩,
      ⟨some 58, .total .xor, some 0, [.val 53, .val 50], [some 0, some 0], none⟩,
      ⟨some 59, .total .and, some 0, [.val 1, .val 50], [some 0, some 0], none⟩,
      ⟨some 60, .total .xor, some 0, [.val 55, .val 50], [some 0, some 0], none⟩,
      ⟨some 61, .total .shrWrap, some 0, [.val 50, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 62, .total .addWrap, some 0, [.val 58, .val 61], [some 0, some 0], none⟩,
      ⟨some 63, .total .ne, some 2, [.val 13, .val 50], [some 0, some 0], none⟩,
      ⟨some 64, .total .not, some 1, [.val 51], [some 1], none⟩,
      ⟨some 65, .select, some 1, [.val 63, .val 27, .val 64], [some 2, some 1, some 1], none⟩,
      ⟨some 66, .total .xor, some 0, [.val 57, .val 62], [some 0, some 0], none⟩,
      ⟨some 67, .total .shrWrap, some 0, [.val 59, .int 20 (some 0)], [some 0, some 0], none⟩,
      ⟨some 68, .total .xor, some 0, [.val 60, .val 66], [some 0, some 0], none⟩,
      ⟨some 69, .cast .exact, some 0, [.val 65], [some 1], none⟩,
      ⟨some 70, .total .addWrap, some 0, [.val 69, .val 68], [some 0, some 0], none⟩,
      ⟨some 71, .total .shrWrap, some 0, [.val 67, .val 1], [some 0, some 0], none⟩,
      ⟨some 72, .total .xor, some 0, [.val 71, .val 70], [some 0, some 0], none⟩,
      ⟨some 73, .total .xor, some 0, [.val 72, .int 6029 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 73))⟩]

def straight : Module := ⟨straight.tables, .checked, #[
    some straight.ops.f_6_14,
    some straight.ops.f_58_27,
    some straight.ops.f_45_14]⟩

abbrev straight.at.ops.f_6_14 : FnId := 0
abbrev straight.at.ops.f_58_27 : FnId := 1
abbrev straight.at.ops.f_45_14 : FnId := 2

end Ir.Code
