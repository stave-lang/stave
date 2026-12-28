import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def heads2.types : Types where
  keys := #[
    .int false .w64,
    .float .f64,
    .int false .w32,
    .bool]
  shapes := #[
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩]

def heads2.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := heads2.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.f_8_6",
    site "src/ops.stv" 52 19 "ops.f_13_43",
    site "src/ops.stv" 98 55 "ops.f_13_43",
    site "src/ops.stv" 140 59 "ops.f_13_43",
    site "src/ops.stv" 145 26 "ops.f_13_43",
    site "src/ops.stv" 153 19 "ops.f_17_51",
    site "src/ops.stv" 180 19 "ops.f_44_27",
    site "src/ops.stv" 252 19 "ops.f_44_53",
    site "src/ops.stv" 302 19 "ops.f_45_26",
    site "src/ops.stv" 406 34 "ops.f_45_26",
    site "src/ops.stv" 539 19 "ops.f_70_28"]
  statics := #[]
  main := none
  init := none
  cell := none

def heads2.ops.f_8_6 : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.f_8_6", [], [0, 1, 2], (some 2), [], (some "f_8_6"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0), (1, 1), (2, 2)], #[
      ⟨some 3, .total .lt, some 3, [.val 1, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 4, .total .eq, some 3, [.val 1, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 5, .total .gt, some 3, [.val 1, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 6, .select, some 2, [.val 5, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 7, .select, some 2, [.val 4, .int 1 (some 2), .val 6], [some 3, some 2, some 2], none⟩,
      ⟨some 8, .select, some 2, [.val 3, .int 0 (some 2), .val 7], [some 3, some 2, some 2], none⟩,
      ⟨some 9, .total .ne, some 3, [.val 8, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 10, .total .eq, some 3, [.val 8, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 11, .total .eq, some 3, [.val 8, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 12, .total .or, some 3, [.val 10, .val 11], [some 3, some 3], none⟩,
      ⟨some 13, .total .and, some 3, [.val 9, .val 12], [some 3, some 3], none⟩], .cbr (.val 13) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 14, .total .lt, some 3, [.val 1, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 15, .total .eq, some 3, [.val 1, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 16, .total .gt, some 3, [.val 1, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 17, .select, some 2, [.val 16, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 18, .select, some 2, [.val 15, .int 1 (some 2), .val 17], [some 3, some 2, some 2], none⟩,
      ⟨some 19, .select, some 2, [.val 14, .int 0 (some 2), .val 18], [some 3, some 2, some 2], none⟩,
      ⟨some 20, .total .ne, some 3, [.val 19, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .total .eq, some 3, [.val 19, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 22, .total .eq, some 3, [.val 19, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 23, .total .or, some 3, [.val 21, .val 22], [some 3, some 3], none⟩,
      ⟨some 24, .total .and, some 3, [.val 20, .val 23], [some 3, some 3], none⟩], .cbr (.val 24) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 0, .val 2, .int 0 (some 2)]⟩⟩,
    ⟨[(25, 0), (26, 2), (27, 2)], #[], .br ⟨7, []⟩⟩,
    ⟨[], #[], .br ⟨6, [.val 0, .val 2, .int 4294967295 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 28, .cast .sat, some 2, [.val 1], [some 1], none⟩], .br ⟨6, [.val 0, .val 2, .val 28]⟩⟩,
    ⟨[(29, 0), (30, 2), (31, 2)], #[], .br ⟨3, [.val 29, .val 30, .val 31]⟩⟩,
    ⟨[], #[
      ⟨some 32, .cast .exact, some 0, [.val 26], [some 2], none⟩,
      ⟨some 33, .total .xor, some 0, [.val 32, .val 25], [some 0, some 0], none⟩,
      ⟨some 34, .cast .exact, some 0, [.val 27], [some 2], none⟩,
      ⟨some 35, .total .xor, some 0, [.val 34, .int 9224 (some 0)], [some 0, some 0], none⟩,
      ⟨some 36, .total .xor, some 0, [.val 35, .val 33], [some 0, some 0], none⟩,
      ⟨some 37, .cast .exact, some 0, [.val 26], [some 2], none⟩,
      ⟨some 38, .total .addWrap, some 0, [.val 37, .val 36], [some 0, some 0], none⟩,
      ⟨some 39, .total .xor, some 0, [.val 38, .val 36], [some 0, some 0], none⟩,
      ⟨some 40, .total .mulWrap, some 0, [.val 39, .int 6177 (some 0)], [some 0, some 0], none⟩,
      ⟨some 41, .total .xor, some 0, [.val 40, .int 4023 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .total .mulWrap, some 0, [.val 41, .int 9483 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .total .addWrap, some 0, [.val 25, .val 42], [some 0, some 0], none⟩,
      ⟨some 44, .total .xor, some 0, [.val 43, .val 42], [some 0, some 0], none⟩,
      ⟨some 45, .total .mulWrap, some 0, [.val 44, .int 3995439699257192899 (some 0)], [some 0, some 0], none⟩,
      ⟨some 46, .cast .wrap, some 2, [.val 45], [some 0], none⟩,
      ⟨some 47, .total .xor, some 2, [.val 26, .val 46], [some 2, some 2], none⟩], .ret (some (.val 47))⟩]⟩

def heads2.ops.f_13_43 : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.f_13_43", [], [2, 0, 0, 0], (some 2), [], (some "f_13_43"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 2), (1, 0), (2, 0), (3, 0)], #[
      ⟨some 4, .total .or, some 2, [.val 0, .int 1792 (some 2)], [some 2, some 2], none⟩,
      ⟨some 5, .total .not, some 2, [.val 4], [some 2], none⟩,
      ⟨some 6, .total .and, some 2, [.val 5, .int 7 (some 2)], [some 2, some 2], none⟩,
      ⟨some 7, .total .addWrap, some 2, [.val 6, .int 3244 (some 2)], [some 2, some 2], none⟩,
      ⟨some 8, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 9, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .cast .wrap, some 2, [.val 9], [some 0], none⟩,
      ⟨some 11, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 12, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .cast .wrap, some 2, [.val 12], [some 0], none⟩,
      ⟨some 14, .total .ne, some 3, [.val 6, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 15, .select, some 0, [.val 14, .val 1, .int 67 (some 0)], [some 3, some 0, some 0], none⟩,
      ⟨some 16, .total .eq, some 3, [.val 7, .val 0], [some 2, some 2], none⟩], .cbr (.val 16) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 3, .val 1, .val 2, .val 5, .val 6, .int 513 (some 2), .val 0]⟩⟩,
    ⟨[], #[
      ⟨some 17, .total .addWrap, some 0, [.val 1, .val 3], [some 0, some 0], none⟩,
      ⟨some 18, .total .addWrap, some 0, [.val 1, .val 2], [some 0, some 0], none⟩,
      ⟨some 19, .total .or, some 0, [.val 17, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 19, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .total .eq, some 3, [.val 19, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 22, .select, some 0, [.val 21, .int 1 (some 0), .val 19], [some 3, some 0, some 0], none⟩,
      ⟨some 23, .arith .div, some 0, [.val 18, .val 22], [some 0, some 0], some 2⟩,
      ⟨some 24, .select, some 0, [.val 20, .int 0 (some 0), .val 23], [some 3, some 0, some 0], none⟩,
      ⟨some 25, .cast .exact, some 0, [.val 6], [some 2], none⟩,
      ⟨some 26, .total .xor, some 0, [.val 24, .val 25], [some 0, some 0], none⟩,
      ⟨some 27, .total .xor, some 0, [.val 26, .val 15], [some 0, some 0], none⟩,
      ⟨some 28, .total .shlWrap, some 0, [.val 27, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .total .subWrap, some 0, [.val 28, .val 27], [some 0, some 0], none⟩,
      ⟨some 30, .total .shlWrap, some 0, [.val 29, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .addWrap, some 0, [.val 27, .val 30], [some 0, some 0], none⟩], .br ⟨3, [.val 3, .val 1, .val 31, .val 5, .val 6, .int 51 (some 2), .val 0]⟩⟩,
    ⟨[(32, 0), (33, 0), (34, 0), (35, 2), (36, 2), (37, 2), (38, 2)], #[], .br ⟨4, [.val 8, .val 10, .val 11, .val 13, .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2)]⟩⟩,
    ⟨[(39, 2), (40, 2), (41, 2), (42, 2), (43, 2), (44, 2), (45, 2), (46, 2)], #[
      ⟨some 47, .cast .exact, some 0, [.val 35], [some 2], none⟩,
      ⟨some 48, .total .and, some 0, [.val 47, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 49, .total .shlWrap, some 0, [.val 48, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 50, .total .mulWrap, some 0, [.val 33, .int 4519 (some 0)], [some 0, some 0], none⟩,
      ⟨some 51, .total .addWrap, some 0, [.int 6650 (some 0), .val 50], [some 0, some 0], none⟩,
      ⟨some 52, .total .or, some 0, [.val 33, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 53, .total .shrWrap, some 0, [.val 49, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 54, .total .eq, some 3, [.val 53, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 55, .select, some 2, [.val 54, .val 36, .val 39], [some 3, some 2, some 2], none⟩,
      ⟨some 56, .total .eq, some 3, [.val 53, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 57, .select, some 2, [.val 56, .val 36, .val 40], [some 3, some 2, some 2], none⟩,
      ⟨some 58, .total .eq, some 3, [.val 53, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 59, .select, some 2, [.val 58, .val 36, .val 41], [some 3, some 2, some 2], none⟩,
      ⟨some 60, .total .eq, some 3, [.val 53, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 61, .select, some 2, [.val 60, .val 36, .val 42], [some 3, some 2, some 2], none⟩,
      ⟨some 62, .total .eq, some 3, [.val 53, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 63, .select, some 2, [.val 62, .val 36, .val 43], [some 3, some 2, some 2], none⟩,
      ⟨some 64, .total .eq, some 3, [.val 53, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 65, .select, some 2, [.val 64, .val 36, .val 44], [some 3, some 2, some 2], none⟩,
      ⟨some 66, .total .eq, some 3, [.val 53, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 67, .select, some 2, [.val 66, .val 36, .val 45], [some 3, some 2, some 2], none⟩,
      ⟨some 68, .total .eq, some 3, [.val 53, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 69, .select, some 2, [.val 68, .val 36, .val 46], [some 3, some 2, some 2], none⟩,
      ⟨some 70, .total .eq, some 3, [.val 52, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 71, .total .eq, some 3, [.val 52, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 72, .select, some 0, [.val 71, .int 1 (some 0), .val 52], [some 3, some 0, some 0], none⟩,
      ⟨some 73, .arith .div, some 0, [.val 51, .val 72], [some 0, some 0], some 3⟩,
      ⟨some 74, .select, some 0, [.val 70, .int 0 (some 0), .val 73], [some 3, some 0, some 0], none⟩,
      ⟨some 75, .cast .exact, some 0, [.val 55], [some 2], none⟩,
      ⟨some 76, .total .addWrap, some 0, [.val 75, .val 34], [some 0, some 0], none⟩,
      ⟨some 77, .cast .exact, some 0, [.val 37], [some 2], none⟩,
      ⟨some 78, .total .xor, some 0, [.val 74, .val 77], [some 0, some 0], none⟩,
      ⟨some 79, .total .xor, some 0, [.val 78, .val 76], [some 0, some 0], none⟩,
      ⟨some 80, .call 0, some 2, [.val 32, .float .f64 4630562434053046272, .val 38], [some 0, some 1, some 2], some 4⟩,
      ⟨some 81, .total .and, some 2, [.val 38, .int 9843 (some 2)], [some 2, some 2], none⟩,
      ⟨some 82, .cast .exact, some 0, [.val 81], [some 2], none⟩,
      ⟨some 83, .total .addWrap, some 0, [.val 79, .val 82], [some 0, some 0], none⟩,
      ⟨some 84, .cast .wrap, some 2, [.val 83], [some 0], none⟩,
      ⟨some 85, .total .xor, some 2, [.val 80, .val 84], [some 2, some 2], none⟩], .ret (some (.val 85))⟩]⟩

def heads2.ops.f_17_51 : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.f_17_51", [], [1, 2], (some 2), [], (some "f_17_51"), none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 1), (1, 2)], #[
      ⟨some 2, .total .lt, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 3, .total .eq, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 4, .total .gt, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 5, .select, some 2, [.val 4, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 6, .select, some 2, [.val 3, .int 1 (some 2), .val 5], [some 3, some 2, some 2], none⟩,
      ⟨some 7, .select, some 2, [.val 2, .int 0 (some 2), .val 6], [some 3, some 2, some 2], none⟩,
      ⟨some 8, .total .ne, some 3, [.val 7, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 9, .total .eq, some 3, [.val 7, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 10, .total .eq, some 3, [.val 7, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 11, .total .or, some 3, [.val 9, .val 10], [some 3, some 3], none⟩,
      ⟨some 12, .total .and, some 3, [.val 8, .val 11], [some 3, some 3], none⟩], .cbr (.val 12) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 13, .total .lt, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 14, .total .eq, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 15, .total .gt, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 16, .select, some 2, [.val 15, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 17, .select, some 2, [.val 14, .int 1 (some 2), .val 16], [some 3, some 2, some 2], none⟩,
      ⟨some 18, .select, some 2, [.val 13, .int 0 (some 2), .val 17], [some 3, some 2, some 2], none⟩,
      ⟨some 19, .total .ne, some 3, [.val 18, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 18, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .total .eq, some 3, [.val 18, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 22, .total .or, some 3, [.val 20, .val 21], [some 3, some 3], none⟩,
      ⟨some 23, .total .and, some 3, [.val 19, .val 22], [some 3, some 3], none⟩], .cbr (.val 23) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 24, .total .xor, some 2, [.val 1, .int 366 (some 2)], [some 2, some 2], none⟩,
      ⟨some 25, .cast .exact, some 0, [.val 24], [some 2], none⟩,
      ⟨some 26, .total .mulWrap, some 0, [.val 25, .int 5151 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .total .subWrap, some 0, [.int 6236 (some 0), .val 26], [some 0, some 0], none⟩,
      ⟨some 28, .cast .wrap, some 2, [.val 27], [some 0], none⟩,
      ⟨some 29, .total .xor, some 2, [.val 1, .val 28], [some 2, some 2], none⟩], .ret (some (.val 29))⟩,
    ⟨[], #[
      ⟨some 30, .total .xor, some 2, [.val 1, .int 4294966929 (some 2)], [some 2, some 2], none⟩,
      ⟨some 31, .cast .exact, some 0, [.val 30], [some 2], none⟩,
      ⟨some 32, .total .mulWrap, some 0, [.val 31, .int 5151 (some 0)], [some 0, some 0], none⟩,
      ⟨some 33, .total .subWrap, some 0, [.int 6236 (some 0), .val 32], [some 0, some 0], none⟩,
      ⟨some 34, .total .xor, some 0, [.val 33, .int 4294967295 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .cast .wrap, some 2, [.val 34], [some 0], none⟩,
      ⟨some 36, .total .xor, some 2, [.val 1, .val 35], [some 2, some 2], none⟩], .ret (some (.val 36))⟩,
    ⟨[], #[
      ⟨some 37, .cast .sat, some 2, [.val 0], [some 1], none⟩,
      ⟨some 38, .total .xor, some 2, [.val 1, .val 37], [some 2, some 2], none⟩,
      ⟨some 39, .total .xor, some 2, [.val 38, .int 366 (some 2)], [some 2, some 2], none⟩,
      ⟨some 40, .cast .exact, some 0, [.val 39], [some 2], none⟩,
      ⟨some 41, .total .mulWrap, some 0, [.val 40, .int 5151 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .total .subWrap, some 0, [.int 6236 (some 0), .val 41], [some 0, some 0], none⟩,
      ⟨some 43, .cast .exact, some 0, [.val 37], [some 2], none⟩,
      ⟨some 44, .total .xor, some 0, [.val 42, .val 43], [some 0, some 0], none⟩,
      ⟨some 45, .cast .wrap, some 2, [.val 44], [some 0], none⟩,
      ⟨some 46, .total .xor, some 2, [.val 1, .val 45], [some 2, some 2], none⟩], .ret (some (.val 46))⟩]⟩

def heads2.ops.f_44_27 : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.f_44_27", [], [2, 2, 0], (some 2), [], (some "f_44_27"), none, false, false, false, false, (some 6), true⟩, [], some #[
    ⟨[(0, 2), (1, 2), (2, 0)], #[
      ⟨some 3, .total .xor, some 2, [.val 0, .val 1], [some 2, some 2], none⟩,
      ⟨some 4, .total .xor, some 2, [.val 3, .int 3705 (some 2)], [some 2, some 2], none⟩,
      ⟨some 5, .cast .exact, some 0, [.val 4], [some 2], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 5, .val 2], [some 0, some 0], none⟩,
      ⟨some 7, .total .addWrap, some 0, [.val 6, .int 95 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .lt, some 3, [.val 2, .val 7], [some 0, some 0], none⟩], .cbr (.val 8) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 9, .cast .wrap, some 2, [.val 6], [some 0], none⟩,
      ⟨some 10, .total .xor, some 2, [.val 1, .val 9], [some 2, some 2], none⟩], .ret (some (.val 10))⟩,
    ⟨[], #[
      ⟨some 11, .total .not, some 0, [.val 2], [some 0], none⟩,
      ⟨some 12, .cast .wrap, some 2, [.val 11], [some 0], none⟩,
      ⟨some 13, .cast .exact, some 1, [.val 12], [some 2], none⟩,
      ⟨some 14, .total .and, some 0, [.val 2, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 15, .total .shlWrap, some 0, [.val 14, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .cast .wrap, some 2, [.val 11], [some 0], none⟩,
      ⟨some 17, .arith .mul, some 1, [.val 13, .float .f64 4627941198332428288], [some 1, some 1], none⟩,
      ⟨some 18, .arith .div, some 1, [.val 17, .float .f64 4666135620941250560], [some 1, some 1], none⟩,
      ⟨some 19, .total .shrWrap, some 0, [.val 15, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 19, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .select, some 1, [.val 20, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 22, .total .eq, some 3, [.val 19, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 23, .select, some 1, [.val 22, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 24, .total .eq, some 3, [.val 19, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .select, some 1, [.val 24, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 26, .total .eq, some 3, [.val 19, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .select, some 1, [.val 26, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 28, .total .eq, some 3, [.val 19, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .select, some 1, [.val 28, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 30, .total .eq, some 3, [.val 19, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .select, some 1, [.val 30, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 32, .total .eq, some 3, [.val 19, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 33, .select, some 1, [.val 32, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 34, .total .eq, some 3, [.val 19, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .select, some 1, [.val 34, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 36, .total .eq, some 3, [.val 19, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 37, .select, some 1, [.val 36, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 38, .total .eq, some 3, [.val 19, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 39, .select, some 1, [.val 38, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 40, .total .eq, some 3, [.val 19, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 41, .select, some 1, [.val 40, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 42, .total .eq, some 3, [.val 19, .int 11 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .select, some 1, [.val 42, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 44, .total .eq, some 3, [.val 19, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 45, .select, some 1, [.val 44, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 46, .total .eq, some 3, [.val 19, .int 13 (some 0)], [some 0, some 0], none⟩,
      ⟨some 47, .select, some 1, [.val 46, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 48, .total .eq, some 3, [.val 19, .int 14 (some 0)], [some 0, some 0], none⟩,
      ⟨some 49, .select, some 1, [.val 48, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 50, .total .eq, some 3, [.val 19, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 51, .select, some 1, [.val 50, .val 18, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 52, .total .lt, some 3, [.val 21, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 53, .total .eq, some 3, [.val 21, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 54, .total .gt, some 3, [.val 21, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 55, .select, some 2, [.val 54, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 56, .select, some 2, [.val 53, .int 1 (some 2), .val 55], [some 3, some 2, some 2], none⟩,
      ⟨some 57, .select, some 2, [.val 52, .int 0 (some 2), .val 56], [some 3, some 2, some 2], none⟩,
      ⟨some 58, .total .ne, some 3, [.val 57, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 59, .total .eq, some 3, [.val 57, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 60, .total .eq, some 3, [.val 57, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 61, .total .or, some 3, [.val 59, .val 60], [some 3, some 3], none⟩,
      ⟨some 62, .total .and, some 3, [.val 58, .val 61], [some 3, some 3], none⟩], .cbr (.val 62) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 63, .cast .wrap, some 2, [.val 2], [some 0], none⟩,
      ⟨some 64, .total .lt, some 3, [.val 21, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 65, .total .eq, some 3, [.val 21, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 66, .total .gt, some 3, [.val 21, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 67, .select, some 2, [.val 66, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 68, .select, some 2, [.val 65, .int 1 (some 2), .val 67], [some 3, some 2, some 2], none⟩,
      ⟨some 69, .select, some 2, [.val 64, .int 0 (some 2), .val 68], [some 3, some 2, some 2], none⟩,
      ⟨some 70, .total .ne, some 3, [.val 69, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 71, .total .eq, some 3, [.val 69, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 72, .total .eq, some 3, [.val 69, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 73, .total .or, some 3, [.val 71, .val 72], [some 3, some 3], none⟩,
      ⟨some 74, .total .and, some 3, [.val 70, .val 73], [some 3, some 3], none⟩], .cbr (.val 74) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 75, .total .xor, some 2, [.val 1, .val 16], [some 2, some 2], none⟩], .ret (some (.val 75))⟩,
    ⟨[], #[
      ⟨some 76, .total .xor, some 2, [.val 1, .val 63], [some 2, some 2], none⟩], .ret (some (.val 76))⟩,
    ⟨[], #[
      ⟨some 77, .cast .sat, some 2, [.val 21], [some 1], none⟩,
      ⟨some 78, .cast .wrap, some 2, [.val 11], [some 0], none⟩,
      ⟨some 79, .total .xor, some 2, [.val 77, .val 78], [some 2, some 2], none⟩,
      ⟨some 80, .total .xor, some 2, [.val 1, .val 79], [some 2, some 2], none⟩], .ret (some (.val 80))⟩]⟩

def heads2.ops.f_44_53 : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.f_44_53", [], [1], (some 2), [], (some "f_44_53"), none, false, false, false, false, (some 7), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .lt, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 3, .total .gt, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 4, .select, some 2, [.val 3, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 5, .select, some 2, [.val 2, .int 1 (some 2), .val 4], [some 3, some 2, some 2], none⟩,
      ⟨some 6, .select, some 2, [.val 1, .int 0 (some 2), .val 5], [some 3, some 2, some 2], none⟩,
      ⟨some 7, .total .ne, some 3, [.val 6, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 8, .total .eq, some 3, [.val 6, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 9, .total .eq, some 3, [.val 6, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 10, .total .or, some 3, [.val 8, .val 9], [some 3, some 3], none⟩,
      ⟨some 11, .total .and, some 3, [.val 7, .val 10], [some 3, some 3], none⟩], .cbr (.val 11) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 12, .total .lt, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 13, .total .eq, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 14, .total .gt, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 15, .select, some 2, [.val 14, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 16, .select, some 2, [.val 13, .int 1 (some 2), .val 15], [some 3, some 2, some 2], none⟩,
      ⟨some 17, .select, some 2, [.val 12, .int 0 (some 2), .val 16], [some 3, some 2, some 2], none⟩,
      ⟨some 18, .total .ne, some 3, [.val 17, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 19, .total .eq, some 3, [.val 17, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 17, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .total .or, some 3, [.val 19, .val 20], [some 3, some 3], none⟩,
      ⟨some 22, .total .and, some 3, [.val 18, .val 21], [some 3, some 3], none⟩], .cbr (.val 22) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[
      ⟨some 23, .arith .mul, some 1, [.val 0, .float .f64 4655772036654694400], [some 1, some 1], none⟩,
      ⟨some 24, .total .lt, some 3, [.val 0, .val 23], [some 1, some 1], none⟩,
      ⟨some 25, .total .eq, some 3, [.val 0, .val 23], [some 1, some 1], none⟩,
      ⟨some 26, .total .gt, some 3, [.val 0, .val 23], [some 1, some 1], none⟩,
      ⟨some 27, .select, some 2, [.val 26, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 28, .select, some 2, [.val 25, .int 1 (some 2), .val 27], [some 3, some 2, some 2], none⟩,
      ⟨some 29, .select, some 2, [.val 24, .int 0 (some 2), .val 28], [some 3, some 2, some 2], none⟩,
      ⟨some 30, .total .ne, some 3, [.val 29, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 31, .total .eq, some 3, [.val 29, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 32, .total .and, some 3, [.val 30, .val 31], [some 3, some 3], none⟩], .cbr (.val 32) ⟨14, []⟩ ⟨15, []⟩⟩,
    ⟨[], #[], .br ⟨17, []⟩⟩,
    ⟨[], #[
      ⟨some 33, .arith .mul, some 1, [.val 0, .float .f64 4655772036654694400], [some 1, some 1], none⟩,
      ⟨some 34, .total .lt, some 3, [.val 0, .val 33], [some 1, some 1], none⟩,
      ⟨some 35, .total .eq, some 3, [.val 0, .val 33], [some 1, some 1], none⟩,
      ⟨some 36, .total .gt, some 3, [.val 0, .val 33], [some 1, some 1], none⟩,
      ⟨some 37, .select, some 2, [.val 36, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 38, .select, some 2, [.val 35, .int 1 (some 2), .val 37], [some 3, some 2, some 2], none⟩,
      ⟨some 39, .select, some 2, [.val 34, .int 0 (some 2), .val 38], [some 3, some 2, some 2], none⟩,
      ⟨some 40, .total .eq, some 3, [.val 39, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 41, .total .ne, some 3, [.val 39, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 42, .total .or, some 3, [.val 40, .val 41], [some 3, some 3], none⟩], .cbr (.val 42) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 43, .cast .sat, some 2, [.val 0], [some 1], none⟩,
      ⟨some 44, .arith .mul, some 1, [.val 0, .float .f64 4655772036654694400], [some 1, some 1], none⟩,
      ⟨some 45, .cast .exact, some 0, [.val 43], [some 2], none⟩,
      ⟨some 46, .total .xor, some 0, [.val 45, .int 7156393508498876309 (some 0)], [some 0, some 0], none⟩,
      ⟨some 47, .cast .wrap, some 2, [.val 46], [some 0], none⟩,
      ⟨some 48, .total .lt, some 3, [.val 44, .val 0], [some 1, some 1], none⟩,
      ⟨some 49, .total .eq, some 3, [.val 44, .val 0], [some 1, some 1], none⟩,
      ⟨some 50, .total .gt, some 3, [.val 44, .val 0], [some 1, some 1], none⟩,
      ⟨some 51, .select, some 2, [.val 50, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 52, .select, some 2, [.val 49, .int 1 (some 2), .val 51], [some 3, some 2, some 2], none⟩,
      ⟨some 53, .select, some 2, [.val 48, .int 0 (some 2), .val 52], [some 3, some 2, some 2], none⟩,
      ⟨some 54, .total .ne, some 3, [.val 53, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 55, .total .eq, some 3, [.val 53, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 56, .total .and, some 3, [.val 54, .val 55], [some 3, some 3], none⟩], .cbr (.val 56) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[], #[], .br ⟨3, []⟩⟩,
    ⟨[], #[], .br ⟨9, []⟩⟩,
    ⟨[], #[], .ret (some (.int 755191906 (some 2)))⟩,
    ⟨[], #[], .br ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 57, .total .and, some 2, [.val 47, .int 4294964327 (some 2)], [some 2, some 2], none⟩], .ret (some (.val 57))⟩,
    ⟨[], #[
      ⟨some 58, .cast .wrap, some 2, [.val 46], [some 0], none⟩,
      ⟨some 59, .total .or, some 2, [.int 9710 (some 2), .val 58], [some 2, some 2], none⟩,
      ⟨some 60, .cast .wrap, some 2, [.val 46], [some 0], none⟩,
      ⟨some 61, .total .shrWrap, some 2, [.val 59, .val 60], [some 2, some 2], none⟩,
      ⟨some 62, .total .and, some 2, [.val 61, .int 7 (some 2)], [some 2, some 2], none⟩,
      ⟨some 63, .total .eq, some 3, [.val 62, .int 0 (some 2)], [some 2, some 2], none⟩], .cbr (.val 63) ⟨12, []⟩ ⟨13, []⟩⟩,
    ⟨[], #[
      ⟨some 64, .total .addWrap, some 2, [.val 62, .int 4294959629 (some 2)], [some 2, some 2], none⟩,
      ⟨some 65, .cast .wrap, some 2, [.val 46], [some 0], none⟩,
      ⟨some 66, .total .addWrap, some 2, [.val 64, .val 65], [some 2, some 2], none⟩,
      ⟨some 67, .total .not, some 2, [.int 1557 (some 2)], [some 2], none⟩,
      ⟨some 68, .total .xor, some 2, [.val 66, .val 67], [some 2, some 2], none⟩], .ret (some (.val 68))⟩,
    ⟨[], #[
      ⟨some 69, .total .addWrap, some 2, [.val 62, .int 4294959629 (some 2)], [some 2, some 2], none⟩,
      ⟨some 70, .total .addWrap, some 2, [.val 69, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 71, .total .not, some 2, [.int 1557 (some 2)], [some 2], none⟩,
      ⟨some 72, .total .xor, some 2, [.val 70, .val 71], [some 2, some 2], none⟩], .ret (some (.val 72))⟩,
    ⟨[], #[], .ret (some (.int 3539772421 (some 2)))⟩,
    ⟨[], #[], .br ⟨16, []⟩⟩,
    ⟨[], #[], .br ⟨3, []⟩⟩,
    ⟨[], #[], .ret (some (.int 7166 (some 2)))⟩]⟩

def heads2.ops.f_45_26 : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.f_45_26", [], [0, 2, 0], (some 2), [], (some "f_45_26"), none, false, false, false, false, (some 8), true⟩, [], some #[
    ⟨[(0, 0), (1, 2), (2, 0)], #[
      ⟨some 3, .cast .exact, some 0, [.val 1], [some 2], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 3, .val 2], [some 0, some 0], none⟩,
      ⟨some 5, .cast .exact, some 0, [.val 1], [some 2], none⟩,
      ⟨some 6, .total .shrWrap, some 0, [.val 5, .int 14 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .total .and, some 0, [.val 6, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .xor, some 0, [.val 0, .int 7671 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .xor, some 0, [.val 4, .val 8], [some 0, some 0], none⟩,
      ⟨some 10, .cast .wrap, some 2, [.val 7], [some 0], none⟩,
      ⟨some 11, .total .eq, some 3, [.val 10, .int 0 (some 2)], [some 2, some 2], none⟩], .cbr (.val 11) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 2), .int 0 (some 0), .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 0), .float .f64 0, .int 0 (some 2), .val 2, .val 0, .val 1, .val 1, .int 3 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 12, .cast .wrap, some 2, [.val 7], [some 0], none⟩,
      ⟨some 13, .total .addWrap, some 2, [.val 1, .val 12], [some 2, some 2], none⟩,
      ⟨some 14, .total .lt, some 3, [.val 2, .val 0], [some 0, some 0], none⟩,
      ⟨some 15, .select, some 2, [.val 14, .int 0 (some 2), .int 1 (some 2)], [some 3, some 2, some 2], none⟩], .br ⟨3, [.int 0 (some 2), .val 9, .val 2, .val 0, .val 1, .val 13, .val 15, .val 7, .float .f64 4635576207075704832, .val 1, .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 2), .int 1 (some 2)]⟩⟩,
    ⟨[(16, 2), (17, 0), (18, 0), (19, 0), (20, 2), (21, 2), (22, 2), (23, 0), (24, 1), (25, 2), (26, 0), (27, 0), (28, 2), (29, 2), (30, 2)], #[], .br ⟨4, [.val 16, .val 17, .val 18, .val 19, .val 20, .val 21, .val 22, .val 23, .val 24, .val 25, .int 0 (some 2), .int 0 (some 0), .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 0), .float .f64 0, .int 0 (some 2), .val 26, .val 27, .val 28, .val 29, .int 0 (some 0), .val 30]⟩⟩,
    ⟨[(31, 2), (32, 0), (33, 0), (34, 0), (35, 2), (36, 2), (37, 2), (38, 0), (39, 1), (40, 2), (41, 2), (42, 0), (43, 0), (44, 0), (45, 2), (46, 2), (47, 2), (48, 0), (49, 1), (50, 2), (51, 0), (52, 0), (53, 2), (54, 2), (55, 0), (56, 2)], #[
      ⟨some 57, .total .eq, some 3, [.val 56, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 57) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 58, .total .addWrap, some 0, [.val 32, .int 4854503555177770301 (some 0)], [some 0, some 0], none⟩,
      ⟨some 59, .total .eq, some 3, [.val 37, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 60, .total .le, some 3, [.val 33, .val 58], [some 0, some 0], none⟩,
      ⟨some 61, .total .and, some 3, [.val 59, .val 60], [some 3, some 3], none⟩], .cbr (.val 61) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 62, .total .eq, some 3, [.val 56, .int 2 (some 2)], [some 2, some 2], none⟩], .cbr (.val 62) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 51, .val 52, .val 53, .val 54, .val 55, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 63, .call 2, some 2, [.val 39, .val 36], [some 1, some 2], some 9⟩,
      ⟨some 64, .total .shlWrap, some 2, [.int 52 (some 2), .val 63], [some 2, some 2], none⟩,
      ⟨some 65, .cast .exact, some 0, [.val 64], [some 2], none⟩,
      ⟨some 66, .total .addWrap, some 0, [.val 32, .val 65], [some 0, some 0], none⟩], .br ⟨4, [.val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 31, .val 66, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 51, .val 52, .val 53, .val 54, .val 55, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 67, .total .addWrap, some 2, [.val 41, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 68, .cast .wrap, some 2, [.val 48], [some 0], none⟩,
      ⟨some 69, .total .ne, some 3, [.val 68, .val 67], [some 2, some 2], none⟩], .cbr (.val 69) ⟨11, []⟩ ⟨12, []⟩⟩,
    ⟨[], #[
      ⟨some 70, .total .eq, some 3, [.val 56, .int 3 (some 2)], [some 2, some 2], none⟩], .cbr (.val 70) ⟨13, []⟩ ⟨14, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 67, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .int 1 (some 2)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 43, .val 44, .val 45, .val 50, .val 55, .int 3 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 71, .cast .wrap, some 2, [.val 52], [some 0], none⟩,
      ⟨some 72, .cast .exact, some 1, [.val 71], [some 2], none⟩,
      ⟨some 73, .arith .add, some 1, [.val 72, .float .f64 4632163322983088128], [some 1, some 1], none⟩,
      ⟨some 74, .total .lt, some 3, [.val 72, .val 73], [some 1, some 1], none⟩,
      ⟨some 75, .total .eq, some 3, [.val 72, .val 73], [some 1, some 1], none⟩,
      ⟨some 76, .total .gt, some 3, [.val 72, .val 73], [some 1, some 1], none⟩,
      ⟨some 77, .select, some 2, [.val 76, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 78, .select, some 2, [.val 75, .int 1 (some 2), .val 77], [some 3, some 2, some 2], none⟩,
      ⟨some 79, .select, some 2, [.val 74, .int 0 (some 2), .val 78], [some 3, some 2, some 2], none⟩,
      ⟨some 80, .total .ne, some 3, [.val 79, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 81, .total .eq, some 3, [.val 79, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 82, .total .and, some 3, [.val 80, .val 81], [some 3, some 3], none⟩], .cbr (.val 82) ⟨15, []⟩ ⟨16, []⟩⟩,
    ⟨[], #[
      ⟨some 83, .cast .wrap, some 2, [.val 55], [some 0], none⟩,
      ⟨some 84, .total .xor, some 2, [.int 9326 (some 2), .val 83], [some 2, some 2], none⟩], .ret (some (.val 84))⟩,
    ⟨[], #[], .br ⟨4, [.val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 52, .int 4 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 85, .arith .add, some 1, [.val 72, .float .f64 4635875274238459904], [some 1, some 1], none⟩,
      ⟨some 86, .total .lt, some 3, [.val 72, .val 85], [some 1, some 1], none⟩,
      ⟨some 87, .total .eq, some 3, [.val 72, .val 85], [some 1, some 1], none⟩,
      ⟨some 88, .total .gt, some 3, [.val 72, .val 85], [some 1, some 1], none⟩,
      ⟨some 89, .select, some 2, [.val 88, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 90, .select, some 2, [.val 87, .int 1 (some 2), .val 89], [some 3, some 2, some 2], none⟩,
      ⟨some 91, .select, some 2, [.val 86, .int 0 (some 2), .val 90], [some 3, some 2, some 2], none⟩,
      ⟨some 92, .total .ne, some 3, [.val 91, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 93, .total .eq, some 3, [.val 91, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 94, .total .eq, some 3, [.val 91, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 95, .total .or, some 3, [.val 93, .val 94], [some 3, some 3], none⟩,
      ⟨some 96, .total .and, some 3, [.val 92, .val 95], [some 3, some 3], none⟩], .cbr (.val 96) ⟨17, []⟩ ⟨18, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 52, .int 4 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 97, .total .shrWrap, some 0, [.val 51, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 98, .total .xor, some 0, [.val 52, .val 97], [some 0, some 0], none⟩,
      ⟨some 99, .total .not, some 0, [.val 52], [some 0], none⟩,
      ⟨some 100, .total .shlWrap, some 0, [.val 98, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 101, .total .addWrap, some 0, [.val 98, .val 100], [some 0, some 0], none⟩,
      ⟨some 102, .total .shlWrap, some 0, [.val 99, .int 23 (some 0)], [some 0, some 0], none⟩,
      ⟨some 103, .total .addWrap, some 0, [.val 102, .int 6347 (some 0)], [some 0, some 0], none⟩,
      ⟨some 104, .total .addWrap, some 0, [.val 51, .val 102], [some 0, some 0], none⟩,
      ⟨some 105, .total .shlWrap, some 0, [.val 101, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 106, .total .addWrap, some 0, [.val 98, .val 105], [some 0, some 0], none⟩,
      ⟨some 107, .total .shlWrap, some 0, [.val 106, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 108, .total .addWrap, some 0, [.val 106, .val 107], [some 0, some 0], none⟩,
      ⟨some 109, .total .shlWrap, some 0, [.val 108, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 110, .total .addWrap, some 0, [.val 98, .val 109], [some 0, some 0], none⟩,
      ⟨some 111, .total .subWrap, some 0, [.val 110, .val 102], [some 0, some 0], none⟩,
      ⟨some 112, .total .shrWrap, some 0, [.val 51, .val 110], [some 0, some 0], none⟩,
      ⟨some 113, .total .xor, some 0, [.val 103, .val 111], [some 0, some 0], none⟩,
      ⟨some 114, .cast .exact, some 0, [.val 54], [some 2], none⟩,
      ⟨some 115, .total .and, some 0, [.val 112, .val 114], [some 0, some 0], none⟩,
      ⟨some 116, .total .addWrap, some 0, [.val 113, .val 115], [some 0, some 0], none⟩,
      ⟨some 117, .total .xor, some 0, [.val 104, .val 116], [some 0, some 0], none⟩,
      ⟨some 118, .total .mulWrap, some 0, [.val 117, .int 1679744524694753503 (some 0)], [some 0, some 0], none⟩,
      ⟨some 119, .total .xor, some 0, [.val 102, .val 118], [some 0, some 0], none⟩,
      ⟨some 120, .cast .wrap, some 2, [.val 119], [some 0], none⟩,
      ⟨some 121, .total .xor, some 2, [.val 53, .val 120], [some 2, some 2], none⟩], .ret (some (.val 121))⟩]⟩

def heads2.ops.f_70_28 : Fn :=
  ⟨⟨⟨[6], false⟩, "ops.f_70_28", [], [1], (some 2), [], (some "f_70_28"), none, false, false, false, false, (some 10), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .lt, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 2, .total .eq, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 3, .total .gt, some 3, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 4, .select, some 2, [.val 3, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 5, .select, some 2, [.val 2, .int 1 (some 2), .val 4], [some 3, some 2, some 2], none⟩,
      ⟨some 6, .select, some 2, [.val 1, .int 0 (some 2), .val 5], [some 3, some 2, some 2], none⟩,
      ⟨some 7, .total .ne, some 3, [.val 6, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 8, .total .eq, some 3, [.val 6, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 9, .total .eq, some 3, [.val 6, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 10, .total .or, some 3, [.val 8, .val 9], [some 3, some 3], none⟩,
      ⟨some 11, .total .and, some 3, [.val 7, .val 10], [some 3, some 3], none⟩], .cbr (.val 11) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 12, .total .lt, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 13, .total .eq, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 14, .total .gt, some 3, [.val 0, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 15, .select, some 2, [.val 14, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 16, .select, some 2, [.val 13, .int 1 (some 2), .val 15], [some 3, some 2, some 2], none⟩,
      ⟨some 17, .select, some 2, [.val 12, .int 0 (some 2), .val 16], [some 3, some 2, some 2], none⟩,
      ⟨some 18, .total .ne, some 3, [.val 17, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 19, .total .eq, some 3, [.val 17, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 17, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .total .or, some 3, [.val 19, .val 20], [some 3, some 3], none⟩,
      ⟨some 22, .total .and, some 3, [.val 18, .val 21], [some 3, some 3], none⟩], .cbr (.val 22) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .int 1 (some 2), .val 0, .float .f64 0, .int 1 (some 2)]⟩⟩,
    ⟨[(23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 1), (30, 1), (31, 2), (32, 1), (33, 1), (34, 2)], #[], .br ⟨13, [.val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 33, .val 34]⟩⟩,
    ⟨[], #[], .br ⟨6, [.float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .int 5 (some 2), .val 0, .float .f64 0, .int 1 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 35, .cast .sat, some 2, [.val 0], [some 1], none⟩,
      ⟨some 36, .total .xor, some 2, [.val 35, .int 72 (some 2)], [some 2, some 2], none⟩,
      ⟨some 37, .cast .exact, some 0, [.val 36], [some 2], none⟩,
      ⟨some 38, .total .addWrap, some 0, [.val 37, .int 7082 (some 0)], [some 0, some 0], none⟩,
      ⟨some 39, .cast .exact, some 0, [.val 36], [some 2], none⟩,
      ⟨some 40, .total .xor, some 0, [.val 38, .val 39], [some 0, some 0], none⟩,
      ⟨some 41, .total .mulWrap, some 0, [.val 40, .int 7823 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .cast .wrap, some 2, [.val 41], [some 0], none⟩,
      ⟨some 43, .total .le, some 3, [.val 42, .int 4294960952 (some 2)], [some 2, some 2], none⟩], .cbr (.val 43) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[(44, 1), (45, 1), (46, 1), (47, 1), (48, 1), (49, 1), (50, 1), (51, 1), (52, 2), (53, 1), (54, 1), (55, 2)], #[], .br ⟨3, [.val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55]⟩⟩,
    ⟨[], #[
      ⟨some 56, .cast .wrap, some 2, [.val 41], [some 0], none⟩,
      ⟨some 57, .total .not, some 2, [.val 56], [some 2], none⟩,
      ⟨some 58, .total .and, some 2, [.val 57, .int 7 (some 2)], [some 2, some 2], none⟩], .br ⟨9, [.float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .float .f64 0, .val 58, .val 0, .float .f64 0, .int 1 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 59, .total .shrWrap, some 0, [.val 41, .int 19 (some 0)], [some 0, some 0], none⟩,
      ⟨some 60, .total .xor, some 0, [.val 41, .val 59], [some 0, some 0], none⟩,
      ⟨some 61, .total .mulWrap, some 0, [.val 60, .int 5303 (some 0)], [some 0, some 0], none⟩,
      ⟨some 62, .arith .mul, some 1, [.val 0, .float .f64 4625478292286210048], [some 1, some 1], none⟩,
      ⟨some 63, .total .xor, some 0, [.val 61, .int 7178941837438928733 (some 0)], [some 0, some 0], none⟩,
      ⟨some 64, .cast .wrap, some 2, [.val 61], [some 0], none⟩,
      ⟨some 65, .total .subWrap, some 2, [.int 117 (some 2), .val 64], [some 2, some 2], none⟩,
      ⟨some 66, .total .addWrap, some 0, [.val 61, .val 63], [some 0, some 0], none⟩,
      ⟨some 67, .cast .wrap, some 2, [.val 63], [some 0], none⟩,
      ⟨some 68, .cast .wrap, some 2, [.val 61], [some 0], none⟩,
      ⟨some 69, .total .subWrap, some 2, [.val 67, .val 68], [some 2, some 2], none⟩,
      ⟨some 70, .cast .exact, some 0, [.val 65], [some 2], none⟩,
      ⟨some 71, .total .and, some 0, [.val 70, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 72, .total .shlWrap, some 0, [.val 71, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 73, .total .and, some 0, [.val 61, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 74, .total .shlWrap, some 0, [.val 73, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 75, .cast .exact, some 0, [.val 69], [some 2], none⟩,
      ⟨some 76, .total .shrWrap, some 0, [.val 66, .val 75], [some 0, some 0], none⟩,
      ⟨some 77, .total .xor, some 0, [.val 74, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 78, .cast .wrap, some 2, [.val 76], [some 0], none⟩,
      ⟨some 79, .cast .exact, some 1, [.val 78], [some 2], none⟩,
      ⟨some 80, .total .shrWrap, some 0, [.val 72, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 81, .total .eq, some 3, [.val 80, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 82, .select, some 1, [.val 81, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 83, .total .eq, some 3, [.val 80, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 84, .select, some 1, [.val 83, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 85, .total .eq, some 3, [.val 80, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 86, .select, some 1, [.val 85, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 87, .total .eq, some 3, [.val 80, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 88, .select, some 1, [.val 87, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 89, .total .eq, some 3, [.val 80, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 90, .select, some 1, [.val 89, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 91, .total .eq, some 3, [.val 80, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 92, .select, some 1, [.val 91, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 93, .total .eq, some 3, [.val 80, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 94, .select, some 1, [.val 93, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 95, .total .eq, some 3, [.val 80, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 96, .select, some 1, [.val 95, .val 62, .float .f64 0], [some 3, some 1, some 1], none⟩,
      ⟨some 97, .total .shrWrap, some 0, [.val 77, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 98, .total .eq, some 3, [.val 97, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 99, .select, some 1, [.val 98, .val 79, .val 82], [some 3, some 1, some 1], none⟩,
      ⟨some 100, .total .eq, some 3, [.val 97, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 101, .select, some 1, [.val 100, .val 79, .val 84], [some 3, some 1, some 1], none⟩,
      ⟨some 102, .total .eq, some 3, [.val 97, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 103, .select, some 1, [.val 102, .val 79, .val 86], [some 3, some 1, some 1], none⟩,
      ⟨some 104, .total .eq, some 3, [.val 97, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 105, .select, some 1, [.val 104, .val 79, .val 88], [some 3, some 1, some 1], none⟩,
      ⟨some 106, .total .eq, some 3, [.val 97, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 107, .select, some 1, [.val 106, .val 79, .val 90], [some 3, some 1, some 1], none⟩,
      ⟨some 108, .total .eq, some 3, [.val 97, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 109, .select, some 1, [.val 108, .val 79, .val 92], [some 3, some 1, some 1], none⟩,
      ⟨some 110, .total .eq, some 3, [.val 97, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 111, .select, some 1, [.val 110, .val 79, .val 94], [some 3, some 1, some 1], none⟩,
      ⟨some 112, .total .eq, some 3, [.val 97, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 113, .select, some 1, [.val 112, .val 79, .val 96], [some 3, some 1, some 1], none⟩,
      ⟨some 114, .total .lt, some 3, [.val 99, .val 0], [some 1, some 1], none⟩,
      ⟨some 115, .total .eq, some 3, [.val 99, .val 0], [some 1, some 1], none⟩,
      ⟨some 116, .total .gt, some 3, [.val 99, .val 0], [some 1, some 1], none⟩,
      ⟨some 117, .select, some 2, [.val 116, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 118, .select, some 2, [.val 115, .int 1 (some 2), .val 117], [some 3, some 2, some 2], none⟩,
      ⟨some 119, .select, some 2, [.val 114, .int 0 (some 2), .val 118], [some 3, some 2, some 2], none⟩,
      ⟨some 120, .total .eq, some 3, [.val 119, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 121, .total .eq, some 3, [.val 119, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 122, .total .or, some 3, [.val 120, .val 121], [some 3, some 3], none⟩], .cbr (.val 122) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[(123, 1), (124, 1), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 1), (131, 2), (132, 1), (133, 1), (134, 2)], #[], .br ⟨6, [.val 123, .val 124, .val 125, .val 126, .val 127, .val 128, .val 129, .val 130, .val 131, .val 132, .val 133, .val 134]⟩⟩,
    ⟨[], #[], .br ⟨12, [.val 99, .int 2 (some 2)]⟩⟩,
    ⟨[], #[], .ret (some (.int 4153488144 (some 2)))⟩,
    ⟨[(135, 1), (136, 2)], #[], .br ⟨9, [.val 99, .val 101, .val 103, .val 105, .val 107, .val 109, .val 111, .val 113, .int 0 (some 2), .float .f64 0, .val 135, .val 136]⟩⟩,
    ⟨[(137, 1), (138, 1), (139, 1), (140, 1), (141, 1), (142, 1), (143, 1), (144, 1), (145, 1), (146, 2)], #[
      ⟨some 147, .total .eq, some 3, [.val 146, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 147) ⟨14, []⟩ ⟨15, []⟩⟩,
    ⟨[], #[
      ⟨some 148, .cast .exact, some 0, [.val 31], [some 2], none⟩,
      ⟨some 149, .total .and, some 0, [.val 148, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 150, .total .shlWrap, some 0, [.val 149, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 151, .arith .div, some 1, [.val 32, .float .f64 4661807255979556864], [some 1, some 1], none⟩,
      ⟨some 152, .arith .add, some 1, [.val 151, .val 32], [some 1, some 1], none⟩,
      ⟨some 153, .total .shrWrap, some 0, [.val 150, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 154, .total .eq, some 3, [.val 153, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 155, .select, some 1, [.val 154, .val 152, .val 137], [some 3, some 1, some 1], none⟩,
      ⟨some 156, .total .eq, some 3, [.val 153, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 157, .select, some 1, [.val 156, .val 152, .val 138], [some 3, some 1, some 1], none⟩,
      ⟨some 158, .total .eq, some 3, [.val 153, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 159, .select, some 1, [.val 158, .val 152, .val 139], [some 3, some 1, some 1], none⟩,
      ⟨some 160, .total .eq, some 3, [.val 153, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 161, .select, some 1, [.val 160, .val 152, .val 140], [some 3, some 1, some 1], none⟩,
      ⟨some 162, .total .eq, some 3, [.val 153, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 163, .select, some 1, [.val 162, .val 152, .val 141], [some 3, some 1, some 1], none⟩,
      ⟨some 164, .total .eq, some 3, [.val 153, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 165, .select, some 1, [.val 164, .val 152, .val 142], [some 3, some 1, some 1], none⟩,
      ⟨some 166, .total .eq, some 3, [.val 153, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 167, .select, some 1, [.val 166, .val 152, .val 143], [some 3, some 1, some 1], none⟩,
      ⟨some 168, .total .eq, some 3, [.val 153, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 169, .select, some 1, [.val 168, .val 152, .val 144], [some 3, some 1, some 1], none⟩,
      ⟨some 170, .total .lt, some 3, [.val 155, .val 32], [some 1, some 1], none⟩,
      ⟨some 171, .total .eq, some 3, [.val 155, .val 32], [some 1, some 1], none⟩,
      ⟨some 172, .total .gt, some 3, [.val 155, .val 32], [some 1, some 1], none⟩,
      ⟨some 173, .select, some 2, [.val 172, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 174, .select, some 2, [.val 171, .int 1 (some 2), .val 173], [some 3, some 2, some 2], none⟩,
      ⟨some 175, .select, some 2, [.val 170, .int 0 (some 2), .val 174], [some 3, some 2, some 2], none⟩,
      ⟨some 176, .total .eq, some 3, [.val 175, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 177, .total .eq, some 3, [.val 175, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 178, .total .or, some 3, [.val 176, .val 177], [some 3, some 3], none⟩], .cbr (.val 178) ⟨16, []⟩ ⟨17, []⟩⟩,
    ⟨[], #[
      ⟨some 179, .total .lt, some 3, [.val 145, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 180, .total .eq, some 3, [.val 145, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 181, .total .gt, some 3, [.val 145, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 182, .select, some 2, [.val 181, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 183, .select, some 2, [.val 180, .int 1 (some 2), .val 182], [some 3, some 2, some 2], none⟩,
      ⟨some 184, .select, some 2, [.val 179, .int 0 (some 2), .val 183], [some 3, some 2, some 2], none⟩,
      ⟨some 185, .total .ne, some 3, [.val 184, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 186, .total .eq, some 3, [.val 184, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 187, .total .eq, some 3, [.val 184, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 188, .total .or, some 3, [.val 186, .val 187], [some 3, some 3], none⟩,
      ⟨some 189, .total .and, some 3, [.val 185, .val 188], [some 3, some 3], none⟩], .cbr (.val 189) ⟨18, []⟩ ⟨19, []⟩⟩,
    ⟨[], #[], .br ⟨13, [.val 155, .val 157, .val 159, .val 161, .val 163, .val 165, .val 167, .val 169, .val 155, .int 2 (some 2)]⟩⟩,
    ⟨[], #[], .ret (some (.int 4153488144 (some 2)))⟩,
    ⟨[], #[
      ⟨some 190, .total .lt, some 3, [.val 145, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 191, .total .eq, some 3, [.val 145, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 192, .total .gt, some 3, [.val 145, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 193, .select, some 2, [.val 192, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 194, .select, some 2, [.val 191, .int 1 (some 2), .val 193], [some 3, some 2, some 2], none⟩,
      ⟨some 195, .select, some 2, [.val 190, .int 0 (some 2), .val 194], [some 3, some 2, some 2], none⟩,
      ⟨some 196, .total .ne, some 3, [.val 195, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 197, .total .eq, some 3, [.val 195, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 198, .total .eq, some 3, [.val 195, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 199, .total .or, some 3, [.val 197, .val 198], [some 3, some 3], none⟩,
      ⟨some 200, .total .and, some 3, [.val 196, .val 199], [some 3, some 3], none⟩], .cbr (.val 200) ⟨20, []⟩ ⟨21, []⟩⟩,
    ⟨[], #[], .ret (some (.int 1009351060 (some 2)))⟩,
    ⟨[], #[], .ret (some (.int 3332964272 (some 2)))⟩,
    ⟨[], #[
      ⟨some 201, .cast .sat, some 2, [.val 145], [some 1], none⟩,
      ⟨some 202, .total .xor, some 2, [.val 201, .int 229 (some 2)], [some 2, some 2], none⟩,
      ⟨some 203, .cast .exact, some 0, [.val 202], [some 2], none⟩,
      ⟨some 204, .total .xor, some 0, [.val 203, .int 15564350091967926528 (some 0)], [some 0, some 0], none⟩,
      ⟨some 205, .total .addWrap, some 0, [.val 204, .int 5190 (some 0)], [some 0, some 0], none⟩,
      ⟨some 206, .total .xor, some 0, [.val 205, .int 3885630523839260532 (some 0)], [some 0, some 0], none⟩,
      ⟨some 207, .cast .wrap, some 2, [.val 206], [some 0], none⟩,
      ⟨some 208, .total .mulWrap, some 2, [.int 9237 (some 2), .val 207], [some 2, some 2], none⟩,
      ⟨some 209, .cast .wrap, some 2, [.val 206], [some 0], none⟩,
      ⟨some 210, .total .xor, some 2, [.val 208, .val 209], [some 2, some 2], none⟩], .ret (some (.val 210))⟩]⟩

def heads2 : Module := ⟨heads2.tables, .checked, #[
    some heads2.ops.f_8_6,
    some heads2.ops.f_13_43,
    some heads2.ops.f_17_51,
    some heads2.ops.f_44_27,
    some heads2.ops.f_44_53,
    some heads2.ops.f_45_26,
    some heads2.ops.f_70_28]⟩

abbrev heads2.at.ops.f_8_6 : FnId := 0
abbrev heads2.at.ops.f_13_43 : FnId := 1
abbrev heads2.at.ops.f_17_51 : FnId := 2
abbrev heads2.at.ops.f_44_27 : FnId := 3
abbrev heads2.at.ops.f_44_53 : FnId := 4
abbrev heads2.at.ops.f_45_26 : FnId := 5
abbrev heads2.at.ops.f_70_28 : FnId := 6

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_f_8_6

def old_f_8_6.code : List Slot :=
  [.word 0x1e602018#32, .word 0x5400006a#32, .word 0xd2800003#32, .word 0x14000008#32, .word 0xb26b6be2#32,
    .word 0xb2407fe3#32, .word 0xf2e83de2#32, .word 0x9e67005f#32, .word 0x1e7f2010#32, .word 0x5400004a#32,
    .word 0x1e790003#32, .word 0x2a0103e2#32, .word 0xd2848105#32, .word 0xca000044#32, .word 0xca050063#32,
    .word 0xca040063#32, .word 0xd2830426#32, .word 0x8b030042#32, .word 0xd281f6e5#32, .word 0xca030042#32,
    .word 0xd284a164#32, .word 0xd29e3863#32, .word 0xf2bb76e3#32, .word 0x9b067c42#32, .word 0xf2d4e783#32,
    .word 0xf2e6ee43#32, .word 0xca050042#32, .word 0x9b047c42#32, .word 0x8b020000#32, .word 0xca020002#32,
    .word 0x9b037c42#32, .word 0x4a020020#32, .word 0xd65f03c0#32]

def old_f_8_6.unit : Fn where
  code := old_f_8_6.code
  sig := ⟨[.x, .x, .w], .w, 0, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [0, 64, 1], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (64, .low (.var .x 1)), (1, .low (.var .w 2))], .junk, 0, []⟩⟩,
    ⟨11, [.x, .w, .w], ⟨3, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .junk), (3, .full (.var .w 2))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_8_6.L2c (x0 : BitVec 64) (w1 : BitVec 32) (w3 : BitVec 32) : BitVec 32 :=
  let v5 : BitVec 64 := (w3.setWidth 64 ^^^ 0x2408#64) ^^^ (w1.setWidth 64 ^^^ x0)
  let v10 : BitVec 64 := ((((w1.setWidth 64 + v5) ^^^ v5) * 0x1821#64) ^^^ 0xfb7#64) * 0x250b#64
  let v14 : BitVec 32 := w1 ^^^ (((x0 + v10) ^^^ v10) * 0x3772a73cdbb7f1c3#64).setWidth 32
  v14

def old_f_8_6 (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) : BitVec 32 :=
  let v3 : BitVec 32 := fcmp64 d0 (0#64)
  if (v3 != 0#32) && ((v3 == 1#32) || (v3 == 2#32)) then
    let v4 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
    if (v4 != 0#32) && ((v4 == 1#32) || (v4 == 2#32)) then
      old_f_8_6.L2c x0 w1 (0xffffffff#32)
    else
      let v5 : BitVec 32 := f64_to_u32 d0
      old_f_8_6.L2c x0 w1 v5
  else
    old_f_8_6.L2c x0 w1 (0#32)

def old_f_8_6.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_8_6.code fun _ => 0

lift_check old_f_8_6

theorem old_f_8_6.correct (img : Mem) (base : BitVec 64) (hl : old_f_8_6.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) (h2 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_8_6 x0 d0 w1 ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_8_6.meets hl) [.x x0, .x d0, .w w1] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

stave_check old_f_8_6 Ir.Code.heads2.at.ops.f_8_6

theorem old_f_8_6.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_8_6.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) (h2 : (gpr s 1).setWidth 32 = w1) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_8_6 x0 d0 w1 ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_8_6 [A64Stave.U x0, A64Stave.F64 d0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U (old_f_8_6 x0 d0 w1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_8_6.same W hf hl) [.x x0, .x d0, .w w1] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

theorem old_f_8_6.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_8_6.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) (h2 : (gpr s 1).setWidth 32 = w1) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_8_6 [A64Stave.U x0, A64Stave.F64 d0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_f_8_6.joined W hf hl hp x0 d0 w1 h0 h1 h2⟩

#print axioms old_f_8_6.joined
#print axioms old_f_8_6.bytes_ir

end old_f_8_6

section old_f_13_43

def old_f_13_43.code : List Slot :=
  [.word 0xa9bc7bfd#32, .word 0x32180805#32, .word 0x2a2503e5#32, .word 0x720008a7#32, .word 0x910003fd#32,
    .word 0x1132b0e6#32, .word 0xa90153f3#32, .word 0x2a0003f3#32, .word 0xa9027fff#32, .word 0xaa0303e0#32,
    .word 0xd2804028#32, .word 0xd2800863#32, .word 0x9a831024#32, .word 0x6b1300df#32, .word 0x54000180#32,
    .word 0x8b000023#32, .word 0x8b020022#32, .word 0xb2400063#32, .word 0x2a0703e6#32, .word 0xd2800668#32,
    .word 0x9ac30842#32, .word 0xca060042#32, .word 0xca040042#32, .word 0xd37ae443#32, .word 0xcb020063#32,
    .word 0x8b031442#32, .word 0xd2833f46#32, .word 0xd28234e4#32, .word 0xd37e00a5#32, .word 0x910083e3#32,
    .word 0x9b041824#32, .word 0xb2400026#32, .word 0xd2c20001#32, .word 0xb8256867#32, .word 0xf2e80861#32,
    .word 0x9e670020#32, .word 0x2a1303e1#32, .word 0x9ac60894#32, .word 0xb94023e3#32, .word 0x8b020062#32,
    .word 0xca080294#32, .word 0xca020294#32, .call 0, .word 0x5284ce61#32, .word 0xa010273#32,
    .word 0x8b334293#32, .word 0x4a130000#32, .word 0xa94153f3#32, .word 0xa8c47bfd#32, .word 0xd65f03c0#32]

def old_f_13_43.unit : Fn where
  code := old_f_13_43.code
  sig := ⟨[.w, .x, .x, .x], .w, 64, [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 32
  size := 32
  heads := [
    ⟨0, [.w, .x, .x, .x], ⟨4, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .full (.var .x 3))], .junk, 64, []⟩⟩,
    ⟨26, [.x, .x, .x, .w, .w, .w, .w], ⟨7, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .junk), (4, .junk), (5, .full (.var .w 3)), (6, .junk), (7, .full (.var .w 4)), (8, .full (.var .w 5)), (19, .full (.var .w 6)), (29, .junk)], .junk, 0, [⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨old_f_8_6.unit.sig, true⟩]

def old_f_13_43.L68 (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (w5 : BitVec 32) (w7 : BitVec 32) (w8 : BitVec 32) (w19 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  st32 32 m ((w5.setWidth 64 &&& 1#64) <<< 2) w7 >>= fun (m : Mem) =>
  ld32 m (0#64) >>= fun (v11 : BitVec 32) =>
  let v13 : BitVec 64 := ((0x19fa#64 + (x1 * 0x11a7#64)) / (x1 ||| 1#64)) ^^^ w8.setWidth 64
  let v15 : BitVec 32 := old_f_8_6 x0 (0x4043100000000000#64) w19
  let v17 : BitVec 64 := (v13 ^^^ (v11.setWidth 64 + x2)) + (w19 &&& 0x2673#32).setWidth 64
  some (v15 ^^^ v17.setWidth 32)

def old_f_13_43.start (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v5 : BitVec 32 := ~~~(w0 ||| 0x700#32)
  let v6 : BitVec 32 := v5 &&& 7#32
  st64 32 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (8#64) (0#64) >>= fun (m : Mem) =>
  let v8 : BitVec 64 := if v6 != 0#32 then x1 else 0x43#64
  if (v6 + 0xcac#32) == w0 then
    old_f_13_43.L68 x3 x1 x2 v5 v6 (0x201#32) w0 m
  else
    let v14 : BitVec 64 := (((x1 + x2) / ((x1 + x3) ||| 1#64)) ^^^ v6.setWidth 64) ^^^ v8
    old_f_13_43.L68 x3 x1 (v14 + (((v14 <<< 6) - v14) <<< 5)) v5 v6 (0x33#32) w0 m

def old_f_13_43 (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) : Option (BitVec 32) :=
  old_f_13_43.start w0 x1 x2 x3 noMem

def old_f_13_43.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base old_f_13_43.code (fun k => [c0].getD k 0) ∧
    old_f_8_6.Loaded img c0

lift_check old_f_13_43 old_f_8_6

theorem old_f_13_43.correct (img : Mem) (base : BitVec 64) (hl : old_f_13_43.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) (h3 : gpr s 3 = x3) :
    ∀ r, old_f_13_43 w0 x1 x2 x3 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_13_43.meets hl) [.w w0, .x x1, .x x2, .x x3] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1

stave_check old_f_13_43 Ir.Code.heads2.at.ops.f_13_43 (old_f_8_6 Ir.Code.heads2.at.ops.f_8_6)

theorem old_f_13_43.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_13_43.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (w0 : BitVec 32) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) (h3 : gpr s 3 = x3) :
    ∀ r, old_f_13_43 w0 x1 x2 x3 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_13_43 [A64Stave.U w0, A64Stave.U x1, A64Stave.U x2, A64Stave.U x3] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_13_43.same W hf hl) [.w w0, .x x1, .x x2, .x x3] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1

#print axioms old_f_13_43.joined

end old_f_13_43

section old_f_17_51

def old_f_17_51.code : List Slot :=
  [.word 0x1e602018#32, .word 0x5400010a#32, .word 0x52802dc1#32, .word 0x4a010001#32, .word 0x528283e2#32,
    .word 0xd2830b83#32, .word 0x9ba28c21#32, .word 0x4a010000#32, .word 0xd65f03c0#32, .word 0xb26b6be1#32,
    .word 0xf2e83de1#32, .word 0x9e67003f#32, .word 0x1e7f2010#32, .word 0x5400016a#32, .word 0x1e790002#32,
    .word 0x52802dc5#32, .word 0x528283e3#32, .word 0xd2830b84#32, .word 0x4a020001#32, .word 0x4a050021#32,
    .word 0x9ba39021#32, .word 0xca020021#32, .word 0x4a010000#32, .word 0xd65f03c0#32, .word 0x12802dc1#32,
    .word 0x4a010001#32, .word 0x528283e2#32, .word 0xd2830b83#32, .word 0x9ba28c21#32, .word 0xd2407c21#32,
    .word 0x4a010000#32, .word 0xd65f03c0#32]

def old_f_17_51.unit : Fn where
  code := old_f_17_51.code
  sig := ⟨[.x, .w], .w, 0, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 0], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(64, .low (.var .x 0)), (0, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_f_17_51 (d0 : BitVec 64) (w0 : BitVec 32) : BitVec 32 :=
  let v2 : BitVec 32 := fcmp64 d0 (0#64)
  if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then
    let v3 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
    if (v3 != 0#32) && ((v3 == 1#32) || (v3 == 2#32)) then
      let v6 : BitVec 64 := (0x185c#64 - ((w0 ^^^ 0xfffffe91#32).setWidth 64 * 0x141f#64)) ^^^ 0xffffffff#64
      w0 ^^^ v6.setWidth 32
    else
      let v4 : BitVec 32 := f64_to_u32 d0
      let v7 : BitVec 64 := 0x185c#64 - (((w0 ^^^ v4) ^^^ 0x16e#32).setWidth 64 * 0x141f#64)
      w0 ^^^ (v7 ^^^ v4.setWidth 64).setWidth 32
  else
    let v5 : BitVec 32 := w0 ^^^ (0x185c#64 - ((w0 ^^^ 0x16e#32).setWidth 64 * 0x141f#64)).setWidth 32
    v5

def old_f_17_51.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_17_51.code fun _ => 0

lift_check old_f_17_51

theorem old_f_17_51.correct (img : Mem) (base : BitVec 64) (hl : old_f_17_51.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (w0 : BitVec 32) (h0 : low64 s 0 = d0) (h1 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_17_51 d0 w0 ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_17_51.meets hl) [.x d0, .w w0] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_f_17_51 Ir.Code.heads2.at.ops.f_17_51

theorem old_f_17_51.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_17_51.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (w0 : BitVec 32) (h0 : low64 s 0 = d0) (h1 : (gpr s 0).setWidth 32 = w0) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_17_51 d0 w0 ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_17_51 [A64Stave.F64 d0, A64Stave.U w0] m
      fun v n => v = some (A64Stave.U (old_f_17_51 d0 w0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_17_51.same W hf hl) [.x d0, .w w0] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_f_17_51.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_17_51.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (w0 : BitVec 32) (h0 : low64 s 0 = d0) (h1 : (gpr s 0).setWidth 32 = w0) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_17_51 [A64Stave.F64 d0, A64Stave.U w0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_f_17_51.joined W hf hl hp d0 w0 h0 h1⟩

#print axioms old_f_17_51.joined
#print axioms old_f_17_51.bytes_ir

end old_f_17_51

section old_f_44_27

def old_f_44_27.code : List Slot :=
  [.word 0x4a010003#32, .word 0x5281cf20#32, .word 0x4a000063#32, .word 0xca020063#32, .word 0x91017c60#32,
    .word 0xeb02001f#32, .word 0x540002c8#32, .word 0xaa2203e4#32, .word 0xd2d80000#32, .word 0xf2e80720#32,
    .word 0x9e67001d#32, .word 0x1e63009f#32, .word 0xd2ce3400#32, .word 0xf2e81820#32, .word 0x9e67001e#32,
    .word 0xd10203ff#32, .word 0xd37d0c40#32, .word 0x2a0403e3#32, .word 0x1e7d0bff#32, .word 0xa9007fff#32,
    .word 0x1e7e1bff#32, .word 0xfc206bff#32, .word 0xfd4003ff#32, .word 0x1e6023f8#32, .word 0x540000ca#32,
    .word 0x4a030020#32, .word 0x910203ff#32, .word 0xd65f03c0#32, .word 0x4a030020#32, .word 0xd65f03c0#32,
    .word 0xb26b6be0#32, .word 0x2a0203e3#32, .word 0xf2e83de0#32, .word 0x9e67001e#32, .word 0x1e7e23f0#32,
    .word 0x54fffeca#32, .word 0x1e7903e3#32, .word 0x910203ff#32, .word 0x4a040063#32, .word 0x4a030020#32,
    .word 0xd65f03c0#32]

def old_f_44_27.unit : Fn where
  code := old_f_44_27.code
  sig := ⟨[.w, .w, .x], .w, 128, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 128
  heads := [
    ⟨0, [.w, .w, .x], ⟨3, [(0, .low (.var .w 0)), (1, .low (.var .w 1)), (2, .full (.var .x 2))], .junk, 128, []⟩⟩]
  callees := []

def old_f_44_27.start (w0 : BitVec 32) (w1 : BitVec 32) (x2 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v5 : BitVec 64 := ((w0 ^^^ w1) ^^^ 0xe79#32).setWidth 64 ^^^ x2
  if x2.ult (v5 + 0x5f#64) then
    some (w1 ^^^ v5.setWidth 32)
  else
    let v7 : BitVec 64 := ~~~x2
    let v8 : BitVec 64 := f64_of_u32 (v7.setWidth 32)
    let v11 : BitVec 64 := fmul64 v8 (0x4039c00000000000#64)
    st64 128 m (0#64) (0#64) >>= fun (m : Mem) =>
    st64 128 m (8#64) (0#64) >>= fun (m : Mem) =>
    let v12 : BitVec 64 := fdiv64 v11 (0x40c171a000000000#64)
    st64 128 m ((x2 &&& 0xf#64) <<< 3) v12 >>= fun (m : Mem) =>
    ld64 m (0#64) >>= fun (v13 : BitVec 64) =>
    let v14 : BitVec 32 := fcmp64 v13 (0#64)
    if (v14 != 0#32) && ((v14 == 1#32) || (v14 == 2#32)) then
      let v16 : BitVec 32 := fcmp64 v13 (0x41efffffffe00000#64)
      if (v16 != 0#32) && ((v16 == 1#32) || (v16 == 2#32)) then
        some (w1 ^^^ x2.setWidth 32)
      else
        let v17 : BitVec 32 := f64_to_u32 v13
        some (w1 ^^^ (v17 ^^^ v7.setWidth 32))
    else
      some (w1 ^^^ v7.setWidth 32)

def old_f_44_27 (w0 : BitVec 32) (w1 : BitVec 32) (x2 : BitVec 64) : Option (BitVec 32) :=
  old_f_44_27.start w0 w1 x2 noMem

def old_f_44_27.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_44_27.code fun _ => 0

lift_check old_f_44_27

theorem old_f_44_27.correct (img : Mem) (base : BitVec 64) (hl : old_f_44_27.Loaded img base) (s : State)
    (hp : Pre img base 128 s) (w0 : BitVec 32) (w1 : BitVec 32) (x2 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) :
    ∀ r, old_f_44_27 w0 w1 x2 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 128 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_44_27.meets hl) [.w w0, .w w1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩).1

stave_check old_f_44_27 Ir.Code.heads2.at.ops.f_44_27

theorem old_f_44_27.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_44_27.Loaded img base) {s : State}
    (hp : Pre img base 128 s) (w0 : BitVec 32) (w1 : BitVec 32) (x2 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) :
    ∀ r, old_f_44_27 w0 w1 x2 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 128 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_44_27 [A64Stave.U w0, A64Stave.U w1, A64Stave.U x2] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_44_27.same W hf hl) [.w w0, .w w1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩).1

#print axioms old_f_44_27.joined

end old_f_44_27

section old_f_44_53

def old_f_44_53.code : List Slot :=
  [.word 0x1e602018#32, .word 0x540001ca#32, .word 0xd2d40000#32, .word 0xf2e81380#32, .word 0x9e67001f#32,
    .word 0x1e7f081f#32, .word 0x1e7f2000#32, .word 0x540004e0#32, .word 0xd2d3bf41#32, .word 0x1283bd60#32,
    .word 0xf2ec6a01#32, .word 0xb010000#32, .word 0x5280c2a1#32, .word 0x4a210000#32, .word 0xd65f03c0#32,
    .word 0xb26b6be0#32, .word 0xf2e83de0#32, .word 0x9e67001f#32, .word 0x1e7f2010#32, .word 0x5400040a#32,
    .word 0xd2d40000#32, .word 0x1e790001#32, .word 0xf2e81380#32, .word 0x9e67001f#32, .word 0xd294f2a0#32,
    .word 0x1e7f081f#32, .word 0xf2ba5f80#32, .word 0xf2d3bf40#32, .word 0xf2ec6a00#32, .word 0xca000021#32,
    .word 0x2a0103e0#32, .word 0x1e6023e0#32, .word 0x54000200#32, .word 0x5284bdc0#32, .word 0x2a010000#32,
    .word 0x1ac12400#32, .word 0x72000800#32, .word 0x54000060#32, .word 0xd2d3bf41#32, .word 0xf2ec6a01#32,
    .word 0x1283be42#32, .word 0xb020000#32, .word 0xb010000#32, .word 0x5280c2a1#32, .word 0x4a210000#32,
    .word 0xd65f03c0#32, .word 0x5294f2a0#32, .word 0x72ba5f80#32, .word 0x12817301#32, .word 0xa010000#32,
    .word 0xd65f03c0#32, .word 0xd2d40000#32, .word 0xf2e81380#32, .word 0x9e67001f#32, .word 0x1e7f081f#32,
    .word 0x1e7f2000#32, .word 0x54fffa01#32, .word 0x528b0d40#32, .word 0x72a5a060#32, .word 0x17fffff5#32]

def old_f_44_53.unit : Fn where
  code := old_f_44_53.code
  sig := ⟨[.x], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩,
    ⟨8, [], ⟨0, [(0, .junk)] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_44_53.L20 : BitVec 32 :=
  0x1bfe#32

def old_f_44_53 (d0 : BitVec 64) : BitVec 32 :=
  let v1 : BitVec 32 := fcmp64 d0 (0#64)
  if (v1 != 0#32) && ((v1 == 1#32) || (v1 == 2#32)) then
    let v2 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
    if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then
      let v3 : BitVec 64 := fmul64 d0 (0x409ca00000000000#64)
      let v4 : BitVec 32 := fcmp64 d0 v3
      if (v4 == 0#32) || (v4 != 1#32) then
        old_f_44_53.L20
      else
        0x2d035062#32
    else
      let v3 : BitVec 32 := f64_to_u32 d0
      let v4 : BitVec 64 := fmul64 d0 (0x409ca00000000000#64)
      let v5 : BitVec 64 := v3.setWidth 64 ^^^ 0x63509dfad2fca795#64
      let v7 : BitVec 32 := fcmp64 v4 d0
      if (v7 != 0#32) && (v7 == 1#32) then
        v5.setWidth 32 &&& 0xfffff467#32
      else
        let v9 : BitVec 32 := (0x25ee#32 ||| v5.setWidth 32) >>> ((v5.setWidth 32).toNat % 32)
        let v10 : BitVec 32 := v9 &&& 7#32
        if v10 == 0#32 then
          ((v10 + 0xffffe20d#32) + v5.setWidth 32) ^^^ (~~~(0x615#32))
        else
          ((v10 + 0xffffe20d#32) + 0#32) ^^^ (~~~(0x615#32))
  else
    let v2 : BitVec 64 := fmul64 d0 (0x409ca00000000000#64)
    let v3 : BitVec 32 := fcmp64 d0 v2
    if (v3 != 0#32) && (v3 == 1#32) then
      0xd2fca405#32
    else
      old_f_44_53.L20

def old_f_44_53.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_44_53.code fun _ => 0

lift_check old_f_44_53

theorem old_f_44_53.correct (img : Mem) (base : BitVec 64) (hl : old_f_44_53.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_44_53 d0 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_44_53.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_f_44_53 Ir.Code.heads2.at.ops.f_44_53

theorem old_f_44_53.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_44_53.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_44_53 d0 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_44_53 [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U (old_f_44_53 d0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_44_53.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_f_44_53.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_44_53.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_44_53 [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_f_44_53.joined W hf hl hp d0 h0⟩

#print axioms old_f_44_53.joined
#print axioms old_f_44_53.bytes_ir

end old_f_44_53

section old_f_45_26

def old_f_45_26.code : List Slot :=
  [.word 0xa9b87bfd#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0xa9025bf5#32, .word 0xaa0003f6#32,
    .word 0x2a0103e0#32, .word 0xa90363f7#32, .word 0x2a0103f7#32, .word 0xca020014#32, .word 0xa90573fb#32,
    .word 0xaa0203f5#32, .word 0xd34e42fb#32, .word 0xf9003fe0#32, .word 0xd283bee0#32, .word 0xca0002c0#32,
    .word 0xca000294#32, .word 0x340003db#32, .word 0xd29da7bc#32, .word 0xeb0202df#32, .word 0xf2abe7bc#32,
    .word 0xd2dc0000#32, .word 0xf2d5287c#32, .word 0xb1b0038#32, .word 0xa9046bf9#32, .word 0x1a9f87f9#32,
    .word 0xf2e80a80#32, .word 0x52800013#32, .word 0xf2e86bdc#32, .word 0x5280069a#32, .word 0xfd0033ef#32,
    .word 0x9e67000f#32, .word 0xd503201f#32, .word 0x7100033f#32, .word 0x8b1c0281#32, .word 0x1e6041e0#32,
    .word 0x2a1803e0#32, .word 0xfa550020#32, .word 0x54000082#32, .call 0, .word 0x1ac02340#32,
    .word 0x8b204294#32, .word 0x11000673#32, .word 0x6b13037f#32, .word 0x54fffea1#32, .word 0xa9446bf9#32,
    .word 0xfd4033ef#32, .word 0x1e6302de#32, .word 0xd2d80000#32, .word 0xf2e80900#32, .word 0x9e67001f#32,
    .word 0x1e7f2bdf#32, .word 0x1e7f23c0#32, .word 0x540004a0#32, .word 0xd2de0000#32, .word 0xf2e80aa0#32,
    .word 0x9e67001f#32, .word 0x1e7f2bdf#32, .word 0x1e7f23d0#32, .word 0x540003ea#32, .word 0xca550ec3#32,
    .word 0xaa3603f6#32, .word 0xd2831961#32, .word 0xd2921be4#32, .word 0x8b030860#32, .word 0xd369a2d6#32,
    .word 0x8b0102c2#32, .word 0x8b1602a1#32, .word 0x8b000460#32, .word 0xf2bb7ac4#32, .word 0xf2d4d7c4#32,
    .word 0x8b001000#32, .word 0xf2e2e9e4#32, .word 0xa94153f3#32, .word 0x8b000c60#32, .word 0xcb160003#32,
    .word 0x9ac026b5#32, .word 0xca030040#32, .word 0xf9403fe2#32, .word 0xa94573fb#32, .word 0x8a0202b5#32,
    .word 0x8b150000#32, .word 0xca000020#32, .word 0x9b047c00#32, .word 0xca0002d6#32, .word 0x4a1602e0#32,
    .word 0xa9425bf5#32, .word 0xa94363f7#32, .word 0xa8c87bfd#32, .word 0xd65f03c0#32, .word 0xa94153f3#32,
    .word 0x52848dc0#32, .word 0xa94363f7#32, .word 0x4a160000#32, .word 0xa9425bf5#32, .word 0xa94573fb#32,
    .word 0xa8c87bfd#32, .word 0xd65f03c0#32]

def old_f_45_26.unit : Fn where
  code := old_f_45_26.code
  sig := ⟨[.x, .w, .x], .w, 128, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w, .x], ⟨3, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .full (.var .x 2))], .junk, 128, []⟩⟩,
    ⟨32, [.w, .x, .x, .x, .w, .w, .w, .x, .x, .w], ⟨10, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (19, .full (.var .w 0)), (20, .full (.var .x 1)), (21, .full (.var .x 2)), (22, .full (.var .x 3)), (23, .full (.var .w 4)), (24, .full (.var .w 5)), (25, .full (.var .w 6)), (26, .full (.lit 52)), (27, .full (.var .x 7)), (28, .full (.lit 4854503555177770301)), (29, .junk), (30, .junk), (79, .low (.var .x 8))] ++ scratchD, .junk, 0, [⟨96, .x, .init 79⟩, ⟨72, .x, .init 26⟩, ⟨64, .x, .init 25⟩, ⟨120, .x, .full (.var .w 9)⟩, ⟨88, .x, .init 28⟩, ⟨80, .x, .init 27⟩, ⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨41, [.w, .x, .x, .x, .w, .w, .w, .x, .x, .w], ⟨10, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (19, .full (.var .w 0)), (20, .full (.var .x 1)), (21, .full (.var .x 2)), (22, .full (.var .x 3)), (23, .full (.var .w 4)), (24, .full (.var .w 5)), (25, .full (.var .w 6)), (26, .full (.lit 52)), (27, .full (.var .x 7)), (28, .full (.lit 4854503555177770301)), (29, .junk), (30, .junk), (79, .low (.var .x 8))] ++ scratchD, .junk, 0, [⟨96, .x, .init 79⟩, ⟨72, .x, .init 26⟩, ⟨64, .x, .init 25⟩, ⟨120, .x, .full (.var .w 9)⟩, ⟨88, .x, .init 28⟩, ⟨80, .x, .init 27⟩, ⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨46, [.x, .x, .w, .w], ⟨4, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (19, .junk), (20, .junk), (21, .full (.var .x 0)), (22, .full (.var .x 1)), (23, .full (.var .w 2)), (24, .junk), (27, .junk), (28, .junk), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨120, .x, .full (.var .w 3)⟩, ⟨88, .x, .init 28⟩, ⟨80, .x, .init 27⟩, ⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨89, [.x, .w], ⟨2, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (19, .junk), (20, .junk), (21, .junk), (22, .full (.var .x 0)), (23, .junk), (24, .junk), (27, .junk), (28, .junk), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨120, .x, .full (.var .w 1)⟩, ⟨88, .x, .init 28⟩, ⟨80, .x, .init 27⟩, ⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨old_f_17_51.unit.sig, true⟩]

def old_f_45_26.L164 (x22 : BitVec 64) (s120 : BitVec 32) : Option (BitVec 32) :=
  some (0x246e#32 ^^^ x22.setWidth 32)

def old_f_45_26.Lb8 (x21 : BitVec 64) (x22 : BitVec 64) (w23 : BitVec 32) (s120 : BitVec 32) : Option (BitVec 32) :=
  let v4 : BitVec 64 := f64_of_u32 (x22.setWidth 32)
  let v5 : BitVec 64 := fadd64 v4 (0x4048c00000000000#64)
  let v6 : BitVec 32 := fcmp64 v4 v5
  if (v6 != 0#32) && (v6 == 1#32) then
    old_f_45_26.L164 x22 s120
  else
    let v7 : BitVec 64 := fadd64 v4 (0x4055f00000000000#64)
    let v8 : BitVec 32 := fcmp64 v4 v7
    if (v8 != 0#32) && ((v8 == 1#32) || (v8 == 2#32)) then
      old_f_45_26.L164 x22 s120
    else
      let v9 : BitVec 64 := x22 ^^^ (x21 >>> 3)
      let v12 : BitVec 64 := (~~~x22) <<< 23
      let v15 : BitVec 64 := v9 + ((v9 + (v9 <<< 2)) <<< 1)
      let v17 : BitVec 64 := v9 + ((v15 + (v15 <<< 4)) <<< 3)
      let v22 : BitVec 64 := ((v12 + 0x18cb#64) ^^^ (v17 - v12)) + ((x21 >>> (v17.toNat % 64)) &&& s120.setWidth 64)
      let v26 : BitVec 32 := w23 ^^^ (v12 ^^^ (((x21 + v12) ^^^ v22) * 0x174fa6bedbd690df#64)).setWidth 32
      some v26

mutual

def old_f_45_26.L80 (w19 : BitVec 32) (x20 : BitVec 64) (x21 : BitVec 64) (x22 : BitVec 64) (w23 : BitVec 32) (w24 : BitVec 32) (w25 : BitVec 32) (x27 : BitVec 64) (d15 : BitVec 64) (s120 : BitVec 32) : Option (BitVec 32) :=
  if (w25 == 0#32) && (x21.ule (x20 + 0x435ea9435f3ded3d#64)) then
    old_f_45_26.La4 w19 x20 x21 x22 w23 w24 w25 x27 d15 s120
  else
    let v11 : BitVec 32 := old_f_17_51 d15 w24
    old_f_45_26.La4 w19 (x20 + (0x34#32 <<< (v11.toNat % 32)).setWidth 64) x21 x22 w23 w24 w25 x27 d15 s120
partial_fixpoint

def old_f_45_26.La4 (w19 : BitVec 32) (x20 : BitVec 64) (x21 : BitVec 64) (x22 : BitVec 64) (w23 : BitVec 32) (w24 : BitVec 32) (w25 : BitVec 32) (x27 : BitVec 64) (d15 : BitVec 64) (s120 : BitVec 32) : Option (BitVec 32) :=
  let v10 : BitVec 32 := w19 + 1#32
  if x27.setWidth 32 != v10 then
    old_f_45_26.L80 v10 x20 x21 x22 w23 w24 w25 x27 d15 s120
  else
    old_f_45_26.Lb8 x21 x22 w23 s120
partial_fixpoint

end

def old_f_45_26 (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) : Option (BitVec 32) :=
  let v4 : BitVec 64 := (w1.setWidth 64 >>> 14) &&& 7#64
  if v4.setWidth 32 == 0#32 then
    old_f_45_26.Lb8 x2 x0 w1 w1
  else
    let v8 : BitVec 32 := if x2.ult x0 then 0#32 else 1#32
    old_f_45_26.L80 (0#32) ((w1.setWidth 64 ^^^ x2) ^^^ (x0 ^^^ 0x1df7#64)) x2 x0 w1 (w1 + v4.setWidth 32) v8 v4 (0x4054e00000000000#64) w1

def old_f_45_26.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base old_f_45_26.code (fun k => [c0].getD k 0) ∧
    old_f_17_51.Loaded img c0

lift_check old_f_45_26 old_f_17_51

theorem old_f_45_26.correct (img : Mem) (base : BitVec 64) (hl : old_f_45_26.Loaded img base) (s : State)
    (hp : Pre img base 128 s) (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) :
    (∀ r, old_f_45_26 x0 w1 x2 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 128 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_45_26 x0 w1 x2 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_45_26.meets hl) [.x x0, .w w1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

stave_check old_f_45_26 Ir.Code.heads2.at.ops.f_45_26 (old_f_17_51 Ir.Code.heads2.at.ops.f_17_51)

theorem old_f_45_26.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_45_26.Loaded img base) {s : State}
    (hp : Pre img base 128 s) (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) :
    (∀ r, old_f_45_26 x0 w1 x2 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 128 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_45_26 [A64Stave.U x0, A64Stave.U w1, A64Stave.U x2] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∧
    (old_f_45_26 x0 w1 x2 = none → (∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_45_26 [A64Stave.U x0, A64Stave.U w1, A64Stave.U x2] m) := by
  have h := A64Stave.joined_F (old_f_45_26.same W hf hl) [.x x0, .w w1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

theorem old_f_45_26.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_45_26.Loaded img base) {s : State}
    (hp : Pre img base 128 s) (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) :
    (∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 128 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_45_26 [A64Stave.U x0, A64Stave.U w1, A64Stave.U x2] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∨
    ((∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_45_26 [A64Stave.U x0, A64Stave.U w1, A64Stave.U x2] m) := by
  kernel_exact A64Stave.bytes_ir_F (old_f_45_26.same W hf hl) [.x x0, .w w1, .x x2] hp rfl ⟨h0, h1, h2, trivial⟩ rfl

#print axioms old_f_45_26.joined
#print axioms old_f_45_26.bytes_ir

end old_f_45_26

section old_f_70_28

def old_f_70_28.code : List Slot :=
  [.word 0x1e602018#32, .word 0xd10103ff#32, .word 0x5400024a#32, .word 0x52800020#32, .word 0x910003e3#32,
    .word 0xa9007fff#32, .word 0xd2c22001#32, .word 0xf2e81641#32, .word 0x9e67003f#32, .word 0xd37d0800#32,
    .word 0x1e7f181f#32, .word 0x1e602bff#32, .word 0xfc20687f#32, .word 0xfd4003ff#32, .word 0x1e6023f0#32,
    .word 0x54000649#32, .word 0x52866200#32, .word 0x72bef220#32, .word 0x910103ff#32, .word 0xd65f03c0#32,
    .word 0xb26b6be0#32, .word 0xf2e83de0#32, .word 0x9e67001f#32, .word 0x1e7f2010#32, .word 0x5400098a#32,
    .word 0x1e790001#32, .word 0x52800900#32, .word 0xd2837545#32, .word 0xd283d1e4#32, .word 0xa9007fff#32,
    .word 0x910003e3#32, .word 0x128318e2#32, .word 0x4a000021#32, .word 0x8b050020#32, .word 0xca010000#32,
    .word 0x9b047c00#32, .word 0x6b02001f#32, .word 0x54000829#32, .word 0xca404c00#32, .word 0xd28296e4#32,
    .word 0xd298eba1#32, .word 0x1e66301f#32, .word 0xf2b87781#32, .word 0x52800ea2#32, .word 0x9b047c00#32,
    .word 0xf2d73201#32, .word 0xf2ec7401#32, .word 0x1e7f081f#32, .word 0xca010001#32, .word 0x4b000042#32,
    .word 0x8b010004#32, .word 0x4b000021#32, .word 0xd37d0842#32, .word 0xd37d0800#32, .word 0x9ac12481#32,
    .word 0xd27b0000#32, .word 0x1e63003e#32, .word 0xfc226bff#32, .word 0xfc206bfe#32, .word 0xfd4003ff#32,
    .word 0x1e6023f0#32, .word 0x54000089#32, .word 0x52866200#32, .word 0x72bef220#32, .word 0x17ffffd2#32,
    .word 0x1e6023f8#32, .word 0x540000aa#32, .word 0x528f3280#32, .word 0x910103ff#32, .word 0x72a78520#32,
    .word 0xd65f03c0#32, .word 0xb26b6be0#32, .word 0xf2e83de0#32, .word 0x9e67001e#32, .word 0x1e7e23f0#32,
    .word 0x540002aa#32, .word 0x1e7903e1#32, .word 0xd2822003#32, .word 0xf2bef223#32, .word 0x52801ca4#32,
    .word 0xf2d5be23#32, .word 0xd294ee82#32, .word 0xf2faffe3#32, .word 0xf2bbbb42#32, .word 0xf2d10be2#32,
    .word 0x528482a0#32, .word 0x4a040021#32, .word 0xf2e6bd82#32, .word 0xca030021#32, .word 0xd28288c3#32,
    .word 0x8b030021#32, .word 0x910103ff#32, .word 0xca020021#32, .word 0x1b017c00#32, .word 0x4a010000#32,
    .word 0xd65f03c0#32, .word 0x529ff600#32, .word 0x910103ff#32, .word 0x72b8d500#32, .word 0xd65f03c0#32,
    .word 0x528000a0#32, .word 0x17ffff9f#32, .word 0x2a2003e0#32, .word 0x12000800#32, .word 0x17ffff9e#32]

def old_f_70_28.unit : Fn where
  code := old_f_70_28.code
  sig := ⟨[.x], .w, 64, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [64], false⟩
  lo := 0
  size := 64
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 64, []⟩⟩,
    ⟨6, [.w, .x], ⟨2, [(0, .full (.var .w 0)), (1, .junk), (2, .junk), (3, .frame 0), (4, .junk), (5, .junk), (64, .low (.var .x 1))] ++ scratchD, .junk, 0, []⟩⟩,
    ⟨65, [.x], ⟨1, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (5, .junk), (95, .low (.var .x 0))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_70_28.L104 (d31 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v1 : BitVec 32 := fcmp64 d31 (0#64)
  if (v1 != 0#32) && ((v1 == 1#32) || (v1 == 2#32)) then
    let v2 : BitVec 32 := fcmp64 d31 (0x41efffffffe00000#64)
    if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then
      some (0xc6a8ffb0#32)
    else
      let v3 : BitVec 32 := f64_to_u32 d31
      let v6 : BitVec 64 := ((v3 ^^^ 0xe5#32).setWidth 64 ^^^ 0xd7ffadf1f7911100#64) + 0x1446#64
      let v7 : BitVec 64 := v6 ^^^ 0x35ec885fdddaa774#64
      some ((0x2415#32 * v7.setWidth 32) ^^^ v7.setWidth 32)
  else
    some (0x3c297994#32)

def old_f_70_28.L18 (w0 : BitVec 32) (d0 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v3 : BitVec 64 := fdiv64 d0 (0x40b2110000000000#64)
  let v4 : BitVec 64 := fadd64 v3 d0
  st64 64 m ((w0.setWidth 64 &&& 7#64) <<< 3) v4 >>= fun (m : Mem) =>
  ld64 m (0#64) >>= fun (v5 : BitVec 64) =>
  let v6 : BitVec 32 := fcmp64 v5 d0
  if (v6 == 0#32) || (v6 == 1#32) then
    old_f_70_28.L104 v5 m
  else
    some (0xf7913310#32)

def old_f_70_28.start (d0 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v1 : BitVec 32 := fcmp64 d0 (0#64)
  if (v1 != 0#32) && ((v1 == 1#32) || (v1 == 2#32)) then
    let v2 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
    if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then
      st64 64 m (0#64) (0#64) >>= fun (m : Mem) =>
      st64 64 m (8#64) (0#64) >>= fun (m : Mem) =>
      old_f_70_28.L18 (5#32) d0 m
    else
      let v3 : BitVec 32 := f64_to_u32 d0
      st64 64 m (0#64) (0#64) >>= fun (m : Mem) =>
      st64 64 m (8#64) (0#64) >>= fun (m : Mem) =>
      let v4 : BitVec 32 := v3 ^^^ 0x48#32
      let v7 : BitVec 64 := ((v4.setWidth 64 + 0x1baa#64) ^^^ v4.setWidth 64) * 0x1e8f#64
      if (v7.setWidth 32).ule (0xffffe738#32) then
        old_f_70_28.L18 ((~~~(v7.setWidth 32)) &&& 7#32) d0 m
      else
        let v9 : BitVec 64 := (v7 ^^^ (v7 >>> 19)) * 0x14b7#64
        let v10 : BitVec 64 := fmul64 d0 (0x4031000000000000#64)
        let v11 : BitVec 64 := v9 ^^^ 0x63a0b990c3bcc75d#64
        let v17 : BitVec 64 := (v9 + v11) >>> (((v11.setWidth 32 - v9.setWidth 32).setWidth 64).toNat % 64)
        let v19 : BitVec 64 := f64_of_u32 (v17.setWidth 32)
        st64 64 m (((0x75#32 - v9.setWidth 32).setWidth 64 &&& 7#64) <<< 3) v10 >>= fun (m : Mem) =>
        st64 64 m (((v9 &&& 7#64) <<< 3) ^^^ 0x20#64) v19 >>= fun (m : Mem) =>
        ld64 m (0#64) >>= fun (v20 : BitVec 64) =>
        let v21 : BitVec 32 := fcmp64 v20 d0
        if (v21 == 0#32) || (v21 == 1#32) then
          old_f_70_28.L104 v20 m
        else
          some (0xf7913310#32)
  else
    st64 64 m (0#64) (0#64) >>= fun (m : Mem) =>
    st64 64 m (8#64) (0#64) >>= fun (m : Mem) =>
    old_f_70_28.L18 (1#32) d0 m

def old_f_70_28 (d0 : BitVec 64) : Option (BitVec 32) :=
  old_f_70_28.start d0 noMem

def old_f_70_28.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_70_28.code fun _ => 0

lift_check old_f_70_28

theorem old_f_70_28.correct (img : Mem) (base : BitVec 64) (hl : old_f_70_28.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∀ r, old_f_70_28 d0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_70_28.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1

stave_check old_f_70_28 Ir.Code.heads2.at.ops.f_70_28

theorem old_f_70_28.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads2.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_70_28.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∀ r, old_f_70_28 d0 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads2 Ir.Code.heads2.at.ops.f_70_28 [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_70_28.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1

#print axioms old_f_70_28.joined

end old_f_70_28

