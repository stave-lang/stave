import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def headse.types : Types where
  keys := #[
    .float .f64,
    .int false .w64,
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

def headse.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := headse.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.f_0_5",
    site "src/ops.stv" 5 19 "ops.f_0_50",
    site "src/ops.stv" 135 19 "ops.f_1_52",
    site "src/ops.stv" 139 19 "ops.f_8_28",
    site "src/ops.stv" 146 19 "ops.f_8_28",
    site "src/ops.stv" 173 29 "ops.f_8_28",
    site "src/ops.stv" 198 29 "ops.f_8_28"]
  statics := #[]
  main := none
  init := none
  cell := none

def headse.ops.f_0_5 : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.f_0_5", [], [0], (some 1), [], (some "f_0_5"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0)], #[], .ret (some (.int 2583 (some 1)))⟩]⟩

def headse.ops.f_0_50 : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.f_0_50", [], [0, 0], (some 2), [], (some "f_0_50"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .total .lt, some 3, [.val 0, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 3, .total .eq, some 3, [.val 0, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 4, .total .gt, some 3, [.val 0, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 5, .select, some 2, [.val 4, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 6, .select, some 2, [.val 3, .int 1 (some 2), .val 5], [some 3, some 2, some 2], none⟩,
      ⟨some 7, .select, some 2, [.val 2, .int 0 (some 2), .val 6], [some 3, some 2, some 2], none⟩,
      ⟨some 8, .total .ne, some 3, [.val 7, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 9, .total .eq, some 3, [.val 7, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 10, .total .eq, some 3, [.val 7, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 11, .total .or, some 3, [.val 9, .val 10], [some 3, some 3], none⟩,
      ⟨some 12, .total .and, some 3, [.val 8, .val 11], [some 3, some 3], none⟩], .cbr (.val 12) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 13, .total .lt, some 3, [.val 0, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 14, .total .eq, some 3, [.val 0, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 15, .total .gt, some 3, [.val 0, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 16, .select, some 2, [.val 15, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 17, .select, some 2, [.val 14, .int 1 (some 2), .val 16], [some 3, some 2, some 2], none⟩,
      ⟨some 18, .select, some 2, [.val 13, .int 0 (some 2), .val 17], [some 3, some 2, some 2], none⟩,
      ⟨some 19, .total .ne, some 3, [.val 18, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 18, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .total .eq, some 3, [.val 18, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 22, .total .or, some 3, [.val 20, .val 21], [some 3, some 3], none⟩,
      ⟨some 23, .total .and, some 3, [.val 19, .val 22], [some 3, some 3], none⟩], .cbr (.val 23) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[
      ⟨some 24, .total .lt, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 25, .total .eq, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 26, .total .gt, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 27, .select, some 2, [.val 26, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 28, .select, some 2, [.val 25, .int 1 (some 2), .val 27], [some 3, some 2, some 2], none⟩,
      ⟨some 29, .select, some 2, [.val 24, .int 0 (some 2), .val 28], [some 3, some 2, some 2], none⟩,
      ⟨some 30, .total .ne, some 3, [.val 29, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 31, .total .eq, some 3, [.val 29, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 32, .total .eq, some 3, [.val 29, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 33, .total .or, some 3, [.val 31, .val 32], [some 3, some 3], none⟩,
      ⟨some 34, .total .and, some 3, [.val 30, .val 33], [some 3, some 3], none⟩], .cbr (.val 34) ⟨19, []⟩ ⟨20, []⟩⟩,
    ⟨[(35, 2), (36, 1), (37, 2), (38, 2), (39, 0), (40, 2)], #[], .br ⟨25, [.val 36, .val 37, .val 40]⟩⟩,
    ⟨[], #[
      ⟨some 41, .total .lt, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 42, .total .eq, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 43, .total .gt, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 44, .select, some 2, [.val 43, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 45, .select, some 2, [.val 42, .int 1 (some 2), .val 44], [some 3, some 2, some 2], none⟩,
      ⟨some 46, .select, some 2, [.val 41, .int 0 (some 2), .val 45], [some 3, some 2, some 2], none⟩,
      ⟨some 47, .total .ne, some 3, [.val 46, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 48, .total .eq, some 3, [.val 46, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 49, .total .eq, some 3, [.val 46, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 50, .total .or, some 3, [.val 48, .val 49], [some 3, some 3], none⟩,
      ⟨some 51, .total .and, some 3, [.val 47, .val 50], [some 3, some 3], none⟩], .cbr (.val 51) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 52, .total .lt, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 53, .total .eq, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 54, .total .gt, some 3, [.val 1, .float .f64 0], [some 0, some 0], none⟩,
      ⟨some 55, .select, some 2, [.val 54, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 56, .select, some 2, [.val 53, .int 1 (some 2), .val 55], [some 3, some 2, some 2], none⟩,
      ⟨some 57, .select, some 2, [.val 52, .int 0 (some 2), .val 56], [some 3, some 2, some 2], none⟩,
      ⟨some 58, .cast .sat, some 2, [.val 0], [some 0], none⟩,
      ⟨some 59, .total .ne, some 3, [.val 57, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 60, .total .eq, some 3, [.val 57, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 61, .total .eq, some 3, [.val 57, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 62, .total .or, some 3, [.val 60, .val 61], [some 3, some 3], none⟩,
      ⟨some 63, .total .and, some 3, [.val 59, .val 62], [some 3, some 3], none⟩], .cbr (.val 63) ⟨13, []⟩ ⟨14, []⟩⟩,
    ⟨[(64, 2), (65, 1), (66, 2), (67, 2), (68, 0), (69, 2)], #[], .br ⟨3, [.val 64, .val 65, .val 66, .val 67, .val 68, .val 69]⟩⟩,
    ⟨[], #[
      ⟨some 70, .total .lt, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 71, .total .eq, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 72, .total .gt, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 73, .select, some 2, [.val 72, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 74, .select, some 2, [.val 71, .int 1 (some 2), .val 73], [some 3, some 2, some 2], none⟩,
      ⟨some 75, .select, some 2, [.val 70, .int 0 (some 2), .val 74], [some 3, some 2, some 2], none⟩,
      ⟨some 76, .total .ne, some 3, [.val 75, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 77, .total .eq, some 3, [.val 75, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 78, .total .eq, some 3, [.val 75, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 79, .total .or, some 3, [.val 77, .val 78], [some 3, some 3], none⟩,
      ⟨some 80, .total .and, some 3, [.val 76, .val 79], [some 3, some 3], none⟩], .cbr (.val 80) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[], #[], .br ⟨9, [.int 4294960201 (some 1), .int 7 (some 2), .int 0 (some 2), .float .f64 0, .int 2 (some 2)]⟩⟩,
    ⟨[(81, 1), (82, 2), (83, 2), (84, 0), (85, 2)], #[], .br ⟨6, [.int 0 (some 2), .val 81, .val 82, .val 83, .val 84, .val 85]⟩⟩,
    ⟨[], #[], .ret (some (.int 705 (some 2)))⟩,
    ⟨[], #[], .br ⟨12, [.int 4294967295 (some 2), .val 1, .int 3 (some 2)]⟩⟩,
    ⟨[(86, 2), (87, 0), (88, 2)], #[], .br ⟨9, [.int 0 (some 1), .int 0 (some 2), .val 86, .val 87, .val 88]⟩⟩,
    ⟨[], #[
      ⟨some 89, .total .lt, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 90, .total .eq, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 91, .total .gt, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 92, .select, some 2, [.val 91, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 93, .select, some 2, [.val 90, .int 1 (some 2), .val 92], [some 3, some 2, some 2], none⟩,
      ⟨some 94, .select, some 2, [.val 89, .int 0 (some 2), .val 93], [some 3, some 2, some 2], none⟩,
      ⟨some 95, .total .ne, some 3, [.val 94, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 96, .total .eq, some 3, [.val 94, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 97, .total .eq, some 3, [.val 94, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 98, .total .or, some 3, [.val 96, .val 97], [some 3, some 3], none⟩,
      ⟨some 99, .total .and, some 3, [.val 95, .val 98], [some 3, some 3], none⟩], .cbr (.val 99) ⟨16, []⟩ ⟨17, []⟩⟩,
    ⟨[], #[], .br ⟨15, [.val 58, .int 0 (some 2), .float .f64 0, .int 1 (some 2)]⟩⟩,
    ⟨[(100, 2), (101, 2), (102, 0), (103, 2)], #[], .br ⟨6, [.val 100, .int 0 (some 1), .int 0 (some 2), .val 101, .val 102, .val 103]⟩⟩,
    ⟨[], #[
      ⟨some 104, .total .not, some 2, [.val 58], [some 2], none⟩], .br ⟨18, [.val 104, .int 0 (some 2), .float .f64 0, .int 1 (some 2)]⟩⟩,
    ⟨[], #[], .br ⟨18, [.int 0 (some 2), .val 58, .val 1, .int 3 (some 2)]⟩⟩,
    ⟨[(105, 2), (106, 2), (107, 0), (108, 2)], #[], .br ⟨15, [.val 105, .val 106, .val 107, .val 108]⟩⟩,
    ⟨[], #[
      ⟨some 109, .total .lt, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 110, .total .eq, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 111, .total .gt, some 3, [.val 1, .float .f64 4751297606873776128], [some 0, some 0], none⟩,
      ⟨some 112, .select, some 2, [.val 111, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 113, .select, some 2, [.val 110, .int 1 (some 2), .val 112], [some 3, some 2, some 2], none⟩,
      ⟨some 114, .select, some 2, [.val 109, .int 0 (some 2), .val 113], [some 3, some 2, some 2], none⟩,
      ⟨some 115, .total .ne, some 3, [.val 114, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 116, .total .eq, some 3, [.val 114, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 117, .total .eq, some 3, [.val 114, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 118, .total .or, some 3, [.val 116, .val 117], [some 3, some 3], none⟩,
      ⟨some 119, .total .and, some 3, [.val 115, .val 118], [some 3, some 3], none⟩], .cbr (.val 119) ⟨22, []⟩ ⟨23, []⟩⟩,
    ⟨[], #[], .ret (some (.int 705 (some 2)))⟩,
    ⟨[(120, 1), (121, 2), (122, 2), (123, 0), (124, 2)], #[], .br ⟨3, [.int 0 (some 2), .val 120, .val 121, .val 122, .val 123, .val 124]⟩⟩,
    ⟨[], #[], .br ⟨24, [.int 4294960201 (some 1), .int 7 (some 2), .int 0 (some 2), .float .f64 0, .int 2 (some 2)]⟩⟩,
    ⟨[], #[], .br ⟨24, [.int 0 (some 1), .int 0 (some 2), .int 0 (some 2), .val 1, .int 3 (some 2)]⟩⟩,
    ⟨[(125, 1), (126, 2), (127, 2), (128, 0), (129, 2)], #[], .br ⟨21, [.val 125, .val 126, .val 127, .val 128, .val 129]⟩⟩,
    ⟨[(130, 1), (131, 2), (132, 2)], #[
      ⟨some 133, .total .eq, some 3, [.val 132, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 133) ⟨26, []⟩ ⟨27, []⟩⟩,
    ⟨[], #[
      ⟨some 134, .total .xor, some 2, [.val 35, .int 7094 (some 2)], [some 2, some 2], none⟩,
      ⟨some 135, .total .le, some 3, [.val 134, .int 4294958199 (some 2)], [some 2, some 2], none⟩], .cbr (.val 135) ⟨28, []⟩ ⟨29, []⟩⟩,
    ⟨[], #[
      ⟨some 136, .total .eq, some 3, [.val 132, .int 2 (some 2)], [some 2, some 2], none⟩], .cbr (.val 136) ⟨30, []⟩ ⟨31, []⟩⟩,
    ⟨[], #[
      ⟨some 137, .total .xor, some 2, [.val 35, .int 705 (some 2)], [some 2, some 2], none⟩], .ret (some (.val 137))⟩,
    ⟨[], #[
      ⟨some 138, .cast .exact, some 1, [.val 134], [some 2], none⟩], .br ⟨25, [.val 138, .int 7 (some 2), .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 139, .cast .wrap, some 2, [.val 130], [some 1], none⟩,
      ⟨some 140, .total .addWrap, some 2, [.val 139, .int 1539534613 (some 2)], [some 2, some 2], none⟩,
      ⟨some 141, .total .subWrap, some 2, [.val 131, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 142, .total .or, some 2, [.val 140, .int 9987 (some 2)], [some 2, some 2], none⟩,
      ⟨some 143, .cast .exact, some 1, [.val 142], [some 2], none⟩,
      ⟨some 144, .total .addWrap, some 1, [.val 130, .val 143], [some 1, some 1], none⟩,
      ⟨some 145, .total .ne, some 3, [.val 131, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 145) ⟨32, []⟩ ⟨33, []⟩⟩,
    ⟨[], #[
      ⟨some 146, .cast .sat, some 2, [.val 39], [some 0], none⟩,
      ⟨some 147, .total .xor, some 2, [.val 38, .val 146], [some 2, some 2], none⟩,
      ⟨some 148, .total .xor, some 2, [.val 147, .int 7094 (some 2)], [some 2, some 2], none⟩,
      ⟨some 149, .total .lt, some 3, [.int 4294958199 (some 2), .val 148], [some 2, some 2], none⟩], .cbr (.val 149) ⟨34, []⟩ ⟨35, []⟩⟩,
    ⟨[], #[], .br ⟨25, [.val 144, .val 141, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 150, .cast .wrap, some 2, [.val 144], [some 1], none⟩,
      ⟨some 151, .total .xor, some 2, [.val 150, .int 6519 (some 2)], [some 2, some 2], none⟩], .ret (some (.val 151))⟩,
    ⟨[], #[
      ⟨some 152, .cast .exact, some 1, [.val 148], [some 2], none⟩], .br ⟨25, [.val 152, .int 7 (some 2), .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 153, .total .xor, some 2, [.val 147, .int 705 (some 2)], [some 2, some 2], none⟩], .ret (some (.val 153))⟩]⟩

def headse.ops.f_1_52 : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.f_1_52", [], [1, 0, 2], (some 1), [], (some "f_1_52"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[(0, 1), (1, 0), (2, 2)], #[], .ret (some (.int 0 (some 1)))⟩]⟩

def headse.ops.f_8_28 : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.f_8_28", [], [2, 1], (some 1), [], (some "f_8_28"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 2), (1, 1)], #[
      ⟨some 2, .call 1, some 2, [.float .f64 4634256793122373632, .float .f64 4629999484099624960], [some 0, some 0], some 4⟩,
      ⟨some 3, .total .not, some 2, [.val 2], [some 2], none⟩,
      ⟨some 4, .total .and, some 2, [.val 3, .int 7 (some 2)], [some 2, some 2], none⟩,
      ⟨some 5, .total .eq, some 3, [.val 4, .int 0 (some 2)], [some 2, some 2], none⟩], .cbr (.val 5) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 2), .int 0 (some 2), .int 0 (some 1), .int 0 (some 1), .float .f64 0, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 6, .total .or, some 1, [.val 1, .int 3949563658367712745 (some 1)], [some 1, some 1], none⟩], .br ⟨3, [.int 0 (some 2), .val 4, .val 1, .val 6, .float .f64 4635901662517526528, .int 1 (some 2)]⟩⟩,
    ⟨[(7, 2), (8, 2), (9, 1), (10, 1), (11, 0), (12, 2)], #[], .br ⟨4, [.val 7, .val 8, .val 9, .val 10, .val 11, .val 12]⟩⟩,
    ⟨[(13, 2), (14, 2), (15, 1), (16, 1), (17, 0), (18, 2)], #[
      ⟨some 19, .total .eq, some 3, [.val 18, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 19) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 20, .total .addWrap, some 2, [.val 13, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .call 2, some 1, [.int 0 (some 1), .val 17, .val 14], [some 1, some 0, some 2], some 5⟩,
      ⟨some 22, .total .xor, some 1, [.val 21, .val 16], [some 1, some 1], none⟩,
      ⟨some 23, .total .ne, some 3, [.val 22, .val 15], [some 1, some 1], none⟩], .cbr (.val 23) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 24, .call 0, some 1, [.float .f64 4627061589030207488], [some 0], some 6⟩], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 25, .total .eq, some 3, [.val 14, .val 20], [some 2, some 2], none⟩], .cbr (.val 25) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 13, .val 14, .val 15, .val 16, .val 17, .int 2 (some 2)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 13, .val 14, .val 15, .val 16, .val 17, .int 2 (some 2)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 20, .val 14, .val 15, .val 16, .val 17, .int 1 (some 2)]⟩⟩]⟩

def headse : Module := ⟨headse.tables, .checked, #[
    some headse.ops.f_0_5,
    some headse.ops.f_0_50,
    some headse.ops.f_1_52,
    some headse.ops.f_8_28]⟩

abbrev headse.at.ops.f_0_5 : FnId := 0
abbrev headse.at.ops.f_0_50 : FnId := 1
abbrev headse.at.ops.f_1_52 : FnId := 2
abbrev headse.at.ops.f_8_28 : FnId := 3

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_f_0_5

def old_f_0_5.code : List Slot :=
  [.word 0xd28142e0#32, .word 0xd65f03c0#32]

def old_f_0_5.unit : Fn where
  code := old_f_0_5.code
  sig := ⟨[.x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_f_0_5 (d0 : BitVec 64) : BitVec 64 :=
  0xa17#64

def old_f_0_5.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_0_5.code fun _ => 0

lift_check old_f_0_5

theorem old_f_0_5.correct (img : Mem) (base : BitVec 64) (hl : old_f_0_5.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_f_0_5 d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_0_5.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_f_0_5 Ir.Code.headse.at.ops.f_0_5

theorem old_f_0_5.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_0_5.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_f_0_5 d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_0_5 [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U (old_f_0_5 d0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_0_5.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_f_0_5.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_0_5.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_0_5 [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_f_0_5.joined W hf hl hp d0 h0⟩

#print axioms old_f_0_5.joined
#print axioms old_f_0_5.bytes_ir

end old_f_0_5

section old_f_0_50

def old_f_0_50.code : List Slot :=
  [.word 0x1e602018#32, .word 0x540000aa#32, .word 0x1e602038#32, .word 0x5400052a#32, .word 0x52805820#32,
    .word 0xd65f03c0#32, .word 0xb26b6be0#32, .word 0xf2e83de0#32, .word 0x9e67001f#32, .word 0x1e7f2010#32,
    .word 0x5400052a#32, .word 0x1e602038#32, .word 0x1e790000#32, .word 0x5400026a#32, .word 0x528376c1#32,
    .word 0x4a010001#32, .word 0x12847102#32, .word 0x6b02003f#32, .word 0x540002e9#32, .word 0x2a0103e0#32,
    .word 0x528de2a4#32, .word 0x528000e2#32, .word 0x72ab7864#32, .word 0x5284e063#32, .word 0xb040001#32,
    .word 0x71000442#32, .word 0x2a030021#32, .word 0x8b010000#32, .word 0x54ffff81#32, .word 0x52832ee1#32,
    .word 0x4a010000#32, .word 0xd65f03c0#32, .word 0x1e7f2030#32, .word 0x5400036a#32, .word 0x1e790021#32,
    .word 0x12847102#32, .word 0x4a010000#32, .word 0x528376c1#32, .word 0x4a010001#32, .word 0x6b02003f#32,
    .word 0x54fffd68#32, .word 0x52805821#32, .word 0x4a010000#32, .word 0xd65f03c0#32, .word 0xb26b6be0#32,
    .word 0xf2e83de0#32, .word 0x9e67001f#32, .word 0x1e7f2030#32, .word 0x540000aa#32, .word 0x52800000#32,
    .word 0x17fffff0#32, .word 0x1e602038#32, .word 0x5400006a#32, .word 0x128376c0#32, .word 0x17ffffde#32,
    .word 0x1e7f2030#32, .word 0x52805820#32, .word 0x54fff98a#32, .word 0x12800000#32, .word 0x17ffffe7#32,
    .word 0x2a2003e0#32, .word 0x17ffffd1#32]

def old_f_0_50.unit : Fn where
  code := old_f_0_50.code
  sig := ⟨[.x, .x], .w, 0, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩,
    ⟨14, [.w], ⟨1, [(0, .full (.var .w 0))] ++ scratchD, .junk, 0, []⟩⟩,
    ⟨24, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .junk), (2, .full (.var .w 1)), (3, .full (.lit 9987)), (4, .full (.lit 1539534613))] ++ scratchD, .junk, 0, []⟩⟩,
    ⟨34, [.w, .x], ⟨2, [(0, .full (.var .w 0)), (65, .low (.var .x 1))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_0_50.L60 (x0 : BitVec 64) (w2 : BitVec 32) : Option (BitVec 32) :=
  let v5 : BitVec 64 := x0 + ((x0.setWidth 32 + 0x5bc36f15#32) ||| 0x2703#32).setWidth 64
  if w2 != 1#32 then
    old_f_0_50.L60 v5 (w2 - 1#32)
  else
    some (v5.setWidth 32 ^^^ 0x1977#32)
partial_fixpoint

def old_f_0_50.L88 (w0 : BitVec 32) (d1 : BitVec 64) : Option (BitVec 32) :=
  let v2 : BitVec 32 := f64_to_u32 d1
  let v3 : BitVec 32 := w0 ^^^ v2
  let v4 : BitVec 32 := v3 ^^^ 0x1bb6#32
  if (0xffffdc77#32).ult v4 then
    old_f_0_50.L60 (v4.setWidth 64) (7#32)
  else
    some (v3 ^^^ 0x2c1#32)

def old_f_0_50.L38 (w0 : BitVec 32) : Option (BitVec 32) :=
  let v1 : BitVec 32 := w0 ^^^ 0x1bb6#32
  if v1.ule (0xffffdc77#32) then
    some (w0 ^^^ 0x2c1#32)
  else
    old_f_0_50.L60 (v1.setWidth 64) (7#32)

def old_f_0_50 (d0 : BitVec 64) (d1 : BitVec 64) : Option (BitVec 32) :=
  let v2 : BitVec 32 := fcmp64 d0 (0#64)
  if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then
    let v3 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
    if (v3 != 0#32) && ((v3 == 1#32) || (v3 == 2#32)) then
      let v4 : BitVec 32 := fcmp64 d1 (0#64)
      if (v4 != 0#32) && ((v4 == 1#32) || (v4 == 2#32)) then
        let v5 : BitVec 32 := fcmp64 d1 (0x41efffffffe00000#64)
        if (v5 != 0#32) && ((v5 == 1#32) || (v5 == 2#32)) then
          some (0x2c1#32)
        else
          old_f_0_50.L88 (0xffffffff#32) d1
      else
        old_f_0_50.L60 (0xffffe449#64) (7#32)
    else
      let v4 : BitVec 32 := fcmp64 d1 (0#64)
      let v5 : BitVec 32 := f64_to_u32 d0
      if (v4 != 0#32) && ((v4 == 1#32) || (v4 == 2#32)) then
        let v6 : BitVec 32 := fcmp64 d1 (0x41efffffffe00000#64)
        if (v6 != 0#32) && ((v6 == 1#32) || (v6 == 2#32)) then
          old_f_0_50.L38 (~~~v5)
        else
          old_f_0_50.L88 v5 d1
      else
        old_f_0_50.L38 v5
  else
    let v3 : BitVec 32 := fcmp64 d1 (0#64)
    if (v3 != 0#32) && ((v3 == 1#32) || (v3 == 2#32)) then
      let v4 : BitVec 32 := fcmp64 d1 (0x41efffffffe00000#64)
      if (v4 != 0#32) && ((v4 == 1#32) || (v4 == 2#32)) then
        old_f_0_50.L60 (0xffffe449#64) (7#32)
      else
        old_f_0_50.L88 (0#32) d1
    else
      some (0x2c1#32)

def old_f_0_50.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_0_50.code fun _ => 0

lift_check old_f_0_50

theorem old_f_0_50.correct (img : Mem) (base : BitVec 64) (hl : old_f_0_50.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∀ r, old_f_0_50 d0 d1 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_0_50 d0 d1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_0_50.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

stave_check old_f_0_50 Ir.Code.headse.at.ops.f_0_50

theorem old_f_0_50.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_0_50.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∀ r, old_f_0_50 d0 d1 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_0_50 [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∧
    (old_f_0_50 d0 d1 = none → (∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.headse Ir.Code.headse.at.ops.f_0_50 [A64Stave.F64 d0, A64Stave.F64 d1] m) := by
  have h := A64Stave.joined_F (old_f_0_50.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

theorem old_f_0_50.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_0_50.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_0_50 [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∨
    ((∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.headse Ir.Code.headse.at.ops.f_0_50 [A64Stave.F64 d0, A64Stave.F64 d1] m) := by
  kernel_exact A64Stave.bytes_ir_F (old_f_0_50.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩ rfl

#print axioms old_f_0_50.joined
#print axioms old_f_0_50.bytes_ir

end old_f_0_50

section old_f_1_52

def old_f_1_52.code : List Slot :=
  [.word 0xd2800000#32, .word 0xd65f03c0#32]

def old_f_1_52.unit : Fn where
  code := old_f_1_52.code
  sig := ⟨[.x, .x, .w], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [0, 64, 1], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (64, .low (.var .x 1)), (1, .low (.var .w 2))], .junk, 0, []⟩⟩]
  callees := []

def old_f_1_52 (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) : BitVec 64 :=
  0#64

def old_f_1_52.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_1_52.code fun _ => 0

lift_check old_f_1_52

theorem old_f_1_52.correct (img : Mem) (base : BitVec 64) (hl : old_f_1_52.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) (h2 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_f_1_52 x0 d0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_1_52.meets hl) [.x x0, .x d0, .w w1] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

stave_check old_f_1_52 Ir.Code.headse.at.ops.f_1_52

theorem old_f_1_52.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_1_52.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) (h2 : (gpr s 1).setWidth 32 = w1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_f_1_52 x0 d0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_1_52 [A64Stave.U x0, A64Stave.F64 d0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U (old_f_1_52 x0 d0 w1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_1_52.same W hf hl) [.x x0, .x d0, .w w1] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

theorem old_f_1_52.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_1_52.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) (h2 : (gpr s 1).setWidth 32 = w1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_1_52 [A64Stave.U x0, A64Stave.F64 d0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_f_1_52.joined W hf hl hp x0 d0 w1 h0 h1 h2⟩

#print axioms old_f_1_52.joined
#print axioms old_f_1_52.bytes_ir

end old_f_1_52

section old_f_8_28

def old_f_8_28.code : List Slot :=
  [.word 0xa9bc7bfd#32, .word 0xd2c20002#32, .word 0xd2c60000#32, .word 0xf2e80822#32, .word 0xf2e80a00#32,
    .word 0x9e670041#32, .word 0x9e670000#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0xa9025bf5#32,
    .word 0xaa0103f5#32, .call 0, .word 0x2a2003f4#32, .word 0x72000a94#32, .word 0x540002e0#32,
    .word 0xd297bd36#32, .word 0xd2c10000#32, .word 0xf2b75996#32, .word 0xf2e80ac0#32, .word 0xf2d56716#32,
    .word 0x52800013#32, .word 0xf2e6d9f6#32, .word 0xaa1602b6#32, .word 0xfd001bef#32, .word 0x9e67000f#32,
    .word 0x14000003#32, .word 0x6b13029f#32, .word 0x54000120#32, .word 0x1e6041e0#32, .word 0x2a1403e1#32,
    .word 0xd2800000#32, .word 0x11000673#32, .call 1, .word 0xca160000#32, .word 0xeb15001f#32,
    .word 0x54fffee1#32, .word 0xfd401bef#32, .word 0xd2d40000#32, .word 0xf2e806c0#32, .word 0x9e670000#32,
    .call 2, .word 0xd2800000#32, .word 0xa94153f3#32, .word 0xa9425bf5#32, .word 0xa8c47bfd#32,
    .word 0xd65f03c0#32]

def old_f_8_28.unit : Fn where
  code := old_f_8_28.code
  sig := ⟨[.w, .x], .x, 64, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 64, []⟩⟩,
    ⟨28, [.w, .w, .x, .x, .x], ⟨5, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (19, .full (.var .w 0)), (20, .full (.var .w 1)), (21, .full (.var .x 2)), (22, .full (.var .x 3)), (29, .junk), (30, .junk), (79, .low (.var .x 4))] ++ scratchD, .junk, 0, [⟨48, .x, .init 79⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨37, [], ⟨0, [(0, .junk), (1, .junk), (2, .junk), (3, .junk), (4, .junk), (19, .junk), (20, .junk), (21, .junk), (22, .junk), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨old_f_0_50.unit.sig, false⟩, ⟨old_f_1_52.unit.sig, true⟩, ⟨old_f_0_5.unit.sig, true⟩]

def old_f_8_28.L94 : Option (BitVec 64) :=
  some (0#64)

def old_f_8_28.L70 (w19 : BitVec 32) (w20 : BitVec 32) (x21 : BitVec 64) (x22 : BitVec 64) (d15 : BitVec 64) : Option (BitVec 64) :=
  let v5 : BitVec 32 := w19 + 1#32
  let v6 : BitVec 64 := old_f_1_52 (0#64) d15 w20
  if (v6 ^^^ x22) != x21 then
    if w20 == v5 then
      old_f_8_28.L94
    else
      old_f_8_28.L70 v5 w20 x21 x22 d15
  else
    old_f_8_28.L94
partial_fixpoint

def old_f_8_28 (w0 : BitVec 32) (x1 : BitVec 64) : Option (BitVec 64) :=
  old_f_0_50 (0x4050300000000000#64) (0x4041100000000000#64) >>= fun (v2 : BitVec 32) =>
  let v4 : BitVec 32 := (~~~v2) &&& 7#32
  if v4 == 0#32 then
    old_f_8_28.L94
  else
    old_f_8_28.L70 (0#32) v4 x1 (x1 ||| 0x36cfab38baccbde9#64) (0x4056080000000000#64)

def old_f_8_28.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 c1 c2 : BitVec 64, Placed img base old_f_8_28.code (fun k => [c0, c1, c2].getD k 0) ∧
    old_f_0_50.Loaded img c0 ∧ old_f_1_52.Loaded img c1 ∧ old_f_0_5.Loaded img c2

lift_check old_f_8_28 old_f_0_50 old_f_1_52 old_f_0_5

theorem old_f_8_28.correct (img : Mem) (base : BitVec 64) (hl : old_f_8_28.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    (∀ r, old_f_8_28 w0 x1 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_8_28 w0 x1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_8_28.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

stave_check old_f_8_28 Ir.Code.headse.at.ops.f_8_28 (old_f_0_50 Ir.Code.headse.at.ops.f_0_50) (old_f_1_52 Ir.Code.headse.at.ops.f_1_52) (old_f_0_5 Ir.Code.headse.at.ops.f_0_5)

theorem old_f_8_28.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_8_28.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    (∀ r, old_f_8_28 w0 x1 = some r → (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_8_28 [A64Stave.U w0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∧
    (old_f_8_28 w0 x1 = none → (∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.headse Ir.Code.headse.at.ops.f_8_28 [A64Stave.U w0, A64Stave.U x1] m) := by
  have h := A64Stave.joined_F (old_f_8_28.same W hf hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

theorem old_f_8_28.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.headse.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_8_28.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    (∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.headse Ir.Code.headse.at.ops.f_8_28 [A64Stave.U w0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∨
    ((∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.headse Ir.Code.headse.at.ops.f_8_28 [A64Stave.U w0, A64Stave.U x1] m) := by
  kernel_exact A64Stave.bytes_ir_F (old_f_8_28.same W hf hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩ rfl

#print axioms old_f_8_28.joined
#print axioms old_f_8_28.bytes_ir

end old_f_8_28
