import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def heads1.types : Types where
  keys := #[
    .int false .w64,
    .float .f64,
    .int false .w32,
    .bool,
    .int true .w64,
    .int true .w8]
  shapes := #[
    none,
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩]

def heads1.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := heads1.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.f_12_57",
    site "src/ops.stv" 33 53 "ops.f_12_57",
    site "src/ops.stv" 107 62 "ops.f_12_57",
    site "src/ops.stv" 145 19 "ops.f_50_1",
    site "src/ops.stv" 222 19 "ops.f_55_28",
    site "src/ops.stv" 251 48 "ops.f_55_28",
    site "src/ops.stv" 270 57 "ops.f_55_28",
    site "src/ops.stv" 346 8 "ops.f_55_28_typed",
    site "src/ops.stv" 347 12 "ops.f_55_28_typed",
    site "src/ops.stv" 350 8 "ops.f_12_57_typed",
    site "src/ops.stv" 351 12 "ops.f_12_57_typed",
    site "src/ops.stv" 354 8 "ops.f_50_1_typed",
    site "src/ops.stv" 355 12 "ops.f_50_1_typed"]
  statics := #[]
  main := none
  init := none
  cell := none

def heads1.ops.f_12_57 : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.f_12_57", [], [0], (some 1), [], (some "f_12_57"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 2, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 2, [.val 2], [some 0], none⟩,
      ⟨some 4, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 5, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .cast .wrap, some 2, [.val 5], [some 0], none⟩,
      ⟨some 7, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 8, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .cast .wrap, some 2, [.val 8], [some 0], none⟩,
      ⟨some 10, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 11, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .cast .wrap, some 2, [.val 11], [some 0], none⟩,
      ⟨some 13, .total .xor, some 0, [.val 0, .int 8458930150642667449 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .subWrap, some 0, [.val 0, .val 13], [some 0, some 0], none⟩,
      ⟨some 15, .total .xor, some 0, [.val 14, .int 8458930150642667449 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .total .or, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .total .eq, some 3, [.val 16, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .total .eq, some 3, [.val 16, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 19, .select, some 0, [.val 18, .int 1 (some 0), .val 16], [some 3, some 0, some 0], none⟩,
      ⟨some 20, .arith .div, some 0, [.int 9049 (some 0), .val 19], [some 0, some 0], some 1⟩,
      ⟨some 21, .select, some 0, [.val 17, .int 0 (some 0), .val 20], [some 3, some 0, some 0], none⟩,
      ⟨some 22, .total .mulWrap, some 0, [.val 21, .val 16], [some 0, some 0], none⟩,
      ⟨some 23, .total .subWrap, some 0, [.int 9049 (some 0), .val 22], [some 0, some 0], none⟩,
      ⟨some 24, .total .mulWrap, some 0, [.val 15, .int 8157 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .total .xor, some 0, [.val 23, .val 24], [some 0, some 0], none⟩,
      ⟨some 26, .total .mulWrap, some 0, [.val 25, .int 2515 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .cast .wrap, some 2, [.val 26], [some 0], none⟩,
      ⟨some 28, .total .lt, some 3, [.int 4294962166 (some 2), .val 27], [some 2, some 2], none⟩], .cbr (.val 28) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 1, .val 3, .val 4, .val 6, .val 7, .val 9, .val 10, .val 12, .val 26, .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 2), .int 0 (some 0), .int 1 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 29, .total .and, some 0, [.val 26, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 30, .total .shlWrap, some 0, [.val 29, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .xor, some 0, [.val 30, .int 24 (some 0)], [some 0, some 0], none⟩,
      ⟨some 32, .cast .wrap, some 2, [.val 26], [some 0], none⟩,
      ⟨some 33, .total .mulWrap, some 2, [.int 5097 (some 2), .val 32], [some 2, some 2], none⟩,
      ⟨some 34, .total .shrWrap, some 0, [.val 31, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .total .eq, some 3, [.val 34, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 36, .select, some 2, [.val 35, .val 33, .val 1], [some 3, some 2, some 2], none⟩,
      ⟨some 37, .total .eq, some 3, [.val 34, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 38, .select, some 2, [.val 37, .val 33, .val 3], [some 3, some 2, some 2], none⟩,
      ⟨some 39, .total .eq, some 3, [.val 34, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 40, .select, some 2, [.val 39, .val 33, .val 4], [some 3, some 2, some 2], none⟩,
      ⟨some 41, .total .eq, some 3, [.val 34, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .select, some 2, [.val 41, .val 33, .val 6], [some 3, some 2, some 2], none⟩,
      ⟨some 43, .total .eq, some 3, [.val 34, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 44, .select, some 2, [.val 43, .val 33, .val 7], [some 3, some 2, some 2], none⟩,
      ⟨some 45, .total .eq, some 3, [.val 34, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 46, .select, some 2, [.val 45, .val 33, .val 9], [some 3, some 2, some 2], none⟩,
      ⟨some 47, .total .eq, some 3, [.val 34, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 48, .select, some 2, [.val 47, .val 33, .val 10], [some 3, some 2, some 2], none⟩,
      ⟨some 49, .total .eq, some 3, [.val 34, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 50, .select, some 2, [.val 49, .val 33, .val 12], [some 3, some 2, some 2], none⟩,
      ⟨some 51, .cast .wrap, some 2, [.val 26], [some 0], none⟩,
      ⟨some 52, .cast .exact, some 1, [.val 51], [some 2], none⟩,
      ⟨some 53, .arith .add, some 1, [.val 52, .float .f64 4627184734332518400], [some 1, some 1], none⟩,
      ⟨some 54, .total .lt, some 3, [.val 52, .val 53], [some 1, some 1], none⟩,
      ⟨some 55, .total .eq, some 3, [.val 52, .val 53], [some 1, some 1], none⟩,
      ⟨some 56, .total .gt, some 3, [.val 52, .val 53], [some 1, some 1], none⟩,
      ⟨some 57, .select, some 2, [.val 56, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 58, .select, some 2, [.val 55, .int 1 (some 2), .val 57], [some 3, some 2, some 2], none⟩,
      ⟨some 59, .select, some 2, [.val 54, .int 0 (some 2), .val 58], [some 3, some 2, some 2], none⟩,
      ⟨some 60, .total .eq, some 3, [.val 59, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 61, .total .eq, some 3, [.val 59, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 62, .total .or, some 3, [.val 60, .val 61], [some 3, some 3], none⟩], .cbr (.val 62) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(63, 2), (64, 2), (65, 2), (66, 2), (67, 2), (68, 2), (69, 2), (70, 2), (71, 0), (72, 0), (73, 0), (74, 2), (75, 2), (76, 0), (77, 2)], #[], .br ⟨10, [.val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77]⟩⟩,
    ⟨[], #[
      ⟨some 78, .total .and, some 0, [.val 26, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 79, .total .shlWrap, some 0, [.val 78, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 80, .total .shrWrap, some 0, [.val 79, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 81, .total .eq, some 3, [.val 80, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 82, .total .eq, some 3, [.val 80, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 83, .total .eq, some 3, [.val 80, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 84, .total .eq, some 3, [.val 80, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 85, .total .eq, some 3, [.val 80, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 86, .total .eq, some 3, [.val 80, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 87, .total .eq, some 3, [.val 80, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 88, .select, some 2, [.val 87, .val 48, .val 50], [some 3, some 2, some 2], none⟩,
      ⟨some 89, .select, some 2, [.val 86, .val 46, .val 88], [some 3, some 2, some 2], none⟩,
      ⟨some 90, .select, some 2, [.val 85, .val 44, .val 89], [some 3, some 2, some 2], none⟩,
      ⟨some 91, .select, some 2, [.val 84, .val 42, .val 90], [some 3, some 2, some 2], none⟩,
      ⟨some 92, .select, some 2, [.val 83, .val 40, .val 91], [some 3, some 2, some 2], none⟩,
      ⟨some 93, .select, some 2, [.val 82, .val 38, .val 92], [some 3, some 2, some 2], none⟩,
      ⟨some 94, .select, some 2, [.val 81, .val 36, .val 93], [some 3, some 2, some 2], none⟩,
      ⟨some 95, .total .and, some 2, [.val 94, .int 7 (some 2)], [some 2, some 2], none⟩,
      ⟨some 96, .total .eq, some 3, [.val 95, .int 0 (some 2)], [some 2, some 2], none⟩], .cbr (.val 96) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 97, .total .xor, some 0, [.val 26, .val 0], [some 0, some 0], none⟩], .br ⟨6, [.val 97, .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 2), .int 0 (some 0), .int 1 (some 2)]⟩⟩,
    ⟨[(98, 0), (99, 0), (100, 0), (101, 2), (102, 2), (103, 0), (104, 2)], #[], .br ⟨3, [.val 36, .val 38, .val 40, .val 42, .val 44, .val 46, .val 48, .val 50, .val 98, .val 99, .val 100, .val 101, .val 102, .val 103, .val 104]⟩⟩,
    ⟨[], #[
      ⟨some 105, .total .xor, some 0, [.val 26, .val 0], [some 0, some 0], none⟩], .br ⟨9, [.val 105, .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 2), .int 0 (some 0), .int 1 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 106, .cast .exact, some 0, [.val 95], [some 2], none⟩,
      ⟨some 107, .total .and, some 0, [.val 106, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 108, .total .shlWrap, some 0, [.val 107, .int 2 (some 0)], [some 0, some 0], none⟩], .br ⟨9, [.int 0 (some 0), .val 0, .val 26, .int 0 (some 2), .val 95, .val 108, .int 2 (some 2)]⟩⟩,
    ⟨[(109, 0), (110, 0), (111, 0), (112, 2), (113, 2), (114, 0), (115, 2)], #[], .br ⟨6, [.val 109, .val 110, .val 111, .val 112, .val 113, .val 114, .val 115]⟩⟩,
    ⟨[(116, 2), (117, 2), (118, 2), (119, 2), (120, 2), (121, 2), (122, 2), (123, 2), (124, 0), (125, 0), (126, 0), (127, 2), (128, 2), (129, 0), (130, 2)], #[
      ⟨some 131, .total .eq, some 3, [.val 130, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 131) ⟨11, []⟩ ⟨12, []⟩⟩,
    ⟨[], #[
      ⟨some 132, .cast .exact, some 0, [.val 116], [some 2], none⟩,
      ⟨some 133, .total .addWrap, some 0, [.val 132, .val 124], [some 0, some 0], none⟩,
      ⟨some 134, .cast .wrap, some 2, [.val 133], [some 0], none⟩,
      ⟨some 135, .cast .exact, some 1, [.val 134], [some 2], none⟩,
      ⟨some 136, .arith .add, some 1, [.val 135, .float .f64 4619004367821864960], [some 1, some 1], none⟩], .ret (some (.val 136))⟩,
    ⟨[], #[
      ⟨some 137, .total .shrWrap, some 0, [.val 129, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 138, .total .eq, some 3, [.val 137, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 139, .total .eq, some 3, [.val 137, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 140, .total .eq, some 3, [.val 137, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 141, .total .eq, some 3, [.val 137, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 142, .total .eq, some 3, [.val 137, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 143, .total .eq, some 3, [.val 137, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 144, .total .eq, some 3, [.val 137, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 145, .select, some 2, [.val 144, .val 122, .val 123], [some 3, some 2, some 2], none⟩,
      ⟨some 146, .select, some 2, [.val 143, .val 121, .val 145], [some 3, some 2, some 2], none⟩,
      ⟨some 147, .select, some 2, [.val 142, .val 120, .val 146], [some 3, some 2, some 2], none⟩,
      ⟨some 148, .select, some 2, [.val 141, .val 119, .val 147], [some 3, some 2, some 2], none⟩,
      ⟨some 149, .select, some 2, [.val 140, .val 118, .val 148], [some 3, some 2, some 2], none⟩,
      ⟨some 150, .select, some 2, [.val 139, .val 117, .val 149], [some 3, some 2, some 2], none⟩,
      ⟨some 151, .select, some 2, [.val 138, .val 116, .val 150], [some 3, some 2, some 2], none⟩,
      ⟨some 152, .total .or, some 2, [.val 151, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 153, .total .eq, some 3, [.val 152, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 154, .total .eq, some 3, [.val 152, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 155, .select, some 2, [.val 154, .int 1 (some 2), .val 152], [some 3, some 2, some 2], none⟩,
      ⟨some 156, .arith .div, some 2, [.val 128, .val 155], [some 2, some 2], some 2⟩,
      ⟨some 157, .select, some 2, [.val 153, .int 0 (some 2), .val 156], [some 3, some 2, some 2], none⟩,
      ⟨some 158, .cast .exact, some 0, [.val 157], [some 2], none⟩,
      ⟨some 159, .total .and, some 0, [.val 158, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 160, .total .shlWrap, some 0, [.val 159, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 161, .total .xor, some 2, [.val 128, .val 127], [some 2, some 2], none⟩,
      ⟨some 162, .total .shrWrap, some 0, [.val 160, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 163, .total .eq, some 3, [.val 162, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 164, .select, some 2, [.val 163, .val 161, .val 116], [some 3, some 2, some 2], none⟩,
      ⟨some 165, .total .eq, some 3, [.val 162, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 166, .select, some 2, [.val 165, .val 161, .val 117], [some 3, some 2, some 2], none⟩,
      ⟨some 167, .total .eq, some 3, [.val 162, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 168, .select, some 2, [.val 167, .val 161, .val 118], [some 3, some 2, some 2], none⟩,
      ⟨some 169, .total .eq, some 3, [.val 162, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 170, .select, some 2, [.val 169, .val 161, .val 119], [some 3, some 2, some 2], none⟩,
      ⟨some 171, .total .eq, some 3, [.val 162, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 172, .select, some 2, [.val 171, .val 161, .val 120], [some 3, some 2, some 2], none⟩,
      ⟨some 173, .total .eq, some 3, [.val 162, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 174, .select, some 2, [.val 173, .val 161, .val 121], [some 3, some 2, some 2], none⟩,
      ⟨some 175, .total .eq, some 3, [.val 162, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 176, .select, some 2, [.val 175, .val 161, .val 122], [some 3, some 2, some 2], none⟩,
      ⟨some 177, .total .eq, some 3, [.val 162, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 178, .select, some 2, [.val 177, .val 161, .val 123], [some 3, some 2, some 2], none⟩,
      ⟨some 179, .total .addWrap, some 2, [.val 127, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 180, .total .ne, some 3, [.val 128, .val 179], [some 2, some 2], none⟩], .cbr (.val 180) ⟨13, []⟩ ⟨14, []⟩⟩,
    ⟨[], #[], .br ⟨10, [.val 164, .val 166, .val 168, .val 170, .val 172, .val 174, .val 176, .val 178, .val 124, .val 125, .val 126, .val 179, .val 128, .val 129, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 181, .total .xor, some 0, [.val 126, .val 125], [some 0, some 0], none⟩], .br ⟨10, [.val 164, .val 166, .val 168, .val 170, .val 172, .val 174, .val 176, .val 178, .val 181, .val 125, .val 126, .val 127, .val 128, .val 129, .int 1 (some 2)]⟩⟩]⟩

def heads1.ops.f_50_1 : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.f_50_1", [], [1], (some 2), [], (some "f_50_1"), none, false, false, false, false, (some 3), true⟩, [], some #[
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
    ⟨[], #[], .br ⟨3, [.int 0 (some 2)]⟩⟩,
    ⟨[(23, 2)], #[], .br ⟨7, [.int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2), .int 0 (some 2)]⟩⟩,
    ⟨[], #[], .br ⟨6, [.int 4294967295 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 24, .cast .sat, some 2, [.val 0], [some 1], none⟩], .br ⟨6, [.val 24]⟩⟩,
    ⟨[(25, 2)], #[], .br ⟨3, [.val 25]⟩⟩,
    ⟨[(26, 2), (27, 2), (28, 2), (29, 2), (30, 2), (31, 2), (32, 2), (33, 2), (34, 2), (35, 2), (36, 2), (37, 2)], #[
      ⟨some 38, .total .xor, some 2, [.val 23, .int 4462 (some 2)], [some 2, some 2], none⟩,
      ⟨some 39, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 40, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 41, .cast .wrap, some 2, [.val 40], [some 0], none⟩,
      ⟨some 42, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 43, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 44, .cast .wrap, some 2, [.val 43], [some 0], none⟩,
      ⟨some 45, .cast .exact, some 0, [.val 38], [some 2], none⟩,
      ⟨some 46, .total .mulWrap, some 0, [.val 45, .int 9121 (some 0)], [some 0, some 0], none⟩,
      ⟨some 47, .total .and, some 0, [.val 46, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 48, .total .shlWrap, some 0, [.val 47, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 49, .total .shrWrap, some 0, [.val 48, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 50, .total .addWrap, some 0, [.val 49, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 51, .cast .wrap, some 2, [.int 1436390385 (some 0)], [some 0], none⟩,
      ⟨some 52, .total .shrWrap, some 0, [.int 1436390385 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 53, .cast .wrap, some 2, [.val 52], [some 0], none⟩,
      ⟨some 54, .total .eq, some 3, [.val 49, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 55, .total .eq, some 3, [.val 50, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 56, .select, some 2, [.val 55, .val 53, .val 39], [some 3, some 2, some 2], none⟩,
      ⟨some 57, .select, some 2, [.val 54, .val 51, .val 56], [some 3, some 2, some 2], none⟩,
      ⟨some 58, .total .eq, some 3, [.val 49, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 59, .total .eq, some 3, [.val 50, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 60, .select, some 2, [.val 59, .val 53, .val 41], [some 3, some 2, some 2], none⟩,
      ⟨some 61, .select, some 2, [.val 58, .val 51, .val 60], [some 3, some 2, some 2], none⟩,
      ⟨some 62, .total .eq, some 3, [.val 49, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 63, .total .eq, some 3, [.val 50, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 64, .select, some 2, [.val 63, .val 53, .val 42], [some 3, some 2, some 2], none⟩,
      ⟨some 65, .select, some 2, [.val 62, .val 51, .val 64], [some 3, some 2, some 2], none⟩,
      ⟨some 66, .total .eq, some 3, [.val 49, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 67, .total .eq, some 3, [.val 50, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 68, .select, some 2, [.val 67, .val 53, .val 44], [some 3, some 2, some 2], none⟩,
      ⟨some 69, .select, some 2, [.val 66, .val 51, .val 68], [some 3, some 2, some 2], none⟩,
      ⟨some 70, .total .eq, some 3, [.val 49, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 71, .total .eq, some 3, [.val 50, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 72, .select, some 2, [.val 71, .val 53, .val 26], [some 3, some 2, some 2], none⟩,
      ⟨some 73, .select, some 2, [.val 70, .val 51, .val 72], [some 3, some 2, some 2], none⟩,
      ⟨some 74, .total .eq, some 3, [.val 49, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 75, .total .eq, some 3, [.val 50, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 76, .select, some 2, [.val 75, .val 53, .val 27], [some 3, some 2, some 2], none⟩,
      ⟨some 77, .select, some 2, [.val 74, .val 51, .val 76], [some 3, some 2, some 2], none⟩,
      ⟨some 78, .total .eq, some 3, [.val 49, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 79, .total .eq, some 3, [.val 50, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 80, .select, some 2, [.val 79, .val 53, .val 28], [some 3, some 2, some 2], none⟩,
      ⟨some 81, .select, some 2, [.val 78, .val 51, .val 80], [some 3, some 2, some 2], none⟩,
      ⟨some 82, .total .eq, some 3, [.val 49, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 83, .total .eq, some 3, [.val 50, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 84, .select, some 2, [.val 83, .val 53, .val 29], [some 3, some 2, some 2], none⟩,
      ⟨some 85, .select, some 2, [.val 82, .val 51, .val 84], [some 3, some 2, some 2], none⟩,
      ⟨some 86, .total .eq, some 3, [.val 49, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 87, .total .eq, some 3, [.val 50, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 88, .select, some 2, [.val 87, .val 53, .val 30], [some 3, some 2, some 2], none⟩,
      ⟨some 89, .select, some 2, [.val 86, .val 51, .val 88], [some 3, some 2, some 2], none⟩,
      ⟨some 90, .total .eq, some 3, [.val 49, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 91, .total .eq, some 3, [.val 50, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 92, .select, some 2, [.val 91, .val 53, .val 31], [some 3, some 2, some 2], none⟩,
      ⟨some 93, .select, some 2, [.val 90, .val 51, .val 92], [some 3, some 2, some 2], none⟩,
      ⟨some 94, .total .eq, some 3, [.val 49, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 95, .total .eq, some 3, [.val 50, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 96, .select, some 2, [.val 95, .val 53, .val 32], [some 3, some 2, some 2], none⟩,
      ⟨some 97, .select, some 2, [.val 94, .val 51, .val 96], [some 3, some 2, some 2], none⟩,
      ⟨some 98, .total .eq, some 3, [.val 49, .int 11 (some 0)], [some 0, some 0], none⟩,
      ⟨some 99, .total .eq, some 3, [.val 50, .int 11 (some 0)], [some 0, some 0], none⟩,
      ⟨some 100, .select, some 2, [.val 99, .val 53, .val 33], [some 3, some 2, some 2], none⟩,
      ⟨some 101, .select, some 2, [.val 98, .val 51, .val 100], [some 3, some 2, some 2], none⟩,
      ⟨some 102, .total .eq, some 3, [.val 49, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 103, .total .eq, some 3, [.val 50, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 104, .select, some 2, [.val 103, .val 53, .val 34], [some 3, some 2, some 2], none⟩,
      ⟨some 105, .select, some 2, [.val 102, .val 51, .val 104], [some 3, some 2, some 2], none⟩,
      ⟨some 106, .total .eq, some 3, [.val 49, .int 13 (some 0)], [some 0, some 0], none⟩,
      ⟨some 107, .total .eq, some 3, [.val 50, .int 13 (some 0)], [some 0, some 0], none⟩,
      ⟨some 108, .select, some 2, [.val 107, .val 53, .val 35], [some 3, some 2, some 2], none⟩,
      ⟨some 109, .select, some 2, [.val 106, .val 51, .val 108], [some 3, some 2, some 2], none⟩,
      ⟨some 110, .total .eq, some 3, [.val 49, .int 14 (some 0)], [some 0, some 0], none⟩,
      ⟨some 111, .total .eq, some 3, [.val 50, .int 14 (some 0)], [some 0, some 0], none⟩,
      ⟨some 112, .select, some 2, [.val 111, .val 53, .val 36], [some 3, some 2, some 2], none⟩,
      ⟨some 113, .select, some 2, [.val 110, .val 51, .val 112], [some 3, some 2, some 2], none⟩,
      ⟨some 114, .total .eq, some 3, [.val 49, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 115, .total .eq, some 3, [.val 50, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 116, .select, some 2, [.val 115, .val 53, .val 37], [some 3, some 2, some 2], none⟩,
      ⟨some 117, .select, some 2, [.val 114, .val 51, .val 116], [some 3, some 2, some 2], none⟩,
      ⟨some 118, .total .subWrap, some 0, [.int 8538 (some 0), .val 46], [some 0, some 0], none⟩,
      ⟨some 119, .total .xor, some 0, [.val 118, .val 46], [some 0, some 0], none⟩,
      ⟨some 120, .total .mulWrap, some 0, [.val 119, .int 4615 (some 0)], [some 0, some 0], none⟩,
      ⟨some 121, .cast .exact, some 0, [.val 57], [some 2], none⟩,
      ⟨some 122, .cast .exact, some 0, [.val 61], [some 2], none⟩,
      ⟨some 123, .total .shlWrap, some 0, [.val 122, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 124, .total .or, some 0, [.val 121, .val 123], [some 0, some 0], none⟩,
      ⟨some 125, .total .xor, some 0, [.val 120, .val 124], [some 0, some 0], none⟩,
      ⟨some 126, .cast .wrap, some 2, [.val 125], [some 0], none⟩,
      ⟨some 127, .total .addWrap, some 2, [.val 126, .int 8192 (some 2)], [some 2, some 2], none⟩,
      ⟨some 128, .total .addWrap, some 2, [.val 127, .int 1505 (some 2)], [some 2, some 2], none⟩,
      ⟨some 129, .cast .wrap, some 2, [.val 125], [some 0], none⟩,
      ⟨some 130, .total .xor, some 2, [.val 128, .val 129], [some 2, some 2], none⟩], .ret (some (.val 130))⟩]⟩

def heads1.ops.f_55_28 : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.f_55_28", [], [0, 0, 1, 0], (some 0), [], (some "f_55_28"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 0), (1, 0), (2, 1), (3, 0)], #[
      ⟨some 4, .total .shlWrap, some 0, [.val 1, .int 19 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .shrWrap, some 0, [.val 3, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.int 9515 (some 0), .val 5], [some 0, some 0], none⟩,
      ⟨some 7, .total .or, some 0, [.val 6, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .eq, some 3, [.val 7, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .eq, some 3, [.val 7, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .select, some 0, [.val 9, .int 1 (some 0), .val 7], [some 3, some 0, some 0], none⟩,
      ⟨some 11, .arith .div, some 0, [.val 4, .val 10], [some 0, some 0], some 5⟩,
      ⟨some 12, .select, some 0, [.val 8, .int 0 (some 0), .val 11], [some 3, some 0, some 0], none⟩,
      ⟨some 13, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 14, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 15, .cast .wrap, some 2, [.val 14], [some 0], none⟩,
      ⟨some 16, .cast .wrap, some 2, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 17, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .cast .wrap, some 2, [.val 17], [some 0], none⟩,
      ⟨some 19, .total .shrWrap, some 0, [.val 0, .int 61 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .eq, some 3, [.val 3, .val 19], [some 0, some 0], none⟩], .cbr (.val 20) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 0), .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 10766778328722186742 (some 0), .val 1, .int 3673097168 (some 2), .val 12, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 21, .total .or, some 0, [.val 12, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 22, .total .eq, some 3, [.val 21, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 23, .total .eq, some 3, [.val 21, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 24, .select, some 0, [.val 23, .int 1 (some 0), .val 21], [some 3, some 0, some 0], none⟩,
      ⟨some 25, .arith .div, some 0, [.int 6419 (some 0), .val 24], [some 0, some 0], some 6⟩,
      ⟨some 26, .select, some 0, [.val 22, .int 0 (some 0), .val 25], [some 3, some 0, some 0], none⟩,
      ⟨some 27, .total .mulWrap, some 0, [.val 26, .val 21], [some 0, some 0], none⟩,
      ⟨some 28, .total .subWrap, some 0, [.int 6419 (some 0), .val 27], [some 0, some 0], none⟩,
      ⟨some 29, .total .shlWrap, some 0, [.int 5120 (some 0), .val 28], [some 0, some 0], none⟩,
      ⟨some 30, .total .shrWrap, some 0, [.val 29, .int 19 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .lt, some 3, [.val 2, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 32, .total .eq, some 3, [.val 2, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 33, .total .gt, some 3, [.val 2, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 34, .select, some 2, [.val 33, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 35, .select, some 2, [.val 32, .int 1 (some 2), .val 34], [some 3, some 2, some 2], none⟩,
      ⟨some 36, .select, some 2, [.val 31, .int 0 (some 2), .val 35], [some 3, some 2, some 2], none⟩,
      ⟨some 37, .total .ne, some 3, [.val 36, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 38, .total .eq, some 3, [.val 36, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 39, .total .eq, some 3, [.val 36, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 40, .total .or, some 3, [.val 38, .val 39], [some 3, some 3], none⟩,
      ⟨some 41, .total .and, some 3, [.val 37, .val 40], [some 3, some 3], none⟩], .cbr (.val 41) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(42, 0), (43, 0), (44, 0), (45, 2), (46, 0), (47, 0), (48, 2), (49, 0), (50, 2)], #[], .br ⟨10, [.val 13, .val 46, .val 47, .val 48, .val 49, .val 50]⟩⟩,
    ⟨[], #[
      ⟨some 51, .total .lt, some 3, [.val 2, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 52, .total .eq, some 3, [.val 2, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 53, .total .gt, some 3, [.val 2, .float .f64 4751297606873776128], [some 1, some 1], none⟩,
      ⟨some 54, .select, some 2, [.val 53, .int 2 (some 2), .int 3 (some 2)], [some 3, some 2, some 2], none⟩,
      ⟨some 55, .select, some 2, [.val 52, .int 1 (some 2), .val 54], [some 3, some 2, some 2], none⟩,
      ⟨some 56, .select, some 2, [.val 51, .int 0 (some 2), .val 55], [some 3, some 2, some 2], none⟩,
      ⟨some 57, .total .ne, some 3, [.val 56, .int 0 (some 2)], [some 2, some 2], none⟩,
      ⟨some 58, .total .eq, some 3, [.val 56, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 59, .total .eq, some 3, [.val 56, .int 2 (some 2)], [some 2, some 2], none⟩,
      ⟨some 60, .total .or, some 3, [.val 58, .val 59], [some 3, some 3], none⟩,
      ⟨some 61, .total .and, some 3, [.val 57, .val 60], [some 3, some 3], none⟩], .cbr (.val 61) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[], .br ⟨6, [.val 30, .val 1, .val 12, .int 0 (some 2), .int 1 (some 2)]⟩⟩,
    ⟨[(62, 0), (63, 0), (64, 0), (65, 2), (66, 2)], #[], .br ⟨3, [.val 62, .val 63, .val 64, .val 65, .int 0 (some 0), .int 0 (some 0), .int 0 (some 2), .int 0 (some 0), .val 66]⟩⟩,
    ⟨[], #[], .br ⟨9, [.val 30, .val 1, .val 12, .int 4294967295 (some 2), .int 1 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 67, .cast .sat, some 2, [.val 2], [some 1], none⟩], .br ⟨9, [.val 30, .val 1, .val 12, .val 67, .int 1 (some 2)]⟩⟩,
    ⟨[(68, 0), (69, 0), (70, 0), (71, 2), (72, 2)], #[], .br ⟨6, [.val 68, .val 69, .val 70, .val 71, .val 72]⟩⟩,
    ⟨[(73, 2), (74, 0), (75, 0), (76, 2), (77, 0), (78, 2)], #[
      ⟨some 79, .total .eq, some 3, [.val 78, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 79) ⟨11, []⟩ ⟨12, []⟩⟩,
    ⟨[], #[
      ⟨some 80, .cast .exact, some 0, [.val 45], [some 2], none⟩,
      ⟨some 81, .total .shrWrap, some 0, [.int 5385121289583599429 (some 0), .val 80], [some 0, some 0], none⟩,
      ⟨some 82, .cast .wrap, some 2, [.val 81], [some 0], none⟩], .br ⟨10, [.val 82, .val 42, .val 43, .int 5120 (some 2), .val 44, .int 2 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 83, .total .xor, some 0, [.val 74, .val 77], [some 0, some 0], none⟩,
      ⟨some 84, .cast .exact, some 0, [.val 76], [some 2], none⟩,
      ⟨some 85, .total .addWrap, some 0, [.val 83, .val 84], [some 0, some 0], none⟩,
      ⟨some 86, .cast .exact, some 0, [.val 73], [some 2], none⟩,
      ⟨some 87, .total .addWrap, some 0, [.val 86, .int 1067094119 (some 0)], [some 0, some 0], none⟩,
      ⟨some 88, .total .addWrap, some 0, [.val 87, .val 85], [some 0, some 0], none⟩,
      ⟨some 89, .total .and, some 0, [.val 75, .int 1944720979439591201 (some 0)], [some 0, some 0], none⟩,
      ⟨some 90, .total .xor, some 0, [.val 88, .val 89], [some 0, some 0], none⟩], .ret (some (.val 90))⟩]⟩

def heads1.ops.f_55_28_typed : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.f_55_28_typed", [], [4, 0, 1, 0], (some 4), [], none, none, false, false, false, false, (some 7), true⟩, [], some #[
    ⟨[(0, 4), (1, 0), (2, 1), (3, 0)], #[
      ⟨some 4, .cast .wrap, some 0, [.val 0], [some 4], none⟩,
      ⟨some 5, .call 2, some 0, [.val 4, .val 1, .val 2, .val 3], [some 0, some 0, some 1, some 0], some 8⟩,
      ⟨some 6, .cast .wrap, some 4, [.val 5], [some 0], none⟩], .ret (some (.val 6))⟩]⟩

def heads1.ops.f_12_57_typed : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.f_12_57_typed", [], [4], (some 1), [], none, none, false, false, false, false, (some 9), true⟩, [], some #[
    ⟨[(0, 4)], #[
      ⟨some 1, .cast .wrap, some 0, [.val 0], [some 4], none⟩,
      ⟨some 2, .call 0, some 1, [.val 1], [some 0], some 10⟩], .ret (some (.val 2))⟩]⟩

def heads1.ops.f_50_1_typed : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.f_50_1_typed", [], [1], (some 5), [], none, none, false, false, false, false, (some 11), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 1, some 2, [.val 0], [some 1], some 12⟩,
      ⟨some 2, .cast .wrap, some 5, [.val 1], [some 2], none⟩], .ret (some (.val 2))⟩]⟩

def heads1 : Module := ⟨heads1.tables, .checked, #[
    some heads1.ops.f_12_57,
    some heads1.ops.f_50_1,
    some heads1.ops.f_55_28,
    some heads1.ops.f_55_28_typed,
    some heads1.ops.f_12_57_typed,
    some heads1.ops.f_50_1_typed]⟩

abbrev heads1.at.ops.f_12_57 : FnId := 0
abbrev heads1.at.ops.f_50_1 : FnId := 1
abbrev heads1.at.ops.f_55_28 : FnId := 2
abbrev heads1.at.ops.f_55_28_typed : FnId := 3
abbrev heads1.at.ops.f_12_57_typed : FnId := 4
abbrev heads1.at.ops.f_50_1_typed : FnId := 5

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_f_12_57

def old_f_12_57.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xa9007fff#32, .word 0xa9017fff#32, .word 0xd299f722#32, .word 0xf2b31ca2#32,
    .word 0xf2c504e2#32, .word 0xf2eeac82#32, .word 0xca020001#32, .word 0xcb010001#32, .word 0xca020021#32,
    .word 0xb2400003#32, .word 0xd2846b24#32, .word 0x9ac30882#32, .word 0x9b039042#32, .word 0xd283fba3#32,
    .word 0x9b037c21#32, .word 0xca010042#32, .word 0xd2813a61#32, .word 0x9b017c42#32, .word 0x12828121#32,
    .word 0x6b01005f#32, .word 0x540001c8#32, .word 0xd37e0841#32, .word 0xd27d0421#32, .word 0x52827d23#32,
    .word 0x1b027c63#32, .word 0xb8216be3#32, .word 0x1e63005e#32, .word 0xd2c20001#32, .word 0xf2e806e1#32,
    .word 0x9e67003f#32, .word 0x1e7f2bdf#32, .word 0x1e7f23d0#32, .word 0x54000129#32, .word 0xca000042#32,
    .word 0xb94003e0#32, .word 0x8b020000#32, .word 0x1e630000#32, .word 0x1e63501f#32, .word 0x1e7f2800#32,
    .word 0x910083ff#32, .word 0xd65f03c0#32, .word 0xd37e0841#32, .word 0xb8616be4#32, .word 0x72000884#32,
    .word 0x54fffea0#32, .word 0x52800003#32, .word 0xd37e0887#32, .word 0x910003e5#32, .word 0xb86768a1#32,
    .word 0x32000021#32, .word 0x1ac10881#32, .word 0xd37e0821#32, .word 0x4a030086#32, .word 0xb82168a6#32,
    .word 0x11000463#32, .word 0x6b03009f#32, .word 0x54ffff01#32, .word 0x17ffffe8#32]

def old_f_12_57.unit : Fn where
  code := old_f_12_57.code
  sig := ⟨[.x], .x, 32, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], true⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 32, []⟩⟩,
    ⟨35, [.x], ⟨1, [(0, .junk), (1, .junk), (2, .full (.var .x 0)), (3, .junk), (4, .junk), (5, .junk), (6, .junk), (7, .junk)] ++ scratchD, .junk, 0, []⟩⟩,
    ⟨49, [.x, .x, .w, .w, .x], ⟨5, [(0, .full (.var .x 0)), (1, .junk), (2, .full (.var .x 1)), (3, .full (.var .w 2)), (4, .full (.var .w 3)), (5, .frame 0), (6, .junk), (7, .full (.var .x 4))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_12_57.L8c (x2 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  ld32 m (0#64) >>= fun (v1 : BitVec 32) =>
  let v3 : BitVec 64 := f64_of_u32 ((v1.setWidth 64 + x2).setWidth 32)
  let v4 : BitVec 64 := fadd64 v3 (0x401a000000000000#64)
  some v4

def old_f_12_57.Lc4 (x0 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) (w4 : BitVec 32) (x7 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  ld32 m x7 >>= fun (v5 : BitVec 32) =>
  st32 32 m (((w4 / (v5 ||| 1#32)).setWidth 64 &&& 7#64) <<< 2) (w4 ^^^ w3) >>= fun (m : Mem) =>
  let v10 : BitVec 32 := w3 + 1#32
  if w4 != v10 then
    old_f_12_57.Lc4 x0 x2 v10 w4 x7 m
  else
    old_f_12_57.L8c (x2 ^^^ x0) m
partial_fixpoint

def old_f_12_57.start (x0 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  st64 32 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (8#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (0x10#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (0x18#64) (0#64) >>= fun (m : Mem) =>
  let v3 : BitVec 64 := (x0 - (x0 ^^^ 0x7564282798e5cfb9#64)) ^^^ 0x7564282798e5cfb9#64
  let v4 : BitVec 64 := x0 ||| 1#64
  let v9 : BitVec 64 := ((0x2359#64 - ((0x2359#64 / v4) * v4)) ^^^ (v3 * 0x1fdd#64)) * 0x9d3#64
  if (0xffffebf6#32).ult (v9.setWidth 32) then
    old_f_12_57.L8c v9 m
  else
    st32 32 m (((v9 &&& 7#64) <<< 2) ^^^ 0x18#64) (0x13e9#32 * v9.setWidth 32) >>= fun (m : Mem) =>
    let v13 : BitVec 64 := f64_of_u32 (v9.setWidth 32)
    let v14 : BitVec 64 := fadd64 v13 (0x4037100000000000#64)
    let v15 : BitVec 32 := fcmp64 v13 v14
    if (v15 == 0#32) || (v15 == 1#32) then
      ld32 m ((v9 &&& 7#64) <<< 2) >>= fun (v17 : BitVec 32) =>
      let v18 : BitVec 32 := v17 &&& 7#32
      if v18 == 0#32 then
        old_f_12_57.L8c (v9 ^^^ x0) m
      else
        old_f_12_57.Lc4 x0 v9 (0#32) v18 ((v18.setWidth 64 &&& 7#64) <<< 2) m
    else
      old_f_12_57.L8c (v9 ^^^ x0) m

def old_f_12_57 (x0 : BitVec 64) : Option (BitVec 64) :=
  old_f_12_57.start x0 noMem

def old_f_12_57.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_12_57.code fun _ => 0

lift_check old_f_12_57

theorem old_f_12_57.correct (img : Mem) (base : BitVec 64) (hl : old_f_12_57.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_f_12_57 x0 = some r → ∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 32 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_12_57.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

stave_check old_f_12_57 Ir.Code.heads1.at.ops.f_12_57

theorem old_f_12_57.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads1.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_12_57.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_f_12_57 x0 = some r → (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 32 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads1 Ir.Code.heads1.at.ops.f_12_57 [A64Stave.U x0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_12_57.same W hf hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

#print axioms old_f_12_57.joined
theorem old_f_12_57.typed_ok : A64Stave.wrapK Ir.Code.heads1 Ir.Code.heads1.at.ops.f_12_57_typed Ir.Code.heads1.at.ops.f_12_57 [.i64] .f64 = true := by
  kernel_exact (Eq.refl true)

theorem old_f_12_57.typed (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads1.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_12_57.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (a0 : BitVec 64) (h0 : gpr s 0 = a0) :
    A64Stave.HasSig Ir.Code.heads1 Ir.Code.heads1.at.ops.f_12_57_typed [.i64] .f64 ∧
    ∀ r, old_f_12_57 a0 = some r → (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 32 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads1 Ir.Code.heads1.at.ops.f_12_57_typed [A64Stave.I a0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m := by
  have h := A64Stave.entry_F (old_f_12_57.same W hf hl) Ir.Code.heads1.at.ops.f_12_57_typed .f64 [A64Stave.TArg.mk .i64 a0] old_f_12_57.typed_ok rfl rfl rfl hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 h.2.1

#print axioms old_f_12_57.typed

end old_f_12_57

section old_f_50_1

def old_f_50_1.code : List Slot :=
  [.word 0xd10103ff#32, .word 0x1e602018#32, .word 0x5400004a#32, .word 0x1400001d#32, .word 0xb26b6be0#32,
    .word 0xf2e83de0#32, .word 0x9e67001f#32, .word 0x12800001#32, .word 0x1e7f2010#32, .word 0x5400004a#32,
    .word 0x1e790001#32, .word 0x52822dc0#32, .word 0x4a000021#32, .word 0xa9007fff#32, .word 0xd2847420#32,
    .word 0x9b007c21#32, .word 0xd37d0822#32, .word 0xd2927e23#32, .word 0xf2aab3a3#32, .word 0xf8226be3#32,
    .word 0xd2842b40#32, .word 0xcb010000#32, .word 0xca010000#32, .word 0xd28240e1#32, .word 0x9b017c00#32,
    .word 0xf94003e1#32, .word 0xca010000#32, .word 0x11400801#32, .word 0x11178421#32, .word 0x4a000020#32,
    .word 0x910103ff#32, .word 0xd65f03c0#32, .word 0x52800001#32, .word 0x17ffffea#32]

def old_f_50_1.unit : Fn where
  code := old_f_50_1.code
  sig := ⟨[.x], .w, 64, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [64], false⟩
  lo := 0
  size := 64
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 64, []⟩⟩,
    ⟨11, [.w], ⟨1, [(0, .junk), (1, .full (.var .w 0))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_50_1.L2c (w1 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  st64 64 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 64 m (8#64) (0#64) >>= fun (m : Mem) =>
  let v2 : BitVec 64 := (w1 ^^^ 0x116e#32).setWidth 64 * 0x23a1#64
  st64 64 m ((v2 &&& 7#64) <<< 3) (0x559d93f1#64) >>= fun (m : Mem) =>
  ld64 m (0#64) >>= fun (v7 : BitVec 64) =>
  let v8 : BitVec 64 := (((0x215a#64 - v2) ^^^ v2) * 0x1207#64) ^^^ v7
  some (((v8.setWidth 32 + 0x2000#32) + 0x5e1#32) ^^^ v8.setWidth 32)

def old_f_50_1.start (d0 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v1 : BitVec 32 := fcmp64 d0 (0#64)
  if (v1 != 0#32) && ((v1 == 1#32) || (v1 == 2#32)) then
    let v2 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
    if (v2 != 0#32) && ((v2 == 1#32) || (v2 == 2#32)) then
      old_f_50_1.L2c (0xffffffff#32) m
    else
      let v3 : BitVec 32 := f64_to_u32 d0
      old_f_50_1.L2c v3 m
  else
    old_f_50_1.L2c (0#32) m

def old_f_50_1 (d0 : BitVec 64) : Option (BitVec 32) :=
  old_f_50_1.start d0 noMem

def old_f_50_1.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_50_1.code fun _ => 0

lift_check old_f_50_1

theorem old_f_50_1.correct (img : Mem) (base : BitVec 64) (hl : old_f_50_1.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∀ r, old_f_50_1 d0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_50_1.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1

stave_check old_f_50_1 Ir.Code.heads1.at.ops.f_50_1

theorem old_f_50_1.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads1.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_50_1.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∀ r, old_f_50_1 d0 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads1 Ir.Code.heads1.at.ops.f_50_1 [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_50_1.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1

#print axioms old_f_50_1.joined
theorem old_f_50_1.typed_ok : A64Stave.wrapK Ir.Code.heads1 Ir.Code.heads1.at.ops.f_50_1_typed Ir.Code.heads1.at.ops.f_50_1 [.f64] .i8 = true := by
  kernel_exact (Eq.refl true)

theorem old_f_50_1.typed (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads1.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_50_1.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (a0 : BitVec 64) (h0 : low64 s 0 = a0) :
    A64Stave.HasSig Ir.Code.heads1 Ir.Code.heads1.at.ops.f_50_1_typed [.f64] .i8 ∧
    ∀ r, old_f_50_1 a0 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 64 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads1 Ir.Code.heads1.at.ops.f_50_1_typed [A64Stave.F64 a0] m
      fun v n => v = some (A64Stave.I (r.setWidth 8)) ∧ n = m := by
  have h := A64Stave.entry_F (old_f_50_1.same W hf hl) Ir.Code.heads1.at.ops.f_50_1_typed .i8 [A64Stave.TArg.mk .f64 a0] old_f_50_1.typed_ok rfl rfl rfl hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 h.2.1

#print axioms old_f_50_1.typed

end old_f_50_1

section old_f_55_28

def old_f_55_28.code : List Slot :=
  [.word 0xd10103ff#32, .word 0xd36db024#32, .word 0xd284a563#32, .word 0xca421c63#32, .word 0xb2400063#32,
    .word 0x9ac30883#32, .word 0xa9007fff#32, .word 0xeb40f45f#32, .word 0x54000540#32, .word 0xb2400060#32,
    .word 0xd2832264#32, .word 0x9ac00882#32, .word 0x9b009042#32, .word 0xd2828000#32, .word 0x9ac22000#32,
    .word 0xd353fc00#32, .word 0x1e602018#32, .word 0x5400004a#32, .word 0x1400001e#32, .word 0xb26b6be2#32,
    .word 0xf2e83de2#32, .word 0x9e67005f#32, .word 0x12800004#32, .word 0x1e7f2010#32, .word 0x5400004a#32,
    .word 0x1e790004#32, .word 0xd283e8a2#32, .word 0xf2a040c2#32, .word 0xf2d96902#32, .word 0xf2e95762#32,
    .word 0x9ac42442#32, .word 0xb90003e2#32, .word 0x52828002#32, .word 0xca030000#32, .word 0x8b224002#32,
    .word 0xb94003e0#32, .word 0xd2920ce3#32, .word 0xf2a7f343#32, .word 0x8b030000#32, .word 0x8b020000#32,
    .word 0xd283e422#32, .word 0xf2abd7e2#32, .word 0xf2c12da2#32, .word 0xf2e35fa2#32, .word 0x8a020021#32,
    .word 0xca010000#32, .word 0x910103ff#32, .word 0xd65f03c0#32, .word 0x52800004#32, .word 0x17ffffe9#32,
    .word 0x52807a02#32, .word 0x72bb5de2#32, .word 0xd2843ec0#32, .word 0xf2ab5b80#32, .word 0xf2c8fb00#32,
    .word 0xf2f2ad60#32, .word 0x17ffffe9#32]

def old_f_55_28.unit : Fn where
  code := old_f_55_28.code
  sig := ⟨[.x, .x, .x, .x], .x, 64, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [0, 1, 64, 2], false⟩
  lo := 0
  size := 64
  heads := [
    ⟨0, [.x, .x, .x, .x], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (64, .low (.var .x 2)), (2, .full (.var .x 3))], .junk, 64, []⟩⟩,
    ⟨26, [.x, .x, .x, .w], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .junk), (3, .full (.var .x 2)), (4, .full (.var .w 3))] ++ scratchD, .junk, 0, []⟩⟩,
    ⟨33, [.x, .x, .w, .x], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .w 2)), (3, .full (.var .x 3)), (4, .junk)] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_f_55_28.L84 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (x3 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  ld32 m (0#64) >>= fun (v6 : BitVec 32) =>
  let v8 : BitVec 64 := (v6.setWidth 64 + 0x3f9a9067#64) + ((x0 ^^^ x3) + w2.setWidth 64)
  some (v8 ^^^ (x1 &&& 0x1afd096d5ebf1f21#64))

def old_f_55_28.L68 (x0 : BitVec 64) (x1 : BitVec 64) (x3 : BitVec 64) (w4 : BitVec 32) (m : Mem) : Option (BitVec 64) :=
  st32 64 m (0#64) ((0x4abbcb4802061f45#64 >>> ((w4.setWidth 64).toNat % 64)).setWidth 32) >>= fun (m : Mem) =>
  old_f_55_28.L84 x0 x1 (0x1400#32) x3 m

def old_f_55_28.start (x0 : BitVec 64) (x1 : BitVec 64) (d0 : BitVec 64) (x2 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  let v7 : BitVec 64 := (x1 <<< 19) / ((0x252b#64 ^^^ (x2 >>> 7)) ||| 1#64)
  st64 64 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 64 m (8#64) (0#64) >>= fun (m : Mem) =>
  if x2 == (x0 >>> 61) then
    old_f_55_28.L84 (0x956b47d85adc21f6#64) x1 (0xdaef03d0#32) v7 m
  else
    let v8 : BitVec 64 := v7 ||| 1#64
    let v11 : BitVec 64 := 0x1400#64 <<< ((0x1913#64 - ((0x1913#64 / v8) * v8)).toNat % 64)
    let v12 : BitVec 64 := v11 >>> 19
    let v13 : BitVec 32 := fcmp64 d0 (0#64)
    if (v13 != 0#32) && ((v13 == 1#32) || (v13 == 2#32)) then
      let v14 : BitVec 32 := fcmp64 d0 (0x41efffffffe00000#64)
      if (v14 != 0#32) && ((v14 == 1#32) || (v14 == 2#32)) then
        old_f_55_28.L68 v12 x1 v7 (0xffffffff#32) m
      else
        let v15 : BitVec 32 := f64_to_u32 d0
        old_f_55_28.L68 v12 x1 v7 v15 m
    else
      old_f_55_28.L68 v12 x1 v7 (0#32) m

def old_f_55_28 (x0 : BitVec 64) (x1 : BitVec 64) (d0 : BitVec 64) (x2 : BitVec 64) : Option (BitVec 64) :=
  old_f_55_28.start x0 x1 d0 x2 noMem

def old_f_55_28.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_55_28.code fun _ => 0

lift_check old_f_55_28

theorem old_f_55_28.correct (img : Mem) (base : BitVec 64) (hl : old_f_55_28.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (x0 : BitVec 64) (x1 : BitVec 64) (d0 : BitVec 64) (x2 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : low64 s 0 = d0) (h3 : gpr s 2 = x2) :
    ∀ r, old_f_55_28 x0 x1 d0 x2 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_55_28.meets hl) [.x x0, .x x1, .x d0, .x x2] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1

stave_check old_f_55_28 Ir.Code.heads1.at.ops.f_55_28

theorem old_f_55_28.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads1.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_55_28.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (x0 : BitVec 64) (x1 : BitVec 64) (d0 : BitVec 64) (x2 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : low64 s 0 = d0) (h3 : gpr s 2 = x2) :
    ∀ r, old_f_55_28 x0 x1 d0 x2 = some r → (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads1 Ir.Code.heads1.at.ops.f_55_28 [A64Stave.U x0, A64Stave.U x1, A64Stave.F64 d0, A64Stave.U x2] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_55_28.same W hf hl) [.x x0, .x x1, .x d0, .x x2] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1

#print axioms old_f_55_28.joined
theorem old_f_55_28.typed_ok : A64Stave.wrapK Ir.Code.heads1 Ir.Code.heads1.at.ops.f_55_28_typed Ir.Code.heads1.at.ops.f_55_28 [.i64, .u64, .f64, .u64] .i64 = true := by
  kernel_exact (Eq.refl true)

theorem old_f_55_28.typed (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.heads1.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_55_28.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (a0 : BitVec 64) (a1 : BitVec 64) (a2 : BitVec 64) (a3 : BitVec 64) (h0 : gpr s 0 = a0) (h1 : gpr s 1 = a1) (h2 : low64 s 0 = a2) (h3 : gpr s 2 = a3) :
    A64Stave.HasSig Ir.Code.heads1 Ir.Code.heads1.at.ops.f_55_28_typed [.i64, .u64, .f64, .u64] .i64 ∧
    ∀ r, old_f_55_28 a0 a1 a2 a3 = some r → (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.heads1 Ir.Code.heads1.at.ops.f_55_28_typed [A64Stave.I a0, A64Stave.U a1, A64Stave.F64 a2, A64Stave.U a3] m
      fun v n => v = some (A64Stave.I r) ∧ n = m := by
  have h := A64Stave.entry_F (old_f_55_28.same W hf hl) Ir.Code.heads1.at.ops.f_55_28_typed .i64 [A64Stave.TArg.mk .i64 a0, A64Stave.TArg.mk .u64 a1, A64Stave.TArg.mk .f64 a2, A64Stave.TArg.mk .u64 a3] old_f_55_28.typed_ok rfl rfl rfl hp rfl ⟨h0, h1, h2, h3, trivial⟩
  kernel_exact And.intro h.1 h.2.1

#print axioms old_f_55_28.typed

end old_f_55_28

