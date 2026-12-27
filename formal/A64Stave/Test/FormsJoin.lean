import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def forms.types : Types where
  keys := #[
    .int false .w64,
    .int false .w32,
    .bool,
    .int true .w32,
    .int true .w64]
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
    ⟨4, 4, []⟩,
    ⟨8, 8, []⟩]

def forms.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := forms.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.fill",
    site "src/ops.stv" 42 19 "ops.walk",
    site "src/ops.stv" 122 19 "ops.narrow",
    site "src/ops.stv" 130 19 "ops.wide",
    site "src/ops.stv" 139 19 "ops.fives"]
  statics := #[]
  main := none
  init := none
  cell := none

def forms.ops.fill : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.fill", [], [0], (some 0), [], (some "fill"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .and, some 0, [.val 0, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .shlWrap, some 0, [.val 1, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .shrWrap, some 0, [.val 0, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .and, some 0, [.val 3, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .shrWrap, some 0, [.val 0, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 7, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .cast .wrap, some 1, [.val 7], [some 0], none⟩,
      ⟨some 9, .cast .wrap, some 1, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 10, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 11, .cast .wrap, some 1, [.val 10], [some 0], none⟩,
      ⟨some 12, .cast .wrap, some 1, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 13, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .cast .wrap, some 1, [.val 13], [some 0], none⟩,
      ⟨some 15, .cast .wrap, some 1, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 16, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .cast .wrap, some 1, [.val 16], [some 0], none⟩,
      ⟨some 18, .total .shrWrap, some 0, [.val 2, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 19, .cast .wrap, some 1, [.val 5], [some 0], none⟩,
      ⟨some 20, .total .eq, some 2, [.val 18, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .select, some 1, [.val 20, .val 19, .val 6], [some 2, some 1, some 1], none⟩,
      ⟨some 22, .total .eq, some 2, [.val 18, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 23, .select, some 1, [.val 22, .val 19, .val 8], [some 2, some 1, some 1], none⟩,
      ⟨some 24, .total .eq, some 2, [.val 18, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .select, some 1, [.val 24, .val 19, .val 9], [some 2, some 1, some 1], none⟩,
      ⟨some 26, .total .eq, some 2, [.val 18, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .select, some 1, [.val 26, .val 19, .val 11], [some 2, some 1, some 1], none⟩,
      ⟨some 28, .total .eq, some 2, [.val 18, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .select, some 1, [.val 28, .val 19, .val 12], [some 2, some 1, some 1], none⟩,
      ⟨some 30, .total .eq, some 2, [.val 18, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .select, some 1, [.val 30, .val 19, .val 14], [some 2, some 1, some 1], none⟩,
      ⟨some 32, .total .eq, some 2, [.val 18, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 33, .select, some 1, [.val 32, .val 19, .val 15], [some 2, some 1, some 1], none⟩,
      ⟨some 34, .total .eq, some 2, [.val 18, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .select, some 1, [.val 34, .val 19, .val 17], [some 2, some 1, some 1], none⟩,
      ⟨some 36, .total .shlWrap, some 0, [.val 4, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 37, .total .shrWrap, some 0, [.val 36, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 38, .total .eq, some 2, [.val 37, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 39, .total .eq, some 2, [.val 37, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 40, .total .eq, some 2, [.val 37, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 41, .total .eq, some 2, [.val 37, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .total .eq, some 2, [.val 37, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .total .eq, some 2, [.val 37, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 44, .total .eq, some 2, [.val 37, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 45, .select, some 1, [.val 44, .val 33, .val 35], [some 2, some 1, some 1], none⟩,
      ⟨some 46, .select, some 1, [.val 43, .val 31, .val 45], [some 2, some 1, some 1], none⟩,
      ⟨some 47, .select, some 1, [.val 42, .val 29, .val 46], [some 2, some 1, some 1], none⟩,
      ⟨some 48, .select, some 1, [.val 41, .val 27, .val 47], [some 2, some 1, some 1], none⟩,
      ⟨some 49, .select, some 1, [.val 40, .val 25, .val 48], [some 2, some 1, some 1], none⟩,
      ⟨some 50, .select, some 1, [.val 39, .val 23, .val 49], [some 2, some 1, some 1], none⟩,
      ⟨some 51, .select, some 1, [.val 38, .val 21, .val 50], [some 2, some 1, some 1], none⟩,
      ⟨some 52, .cast .exact, some 0, [.val 23], [some 1], none⟩,
      ⟨some 53, .cast .exact, some 0, [.val 51], [some 1], none⟩,
      ⟨some 54, .total .shlWrap, some 0, [.val 53, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 55, .total .or, some 0, [.val 52, .val 54], [some 0, some 0], none⟩], .ret (some (.val 55))⟩]⟩

def forms.ops.walk : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.walk", [], [0], (some 0), [], (some "walk"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .and, some 0, [.val 0, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .shlWrap, some 0, [.val 1, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 4, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .cast .wrap, some 1, [.val 4], [some 0], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.int 0 (some 0)], [some 0], none⟩,
      ⟨some 7, .total .shrWrap, some 0, [.int 0 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .cast .wrap, some 1, [.val 7], [some 0], none⟩,
      ⟨some 9, .total .eq, some 2, [.val 2, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.val 0))⟩,
    ⟨[], #[], .br ⟨3, [.val 0, .int 0 (some 0), .val 2]⟩⟩,
    ⟨[(10, 0), (11, 0), (12, 0)], #[], .br ⟨4, [.int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .val 3, .val 5, .val 6, .val 8, .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .val 10, .val 11, .val 12]⟩⟩,
    ⟨[(13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 0), (30, 0), (31, 0)], #[
      ⟨some 32, .total .shlWrap, some 0, [.val 30, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 33, .total .shrWrap, some 0, [.val 32, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 34, .total .addWrap, some 0, [.val 33, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .cast .wrap, some 1, [.val 29], [some 0], none⟩,
      ⟨some 36, .total .shrWrap, some 0, [.val 29, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 37, .cast .wrap, some 1, [.val 36], [some 0], none⟩,
      ⟨some 38, .total .eq, some 2, [.val 33, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 39, .total .eq, some 2, [.val 34, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 40, .select, some 1, [.val 39, .val 37, .val 13], [some 2, some 1, some 1], none⟩,
      ⟨some 41, .select, some 1, [.val 38, .val 35, .val 40], [some 2, some 1, some 1], none⟩,
      ⟨some 42, .total .eq, some 2, [.val 33, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .total .eq, some 2, [.val 34, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 44, .select, some 1, [.val 43, .val 37, .val 14], [some 2, some 1, some 1], none⟩,
      ⟨some 45, .select, some 1, [.val 42, .val 35, .val 44], [some 2, some 1, some 1], none⟩,
      ⟨some 46, .total .eq, some 2, [.val 33, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 47, .total .eq, some 2, [.val 34, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 48, .select, some 1, [.val 47, .val 37, .val 15], [some 2, some 1, some 1], none⟩,
      ⟨some 49, .select, some 1, [.val 46, .val 35, .val 48], [some 2, some 1, some 1], none⟩,
      ⟨some 50, .total .eq, some 2, [.val 33, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 51, .total .eq, some 2, [.val 34, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 52, .select, some 1, [.val 51, .val 37, .val 16], [some 2, some 1, some 1], none⟩,
      ⟨some 53, .select, some 1, [.val 50, .val 35, .val 52], [some 2, some 1, some 1], none⟩,
      ⟨some 54, .total .eq, some 2, [.val 33, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 55, .total .eq, some 2, [.val 34, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 56, .select, some 1, [.val 55, .val 37, .val 17], [some 2, some 1, some 1], none⟩,
      ⟨some 57, .select, some 1, [.val 54, .val 35, .val 56], [some 2, some 1, some 1], none⟩,
      ⟨some 58, .total .eq, some 2, [.val 33, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 59, .total .eq, some 2, [.val 34, .int 5 (some 0)], [some 0, some 0], none⟩,
      ⟨some 60, .select, some 1, [.val 59, .val 37, .val 18], [some 2, some 1, some 1], none⟩,
      ⟨some 61, .select, some 1, [.val 58, .val 35, .val 60], [some 2, some 1, some 1], none⟩,
      ⟨some 62, .total .eq, some 2, [.val 33, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 63, .total .eq, some 2, [.val 34, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 64, .select, some 1, [.val 63, .val 37, .val 19], [some 2, some 1, some 1], none⟩,
      ⟨some 65, .select, some 1, [.val 62, .val 35, .val 64], [some 2, some 1, some 1], none⟩,
      ⟨some 66, .total .eq, some 2, [.val 33, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 67, .total .eq, some 2, [.val 34, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 68, .select, some 1, [.val 67, .val 37, .val 20], [some 2, some 1, some 1], none⟩,
      ⟨some 69, .select, some 1, [.val 66, .val 35, .val 68], [some 2, some 1, some 1], none⟩,
      ⟨some 70, .total .eq, some 2, [.val 33, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 71, .total .eq, some 2, [.val 34, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 72, .select, some 1, [.val 71, .val 37, .val 21], [some 2, some 1, some 1], none⟩,
      ⟨some 73, .select, some 1, [.val 70, .val 35, .val 72], [some 2, some 1, some 1], none⟩,
      ⟨some 74, .total .eq, some 2, [.val 33, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 75, .total .eq, some 2, [.val 34, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 76, .select, some 1, [.val 75, .val 37, .val 22], [some 2, some 1, some 1], none⟩,
      ⟨some 77, .select, some 1, [.val 74, .val 35, .val 76], [some 2, some 1, some 1], none⟩,
      ⟨some 78, .total .eq, some 2, [.val 33, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 79, .total .eq, some 2, [.val 34, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 80, .select, some 1, [.val 79, .val 37, .val 23], [some 2, some 1, some 1], none⟩,
      ⟨some 81, .select, some 1, [.val 78, .val 35, .val 80], [some 2, some 1, some 1], none⟩,
      ⟨some 82, .total .eq, some 2, [.val 33, .int 11 (some 0)], [some 0, some 0], none⟩,
      ⟨some 83, .total .eq, some 2, [.val 34, .int 11 (some 0)], [some 0, some 0], none⟩,
      ⟨some 84, .select, some 1, [.val 83, .val 37, .val 24], [some 2, some 1, some 1], none⟩,
      ⟨some 85, .select, some 1, [.val 82, .val 35, .val 84], [some 2, some 1, some 1], none⟩,
      ⟨some 86, .total .eq, some 2, [.val 33, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 87, .total .eq, some 2, [.val 34, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 88, .select, some 1, [.val 87, .val 37, .val 25], [some 2, some 1, some 1], none⟩,
      ⟨some 89, .select, some 1, [.val 86, .val 35, .val 88], [some 2, some 1, some 1], none⟩,
      ⟨some 90, .total .eq, some 2, [.val 33, .int 13 (some 0)], [some 0, some 0], none⟩,
      ⟨some 91, .total .eq, some 2, [.val 34, .int 13 (some 0)], [some 0, some 0], none⟩,
      ⟨some 92, .select, some 1, [.val 91, .val 37, .val 26], [some 2, some 1, some 1], none⟩,
      ⟨some 93, .select, some 1, [.val 90, .val 35, .val 92], [some 2, some 1, some 1], none⟩,
      ⟨some 94, .total .eq, some 2, [.val 33, .int 14 (some 0)], [some 0, some 0], none⟩,
      ⟨some 95, .total .eq, some 2, [.val 34, .int 14 (some 0)], [some 0, some 0], none⟩,
      ⟨some 96, .select, some 1, [.val 95, .val 37, .val 27], [some 2, some 1, some 1], none⟩,
      ⟨some 97, .select, some 1, [.val 94, .val 35, .val 96], [some 2, some 1, some 1], none⟩,
      ⟨some 98, .total .eq, some 2, [.val 33, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 99, .total .eq, some 2, [.val 34, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 100, .select, some 1, [.val 99, .val 37, .val 28], [some 2, some 1, some 1], none⟩,
      ⟨some 101, .select, some 1, [.val 98, .val 35, .val 100], [some 2, some 1, some 1], none⟩,
      ⟨some 102, .total .shrWrap, some 0, [.val 29, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 103, .total .addWrap, some 0, [.val 102, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 104, .total .shlWrap, some 0, [.val 30, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 105, .total .addWrap, some 0, [.int 8 (some 0), .val 104], [some 0, some 0], none⟩,
      ⟨some 106, .total .ne, some 2, [.val 31, .val 105], [some 0, some 0], none⟩], .cbr (.val 106) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 107, .total .addWrap, some 0, [.val 30, .int 1 (some 0)], [some 0, some 0], none⟩], .br ⟨4, [.val 41, .val 45, .val 49, .val 53, .val 57, .val 61, .val 65, .val 69, .val 73, .val 77, .val 81, .val 85, .val 89, .val 93, .val 97, .val 101, .val 103, .val 107, .val 31]⟩⟩,
    ⟨[], #[
      ⟨some 108, .cast .exact, some 0, [.val 57], [some 1], none⟩,
      ⟨some 109, .cast .exact, some 0, [.val 61], [some 1], none⟩,
      ⟨some 110, .total .shlWrap, some 0, [.val 109, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 111, .total .or, some 0, [.val 108, .val 110], [some 0, some 0], none⟩,
      ⟨some 112, .total .xor, some 0, [.val 103, .val 111], [some 0, some 0], none⟩], .ret (some (.val 112))⟩]⟩

def forms.ops.narrow : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.narrow", [], [1, 0], (some 1), [], (some "narrow"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[(0, 1), (1, 0)], #[
      ⟨some 2, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 3, .total .and, some 1, [.val 2, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .total .shlWrap, some 1, [.val 0, .int 16 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .cast .wrap, some 3, [.val 4], [some 1], none⟩,
      ⟨some 6, .total .shrWrap, some 3, [.val 5, .int 16 (some 3)], [some 3, some 3], none⟩,
      ⟨some 7, .cast .wrap, some 1, [.val 6], [some 3], none⟩,
      ⟨some 8, .total .subWrap, some 1, [.val 3, .val 7], [some 1, some 1], none⟩,
      ⟨some 9, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 10, .total .and, some 1, [.val 9, .int 65535 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .shlWrap, some 1, [.val 10, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 12, .total .addWrap, some 1, [.val 0, .val 11], [some 1, some 1], none⟩,
      ⟨some 13, .total .addWrap, some 1, [.val 12, .val 8], [some 1, some 1], none⟩], .ret (some (.val 13))⟩]⟩

def forms.ops.wide : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.wide", [], [0, 0], (some 0), [], (some "wide"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 3, .cast .exact, some 0, [.val 2], [some 1], none⟩,
      ⟨some 4, .total .and, some 0, [.val 3, .int 255 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .addWrap, some 0, [.val 0, .val 4], [some 0, some 0], none⟩,
      ⟨some 6, .total .and, some 0, [.val 1, .int 65535 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .total .shlWrap, some 0, [.val 6, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .cast .wrap, some 1, [.val 0], [some 0], none⟩,
      ⟨some 9, .cast .exact, some 0, [.val 8], [some 1], none⟩,
      ⟨some 10, .total .shlWrap, some 0, [.val 9, .int 56 (some 0)], [some 0, some 0], none⟩,
      ⟨some 11, .cast .wrap, some 4, [.val 10], [some 0], none⟩,
      ⟨some 12, .total .shrWrap, some 4, [.val 11, .int 56 (some 4)], [some 4, some 4], none⟩,
      ⟨some 13, .cast .wrap, some 0, [.val 12], [some 4], none⟩,
      ⟨some 14, .total .subWrap, some 0, [.val 7, .val 13], [some 0, some 0], none⟩,
      ⟨some 15, .cast .wrap, some 4, [.val 1], [some 0], none⟩,
      ⟨some 16, .total .shrWrap, some 4, [.val 15, .int 15 (some 4)], [some 4, some 4], none⟩,
      ⟨some 17, .cast .wrap, some 0, [.val 16], [some 4], none⟩,
      ⟨some 18, .total .addWrap, some 0, [.val 5, .val 17], [some 0, some 0], none⟩,
      ⟨some 19, .total .addWrap, some 0, [.val 18, .val 14], [some 0, some 0], none⟩], .ret (some (.val 19))⟩]⟩

def forms.ops.fives : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.fives", [], [0], (some 1), [], (some "fives"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .and, some 0, [.val 0, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .shlWrap, some 0, [.val 1, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .and, some 0, [.val 0, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .cast .wrap, some 1, [.int 21474836485 (some 0)], [some 0], none⟩,
      ⟨some 5, .total .shrWrap, some 0, [.int 21474836485 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.val 5], [some 0], none⟩,
      ⟨some 7, .cast .wrap, some 1, [.int 21474836485 (some 0)], [some 0], none⟩,
      ⟨some 8, .total .shrWrap, some 0, [.int 21474836485 (some 0), .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .cast .wrap, some 1, [.val 8], [some 0], none⟩,
      ⟨some 10, .total .shrWrap, some 0, [.val 2, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 11, .total .eq, some 2, [.val 10, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .total .eq, some 2, [.val 10, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .total .eq, some 2, [.val 10, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .select, some 1, [.val 13, .val 7, .val 9], [some 2, some 1, some 1], none⟩,
      ⟨some 15, .select, some 1, [.val 12, .val 6, .val 14], [some 2, some 1, some 1], none⟩,
      ⟨some 16, .select, some 1, [.val 11, .val 4, .val 15], [some 2, some 1, some 1], none⟩,
      ⟨some 17, .cast .wrap, some 1, [.val 0], [some 0], none⟩,
      ⟨some 18, .total .addWrap, some 1, [.val 16, .val 17], [some 1, some 1], none⟩,
      ⟨some 19, .total .shrWrap, some 0, [.val 2, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .eq, some 2, [.val 19, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .select, some 1, [.val 20, .val 18, .val 4], [some 2, some 1, some 1], none⟩,
      ⟨some 22, .total .eq, some 2, [.val 19, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 23, .select, some 1, [.val 22, .val 18, .val 6], [some 2, some 1, some 1], none⟩,
      ⟨some 24, .total .eq, some 2, [.val 19, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .select, some 1, [.val 24, .val 18, .val 7], [some 2, some 1, some 1], none⟩,
      ⟨some 26, .total .eq, some 2, [.val 19, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .select, some 1, [.val 26, .val 18, .val 9], [some 2, some 1, some 1], none⟩,
      ⟨some 28, .total .shrWrap, some 0, [.val 3, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .total .eq, some 2, [.val 28, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 30, .total .eq, some 2, [.val 28, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .eq, some 2, [.val 28, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 32, .select, some 1, [.val 31, .val 25, .val 27], [some 2, some 1, some 1], none⟩,
      ⟨some 33, .select, some 1, [.val 30, .val 23, .val 32], [some 2, some 1, some 1], none⟩,
      ⟨some 34, .select, some 1, [.val 29, .val 21, .val 33], [some 2, some 1, some 1], none⟩,
      ⟨some 35, .total .xor, some 1, [.val 34, .val 21], [some 1, some 1], none⟩], .ret (some (.val 35))⟩]⟩

def forms : Module := ⟨forms.tables, .checked, #[
    some forms.ops.fill,
    some forms.ops.walk,
    some forms.ops.narrow,
    some forms.ops.wide,
    some forms.ops.fives]⟩

abbrev forms.at.ops.fill : FnId := 0
abbrev forms.at.ops.walk : FnId := 1
abbrev forms.at.ops.narrow : FnId := 2
abbrev forms.at.ops.wide : FnId := 3
abbrev forms.at.ops.fives : FnId := 4

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_fill

def old_fill.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xd37e0803#32, .word 0xd3482802#32, .word 0xd345fc00#32, .word 0xa9007fff#32,
    .word 0xa9017fff#32, .word 0xb8236be0#32, .word 0xb8627be1#32, .word 0xb94007e0#32, .word 0x910083ff#32,
    .word 0xaa018000#32, .word 0xd65f03c0#32]

def old_fill.unit : Fn where
  code := old_fill.code
  sig := ⟨[.x], .x, 32, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 32, []⟩⟩]
  callees := []

def old_fill.start (x0 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  st64 32 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (8#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (0x10#64) (0#64) >>= fun (m : Mem) =>
  st64 32 m (0x18#64) (0#64) >>= fun (m : Mem) =>
  st32 32 m ((x0 &&& 7#64) <<< 2) ((x0 >>> 5).setWidth 32) >>= fun (m : Mem) =>
  ld32 m (((x0 >>> 8) &&& 7#64) <<< 2) >>= fun (v4 : BitVec 32) =>
  ld32 m (4#64) >>= fun (v5 : BitVec 32) =>
  some (v5.setWidth 64 ||| (v4.setWidth 64 <<< 32))

def old_fill (x0 : BitVec 64) : Option (BitVec 64) :=
  old_fill.start x0 noMem

def old_fill.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_fill.code fun _ => 0

lift_check old_fill

theorem old_fill.correct (img : Mem) (base : BitVec 64) (hl : old_fill.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_fill x0 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 32 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_fill.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

stave_check old_fill Ir.Code.forms.at.ops.fill

theorem old_fill.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_fill.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_fill x0 = some r → (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 32 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.fill [A64Stave.U x0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_fill.same W hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

#print axioms old_fill.joined

end old_fill

section old_walk

def old_walk.code : List Slot :=
  [.word 0xd10103ff#32, .word 0xd37d0803#32, .word 0x8b2363e2#32, .word 0xa9017fff#32, .word 0xb4000123#32,
    .word 0x910003e1#32, .word 0xf8008420#32, .word 0xd341fc00#32, .word 0x91000c00#32, .word 0xeb01005f#32,
    .word 0x54ffff81#32, .word 0xf9400be1#32, .word 0xca010000#32, .word 0x910103ff#32, .word 0xd65f03c0#32]

def old_walk.unit : Fn where
  code := old_walk.code
  sig := ⟨[.x], .x, 64, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 64
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 64, []⟩⟩,
    ⟨6, [.x, .x, .x], ⟨3, [(0, .full (.var .x 0)), (1, .ptr 0 3 (.var .x 1)), (2, .ptr 0 0 (.var .x 2)), (3, .junk)], .junk, 0, []⟩⟩]
  callees := []

def old_walk.L18 (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  st64 64 m (x1 <<< 3) x0 >>= fun (m : Mem) =>
  let v4 : BitVec 64 := (x0 >>> 1) + 3#64
  if x2 != (8#64 + (x1 <<< 3)) then
    old_walk.L18 v4 (x1 + 1#64) x2 m
  else
    ld64 m (0x10#64) >>= fun (v5 : BitVec 64) =>
    some (v4 ^^^ v5)
partial_fixpoint

def old_walk.start (x0 : BitVec 64) (m : Mem) : Option (BitVec 64) :=
  let v1 : BitVec 64 := (x0 &&& 7#64) <<< 3
  st64 64 m (0x10#64) (0#64) >>= fun (m : Mem) =>
  st64 64 m (0x18#64) (0#64) >>= fun (m : Mem) =>
  if v1 == 0#64 then
    some x0
  else
    old_walk.L18 x0 (0#64) v1 m

def old_walk (x0 : BitVec 64) : Option (BitVec 64) :=
  old_walk.start x0 noMem

def old_walk.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_walk.code fun _ => 0

lift_check old_walk

theorem old_walk.correct (img : Mem) (base : BitVec 64) (hl : old_walk.Loaded img base) (s : State)
    (hp : Pre img base 64 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_walk x0 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_walk.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

stave_check old_walk Ir.Code.forms.at.ops.walk

theorem old_walk.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_walk.Loaded img base) {s : State}
    (hp : Pre img base 64 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_walk x0 = some r → (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 64 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.walk [A64Stave.U x0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_walk.same W hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

#print axioms old_walk.joined

end old_walk

section old_narrow

def old_narrow.code : List Slot :=
  [.word 0x12001c22#32, .word 0x4b20a042#32, .word 0xb212800#32, .word 0xb020000#32, .word 0xd65f03c0#32]

def old_narrow.unit : Fn where
  code := old_narrow.code
  sig := ⟨[.w, .x], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (1, .full (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_narrow (w0 : BitVec 32) (x1 : BitVec 64) : BitVec 32 :=
  let v5 : BitVec 32 := (w0 + ((x1.setWidth 32 &&& 0xffff#32) <<< 2)) + ((x1.setWidth 32 &&& 0xff#32) - (w0 <<< 16).sshiftRight 16)
  v5

def old_narrow.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_narrow.code fun _ => 0

lift_check old_narrow

theorem old_narrow.correct (img : Mem) (base : BitVec 64) (hl : old_narrow.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_narrow w0 x1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_narrow.meets hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_narrow Ir.Code.forms.at.ops.narrow

theorem old_narrow.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_narrow.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_narrow w0 x1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.narrow [A64Stave.U w0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U (old_narrow w0 x1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_narrow.same W hl) [.w w0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_narrow.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_narrow.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.narrow [A64Stave.U w0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_narrow.joined W hl hp w0 x1 h0 h1⟩

#print axioms old_narrow.joined
#print axioms old_narrow.bytes_ir

end old_narrow

section old_wide

def old_wide.code : List Slot :=
  [.word 0x8b210003#32, .word 0xd37e3c22#32, .word 0xcb208040#32, .word 0x8b813c61#32, .word 0x8b000020#32,
    .word 0xd65f03c0#32]

def old_wide.unit : Fn where
  code := old_wide.code
  sig := ⟨[.x, .x], .x, 0, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (1, .full (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_wide (x0 : BitVec 64) (x1 : BitVec 64) : BitVec 64 :=
  let v4 : BitVec 64 := ((x1 &&& 0xffff#64) <<< 2) - ((x0.setWidth 32).setWidth 64 <<< 56).sshiftRight 56
  let v5 : BitVec 64 := (x0 + ((x1.setWidth 32).setWidth 64 &&& 0xff#64)) + x1.sshiftRight 15
  v5 + v4

def old_wide.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_wide.code fun _ => 0

lift_check old_wide

theorem old_wide.correct (img : Mem) (base : BitVec 64) (hl : old_wide.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_wide x0 x1 ∧ Post 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_wide.meets hl) [.x x0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_wide Ir.Code.forms.at.ops.wide

theorem old_wide.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_wide.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_wide x0 x1 ∧ Post 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.wide [A64Stave.U x0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U (old_wide x0 x1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_wide.same W hl) [.x x0, .x x1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_wide.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_wide.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.wide [A64Stave.U x0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_wide.joined W hl hp x0 x1 h0 h1⟩

#print axioms old_wide.joined
#print axioms old_wide.bytes_ir

end old_wide

section old_fives

def old_fives.code : List Slot :=
  [.word 0x4f0004bf#32, .word 0xd10043ff#32, .word 0xd37e0403#32, .word 0x927e0404#32, .word 0x3d8003ff#32,
    .word 0xb8636be2#32, .word 0xb000040#32, .word 0xb8236be0#32, .word 0xb8646be1#32, .word 0xb94003e0#32,
    .word 0x910043ff#32, .word 0x4a000020#32, .word 0xd65f03c0#32]

def old_fives.unit : Fn where
  code := old_fives.code
  sig := ⟨[.x], .w, 16, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 16
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 16, []⟩⟩]
  callees := []

def old_fives.start (x0 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v1 : BitVec 64 := (x0 &&& 3#64) <<< 2
  st64 16 m (0#64) (0x500000005#64) >>= fun (m : Mem) =>
  st64 16 m (8#64) (0x500000005#64) >>= fun (m : Mem) =>
  ld32 m v1 >>= fun (v3 : BitVec 32) =>
  st32 16 m v1 (v3 + x0.setWidth 32) >>= fun (m : Mem) =>
  ld32 m (x0 &&& 0xc#64) >>= fun (v5 : BitVec 32) =>
  ld32 m (0#64) >>= fun (v6 : BitVec 32) =>
  some (v5 ^^^ v6)

def old_fives (x0 : BitVec 64) : Option (BitVec 32) :=
  old_fives.start x0 noMem

def old_fives.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_fives.code fun _ => 0

lift_check old_fives

theorem old_fives.correct (img : Mem) (base : BitVec 64) (hl : old_fives.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_fives x0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 16 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_fives.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

stave_check old_fives Ir.Code.forms.at.ops.fives

theorem old_fives.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_fives.Loaded img base) {s : State}
    (hp : Pre img base 16 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∀ r, old_fives x0 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 16 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.forms Ir.Code.forms.at.ops.fives [A64Stave.U x0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_fives.same W hl) [.x x0] hp rfl ⟨h0, trivial⟩).1

#print axioms old_fives.joined

end old_fives

