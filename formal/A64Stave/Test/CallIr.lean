import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def call.types : Types where
  keys := #[
    .int false .w32,
    .int false .w64,
    .bool]
  shapes := #[
    none,
    none,
    none]
  lays := #[
    ⟨4, 4, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩]

def call.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := call.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "src/ops.stv" 0 8 "ops.f_1_3",
    site "src/ops.stv" 89 27 "ops.f_1_3",
    site "src/ops.stv" 543 88 "ops.f_1_3",
    site "src/ops.stv" 0 8 "ops.f_4_19",
    site "src/ops.stv" 50 26 "ops.f_4_19",
    site "src/ops.stv" 0 8 "ops.f_13_20",
    site "src/ops.stv" 0 8 "ops.f_13_54",
    site "src/ops.stv" 0 8 "ops.f_13_6",
    site "src/ops.stv" 0 8 "ops.f_30_46",
    site "src/ops.stv" 2 19 "ops.f_30_46",
    site "src/ops.stv" 3 48 "ops.f_30_46",
    site "src/ops.stv" 5 23 "ops.f_30_46",
    site "src/ops.stv" 6 23 "ops.f_30_46",
    site "src/ops.stv" 9 23 "ops.f_30_46"]
  statics := #[]
  main := none
  init := none
  cell := none

def call.ops.f_1_3 : Fn :=
  fn 0 "ops.f_1_3" [0, 1, 0] (some 1) false 0 #[
    ⟨[(0, 0), (1, 1), (2, 0)], #[
      ⟨some 3, .cast .exact, some 1, [.val 2], [some 0], none⟩,
      ⟨some 4, .total .xor, some 1, [.val 3, .val 1], [some 1, some 1], none⟩,
      ⟨some 5, .cast .exact, some 1, [.val 0], [some 0], none⟩,
      ⟨some 6, .total .xor, some 1, [.val 5, .int 808584070418109285 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .total .xor, some 1, [.val 6, .val 4], [some 1, some 1], none⟩,
      ⟨some 8, .total .addWrap, some 1, [.val 7, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .le, some 2, [.val 7, .int 18446744073709541982 (some 1)], [some 1, some 1], none⟩], .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 0, .val 1, .val 2, .val 7, .int 4 (some 1), .val 8, .int 1 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 10, .arith .div, some 1, [.val 7, .int 7 (some 1)], [some 1, some 1], some 1⟩,
      ⟨some 11, .total .shlWrap, some 1, [.val 10, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 12, .total .subWrap, some 1, [.val 11, .val 10], [some 1, some 1], none⟩,
      ⟨some 13, .total .subWrap, some 1, [.val 7, .val 12], [some 1, some 1], none⟩], .br ⟨3, [.val 0, .val 1, .val 2, .val 7, .val 13, .val 8, .int 1 (some 0)]⟩⟩,
    ⟨[(14, 0), (15, 1), (16, 0), (17, 1), (18, 1), (19, 1), (20, 0)], #[], .br ⟨4, [.int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .val 20]⟩⟩,
    ⟨[(21, 0), (22, 1), (23, 0), (24, 1), (25, 0), (26, 1), (27, 1), (28, 0), (29, 1), (30, 0), (31, 1), (32, 0), (33, 0), (34, 1), (35, 0), (36, 1), (37, 1), (38, 0), (39, 1), (40, 0), (41, 1), (42, 0), (43, 1), (44, 1), (45, 1), (46, 1), (47, 1), (48, 0), (49, 1), (50, 1), (51, 0), (52, 1), (53, 1), (54, 1), (55, 1), (56, 0), (57, 0), (58, 1), (59, 1), (60, 0), (61, 1), (62, 1), (63, 1), (64, 1), (65, 1), (66, 0), (67, 0), (68, 1), (69, 1), (70, 0), (71, 1), (72, 1), (73, 0), (74, 0), (75, 1), (76, 0), (77, 0), (78, 1), (79, 1), (80, 0), (81, 1), (82, 1), (83, 0)], #[
      ⟨some 84, .total .eq, some 2, [.val 83, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 84) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 85, .total .xor, some 1, [.val 17, .val 18], [some 1, some 1], none⟩,
      ⟨some 86, .total .or, some 0, [.val 14, .int 3498 (some 0)], [some 0, some 0], none⟩,
      ⟨some 87, .total .shlWrap, some 0, [.val 16, .val 14], [some 0, some 0], none⟩,
      ⟨some 88, .total .mulWrap, some 1, [.val 85, .int 7024284662969649087 (some 1)], [some 1, some 1], none⟩,
      ⟨some 89, .total .mulWrap, some 0, [.val 87, .val 86], [some 0, some 0], none⟩,
      ⟨some 90, .total .addWrap, some 1, [.val 88, .int 3519 (some 1)], [some 1, some 1], none⟩,
      ⟨some 91, .total .le, some 2, [.val 90, .val 15], [some 1, some 1], none⟩], .cbr (.val 91) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 92, .total .eq, some 2, [.val 83, .int 2 (some 0)], [some 0, some 0], none⟩], .cbr (.val 92) ⟨11, []⟩ ⟨12, []⟩⟩,
    ⟨[], #[
      ⟨some 93, .total .mulWrap, some 1, [.val 85, .int 17793734138816284576 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 14, .val 15, .val 16, .val 93, .val 89, .val 19, .int 0 (some 1), .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 94, .total .subWrap, some 1, [.val 88, .val 19], [some 1, some 1], none⟩,
      ⟨some 95, .total .addWrap, some 1, [.val 15, .val 94], [some 1, some 1], none⟩,
      ⟨some 96, .total .addWrap, some 1, [.val 15, .val 94], [some 1, some 1], none⟩,
      ⟨some 97, .total .lt, some 2, [.val 96, .val 15], [some 1, some 1], none⟩], .cbr (.val 97) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[
      ⟨some 98, .total .subWrap, some 1, [.val 88, .val 15], [some 1, some 1], none⟩], .br ⟨4, [.val 14, .val 15, .val 16, .val 98, .val 89, .val 19, .val 94, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 99, .total .mulWrap, some 1, [.val 85, .int 17793734138816284576 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 14, .val 15, .val 16, .val 99, .val 89, .val 19, .val 94, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 100, .total .lt, some 2, [.val 26, .val 24], [some 1, some 1], none⟩,
      ⟨some 101, .total .le, some 2, [.val 25, .int 2695819692 (some 0)], [some 0, some 0], none⟩,
      ⟨some 102, .total .or, some 2, [.val 100, .val 101], [some 2, some 2], none⟩], .cbr (.val 102) ⟨13, []⟩ ⟨14, []⟩⟩,
    ⟨[], #[
      ⟨some 103, .total .eq, some 2, [.val 83, .int 3 (some 0)], [some 0, some 0], none⟩], .cbr (.val 103) ⟨17, []⟩ ⟨18, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 4 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 104, .total .and, some 1, [.val 22, .int 7488 (some 1)], [some 1, some 1], none⟩,
      ⟨some 105, .total .xor, some 1, [.val 104, .val 24], [some 1, some 1], none⟩,
      ⟨some 106, .total .shrWrap, some 0, [.val 25, .int 29 (some 0)], [some 0, some 0], none⟩,
      ⟨some 107, .total .subWrap, some 0, [.val 25, .val 106], [some 0, some 0], none⟩,
      ⟨some 108, .total .and, some 0, [.val 107, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 109, .total .shlWrap, some 1, [.val 105, .int 4 (some 1)], [some 1, some 1], none⟩,
      ⟨some 110, .total .addWrap, some 1, [.val 105, .val 109], [some 1, some 1], none⟩,
      ⟨some 111, .total .shlWrap, some 1, [.val 110, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 112, .total .addWrap, some 1, [.val 105, .val 111], [some 1, some 1], none⟩,
      ⟨some 113, .total .shlWrap, some 1, [.val 112, .int 8 (some 1)], [some 1, some 1], none⟩,
      ⟨some 114, .total .addWrap, some 1, [.val 112, .val 113], [some 1, some 1], none⟩,
      ⟨some 115, .total .eq, some 2, [.val 108, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 115) ⟨15, []⟩ ⟨16, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 21, .val 22, .val 23, .val 114, .val 25, .val 26, .val 22, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 4 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 116, .total .xor, some 1, [.val 22, .int 2647 (some 1)], [some 1, some 1], none⟩,
      ⟨some 117, .total .not, some 1, [.val 26], [some 1], none⟩,
      ⟨some 118, .total .and, some 1, [.val 22, .val 117], [some 1, some 1], none⟩,
      ⟨some 119, .total .subWrap, some 1, [.int 3534 (some 1), .val 116], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 21, .val 22, .val 23, .val 114, .val 25, .int 0 (some 0), .val 26, .val 108, .val 119, .val 118, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 3 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 120, .total .xor, some 1, [.val 31, .val 37], [some 1, some 1], none⟩,
      ⟨some 121, .total .addWrap, some 0, [.val 33, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 122, .total .shlWrap, some 1, [.val 120, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 123, .total .addWrap, some 1, [.val 120, .val 122], [some 1, some 1], none⟩,
      ⟨some 124, .total .shlWrap, some 1, [.val 123, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 125, .total .addWrap, some 1, [.val 120, .val 124], [some 1, some 1], none⟩,
      ⟨some 126, .total .shlWrap, some 1, [.val 125, .int 9 (some 1)], [some 1, some 1], none⟩,
      ⟨some 127, .total .addWrap, some 1, [.val 125, .val 126], [some 1, some 1], none⟩,
      ⟨some 128, .total .xor, some 1, [.val 127, .val 36], [some 1, some 1], none⟩,
      ⟨some 129, .total .ne, some 2, [.val 35, .val 121], [some 0, some 0], none⟩], .cbr (.val 129) ⟨19, []⟩ ⟨20, []⟩⟩,
    ⟨[], #[
      ⟨some 130, .total .eq, some 2, [.val 83, .int 4 (some 0)], [some 0, some 0], none⟩], .cbr (.val 130) ⟨21, []⟩ ⟨22, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 128, .val 32, .val 121, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 3 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 28, .val 29, .val 30, .val 128, .val 32, .val 34, .val 29, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 4 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 131, .total .subWrap, some 1, [.val 41, .int 2112 (some 1)], [some 1, some 1], none⟩,
      ⟨some 132, .total .shrWrap, some 1, [.val 131, .int 17 (some 1)], [some 1, some 1], none⟩,
      ⟨some 133, .total .xor, some 1, [.val 41, .val 132], [some 1, some 1], none⟩,
      ⟨some 134, .total .mulWrap, some 1, [.val 133, .int 7282454763844892553 (some 1)], [some 1, some 1], none⟩,
      ⟨some 135, .total .and, some 1, [.val 39, .int 5480668595423177505 (some 1)], [some 1, some 1], none⟩,
      ⟨some 136, .total .xor, some 1, [.val 135, .val 134], [some 1, some 1], none⟩,
      ⟨some 137, .total .shrWrap, some 0, [.val 40, .val 42], [some 0, some 0], none⟩,
      ⟨some 138, .total .xor, some 0, [.val 137, .int 8622 (some 0)], [some 0, some 0], none⟩,
      ⟨some 139, .total .addWrap, some 0, [.val 40, .int 2120 (some 0)], [some 0, some 0], none⟩,
      ⟨some 140, .total .addWrap, some 0, [.val 138, .int 69 (some 0)], [some 0, some 0], none⟩,
      ⟨some 141, .total .mulWrap, some 1, [.val 136, .int 3445686845892382607 (some 1)], [some 1, some 1], none⟩,
      ⟨some 142, .total .xor, some 0, [.val 139, .int 2856 (some 0)], [some 0, some 0], none⟩,
      ⟨some 143, .total .ne, some 2, [.val 140, .val 137], [some 0, some 0], none⟩,
      ⟨some 144, .select, some 1, [.val 143, .int 6028 (some 1), .int 4771 (some 1)], [some 2, some 1, some 1], none⟩,
      ⟨some 145, .total .xor, some 1, [.val 141, .int 4771 (some 1)], [some 1, some 1], none⟩,
      ⟨some 146, .total .shlWrap, some 1, [.val 145, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 147, .total .addWrap, some 1, [.val 145, .val 146], [some 1, some 1], none⟩,
      ⟨some 148, .total .shlWrap, some 1, [.val 147, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 149, .total .addWrap, some 1, [.val 145, .val 148], [some 1, some 1], none⟩,
      ⟨some 150, .total .shlWrap, some 1, [.val 149, .int 4 (some 1)], [some 1, some 1], none⟩,
      ⟨some 151, .total .addWrap, some 1, [.val 149, .val 150], [some 1, some 1], none⟩,
      ⟨some 152, .total .le, some 2, [.val 142, .val 40], [some 0, some 0], none⟩,
      ⟨some 153, .total .lt, some 2, [.val 38, .val 139], [some 0, some 0], none⟩,
      ⟨some 154, .total .and, some 2, [.val 152, .val 153], [some 2, some 2], none⟩], .cbr (.val 154) ⟨23, []⟩ ⟨24, []⟩⟩,
    ⟨[], #[
      ⟨some 155, .total .eq, some 2, [.val 83, .int 5 (some 0)], [some 0, some 0], none⟩], .cbr (.val 155) ⟨27, []⟩ ⟨28, []⟩⟩,
    ⟨[], #[
      ⟨some 156, .total .or, some 1, [.val 43, .int 9955 (some 1)], [some 1, some 1], none⟩,
      ⟨some 157, .total .xor, some 1, [.val 156, .val 151], [some 1, some 1], none⟩,
      ⟨some 158, .total .shlWrap, some 1, [.val 39, .int 16 (some 1)], [some 1, some 1], none⟩,
      ⟨some 159, .total .mulWrap, some 0, [.val 139, .int 7757 (some 0)], [some 0, some 0], none⟩,
      ⟨some 160, .total .addWrap, some 0, [.int 18973622 (some 0), .val 159], [some 0, some 0], none⟩,
      ⟨some 161, .total .subWrap, some 0, [.int 4771 (some 0), .val 138], [some 0, some 0], none⟩,
      ⟨some 162, .total .mulWrap, some 1, [.val 157, .int 3301 (some 1)], [some 1, some 1], none⟩,
      ⟨some 163, .total .and, some 0, [.val 160, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 164, .total .eq, some 2, [.val 163, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 164) ⟨25, []⟩ ⟨26, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 39, .val 144, .val 151, .val 138, .val 43, .val 44, .val 139, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 5 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 165, .total .xor, some 1, [.val 158, .val 162], [some 1, some 1], none⟩,
      ⟨some 166, .cast .exact, some 1, [.val 161], [some 0], none⟩,
      ⟨some 167, .total .addWrap, some 1, [.val 165, .val 166], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 39, .val 144, .val 167, .val 138, .val 43, .val 44, .val 139, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 5 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 168, .total .shlWrap, some 1, [.val 39, .int 19 (some 1)], [some 1, some 1], none⟩,
      ⟨some 169, .total .subWrap, some 1, [.int 18446744073709545557 (some 1), .val 168], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 162, .val 39, .int 0 (some 0), .val 163, .val 144, .val 161, .val 138, .val 43, .val 44, .val 139, .val 169, .val 158, .int 8 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 170, .cast .wrap, some 0, [.val 45], [some 1], none⟩,
      ⟨some 171, .total .and, some 0, [.int 29 (some 0), .val 170], [some 0, some 0], none⟩,
      ⟨some 172, .total .addWrap, some 1, [.val 47, .val 45], [some 1, some 1], none⟩,
      ⟨some 173, .total .or, some 0, [.val 171, .int 34 (some 0)], [some 0, some 0], none⟩,
      ⟨some 174, .total .xor, some 1, [.val 47, .int 7352836678894568639 (some 1)], [some 1, some 1], none⟩,
      ⟨some 175, .cast .exact, some 1, [.val 173], [some 0], none⟩,
      ⟨some 176, .total .shrWrap, some 1, [.val 172, .val 175], [some 1, some 1], none⟩,
      ⟨some 177, .total .xor, some 1, [.val 176, .val 47], [some 1, some 1], none⟩,
      ⟨some 178, .total .shrWrap, some 1, [.int 9595 (some 1), .val 45], [some 1, some 1], none⟩,
      ⟨some 179, .total .ne, some 2, [.val 174, .val 45], [some 1, some 1], none⟩,
      ⟨some 180, .total .not, some 1, [.val 49], [some 1], none⟩,
      ⟨some 181, .select, some 1, [.val 179, .val 178, .val 180], [some 2, some 1, some 1], none⟩,
      ⟨some 182, .total .xor, some 1, [.val 177, .val 181], [some 1, some 1], none⟩,
      ⟨some 183, .total .shlWrap, some 1, [.val 45, .int 8 (some 1)], [some 1, some 1], none⟩,
      ⟨some 184, .total .subWrap, some 1, [.val 183, .val 45], [some 1, some 1], none⟩,
      ⟨some 185, .total .mulWrap, some 1, [.val 182, .int 9275 (some 1)], [some 1, some 1], none⟩,
      ⟨some 186, .total .addWrap, some 1, [.val 184, .int 7309020849507320236 (some 1)], [some 1, some 1], none⟩,
      ⟨some 187, .total .xor, some 1, [.val 186, .val 185], [some 1, some 1], none⟩,
      ⟨some 188, .cast .wrap, some 0, [.val 46], [some 1], none⟩,
      ⟨some 189, .total .mulWrap, some 0, [.val 188, .val 48], [some 0, some 0], none⟩,
      ⟨some 190, .total .and, some 0, [.val 48, .int 7990 (some 0)], [some 0, some 0], none⟩,
      ⟨some 191, .total .mulWrap, some 1, [.val 187, .int 8623 (some 1)], [some 1, some 1], none⟩,
      ⟨some 192, .total .le, some 2, [.val 189, .val 51], [some 0, some 0], none⟩], .cbr (.val 192) ⟨29, []⟩ ⟨30, []⟩⟩,
    ⟨[], #[
      ⟨some 193, .total .eq, some 2, [.val 83, .int 6 (some 0)], [some 0, some 0], none⟩], .cbr (.val 193) ⟨33, []⟩ ⟨34, []⟩⟩,
    ⟨[], #[
      ⟨some 194, .total .mulWrap, some 1, [.val 45, .int 4274 (some 1)], [some 1, some 1], none⟩,
      ⟨some 195, .total .addWrap, some 1, [.val 194, .int 85 (some 1)], [some 1, some 1], none⟩,
      ⟨some 196, .total .le, some 2, [.val 191, .val 195], [some 1, some 1], none⟩], .cbr (.val 196) ⟨31, []⟩ ⟨32, []⟩⟩,
    ⟨[], #[
      ⟨some 197, .total .xor, some 1, [.val 183, .int 9380 (some 1)], [some 1, some 1], none⟩,
      ⟨some 198, .total .or, some 1, [.val 183, .int 8767 (some 1)], [some 1, some 1], none⟩,
      ⟨some 199, .total .addWrap, some 1, [.val 197, .val 198], [some 1, some 1], none⟩,
      ⟨some 200, .total .mulWrap, some 1, [.val 199, .int 1827332334133121987 (some 1)], [some 1, some 1], none⟩,
      ⟨some 201, .total .xor, some 1, [.val 200, .val 191], [some 1, some 1], none⟩,
      ⟨some 202, .total .xor, some 1, [.val 201, .int 77 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 183, .val 45, .val 202, .val 46, .val 190, .val 48, .val 49, .val 50, .val 51, .val 184, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 6 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 203, .total .xor, some 1, [.val 183, .val 191], [some 1, some 1], none⟩], .ret (some (.val 203))⟩,
    ⟨[], #[
      ⟨some 204, .total .shrWrap, some 1, [.val 183, .int 33 (some 1)], [some 1, some 1], none⟩,
      ⟨some 205, .total .xor, some 1, [.val 191, .val 204], [some 1, some 1], none⟩,
      ⟨some 206, .total .mulWrap, some 1, [.val 205, .int 8015 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 183, .val 45, .val 206, .val 46, .val 190, .val 48, .val 49, .val 50, .val 51, .val 184, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 6 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 207, .total .lt, some 2, [.int 18446744073709544684 (some 1), .val 52], [some 1, some 1], none⟩], .cbr (.val 207) ⟨35, []⟩ ⟨36, []⟩⟩,
    ⟨[], #[
      ⟨some 208, .total .eq, some 2, [.val 83, .int 7 (some 0)], [some 0, some 0], none⟩], .cbr (.val 208) ⟨37, []⟩ ⟨38, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 7 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 209, .total .shlWrap, some 1, [.val 55, .val 53], [some 1, some 1], none⟩,
      ⟨some 210, .total .xor, some 1, [.val 209, .val 54], [some 1, some 1], none⟩,
      ⟨some 211, .total .mulWrap, some 1, [.val 210, .int 3464176363188663051 (some 1)], [some 1, some 1], none⟩,
      ⟨some 212, .total .or, some 1, [.val 211, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 213, .total .eq, some 2, [.val 212, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 214, .total .eq, some 2, [.val 212, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 215, .select, some 1, [.val 214, .int 1 (some 1), .val 212], [some 2, some 1, some 1], none⟩,
      ⟨some 216, .arith .div, some 1, [.val 53, .val 215], [some 1, some 1], some 2⟩,
      ⟨some 217, .select, some 1, [.val 213, .int 0 (some 1), .val 216], [some 2, some 1, some 1], none⟩,
      ⟨some 218, .total .mulWrap, some 1, [.val 217, .val 212], [some 1, some 1], none⟩,
      ⟨some 219, .total .subWrap, some 1, [.val 53, .val 218], [some 1, some 1], none⟩,
      ⟨some 220, .total .and, some 1, [.val 219, .val 61], [some 1, some 1], none⟩,
      ⟨some 221, .total .xor, some 1, [.val 220, .val 211], [some 1, some 1], none⟩,
      ⟨some 222, .total .mulWrap, some 1, [.val 221, .int 599350709063761083 (some 1)], [some 1, some 1], none⟩,
      ⟨some 223, .total .xor, some 1, [.val 222, .int 48 (some 1)], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 52, .val 53, .val 223, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 7 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 224, .total .xor, some 1, [.val 69, .val 68], [some 1, some 1], none⟩,
      ⟨some 225, .total .xor, some 1, [.val 224, .val 64], [some 1, some 1], none⟩,
      ⟨some 226, .cast .exact, some 1, [.val 70], [some 0], none⟩,
      ⟨some 227, .total .addWrap, some 1, [.int 4771 (some 1), .val 226], [some 1, some 1], none⟩,
      ⟨some 228, .cast .exact, some 1, [.val 67], [some 0], none⟩,
      ⟨some 229, .total .addWrap, some 1, [.val 65, .val 228], [some 1, some 1], none⟩,
      ⟨some 230, .total .addWrap, some 1, [.val 225, .val 227], [some 1, some 1], none⟩,
      ⟨some 231, .total .addWrap, some 1, [.val 229, .val 230], [some 1, some 1], none⟩,
      ⟨some 232, .total .xor, some 1, [.val 62, .val 231], [some 1, some 1], none⟩,
      ⟨some 233, .cast .exact, some 1, [.val 66], [some 0], none⟩,
      ⟨some 234, .total .addWrap, some 1, [.val 232, .val 233], [some 1, some 1], none⟩,
      ⟨some 235, .total .xor, some 1, [.val 234, .val 63], [some 1, some 1], none⟩], .ret (some (.val 235))⟩,
    ⟨[], #[
      ⟨some 236, .total .xor, some 1, [.val 81, .val 71], [some 1, some 1], none⟩,
      ⟨some 237, .total .addWrap, some 0, [.val 73, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 238, .total .mulWrap, some 1, [.val 236, .int 9829 (some 1)], [some 1, some 1], none⟩,
      ⟨some 239, .total .ne, some 2, [.val 74, .val 237], [some 0, some 0], none⟩], .cbr (.val 239) ⟨39, []⟩ ⟨40, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 45, .val 46, .val 47, .val 48, .val 49, .val 50, .val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 238, .val 72, .val 237, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 8 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 240, .total .xor, some 1, [.val 82, .val 238], [some 1, some 1], none⟩,
      ⟨some 241, .cast .exact, some 1, [.val 76], [some 0], none⟩,
      ⟨some 242, .total .addWrap, some 1, [.val 240, .val 241], [some 1, some 1], none⟩], .br ⟨4, [.val 21, .val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .val 38, .val 39, .val 40, .val 41, .val 42, .val 43, .val 44, .val 72, .val 75, .val 242, .val 77, .val 78, .val 79, .val 80, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57, .val 58, .val 59, .val 60, .val 61, .val 62, .val 63, .val 64, .val 65, .val 66, .val 67, .val 68, .val 69, .val 70, .val 71, .val 72, .val 73, .val 74, .val 75, .val 76, .val 77, .val 78, .val 79, .val 80, .val 81, .val 82, .int 5 (some 0)]⟩⟩]

def call.ops.f_4_19 : Fn :=
  fn 1 "ops.f_4_19" [0] (some 0) false 3 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 24 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .addWrap, some 0, [.val 1, .int 42 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .and, some 0, [.val 2, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .le, some 2, [.val 3, .val 0], [some 0, some 0], none⟩], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 3737824929072192824 (some 1), .val 3, .int 6799063 (some 0), .int 11661625728794810931 (some 1), .int 4047054254 (some 0), .val 0]⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 3737861070404425339 (some 1), .val 3, .int 6799129 (some 0), .int 5550658320493860693 (some 1), .int 2737182827 (some 0), .val 0]⟩⟩,
    ⟨[(5, 1), (6, 0), (7, 0), (8, 1), (9, 0), (10, 0)], #[], .br ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 11, .cast .exact, some 1, [.val 9], [some 0], none⟩,
      ⟨some 12, .total .xor, some 1, [.val 11, .val 5], [some 1, some 1], none⟩,
      ⟨some 13, .total .addWrap, some 1, [.val 12, .int 1602 (some 1)], [some 1, some 1], none⟩,
      ⟨some 14, .total .xor, some 1, [.val 13, .val 8], [some 1, some 1], none⟩,
      ⟨some 15, .cast .exact, some 1, [.val 7], [some 0], none⟩,
      ⟨some 16, .total .shrWrap, some 1, [.val 14, .int 55 (some 1)], [some 1, some 1], none⟩,
      ⟨some 17, .total .addWrap, some 1, [.val 15, .val 16], [some 1, some 1], none⟩,
      ⟨some 18, .total .xor, some 1, [.val 17, .val 5], [some 1, some 1], none⟩,
      ⟨some 19, .total .shlWrap, some 1, [.val 18, .int 6 (some 1)], [some 1, some 1], none⟩,
      ⟨some 20, .total .addWrap, some 1, [.val 18, .val 19], [some 1, some 1], none⟩,
      ⟨some 21, .call 0, some 1, [.val 6, .val 20, .val 6], [some 0, some 1, some 0], some 4⟩,
      ⟨some 22, .cast .wrap, some 0, [.val 20], [some 1], none⟩,
      ⟨some 23, .total .and, some 0, [.int 1559 (some 0), .val 22], [some 0, some 0], none⟩,
      ⟨some 24, .total .lt, some 2, [.val 20, .val 21], [some 1, some 1], none⟩,
      ⟨some 25, .select, some 1, [.val 24, .val 20, .int 857 (some 1)], [some 2, some 1, some 1], none⟩,
      ⟨some 26, .cast .wrap, some 0, [.val 20], [some 1], none⟩,
      ⟨some 27, .total .mulWrap, some 0, [.val 23, .val 26], [some 0, some 0], none⟩,
      ⟨some 28, .cast .exact, some 1, [.val 27], [some 0], none⟩,
      ⟨some 29, .total .shlWrap, some 1, [.val 25, .val 28], [some 1, some 1], none⟩,
      ⟨some 30, .total .xor, some 1, [.val 29, .val 20], [some 1, some 1], none⟩,
      ⟨some 31, .cast .wrap, some 0, [.val 30], [some 1], none⟩,
      ⟨some 32, .total .xor, some 0, [.val 10, .val 31], [some 0, some 0], none⟩], .ret (some (.val 32))⟩]

def call.ops.f_13_20 : Fn :=
  fn 2 "ops.f_13_20" [1, 0] (some 1) false 5 #[
    ⟨[(0, 1), (1, 0)], #[
      ⟨some 2, .total .shrWrap, some 1, [.int 8098 (some 1), .val 0], [some 1, some 1], none⟩,
      ⟨some 3, .total .xor, some 1, [.val 2, .int 171698180268469083 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .total .addWrap, some 0, [.val 1, .int 4294961102 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .shlWrap, some 1, [.val 3, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .addWrap, some 1, [.val 3, .val 5], [some 1, some 1], none⟩,
      ⟨some 7, .total .and, some 0, [.val 4, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .shlWrap, some 1, [.val 6, .int 10 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .addWrap, some 1, [.val 6, .val 8], [some 1, some 1], none⟩,
      ⟨some 10, .total .eq, some 2, [.val 7, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 10) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .val 0, .val 9, .val 7, .int 2 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 0, .val 9, .val 7, .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 1 (some 0)]⟩⟩,
    ⟨[(11, 1), (12, 1), (13, 0), (14, 0), (15, 1), (16, 1), (17, 0), (18, 0)], #[], .br ⟨4, [.val 11, .val 12, .val 13, .val 14, .val 15, .val 16, .val 17, .val 18]⟩⟩,
    ⟨[(19, 1), (20, 1), (21, 0), (22, 0), (23, 1), (24, 1), (25, 0), (26, 0)], #[
      ⟨some 27, .total .eq, some 2, [.val 26, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 27) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 28, .total .shlWrap, some 1, [.val 20, .int 17 (some 1)], [some 1, some 1], none⟩,
      ⟨some 29, .total .addWrap, some 1, [.int 7325 (some 1), .val 28], [some 1, some 1], none⟩,
      ⟨some 30, .total .addWrap, some 0, [.val 22, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .xor, some 1, [.val 29, .val 20], [some 1, some 1], none⟩,
      ⟨some 32, .total .shlWrap, some 1, [.val 31, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 33, .total .addWrap, some 1, [.val 31, .val 32], [some 1, some 1], none⟩,
      ⟨some 34, .total .shlWrap, some 1, [.val 33, .int 5 (some 1)], [some 1, some 1], none⟩,
      ⟨some 35, .total .subWrap, some 1, [.val 34, .val 33], [some 1, some 1], none⟩,
      ⟨some 36, .total .ne, some 2, [.val 21, .val 30], [some 0, some 0], none⟩], .cbr (.val 36) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 37, .total .addWrap, some 1, [.val 23, .val 24], [some 1, some 1], none⟩,
      ⟨some 38, .total .xor, some 1, [.val 37, .val 24], [some 1, some 1], none⟩,
      ⟨some 39, .total .mulWrap, some 1, [.val 38, .int 7902754040060165749 (some 1)], [some 1, some 1], none⟩,
      ⟨some 40, .total .and, some 1, [.val 23, .int 1226 (some 1)], [some 1, some 1], none⟩,
      ⟨some 41, .total .xor, some 1, [.val 40, .int 80201737877953735 (some 1)], [some 1, some 1], none⟩,
      ⟨some 42, .total .xor, some 0, [.val 25, .int 874 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .total .addWrap, some 1, [.val 39, .int 2952 (some 1)], [some 1, some 1], none⟩,
      ⟨some 44, .total .subWrap, some 0, [.int 0 (some 0), .val 42], [some 0, some 0], none⟩,
      ⟨some 45, .total .xor, some 1, [.val 43, .val 39], [some 1, some 1], none⟩,
      ⟨some 46, .cast .exact, some 1, [.val 44], [some 0], none⟩,
      ⟨some 47, .total .addWrap, some 1, [.val 46, .int 8098 (some 1)], [some 1, some 1], none⟩,
      ⟨some 48, .total .or, some 1, [.val 23, .int 4202 (some 1)], [some 1, some 1], none⟩,
      ⟨some 49, .total .and, some 1, [.val 23, .int 18446744073709550389 (some 1)], [some 1, some 1], none⟩,
      ⟨some 50, .total .shlWrap, some 1, [.val 45, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 51, .total .addWrap, some 1, [.val 45, .val 50], [some 1, some 1], none⟩,
      ⟨some 52, .total .xor, some 1, [.val 47, .val 49], [some 1, some 1], none⟩,
      ⟨some 53, .total .shlWrap, some 1, [.val 51, .int 6 (some 1)], [some 1, some 1], none⟩,
      ⟨some 54, .total .addWrap, some 1, [.val 45, .val 53], [some 1, some 1], none⟩,
      ⟨some 55, .total .shlWrap, some 1, [.val 54, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 56, .total .addWrap, some 1, [.val 54, .val 55], [some 1, some 1], none⟩,
      ⟨some 57, .total .subWrap, some 1, [.val 56, .val 48], [some 1, some 1], none⟩,
      ⟨some 58, .total .xor, some 1, [.val 57, .val 56], [some 1, some 1], none⟩,
      ⟨some 59, .total .shlWrap, some 1, [.val 58, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 60, .total .addWrap, some 1, [.val 58, .val 59], [some 1, some 1], none⟩,
      ⟨some 61, .total .shlWrap, some 1, [.val 60, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 62, .total .addWrap, some 1, [.val 60, .val 61], [some 1, some 1], none⟩,
      ⟨some 63, .total .shlWrap, some 1, [.val 62, .int 8 (some 1)], [some 1, some 1], none⟩,
      ⟨some 64, .total .subWrap, some 1, [.val 63, .val 58], [some 1, some 1], none⟩,
      ⟨some 65, .total .shrWrap, some 1, [.val 64, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 66, .total .mulWrap, some 1, [.val 41, .val 65], [some 1, some 1], none⟩,
      ⟨some 67, .total .xor, some 1, [.val 52, .val 66], [some 1, some 1], none⟩], .ret (some (.val 67))⟩,
    ⟨[], #[], .br ⟨4, [.val 19, .val 35, .val 21, .val 30, .val 23, .val 24, .val 25, .int 1 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 19, .val 20, .val 21, .val 22, .val 19, .val 35, .val 21, .int 2 (some 0)]⟩⟩]

def call.ops.f_13_54 : Fn :=
  fn 3 "ops.f_13_54" [0] (some 1) false 6 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .shrWrap, some 0, [.val 0, .int 19 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .xor, some 0, [.int 741015 (some 0), .val 1], [some 0, some 0], none⟩,
      ⟨some 3, .total .xor, some 0, [.val 0, .int 1962 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .or, some 0, [.val 3, .int 741015 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .cast .exact, some 1, [.val 2], [some 0], none⟩,
      ⟨some 6, .total .mulWrap, some 1, [.val 5, .int 5871 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .cast .exact, some 1, [.val 4], [some 0], none⟩,
      ⟨some 8, .total .xor, some 1, [.val 6, .val 7], [some 1, some 1], none⟩,
      ⟨some 9, .cast .exact, some 1, [.val 4], [some 0], none⟩,
      ⟨some 10, .total .shlWrap, some 1, [.val 9, .int 9 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .xor, some 1, [.int 741015 (some 1), .val 10], [some 1, some 1], none⟩,
      ⟨some 12, .total .mulWrap, some 1, [.val 8, .int 7351 (some 1)], [some 1, some 1], none⟩,
      ⟨some 13, .total .subWrap, some 1, [.int 18446744073709550505 (some 1), .val 12], [some 1, some 1], none⟩,
      ⟨some 14, .total .xor, some 1, [.val 13, .val 12], [some 1, some 1], none⟩,
      ⟨some 15, .total .mulWrap, some 1, [.val 14, .int 7925 (some 1)], [some 1, some 1], none⟩,
      ⟨some 16, .cast .exact, some 1, [.val 4], [some 0], none⟩,
      ⟨some 17, .total .shlWrap, some 1, [.val 16, .int 9 (some 1)], [some 1, some 1], none⟩,
      ⟨some 18, .total .xor, some 1, [.val 15, .val 17], [some 1, some 1], none⟩,
      ⟨some 19, .total .xor, some 1, [.val 18, .int 44 (some 1)], [some 1, some 1], none⟩,
      ⟨some 20, .total .mulWrap, some 1, [.val 19, .int 7005 (some 1)], [some 1, some 1], none⟩,
      ⟨some 21, .cast .exact, some 1, [.val 4], [some 0], none⟩,
      ⟨some 22, .total .xor, some 1, [.val 20, .val 21], [some 1, some 1], none⟩,
      ⟨some 23, .total .xor, some 1, [.val 11, .val 22], [some 1, some 1], none⟩,
      ⟨some 24, .total .addWrap, some 1, [.val 23, .int 93 (some 1)], [some 1, some 1], none⟩,
      ⟨some 25, .total .xor, some 1, [.val 24, .int 7178 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 25))⟩]

def call.ops.f_13_6 : Fn :=
  fn 4 "ops.f_13_6" [0] (some 1) false 7 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .and, some 0, [.val 0, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .eq, some 2, [.val 1, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 621126650357507133 (some 1)))⟩,
    ⟨[], #[
      ⟨some 3, .cast .exact, some 1, [.val 1], [some 0], none⟩,
      ⟨some 4, .cast .exact, some 1, [.val 0], [some 0], none⟩,
      ⟨some 5, .total .mulWrap, some 1, [.val 3, .val 4], [some 1, some 1], none⟩,
      ⟨some 6, .total .xor, some 1, [.val 5, .int 621126650357507133 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 6))⟩]

def call.ops.f_30_46 : Fn :=
  fn 5 "ops.f_30_46" [1, 1, 1] (some 0) false 8 #[
    ⟨[(0, 1), (1, 1), (2, 1)], #[
      ⟨some 3, .total .or, some 1, [.val 2, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .call 2, some 1, [.val 0, .int 5 (some 0)], [some 1, some 0], some 9⟩,
      ⟨some 5, .total .eq, some 2, [.val 3, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .eq, some 2, [.val 3, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .select, some 1, [.val 6, .int 1 (some 1), .val 3], [some 2, some 1, some 1], none⟩,
      ⟨some 8, .arith .div, some 1, [.val 4, .val 7], [some 1, some 1], some 10⟩,
      ⟨some 9, .select, some 1, [.val 5, .int 0 (some 1), .val 8], [some 2, some 1, some 1], none⟩,
      ⟨some 10, .total .le, some 2, [.val 0, .val 9], [some 1, some 1], none⟩], .cbr (.val 10) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 11, .call 4, some 1, [.int 4294964194 (some 0)], [some 0], some 11⟩,
      ⟨some 12, .call 3, some 1, [.int 5 (some 0)], [some 0], some 12⟩], .ret (some (.int 4264 (some 0)))⟩,
    ⟨[], #[
      ⟨some 13, .call 3, some 1, [.int 5 (some 0)], [some 0], some 13⟩], .ret (some (.int 4264 (some 0)))⟩]

def call : Module := ⟨call.tables, .checked, #[
    some call.ops.f_1_3,
    some call.ops.f_4_19,
    some call.ops.f_13_20,
    some call.ops.f_13_54,
    some call.ops.f_13_6,
    some call.ops.f_30_46]⟩

abbrev call.at.ops.f_1_3 : FnId := 0
abbrev call.at.ops.f_4_19 : FnId := 1
abbrev call.at.ops.f_13_20 : FnId := 2
abbrev call.at.ops.f_13_54 : FnId := 3
abbrev call.at.ops.f_13_6 : FnId := 4
abbrev call.at.ops.f_30_46 : FnId := 5

end Ir.Code
