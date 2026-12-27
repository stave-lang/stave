import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def branch.types : Types where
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

def branch.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := branch.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "src/ops.stv" 0 8 "ops.f_17_18",
    site "src/ops.stv" 0 8 "ops.f_4_44",
    site "src/ops.stv" 0 8 "ops.f_13_4",
    site "src/ops.stv" 0 8 "ops.f_0_40",
    site "src/ops.stv" 209 69 "ops.f_0_40",
    site "src/ops.stv" 227 66 "ops.f_0_40"]
  statics := #[]
  main := none
  init := none
  cell := none

def branch.ops.f_17_18 : Fn :=
  fn 0 "ops.f_17_18" [0, 1, 0, 1] (some 0) false 0 #[
    ⟨[(0, 0), (1, 1), (2, 0), (3, 1)], #[
      ⟨some 4, .cast .exact, some 0, [.val 3], [some 1], none⟩,
      ⟨some 5, .total .xor, some 0, [.val 4, .val 2], [some 0, some 0], none⟩,
      ⟨some 6, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 7, .total .xor, some 0, [.val 6, .val 0], [some 0, some 0], none⟩,
      ⟨some 8, .total .xor, some 0, [.val 7, .val 5], [some 0, some 0], none⟩,
      ⟨some 9, .total .xor, some 0, [.val 8, .int 2112 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .or, some 0, [.val 8, .int 6223 (some 0)], [some 0, some 0], none⟩,
      ⟨some 11, .total .shrWrap, some 0, [.val 9, .int 41 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .total .and, some 0, [.val 10, .val 11], [some 0, some 0], none⟩,
      ⟨some 13, .total .subWrap, some 0, [.val 12, .val 0], [some 0, some 0], none⟩,
      ⟨some 14, .total .xor, some 0, [.val 13, .val 9], [some 0, some 0], none⟩,
      ⟨some 15, .total .mulWrap, some 0, [.val 14, .int 1209 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .total .addWrap, some 0, [.val 15, .int 3848 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .total .lt, some 2, [.val 16, .val 15], [some 0, some 0], none⟩,
      ⟨some 18, .total .addWrap, some 0, [.val 15, .int 3848 (some 0)], [some 0, some 0], none⟩,
      ⟨some 19, .total .ne, some 2, [.val 18, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .and, some 2, [.val 17, .val 19], [some 2, some 2], none⟩], .cbr (.val 20) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 21, .total .not, some 0, [.val 2], [some 0], none⟩,
      ⟨some 22, .total .xor, some 0, [.val 15, .val 21], [some 0, some 0], none⟩], .ret (some (.val 22))⟩,
    ⟨[], #[
      ⟨some 23, .total .le, some 2, [.val 2, .int 18446744073709544649 (some 0)], [some 0, some 0], none⟩], .cbr (.val 23) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 24, .total .eq, some 2, [.val 2, .val 15], [some 0, some 0], none⟩], .cbr (.val 24) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 25, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 26, .total .xor, some 0, [.val 15, .val 25], [some 0, some 0], none⟩,
      ⟨some 27, .total .not, some 0, [.val 2], [some 0], none⟩,
      ⟨some 28, .total .xor, some 0, [.val 26, .val 27], [some 0, some 0], none⟩], .ret (some (.val 28))⟩,
    ⟨[], #[
      ⟨some 29, .total .mulWide, some 3, [.val 2, .int 12006652427445466935 (some 0)], [some 0, some 0], none⟩,
      ⟨some 30, .get, some 0, [.val 29, .int 0 (some 4)], [some 3, some 4], none⟩,
      ⟨some 31, .total .shrWrap, some 0, [.val 30, .int 12 (some 0)], [some 0, some 0], none⟩,
      ⟨some 32, .total .mulWrap, some 0, [.val 31, .int 6293 (some 0)], [some 0, some 0], none⟩,
      ⟨some 33, .total .subWrap, some 0, [.val 2, .val 32], [some 0, some 0], none⟩,
      ⟨some 34, .total .not, some 0, [.val 33], [some 0], none⟩,
      ⟨some 35, .total .xor, some 0, [.val 2, .val 15], [some 0, some 0], none⟩,
      ⟨some 36, .total .xor, some 0, [.val 35, .val 34], [some 0, some 0], none⟩,
      ⟨some 37, .total .mulWrap, some 0, [.val 36, .int 3183 (some 0)], [some 0, some 0], none⟩,
      ⟨some 38, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 39, .total .xor, some 0, [.val 37, .val 38], [some 0, some 0], none⟩,
      ⟨some 40, .total .not, some 0, [.val 2], [some 0], none⟩,
      ⟨some 41, .total .xor, some 0, [.val 39, .val 40], [some 0, some 0], none⟩], .ret (some (.val 41))⟩,
    ⟨[], #[
      ⟨some 42, .total .xor, some 0, [.val 2, .val 15], [some 0, some 0], none⟩,
      ⟨some 43, .total .xor, some 0, [.val 42, .val 15], [some 0, some 0], none⟩,
      ⟨some 44, .total .mulWrap, some 0, [.val 43, .int 3183 (some 0)], [some 0, some 0], none⟩,
      ⟨some 45, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 46, .total .xor, some 0, [.val 44, .val 45], [some 0, some 0], none⟩,
      ⟨some 47, .total .not, some 0, [.val 2], [some 0], none⟩,
      ⟨some 48, .total .xor, some 0, [.val 46, .val 47], [some 0, some 0], none⟩], .ret (some (.val 48))⟩]

def branch.ops.f_4_44 : Fn :=
  fn 1 "ops.f_4_44" [1, 0, 0] (some 0) false 1 #[
    ⟨[(0, 1), (1, 0), (2, 0)], #[
      ⟨some 3, .total .xor, some 1, [.val 0, .int 5552 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .cast .exact, some 0, [.val 3], [some 1], none⟩,
      ⟨some 5, .total .xor, some 0, [.val 4, .val 2], [some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 1, .int 290 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .total .xor, some 0, [.val 5, .val 6], [some 0, some 0], none⟩,
      ⟨some 8, .total .mulWrap, some 0, [.val 7, .int 9411 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .addWrap, some 0, [.val 1, .int 2450 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .lt, some 2, [.val 9, .val 1], [some 0, some 0], none⟩,
      ⟨some 11, .total .not, some 2, [.val 10], [some 2], none⟩,
      ⟨some 12, .total .addWrap, some 0, [.val 1, .int 2450 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .total .eq, some 2, [.val 12, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .or, some 2, [.val 11, .val 13], [some 2, some 2], none⟩], .cbr (.val 14) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val 0, .val 8]⟩⟩,
    ⟨[], #[
      ⟨some 15, .total .or, some 0, [.val 2, .int 6947 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .total .xor, some 0, [.val 15, .val 8], [some 0, some 0], none⟩,
      ⟨some 17, .total .and, some 0, [.val 2, .int 8852 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .total .shlWrap, some 0, [.val 16, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 19, .total .addWrap, some 0, [.val 16, .val 18], [some 0, some 0], none⟩,
      ⟨some 20, .cast .wrap, some 1, [.val 2], [some 0], none⟩,
      ⟨some 21, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 22, .total .xor, some 1, [.val 20, .val 21], [some 1, some 1], none⟩,
      ⟨some 23, .total .and, some 0, [.val 1, .int 2586 (some 0)], [some 0, some 0], none⟩,
      ⟨some 24, .total .shlWrap, some 0, [.val 19, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .total .addWrap, some 0, [.val 19, .val 24], [some 0, some 0], none⟩,
      ⟨some 26, .total .shlWrap, some 0, [.val 25, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .total .addWrap, some 0, [.val 25, .val 26], [some 0, some 0], none⟩,
      ⟨some 28, .total .shlWrap, some 0, [.val 27, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 29, .total .addWrap, some 0, [.val 27, .val 28], [some 0, some 0], none⟩,
      ⟨some 30, .total .xor, some 0, [.val 29, .int 526909440 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .total .mulWrap, some 0, [.val 30, .int 9529 (some 0)], [some 0, some 0], none⟩,
      ⟨some 32, .total .xor, some 0, [.val 17, .val 31], [some 0, some 0], none⟩,
      ⟨some 33, .total .shlWrap, some 0, [.val 32, .int 4 (some 0)], [some 0, some 0], none⟩,
      ⟨some 34, .total .addWrap, some 0, [.val 32, .val 33], [some 0, some 0], none⟩,
      ⟨some 35, .total .shlWrap, some 0, [.val 34, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 36, .total .addWrap, some 0, [.val 32, .val 35], [some 0, some 0], none⟩,
      ⟨some 37, .total .shlWrap, some 0, [.val 36, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 38, .total .addWrap, some 0, [.val 32, .val 37], [some 0, some 0], none⟩,
      ⟨some 39, .total .shlWrap, some 0, [.val 38, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 40, .total .addWrap, some 0, [.val 32, .val 39], [some 0, some 0], none⟩,
      ⟨some 41, .cast .wrap, some 1, [.val 40], [some 0], none⟩,
      ⟨some 42, .total .le, some 2, [.val 22, .val 41], [some 1, some 1], none⟩], .cbr (.val 42) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(43, 1), (44, 0)], #[], .br ⟨7, []⟩⟩,
    ⟨[], #[
      ⟨some 45, .total .xor, some 0, [.val 40, .int 5859 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 45))⟩,
    ⟨[], #[], .br ⟨6, [.val 0, .val 23]⟩⟩,
    ⟨[(46, 1), (47, 0)], #[], .br ⟨3, [.val 46, .val 47]⟩⟩,
    ⟨[], #[
      ⟨some 48, .total .xor, some 0, [.val 44, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 49, .total .mulWrap, some 0, [.val 48, .int 8551 (some 0)], [some 0, some 0], none⟩,
      ⟨some 50, .cast .exact, some 0, [.val 43], [some 1], none⟩,
      ⟨some 51, .total .xor, some 0, [.val 49, .val 50], [some 0, some 0], none⟩], .ret (some (.val 51))⟩]

def branch.ops.f_13_4 : Fn :=
  fn 2 "ops.f_13_4" [0] (some 1) false 2 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .addWrap, some 0, [.val 0, .int 7065 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .xor, some 0, [.val 0, .int 7800164053759220531 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .mulWrap, some 0, [.val 0, .val 2], [some 0, some 0], none⟩,
      ⟨some 4, .total .ne, some 2, [.val 1, .val 2], [some 0, some 0], none⟩,
      ⟨some 5, .select, some 0, [.val 4, .val 3, .int 2116 (some 0)], [some 2, some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 5, .val 2], [some 0, some 0], none⟩,
      ⟨some 7, .total .mulWrap, some 0, [.val 6, .int 4787 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .cast .wrap, some 1, [.val 7], [some 0], none⟩,
      ⟨some 9, .total .addWrap, some 1, [.val 8, .int 5616 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .lt, some 2, [.int 2753 (some 1), .val 9], [some 1, some 1], none⟩], .cbr (.val 10) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 11, .cast .wrap, some 1, [.val 7], [some 0], none⟩,
      ⟨some 12, .total .xor, some 1, [.int 792588925 (some 1), .val 11], [some 1, some 1], none⟩], .ret (some (.val 12))⟩,
    ⟨[], #[
      ⟨some 13, .total .shrWrap, some 0, [.val 0, .val 7], [some 0, some 0], none⟩,
      ⟨some 14, .total .lt, some 2, [.val 13, .val 7], [some 0, some 0], none⟩], .cbr (.val 14) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(15, 0), (16, 0), (17, 1), (18, 1)], #[], .br ⟨13, []⟩⟩,
    ⟨[], #[], .br ⟨6, [.val 0, .val 7, .int 7848 (some 1), .int 0 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 19, .total .addWrap, some 0, [.val 7, .int 4294443008 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .shrWrap, some 0, [.val 0, .val 7], [some 0, some 0], none⟩,
      ⟨some 21, .total .lt, some 2, [.val 20, .val 19], [some 0, some 0], none⟩], .cbr (.val 21) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[(22, 0), (23, 0), (24, 1), (25, 1)], #[], .br ⟨3, [.val 22, .val 23, .val 24, .val 25]⟩⟩,
    ⟨[], #[], .br ⟨9, [.val 0, .val 19, .int 7849 (some 1), .int 2953 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 26, .total .addWrap, some 0, [.val 7, .int 8587837440 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .total .lt, some 2, [.val 20, .val 26], [some 0, some 0], none⟩], .cbr (.val 27) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[(28, 0), (29, 0), (30, 1), (31, 1)], #[], .br ⟨6, [.val 28, .val 29, .val 30, .val 31]⟩⟩,
    ⟨[], #[], .br ⟨12, [.val 0, .val 26, .int 7850 (some 1), .int 5906 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 32, .total .addWrap, some 0, [.val 7, .int 12879659008 (some 0)], [some 0, some 0], none⟩], .br ⟨12, [.val 0, .val 32, .int 7851 (some 1), .int 8859 (some 1)]⟩⟩,
    ⟨[(33, 0), (34, 0), (35, 1), (36, 1)], #[], .br ⟨9, [.val 33, .val 34, .val 35, .val 36]⟩⟩,
    ⟨[], #[
      ⟨some 37, .cast .exact, some 0, [.val 17], [some 1], none⟩,
      ⟨some 38, .total .le, some 2, [.val 15, .val 37], [some 0, some 0], none⟩], .cbr (.val 38) ⟨14, []⟩ ⟨15, []⟩⟩,
    ⟨[], #[
      ⟨some 39, .total .xor, some 0, [.val 16, .val 15], [some 0, some 0], none⟩,
      ⟨some 40, .cast .wrap, some 1, [.val 39], [some 0], none⟩,
      ⟨some 41, .total .xor, some 1, [.val 40, .int 1872432433 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 41))⟩,
    ⟨[], #[
      ⟨some 42, .cast .exact, some 0, [.val 18], [some 1], none⟩,
      ⟨some 43, .total .shlWrap, some 0, [.val 42, .int 22 (some 0)], [some 0, some 0], none⟩,
      ⟨some 44, .total .and, some 0, [.int 10025818558933499904 (some 0), .val 43], [some 0, some 0], none⟩,
      ⟨some 45, .total .xor, some 0, [.val 44, .val 16], [some 0, some 0], none⟩,
      ⟨some 46, .total .and, some 0, [.val 15, .int 4294967295 (some 0)], [some 0, some 0], none⟩,
      ⟨some 47, .total .mulWrap, some 0, [.val 45, .int 195794715541224439 (some 0)], [some 0, some 0], none⟩,
      ⟨some 48, .total .xor, some 0, [.val 47, .int 24 (some 0)], [some 0, some 0], none⟩,
      ⟨some 49, .total .mulWrap, some 0, [.val 48, .int 5391 (some 0)], [some 0, some 0], none⟩,
      ⟨some 50, .total .xor, some 0, [.val 46, .val 49], [some 0, some 0], none⟩,
      ⟨some 51, .total .xor, some 0, [.val 50, .int 2294 (some 0)], [some 0, some 0], none⟩,
      ⟨some 52, .cast .exact, some 0, [.val 18], [some 1], none⟩,
      ⟨some 53, .total .xor, some 0, [.val 51, .val 52], [some 0, some 0], none⟩,
      ⟨some 54, .cast .wrap, some 1, [.val 53], [some 0], none⟩,
      ⟨some 55, .total .xor, some 1, [.val 54, .int 1872432433 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 55))⟩]

def branch.ops.f_0_40 : Fn :=
  fn 3 "ops.f_0_40" [0, 0, 1] (some 0) false 3 #[
    ⟨[(0, 0), (1, 0), (2, 1)], #[
      ⟨some 3, .cast .exact, some 0, [.val 2], [some 1], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 3, .val 1], [some 0, some 0], none⟩,
      ⟨some 5, .total .xor, some 0, [.val 0, .int 3065 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 5, .val 4], [some 0, some 0], none⟩,
      ⟨some 7, .cast .exact, some 0, [.val 2], [some 1], none⟩,
      ⟨some 8, .total .addWrap, some 0, [.val 7, .int 18446744073709545108 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .shrWrap, some 0, [.val 6, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .xor, some 0, [.val 6, .val 9], [some 0, some 0], none⟩,
      ⟨some 11, .total .shlWrap, some 0, [.val 10, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .total .addWrap, some 0, [.val 10, .val 11], [some 0, some 0], none⟩,
      ⟨some 13, .total .shlWrap, some 0, [.val 1, .int 10 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .and, some 0, [.int 10572508996931927040 (some 0), .val 13], [some 0, some 0], none⟩,
      ⟨some 15, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 16, .total .shlWrap, some 1, [.val 15, .int 8 (some 1)], [some 1, some 1], none⟩,
      ⟨some 17, .total .shlWrap, some 0, [.val 12, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .total .addWrap, some 0, [.val 12, .val 17], [some 0, some 0], none⟩,
      ⟨some 19, .total .shlWrap, some 0, [.val 18, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 20, .total .addWrap, some 0, [.val 10, .val 19], [some 0, some 0], none⟩,
      ⟨some 21, .total .xor, some 0, [.val 14, .val 20], [some 0, some 0], none⟩,
      ⟨some 22, .total .mulWrap, some 0, [.val 21, .int 4329 (some 0)], [some 0, some 0], none⟩,
      ⟨some 23, .total .le, some 2, [.val 22, .int 63 (some 0)], [some 0, some 0], none⟩], .cbr (.val 23) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 24, .total .addWrap, some 1, [.val 2, .int 4294960788 (some 1)], [some 1, some 1], none⟩,
      ⟨some 25, .total .addWrap, some 0, [.val 0, .val 22], [some 0, some 0], none⟩,
      ⟨some 26, .total .xor, some 0, [.val 0, .val 8], [some 0, some 0], none⟩,
      ⟨some 27, .total .xor, some 0, [.val 26, .val 22], [some 0, some 0], none⟩,
      ⟨some 28, .cast .exact, some 0, [.val 24], [some 1], none⟩,
      ⟨some 29, .total .shrWrap, some 0, [.val 22, .val 28], [some 0, some 0], none⟩,
      ⟨some 30, .total .xor, some 0, [.val 29, .val 25], [some 0, some 0], none⟩,
      ⟨some 31, .total .xor, some 0, [.val 27, .val 30], [some 0, some 0], none⟩], .br ⟨3, [.val 0, .val 1, .val 2, .val 31, .val 16, .val 8, .int 1 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 32, .total .shlWrap, some 0, [.val 0, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 33, .total .xor, some 0, [.val 22, .val 32], [some 0, some 0], none⟩,
      ⟨some 34, .total .mulWrap, some 0, [.val 33, .int 3399557084061375913 (some 0)], [some 0, some 0], none⟩,
      ⟨some 35, .total .lt, some 2, [.val 8, .val 0], [some 0, some 0], none⟩], .cbr (.val 35) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(36, 0), (37, 0), (38, 1), (39, 0), (40, 1), (41, 0), (42, 1)], #[], .br ⟨7, [.int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .val 42]⟩⟩,
    ⟨[], #[
      ⟨some 43, .total .xor, some 0, [.val 0, .val 34], [some 0, some 0], none⟩,
      ⟨some 44, .total .xor, some 0, [.val 0, .int 5947 (some 0)], [some 0, some 0], none⟩,
      ⟨some 45, .total .shlWrap, some 0, [.val 43, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 46, .total .addWrap, some 0, [.val 43, .val 45], [some 0, some 0], none⟩,
      ⟨some 47, .total .shlWrap, some 0, [.val 46, .int 6 (some 0)], [some 0, some 0], none⟩,
      ⟨some 48, .total .subWrap, some 0, [.val 47, .val 46], [some 0, some 0], none⟩,
      ⟨some 49, .total .shlWrap, some 0, [.val 48, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 50, .total .addWrap, some 0, [.val 43, .val 49], [some 0, some 0], none⟩], .br ⟨6, [.val 0, .val 1, .val 2, .val 50, .val 16, .val 44, .int 1 (some 1)]⟩⟩,
    ⟨[], #[], .br ⟨6, [.val 0, .val 1, .val 2, .val 34, .val 16, .val 8, .int 1 (some 1)]⟩⟩,
    ⟨[(51, 0), (52, 0), (53, 1), (54, 0), (55, 1), (56, 0), (57, 1)], #[], .br ⟨3, [.val 51, .val 52, .val 53, .val 54, .val 55, .val 56, .val 57]⟩⟩,
    ⟨[(58, 0), (59, 0), (60, 1), (61, 0), (62, 1), (63, 0), (64, 0), (65, 1), (66, 1), (67, 1), (68, 1)], #[
      ⟨some 69, .total .eq, some 2, [.val 68, .int 1 (some 1)], [some 1, some 1], none⟩], .cbr (.val 69) ⟨8, []⟩ ⟨9, []⟩⟩,
    ⟨[], #[
      ⟨some 70, .total .addWrap, some 0, [.val 37, .int 206 (some 0)], [some 0, some 0], none⟩,
      ⟨some 71, .total .eq, some 2, [.val 70, .val 36], [some 0, some 0], none⟩], .cbr (.val 71) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[], #[
      ⟨some 72, .total .eq, some 2, [.val 68, .int 2 (some 1)], [some 1, some 1], none⟩], .cbr (.val 72) ⟨18, []⟩ ⟨19, []⟩⟩,
    ⟨[], #[], .br ⟨7, [.val 36, .val 37, .val 38, .val 39, .val 40, .val 63, .val 64, .val 65, .val 66, .val 67, .int 2 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 73, .total .addWrap, some 1, [.val 40, .int 331544221 (some 1)], [some 1, some 1], none⟩,
      ⟨some 74, .total .le, some 2, [.val 40, .int 4294963074 (some 1)], [some 1, some 1], none⟩], .cbr (.val 74) ⟨12, []⟩ ⟨13, []⟩⟩,
    ⟨[], #[], .br ⟨7, [.val 58, .val 59, .val 60, .val 61, .val 62, .val 36, .val 37, .val 38, .val 73, .val 40, .int 3 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 75, .total .xor, some 0, [.val 39, .int 6489 (some 0)], [some 0, some 0], none⟩,
      ⟨some 76, .total .mulWrap, some 0, [.val 75, .int 5973 (some 0)], [some 0, some 0], none⟩,
      ⟨some 77, .total .eq, some 2, [.val 36, .val 76], [some 0, some 0], none⟩], .cbr (.val 77) ⟨14, []⟩ ⟨15, []⟩⟩,
    ⟨[], #[
      ⟨some 78, .total .addWrap, some 0, [.val 36, .int 6724115821865119517 (some 0)], [some 0, some 0], none⟩,
      ⟨some 79, .total .le, some 2, [.val 41, .val 78], [some 0, some 0], none⟩], .cbr (.val 79) ⟨16, []⟩ ⟨17, []⟩⟩,
    ⟨[], #[
      ⟨some 80, .total .xor, some 0, [.val 76, .int 4841 (some 0)], [some 0, some 0], none⟩,
      ⟨some 81, .cast .exact, some 0, [.val 73], [some 1], none⟩,
      ⟨some 82, .total .addWrap, some 0, [.val 80, .val 81], [some 0, some 0], none⟩], .br ⟨7, [.val 36, .val 37, .val 38, .val 82, .val 40, .val 63, .val 64, .val 65, .val 66, .val 67, .int 2 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 83, .total .xor, some 0, [.val 76, .int 4841 (some 0)], [some 0, some 0], none⟩,
      ⟨some 84, .cast .exact, some 0, [.val 73], [some 1], none⟩,
      ⟨some 85, .total .addWrap, some 0, [.val 83, .val 84], [some 0, some 0], none⟩], .br ⟨7, [.val 36, .val 37, .val 38, .val 85, .val 40, .val 63, .val 64, .val 65, .val 66, .val 67, .int 2 (some 1)]⟩⟩,
    ⟨[], #[], .br ⟨7, [.val 58, .val 59, .val 60, .val 61, .val 62, .val 36, .val 37, .val 38, .val 73, .val 40, .int 3 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 86, .cast .wrap, some 1, [.val 61], [some 0], none⟩,
      ⟨some 87, .total .shlWrap, some 1, [.val 86, .int 7 (some 1)], [some 1, some 1], none⟩,
      ⟨some 88, .total .xor, some 1, [.int 7607 (some 1), .val 87], [some 1, some 1], none⟩,
      ⟨some 89, .total .addWrap, some 0, [.val 58, .int 3447959930365995311 (some 0)], [some 0, some 0], none⟩,
      ⟨some 90, .total .shlWrap, some 0, [.val 61, .int 26 (some 0)], [some 0, some 0], none⟩,
      ⟨some 91, .total .and, some 0, [.val 89, .val 90], [some 0, some 0], none⟩,
      ⟨some 92, .cast .exact, some 0, [.val 88], [some 1], none⟩,
      ⟨some 93, .total .mulWrap, some 0, [.val 92, .int 8175 (some 0)], [some 0, some 0], none⟩,
      ⟨some 94, .total .xor, some 1, [.val 62, .int 2596 (some 1)], [some 1, some 1], none⟩,
      ⟨some 95, .total .mulWrap, some 0, [.val 59, .val 91], [some 0, some 0], none⟩,
      ⟨some 96, .total .addWrap, some 0, [.val 93, .val 95], [some 0, some 0], none⟩,
      ⟨some 97, .total .mulWrap, some 0, [.val 58, .val 91], [some 0, some 0], none⟩,
      ⟨some 98, .total .addWrap, some 0, [.val 96, .int 1888 (some 0)], [some 0, some 0], none⟩,
      ⟨some 99, .total .xor, some 0, [.val 98, .val 93], [some 0, some 0], none⟩,
      ⟨some 100, .total .mulWrap, some 1, [.val 94, .int 3994 (some 1)], [some 1, some 1], none⟩,
      ⟨some 101, .total .or, some 1, [.val 60, .int 5457 (some 1)], [some 1, some 1], none⟩,
      ⟨some 102, .total .mulWrap, some 0, [.val 99, .int 4413041469215732265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 103, .total .or, some 1, [.val 60, .int 2111139455 (some 1)], [some 1, some 1], none⟩,
      ⟨some 104, .total .shlWrap, some 1, [.val 100, .val 101], [some 1, some 1], none⟩,
      ⟨some 105, .total .xor, some 1, [.val 103, .int 1425643547 (some 1)], [some 1, some 1], none⟩,
      ⟨some 106, .total .addWrap, some 0, [.val 102, .int 130 (some 0)], [some 0, some 0], none⟩,
      ⟨some 107, .total .subWrap, some 1, [.val 62, .val 104], [some 1, some 1], none⟩,
      ⟨some 108, .total .shlWrap, some 0, [.val 102, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 109, .total .xor, some 0, [.val 106, .val 108], [some 0, some 0], none⟩,
      ⟨some 110, .total .mulWrap, some 1, [.val 62, .val 104], [some 1, some 1], none⟩,
      ⟨some 111, .total .or, some 0, [.val 109, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 112, .total .not, some 0, [.val 97], [some 0], none⟩,
      ⟨some 113, .total .xor, some 1, [.val 110, .val 107], [some 1, some 1], none⟩,
      ⟨some 114, .total .xor, some 1, [.val 105, .val 113], [some 1, some 1], none⟩,
      ⟨some 115, .total .eq, some 2, [.val 111, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 116, .total .eq, some 2, [.val 111, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 117, .select, some 0, [.val 116, .int 1 (some 0), .val 111], [some 2, some 0, some 0], none⟩,
      ⟨some 118, .arith .div, some 0, [.val 112, .val 117], [some 0, some 0], some 4⟩,
      ⟨some 119, .select, some 0, [.val 115, .int 0 (some 0), .val 118], [some 2, some 0, some 0], none⟩,
      ⟨some 120, .total .mulWrap, some 0, [.val 119, .val 111], [some 0, some 0], none⟩,
      ⟨some 121, .total .subWrap, some 0, [.val 112, .val 120], [some 0, some 0], none⟩,
      ⟨some 122, .total .xor, some 0, [.val 102, .val 121], [some 0, some 0], none⟩,
      ⟨some 123, .cast .exact, some 0, [.val 114], [some 1], none⟩,
      ⟨some 124, .total .addWrap, some 0, [.val 123, .val 122], [some 0, some 0], none⟩,
      ⟨some 125, .total .xor, some 0, [.val 124, .val 91], [some 0, some 0], none⟩,
      ⟨some 126, .total .xor, some 0, [.val 125, .int 64 (some 0)], [some 0, some 0], none⟩,
      ⟨some 127, .cast .exact, some 0, [.val 104], [some 1], none⟩,
      ⟨some 128, .total .addWrap, some 0, [.val 126, .val 127], [some 0, some 0], none⟩,
      ⟨some 129, .total .xor, some 0, [.val 59, .val 128], [some 0, some 0], none⟩,
      ⟨some 130, .total .xor, some 0, [.val 129, .int 4579 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 130))⟩,
    ⟨[], #[
      ⟨some 131, .total .xor, some 1, [.val 66, .int 1492507772 (some 1)], [some 1, some 1], none⟩,
      ⟨some 132, .total .or, some 1, [.val 131, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 133, .total .eq, some 2, [.val 132, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 134, .total .eq, some 2, [.val 132, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 135, .select, some 1, [.val 134, .int 1 (some 1), .val 132], [some 2, some 1, some 1], none⟩,
      ⟨some 136, .arith .div, some 1, [.val 65, .val 135], [some 1, some 1], some 5⟩,
      ⟨some 137, .select, some 1, [.val 133, .int 0 (some 1), .val 136], [some 2, some 1, some 1], none⟩,
      ⟨some 138, .cast .exact, some 0, [.val 137], [some 1], none⟩,
      ⟨some 139, .total .addWrap, some 0, [.val 138, .int 1751 (some 0)], [some 0, some 0], none⟩,
      ⟨some 140, .cast .exact, some 0, [.val 66], [some 1], none⟩,
      ⟨some 141, .total .addWrap, some 0, [.val 139, .val 140], [some 0, some 0], none⟩], .br ⟨7, [.val 63, .val 64, .val 65, .val 141, .val 67, .val 63, .val 64, .val 65, .val 66, .val 67, .int 2 (some 1)]⟩⟩]

def branch : Module := ⟨branch.tables, .checked, #[
    some branch.ops.f_17_18,
    some branch.ops.f_4_44,
    some branch.ops.f_13_4,
    some branch.ops.f_0_40]⟩

abbrev branch.at.ops.f_17_18 : FnId := 0
abbrev branch.at.ops.f_4_44 : FnId := 1
abbrev branch.at.ops.f_13_4 : FnId := 2
abbrev branch.at.ops.f_0_40 : FnId := 3

end Ir.Code
