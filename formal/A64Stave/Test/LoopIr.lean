import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def loop.types : Types where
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

def loop.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := loop.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "src/ops.stv" 0 8 "ops.f_10_28",
    site "src/ops.stv" 0 8 "ops.f_14_16",
    site "src/ops.stv" 36 29 "ops.f_14_16",
    site "src/ops.stv" 0 8 "ops.f_23_0",
    site "src/ops.stv" 61 65 "ops.f_23_0",
    site "src/ops.stv" 0 8 "ops.f_5_31"]
  statics := #[]
  main := none
  init := none
  cell := none

def loop.ops.f_10_28 : Fn :=
  fn 0 "ops.f_10_28" [0] (some 0) false 0 #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .xor, some 0, [.val 0, .int 7630 (some 0)], [some 0, some 0], none⟩,
      ⟨some 2, .total .xor, some 0, [.val 0, .int 7630 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .mulWrap, some 0, [.val 1, .int 1451609183 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .cast .exact, some 1, [.val 2], [some 0], none⟩,
      ⟨some 5, .total .shlWrap, some 1, [.val 4, .int 11 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .cast .exact, some 1, [.val 3], [some 0], none⟩,
      ⟨some 7, .total .shlWrap, some 1, [.val 5, .val 6], [some 1, some 1], none⟩,
      ⟨some 8, .cast .exact, some 1, [.val 2], [some 0], none⟩,
      ⟨some 9, .total .subWrap, some 1, [.val 7, .val 8], [some 1, some 1], none⟩,
      ⟨some 10, .cast .exact, some 1, [.val 2], [some 0], none⟩,
      ⟨some 11, .total .xor, some 1, [.val 9, .val 10], [some 1, some 1], none⟩,
      ⟨some 12, .total .mulWrap, some 1, [.val 11, .int 8647 (some 1)], [some 1, some 1], none⟩,
      ⟨some 13, .cast .wrap, some 0, [.val 12], [some 1], none⟩,
      ⟨some 14, .total .xor, some 0, [.val 0, .val 13], [some 0, some 0], none⟩], .ret (some (.val 14))⟩]

def loop.ops.f_14_16 : Fn :=
  fn 1 "ops.f_14_16" [0, 1] (some 0) false 1 #[
    ⟨[(0, 0), (1, 1)], #[
      ⟨some 2, .total .xor, some 0, [.val 0, .int 3036 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .exact, some 1, [.val 2], [some 0], none⟩,
      ⟨some 4, .total .xor, some 1, [.val 3, .val 1], [some 1, some 1], none⟩,
      ⟨some 5, .total .and, some 0, [.val 0, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .total .eq, some 2, [.val 5, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 6) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .val 4, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 7, .cast .wrap, some 0, [.val 1], [some 1], none⟩], .br ⟨3, [.val 4, .int 0 (some 0), .val 5, .val 1, .val 7, .int 0 (some 1), .int 1 (some 0)]⟩⟩,
    ⟨[(8, 1), (9, 0), (10, 0), (11, 1), (12, 0), (13, 1), (14, 0)], #[], .br ⟨4, [.val 8, .val 9, .val 10, .val 11, .val 12, .val 13, .val 14]⟩⟩,
    ⟨[(15, 1), (16, 0), (17, 0), (18, 1), (19, 0), (20, 1), (21, 0)], #[
      ⟨some 22, .total .eq, some 2, [.val 21, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 22) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 23, .call 0, some 0, [.val 19], [some 0], some 2⟩,
      ⟨some 24, .cast .exact, some 1, [.val 23], [some 0], none⟩,
      ⟨some 25, .total .addWrap, some 1, [.val 15, .val 24], [some 1, some 1], none⟩,
      ⟨some 26, .total .addWrap, some 0, [.val 16, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 27, .total .xor, some 1, [.val 25, .val 18], [some 1, some 1], none⟩,
      ⟨some 28, .total .xor, some 1, [.val 27, .int 18446744073709550425 (some 1)], [some 1, some 1], none⟩,
      ⟨some 29, .total .ne, some 2, [.val 17, .val 26], [some 0, some 0], none⟩], .cbr (.val 29) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 30, .total .xor, some 1, [.val 20, .int 44 (some 1)], [some 1, some 1], none⟩,
      ⟨some 31, .total .mulWrap, some 1, [.val 30, .int 8351 (some 1)], [some 1, some 1], none⟩,
      ⟨some 32, .cast .wrap, some 0, [.val 31], [some 1], none⟩,
      ⟨some 33, .total .xor, some 0, [.int 8934 (some 0), .val 32], [some 0, some 0], none⟩], .ret (some (.val 33))⟩,
    ⟨[], #[], .br ⟨4, [.val 28, .val 26, .val 17, .val 18, .val 19, .val 20, .int 1 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 15, .val 16, .val 17, .val 18, .val 19, .val 28, .int 2 (some 0)]⟩⟩]

def loop.ops.f_23_0 : Fn :=
  fn 2 "ops.f_23_0" [0, 1, 1] (some 1) false 3 #[
    ⟨[(0, 0), (1, 1), (2, 1)], #[
      ⟨some 3, .total .subWrap, some 0, [.val 0, .int 1193 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .xor, some 1, [.val 1, .val 2], [some 1, some 1], none⟩,
      ⟨some 5, .total .xor, some 0, [.val 3, .val 0], [some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 0, .int 3889 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .total .and, some 0, [.val 5, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .cast .exact, some 1, [.val 6], [some 0], none⟩,
      ⟨some 9, .total .xor, some 1, [.val 8, .val 4], [some 1, some 1], none⟩,
      ⟨some 10, .total .eq, some 2, [.val 7, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 10) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 0), .val 0, .val 1, .val 2, .val 9, .val 7, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 11, .cast .wrap, some 0, [.val 1], [some 1], none⟩,
      ⟨some 12, .total .and, some 0, [.val 11, .int 63 (some 0)], [some 0, some 0], none⟩], .br ⟨3, [.val 0, .val 1, .val 2, .val 9, .int 0 (some 0), .val 7, .val 12, .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 1 (some 0)]⟩⟩,
    ⟨[(13, 0), (14, 1), (15, 1), (16, 1), (17, 0), (18, 0), (19, 0), (20, 0), (21, 1), (22, 1), (23, 1), (24, 0), (25, 0)], #[], .br ⟨4, [.val 13, .val 14, .val 15, .val 16, .val 17, .val 18, .val 19, .val 20, .val 21, .val 22, .val 23, .val 24, .val 25]⟩⟩,
    ⟨[(26, 0), (27, 1), (28, 1), (29, 1), (30, 0), (31, 0), (32, 0), (33, 0), (34, 1), (35, 1), (36, 1), (37, 0), (38, 0)], #[
      ⟨some 39, .total .eq, some 2, [.val 38, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 39) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[
      ⟨some 40, .total .or, some 1, [.val 29, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 41, .total .addWrap, some 0, [.val 30, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .total .eq, some 2, [.val 40, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 43, .total .eq, some 2, [.val 40, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 44, .select, some 1, [.val 43, .int 1 (some 1), .val 40], [some 2, some 1, some 1], none⟩,
      ⟨some 45, .arith .div, some 1, [.int 8094 (some 1), .val 44], [some 1, some 1], some 4⟩,
      ⟨some 46, .select, some 1, [.val 42, .int 0 (some 1), .val 45], [some 2, some 1, some 1], none⟩,
      ⟨some 47, .total .mulWrap, some 1, [.val 46, .val 40], [some 1, some 1], none⟩,
      ⟨some 48, .total .subWrap, some 1, [.int 8094 (some 1), .val 47], [some 1, some 1], none⟩,
      ⟨some 49, .total .xor, some 1, [.val 48, .val 27], [some 1, some 1], none⟩,
      ⟨some 50, .cast .exact, some 1, [.val 32], [some 0], none⟩,
      ⟨some 51, .total .shrWrap, some 1, [.val 49, .val 50], [some 1, some 1], none⟩,
      ⟨some 52, .total .ne, some 2, [.val 31, .val 41], [some 0, some 0], none⟩], .cbr (.val 52) ⟨7, []⟩ ⟨8, []⟩⟩,
    ⟨[], #[
      ⟨some 53, .total .not, some 1, [.val 36], [some 1], none⟩,
      ⟨some 54, .total .xor, some 1, [.val 34, .val 53], [some 1, some 1], none⟩,
      ⟨some 55, .total .addWrap, some 0, [.val 33, .int 8265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 56, .total .shlWrap, some 1, [.val 34, .int 5 (some 1)], [some 1, some 1], none⟩,
      ⟨some 57, .total .xor, some 1, [.val 34, .val 56], [some 1, some 1], none⟩,
      ⟨some 58, .total .mulWrap, some 1, [.val 54, .int 8979 (some 1)], [some 1, some 1], none⟩,
      ⟨some 59, .total .xor, some 1, [.val 57, .int 2220 (some 1)], [some 1, some 1], none⟩,
      ⟨some 60, .total .eq, some 2, [.val 55, .val 37], [some 0, some 0], none⟩], .cbr (.val 60) ⟨9, []⟩ ⟨10, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 26, .val 27, .val 28, .val 51, .val 41, .val 31, .val 32, .val 33, .val 34, .val 35, .val 36, .val 37, .int 1 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 26, .val 27, .val 28, .val 51, .val 31, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 61, .total .xor, some 1, [.val 34, .val 59], [some 1, some 1], none⟩,
      ⟨some 62, .total .xor, some 1, [.val 61, .val 58], [some 1, some 1], none⟩], .ret (some (.val 62))⟩,
    ⟨[], #[
      ⟨some 63, .total .addWrap, some 1, [.val 59, .int 3462 (some 1)], [some 1, some 1], none⟩,
      ⟨some 64, .total .addWrap, some 1, [.val 35, .int 9466 (some 1)], [some 1, some 1], none⟩,
      ⟨some 65, .total .lt, some 2, [.val 63, .val 35], [some 1, some 1], none⟩,
      ⟨some 66, .select, some 1, [.val 65, .val 64, .int 17959 (some 1)], [some 2, some 1, some 1], none⟩,
      ⟨some 67, .total .xor, some 1, [.val 66, .val 58], [some 1, some 1], none⟩,
      ⟨some 68, .total .mulWrap, some 1, [.val 67, .int 8107 (some 1)], [some 1, some 1], none⟩,
      ⟨some 69, .total .xor, some 1, [.val 68, .val 66], [some 1, some 1], none⟩,
      ⟨some 70, .total .mulWrap, some 1, [.val 69, .int 8107 (some 1)], [some 1, some 1], none⟩,
      ⟨some 71, .total .xor, some 1, [.val 70, .val 66], [some 1, some 1], none⟩,
      ⟨some 72, .total .mulWrap, some 1, [.val 71, .int 8107 (some 1)], [some 1, some 1], none⟩,
      ⟨some 73, .total .xor, some 1, [.val 72, .val 66], [some 1, some 1], none⟩,
      ⟨some 74, .total .mulWrap, some 1, [.val 73, .int 8107 (some 1)], [some 1, some 1], none⟩,
      ⟨some 75, .total .xor, some 1, [.val 34, .val 59], [some 1, some 1], none⟩,
      ⟨some 76, .total .xor, some 1, [.val 75, .val 74], [some 1, some 1], none⟩], .ret (some (.val 76))⟩]

def loop.ops.f_5_31 : Fn :=
  fn 3 "ops.f_5_31" [1] (some 0) false 5 #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .xor, some 1, [.val 0, .int 5461 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .cast .wrap, some 0, [.val 1], [some 1], none⟩,
      ⟨some 3, .total .shrWrap, some 0, [.int 9252 (some 0), .val 2], [some 0, some 0], none⟩,
      ⟨some 4, .cast .wrap, some 0, [.val 1], [some 1], none⟩,
      ⟨some 5, .total .le, some 2, [.val 4, .int 3112729022 (some 0)], [some 0, some 0], none⟩], .cbr (.val 5) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 6, .total .addWrap, some 0, [.val 3, .int 818 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .cast .wrap, some 0, [.val 1], [some 1], none⟩,
      ⟨some 8, .total .lt, some 2, [.int 6965 (some 0), .val 7], [some 0, some 0], none⟩], .cbr (.val 8) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[
      ⟨some 9, .total .addWrap, some 0, [.val 3, .int 5974 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .shlWrap, some 1, [.val 1, .int 23 (some 1)], [some 1, some 1], none⟩], .br ⟨3, [.val 0, .val 1, .val 10, .val 9, .int 1 (some 0)]⟩⟩,
    ⟨[(11, 1), (12, 1), (13, 1), (14, 0), (15, 0)], #[], .br ⟨7, [.int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 0), .int 0 (some 1), .int 0 (some 1), .int 0 (some 0), .int 0 (some 1), .int 0 (some 0), .val 15]⟩⟩,
    ⟨[], #[
      ⟨some 16, .total .shlWrap, some 1, [.val 1, .int 23 (some 1)], [some 1, some 1], none⟩], .br ⟨6, [.val 0, .val 1, .val 16, .val 6, .int 1 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨6, [.val 0, .int 43431333 (some 1), .int 364328427454464 (some 1), .val 6, .int 1 (some 0)]⟩⟩,
    ⟨[(17, 1), (18, 1), (19, 1), (20, 0), (21, 0)], #[], .br ⟨3, [.val 17, .val 18, .val 19, .val 20, .val 21]⟩⟩,
    ⟨[(22, 1), (23, 1), (24, 0), (25, 0), (26, 1), (27, 1), (28, 0), (29, 0), (30, 1), (31, 1), (32, 0), (33, 1), (34, 0), (35, 0)], #[
      ⟨some 36, .total .eq, some 2, [.val 35, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 36) ⟨8, []⟩ ⟨9, []⟩⟩,
    ⟨[], #[
      ⟨some 37, .cast .exact, some 1, [.val 14], [some 0], none⟩,
      ⟨some 38, .total .xor, some 1, [.val 37, .val 12], [some 1, some 1], none⟩,
      ⟨some 39, .total .eq, some 2, [.val 11, .val 13], [some 1, some 1], none⟩], .cbr (.val 39) ⟨10, []⟩ ⟨11, []⟩⟩,
    ⟨[], #[
      ⟨some 40, .total .eq, some 2, [.val 35, .int 2 (some 0)], [some 0, some 0], none⟩], .cbr (.val 40) ⟨14, []⟩ ⟨15, []⟩⟩,
    ⟨[], #[
      ⟨some 41, .total .mulWrap, some 1, [.val 38, .int 9487 (some 1)], [some 1, some 1], none⟩,
      ⟨some 42, .cast .wrap, some 0, [.val 41], [some 1], none⟩,
      ⟨some 43, .total .addWrap, some 0, [.val 42, .int 8201 (some 0)], [some 0, some 0], none⟩,
      ⟨some 44, .cast .exact, some 1, [.val 43], [some 0], none⟩,
      ⟨some 45, .total .xor, some 1, [.val 44, .val 41], [some 1, some 1], none⟩,
      ⟨some 46, .total .mulWrap, some 1, [.val 45, .int 9493 (some 1)], [some 1, some 1], none⟩,
      ⟨some 47, .cast .wrap, some 0, [.val 46], [some 1], none⟩,
      ⟨some 48, .total .lt, some 2, [.int 4294960408 (some 0), .val 47], [some 0, some 0], none⟩], .cbr (.val 48) ⟨12, []⟩ ⟨13, []⟩⟩,
    ⟨[], #[
      ⟨some 49, .total .mulWrap, some 1, [.val 38, .int 7371 (some 1)], [some 1, some 1], none⟩], .br ⟨7, [.val 11, .val 49, .int 5 (some 0), .val 14, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 50, .cast .exact, some 1, [.val 14], [some 0], none⟩,
      ⟨some 51, .total .xor, some 1, [.val 50, .int 7611 (some 1)], [some 1, some 1], none⟩,
      ⟨some 52, .cast .wrap, some 0, [.val 51], [some 1], none⟩,
      ⟨some 53, .cast .exact, some 1, [.val 52], [some 0], none⟩,
      ⟨some 54, .total .mulWrap, some 1, [.val 53, .int 431460899 (some 1)], [some 1, some 1], none⟩], .br ⟨7, [.val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 11, .val 46, .val 14, .val 54, .val 14, .int 4 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨7, [.val 22, .val 23, .val 24, .val 25, .val 26, .val 27, .val 28, .val 29, .val 11, .val 46, .val 14, .int 2081367376776 (some 1), .int 3939 (some 0), .int 4 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 55, .cast .wrap, some 0, [.val 23], [some 1], none⟩,
      ⟨some 56, .total .addWrap, some 0, [.val 55, .int 4058 (some 0)], [some 0, some 0], none⟩,
      ⟨some 57, .cast .wrap, some 0, [.val 23], [some 1], none⟩,
      ⟨some 58, .total .lt, some 2, [.val 56, .val 57], [some 0, some 0], none⟩,
      ⟨some 59, .cast .wrap, some 0, [.val 23], [some 1], none⟩,
      ⟨some 60, .total .addWrap, some 0, [.val 59, .int 4058 (some 0)], [some 0, some 0], none⟩,
      ⟨some 61, .total .ne, some 2, [.val 60, .int 0 (some 0)], [some 0, some 0], none⟩,
      ⟨some 62, .total .and, some 2, [.val 58, .val 61], [some 2, some 2], none⟩], .cbr (.val 62) ⟨16, []⟩ ⟨17, []⟩⟩,
    ⟨[], #[
      ⟨some 63, .total .eq, some 2, [.val 35, .int 3 (some 0)], [some 0, some 0], none⟩], .cbr (.val 63) ⟨18, []⟩ ⟨19, []⟩⟩,
    ⟨[], #[
      ⟨some 64, .cast .exact, some 1, [.val 25], [some 0], none⟩,
      ⟨some 65, .total .xor, some 1, [.val 64, .val 23], [some 1, some 1], none⟩,
      ⟨some 66, .cast .wrap, some 0, [.val 65], [some 1], none⟩,
      ⟨some 67, .total .xor, some 0, [.val 66, .int 128712911 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 67))⟩,
    ⟨[], #[], .br ⟨7, [.val 22, .val 23, .val 24, .val 25, .val 22, .val 23, .val 24, .val 25, .val 30, .val 31, .val 32, .val 33, .val 34, .int 3 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 68, .cast .exact, some 1, [.val 29], [some 0], none⟩,
      ⟨some 69, .total .eq, some 2, [.val 68, .val 26], [some 1, some 1], none⟩], .cbr (.val 69) ⟨20, []⟩ ⟨21, []⟩⟩,
    ⟨[], #[
      ⟨some 70, .total .xor, some 1, [.val 31, .val 33], [some 1, some 1], none⟩,
      ⟨some 71, .total .and, some 1, [.val 30, .int 4294967295 (some 1)], [some 1, some 1], none⟩,
      ⟨some 72, .cast .exact, some 1, [.val 34], [some 0], none⟩,
      ⟨some 73, .total .xor, some 1, [.val 71, .val 72], [some 1, some 1], none⟩,
      ⟨some 74, .total .shlWrap, some 1, [.val 70, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 75, .total .addWrap, some 1, [.val 70, .val 74], [some 1, some 1], none⟩,
      ⟨some 76, .total .shlWrap, some 1, [.val 75, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 77, .total .addWrap, some 1, [.val 75, .val 76], [some 1, some 1], none⟩,
      ⟨some 78, .total .shlWrap, some 1, [.val 77, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 79, .total .addWrap, some 1, [.val 77, .val 78], [some 1, some 1], none⟩,
      ⟨some 80, .total .xor, some 1, [.val 79, .val 33], [some 1, some 1], none⟩,
      ⟨some 81, .total .shlWrap, some 1, [.val 80, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 82, .total .addWrap, some 1, [.val 80, .val 81], [some 1, some 1], none⟩,
      ⟨some 83, .total .shlWrap, some 1, [.val 82, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 84, .total .addWrap, some 1, [.val 82, .val 83], [some 1, some 1], none⟩,
      ⟨some 85, .total .shlWrap, some 1, [.val 84, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 86, .total .addWrap, some 1, [.val 84, .val 85], [some 1, some 1], none⟩,
      ⟨some 87, .total .xor, some 1, [.val 86, .val 33], [some 1, some 1], none⟩,
      ⟨some 88, .total .shlWrap, some 1, [.val 87, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 89, .total .addWrap, some 1, [.val 87, .val 88], [some 1, some 1], none⟩,
      ⟨some 90, .total .shlWrap, some 1, [.val 89, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 91, .total .addWrap, some 1, [.val 89, .val 90], [some 1, some 1], none⟩,
      ⟨some 92, .total .shlWrap, some 1, [.val 91, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 93, .total .addWrap, some 1, [.val 91, .val 92], [some 1, some 1], none⟩,
      ⟨some 94, .total .xor, some 1, [.val 93, .val 33], [some 1, some 1], none⟩,
      ⟨some 95, .total .shlWrap, some 1, [.val 94, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 96, .total .addWrap, some 1, [.val 94, .val 95], [some 1, some 1], none⟩,
      ⟨some 97, .total .shlWrap, some 1, [.val 96, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 98, .total .addWrap, some 1, [.val 96, .val 97], [some 1, some 1], none⟩,
      ⟨some 99, .total .shlWrap, some 1, [.val 98, .int 3 (some 1)], [some 1, some 1], none⟩,
      ⟨some 100, .total .addWrap, some 1, [.val 98, .val 99], [some 1, some 1], none⟩,
      ⟨some 101, .total .xor, some 1, [.val 73, .val 100], [some 1, some 1], none⟩,
      ⟨some 102, .cast .exact, some 1, [.val 32], [some 0], none⟩,
      ⟨some 103, .total .xor, some 1, [.val 102, .val 101], [some 1, some 1], none⟩,
      ⟨some 104, .total .mulWrap, some 1, [.val 103, .int 7371 (some 1)], [some 1, some 1], none⟩], .br ⟨7, [.val 30, .val 104, .int 5 (some 0), .val 32, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 105, .total .subWrap, some 0, [.val 28, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 106, .total .ne, some 2, [.val 28, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 106) ⟨22, []⟩ ⟨23, []⟩⟩,
    ⟨[], #[
      ⟨some 107, .total .subWrap, some 0, [.val 28, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 108, .total .ne, some 2, [.val 28, .int 1 (some 0)], [some 0, some 0], none⟩], .cbr (.val 108) ⟨24, []⟩ ⟨25, []⟩⟩,
    ⟨[], #[
      ⟨some 109, .cast .exact, some 1, [.val 29], [some 0], none⟩], .br ⟨7, [.val 22, .val 23, .val 24, .val 25, .val 26, .val 109, .val 105, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .int 3 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 110, .cast .exact, some 1, [.val 29], [some 0], none⟩,
      ⟨some 111, .cast .exact, some 1, [.val 29], [some 0], none⟩,
      ⟨some 112, .total .xor, some 1, [.val 110, .val 111], [some 1, some 1], none⟩,
      ⟨some 113, .cast .wrap, some 0, [.val 112], [some 1], none⟩,
      ⟨some 114, .total .xor, some 0, [.val 113, .int 128712911 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 114))⟩,
    ⟨[], #[], .br ⟨7, [.val 26, .val 27, .val 107, .val 29, .val 26, .val 27, .val 28, .val 29, .val 30, .val 31, .val 32, .val 33, .val 34, .int 2 (some 0)]⟩⟩,
    ⟨[], #[
      ⟨some 115, .cast .exact, some 1, [.val 29], [some 0], none⟩,
      ⟨some 116, .total .xor, some 1, [.val 115, .val 27], [some 1, some 1], none⟩,
      ⟨some 117, .cast .wrap, some 0, [.val 116], [some 1], none⟩,
      ⟨some 118, .total .xor, some 0, [.val 117, .int 128712911 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 118))⟩]

def loop : Module := ⟨loop.tables, .checked, #[
    some loop.ops.f_10_28,
    some loop.ops.f_14_16,
    some loop.ops.f_23_0,
    some loop.ops.f_5_31]⟩

abbrev loop.at.ops.f_10_28 : FnId := 0
abbrev loop.at.ops.f_14_16 : FnId := 1
abbrev loop.at.ops.f_23_0 : FnId := 2
abbrev loop.at.ops.f_5_31 : FnId := 3

end Ir.Code
