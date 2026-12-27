import A64Stave.RefineCmd
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def clean.types : Types where
  keys := #[
    .int false .w64,
    .int false .w32,
    .bool]
  shapes := #[
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩]

def clean.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := clean.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.f_12_2",
    site "src/ops.stv" 2 18 "ops.f_12_2",
    site "src/ops.stv" 9 19 "ops.f_29_49",
    site "src/ops.stv" 12 22 "ops.f_29_49",
    site "src/ops.stv" 18 19 "ops.f_1_19",
    site "src/ops.stv" 19 20 "ops.f_1_19",
    site "src/ops.stv" 20 35 "ops.f_1_19",
    site "src/ops.stv" 26 44 "ops.f_1_19",
    site "src/ops.stv" 29 19 "ops.f_15_5",
    site "src/ops.stv" 37 19 "ops.f_21_7",
    site "src/ops.stv" 48 19 "ops.f_52_23",
    site "src/ops.stv" 58 19 "ops.f_35_18",
    site "src/ops.stv" 69 54 "ops.f_35_18",
    site "src/ops.stv" 75 19 "ops.f_20_9",
    site "src/ops.stv" 80 44 "ops.f_20_9",
    site "src/ops.stv" 88 19 "ops.f_39_37",
    site "src/ops.stv" 96 34 "ops.f_39_37",
    site "src/ops.stv" 96 16 "ops.f_39_37",
    site "src/ops.stv" 98 12 "ops.f_39_37",
    site "src/ops.stv" 101 19 "ops.f_2_18",
    site "src/ops.stv" 113 19 "ops.f_66_48",
    site "src/ops.stv" 126 45 "ops.f_66_48",
    site "src/ops.stv" 127 31 "ops.f_66_48",
    site "src/ops.stv" 83 4 "ops.finish"]
  statics := #[]
  main := none
  init := none
  cell := none

def clean.ops.f_12_2 : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.f_12_2", [], [0, 1, 0, 0], (some 0), [], (some "f_12_2"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0), (1, 1), (2, 0), (3, 0)], #[
      ⟨some 4, .total .or, some 0, [.val 2, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .arith .rem, some 0, [.val 0, .val 4], [some 0, some 0], some 1⟩,
      ⟨some 6, .total .gt, some 2, [.val 1, .int 4294961580 (some 1)], [some 1, some 1], none⟩], .cbr (.val 6) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 7, .total .shlWrap, some 1, [.val 1, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 8, .total .or, some 1, [.val 1, .val 7], [some 1, some 1], none⟩,
      ⟨some 9, .cast .exact, some 0, [.val 8], [some 1], none⟩,
      ⟨some 10, .total .mulWrap, some 0, [.val 0, .val 2], [some 0, some 0], none⟩,
      ⟨some 11, .total .addWrap, some 0, [.val 9, .val 10], [some 0, some 0], none⟩,
      ⟨some 12, .total .xor, some 0, [.val 5, .val 11], [some 0, some 0], none⟩], .ret (some (.val 12))⟩,
    ⟨[], #[
      ⟨some 13, .total .xor, some 0, [.val 5, .val 0], [some 0, some 0], none⟩,
      ⟨some 14, .total .xor, some 0, [.val 13, .val 2], [some 0, some 0], none⟩,
      ⟨some 15, .total .xor, some 0, [.val 14, .val 3], [some 0, some 0], none⟩,
      ⟨some 16, .total .xor, some 0, [.val 15, .int 3985 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 16))⟩]⟩

def clean.ops.f_29_49 : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.f_29_49", [], [0, 1], (some 1), [], (some "f_29_49"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[(0, 0), (1, 1)], #[
      ⟨some 2, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 3, .total .xor, some 0, [.val 0, .val 2], [some 0, some 0], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 3, .int 1815 (some 0)], [some 0, some 0], none⟩], .br ⟨1, [.int 1 (some 0), .val 4]⟩⟩,
    ⟨[(5, 0), (6, 0)], #[
      ⟨some 7, .total .lt, some 2, [.val 5, .int 6 (some 0)], [some 0, some 0], none⟩], .cbr (.val 7) ⟨2, []⟩ ⟨3, [.val 6]⟩⟩,
    ⟨[], #[
      ⟨some 8, .total .addWrap, some 0, [.val 6, .int 817 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .or, some 0, [.val 8, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .arith .rem, some 0, [.val 0, .val 9], [some 0, some 0], some 3⟩,
      ⟨some 11, .total .and, some 0, [.val 10, .val 5], [some 0, some 0], none⟩,
      ⟨some 12, .total .xor, some 0, [.val 11, .val 6], [some 0, some 0], none⟩,
      ⟨some 13, .total .mulWrap, some 0, [.val 12, .int 9655 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .addWrap, some 0, [.val 5, .int 1 (some 0)], [some 0, some 0], none⟩], .br ⟨1, [.val 14, .val 13]⟩⟩,
    ⟨[(15, 0)], #[
      ⟨some 16, .cast .wrap, some 1, [.val 15], [some 0], none⟩,
      ⟨some 17, .total .xor, some 1, [.val 1, .val 16], [some 1, some 1], none⟩], .ret (some (.val 17))⟩]⟩

def clean.ops.f_1_19 : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.f_1_19", [], [0, 0, 0, 1], (some 0), [], (some "f_1_19"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 0), (1, 0), (2, 0), (3, 1)], #[
      ⟨some 4, .total .or, some 1, [.val 3, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .arith .rem, some 1, [.int 950 (some 1), .val 4], [some 1, some 1], some 5⟩,
      ⟨some 6, .total .addWrap, some 0, [.val 1, .int 3981 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .arith .shr, some 0, [.val 1, .int 4 (some 0)], [some 0, some 0], some 6⟩,
      ⟨some 8, .total .and, some 0, [.val 6, .val 7], [some 0, some 0], none⟩,
      ⟨some 9, .cast .exact, some 0, [.val 5], [some 1], none⟩,
      ⟨some 10, .total .mulWrap, some 0, [.val 8, .val 9], [some 0, some 0], none⟩,
      ⟨some 11, .total .xor, some 0, [.val 10, .val 0], [some 0, some 0], none⟩,
      ⟨some 12, .total .xor, some 0, [.val 11, .val 1], [some 0, some 0], none⟩,
      ⟨some 13, .total .xor, some 0, [.val 12, .val 2], [some 0, some 0], none⟩,
      ⟨some 14, .cast .exact, some 0, [.val 3], [some 1], none⟩,
      ⟨some 15, .total .xor, some 0, [.val 13, .val 14], [some 0, some 0], none⟩,
      ⟨some 16, .total .xor, some 0, [.val 15, .int 3456 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .total .mulWrap, some 0, [.val 16, .int 8483 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .total .gt, some 2, [.val 17, .int 18446744073709547212 (some 0)], [some 0, some 0], none⟩], .cbr (.val 18) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 19, .total .xor, some 0, [.val 17, .int 84 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 19))⟩,
    ⟨[], #[
      ⟨some 20, .total .addWrap, some 1, [.val 3, .int 4874 (some 1)], [some 1, some 1], none⟩,
      ⟨some 21, .total .xor, some 1, [.val 20, .int 21741282 (some 1)], [some 1, some 1], none⟩,
      ⟨some 22, .cast .exact, some 0, [.val 21], [some 1], none⟩,
      ⟨some 23, .total .xor, some 0, [.val 2, .int 21741282 (some 0)], [some 0, some 0], none⟩,
      ⟨some 24, .total .subWrap, some 0, [.val 22, .val 23], [some 0, some 0], none⟩,
      ⟨some 25, .total .subWrap, some 0, [.val 24, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 26, .arith .div, some 0, [.val 0, .int 3209 (some 0)], [some 0, some 0], some 7⟩,
      ⟨some 27, .total .xor, some 0, [.val 25, .val 26], [some 0, some 0], none⟩], .ret (some (.val 27))⟩]⟩

def clean.ops.f_15_5 : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.f_15_5", [], [0], (some 0), [], (some "f_15_5"), none, false, false, false, false, (some 8), true⟩, [], some #[
    ⟨[(0, 0)], #[], .br ⟨1, [.int 0 (some 1), .int 3883 (some 0)]⟩⟩,
    ⟨[(1, 1), (2, 0)], #[
      ⟨some 3, .total .lt, some 2, [.val 1, .int 4 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨2, []⟩ ⟨3, [.val 2]⟩⟩,
    ⟨[], #[
      ⟨some 4, .total .xor, some 0, [.val 2, .int 4136 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .mulWrap, some 0, [.val 4, .int 8305322654400396127 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .total .xor, some 0, [.val 5, .int 6010 (some 0)], [some 0, some 0], none⟩,
      ⟨some 7, .total .mulWrap, some 0, [.val 6, .int 3441 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .addWrap, some 1, [.val 1, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨1, [.val 8, .val 7]⟩⟩,
    ⟨[(9, 0)], #[
      ⟨some 10, .total .not, some 0, [.val 0], [some 0], none⟩,
      ⟨some 11, .total .and, some 0, [.val 9, .val 10], [some 0, some 0], none⟩], .ret (some (.val 11))⟩]⟩

def clean.ops.f_21_7 : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.f_21_7", [], [0], (some 1), [], (some "f_21_7"), none, false, false, false, false, (some 9), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .gt, some 2, [.val 0, .int 259 (some 0)], [some 0, some 0], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 808335328 (some 1)))⟩,
    ⟨[], #[
      ⟨some 2, .total .mulWrap, some 0, [.val 0, .int 4774 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .subWrap, some 0, [.int 13589005324373060818 (some 0), .val 2], [some 0, some 0], none⟩,
      ⟨some 4, .total .and, some 0, [.val 3, .int 9129 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .mulWrap, some 0, [.val 4, .int 4265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 6, .total .and, some 0, [.val 5, .val 3], [some 0, some 0], none⟩,
      ⟨some 7, .cast .wrap, some 1, [.val 6], [some 0], none⟩,
      ⟨some 8, .cast .exact, some 0, [.val 7], [some 1], none⟩,
      ⟨some 9, .total .mulWrap, some 0, [.val 8, .int 4265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 10, .total .and, some 0, [.val 9, .val 3], [some 0, some 0], none⟩,
      ⟨some 11, .cast .wrap, some 1, [.val 10], [some 0], none⟩,
      ⟨some 12, .cast .exact, some 0, [.val 11], [some 1], none⟩,
      ⟨some 13, .total .mulWrap, some 0, [.val 12, .int 4265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .and, some 0, [.val 13, .val 3], [some 0, some 0], none⟩,
      ⟨some 15, .total .mulWrap, some 0, [.val 14, .int 4265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .cast .wrap, some 1, [.val 15], [some 0], none⟩,
      ⟨some 17, .total .xor, some 1, [.val 16, .int 808326217 (some 1)], [some 1, some 1], none⟩], .ret (some (.val 17))⟩]⟩

def clean.ops.f_52_23 : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.f_52_23", [], [0, 1], (some 1), [], (some "f_52_23"), none, false, false, false, false, (some 10), true⟩, [], some #[
    ⟨[(0, 0), (1, 1)], #[
      ⟨some 2, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 3, .total .xor, some 0, [.val 0, .val 2], [some 0, some 0], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 3, .int 4993 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .not, some 1, [.val 1], [some 1], none⟩,
      ⟨some 6, .total .le, some 2, [.val 5, .val 1], [some 1, some 1], none⟩], .cbr (.val 6) ⟨1, []⟩ ⟨2, [.val 4]⟩⟩,
    ⟨[], #[
      ⟨some 7, .total .mulWrap, some 0, [.val 4, .int 2 (some 0)], [some 0, some 0], none⟩,
      ⟨some 8, .total .addWrap, some 0, [.val 7, .int 1265 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .xor, some 0, [.val 8, .val 4], [some 0, some 0], none⟩,
      ⟨some 10, .total .mulWrap, some 0, [.val 9, .int 5089 (some 0)], [some 0, some 0], none⟩,
      ⟨some 11, .cast .wrap, some 1, [.val 10], [some 0], none⟩,
      ⟨some 12, .total .xor, some 1, [.val 1, .val 11], [some 1, some 1], none⟩], .ret (some (.val 12))⟩,
    ⟨[(13, 0)], #[
      ⟨some 14, .total .and, some 0, [.val 13, .int 7 (some 0)], [some 0, some 0], none⟩,
      ⟨some 15, .total .mulWrap, some 0, [.val 14, .int 770310295 (some 0)], [some 0, some 0], none⟩,
      ⟨some 16, .total .addWrap, some 0, [.val 13, .val 15], [some 0, some 0], none⟩,
      ⟨some 17, .total .xor, some 0, [.val 16, .int 9520 (some 0)], [some 0, some 0], none⟩,
      ⟨some 18, .total .mulWrap, some 0, [.val 17, .int 6747 (some 0)], [some 0, some 0], none⟩,
      ⟨some 19, .cast .wrap, some 1, [.val 18], [some 0], none⟩,
      ⟨some 20, .total .xor, some 1, [.val 1, .val 19], [some 1, some 1], none⟩], .ret (some (.val 20))⟩]⟩

def clean.ops.f_35_18 : Fn :=
  ⟨⟨⟨[6], false⟩, "ops.f_35_18", [], [1, 1], (some 0), [], (some "f_35_18"), none, false, false, false, false, (some 11), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .subWrap, some 1, [.int 6477 (some 1), .val 0], [some 1, some 1], none⟩,
      ⟨some 3, .cast .exact, some 0, [.val 2], [some 1], none⟩,
      ⟨some 4, .total .addWrap, some 0, [.val 3, .int 77 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .xor, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 6, .total .xor, some 1, [.val 5, .int 5772 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .cast .exact, some 0, [.val 6], [some 1], none⟩], .br ⟨1, [.int 1 (some 1), .val 7]⟩⟩,
    ⟨[(8, 1), (9, 0)], #[
      ⟨some 10, .total .lt, some 2, [.val 8, .int 5 (some 1)], [some 1, some 1], none⟩], .cbr (.val 10) ⟨2, []⟩ ⟨3, [.val 9]⟩⟩,
    ⟨[], #[
      ⟨some 11, .total .or, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 12, .cast .wrap, some 1, [.val 9], [some 0], none⟩,
      ⟨some 13, .total .xor, some 1, [.val 11, .val 12], [some 1, some 1], none⟩,
      ⟨some 14, .total .ne, some 2, [.val 13, .val 0], [some 1, some 1], none⟩], .cbr (.val 14) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(15, 0)], #[
      ⟨some 16, .total .mulWrap, some 0, [.val 15, .int 5506 (some 0)], [some 0, some 0], none⟩,
      ⟨some 17, .total .xor, some 0, [.val 16, .val 15], [some 0, some 0], none⟩], .ret (some (.val 17))⟩,
    ⟨[], #[], .br ⟨3, [.val 9]⟩⟩,
    ⟨[], #[
      ⟨some 18, .total .le, some 2, [.val 9, .int 18446744073709542987 (some 0)], [some 0, some 0], none⟩], .cbr (.val 18) ⟨9, []⟩ ⟨10, [.int 0 (some 2)]⟩⟩,
    ⟨[], #[
      ⟨some 19, .total .addWrap, some 0, [.val 9, .val 4], [some 0, some 0], none⟩], .br ⟨8, [.val 19]⟩⟩,
    ⟨[], #[
      ⟨some 20, .total .addWrap, some 0, [.val 9, .int 15908029127714950259 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .total .shlWrap, some 0, [.val 20, .int 28 (some 0)], [some 0, some 0], none⟩,
      ⟨some 22, .total .and, some 0, [.int 9674137705124374403 (some 0), .val 21], [some 0, some 0], none⟩,
      ⟨some 23, .total .xor, some 0, [.val 9, .val 22], [some 0, some 0], none⟩,
      ⟨some 24, .total .shlWrap, some 0, [.val 9, .int 8 (some 0)], [some 0, some 0], none⟩,
      ⟨some 25, .total .or, some 0, [.val 24, .int 1 (some 0)], [some 0, some 0], none⟩,
      ⟨some 26, .arith .rem, some 0, [.val 9, .val 25], [some 0, some 0], some 12⟩,
      ⟨some 27, .total .xor, some 0, [.val 23, .val 26], [some 0, some 0], none⟩], .br ⟨8, [.val 27]⟩⟩,
    ⟨[(28, 0)], #[
      ⟨some 29, .total .addWrap, some 1, [.val 8, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨1, [.val 29, .val 28]⟩⟩,
    ⟨[], #[
      ⟨some 30, .total .eq, some 2, [.val 1, .val 8], [some 1, some 1], none⟩], .br ⟨10, [.val 30]⟩⟩,
    ⟨[(31, 2)], #[], .cbr (.val 31) ⟨6, []⟩ ⟨7, []⟩⟩]⟩

def clean.ops.f_20_9 : Fn :=
  ⟨⟨⟨[7], false⟩, "ops.f_20_9", [], [0, 0, 1], (some 1), [], (some "f_20_9"), none, false, false, false, false, (some 13), true⟩, [], some #[
    ⟨[(0, 0), (1, 0), (2, 1)], #[
      ⟨some 3, .total .addWrap, some 0, [.val 0, .int 5805 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .total .xor, some 0, [.val 3, .int 5805 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .and, some 1, [.val 2, .int 7 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .total .eq, some 2, [.val 5, .int 7 (some 1)], [some 1, some 1], none⟩], .cbr (.val 6) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 7855 (some 0)]⟩⟩,
    ⟨[], #[], .br ⟨3, [.int 0 (some 0)]⟩⟩,
    ⟨[(7, 0)], #[
      ⟨some 8, .total .mulWrap, some 0, [.val 4, .int 1117 (some 0)], [some 0, some 0], none⟩,
      ⟨some 9, .total .subWrap, some 0, [.int 5578 (some 0), .val 0], [some 0, some 0], none⟩,
      ⟨some 10, .total .xor, some 0, [.val 8, .val 9], [some 0, some 0], none⟩,
      ⟨some 11, .total .mulWrap, some 0, [.val 10, .int 5133 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .total .and, some 1, [.val 2, .int 4294967288 (some 1)], [some 1, some 1], none⟩,
      ⟨some 13, .cast .exact, some 0, [.val 12], [some 1], none⟩,
      ⟨some 14, .total .addWrap, some 0, [.val 13, .val 11], [some 0, some 0], none⟩,
      ⟨some 15, .total .xor, some 0, [.val 1, .val 7], [some 0, some 0], none⟩,
      ⟨some 16, .total .xor, some 0, [.val 15, .val 14], [some 0, some 0], none⟩,
      ⟨some 17, .cast .wrap, some 1, [.val 16], [some 0], none⟩,
      ⟨some 18, .arith .shr, some 1, [.val 2, .int 19 (some 1)], [some 1, some 1], some 14⟩,
      ⟨some 19, .total .xor, some 1, [.val 17, .val 18], [some 1, some 1], none⟩], .ret (some (.val 19))⟩]⟩

def clean.ops.f_39_37 : Fn :=
  ⟨⟨⟨[8], false⟩, "ops.f_39_37", [], [1, 0, 1, 1], (some 0), [], (some "f_39_37"), none, false, false, false, false, (some 15), true⟩, [], some #[
    ⟨[(0, 1), (1, 0), (2, 1), (3, 1)], #[
      ⟨some 4, .total .xor, some 1, [.val 0, .val 3], [some 1, some 1], none⟩,
      ⟨some 5, .cast .exact, some 0, [.val 4], [some 1], none⟩,
      ⟨some 6, .cast .exact, some 0, [.val 2], [some 1], none⟩,
      ⟨some 7, .total .xor, some 0, [.val 5, .val 6], [some 0, some 0], none⟩,
      ⟨some 8, .total .xor, some 0, [.val 7, .val 1], [some 0, some 0], none⟩,
      ⟨some 9, .total .xor, some 1, [.val 0, .int 4168017708 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .eq, some 2, [.val 9, .val 3], [some 1, some 1], none⟩], .cbr (.val 10) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 11, .total .xor, some 0, [.val 8, .int 7872472496236954637 (some 0)], [some 0, some 0], none⟩,
      ⟨some 12, .total .xor, some 0, [.val 11, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .total .subWrap, some 0, [.val 1, .val 12], [some 0, some 0], none⟩,
      ⟨some 14, .total .xor, some 0, [.val 13, .val 12], [some 0, some 0], none⟩], .ret (some (.val 14))⟩,
    ⟨[], #[
      ⟨some 15, .total .gt, some 2, [.val 1, .int 18446744073709542780 (some 0)], [some 0, some 0], none⟩], .cbr (.val 15) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .br ⟨5, [.val 2]⟩⟩,
    ⟨[], #[], .br ⟨5, [.val 3]⟩⟩,
    ⟨[(16, 1)], #[
      ⟨some 17, .total .le, some 2, [.val 0, .val 16], [some 1, some 1], none⟩], .cbr (.val 17) ⟨6, []⟩ ⟨7, []⟩⟩,
    ⟨[], #[
      ⟨some 18, .arith .shr, some 0, [.val 1, .int 22 (some 0)], [some 0, some 0], some 16⟩,
      ⟨some 19, .call 11, some 0, [.val 0, .val 1, .val 3, .val 18, .val 2], [some 1, some 0, some 1, some 0, some 1], some 17⟩], .ret (some (.val 19))⟩,
    ⟨[], #[
      ⟨some 20, .total .xor, some 0, [.val 8, .int 7872472496236954635 (some 0)], [some 0, some 0], none⟩,
      ⟨some 21, .total .mulWrap, some 0, [.val 20, .int 3741 (some 0)], [some 0, some 0], none⟩,
      ⟨some 22, .total .subWrap, some 0, [.int 2511606194162900003 (some 0), .val 21], [some 0, some 0], none⟩,
      ⟨some 23, .call 11, some 0, [.val 0, .val 1, .val 3, .val 22, .val 2], [some 1, some 0, some 1, some 0, some 1], some 18⟩], .ret (some (.val 23))⟩]⟩

def clean.ops.f_2_18 : Fn :=
  ⟨⟨⟨[9], false⟩, "ops.f_2_18", [], [1], (some 1), [], (some "f_2_18"), none, false, false, false, false, (some 19), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .subWrap, some 1, [.val 0, .int 5095 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .total .and, some 1, [.val 1, .int 7 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .total .eq, some 2, [.val 2, .int 0 (some 1)], [some 1, some 1], none⟩], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 4713 (some 1)))⟩,
    ⟨[], #[
      ⟨some 4, .total .xor, some 1, [.val 0, .int 4713 (some 1)], [some 1, some 1], none⟩], .br ⟨3, [.int 0 (some 1), .val 4]⟩⟩,
    ⟨[(5, 1), (6, 1)], #[
      ⟨some 7, .total .lt, some 2, [.val 5, .val 2], [some 1, some 1], none⟩], .cbr (.val 7) ⟨4, []⟩ ⟨5, [.val 6]⟩⟩,
    ⟨[], #[
      ⟨some 8, .total .xor, some 1, [.val 6, .int 10 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .addWrap, some 1, [.val 5, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨3, [.val 9, .val 8]⟩⟩,
    ⟨[(10, 1)], #[
      ⟨some 11, .total .xor, some 1, [.val 0, .val 10], [some 1, some 1], none⟩], .ret (some (.val 11))⟩]⟩

def clean.ops.f_66_48 : Fn :=
  ⟨⟨⟨[10], false⟩, "ops.f_66_48", [], [1], (some 0), [], (some "f_66_48"), none, false, false, false, false, (some 20), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .total .xor, some 1, [.val 0, .int 2218 (some 1)], [some 1, some 1], none⟩,
      ⟨some 2, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 3, .total .not, some 0, [.val 2], [some 0], none⟩,
      ⟨some 4, .total .mulWrap, some 0, [.val 3, .int 9915 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .subWrap, some 1, [.int 3651 (some 1), .val 0], [some 1, some 1], none⟩,
      ⟨some 6, .total .shlWrap, some 1, [.val 0, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .total .xor, some 1, [.val 5, .val 6], [some 1, some 1], none⟩,
      ⟨some 8, .total .and, some 1, [.val 7, .int 7 (some 1)], [some 1, some 1], none⟩], .br ⟨1, [.int 0 (some 1), .val 4]⟩⟩,
    ⟨[(9, 1), (10, 0)], #[
      ⟨some 11, .total .lt, some 2, [.val 9, .val 8], [some 1, some 1], none⟩], .cbr (.val 11) ⟨2, []⟩ ⟨3, [.val 10]⟩⟩,
    ⟨[], #[
      ⟨some 12, .total .shlWrap, some 0, [.val 10, .int 29 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .total .lt, some 2, [.val 12, .val 10], [some 0, some 0], none⟩], .cbr (.val 13) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(14, 0)], #[
      ⟨some 15, .total .and, some 1, [.val 0, .val 8], [some 1, some 1], none⟩], .br ⟨7, [.int 0 (some 1), .val 14]⟩⟩,
    ⟨[], #[
      ⟨some 16, .cast .wrap, some 1, [.val 10], [some 0], none⟩,
      ⟨some 17, .total .xor, some 1, [.int 9318 (some 1), .val 16], [some 1, some 1], none⟩,
      ⟨some 18, .cast .exact, some 0, [.val 17], [some 1], none⟩,
      ⟨some 19, .total .addWrap, some 0, [.val 10, .val 18], [some 0, some 0], none⟩], .br ⟨6, [.val 19]⟩⟩,
    ⟨[], #[
      ⟨some 20, .total .addWrap, some 0, [.val 10, .int 7065 (some 0)], [some 0, some 0], none⟩], .br ⟨6, [.val 20]⟩⟩,
    ⟨[(21, 0)], #[
      ⟨some 22, .total .addWrap, some 1, [.val 9, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨1, [.val 22, .val 21]⟩⟩,
    ⟨[(23, 1), (24, 0)], #[
      ⟨some 25, .total .lt, some 2, [.val 23, .val 15], [some 1, some 1], none⟩], .cbr (.val 25) ⟨8, []⟩ ⟨9, [.val 24]⟩⟩,
    ⟨[], #[
      ⟨some 26, .cast .wrap, some 1, [.val 24], [some 0], none⟩,
      ⟨some 27, .total .addWrap, some 1, [.val 26, .int 7669 (some 1)], [some 1, some 1], none⟩,
      ⟨some 28, .total .and, some 1, [.val 27, .int 63 (some 1)], [some 1, some 1], none⟩,
      ⟨some 29, .total .addWrap, some 0, [.val 24, .int 9148 (some 0)], [some 0, some 0], none⟩,
      ⟨some 30, .total .shlWrap, some 0, [.val 29, .int 9 (some 0)], [some 0, some 0], none⟩,
      ⟨some 31, .cast .exact, some 0, [.val 28], [some 1], none⟩,
      ⟨some 32, .arith .shr, some 0, [.int 9039 (some 0), .val 31], [some 0, some 0], some 21⟩,
      ⟨some 33, .total .subWrap, some 0, [.val 30, .val 32], [some 0, some 0], none⟩,
      ⟨some 34, .arith .add, some 1, [.int 4343 (some 1), .val 23], [some 1, some 1], some 22⟩,
      ⟨some 35, .total .and, some 1, [.val 34, .int 7 (some 1)], [some 1, some 1], none⟩], .br ⟨10, [.int 0 (some 1), .val 33]⟩⟩,
    ⟨[(36, 0)], #[
      ⟨some 37, .total .and, some 0, [.val 36, .int 18446744073709542255 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 37))⟩,
    ⟨[(38, 1), (39, 0)], #[
      ⟨some 40, .total .lt, some 2, [.val 38, .val 35], [some 1, some 1], none⟩], .cbr (.val 40) ⟨11, []⟩ ⟨12, [.val 39]⟩⟩,
    ⟨[], #[
      ⟨some 41, .total .shlWrap, some 0, [.val 39, .int 55 (some 0)], [some 0, some 0], none⟩,
      ⟨some 42, .total .and, some 0, [.val 39, .int 865 (some 0)], [some 0, some 0], none⟩,
      ⟨some 43, .total .mulWrap, some 0, [.val 41, .val 42], [some 0, some 0], none⟩,
      ⟨some 44, .total .xor, some 0, [.val 43, .val 39], [some 0, some 0], none⟩,
      ⟨some 45, .total .mulWrap, some 0, [.val 44, .int 7669 (some 0)], [some 0, some 0], none⟩,
      ⟨some 46, .total .addWrap, some 1, [.val 38, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨10, [.val 46, .val 45]⟩⟩,
    ⟨[(47, 0)], #[
      ⟨some 48, .total .addWrap, some 1, [.val 23, .int 1 (some 1)], [some 1, some 1], none⟩], .br ⟨7, [.val 48, .val 47]⟩⟩]⟩

def clean.ops.finish : Fn :=
  ⟨⟨⟨[11], false⟩, "ops.finish", [], [1, 0, 1, 0, 1], (some 0), [], none, none, false, false, false, false, (some 23), true⟩, [], some #[
    ⟨[(0, 1), (1, 0), (2, 1), (3, 0), (4, 1)], #[
      ⟨some 5, .total .shlWrap, some 1, [.val 2, .int 19 (some 1)], [some 1, some 1], none⟩,
      ⟨some 6, .cast .exact, some 0, [.val 5], [some 1], none⟩,
      ⟨some 7, .cast .exact, some 0, [.val 4], [some 1], none⟩,
      ⟨some 8, .cast .exact, some 0, [.val 0], [some 1], none⟩,
      ⟨some 9, .total .addWrap, some 0, [.val 7, .val 8], [some 0, some 0], none⟩,
      ⟨some 10, .total .xor, some 0, [.val 3, .val 1], [some 0, some 0], none⟩,
      ⟨some 11, .total .addWrap, some 0, [.val 9, .val 10], [some 0, some 0], none⟩,
      ⟨some 12, .total .xor, some 0, [.val 6, .val 11], [some 0, some 0], none⟩,
      ⟨some 13, .total .xor, some 0, [.val 12, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .total .subWrap, some 0, [.val 1, .val 13], [some 0, some 0], none⟩,
      ⟨some 15, .total .xor, some 0, [.val 14, .val 13], [some 0, some 0], none⟩], .ret (some (.val 15))⟩]⟩

def clean : Module := ⟨clean.tables, .checked, #[
    some clean.ops.f_12_2,
    some clean.ops.f_29_49,
    some clean.ops.f_1_19,
    some clean.ops.f_15_5,
    some clean.ops.f_21_7,
    some clean.ops.f_52_23,
    some clean.ops.f_35_18,
    some clean.ops.f_20_9,
    some clean.ops.f_39_37,
    some clean.ops.f_2_18,
    some clean.ops.f_66_48,
    some clean.ops.finish]⟩

abbrev clean.at.ops.f_12_2 : FnId := 0
abbrev clean.at.ops.f_29_49 : FnId := 1
abbrev clean.at.ops.f_1_19 : FnId := 2
abbrev clean.at.ops.f_15_5 : FnId := 3
abbrev clean.at.ops.f_21_7 : FnId := 4
abbrev clean.at.ops.f_52_23 : FnId := 5
abbrev clean.at.ops.f_35_18 : FnId := 6
abbrev clean.at.ops.f_20_9 : FnId := 7
abbrev clean.at.ops.f_39_37 : FnId := 8
abbrev clean.at.ops.f_2_18 : FnId := 9
abbrev clean.at.ops.f_66_48 : FnId := 10
abbrev clean.at.ops.finish : FnId := 11

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_f_12_2

def old_f_12_2.code : List Slot :=
  [.word 0x1282ca64#32, .word 0x6b04003f#32, .word 0x54000148#32, .word 0xd281f221#32, .word 0xca010041#32,
    .word 0xb2400042#32, .word 0xca030003#32, .word 0xca030021#32, .word 0x9ac20803#32, .word 0x9b028060#32,
    .word 0xca010000#32, .word 0xd65f03c0#32, .word 0x2a010421#32, .word 0x9b020401#32, .word 0xb2400042#32,
    .word 0x9ac20803#32, .word 0x9b028060#32, .word 0xca010000#32, .word 0xd65f03c0#32]

def old_f_12_2.unit : Fn where
  code := old_f_12_2.code
  sig := ⟨[.x, .w, .x, .x], .x, 0, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w, .x, .x], ⟨4, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .full (.var .x 2)), (3, .full (.var .x 3))], .junk, 0, []⟩⟩]
  callees := []

def old_f_12_2 (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (x3 : BitVec 64) : BitVec 64 :=
  if (0xffffe9ac#32).ult w1 then
    let v6 : BitVec 64 := x2 ||| 1#64
    let v9 : BitVec 64 := (x0 - ((x0 / v6) * v6)) ^^^ ((w1 ||| (w1 <<< 1)).setWidth 64 + (x0 * x2))
    v9
  else
    let v5 : BitVec 64 := x2 ||| 1#64
    let v10 : BitVec 64 := (x0 - ((x0 / v5) * v5)) ^^^ ((x2 ^^^ 0xf91#64) ^^^ (x0 ^^^ x3))
    v10

def old_f_12_2.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_12_2.code fun _ => 0

lift_check old_f_12_2

theorem old_f_12_2.correct (img : Mem) (base : BitVec 64) (hl : old_f_12_2.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (x3 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : gpr s 2 = x2) (h3 : gpr s 3 = x3) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_f_12_2 x0 w1 x2 x3 ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_12_2.meets hl) [.x x0, .w w1, .x x2, .x x3] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1 _ rfl

end old_f_12_2

section old_f_29_49

def old_f_29_49.code : List Slot :=
  [.word 0x2a0103e2#32, .word 0xd280e2e3#32, .word 0xca000042#32, .word 0xd2800025#32, .word 0xca030042#32,
    .word 0xd284b6e6#32, .word 0x910cc444#32, .word 0xb2400084#32, .word 0x9ac40803#32, .word 0x9b048063#32,
    .word 0x8a050063#32, .word 0x910004a5#32, .word 0xca020062#32, .word 0x9b067c42#32, .word 0xf10018bf#32,
    .word 0x54fffee1#32, .word 0x4a020020#32, .word 0xd65f03c0#32]

def old_f_29_49.unit : Fn where
  code := old_f_29_49.code
  sig := ⟨[.x, .w], .w, 0, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
    ⟨6, [.x, .w, .x, .x], ⟨4, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .full (.var .x 2)), (3, .junk), (4, .junk), (5, .full (.var .x 3)), (6, .full (.lit 9655))], .junk, 0, []⟩⟩]
  callees := []

def old_f_29_49.L18 (x0 : BitVec 64) (w1 : BitVec 32) (x2 : BitVec 64) (x5 : BitVec 64) : Option (BitVec 32) :=
  let v5 : BitVec 64 := (x2 + 0x331#64) ||| 1#64
  let v9 : BitVec 64 := x5 + 1#64
  let v11 : BitVec 64 := (((x0 - ((x0 / v5) * v5)) &&& x5) ^^^ x2) * 0x25b7#64
  if v9 != 6#64 then
    old_f_29_49.L18 x0 w1 v11 v9
  else
    some (w1 ^^^ v11.setWidth 32)
partial_fixpoint

def old_f_29_49 (x0 : BitVec 64) (w1 : BitVec 32) : Option (BitVec 32) :=
  old_f_29_49.L18 x0 w1 ((w1.setWidth 64 ^^^ x0) ^^^ 0x717#64) (1#64)

def old_f_29_49.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_29_49.code fun _ => 0

lift_check old_f_29_49

theorem old_f_29_49.correct (img : Mem) (base : BitVec 64) (hl : old_f_29_49.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∀ r, old_f_29_49 x0 w1 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_29_49 x0 w1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_29_49.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_f_29_49

section old_f_1_19

def old_f_1_19.code : List Slot :=
  [.word 0x32000067#32, .word 0x528076c8#32, .word 0x913e3424#32, .word 0x2a0303e5#32, .word 0x8a411084#32,
    .word 0xca0200a5#32, .word 0x1ac70906#32, .word 0xca0000a5#32, .word 0xd281b00a#32, .word 0xd2842469#32,
    .word 0x1b07a0c6#32, .word 0x92822667#32, .word 0x9b067c84#32, .word 0xca010081#32, .word 0xca0a0021#32,
    .word 0xca050021#32, .word 0x9b097c21#32, .word 0xeb07003f#32, .word 0x54000248#32, .word 0xd28791a4#32,
    .word 0x52826141#32, .word 0xf2a99024#32, .word 0xb010061#32, .word 0xf2d67f24#32, .word 0x5297dc45#32,
    .word 0xf2ea3604#32, .word 0xd297dc43#32, .word 0x72a02965#32, .word 0xf2a02963#32, .word 0x9bc47c00#32,
    .word 0x4a050021#32, .word 0xca030042#32, .word 0xcb020021#32, .word 0xd1000421#32, .word 0xca402820#32,
    .word 0xd65f03c0#32, .word 0xd2800a80#32, .word 0xca000020#32, .word 0xd65f03c0#32]

def old_f_1_19.unit : Fn where
  code := old_f_1_19.code
  sig := ⟨[.x, .x, .x, .w], .x, 0, [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .x, .w], ⟨4, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .x 2)), (3, .low (.var .w 3))], .junk, 0, []⟩⟩]
  callees := []

def old_f_1_19 (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) : BitVec 64 :=
  let v4 : BitVec 32 := w3 ||| 1#32
  let v11 : BitVec 64 := ((x1 + 0xf8d#64) &&& (x1 >>> 4)) * (0x3b6#32 - ((0x3b6#32 / v4) * v4)).setWidth 64
  let v14 : BitVec 64 := ((v11 ^^^ x1) ^^^ 0xd80#64) ^^^ ((w3.setWidth 64 ^^^ x2) ^^^ x0)
  let v15 : BitVec 64 := v14 * 0x2123#64
  if (0xffffffffffffeecc#64).ult v15 then
    v15 ^^^ 0x54#64
  else
    let v20 : BitVec 64 := ((w3 + 0x130a#32) ^^^ 0x14bbee2#32).setWidth 64 - (x2 ^^^ 0x14bbee2#64)
    (v20 - 1#64) ^^^ (umulh x0 (0x51b0b3f94c813c8d#64) >>> 10)

def old_f_1_19.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_1_19.code fun _ => 0

lift_check old_f_1_19

theorem old_f_1_19.correct (img : Mem) (base : BitVec 64) (hl : old_f_1_19.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (w3 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : gpr s 2 = x2) (h3 : (gpr s 3).setWidth 32 = w3) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_f_1_19 x0 x1 x2 w3 ∧ Post 0 [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_1_19.meets hl) [.x x0, .x x1, .x x2, .w w3] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1 _ rfl

end old_f_1_19

section old_f_15_5

def old_f_15_5.code : List Slot :=
  [.word 0xd2876be5#32, .word 0x52800082#32, .word 0xf2ac1145#32, .word 0xd281e561#32, .word 0xf2cdde65#32,
    .word 0xd2820506#32, .word 0xf2ee6845#32, .word 0xd282ef44#32, .word 0xd281ae23#32, .word 0xca060021#32,
    .word 0x71000442#32, .word 0x9b057c21#32, .word 0xca040021#32, .word 0x9b037c21#32, .word 0x54ffff61#32,
    .word 0x8a200020#32, .word 0xd65f03c0#32]

def old_f_15_5.unit : Fn where
  code := old_f_15_5.code
  sig := ⟨[.x], .x, 0, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩,
    ⟨9, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .full (.var .w 2)), (3, .full (.lit 3441)), (4, .full (.lit 6010)), (5, .full (.lit 8305322654400396127)), (6, .full (.lit 4136))], .junk, 0, []⟩⟩]
  callees := []

def old_f_15_5.L24 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) : Option (BitVec 64) :=
  let v7 : BitVec 64 := (((x1 ^^^ 0x1028#64) * 0x73426ef3608a3b5f#64) ^^^ 0x177a#64) * 0xd71#64
  if w2 != 1#32 then
    old_f_15_5.L24 x0 v7 (w2 - 1#32)
  else
    some (v7 &&& (~~~x0))
partial_fixpoint

def old_f_15_5 (x0 : BitVec 64) : Option (BitVec 64) :=
  old_f_15_5.L24 x0 (0xf2b#64) (4#32)

def old_f_15_5.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_15_5.code fun _ => 0

lift_check old_f_15_5

theorem old_f_15_5.correct (img : Mem) (base : BitVec 64) (hl : old_f_15_5.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    (∀ r, old_f_15_5 x0 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_15_5 x0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_15_5.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_f_15_5

section old_f_21_7

def old_f_21_7.code : List Slot :=
  [.word 0xf1040c1f#32, .word 0x54000328#32, .word 0xd29d9a44#32, .word 0xd28254c2#32, .word 0xf2a944a4#32,
    .word 0xd2847521#32, .word 0xf2db0b04#32, .word 0x52821523#32, .word 0xf2f792a4#32, .word 0xd2821525#32,
    .word 0x9b029002#32, .word 0xd2828824#32, .word 0xf2a605c4#32, .word 0x8a010040#32, .word 0xf2c5f364#32,
    .word 0xf2ea7024#32, .word 0x9ba37c00#32, .word 0x8a020000#32, .word 0x9ba37c00#32, .word 0x8a020000#32,
    .word 0x9ba37c00#32, .word 0x8a020000#32, .word 0x9b057c00#32, .word 0xca040000#32, .word 0x521d0000#32,
    .word 0xd65f03c0#32, .word 0x5286fc00#32, .word 0x72a605c0#32, .word 0xd65f03c0#32]

def old_f_21_7.unit : Fn where
  code := old_f_21_7.code
  sig := ⟨[.x], .w, 0, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_f_21_7 (x0 : BitVec 64) : BitVec 32 :=
  if (0x103#64).ult x0 then
    0x302e37e0#32
  else
    let v1 : BitVec 64 := 0xbc95d8584a25ecd2#64 - (x0 * 0x12a6#64)
    let v4 : BitVec 64 := (((v1 &&& 0x23a9#64).setWidth 32).setWidth 64 * 0x10a9#64) &&& v1
    let v7 : BitVec 64 := ((((v4.setWidth 32).setWidth 64 * 0x10a9#64) &&& v1).setWidth 32).setWidth 64 * 0x10a9#64
    let v11 : BitVec 32 := (((v7 &&& v1) * 0x10a9#64) ^^^ 0x53812f9b302e1441#64).setWidth 32 ^^^ 8#32
    v11

def old_f_21_7.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_21_7.code fun _ => 0

lift_check old_f_21_7

theorem old_f_21_7.correct (img : Mem) (base : BitVec 64) (hl : old_f_21_7.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_21_7 x0 ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_21_7.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

end old_f_21_7

section old_f_52_23

def old_f_52_23.code : List Slot :=
  [.word 0x2a0103e2#32, .word 0x2a2103e3#32, .word 0xca000042#32, .word 0xd2827024#32, .word 0xca040042#32,
    .word 0x6b01007f#32, .word 0x540001c9#32, .word 0x72000840#32, .word 0xd28012e4#32, .word 0xf2a5bd44#32,
    .word 0x51000403#32, .word 0x8b040046#32, .word 0xd284a605#32, .word 0xd2834b60#32, .word 0x9ba41863#32,
    .word 0x9a821062#32, .word 0xca050042#32, .word 0x9b007c40#32, .word 0x4a000020#32, .word 0xd65f03c0#32,
    .word 0xd37ff840#32, .word 0xd2827c23#32, .word 0x9113c400#32, .word 0xca020000#32, .word 0x9b037c00#32,
    .word 0x4a000020#32, .word 0xd65f03c0#32]

def old_f_52_23.unit : Fn where
  code := old_f_52_23.code
  sig := ⟨[.x, .w], .w, 0, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_f_52_23 (x0 : BitVec 64) (w1 : BitVec 32) : BitVec 32 :=
  let v4 : BitVec 64 := (w1.setWidth 64 ^^^ x0) ^^^ 0x1381#64
  if (~~~w1).ule w1 then
    let v9 : BitVec 32 := w1 ^^^ ((((v4 <<< 1) + 0x4f1#64) ^^^ v4) * 0x13e1#64).setWidth 32
    v9
  else
    let v5 : BitVec 32 := v4.setWidth 32 &&& 7#32
    let v8 : BitVec 64 := (v4 + 0x2dea0097#64) + ((v5 - 1#32).setWidth 64 * 0x2dea0097#64)
    let v9 : BitVec 64 := if v5 != 0#32 then v8 else v4
    w1 ^^^ ((v9 ^^^ 0x2530#64) * 0x1a5b#64).setWidth 32

def old_f_52_23.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_52_23.code fun _ => 0

lift_check old_f_52_23

theorem old_f_52_23.correct (img : Mem) (base : BitVec 64) (hl : old_f_52_23.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_f_52_23 x0 w1 ∧ Post 0 [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_52_23.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_f_52_23

section old_f_35_18

def old_f_35_18.code : List Slot :=
  [.word 0xd2898e69#32, .word 0xd294f068#32, .word 0x4a010002#32, .word 0x528329a7#32, .word 0xf2a24089#32,
    .word 0x4b0000e7#32, .word 0xf2b5c4c8#32, .word 0x5282d183#32, .word 0xf2d586a9#32, .word 0xf2ce1f88#32,
    .word 0x910134e7#32, .word 0x4a030042#32, .word 0x2a01000a#32, .word 0x52800005#32, .word 0x9284368b#32,
    .word 0xf2fb9889#32, .word 0xf2f0c828#32, .word 0x8b090043#32, .word 0xd378dc44#32, .word 0x4a020146#32,
    .word 0xb2400084#32, .word 0x8a037103#32, .word 0x110004a5#32, .word 0x6b0000df#32, .word 0x54000141#32,
    .word 0xeb0b005f#32, .word 0x7a459020#32, .word 0x54000160#32, .word 0x9ac40846#32, .word 0x9b0488c4#32,
    .word 0xca040063#32, .word 0xca030042#32, .word 0x710010bf#32, .word 0x54fffe01#32, .word 0xd282b040#32,
    .word 0x9b007c40#32, .word 0xca020000#32, .word 0xd65f03c0#32, .word 0x8b070042#32, .word 0x17fffff9#32]

def old_f_35_18.unit : Fn where
  code := old_f_35_18.code
  sig := ⟨[.w, .w], .x, 0, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
    ⟨17, [.w, .w, .x, .w, .x, .w], ⟨6, [(0, .low (.var .w 0)), (1, .low (.var .w 1)), (2, .full (.var .x 2)), (3, .junk), (4, .junk), (5, .full (.var .w 3)), (6, .junk), (7, .full (.var .x 4)), (8, .full (.lit 9674137705124374403)), (9, .full (.lit 15908029127714950259)), (10, .full (.var .w 5)), (11, .full (.lit 18446744073709542987))], .junk, 0, []⟩⟩]
  callees := []

def old_f_35_18.L44 (w0 : BitVec 32) (w1 : BitVec 32) (x2 : BitVec 64) (w5 : BitVec 32) (x7 : BitVec 64) (w10 : BitVec 32) : Option (BitVec 64) :=
  let v9 : BitVec 64 := (x2 <<< 8) ||| 1#64
  let v10 : BitVec 64 := 0x864170fcae26a783#64 &&& ((x2 + 0xdcc4ac3512044c73#64) <<< 28)
  let v11 : BitVec 32 := w5 + 1#32
  if (w10 ^^^ x2.setWidth 32) != w0 then
    some ((x2 * 0x1582#64) ^^^ x2)
  else
    if (x2.ule (0xffffffffffffde4b#64)) && (w1 == v11) then
      let v12 : BitVec 64 := x2 + x7
      if v11 != 4#32 then
        old_f_35_18.L44 w0 w1 v12 v11 x7 w10
      else
        some ((v12 * 0x1582#64) ^^^ v12)
    else
      let v15 : BitVec 64 := x2 ^^^ (v10 ^^^ (x2 - ((x2 / v9) * v9)))
      if v11 != 4#32 then
        old_f_35_18.L44 w0 w1 v15 v11 x7 w10
      else
        some ((v15 * 0x1582#64) ^^^ v15)
partial_fixpoint

def old_f_35_18 (w0 : BitVec 32) (w1 : BitVec 32) : Option (BitVec 64) :=
  old_f_35_18.L44 w0 w1 (((w0 ^^^ w1) ^^^ 0x168c#32).setWidth 64) (0#32) ((0x194d#32 - w0).setWidth 64 + 0x4d#64) (w0 ||| w1)

def old_f_35_18.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_35_18.code fun _ => 0

lift_check old_f_35_18

theorem old_f_35_18.correct (img : Mem) (base : BitVec 64) (hl : old_f_35_18.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∀ r, old_f_35_18 w0 w1 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_35_18 w0 w1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_35_18.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_f_35_18

section old_f_2_19

def old_f_2_19.code : List Slot :=
  [.word 0xd2800000#32, .word 0xd65f03c0#32]

def old_f_2_19.unit : Fn where
  code := old_f_2_19.code
  sig := ⟨[.x, .w], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w], ⟨2, [(0, .full (.var .x 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_f_2_19 (x0 : BitVec 64) (w1 : BitVec 32) : BitVec 64 :=
  0#64

def old_f_2_19.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_2_19.code fun _ => 0

lift_check old_f_2_19

theorem old_f_2_19.correct (img : Mem) (base : BitVec 64) (hl : old_f_2_19.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_f_2_19 x0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_2_19.meets hl) [.x x0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_f_2_19

section old_f_20_9

def old_f_20_9.code : List Slot :=
  [.word 0xa9b47bfd#32, .word 0x910003fd#32, .word 0xa90153f3#32, .word 0x72000854#32, .word 0xa9025bf5#32,
    .word 0x2a0203f6#32, .word 0xaa0003f5#32, .word 0xa90363f7#32, .word 0xaa0103f7#32, .word 0x54000160#32,
    .word 0x52961938#32, .word 0x52800013#32, .word 0x72ad2f78#32, .word 0x4b140318#32, .word 0x2a1803e1#32,
    .word 0xaa1503e0#32, .word 0x11000673#32, .call 0, .word 0x6b13029f#32, .word 0x54ffff61#32,
    .word 0xd282d5a1#32, .word 0x8b0102a0#32, .word 0xca010000#32, .word 0x11002694#32, .word 0x910103e2#32,
    .word 0xa9047fff#32, .word 0x8b000c04#32, .word 0xd37d0e94#32, .word 0xd283d5e5#32, .word 0xd37be883#32,
    .word 0xd282b941#32, .word 0xcb040063#32, .word 0xcb150021#32, .word 0xf8346845#32, .word 0x927d72c2#32,
    .word 0x8b030803#32, .word 0xd28281a4#32, .word 0xca010063#32, .word 0xf94023e0#32, .word 0x9b040863#32,
    .word 0xca0002e0#32, .word 0xca030000#32, .word 0xa94153f3#32, .word 0x4a564c00#32, .word 0xa9425bf5#32,
    .word 0xa94363f7#32, .word 0xa8cc7bfd#32, .word 0xd65f03c0#32]

def old_f_20_9.unit : Fn where
  code := old_f_20_9.code
  sig := ⟨[.x, .x, .w], .w, 192, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 64
  size := 128
  heads := [
    ⟨0, [.x, .x, .w], ⟨3, [(0, .full (.var .x 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2))], .junk, 192, []⟩⟩,
    ⟨14, [.w, .w, .x, .w, .x, .w], ⟨6, [(0, .junk), (1, .junk), (2, .junk), (19, .full (.var .w 0)), (20, .full (.var .w 1)), (21, .full (.var .x 2)), (22, .full (.var .w 3)), (23, .full (.var .x 4)), (24, .full (.var .w 5)), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩,
    ⟨20, [.w, .x, .w, .x], ⟨4, [(0, .junk), (1, .junk), (2, .junk), (19, .junk), (20, .full (.var .w 0)), (21, .full (.var .x 1)), (22, .full (.var .w 2)), (23, .full (.var .x 3)), (24, .junk), (29, .junk), (30, .junk)] ++ scratchD, .junk, 0, [⟨56, .x, .init 24⟩, ⟨48, .x, .init 23⟩, ⟨40, .x, .init 22⟩, ⟨32, .x, .init 21⟩, ⟨24, .x, .init 20⟩, ⟨16, .x, .init 19⟩, ⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
  callees := [⟨old_f_2_19.unit.sig, true⟩]

def old_f_20_9.L50 (w20 : BitVec 32) (x21 : BitVec 64) (w22 : BitVec 32) (x23 : BitVec 64) (m : Mem) : Option (BitVec 32) :=
  let v5 : BitVec 64 := (x21 + 0x16ad#64) ^^^ 0x16ad#64
  st64 128 m (0#64) (0#64) >>= fun (m : Mem) =>
  st64 128 m (8#64) (0#64) >>= fun (m : Mem) =>
  let v7 : BitVec 64 := v5 + (v5 <<< 3)
  st64 128 m (((w20 + 9#32).setWidth 64 &&& 0xf#64) <<< 3) (0x1eaf#64) >>= fun (m : Mem) =>
  ld64 m (0#64) >>= fun (v15 : BitVec 64) =>
  let v16 : BitVec 64 := (w22.setWidth 64 &&& 0xfffffff8#64) + (((v5 + (((v7 <<< 5) - v7) <<< 2)) ^^^ (0x15ca#64 - x21)) * 0x140d#64)
  some (((x23 ^^^ v15) ^^^ v16).setWidth 32 ^^^ (w22 >>> 19))

def old_f_20_9.L38 (w19 : BitVec 32) (w20 : BitVec 32) (x21 : BitVec 64) (w22 : BitVec 32) (x23 : BitVec 64) (w24 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  let v6 : BitVec 32 := w19 + 1#32
  if w20 != v6 then
    old_f_20_9.L38 v6 w20 x21 w22 x23 w24 m
  else
    old_f_20_9.L50 w20 x21 w22 x23 m
partial_fixpoint

def old_f_20_9.start (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (m : Mem) : Option (BitVec 32) :=
  let v3 : BitVec 32 := w2 &&& 7#32
  if v3 == 0#32 then
    old_f_20_9.L50 v3 x0 w2 x1 m
  else
    old_f_20_9.L38 (0#32) v3 x0 w2 x1 (0x697bb0c9#32 - v3) m

def old_f_20_9 (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) : Option (BitVec 32) :=
  old_f_20_9.start x0 x1 w2 noMem

def old_f_20_9.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base old_f_20_9.code (fun k => [c0].getD k 0) ∧
    old_f_2_19.Loaded img c0

lift_check old_f_20_9 old_f_2_19

theorem old_f_20_9.correct (img : Mem) (base : BitVec 64) (hl : old_f_20_9.Loaded img base) (s : State)
    (hp : Pre img base 192 s) (x0 : BitVec 64) (x1 : BitVec 64) (w2 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : gpr s 1 = x1) (h2 : (gpr s 2).setWidth 32 = w2) :
    ∀ r, old_f_20_9 x0 x1 w2 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 192 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_20_9.meets hl) [.x x0, .x x1, .w w2] hp rfl ⟨h0, h1, h2, trivial⟩).1

end old_f_20_9

section old_f_39_37

def old_f_39_37.code : List Slot :=
  [.word 0x2a0203e6#32, .word 0x529ce585#32, .word 0x4a030004#32, .word 0xca0100c7#32, .word 0x72bf0dc5#32,
    .word 0x4a050005#32, .word 0xca070084#32, .word 0x6b0300bf#32, .word 0x54000380#32, .word 0x92845065#32,
    .word 0xeb05003f#32, .word 0x1a838042#32, .word 0x6b00005f#32, .word 0x540002a2#32, .word 0xd2908162#32,
    .word 0xd2838465#32, .word 0xf2ae4782#32, .word 0xf2b95805#32, .word 0xf2d480c2#32, .word 0xf2c090c5#32,
    .word 0xf2eda802#32, .word 0xca020084#32, .word 0xf2e45b65#32, .word 0xd281d3a2#32, .word 0x9b029484#32,
    .word 0xca010084#32, .word 0x8b2040c0#32, .word 0x8b040002#32, .word 0x530d3063#32, .word 0xca020063#32,
    .word 0xd2400463#32, .word 0xcb030021#32, .word 0xca030020#32, .word 0xd65f03c0#32, .word 0xd356fc24#32,
    .word 0x17fffff6#32, .word 0xd29081a3#32, .word 0xf2ae4783#32, .word 0xf2d480c3#32, .word 0xf2eda803#32,
    .word 0xca030083#32, .word 0xd2400463#32, .word 0xcb030021#32, .word 0xca030020#32, .word 0xd65f03c0#32]

def old_f_39_37.unit : Fn where
  code := old_f_39_37.code
  sig := ⟨[.w, .x, .w, .w], .x, 0, [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x, .w, .w], ⟨4, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .low (.var .w 2)), (3, .low (.var .w 3))], .junk, 0, []⟩⟩,
    ⟨25, [.w, .x, .w, .x, .w], ⟨5, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .junk), (3, .low (.var .w 2)), (4, .full (.var .x 3)), (5, .junk), (6, .full (.var .w 4)), (7, .junk)], .junk, 0, []⟩⟩]
  callees := []

def old_f_39_37.L64 (w0 : BitVec 32) (x1 : BitVec 64) (w3 : BitVec 32) (x4 : BitVec 64) (w6 : BitVec 32) : BitVec 64 :=
  let v9 : BitVec 64 := (w3 <<< 19).setWidth 64 ^^^ ((w6.setWidth 64 + w0.setWidth 64) + (x4 ^^^ x1))
  let v10 : BitVec 64 := v9 ^^^ 3#64
  (x1 - v10) ^^^ v10

def old_f_39_37 (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) : BitVec 64 :=
  let v7 : BitVec 64 := (w0 ^^^ w3).setWidth 64 ^^^ (w2.setWidth 64 ^^^ x1)
  if (w0 ^^^ 0xf86ee72c#32) == w3 then
    let v9 : BitVec 64 := (v7 ^^^ 0x6d40a406723c840d#64) ^^^ 3#64
    (x1 - v9) ^^^ v9
  else
    let v8 : BitVec 32 := if (0xffffffffffffdd7c#64).ult x1 then w2 else w3
    if w0.ule v8 then
      old_f_39_37.L64 w0 x1 w3 (x1 >>> 22) w2
    else
      let v10 : BitVec 64 := 0x22db0486cac01c23#64 - ((v7 ^^^ 0x6d40a406723c840b#64) * 0xe9d#64)
      old_f_39_37.L64 w0 x1 w3 v10 w2

def old_f_39_37.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_39_37.code fun _ => 0

lift_check old_f_39_37

theorem old_f_39_37.correct (img : Mem) (base : BitVec 64) (hl : old_f_39_37.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (x1 : BitVec 64) (w2 : BitVec 32) (w3 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : gpr s 1 = x1) (h2 : (gpr s 2).setWidth 32 = w2) (h3 : (gpr s 3).setWidth 32 = w3) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_f_39_37 w0 x1 w2 w3 ∧ Post 0 [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_39_37.meets hl) [.w w0, .x x1, .w w2, .w w3] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1 _ rfl

end old_f_39_37

section old_f_2_18

def old_f_2_18.code : List Slot :=
  [.word 0x12827cc2#32, .word 0xb020003#32, .word 0x52824d21#32, .word 0x72000863#32, .word 0x4a010002#32,
    .word 0x54000120#32, .word 0x52800001#32, .word 0xd2800144#32, .word 0x11000421#32, .word 0xca040042#32,
    .word 0x6b01007f#32, .word 0x54ffffa1#32, .word 0x4a020000#32, .word 0xd65f03c0#32, .word 0x2a0103e0#32,
    .word 0xd65f03c0#32]

def old_f_2_18.unit : Fn where
  code := old_f_2_18.code
  sig := ⟨[.w], .w, 0, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩,
    ⟨8, [.w, .w, .x, .w], ⟨4, [(0, .low (.var .w 0)), (1, .full (.var .w 1)), (2, .full (.var .x 2)), (3, .full (.var .w 3)), (4, .full (.lit 10))], .junk, 0, []⟩⟩]
  callees := []

def old_f_2_18.L20 (w0 : BitVec 32) (w1 : BitVec 32) (x2 : BitVec 64) (w3 : BitVec 32) : Option (BitVec 32) :=
  let v4 : BitVec 32 := w1 + 1#32
  let v5 : BitVec 64 := x2 ^^^ 0xa#64
  if w3 != v4 then
    old_f_2_18.L20 w0 v4 v5 w3
  else
    some (w0 ^^^ v5.setWidth 32)
partial_fixpoint

def old_f_2_18 (w0 : BitVec 32) : Option (BitVec 32) :=
  let v2 : BitVec 32 := (w0 + 0xffffec19#32) &&& 7#32
  if v2 == 0#32 then
    some (0x1269#32)
  else
    old_f_2_18.L20 w0 (0#32) ((w0 ^^^ 0x1269#32).setWidth 64) v2

def old_f_2_18.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_2_18.code fun _ => 0

lift_check old_f_2_18

theorem old_f_2_18.correct (img : Mem) (base : BitVec 64) (hl : old_f_2_18.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∀ r, old_f_2_18 w0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_2_18 w0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_2_18.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_f_2_18

section old_f_66_48

def old_f_66_48.code : List Slot :=
  [.word 0x52811541#32, .word 0x4a010001#32, .word 0xaa2103e1#32, .word 0xd284d762#32, .word 0x5281c864#32,
    .word 0x4b000084#32, .word 0x4a000884#32, .word 0x9b027c21#32, .word 0x72000884#32, .word 0x540004e0#32,
    .word 0x52800003#32, .word 0xd2837326#32, .word 0x52848cc5#32, .word 0xeb01743f#32, .word 0x4a0100a2#32,
    .word 0x9a868042#32, .word 0x11000463#32, .word 0x8b020021#32, .word 0x6b03009f#32, .word 0x54ffff41#32,
    .word 0x6a040000#32, .word 0x54000360#32, .word 0x52821ee7#32, .word 0xb070008#32, .word 0xd284778b#32,
    .word 0x5283beaa#32, .word 0xd28469e9#32, .word 0xd2806c26#32, .word 0xd283bea5#32, .word 0x8b0b0020#32,
    .word 0xb0a0021#32, .word 0x720008e4#32, .word 0xd377d800#32, .word 0x9ac12521#32, .word 0xcb010001#32,
    .word 0x54000140#32, .word 0x52800002#32, .word 0xd3492020#32, .word 0x8a060023#32, .word 0x11000442#32,
    .word 0x9b037c00#32, .word 0xca010001#32, .word 0x9b057c21#32, .word 0x6b02009f#32, .word 0x54ffff21#32,
    .word 0x110004e7#32, .word 0x6b0800ff#32, .word 0x54fffdc1#32, .word 0x92849200#32, .word 0x8a000020#32,
    .word 0xd65f03c0#32]

def old_f_66_48.unit : Fn where
  code := old_f_66_48.code
  sig := ⟨[.w], .x, 0, [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩,
    ⟨13, [.w, .x, .w, .w], ⟨4, [(0, .low (.var .w 0)), (1, .full (.var .x 1)), (2, .junk), (3, .full (.var .w 2)), (4, .full (.var .w 3)), (5, .full (.lit 9318)), (6, .full (.lit 7065))], .junk, 0, []⟩⟩,
    ⟨29, [.x, .w, .w], ⟨3, [(0, .junk), (1, .full (.var .x 0)), (2, .junk), (3, .junk), (4, .junk), (5, .full (.lit 7669)), (6, .full (.lit 865)), (7, .full (.var .w 1)), (8, .full (.var .w 2)), (9, .full (.lit 9039)), (10, .full (.lit 7669)), (11, .full (.lit 9148))], .junk, 0, []⟩⟩,
    ⟨37, [.x, .w, .w, .w, .w], ⟨5, [(0, .junk), (1, .full (.var .x 0)), (2, .full (.var .w 1)), (3, .junk), (4, .full (.var .w 2)), (5, .full (.lit 7669)), (6, .full (.lit 865)), (7, .full (.var .w 3)), (8, .full (.var .w 4)), (9, .full (.lit 9039)), (10, .full (.lit 7669)), (11, .full (.lit 9148))], .junk, 0, []⟩⟩]
  callees := []

mutual

def old_f_66_48.L74 (x1 : BitVec 64) (w7 : BitVec 32) (w8 : BitVec 32) : Option (BitVec 64) :=
  let v5 : BitVec 32 := w7 &&& 7#32
  let v7 : BitVec 64 := 0x234f#64 >>> (((x1.setWidth 32 + 0x1df5#32).setWidth 64).toNat % 64)
  let v8 : BitVec 64 := ((x1 + 0x23bc#64) <<< 9) - v7
  if v5 == 0#32 then
    let v9 : BitVec 32 := w7 + 1#32
    if v9 != w8 then
      old_f_66_48.L74 v8 v9 w8
    else
      some (v8 &&& 0xffffffffffffdb6f#64)
  else
    old_f_66_48.L94 v8 (0#32) v5 w7 w8
partial_fixpoint

def old_f_66_48.L94 (x1 : BitVec 64) (w2 : BitVec 32) (w4 : BitVec 32) (w7 : BitVec 32) (w8 : BitVec 32) : Option (BitVec 64) :=
  let v7 : BitVec 32 := w2 + 1#32
  let v10 : BitVec 64 := (((x1 <<< 55) * (x1 &&& 0x361#64)) ^^^ x1) * 0x1df5#64
  if w4 != v7 then
    old_f_66_48.L94 v10 v7 w4 w7 w8
  else
    let v11 : BitVec 32 := w7 + 1#32
    if v11 != w8 then
      old_f_66_48.L74 v10 v11 w8
    else
      some (v10 &&& 0xffffffffffffdb6f#64)
partial_fixpoint

end

def old_f_66_48.L34 (w0 : BitVec 32) (x1 : BitVec 64) (w3 : BitVec 32) (w4 : BitVec 32) : Option (BitVec 64) :=
  let v5 : BitVec 64 := if (x1 <<< 29).ult x1 then (0x2466#32 ^^^ x1.setWidth 32).setWidth 64 else 0x1b99#64
  let v6 : BitVec 32 := w3 + 1#32
  let v7 : BitVec 64 := x1 + v5
  if w4 != v6 then
    old_f_66_48.L34 w0 v7 v6 w4
  else
    let v8 : BitVec 32 := w0 &&& w4
    if v8 == 0#32 then
      some (v7 &&& 0xffffffffffffdb6f#64)
    else
      old_f_66_48.L74 v7 (0x10f7#32) (v8 + 0x10f7#32)
partial_fixpoint

def old_f_66_48 (w0 : BitVec 32) : Option (BitVec 64) :=
  let v5 : BitVec 64 := (~~~((w0 ^^^ 0x8aa#32).setWidth 64)) * 0x26bb#64
  let v6 : BitVec 32 := ((0xe43#32 - w0) ^^^ (w0 <<< 2)) &&& 7#32
  if v6 == 0#32 then
    some (v5 &&& 0xffffffffffffdb6f#64)
  else
    old_f_66_48.L34 w0 v5 (0#32) v6

def old_f_66_48.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_66_48.code fun _ => 0

lift_check old_f_66_48

theorem old_f_66_48.correct (img : Mem) (base : BitVec 64) (hl : old_f_66_48.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∀ r, old_f_66_48 w0 = some r → ∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_f_66_48 w0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_f_66_48.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_f_66_48
