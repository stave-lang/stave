import IrCode.Text
set_option autoImplicit false

namespace StdNumPkg

open Ir Ir.Code

def stdNum.types : Types where
  keys := #[
    .str,
    .ref false 0,
    .int false .w64,
    .adt 0 [.ty 2],
    .int false .w8,
    .slice 4 none,
    .ref false 5,
    .int false .size,
    .bool,
    .ref false 4,
    .ref true 1,
    .ref false 1,
    .ptr false 1,
    .ptr false 6]
  shapes := #[
    none,
    none,
    none,
    some (.enum [[], [2]]),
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
    ⟨0, 0, []⟩,
    ⟨16, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨16, 8, [[], [8]]⟩,
    ⟨1, 1, []⟩,
    ⟨0, 0, []⟩,
    ⟨16, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩]

def stdNum.tables : Tables where
  target := "x86_64-linux-v2"
  release := true
  types := stdNum.types
  decls := [
    (0, true, "std.core.Option")]
  strs := #[]
  sites := #[
    site "std/num.stv" 41 8 "std.num.parse_u64",
    site "std/num.stv" 42 27 "std.num.parse_u64",
    site "std/num.stv" 42 12 "std.num.parse_u64",
    site "std/mem.stv" 125 8 "std.mem.str_bytes",
    site "std/mem.stv" 126 18 "std.mem.str_bytes",
    site "std/num.stv" 47 4 "std.num.digits_u64",
    site "std/bytes.stv" 12 8 "std.bytes.of_str"]
  statics := #[]
  main := none
  init := none
  cell := none

def stdNum.std.num.parse_u64 : Fn :=
  ⟨⟨⟨[0], false⟩, "std.num.parse_u64", [], [1], (some 3), [], none, none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 1, some 6, [.val 0], [some 1], some 1⟩,
      ⟨some 2, .call 2, some 3, [.val 1, .int 0 (some 7)], [some 6, some 7], some 2⟩], .ret (some (.val 2))⟩]⟩

def stdNum.std.mem.str_bytes : Fn :=
  ⟨⟨⟨[1], false⟩, "std.mem.str_bytes", [], [1], (some 6), [], none, none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .call 3, some 6, [.val 0], [some 1], some 4⟩], .ret (some (.val 1))⟩]⟩

def stdNum.std.num.digits_u64 : Fn :=
  ⟨⟨⟨[2], false⟩, "std.num.digits_u64", [], [6, 7], (some 3), [], none, none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 6), (1, 7)], #[
      ⟨some 2, .sliceLen, some 7, [.val 0], [some 6], none⟩,
      ⟨some 3, .total .ge, some 8, [.val 1, .val 2], [some 7, some 7], none⟩], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 4, .enumMake 0, some 3, [], [], none⟩], .ret (some (.val 4))⟩,
    ⟨[], #[
      ⟨some 5, .sliceLen, some 7, [.val 0], [some 6], none⟩], .br ⟨3, [.val 1, .int 0 (some 2)]⟩⟩,
    ⟨[(6, 7), (7, 2)], #[
      ⟨some 8, .total .lt, some 8, [.val 6, .val 5], [some 7, some 7], none⟩], .cbr (.val 8) ⟨4, []⟩ ⟨5, [.val 7]⟩⟩,
    ⟨[], #[
      ⟨some 9, .sliceLen, some 7, [.val 0], [some 6], none⟩,
      ⟨some 10, .addrElem, some 9, [.val 0, .val 6], [some 6, some 7], none⟩,
      ⟨some 11, .load, some 4, [.val 10], [some 9], none⟩,
      ⟨some 12, .total .subWrap, some 4, [.val 11, .int 48 (some 4)], [some 4, some 4], none⟩,
      ⟨some 13, .cast .exact, some 2, [.val 12], [some 4], none⟩,
      ⟨some 14, .total .gt, some 8, [.val 13, .int 9 (some 2)], [some 2, some 2], none⟩], .cbr (.val 14) ⟨6, []⟩ ⟨7, []⟩⟩,
    ⟨[(15, 2)], #[
      ⟨some 16, .enumMake 1, some 3, [.val 15], [some 2], none⟩], .ret (some (.val 16))⟩,
    ⟨[], #[
      ⟨some 17, .enumMake 0, some 3, [], [], none⟩], .ret (some (.val 17))⟩,
    ⟨[], #[
      ⟨some 18, .total .gt, some 8, [.val 7, .int 1844674407370955161 (some 2)], [some 2, some 2], none⟩], .cbr (.val 18) ⟨11, [.int 1 (some 8)]⟩ ⟨10, []⟩⟩,
    ⟨[], #[
      ⟨some 19, .enumMake 0, some 3, [], [], none⟩], .ret (some (.val 19))⟩,
    ⟨[], #[
      ⟨some 20, .total .mulWrap, some 2, [.val 7, .int 10 (some 2)], [some 2, some 2], none⟩,
      ⟨some 21, .total .addWrap, some 2, [.val 20, .val 13], [some 2, some 2], none⟩,
      ⟨some 22, .total .addWrap, some 7, [.val 6, .int 1 (some 7)], [some 7, some 7], none⟩], .br ⟨3, [.val 22, .val 21]⟩⟩,
    ⟨[], #[
      ⟨some 23, .total .eq, some 8, [.val 7, .int 1844674407370955161 (some 2)], [some 2, some 2], none⟩], .cbr (.val 23) ⟨12, []⟩ ⟨13, [.int 0 (some 8)]⟩⟩,
    ⟨[(24, 8)], #[], .cbr (.val 24) ⟨8, []⟩ ⟨9, []⟩⟩,
    ⟨[], #[
      ⟨some 25, .total .gt, some 8, [.val 13, .int 5 (some 2)], [some 2, some 2], none⟩], .br ⟨13, [.val 25]⟩⟩,
    ⟨[(26, 8)], #[], .br ⟨11, [.val 26]⟩⟩]⟩

def stdNum.std.bytes.of_str : Fn :=
  ⟨⟨⟨[3], false⟩, "std.bytes.of_str", [], [1], (some 6), [], none, none, false, false, false, false, (some 6), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .slot, some 10, [], [], none⟩,
      ⟨none, .store, none, [.val 1, .val 0], [some 10, some 1], none⟩,
      ⟨some 2, .cast .exact, some 11, [.val 1], [some 10], none⟩,
      ⟨some 3, .cast .exact, some 12, [.val 2], [some 11], none⟩,
      ⟨some 4, .cast .exact, some 13, [.val 3], [some 12], none⟩,
      ⟨some 5, .load, some 6, [.val 4], [some 13], none⟩], .ret (some (.val 5))⟩]⟩

def stdNum : Module := ⟨stdNum.tables, .checked, #[
    some stdNum.std.num.parse_u64,
    some stdNum.std.mem.str_bytes,
    some stdNum.std.num.digits_u64,
    some stdNum.std.bytes.of_str]⟩

abbrev stdNum.at.std.num.parse_u64 : FnId := 0
abbrev stdNum.at.std.mem.str_bytes : FnId := 1
abbrev stdNum.at.std.num.digits_u64 : FnId := 2
abbrev stdNum.at.std.bytes.of_str : FnId := 3

end StdNumPkg
