import A64Stave.RefineCmd
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def own.types : Types where
  keys := #[
    .int false .w32,
    .bool,
    .int false .w64,
    .int true .w32,
    .int true .w64]
  shapes := #[
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨8, 8, []⟩]

def own.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := own.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.digit_sum",
    site "src/ops.stv" 5 27 "ops.digit_sum",
    site "src/ops.stv" 6 21 "ops.digit_sum",
    site "src/ops.stv" 11 19 "ops.collatz",
    site "src/ops.stv" 18 19 "ops.collatz",
    site "src/ops.stv" 29 19 "ops.pair",
    site "src/ops.stv" 30 13 "ops.pair",
    site "src/ops.stv" 30 31 "ops.pair",
    site "src/ops.stv" 30 39 "ops.pair",
    site "src/ops.stv" 33 19 "ops.gap",
    site "src/ops.stv" 40 19 "ops.scale",
    site "src/ops.stv" 41 20 "ops.scale",
    site "src/ops.stv" 44 19 "ops.quot",
    site "src/ops.stv" 51 14 "ops.quot",
    site "src/ops.stv" 54 19 "ops.left",
    site "src/ops.stv" 61 14 "ops.left",
    site "src/ops.stv" 64 19 "ops.line",
    site "src/ops.stv" 71 14 "ops.line",
    site "src/ops.stv" 71 18 "ops.line",
    site "src/ops.stv" 74 19 "ops.gcd",
    site "src/ops.stv" 78 22 "ops.gcd",
    site "src/ops.stv" 85 19 "ops.size",
    site "src/ops.stv" 90 16 "ops.size",
    site "src/ops.stv" 25 8 "ops.mix",
    site "src/ops.stv" 26 19 "ops.mix"]
  statics := #[]
  main := none
  init := none
  cell := none

def own.ops.digit_sum : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.digit_sum", [], [0], (some 0), [], (some "digit_sum"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0)], #[], .br ⟨1, [.val 0, .int 0 (some 0)]⟩⟩,
    ⟨[(1, 0), (2, 0)], #[
      ⟨some 3, .total .ne, some 1, [.val 1, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 3) ⟨2, []⟩ ⟨3, [.val 2]⟩⟩,
    ⟨[], #[
      ⟨some 4, .arith .rem, some 0, [.val 1, .int 10 (some 0)], [some 0, some 0], some 1⟩,
      ⟨some 5, .total .addWrap, some 0, [.val 2, .val 4], [some 0, some 0], none⟩,
      ⟨some 6, .arith .div, some 0, [.val 1, .int 10 (some 0)], [some 0, some 0], some 2⟩], .br ⟨1, [.val 6, .val 5]⟩⟩,
    ⟨[(7, 0)], #[], .ret (some (.val 7))⟩]⟩

def own.ops.collatz : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.collatz", [], [2], (some 0), [], (some "collatz"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 2)], #[], .br ⟨1, [.val 0, .int 0 (some 0)]⟩⟩,
    ⟨[(1, 2), (2, 0)], #[
      ⟨some 3, .total .ne, some 1, [.val 1, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 3) ⟨2, []⟩ ⟨3, [.val 2]⟩⟩,
    ⟨[], #[
      ⟨some 4, .total .and, some 2, [.val 1, .int 1 (some 2)], [some 2, some 2], none⟩,
      ⟨some 5, .total .eq, some 1, [.val 4, .int 1 (some 2)], [some 2, some 2], none⟩], .cbr (.val 5) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[(6, 0)], #[], .ret (some (.val 6))⟩,
    ⟨[], #[
      ⟨some 7, .total .mulWrap, some 2, [.int 3 (some 2), .val 1], [some 2, some 2], none⟩,
      ⟨some 8, .total .addWrap, some 2, [.val 7, .int 1 (some 2)], [some 2, some 2], none⟩], .br ⟨6, [.val 8]⟩⟩,
    ⟨[], #[
      ⟨some 9, .arith .div, some 2, [.val 1, .int 2 (some 2)], [some 2, some 2], some 4⟩], .br ⟨6, [.val 9]⟩⟩,
    ⟨[(10, 2)], #[
      ⟨some 11, .total .addWrap, some 0, [.val 2, .int 1 (some 0)], [some 0, some 0], none⟩], .br ⟨1, [.val 10, .val 11]⟩⟩]⟩

def own.ops.pair : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.pair", [], [0, 0], (some 2), [], (some "pair"), none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .call 10, some 0, [.val 0, .val 1], [some 0, some 0], some 6⟩,
      ⟨some 3, .cast .exact, some 2, [.val 2], [some 0], none⟩,
      ⟨some 4, .arith .shl, some 2, [.val 3, .int 32 (some 2)], [some 2, some 2], some 7⟩,
      ⟨some 5, .call 10, some 0, [.val 1, .val 0], [some 0, some 0], some 8⟩,
      ⟨some 6, .cast .exact, some 2, [.val 5], [some 0], none⟩,
      ⟨some 7, .total .or, some 2, [.val 4, .val 6], [some 2, some 2], none⟩], .ret (some (.val 7))⟩]⟩

def own.ops.gap : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.gap", [], [3, 3], (some 0), [], (some "gap"), none, false, false, false, false, (some 9), true⟩, [], some #[
    ⟨[(0, 3), (1, 3)], #[
      ⟨some 2, .total .gt, some 1, [.val 0, .val 1], [some 3, some 3], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .total .subWrap, some 3, [.val 0, .val 1], [some 3, some 3], none⟩,
      ⟨some 4, .cast .wrap, some 0, [.val 3], [some 3], none⟩], .ret (some (.val 4))⟩,
    ⟨[], #[
      ⟨some 5, .total .subWrap, some 3, [.val 1, .val 0], [some 3, some 3], none⟩,
      ⟨some 6, .cast .wrap, some 0, [.val 5], [some 3], none⟩], .ret (some (.val 6))⟩]⟩

def own.ops.scale : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.scale", [], [2], (some 2), [], (some "scale"), none, false, false, false, false, (some 10), true⟩, [], some #[
    ⟨[(0, 2)], #[
      ⟨some 1, .total .mulWrap, some 2, [.val 0, .int 45 (some 2)], [some 2, some 2], none⟩,
      ⟨some 2, .arith .div, some 2, [.val 1, .int 7 (some 2)], [some 2, some 2], some 11⟩], .ret (some (.val 2))⟩]⟩

def own.ops.quot : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.quot", [], [3, 3], (some 3), [], (some "quot"), none, false, false, false, false, (some 12), true⟩, [], some #[
    ⟨[(0, 3), (1, 3)], #[
      ⟨some 2, .total .eq, some 1, [.val 1, .int 0 (some 3)], [some 3, some 3], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 3)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 1, [.val 1, .int (-1) (some 3)], [some 3, some 3], none⟩], .cbr (.val 3) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 4, .total .subWrap, some 3, [.int 0 (some 3), .val 0], [some 3, some 3], none⟩], .ret (some (.val 4))⟩,
    ⟨[], #[
      ⟨some 5, .arith .div, some 3, [.val 0, .val 1], [some 3, some 3], some 13⟩], .ret (some (.val 5))⟩]⟩

def own.ops.left : Fn :=
  ⟨⟨⟨[6], false⟩, "ops.left", [], [3, 3], (some 3), [], (some "left"), none, false, false, false, false, (some 14), true⟩, [], some #[
    ⟨[(0, 3), (1, 3)], #[
      ⟨some 2, .total .eq, some 1, [.val 1, .int 0 (some 3)], [some 3, some 3], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 3)))⟩,
    ⟨[], #[
      ⟨some 3, .total .eq, some 1, [.val 1, .int (-1) (some 3)], [some 3, some 3], none⟩], .cbr (.val 3) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 3)))⟩,
    ⟨[], #[
      ⟨some 4, .arith .rem, some 3, [.val 0, .val 1], [some 3, some 3], some 15⟩], .ret (some (.val 4))⟩]⟩

def own.ops.line : Fn :=
  ⟨⟨⟨[7], false⟩, "ops.line", [], [4], (some 4), [], (some "line"), none, false, false, false, false, (some 16), true⟩, [], some #[
    ⟨[(0, 4)], #[
      ⟨some 1, .total .lt, some 1, [.val 0, .int (-1000) (some 4)], [some 4, some 4], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 4)))⟩,
    ⟨[], #[
      ⟨some 2, .total .gt, some 1, [.val 0, .int 1000 (some 4)], [some 4, some 4], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 4)))⟩,
    ⟨[], #[
      ⟨some 3, .arith .mul, some 4, [.val 0, .int 3 (some 4)], [some 4, some 4], some 17⟩,
      ⟨some 4, .arith .sub, some 4, [.val 3, .int 7 (some 4)], [some 4, some 4], some 18⟩], .ret (some (.val 4))⟩]⟩

def own.ops.gcd : Fn :=
  ⟨⟨⟨[8], false⟩, "ops.gcd", [], [0, 0], (some 0), [], (some "gcd"), none, false, false, false, false, (some 19), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[], .br ⟨1, [.val 0, .val 1]⟩⟩,
    ⟨[(2, 0), (3, 0)], #[
      ⟨some 4, .total .ne, some 1, [.val 3, .int 0 (some 0)], [some 0, some 0], none⟩], .cbr (.val 4) ⟨2, []⟩ ⟨3, [.val 2]⟩⟩,
    ⟨[], #[
      ⟨some 5, .arith .rem, some 0, [.val 2, .val 3], [some 0, some 0], some 20⟩], .br ⟨1, [.val 3, .val 5]⟩⟩,
    ⟨[(6, 0)], #[], .ret (some (.val 6))⟩]⟩

def own.ops.size : Fn :=
  ⟨⟨⟨[9], false⟩, "ops.size", [], [3], (some 3), [], (some "size"), none, false, false, false, false, (some 21), true⟩, [], some #[
    ⟨[(0, 3)], #[
      ⟨some 1, .total .eq, some 1, [.val 0, .int (-2147483648) (some 3)], [some 3, some 3], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 2147483647 (some 3)))⟩,
    ⟨[], #[
      ⟨some 2, .total .lt, some 1, [.val 0, .int 0 (some 3)], [some 3, some 3], none⟩], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .arith .neg, some 3, [.val 0], [some 3], some 22⟩], .ret (some (.val 3))⟩,
    ⟨[], #[], .ret (some (.val 0))⟩]⟩

def own.ops.mix : Fn :=
  ⟨⟨⟨[10], false⟩, "ops.mix", [], [0, 0], (some 0), [], none, none, false, false, false, false, (some 23), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .arith .div, some 0, [.val 1, .int 128 (some 0)], [some 0, some 0], some 24⟩,
      ⟨some 3, .total .xor, some 0, [.val 0, .val 2], [some 0, some 0], none⟩,
      ⟨some 4, .total .mulWrap, some 0, [.val 3, .int 2654435761 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 4))⟩]⟩

def own : Module := ⟨own.tables, .checked, #[
    some own.ops.digit_sum,
    some own.ops.collatz,
    some own.ops.pair,
    some own.ops.gap,
    some own.ops.scale,
    some own.ops.quot,
    some own.ops.left,
    some own.ops.line,
    some own.ops.gcd,
    some own.ops.size,
    some own.ops.mix]⟩

abbrev own.at.ops.digit_sum : FnId := 0
abbrev own.at.ops.collatz : FnId := 1
abbrev own.at.ops.pair : FnId := 2
abbrev own.at.ops.gap : FnId := 3
abbrev own.at.ops.scale : FnId := 4
abbrev own.at.ops.quot : FnId := 5
abbrev own.at.ops.left : FnId := 6
abbrev own.at.ops.line : FnId := 7
abbrev own.at.ops.gcd : FnId := 8
abbrev own.at.ops.size : FnId := 9
abbrev own.at.ops.mix : FnId := 10

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_digit_sum

def old_digit_sum.code : List Slot :=
  [.word 0x2a0003e2#32, .word 0x52800000#32, .word 0x340001e2#32, .word 0x529999a5#32, .word 0x72b99985#32,
    .word 0xd503201f#32, .word 0xd503201f#32, .word 0xd503201f#32, .word 0x9ba57c41#32, .word 0x2a0203e4#32,
    .word 0xd363fc21#32, .word 0xb010823#32, .word 0x4b030443#32, .word 0x2a0103e2#32, .word 0xb030000#32,
    .word 0x7100249f#32, .word 0x54ffff08#32, .word 0xd65f03c0#32]

def old_digit_sum.unit : Fn where
  code := old_digit_sum.code
  sig := ⟨[.w], .w, 0, [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩,
    ⟨8, [.w, .w], ⟨2, [(0, .full (.var .w 0)), (1, .junk), (2, .full (.var .w 1)), (3, .junk), (4, .junk), (5, .full (.lit 3435973837))], .junk, 0, []⟩⟩]
  callees := []

def old_digit_sum.L20 (w0 : BitVec 32) (w2 : BitVec 32) : Option (BitVec 32) :=
  let v3 : BitVec 64 := (w2.setWidth 64 * 0xcccccccd#64) >>> 35
  let v7 : BitVec 32 := w0 + (w2 - ((v3.setWidth 32 + (v3.setWidth 32 <<< 2)) <<< 1))
  if (9#32).ult w2 then
    old_digit_sum.L20 v7 (v3.setWidth 32)
  else
    some v7
partial_fixpoint

def old_digit_sum (w0 : BitVec 32) : Option (BitVec 32) :=
  if w0 == 0#32 then
    some (0#32)
  else
    old_digit_sum.L20 (0#32) w0

def old_digit_sum.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_digit_sum.code fun _ => 0

lift_check old_digit_sum

theorem old_digit_sum.correct (img : Mem) (base : BitVec 64) (hl : old_digit_sum.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∀ r, old_digit_sum w0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_digit_sum w0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_digit_sum.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_digit_sum

section old_collatz

def old_collatz.code : List Slot :=
  [.word 0xaa0003e1#32, .word 0x52800000#32, .word 0xf100043f#32, .word 0x54000160#32, .word 0xd503201f#32,
    .word 0xd503201f#32, .word 0x8b010422#32, .word 0x36000061#32, .word 0x91000441#32, .word 0x11000400#32,
    .word 0xd341fc21#32, .word 0x11000400#32, .word 0xf100043f#32, .word 0x54ffff21#32, .word 0xd65f03c0#32]

def old_collatz.unit : Fn where
  code := old_collatz.code
  sig := ⟨[.x], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩,
    ⟨6, [.w, .x], ⟨2, [(0, .full (.var .w 0)), (1, .full (.var .x 1)), (2, .junk)], .junk, 0, []⟩⟩]
  callees := []

def old_collatz.L18 (w0 : BitVec 32) (x1 : BitVec 64) : Option (BitVec 32) :=
  if !((x1.setWidth 32).getLsbD 0) then
    let v3 : BitVec 64 := x1 >>> 1
    let v4 : BitVec 32 := w0 + 1#32
    if v3 != 1#64 then
      old_collatz.L18 v4 v3
    else
      some v4
  else
    let v5 : BitVec 64 := ((x1 + (x1 <<< 1)) + 1#64) >>> 1
    let v6 : BitVec 32 := (w0 + 1#32) + 1#32
    if v5 != 1#64 then
      old_collatz.L18 v6 v5
    else
      some v6
partial_fixpoint

def old_collatz (x0 : BitVec 64) : Option (BitVec 32) :=
  if x0 == 1#64 then
    some (0#32)
  else
    old_collatz.L18 (0#32) x0

def old_collatz.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_collatz.code fun _ => 0

lift_check old_collatz

theorem old_collatz.correct (img : Mem) (base : BitVec 64) (hl : old_collatz.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    (∀ r, old_collatz x0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_collatz x0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_collatz.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_collatz

section old_mix

def old_mix.code : List Slot :=
  [.word 0x4a411c00#32, .word 0x528f3622#32, .word 0x72b3c6e2#32, .word 0x1b027c00#32, .word 0xd65f03c0#32]

def old_mix.unit : Fn where
  code := old_mix.code
  sig := ⟨[.w, .w], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_mix (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  (w0 ^^^ (w1 >>> 7)) * 0x9e3779b1#32

def old_mix.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_mix.code fun _ => 0

lift_check old_mix

theorem old_mix.correct (img : Mem) (base : BitVec 64) (hl : old_mix.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_mix w0 w1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_mix.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_mix

section old_pair

def old_pair.code : List Slot :=
  [.word 0xa9bf7bfd#32, .word 0x2a0003e3#32, .word 0x2a0103e4#32, .word 0x910003fd#32, .call 0,
    .word 0x2a0303e1#32, .word 0x2a0003e3#32, .word 0x2a0403e0#32, .call 0, .word 0x2a0003e0#32,
    .word 0xaa038000#32, .word 0xa8c17bfd#32, .word 0xd65f03c0#32]

def old_pair.unit : Fn where
  code := old_pair.code
  sig := ⟨[.w, .w], .x, 16, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 16, []⟩⟩]
  callees := [⟨old_mix.unit.sig, true⟩]

def old_pair (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 64 :=
  let v2 : BitVec 32 := old_mix w0 w1
  let v3 : BitVec 32 := old_mix w1 w0
  v3.setWidth 64 ||| (v2.setWidth 64 <<< 32)

def old_pair.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base old_pair.code (fun k => [c0].getD k 0) ∧
    old_mix.Loaded img c0

lift_check old_pair old_mix

theorem old_pair.correct (img : Mem) (base : BitVec 64) (hl : old_pair.Loaded img base) (s : State)
    (hp : Pre img base 16 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_pair w0 w1 ∧ Post 16 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_pair.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_pair

section old_gap

def old_gap.code : List Slot :=
  [.word 0x6b010002#32, .word 0x4b000020#32, .word 0x1a82d000#32, .word 0xd65f03c0#32]

def old_gap.unit : Fn where
  code := old_gap.code
  sig := ⟨[.w, .w], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_gap (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  let v4 : BitVec 32 := if w0.sle w1 then w1 - w0 else w0 - w1
  v4

def old_gap.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_gap.code fun _ => 0

lift_check old_gap

theorem old_gap.correct (img : Mem) (base : BitVec 64) (hl : old_gap.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_gap w0 w1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_gap.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_gap

section old_scale

def old_scale.code : List Slot :=
  [.word 0x8b000401#32, .word 0xd2849262#32, .word 0xf2b24922#32, .word 0xd37cec20#32, .word 0xf2c92482#32,
    .word 0xcb010000#32, .word 0xf2e49242#32, .word 0x9bc27c01#32, .word 0xcb010000#32, .word 0x8b400420#32,
    .word 0xd342fc00#32, .word 0xd65f03c0#32]

def old_scale.unit : Fn where
  code := old_scale.code
  sig := ⟨[.x], .x, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_scale (x0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := x0 + (x0 <<< 1)
  let v3 : BitVec 64 := (v1 <<< 4) - v1
  let v4 : BitVec 64 := umulh v3 (0x2492492492492493#64)
  (v4 + ((v3 - v4) >>> 1)) >>> 2

def old_scale.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_scale.code fun _ => 0

lift_check old_scale

theorem old_scale.correct (img : Mem) (base : BitVec 64) (hl : old_scale.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_scale x0 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_scale.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

end old_scale

section old_quot

def old_quot.code : List Slot :=
  [.word 0x340000a1#32, .word 0x3100043f#32, .word 0x540000a0#32, .word 0x1ac10c00#32, .word 0xd65f03c0#32,
    .word 0x52800000#32, .word 0xd65f03c0#32, .word 0x4b0003e0#32, .word 0xd65f03c0#32]

def old_quot.unit : Fn where
  code := old_quot.code
  sig := ⟨[.w, .w], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_quot (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  if w1 == 0#32 then
    0#32
  else
    if (w1 + 1#32) == 0#32 then
      0#32 - w0
    else
      sdiv w0 w1

def old_quot.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_quot.code fun _ => 0

lift_check old_quot

theorem old_quot.correct (img : Mem) (base : BitVec 64) (hl : old_quot.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_quot w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_quot.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_quot

section old_left

def old_left.code : List Slot :=
  [.word 0x11000422#32, .word 0x7100045f#32, .word 0x54000089#32, .word 0x1ac10c02#32, .word 0x1b018040#32,
    .word 0xd65f03c0#32, .word 0x52800000#32, .word 0xd65f03c0#32]

def old_left.unit : Fn where
  code := old_left.code
  sig := ⟨[.w, .w], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_left (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  if (w1 + 1#32).ule (1#32) then
    0#32
  else
    w0 - (sdiv w0 w1 * w1)

def old_left.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_left.code fun _ => 0

lift_check old_left

theorem old_left.correct (img : Mem) (base : BitVec 64) (hl : old_left.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_left w0 w1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_left.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

end old_left

section old_line

def old_line.code : List Slot :=
  [.word 0x910fa001#32, .word 0x8b000400#32, .word 0xf11f443f#32, .word 0xd1001c00#32, .word 0x9a9f3000#32,
    .word 0xd65f03c0#32]

def old_line.unit : Fn where
  code := old_line.code
  sig := ⟨[.x], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_line (x0 : BitVec 64) : BitVec 64 :=
  let v4 : BitVec 64 := if (x0 + 0x3e8#64).ult (0x7d1#64) then (x0 + (x0 <<< 1)) - 7#64 else 0#64
  v4

def old_line.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_line.code fun _ => 0

lift_check old_line

theorem old_line.correct (img : Mem) (base : BitVec 64) (hl : old_line.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_line x0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_line.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

end old_line

section old_gcd

def old_gcd.code : List Slot :=
  [.word 0x2a0003e2#32, .word 0x340000c1#32, .word 0x1ac10843#32, .word 0x2a0103e0#32, .word 0x1b018861#32,
    .word 0x2a0003e2#32, .word 0x35ffff81#32, .word 0xd65f03c0#32]

def old_gcd.unit : Fn where
  code := old_gcd.code
  sig := ⟨[.w, .w], .w, 0, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
    ⟨2, [.w, .w], ⟨2, [(0, .junk), (1, .low (.var .w 0)), (2, .full (.var .w 1)), (3, .junk)], .junk, 0, []⟩⟩]
  callees := []

def old_gcd.L8 (w1 : BitVec 32) (w2 : BitVec 32) : Option (BitVec 32) :=
  let v3 : BitVec 32 := w2 - ((w2 / w1) * w1)
  if v3 != 0#32 then
    old_gcd.L8 v3 w1
  else
    some w1
partial_fixpoint

def old_gcd (w0 : BitVec 32) (w1 : BitVec 32) : Option (BitVec 32) :=
  if w1 == 0#32 then
    some w0
  else
    old_gcd.L8 w1 w0

def old_gcd.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_gcd.code fun _ => 0

lift_check old_gcd

theorem old_gcd.correct (img : Mem) (base : BitVec 64) (hl : old_gcd.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∀ r, old_gcd w0 w1 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_gcd w0 w1 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_gcd.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

end old_gcd

section old_size

def old_size.code : List Slot :=
  [.word 0x52b00001#32, .word 0x6b01001f#32, .word 0x54000080#32, .word 0x7100001f#32, .word 0x5a80a400#32,
    .word 0xd65f03c0#32, .word 0x12b00000#32, .word 0xd65f03c0#32]

def old_size.unit : Fn where
  code := old_size.code
  sig := ⟨[.w], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def old_size (w0 : BitVec 32) : BitVec 32 :=
  if w0 == 0x80000000#32 then
    0x7fffffff#32
  else
    let v1 : BitVec 32 := if (0#32).sle w0 then w0 else 0#32 - w0
    v1

def old_size.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_size.code fun _ => 0

lift_check old_size

theorem old_size.correct (img : Mem) (base : BitVec 64) (hl : old_size.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_size w0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_size.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

end old_size
