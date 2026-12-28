import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def floatl.types : Types where
  keys := #[
    .int false .w64,
    .float .f64,
    .vec 0 2,
    .vec 1 2,
    .int false .size,
    .int false .w32,
    .bool,
    .int true .w32]
  shapes := #[
    none,
    none,
    none,
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨16, 16, []⟩,
    ⟨16, 16, []⟩,
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨4, 4, []⟩]

def floatl.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := floatl.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 52 19 "ops.b_mix",
    site "src/ops.stv" 65 19 "ops.b_negabs",
    site "src/ops.stv" 82 19 "ops.f_spill",
    site "src/ops.stv" 180 19 "ops.l_sum",
    site "src/ops.stv" 281 19 "ops.l_until",
    site "src/ops.stv" 340 19 "ops.g_callee",
    site "src/ops.stv" 346 19 "ops.g_bits",
    site "src/ops.stv" 352 19 "ops.g_call",
    site "src/ops.stv" 354 19 "ops.g_call",
    site "src/ops.stv" 359 19 "ops.g_ok",
    site "src/ops.stv" 361 19 "ops.g_ok"]
  statics := #[]
  main := none
  init := none
  cell := none

def floatl.ops.b_mix : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.b_mix", [], [0, 1], (some 1), [], (some "b_mix"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0), (1, 1)], #[
      ⟨some 2, .total .xor, some 0, [.val 0, .int 255 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .lane .vecSplat, some 2, [.val 2], [some 0], none⟩,
      ⟨some 4, .lane .vecBitcast, some 3, [.val 3], [some 2], none⟩,
      ⟨some 5, .lane .vecExtract, some 1, [.val 4, .int 0 (some 4)], [some 3, some 4], none⟩,
      ⟨some 6, .arith .add, some 1, [.val 1, .val 5], [some 1, some 1], none⟩], .ret (some (.val 6))⟩]⟩

def floatl.ops.b_negabs : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.b_negabs", [], [1], (some 0), [], (some "b_negabs"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .flt .abs, some 1, [.val 0], [some 1], none⟩,
      ⟨some 2, .arith .neg, some 1, [.val 1], [some 1], none⟩,
      ⟨some 3, .lane .vecSplat, some 3, [.val 2], [some 1], none⟩,
      ⟨some 4, .lane .vecBitcast, some 2, [.val 3], [some 3], none⟩,
      ⟨some 5, .lane .vecExtract, some 0, [.val 4, .int 0 (some 4)], [some 2, some 4], none⟩], .ret (some (.val 5))⟩]⟩

def floatl.ops.f_spill : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.f_spill", [], [1, 1], (some 1), [], (some "f_spill"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .arith .add, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 3, .arith .mul, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 4, .arith .sub, some 1, [.val 3, .val 2], [some 1, some 1], none⟩], .ret (some (.val 4))⟩]⟩

def floatl.ops.l_sum : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.l_sum", [], [5, 1], (some 1), [], (some "l_sum"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 5), (1, 1)], #[
      ⟨some 2, .total .and, some 5, [.val 0, .int 63 (some 5)], [some 5, some 5], none⟩,
      ⟨some 3, .total .eq, some 6, [.val 2, .int 0 (some 5)], [some 5, some 5], none⟩], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.float .f64 0))⟩,
    ⟨[], #[], .br ⟨3, [.val 2, .float .f64 0, .val 1]⟩⟩,
    ⟨[(4, 5), (5, 1), (6, 1)], #[], .br ⟨4, [.val 4, .val 5, .val 6]⟩⟩,
    ⟨[(7, 5), (8, 1), (9, 1)], #[
      ⟨some 10, .arith .add, some 1, [.val 8, .val 9], [some 1, some 1], none⟩,
      ⟨some 11, .arith .mul, some 1, [.val 9, .val 10], [some 1, some 1], none⟩,
      ⟨some 12, .total .subWrap, some 5, [.val 7, .int 1 (some 5)], [some 5, some 5], none⟩,
      ⟨some 13, .total .ne, some 6, [.val 7, .int 1 (some 5)], [some 5, some 5], none⟩], .cbr (.val 13) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .br ⟨4, [.val 12, .val 10, .val 11]⟩⟩,
    ⟨[], #[], .ret (some (.val 10))⟩]⟩

def floatl.ops.l_until : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.l_until", [], [1], (some 5), [], (some "l_until"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 1)], #[], .br ⟨1, [.int 0 (some 5), .val 0]⟩⟩,
    ⟨[(1, 5), (2, 1)], #[
      ⟨some 3, .total .addWrap, some 5, [.val 1, .int 1 (some 5)], [some 5, some 5], none⟩,
      ⟨some 4, .total .eq, some 6, [.val 3, .int 40 (some 5)], [some 5, some 5], none⟩], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], #[], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 5, .arith .mul, some 1, [.val 2, .float .f64 4602678819172646912], [some 1, some 1], none⟩,
      ⟨some 6, .total .lt, some 6, [.val 5, .float .f64 4607182418800017408], [some 1, some 1], none⟩,
      ⟨some 7, .total .eq, some 6, [.val 5, .float .f64 4607182418800017408], [some 1, some 1], none⟩,
      ⟨some 8, .total .gt, some 6, [.val 5, .float .f64 4607182418800017408], [some 1, some 1], none⟩,
      ⟨some 9, .select, some 5, [.val 8, .int 2 (some 5), .int 3 (some 5)], [some 6, some 5, some 5], none⟩,
      ⟨some 10, .select, some 5, [.val 7, .int 1 (some 5), .val 9], [some 6, some 5, some 5], none⟩,
      ⟨some 11, .select, some 5, [.val 6, .int 0 (some 5), .val 10], [some 6, some 5, some 5], none⟩,
      ⟨some 12, .total .ne, some 6, [.val 11, .int 0 (some 5)], [some 5, some 5], none⟩,
      ⟨some 13, .total .eq, some 6, [.val 11, .int 1 (some 5)], [some 5, some 5], none⟩,
      ⟨some 14, .total .eq, some 6, [.val 11, .int 2 (some 5)], [some 5, some 5], none⟩,
      ⟨some 15, .total .or, some 6, [.val 13, .val 14], [some 6, some 6], none⟩,
      ⟨some 16, .total .and, some 6, [.val 12, .val 15], [some 6, some 6], none⟩], .cbr (.val 16) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], #[], .br ⟨1, [.val 3, .val 5]⟩⟩,
    ⟨[], #[], .ret (some (.val 3))⟩]⟩

def floatl.ops.g_callee : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.g_callee", [], [1, 5, 1], (some 1), [], (some "g_callee"), none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 1), (1, 5), (2, 1)], #[
      ⟨some 3, .cast .wrap, some 7, [.val 1], [some 5], none⟩,
      ⟨some 4, .cast .exact, some 1, [.val 3], [some 7], none⟩,
      ⟨some 5, .flt .fma, some 1, [.val 0, .val 2, .val 4], [some 1, some 1, some 1], none⟩], .ret (some (.val 5))⟩]⟩

def floatl.ops.g_bits : Fn :=
  ⟨⟨⟨[6], false⟩, "ops.g_bits", [], [1, 1], (some 0), [], (some "g_bits"), none, false, false, false, false, (some 6), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .lt, some 6, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 3, .total .eq, some 6, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 4, .total .gt, some 6, [.val 0, .float .f64 0], [some 1, some 1], none⟩,
      ⟨some 5, .select, some 5, [.val 4, .int 2 (some 5), .int 3 (some 5)], [some 6, some 5, some 5], none⟩,
      ⟨some 6, .select, some 5, [.val 3, .int 1 (some 5), .val 5], [some 6, some 5, some 5], none⟩,
      ⟨some 7, .select, some 5, [.val 2, .int 0 (some 5), .val 6], [some 6, some 5, some 5], none⟩,
      ⟨some 8, .total .ne, some 6, [.val 7, .int 0 (some 5)], [some 5, some 5], none⟩,
      ⟨some 9, .total .ne, some 6, [.val 7, .int 1 (some 5)], [some 5, some 5], none⟩,
      ⟨some 10, .total .eq, some 6, [.val 7, .int 2 (some 5)], [some 5, some 5], none⟩,
      ⟨some 11, .total .and, some 6, [.val 9, .val 10], [some 6, some 6], none⟩,
      ⟨some 12, .total .and, some 6, [.val 8, .val 11], [some 6, some 6], none⟩,
      ⟨some 13, .select, some 1, [.val 12, .val 1, .float .f64 1], [some 6, some 1, some 1], none⟩,
      ⟨some 14, .lane .vecSplat, some 3, [.val 13], [some 1], none⟩,
      ⟨some 15, .lane .vecBitcast, some 2, [.val 14], [some 3], none⟩,
      ⟨some 16, .lane .vecExtract, some 0, [.val 15, .int 0 (some 4)], [some 2, some 4], none⟩], .ret (some (.val 16))⟩]⟩

def floatl.ops.g_call : Fn :=
  ⟨⟨⟨[7], false⟩, "ops.g_call", [], [1, 1, 5], (some 1), [], (some "g_call"), none, false, false, false, false, (some 7), true⟩, [], some #[
    ⟨[(0, 1), (1, 1), (2, 5)], #[
      ⟨some 3, .total .addWrap, some 5, [.val 2, .int 5 (some 5)], [some 5, some 5], none⟩,
      ⟨some 4, .call 5, some 1, [.val 0, .val 3, .val 1], [some 1, some 5, some 1], some 8⟩,
      ⟨some 5, .arith .div, some 1, [.val 4, .val 0], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]⟩

def floatl.ops.g_ok : Fn :=
  ⟨⟨⟨[8], false⟩, "ops.g_ok", [], [1, 1], (some 0), [], (some "g_ok"), none, false, false, false, false, (some 9), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .arith .add, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 3, .call 6, some 0, [.val 2, .val 0], [some 1, some 1], some 10⟩], .ret (some (.val 3))⟩]⟩

def floatl : Module := ⟨floatl.tables, .checked, #[
    some floatl.ops.b_mix,
    some floatl.ops.b_negabs,
    some floatl.ops.f_spill,
    some floatl.ops.l_sum,
    some floatl.ops.l_until,
    some floatl.ops.g_callee,
    some floatl.ops.g_bits,
    some floatl.ops.g_call,
    some floatl.ops.g_ok]⟩

abbrev floatl.at.ops.b_mix : FnId := 0
abbrev floatl.at.ops.b_negabs : FnId := 1
abbrev floatl.at.ops.f_spill : FnId := 2
abbrev floatl.at.ops.l_sum : FnId := 3
abbrev floatl.at.ops.l_until : FnId := 4
abbrev floatl.at.ops.g_callee : FnId := 5
abbrev floatl.at.ops.g_bits : FnId := 6
abbrev floatl.at.ops.g_call : FnId := 7
abbrev floatl.at.ops.g_ok : FnId := 8

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_b_mix

def old_b_mix.code : List Slot :=
  [.word 0xd2401c00#32, .word 0x9e670001#32, .word 0x1e612800#32, .word 0xd65f03c0#32]

def old_b_mix.unit : Fn where
  code := old_b_mix.code
  sig := ⟨[.x, .x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [0, 64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (64, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_b_mix (x0 : BitVec 64) (d0 : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 64 := fadd64 d0 (x0 ^^^ 0xff#64)
  v3

def old_b_mix.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_b_mix.code fun _ => 0

lift_check old_b_mix

theorem old_b_mix.correct (img : Mem) (base : BitVec 64) (hl : old_b_mix.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_b_mix x0 d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_b_mix.meets hl) [.x x0, .x d0] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_b_mix Ir.Code.floatl.at.ops.b_mix

theorem old_b_mix.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_b_mix.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_b_mix x0 d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.b_mix [A64Stave.U x0, A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_b_mix x0 d0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_b_mix.same W hf hl) [.x x0, .x d0] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_b_mix.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_b_mix.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (d0 : BitVec 64) (h0 : gpr s 0 = x0) (h1 : low64 s 0 = d0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.b_mix [A64Stave.U x0, A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_b_mix.joined W hf hl hp x0 d0 h0 h1⟩

#print axioms old_b_mix.joined
#print axioms old_b_mix.bytes_ir

end old_b_mix

section old_b_negabs

def old_b_negabs.code : List Slot :=
  [.word 0x1e60c000#32, .word 0x1e614000#32, .word 0x9e660000#32, .word 0xd65f03c0#32]

def old_b_negabs.unit : Fn where
  code := old_b_negabs.code
  sig := ⟨[.x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_b_negabs (d0 : BitVec 64) : BitVec 64 :=
  (d0 &&& 0x7fffffffffffffff#64) ^^^ 0x8000000000000000#64

def old_b_negabs.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_b_negabs.code fun _ => 0

lift_check old_b_negabs

theorem old_b_negabs.correct (img : Mem) (base : BitVec 64) (hl : old_b_negabs.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_b_negabs d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_b_negabs.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_b_negabs Ir.Code.floatl.at.ops.b_negabs

theorem old_b_negabs.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_b_negabs.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_b_negabs d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.b_negabs [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U (old_b_negabs d0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_b_negabs.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_b_negabs.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_b_negabs.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.b_negabs [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_b_negabs.joined W hf hl hp d0 h0⟩

#print axioms old_b_negabs.joined
#print axioms old_b_negabs.bytes_ir

end old_b_negabs

section old_f_spill

def old_f_spill.code : List Slot :=
  [.word 0xd10083ff#32, .word 0x1e612802#32, .word 0xfd0007e2#32, .word 0x1e610800#32, .word 0xfd4007e1#32,
    .word 0x1e613800#32, .word 0x910083ff#32, .word 0xd65f03c0#32]

def old_f_spill.unit : Fn where
  code := old_f_spill.code
  sig := ⟨[.x, .x], .x, 32, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 32, []⟩⟩]
  callees := []

def old_f_spill (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := fadd64 d0 d1
  let v3 : BitVec 64 := fmul64 d0 d1
  let v4 : BitVec 64 := fsub64 v3 v2
  v4

def old_f_spill.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_f_spill.code fun _ => 0

lift_check old_f_spill

theorem old_f_spill.correct (img : Mem) (base : BitVec 64) (hl : old_f_spill.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_f_spill d0 d1 ∧ Post 32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_f_spill.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_f_spill Ir.Code.floatl.at.ops.f_spill

theorem old_f_spill.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_spill.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_f_spill d0 d1 ∧ Post 32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.f_spill [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_f_spill d0 d1) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_f_spill.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_f_spill.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_f_spill.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.f_spill [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_f_spill.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_f_spill.joined
#print axioms old_f_spill.bytes_ir

end old_f_spill

section old_l_sum

def old_l_sum.code : List Slot :=
  [.word 0x12001400#32, .word 0x1e604001#32, .word 0x9e6703e0#32, .word 0x340000a0#32, .word 0x1e612800#32,
    .word 0x1e600821#32, .word 0x71000400#32, .word 0x54ffffa1#32, .word 0xd65f03c0#32]

def old_l_sum.unit : Fn where
  code := old_l_sum.code
  sig := ⟨[.w, .x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [0, 64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .x], ⟨2, [(0, .low (.var .w 0)), (64, .low (.var .x 1))], .junk, 0, []⟩⟩,
    ⟨4, [.w, .x, .x], ⟨3, [(0, .full (.var .w 0)), (64, .low (.var .x 1)), (65, .low (.var .x 2))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_l_sum.L10 (w0 : BitVec 32) (d0 : BitVec 64) (d1 : BitVec 64) : Option (BitVec 64) :=
  let v3 : BitVec 64 := fadd64 d0 d1
  let v4 : BitVec 64 := fmul64 d1 v3
  if w0 != 1#32 then
    old_l_sum.L10 (w0 - 1#32) v3 v4
  else
    some v3
partial_fixpoint

def old_l_sum (w0 : BitVec 32) (d0 : BitVec 64) : Option (BitVec 64) :=
  let v2 : BitVec 32 := w0 &&& 0x3f#32
  if v2 == 0#32 then
    some (0#64)
  else
    old_l_sum.L10 v2 (0#64) d0

def old_l_sum.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_l_sum.code fun _ => 0

lift_check old_l_sum

theorem old_l_sum.correct (img : Mem) (base : BitVec 64) (hl : old_l_sum.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (d0 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : low64 s 0 = d0) :
    (∀ r, old_l_sum w0 d0 = some r → ∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_l_sum w0 d0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_l_sum.meets hl) [.w w0, .x d0] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

stave_check old_l_sum Ir.Code.floatl.at.ops.l_sum

theorem old_l_sum.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_l_sum.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (d0 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : low64 s 0 = d0) :
    (∀ r, old_l_sum w0 d0 = some r → (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.l_sum [A64Stave.U w0, A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m) ∧
    (old_l_sum w0 d0 = none → (∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.floatl Ir.Code.floatl.at.ops.l_sum [A64Stave.U w0, A64Stave.F64 d0] m) := by
  have h := A64Stave.joined_F (old_l_sum.same W hf hl) [.w w0, .x d0] hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

theorem old_l_sum.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_l_sum.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (d0 : BitVec 64) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : low64 s 0 = d0) :
    (∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.l_sum [A64Stave.U w0, A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m) ∨
    ((∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.floatl Ir.Code.floatl.at.ops.l_sum [A64Stave.U w0, A64Stave.F64 d0] m) := by
  kernel_exact A64Stave.bytes_ir_F (old_l_sum.same W hf hl) [.w w0, .x d0] hp rfl ⟨h0, h1, trivial⟩ rfl

#print axioms old_l_sum.joined
#print axioms old_l_sum.bytes_ir

end old_l_sum

section old_l_until

def old_l_until.code : List Slot :=
  [.word 0x52800000#32, .word 0x1e6c1001#32, .word 0x1e6e1002#32, .word 0x11000400#32, .word 0x7100a01f#32,
    .word 0x54000080#32, .word 0x1e610800#32, .word 0x1e622000#32, .word 0x54ffff6a#32, .word 0xd65f03c0#32]

def old_l_until.unit : Fn where
  code := old_l_until.code
  sig := ⟨[.x], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩,
    ⟨3, [.w, .x], ⟨2, [(0, .full (.var .w 0)), (64, .low (.var .x 1)), (65, .full (.lit 4602678819172646912)), (66, .full (.lit 4607182418800017408))] ++ scratchD, .junk, 0, []⟩⟩]
  callees := []

def old_l_until.Lc (w0 : BitVec 32) (d0 : BitVec 64) : Option (BitVec 32) :=
  let v2 : BitVec 32 := w0 + 1#32
  if v2 == 0x28#32 then
    some v2
  else
    let v3 : BitVec 64 := fmul64 d0 (0x3fe0000000000000#64)
    let v4 : BitVec 32 := fcmp64 v3 (0x3ff0000000000000#64)
    if (v4 != 0#32) && ((v4 == 1#32) || (v4 == 2#32)) then
      old_l_until.Lc v2 v3
    else
      some v2
partial_fixpoint

def old_l_until (d0 : BitVec 64) : Option (BitVec 32) :=
  old_l_until.Lc (0#32) d0

def old_l_until.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_l_until.code fun _ => 0

lift_check old_l_until

theorem old_l_until.correct (img : Mem) (base : BitVec 64) (hl : old_l_until.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∀ r, old_l_until d0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_l_until d0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_l_until.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

stave_check old_l_until Ir.Code.floatl.at.ops.l_until

theorem old_l_until.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_l_until.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∀ r, old_l_until d0 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.l_until [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∧
    (old_l_until d0 = none → (∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.floatl Ir.Code.floatl.at.ops.l_until [A64Stave.F64 d0] m) := by
  have h := A64Stave.joined_F (old_l_until.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

theorem old_l_until.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_l_until.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.l_until [A64Stave.F64 d0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∨
    ((∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.floatl Ir.Code.floatl.at.ops.l_until [A64Stave.F64 d0] m) := by
  kernel_exact A64Stave.bytes_ir_F (old_l_until.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩ rfl

#print axioms old_l_until.joined
#print axioms old_l_until.bytes_ir

end old_l_until

section old_g_callee

def old_g_callee.code : List Slot :=
  [.word 0x1e620002#32, .word 0x1f410800#32, .word 0xd65f03c0#32]

def old_g_callee.unit : Fn where
  code := old_g_callee.code
  sig := ⟨[.x, .w, .x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 0, 65], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w, .x], ⟨3, [(64, .low (.var .x 0)), (0, .low (.var .w 1)), (65, .low (.var .x 2))], .junk, 0, []⟩⟩]
  callees := []

def old_g_callee (d0 : BitVec 64) (w0 : BitVec 32) (d1 : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 64 := f64_of_i32 w0
  let v4 : BitVec 64 := fmadd64 v3 d0 d1
  v4

def old_g_callee.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_g_callee.code fun _ => 0

lift_check old_g_callee

theorem old_g_callee.correct (img : Mem) (base : BitVec 64) (hl : old_g_callee.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (w0 : BitVec 32) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : (gpr s 0).setWidth 32 = w0) (h2 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_g_callee d0 w0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_g_callee.meets hl) [.x d0, .w w0, .x d1] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

stave_check old_g_callee Ir.Code.floatl.at.ops.g_callee

theorem old_g_callee.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_callee.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (w0 : BitVec 32) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : (gpr s 0).setWidth 32 = w0) (h2 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_g_callee d0 w0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_callee [A64Stave.F64 d0, A64Stave.U w0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_g_callee d0 w0 d1) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_g_callee.same W hf hl) [.x d0, .w w0, .x d1] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

theorem old_g_callee.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_callee.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (w0 : BitVec 32) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : (gpr s 0).setWidth 32 = w0) (h2 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_callee [A64Stave.F64 d0, A64Stave.U w0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_g_callee.joined W hf hl hp d0 w0 d1 h0 h1 h2⟩

#print axioms old_g_callee.joined
#print axioms old_g_callee.bytes_ir

end old_g_callee

section old_g_bits

def old_g_bits.code : List Slot :=
  [.word 0x9e660020#32, .word 0x1e602008#32, .word 0x9a9fc400#32, .word 0xd65f03c0#32]

def old_g_bits.unit : Fn where
  code := old_g_bits.code
  sig := ⟨[.x, .x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_g_bits (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 32 := fcmp64 d0 (0#64)
  let v3 : BitVec 64 := if (v2 != 0#32) && ((v2 != 1#32) && (v2 == 2#32)) then d1 else 1#64
  v3

def old_g_bits.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_g_bits.code fun _ => 0

lift_check old_g_bits

theorem old_g_bits.correct (img : Mem) (base : BitVec 64) (hl : old_g_bits.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_g_bits d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_g_bits.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_g_bits Ir.Code.floatl.at.ops.g_bits

theorem old_g_bits.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_bits.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_g_bits d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_bits [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U (old_g_bits d0 d1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_g_bits.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_g_bits.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_bits.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_bits [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_g_bits.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_g_bits.joined
#print axioms old_g_bits.bytes_ir

end old_g_bits

section old_g_call

def old_g_call.code : List Slot :=
  [.word 0xa9be7bfd#32, .word 0xfd000be0#32, .word 0x11001400#32, .call 0, .word 0xfd400be1#32,
    .word 0x1e611800#32, .word 0xa8c27bfd#32, .word 0xd65f03c0#32]

def old_g_call.unit : Fn where
  code := old_g_call.code
  sig := ⟨[.x, .x, .w], .x, 32, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65, 0], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .w], ⟨3, [(64, .low (.var .x 0)), (65, .low (.var .x 1)), (0, .low (.var .w 2))], .junk, 32, []⟩⟩]
  callees := [⟨old_g_callee.unit.sig, true⟩]

def old_g_call (d0 : BitVec 64) (d1 : BitVec 64) (w0 : BitVec 32) : BitVec 64 :=
  let v4 : BitVec 64 := old_g_callee d0 (w0 + 5#32) d1
  let v5 : BitVec 64 := fdiv64 v4 d0
  v5

def old_g_call.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base old_g_call.code (fun k => [c0].getD k 0) ∧
    old_g_callee.Loaded img c0

lift_check old_g_call old_g_callee

theorem old_g_call.correct (img : Mem) (base : BitVec 64) (hl : old_g_call.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (w0 : BitVec 32) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_g_call d0 d1 w0 ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_g_call.meets hl) [.x d0, .x d1, .w w0] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

stave_check old_g_call Ir.Code.floatl.at.ops.g_call (old_g_callee Ir.Code.floatl.at.ops.g_callee)

theorem old_g_call.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_call.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (w0 : BitVec 32) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : (gpr s 0).setWidth 32 = w0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_g_call d0 d1 w0 ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_call [A64Stave.F64 d0, A64Stave.F64 d1, A64Stave.U w0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_g_call d0 d1 w0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_g_call.same W hf hl) [.x d0, .x d1, .w w0] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

theorem old_g_call.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_call.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (w0 : BitVec 32) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : (gpr s 0).setWidth 32 = w0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_call [A64Stave.F64 d0, A64Stave.F64 d1, A64Stave.U w0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_g_call.joined W hf hl hp d0 d1 w0 h0 h1 h2⟩

#print axioms old_g_call.joined
#print axioms old_g_call.bytes_ir

end old_g_call

section old_g_ok

def old_g_ok.code : List Slot :=
  [.word 0xa9be7bfd#32, .word 0x1e612802#32, .word 0x1e604001#32, .word 0x1e604040#32, .call 0,
    .word 0xa8c27bfd#32, .word 0xd65f03c0#32]

def old_g_ok.unit : Fn where
  code := old_g_ok.code
  sig := ⟨[.x, .x], .x, 32, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 32, []⟩⟩]
  callees := [⟨old_g_bits.unit.sig, true⟩]

def old_g_ok (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := fadd64 d0 d1
  let v3 : BitVec 64 := old_g_bits v2 d0
  v3

def old_g_ok.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 : BitVec 64, Placed img base old_g_ok.code (fun k => [c0].getD k 0) ∧
    old_g_bits.Loaded img c0

lift_check old_g_ok old_g_bits

theorem old_g_ok.correct (img : Mem) (base : BitVec 64) (hl : old_g_ok.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_g_ok d0 d1 ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_g_ok.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_g_ok Ir.Code.floatl.at.ops.g_ok (old_g_bits Ir.Code.floatl.at.ops.g_bits)

theorem old_g_ok.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_ok.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_g_ok d0 d1 ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_ok [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U (old_g_ok d0 d1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_g_ok.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_g_ok.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatl.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_g_ok.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatl Ir.Code.floatl.at.ops.g_ok [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_g_ok.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_g_ok.joined
#print axioms old_g_ok.bytes_ir

end old_g_ok
