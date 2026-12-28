import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def floats.types : Types where
  keys := #[
    .float .f64,
    .int false .w32,
    .int true .w32,
    .int false .w64,
    .int true .w64,
    .bool]
  shapes := #[
    none,
    none,
    none,
    none,
    none,
    none]
  lays := #[
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩,
    ⟨4, 4, []⟩,
    ⟨8, 8, []⟩,
    ⟨8, 8, []⟩,
    ⟨1, 1, []⟩]

def floats.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := floats.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 16 19 "ops.o_fsub_r",
    site "src/ops.stv" 41 19 "ops.o_fnmul",
    site "src/ops.stv" 51 19 "ops.o_fmadd0",
    site "src/ops.stv" 93 19 "ops.o_negsum",
    site "src/ops.stv" 101 19 "ops.o_scvtf_w",
    site "src/ops.stv" 140 19 "ops.o_ucvtf_x",
    site "src/ops.stv" 155 19 "ops.o_round_x",
    site "src/ops.stv" 385 19 "ops.c_set_vs",
    site "src/ops.stv" 505 19 "ops.c_sel_ls",
    site "src/ops.stv" 757 19 "ops.k_inf"]
  statics := #[]
  main := none
  init := none
  cell := none

def floats.ops.o_fsub_r : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.o_fsub_r", [], [0, 0], (some 0), [], (some "o_fsub_r"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .arith .sub, some 0, [.val 1, .val 0], [some 0, some 0], none⟩], .ret (some (.val 2))⟩]⟩

def floats.ops.o_fnmul : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.o_fnmul", [], [0, 0], (some 0), [], (some "o_fnmul"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .arith .mul, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 3, .arith .neg, some 0, [.val 2], [some 0], none⟩], .ret (some (.val 3))⟩]⟩

def floats.ops.o_fmadd0 : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.o_fmadd0", [], [0, 0, 0], (some 0), [], (some "o_fmadd0"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[(0, 0), (1, 0), (2, 0)], #[
      ⟨some 3, .flt .fma, some 0, [.val 1, .val 2, .val 0], [some 0, some 0, some 0], none⟩], .ret (some (.val 3))⟩]⟩

def floats.ops.o_negsum : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.o_negsum", [], [0, 0], (some 0), [], (some "o_negsum"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .arith .add, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 3, .arith .neg, some 0, [.val 2], [some 0], none⟩,
      ⟨some 4, .flt .abs, some 0, [.val 3], [some 0], none⟩,
      ⟨some 5, .arith .neg, some 0, [.val 4], [some 0], none⟩], .ret (some (.val 5))⟩]⟩

def floats.ops.o_scvtf_w : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.o_scvtf_w", [], [1], (some 0), [], (some "o_scvtf_w"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .cast .wrap, some 2, [.val 0], [some 1], none⟩,
      ⟨some 2, .cast .exact, some 0, [.val 1], [some 2], none⟩], .ret (some (.val 2))⟩]⟩

def floats.ops.o_ucvtf_x : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.o_ucvtf_x", [], [3], (some 0), [], (some "o_ucvtf_x"), none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 3)], #[
      ⟨some 1, .cast .round, some 0, [.val 0], [some 3], none⟩], .ret (some (.val 1))⟩]⟩

def floats.ops.o_round_x : Fn :=
  ⟨⟨⟨[6], false⟩, "ops.o_round_x", [], [0, 0], (some 3), [], (some "o_round_x"), none, false, false, false, false, (some 6), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .arith .mul, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 3, .cast .sat, some 4, [.val 2], [some 0], none⟩,
      ⟨some 4, .cast .wrap, some 3, [.val 3], [some 4], none⟩,
      ⟨some 5, .total .addWrap, some 3, [.val 4, .int 1 (some 3)], [some 3, some 3], none⟩], .ret (some (.val 5))⟩]⟩

def floats.ops.c_set_vs : Fn :=
  ⟨⟨⟨[7], false⟩, "ops.c_set_vs", [], [0, 0], (some 1), [], (some "c_set_vs"), none, false, false, false, false, (some 7), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .total .lt, some 5, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 3, .total .eq, some 5, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 4, .total .gt, some 5, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 5, .select, some 1, [.val 4, .int 2 (some 1), .int 3 (some 1)], [some 5, some 1, some 1], none⟩,
      ⟨some 6, .select, some 1, [.val 3, .int 1 (some 1), .val 5], [some 5, some 1, some 1], none⟩,
      ⟨some 7, .select, some 1, [.val 2, .int 0 (some 1), .val 6], [some 5, some 1, some 1], none⟩,
      ⟨some 8, .total .eq, some 5, [.val 7, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 9, .total .eq, some 5, [.val 7, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 10, .total .eq, some 5, [.val 7, .int 2 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .or, some 5, [.val 9, .val 10], [some 5, some 5], none⟩,
      ⟨some 12, .total .or, some 5, [.val 8, .val 11], [some 5, some 5], none⟩,
      ⟨some 13, .select, some 1, [.val 12, .int 0 (some 1), .int 1 (some 1)], [some 5, some 1, some 1], none⟩], .ret (some (.val 13))⟩]⟩

def floats.ops.c_sel_ls : Fn :=
  ⟨⟨⟨[8], false⟩, "ops.c_sel_ls", [], [0, 0, 3, 3], (some 3), [], (some "c_sel_ls"), none, false, false, false, false, (some 8), true⟩, [], some #[
    ⟨[(0, 0), (1, 0), (2, 3), (3, 3)], #[
      ⟨some 4, .total .lt, some 5, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 5, .total .eq, some 5, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 6, .total .gt, some 5, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 7, .select, some 1, [.val 6, .int 2 (some 1), .int 3 (some 1)], [some 5, some 1, some 1], none⟩,
      ⟨some 8, .select, some 1, [.val 5, .int 1 (some 1), .val 7], [some 5, some 1, some 1], none⟩,
      ⟨some 9, .select, some 1, [.val 4, .int 0 (some 1), .val 8], [some 5, some 1, some 1], none⟩,
      ⟨some 10, .total .eq, some 5, [.val 9, .int 0 (some 1)], [some 1, some 1], none⟩,
      ⟨some 11, .total .eq, some 5, [.val 9, .int 1 (some 1)], [some 1, some 1], none⟩,
      ⟨some 12, .total .or, some 5, [.val 10, .val 11], [some 5, some 5], none⟩,
      ⟨some 13, .select, some 3, [.val 12, .val 2, .val 3], [some 5, some 3, some 3], none⟩], .ret (some (.val 13))⟩]⟩

def floats.ops.k_inf : Fn :=
  ⟨⟨⟨[9], false⟩, "ops.k_inf", [], [3], (some 0), [], (some "k_inf"), none, false, false, false, false, (some 9), true⟩, [], some #[
    ⟨[(0, 3)], #[
      ⟨some 1, .arith .div, some 0, [.float .f64 4607182418800017408, .float .f64 0], [some 0, some 0], none⟩], .ret (some (.val 1))⟩]⟩

def floats : Module := ⟨floats.tables, .checked, #[
    some floats.ops.o_fsub_r,
    some floats.ops.o_fnmul,
    some floats.ops.o_fmadd0,
    some floats.ops.o_negsum,
    some floats.ops.o_scvtf_w,
    some floats.ops.o_ucvtf_x,
    some floats.ops.o_round_x,
    some floats.ops.c_set_vs,
    some floats.ops.c_sel_ls,
    some floats.ops.k_inf]⟩

abbrev floats.at.ops.o_fsub_r : FnId := 0
abbrev floats.at.ops.o_fnmul : FnId := 1
abbrev floats.at.ops.o_fmadd0 : FnId := 2
abbrev floats.at.ops.o_negsum : FnId := 3
abbrev floats.at.ops.o_scvtf_w : FnId := 4
abbrev floats.at.ops.o_ucvtf_x : FnId := 5
abbrev floats.at.ops.o_round_x : FnId := 6
abbrev floats.at.ops.c_set_vs : FnId := 7
abbrev floats.at.ops.c_sel_ls : FnId := 8
abbrev floats.at.ops.k_inf : FnId := 9

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_o_fsub_r

def old_o_fsub_r.code : List Slot :=
  [.word 0x1e603820#32, .word 0xd65f03c0#32]

def old_o_fsub_r.unit : Fn where
  code := old_o_fsub_r.code
  sig := ⟨[.x, .x], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_o_fsub_r (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := fsub64 d1 d0
  v2

def old_o_fsub_r.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_fsub_r.code fun _ => 0

lift_check old_o_fsub_r

theorem old_o_fsub_r.correct (img : Mem) (base : BitVec 64) (hl : old_o_fsub_r.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_o_fsub_r d0 d1 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_fsub_r.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_o_fsub_r Ir.Code.floats.at.ops.o_fsub_r

theorem old_o_fsub_r.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_fsub_r.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_o_fsub_r d0 d1 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_fsub_r [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_o_fsub_r d0 d1) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_fsub_r.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_o_fsub_r.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_fsub_r.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_fsub_r [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_o_fsub_r.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_o_fsub_r.joined
#print axioms old_o_fsub_r.bytes_ir

end old_o_fsub_r

section old_o_fnmul

def old_o_fnmul.code : List Slot :=
  [.word 0x1e618800#32, .word 0xd65f03c0#32]

def old_o_fnmul.unit : Fn where
  code := old_o_fnmul.code
  sig := ⟨[.x, .x], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_o_fnmul (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := fnmul64 d0 d1
  v2

def old_o_fnmul.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_fnmul.code fun _ => 0

lift_check old_o_fnmul

theorem old_o_fnmul.correct (img : Mem) (base : BitVec 64) (hl : old_o_fnmul.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_o_fnmul d0 d1 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_fnmul.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_o_fnmul Ir.Code.floats.at.ops.o_fnmul

theorem old_o_fnmul.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_fnmul.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_o_fnmul d0 d1 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_fnmul [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_o_fnmul d0 d1) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_fnmul.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_o_fnmul.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_fnmul.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_fnmul [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_o_fnmul.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_o_fnmul.joined
#print axioms old_o_fnmul.bytes_ir

end old_o_fnmul

section old_o_fmadd0

def old_o_fmadd0.code : List Slot :=
  [.word 0x1f420020#32, .word 0xd65f03c0#32]

def old_o_fmadd0.unit : Fn where
  code := old_o_fmadd0.code
  sig := ⟨[.x, .x, .x], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65, 66], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .x], ⟨3, [(64, .low (.var .x 0)), (65, .low (.var .x 1)), (66, .low (.var .x 2))], .junk, 0, []⟩⟩]
  callees := []

def old_o_fmadd0 (d0 : BitVec 64) (d1 : BitVec 64) (d2 : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 64 := fmadd64 d0 d1 d2
  v3

def old_o_fmadd0.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_fmadd0.code fun _ => 0

lift_check old_o_fmadd0

theorem old_o_fmadd0.correct (img : Mem) (base : BitVec 64) (hl : old_o_fmadd0.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (d2 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : low64 s 2 = d2) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_o_fmadd0 d0 d1 d2 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_fmadd0.meets hl) [.x d0, .x d1, .x d2] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

stave_check old_o_fmadd0 Ir.Code.floats.at.ops.o_fmadd0

theorem old_o_fmadd0.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_fmadd0.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (d2 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : low64 s 2 = d2) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_o_fmadd0 d0 d1 d2 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_fmadd0 [A64Stave.F64 d0, A64Stave.F64 d1, A64Stave.F64 d2] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_o_fmadd0 d0 d1 d2) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_fmadd0.same W hf hl) [.x d0, .x d1, .x d2] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

theorem old_o_fmadd0.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_fmadd0.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (d2 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : low64 s 2 = d2) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_fmadd0 [A64Stave.F64 d0, A64Stave.F64 d1, A64Stave.F64 d2] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_o_fmadd0.joined W hf hl hp d0 d1 d2 h0 h1 h2⟩

#print axioms old_o_fmadd0.joined
#print axioms old_o_fmadd0.bytes_ir

end old_o_fmadd0

section old_o_negsum

def old_o_negsum.code : List Slot :=
  [.word 0x1e612800#32, .word 0x1e614000#32, .word 0x1e60c000#32, .word 0x1e614000#32, .word 0xd65f03c0#32]

def old_o_negsum.unit : Fn where
  code := old_o_negsum.code
  sig := ⟨[.x, .x], .x, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_o_negsum (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := fadd64 d0 d1
  let v5 : BitVec 64 := ((v2 ^^^ 0x8000000000000000#64) &&& 0x7fffffffffffffff#64) ^^^ 0x8000000000000000#64
  v5

def old_o_negsum.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_negsum.code fun _ => 0

lift_check old_o_negsum

theorem old_o_negsum.correct (img : Mem) (base : BitVec 64) (hl : old_o_negsum.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_o_negsum d0 d1 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_negsum.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_o_negsum Ir.Code.floats.at.ops.o_negsum

theorem old_o_negsum.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_negsum.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_o_negsum d0 d1 ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_negsum [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_o_negsum d0 d1) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_negsum.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_o_negsum.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_negsum.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_negsum [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_o_negsum.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_o_negsum.joined
#print axioms old_o_negsum.bytes_ir

end old_o_negsum

section old_o_scvtf_w

def old_o_scvtf_w.code : List Slot :=
  [.word 0x1e620000#32, .word 0xd65f03c0#32]

def old_o_scvtf_w.unit : Fn where
  code := old_o_scvtf_w.code
  sig := ⟨[.w], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def old_o_scvtf_w (w0 : BitVec 32) : BitVec 64 :=
  let v1 : BitVec 64 := f64_of_i32 w0
  v1

def old_o_scvtf_w.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_scvtf_w.code fun _ => 0

lift_check old_o_scvtf_w

theorem old_o_scvtf_w.correct (img : Mem) (base : BitVec 64) (hl : old_o_scvtf_w.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_o_scvtf_w w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_scvtf_w.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_o_scvtf_w Ir.Code.floats.at.ops.o_scvtf_w

theorem old_o_scvtf_w.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_scvtf_w.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_o_scvtf_w w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_scvtf_w [A64Stave.U w0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_o_scvtf_w w0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_scvtf_w.same W hf hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_o_scvtf_w.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_scvtf_w.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_scvtf_w [A64Stave.U w0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_o_scvtf_w.joined W hf hl hp w0 h0⟩

#print axioms old_o_scvtf_w.joined
#print axioms old_o_scvtf_w.bytes_ir

end old_o_scvtf_w

section old_o_ucvtf_x

def old_o_ucvtf_x.code : List Slot :=
  [.word 0x9e630000#32, .word 0xd65f03c0#32]

def old_o_ucvtf_x.unit : Fn where
  code := old_o_ucvtf_x.code
  sig := ⟨[.x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_o_ucvtf_x (x0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := f64_of_u64 x0
  v1

def old_o_ucvtf_x.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_ucvtf_x.code fun _ => 0

lift_check old_o_ucvtf_x

theorem old_o_ucvtf_x.correct (img : Mem) (base : BitVec 64) (hl : old_o_ucvtf_x.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_o_ucvtf_x x0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_ucvtf_x.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_o_ucvtf_x Ir.Code.floats.at.ops.o_ucvtf_x

theorem old_o_ucvtf_x.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_ucvtf_x.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_o_ucvtf_x x0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_ucvtf_x [A64Stave.U x0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_o_ucvtf_x x0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_ucvtf_x.same W hf hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_o_ucvtf_x.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_ucvtf_x.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_ucvtf_x [A64Stave.U x0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_o_ucvtf_x.joined W hf hl hp x0 h0⟩

#print axioms old_o_ucvtf_x.joined
#print axioms old_o_ucvtf_x.bytes_ir

end old_o_ucvtf_x

section old_o_round_x

def old_o_round_x.code : List Slot :=
  [.word 0x1e610800#32, .word 0x9e780000#32, .word 0x91000400#32, .word 0xd65f03c0#32]

def old_o_round_x.unit : Fn where
  code := old_o_round_x.code
  sig := ⟨[.x, .x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_o_round_x (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 64 :=
  let v2 : BitVec 64 := fmul64 d0 d1
  let v3 : BitVec 64 := f64_to_i64 v2
  v3 + 1#64

def old_o_round_x.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_o_round_x.code fun _ => 0

lift_check old_o_round_x

theorem old_o_round_x.correct (img : Mem) (base : BitVec 64) (hl : old_o_round_x.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_o_round_x d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_o_round_x.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_o_round_x Ir.Code.floats.at.ops.o_round_x

theorem old_o_round_x.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_round_x.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_o_round_x d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_round_x [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U (old_o_round_x d0 d1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_o_round_x.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_o_round_x.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_o_round_x.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.o_round_x [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_o_round_x.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_o_round_x.joined
#print axioms old_o_round_x.bytes_ir

end old_o_round_x

section old_c_set_vs

def old_c_set_vs.code : List Slot :=
  [.word 0x1e612000#32, .word 0x1a9f77e0#32, .word 0xd65f03c0#32]

def old_c_set_vs.unit : Fn where
  code := old_c_set_vs.code
  sig := ⟨[.x, .x], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x], ⟨2, [(64, .low (.var .x 0)), (65, .low (.var .x 1))], .junk, 0, []⟩⟩]
  callees := []

def old_c_set_vs (d0 : BitVec 64) (d1 : BitVec 64) : BitVec 32 :=
  let v2 : BitVec 32 := fcmp64 d0 d1
  let v3 : BitVec 32 := if (v2 == 0#32) || ((v2 == 1#32) || (v2 == 2#32)) then 0#32 else 1#32
  v3

def old_c_set_vs.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_c_set_vs.code fun _ => 0

lift_check old_c_set_vs

theorem old_c_set_vs.correct (img : Mem) (base : BitVec 64) (hl : old_c_set_vs.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_c_set_vs d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_c_set_vs.meets hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_c_set_vs Ir.Code.floats.at.ops.c_set_vs

theorem old_c_set_vs.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_c_set_vs.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_c_set_vs d0 d1 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.c_set_vs [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U (old_c_set_vs d0 d1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_c_set_vs.same W hf hl) [.x d0, .x d1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_c_set_vs.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_c_set_vs.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.c_set_vs [A64Stave.F64 d0, A64Stave.F64 d1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_c_set_vs.joined W hf hl hp d0 d1 h0 h1⟩

#print axioms old_c_set_vs.joined
#print axioms old_c_set_vs.bytes_ir

end old_c_set_vs

section old_c_sel_ls

def old_c_sel_ls.code : List Slot :=
  [.word 0x1e612010#32, .word 0x9a819000#32, .word 0xd65f03c0#32]

def old_c_sel_ls.unit : Fn where
  code := old_c_sel_ls.code
  sig := ⟨[.x, .x, .x, .x], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64, 65, 0, 1], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .x, .x, .x], ⟨4, [(64, .low (.var .x 0)), (65, .low (.var .x 1)), (0, .full (.var .x 2)), (1, .full (.var .x 3))], .junk, 0, []⟩⟩]
  callees := []

def old_c_sel_ls (d0 : BitVec 64) (d1 : BitVec 64) (x0 : BitVec 64) (x1 : BitVec 64) : BitVec 64 :=
  let v4 : BitVec 32 := fcmp64 d0 d1
  let v5 : BitVec 64 := if (v4 == 0#32) || (v4 == 1#32) then x0 else x1
  v5

def old_c_sel_ls.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_c_sel_ls.code fun _ => 0

lift_check old_c_sel_ls

theorem old_c_sel_ls.correct (img : Mem) (base : BitVec 64) (hl : old_c_sel_ls.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : gpr s 0 = x0) (h3 : gpr s 1 = x1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_c_sel_ls d0 d1 x0 x1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_c_sel_ls.meets hl) [.x d0, .x d1, .x x0, .x x1] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1 _ rfl

stave_check old_c_sel_ls Ir.Code.floats.at.ops.c_sel_ls

theorem old_c_sel_ls.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_c_sel_ls.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : gpr s 0 = x0) (h3 : gpr s 1 = x1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_c_sel_ls d0 d1 x0 x1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.c_sel_ls [A64Stave.F64 d0, A64Stave.F64 d1, A64Stave.U x0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U (old_c_sel_ls d0 d1 x0 x1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_c_sel_ls.same W hf hl) [.x d0, .x d1, .x x0, .x x1] hp rfl ⟨h0, h1, h2, h3, trivial⟩).1 _ rfl

theorem old_c_sel_ls.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_c_sel_ls.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (d1 : BitVec 64) (x0 : BitVec 64) (x1 : BitVec 64) (h0 : low64 s 0 = d0) (h1 : low64 s 1 = d1) (h2 : gpr s 0 = x0) (h3 : gpr s 1 = x1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.c_sel_ls [A64Stave.F64 d0, A64Stave.F64 d1, A64Stave.U x0, A64Stave.U x1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_c_sel_ls.joined W hf hl hp d0 d1 x0 x1 h0 h1 h2 h3⟩

#print axioms old_c_sel_ls.joined
#print axioms old_c_sel_ls.bytes_ir

end old_c_sel_ls

section old_k_inf

def old_k_inf.code : List Slot :=
  [.word 0xd2800001#32, .word 0xf2a00001#32, .word 0xf2c00001#32, .word 0xf2effe01#32, .word 0x9e670020#32,
    .word 0xd65f03c0#32]

def old_k_inf.unit : Fn where
  code := old_k_inf.code
  sig := ⟨[.x], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(0, .full (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []

def old_k_inf (x0 : BitVec 64) : BitVec 64 :=
  0x7ff0000000000000#64

def old_k_inf.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_k_inf.code fun _ => 0

lift_check old_k_inf

theorem old_k_inf.correct (img : Mem) (base : BitVec 64) (hl : old_k_inf.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_k_inf x0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_k_inf.meets hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_k_inf Ir.Code.floats.at.ops.k_inf

theorem old_k_inf.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_k_inf.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_k_inf x0 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.k_inf [A64Stave.U x0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_k_inf x0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_k_inf.same W hf hl) [.x x0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_k_inf.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floats.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_k_inf.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (h0 : gpr s 0 = x0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floats Ir.Code.floats.at.ops.k_inf [A64Stave.U x0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_k_inf.joined W hf hl hp x0 h0⟩

#print axioms old_k_inf.joined
#print axioms old_k_inf.bytes_ir

end old_k_inf
