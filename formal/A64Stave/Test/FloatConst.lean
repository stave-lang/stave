import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def floatc.types : Types where
  keys := #[
    .float .f64,
    .int false .w64,
    .vec 1 2,
    .vec 0 2,
    .int false .size,
    .int false .w32]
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
    ⟨16, 16, []⟩,
    ⟨16, 16, []⟩,
    ⟨8, 8, []⟩,
    ⟨4, 4, []⟩]

def floatc.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := floatc.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.n_nan",
    site "src/ops.stv" 5 19 "ops.n_zero",
    site "src/ops.stv" 9 19 "ops.n_seven",
    site "src/ops.stv" 13 19 "ops.n_tenth",
    site "src/ops.stv" 17 19 "ops.n_scale",
    site "src/ops.stv" 22 19 "ops.n_both",
    site "src/ops.stv" 23 19 "ops.n_both",
    site "src/ops.stv" 24 19 "ops.n_both"]
  statics := #[]
  main := none
  init := none
  cell := none

def floatc.ops.n_nan : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.n_nan", [], [], (some 0), [], (some "n_nan"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[], #[
      ⟨some 0, .lane .vecSplat, some 2, [.int 9221120237041090851 (some 1)], [some 1], none⟩,
      ⟨some 1, .lane .vecBitcast, some 3, [.val 0], [some 2], none⟩,
      ⟨some 2, .lane .vecExtract, some 0, [.val 1, .int 0 (some 4)], [some 3, some 4], none⟩], .ret (some (.val 2))⟩]⟩

def floatc.ops.n_zero : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.n_zero", [], [], (some 0), [], (some "n_zero"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[], #[], .ret (some (.float .f64 9223372036854775808))⟩]⟩

def floatc.ops.n_seven : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.n_seven", [], [], (some 5), [], (some "n_seven"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[], #[], .ret (some (.int 7 (some 5)))⟩]⟩

def floatc.ops.n_tenth : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.n_tenth", [], [], (some 0), [], (some "n_tenth"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[], #[], .ret (some (.float .f64 4591870180066957722))⟩]⟩

def floatc.ops.n_scale : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.n_scale", [], [0], (some 0), [], (some "n_scale"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .arith .mul, some 0, [.val 0, .float .f64 4591870180066957722], [some 0, some 0], none⟩], .ret (some (.val 1))⟩]⟩

def floatc.ops.n_both : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.n_both", [], [0], (some 0), [], (some "n_both"), none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .call 3, some 0, [], [], some 6⟩,
      ⟨some 2, .call 4, some 0, [.val 0], [some 0], some 7⟩,
      ⟨some 3, .arith .add, some 0, [.val 1, .val 2], [some 0, some 0], none⟩], .ret (some (.val 3))⟩]⟩

def floatc : Module := ⟨floatc.tables, .checked, #[
    some floatc.ops.n_nan,
    some floatc.ops.n_zero,
    some floatc.ops.n_seven,
    some floatc.ops.n_tenth,
    some floatc.ops.n_scale,
    some floatc.ops.n_both]⟩

abbrev floatc.at.ops.n_nan : FnId := 0
abbrev floatc.at.ops.n_zero : FnId := 1
abbrev floatc.at.ops.n_seven : FnId := 2
abbrev floatc.at.ops.n_tenth : FnId := 3
abbrev floatc.at.ops.n_scale : FnId := 4
abbrev floatc.at.ops.n_both : FnId := 5

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_n_nan

def old_n_nan.code : List Slot :=
  [.page 0 0, .loadD 0 0 0, .word 0xd65f03c0#32]

def old_n_nan.data : List (BitVec 64) :=
  [0x7ff8000000000123#64]

def old_n_nan.unit : Fn where
  code := old_n_nan.code
  sig := ⟨[], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
  callees := []
  data := old_n_nan.data

def old_n_nan : BitVec 64 :=
  0x7ff8000000000123#64

def old_n_nan.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 : BitVec 64,
    Placed img base old_n_nan.code (fun _ => 0) (fun k => [d0].getD k 0) ∧
    Holds img old_n_nan.data (fun k => [d0].getD k 0)

lift_check old_n_nan

theorem old_n_nan.correct (img : Mem) (base : BitVec 64) (hl : old_n_nan.Loaded img base) (s : State)
    (hp : Pre img base 0 s) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_n_nan ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_n_nan.meets hl) [] hp rfl trivial).1 _ rfl

stave_check old_n_nan Ir.Code.floatc.at.ops.n_nan

theorem old_n_nan.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_nan.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_n_nan ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_nan [] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 old_n_nan y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_n_nan.same W hf hl) [] hp rfl trivial).1 _ rfl

theorem old_n_nan.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_nan.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_nan [] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_n_nan.joined W hf hl hp⟩

#print axioms old_n_nan.joined
#print axioms old_n_nan.bytes_ir

end old_n_nan

section old_n_zero

def old_n_zero.code : List Slot :=
  [.page 0 0, .loadD 0 0 0, .word 0xd65f03c0#32]

def old_n_zero.data : List (BitVec 64) :=
  [0x8000000000000000#64]

def old_n_zero.unit : Fn where
  code := old_n_zero.code
  sig := ⟨[], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
  callees := []
  data := old_n_zero.data

def old_n_zero : BitVec 64 :=
  0x8000000000000000#64

def old_n_zero.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 : BitVec 64,
    Placed img base old_n_zero.code (fun _ => 0) (fun k => [d0].getD k 0) ∧
    Holds img old_n_zero.data (fun k => [d0].getD k 0)

lift_check old_n_zero

theorem old_n_zero.correct (img : Mem) (base : BitVec 64) (hl : old_n_zero.Loaded img base) (s : State)
    (hp : Pre img base 0 s) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_n_zero ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_n_zero.meets hl) [] hp rfl trivial).1 _ rfl

stave_check old_n_zero Ir.Code.floatc.at.ops.n_zero

theorem old_n_zero.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_zero.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_n_zero ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_zero [] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 old_n_zero y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_n_zero.same W hf hl) [] hp rfl trivial).1 _ rfl

theorem old_n_zero.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_zero.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_zero [] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_n_zero.joined W hf hl hp⟩

#print axioms old_n_zero.joined
#print axioms old_n_zero.bytes_ir

end old_n_zero

section old_n_seven

def old_n_seven.code : List Slot :=
  [.word 0x528000e0#32, .word 0xd65f03c0#32]

def old_n_seven.unit : Fn where
  code := old_n_seven.code
  sig := ⟨[], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
  callees := []

def old_n_seven : BitVec 32 :=
  7#32

def old_n_seven.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_n_seven.code fun _ => 0

lift_check old_n_seven

theorem old_n_seven.correct (img : Mem) (base : BitVec 64) (hl : old_n_seven.Loaded img base) (s : State)
    (hp : Pre img base 0 s) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_n_seven ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_n_seven.meets hl) [] hp rfl trivial).1 _ rfl

stave_check old_n_seven Ir.Code.floatc.at.ops.n_seven

theorem old_n_seven.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_n_seven.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_n_seven ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_seven [] m
      fun v n => v = some (A64Stave.U old_n_seven) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_n_seven.same W hl) [] hp rfl trivial).1 _ rfl

theorem old_n_seven.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_n_seven.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_seven [] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_n_seven.joined W hl hp⟩

#print axioms old_n_seven.joined
#print axioms old_n_seven.bytes_ir

end old_n_seven

section old_n_tenth

def old_n_tenth.code : List Slot :=
  [.page 0 0, .loadD 0 0 0, .word 0xd65f03c0#32]

def old_n_tenth.data : List (BitVec 64) :=
  [0x3fb999999999999a#64]

def old_n_tenth.unit : Fn where
  code := old_n_tenth.code
  sig := ⟨[], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [], ⟨0, [], .junk, 0, []⟩⟩]
  callees := []
  data := old_n_tenth.data

def old_n_tenth : BitVec 64 :=
  0x3fb999999999999a#64

def old_n_tenth.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 : BitVec 64,
    Placed img base old_n_tenth.code (fun _ => 0) (fun k => [d0].getD k 0) ∧
    Holds img old_n_tenth.data (fun k => [d0].getD k 0)

lift_check old_n_tenth

theorem old_n_tenth.correct (img : Mem) (base : BitVec 64) (hl : old_n_tenth.Loaded img base) (s : State)
    (hp : Pre img base 0 s) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_n_tenth ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_n_tenth.meets hl) [] hp rfl trivial).1 _ rfl

stave_check old_n_tenth Ir.Code.floatc.at.ops.n_tenth

theorem old_n_tenth.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_tenth.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_n_tenth ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_tenth [] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 old_n_tenth y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_n_tenth.same W hf hl) [] hp rfl trivial).1 _ rfl

theorem old_n_tenth.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_tenth.Loaded img base) {s : State}
    (hp : Pre img base 0 s) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_tenth [] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_n_tenth.joined W hf hl hp⟩

#print axioms old_n_tenth.joined
#print axioms old_n_tenth.bytes_ir

end old_n_tenth

section old_n_scale

def old_n_scale.code : List Slot :=
  [.page 0 0, .loadD 31 0 0, .word 0x1e7f0800#32, .word 0xd65f03c0#32]

def old_n_scale.data : List (BitVec 64) :=
  [0x3fb999999999999a#64]

def old_n_scale.unit : Fn where
  code := old_n_scale.code
  sig := ⟨[.x], .x, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 0, []⟩⟩]
  callees := []
  data := old_n_scale.data

def old_n_scale (d0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := fmul64 d0 (0x3fb999999999999a#64)
  v1

def old_n_scale.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ d0 : BitVec 64,
    Placed img base old_n_scale.code (fun _ => 0) (fun k => [d0].getD k 0) ∧
    Holds img old_n_scale.data (fun k => [d0].getD k 0)

lift_check old_n_scale

theorem old_n_scale.correct (img : Mem) (base : BitVec 64) (hl : old_n_scale.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_n_scale d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_n_scale.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_n_scale Ir.Code.floatc.at.ops.n_scale

theorem old_n_scale.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_scale.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_n_scale d0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_scale [A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_n_scale d0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_n_scale.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_n_scale.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_scale.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_scale [A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_n_scale.joined W hf hl hp d0 h0⟩

#print axioms old_n_scale.joined
#print axioms old_n_scale.bytes_ir

end old_n_scale

section old_n_both

def old_n_both.code : List Slot :=
  [.word 0xa9be7bfd#32, .word 0x910003fd#32, .word 0x6d013fee#32, .word 0x1e60400e#32, .call 0,
    .word 0x1e60400f#32, .word 0x1e6041c0#32, .call 1, .word 0x1e6029e0#32, .word 0x6d413fee#32,
    .word 0xa8c27bfd#32, .word 0xd65f03c0#32]

def old_n_both.unit : Fn where
  code := old_n_both.code
  sig := ⟨[.x], .x, 32, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [64], true⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x], ⟨1, [(64, .low (.var .x 0))], .junk, 32, []⟩⟩]
  callees := [⟨old_n_tenth.unit.sig, true⟩, ⟨old_n_scale.unit.sig, true⟩]

def old_n_both (d0 : BitVec 64) : BitVec 64 :=
  let v1 : BitVec 64 := old_n_tenth
  let v2 : BitVec 64 := old_n_scale d0
  let v3 : BitVec 64 := fadd64 v1 v2
  v3

def old_n_both.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  ∃ c0 c1 : BitVec 64, Placed img base old_n_both.code (fun k => [c0, c1].getD k 0) ∧
    old_n_tenth.Loaded img c0 ∧ old_n_scale.Loaded img c1

lift_check old_n_both old_n_tenth old_n_scale

theorem old_n_both.correct (img : Mem) (base : BitVec 64) (hl : old_n_both.Loaded img base) (s : State)
    (hp : Pre img base 32 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ k t, runN k s = some t ∧ low64 t 0 = old_n_both d0 ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_n_both.meets hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_n_both Ir.Code.floatc.at.ops.n_both (old_n_tenth Ir.Code.floatc.at.ops.n_tenth) (old_n_scale Ir.Code.floatc.at.ops.n_scale)

theorem old_n_both.joined (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_both.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    (∃ k t, runN k s = some t ∧ low64 t 0 = old_n_both d0 ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_both [A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 (old_n_both d0) y) ∧ n = m := by
  kernel_exact (A64Stave.joined_F (old_n_both.same W hf hl) [.x d0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_n_both.bytes_ir (W : Ir.World) (hf : A64Stave.FloatsOk Ir.Code.floatc.tab.types W.toFixed) {img : Mem} {base : BitVec 64} (hl : old_n_both.Loaded img base) {s : State}
    (hp : Pre img base 32 s) (d0 : BitVec 64) (h0 : low64 s 0 = d0) :
    ∃ r, (∃ k t, runN k s = some t ∧ low64 t 0 = r ∧ Post 32 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.floatc Ir.Code.floatc.at.ops.n_both [A64Stave.F64 d0] m
      fun v n => (∃ y, v = some (A64Stave.F64 y) ∧ A64Stave.Near64 r y) ∧ n = m :=
  ⟨_, old_n_both.joined W hf hl hp d0 h0⟩

#print axioms old_n_both.joined
#print axioms old_n_both.bytes_ir

end old_n_both

