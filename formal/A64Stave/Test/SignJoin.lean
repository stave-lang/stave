import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def signs.types : Types where
  keys := #[
    .int false .w64,
    .int false .w32,
    .int true .w32,
    .int true .w64,
    .bool,
    .int true .w16,
    .int true .w8]
  shapes := #[
    none,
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
    ⟨1, 1, []⟩,
    ⟨2, 2, []⟩,
    ⟨1, 1, []⟩]

def signs.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := signs.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.s_mul_add",
    site "src/ops.stv" 6 19 "ops.s_q15",
    site "src/ops.stv" 14 19 "ops.s_insert",
    site "src/ops.stv" 19 19 "ops.s_field",
    site "src/ops.stv" 24 19 "ops.s_pack",
    site "src/ops.stv" 29 19 "ops.s_five",
    site "src/ops.stv" 36 19 "ops.s_ret8",
    site "src/ops.stv" 41 8 "ops.s_mul_add_typed",
    site "src/ops.stv" 42 12 "ops.s_mul_add_typed",
    site "src/ops.stv" 45 8 "ops.s_q15_typed",
    site "src/ops.stv" 46 12 "ops.s_q15_typed",
    site "src/ops.stv" 49 8 "ops.s_field_typed",
    site "src/ops.stv" 50 12 "ops.s_field_typed",
    site "src/ops.stv" 53 8 "ops.s_five_typed",
    site "src/ops.stv" 54 12 "ops.s_five_typed",
    site "src/ops.stv" 57 8 "ops.s_ret8_typed",
    site "src/ops.stv" 58 12 "ops.s_ret8_typed"]
  statics := #[]
  main := none
  init := none
  cell := none

def signs.ops.s_mul_add : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.s_mul_add", [], [0, 1, 1], (some 0), [], (some "s_mul_add"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0), (1, 1), (2, 1)], #[
      ⟨some 3, .cast .wrap, some 2, [.val 1], [some 1], none⟩,
      ⟨some 4, .cast .exact, some 3, [.val 3], [some 2], none⟩,
      ⟨some 5, .cast .wrap, some 0, [.val 4], [some 3], none⟩,
      ⟨some 6, .cast .wrap, some 2, [.val 2], [some 1], none⟩,
      ⟨some 7, .cast .exact, some 3, [.val 6], [some 2], none⟩,
      ⟨some 8, .cast .wrap, some 0, [.val 7], [some 3], none⟩,
      ⟨some 9, .total .mulWrap, some 0, [.val 5, .val 8], [some 0, some 0], none⟩,
      ⟨some 10, .total .addWrap, some 0, [.val 0, .val 9], [some 0, some 0], none⟩], .ret (some (.val 10))⟩]⟩

def signs.ops.s_q15 : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.s_q15", [], [1, 1], (some 1), [], (some "s_q15"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .shlWrap, some 1, [.val 1, .int 16 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .cast .wrap, some 2, [.val 2], [some 1], none⟩,
      ⟨some 4, .total .shrWrap, some 2, [.val 3, .int 16 (some 2)], [some 2, some 2], none⟩,
      ⟨some 5, .cast .wrap, some 1, [.val 4], [some 2], none⟩,
      ⟨some 6, .total .shlWrap, some 1, [.val 0, .int 16 (some 1)], [some 1, some 1], none⟩,
      ⟨some 7, .cast .wrap, some 2, [.val 6], [some 1], none⟩,
      ⟨some 8, .total .shrWrap, some 2, [.val 7, .int 16 (some 2)], [some 2, some 2], none⟩,
      ⟨some 9, .cast .wrap, some 1, [.val 8], [some 2], none⟩,
      ⟨some 10, .total .mulWrap, some 1, [.val 9, .val 5], [some 1, some 1], none⟩,
      ⟨some 11, .cast .exact, some 0, [.val 10], [some 1], none⟩,
      ⟨some 12, .total .shrWrap, some 0, [.val 11, .int 15 (some 0)], [some 0, some 0], none⟩,
      ⟨some 13, .total .and, some 0, [.val 12, .int 65535 (some 0)], [some 0, some 0], none⟩,
      ⟨some 14, .cast .wrap, some 1, [.val 13], [some 0], none⟩], .ret (some (.val 14))⟩]⟩

def signs.ops.s_insert : Fn :=
  ⟨⟨⟨[2], false⟩, "ops.s_insert", [], [1, 1], (some 1), [], (some "s_insert"), none, false, false, false, false, (some 2), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .total .and, some 1, [.val 0, .int 4294902015 (some 1)], [some 1, some 1], none⟩,
      ⟨some 3, .total .and, some 1, [.val 1, .int 255 (some 1)], [some 1, some 1], none⟩,
      ⟨some 4, .total .shlWrap, some 1, [.val 3, .int 8 (some 1)], [some 1, some 1], none⟩,
      ⟨some 5, .total .or, some 1, [.val 2, .val 4], [some 1, some 1], none⟩], .ret (some (.val 5))⟩]⟩

def signs.ops.s_field : Fn :=
  ⟨⟨⟨[3], false⟩, "ops.s_field", [], [1], (some 1), [], (some "s_field"), none, false, false, false, false, (some 3), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .cast .exact, some 0, [.val 0], [some 1], none⟩,
      ⟨some 2, .total .shlWrap, some 0, [.val 1, .int 42 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .cast .wrap, some 3, [.val 2], [some 0], none⟩,
      ⟨some 4, .total .shrWrap, some 3, [.val 3, .int 52 (some 3)], [some 3, some 3], none⟩,
      ⟨some 5, .cast .wrap, some 0, [.val 4], [some 3], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.val 5], [some 0], none⟩], .ret (some (.val 6))⟩]⟩

def signs.ops.s_pack : Fn :=
  ⟨⟨⟨[4], false⟩, "ops.s_pack", [], [1, 1], (some 0), [], (some "s_pack"), none, false, false, false, false, (some 4), true⟩, [], some #[
    ⟨[(0, 1), (1, 1)], #[
      ⟨some 2, .cast .exact, some 0, [.val 0], [some 1], none⟩,
      ⟨some 3, .cast .exact, some 0, [.val 1], [some 1], none⟩,
      ⟨some 4, .total .shlWrap, some 0, [.val 3, .int 32 (some 0)], [some 0, some 0], none⟩,
      ⟨some 5, .total .or, some 0, [.val 2, .val 4], [some 0, some 0], none⟩], .ret (some (.val 5))⟩]⟩

def signs.ops.s_five : Fn :=
  ⟨⟨⟨[5], false⟩, "ops.s_five", [], [1, 1, 1, 1, 1], (some 1), [], (some "s_five"), none, false, false, false, false, (some 5), true⟩, [], some #[
    ⟨[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #[
      ⟨some 5, .total .subWrap, some 1, [.val 0, .val 1], [some 1, some 1], none⟩,
      ⟨some 6, .total .mulWrap, some 1, [.val 2, .val 3], [some 1, some 1], none⟩,
      ⟨some 7, .total .addWrap, some 1, [.val 5, .val 6], [some 1, some 1], none⟩,
      ⟨some 8, .cast .wrap, some 2, [.val 7], [some 1], none⟩,
      ⟨some 9, .cast .wrap, some 2, [.val 4], [some 1], none⟩,
      ⟨some 10, .total .le, some 4, [.val 8, .val 9], [some 2, some 2], none⟩,
      ⟨some 11, .select, some 1, [.val 10, .val 3, .val 2], [some 4, some 1, some 1], none⟩], .ret (some (.val 11))⟩]⟩

def signs.ops.s_ret8 : Fn :=
  ⟨⟨⟨[6], false⟩, "ops.s_ret8", [], [1], (some 1), [], (some "s_ret8"), none, false, false, false, false, (some 6), true⟩, [], some #[
    ⟨[(0, 1)], #[
      ⟨some 1, .cast .exact, some 0, [.val 0], [some 1], none⟩,
      ⟨some 2, .total .shrWrap, some 0, [.val 1, .int 3 (some 0)], [some 0, some 0], none⟩,
      ⟨some 3, .total .and, some 0, [.val 2, .int 255 (some 0)], [some 0, some 0], none⟩,
      ⟨some 4, .cast .wrap, some 1, [.val 3], [some 0], none⟩], .ret (some (.val 4))⟩]⟩

def signs.ops.s_mul_add_typed : Fn :=
  ⟨⟨⟨[7], false⟩, "ops.s_mul_add_typed", [], [3, 2, 2], (some 3), [], none, none, false, false, false, false, (some 7), true⟩, [], some #[
    ⟨[(0, 3), (1, 2), (2, 2)], #[
      ⟨some 3, .cast .wrap, some 0, [.val 0], [some 3], none⟩,
      ⟨some 4, .cast .wrap, some 1, [.val 1], [some 2], none⟩,
      ⟨some 5, .cast .wrap, some 1, [.val 2], [some 2], none⟩,
      ⟨some 6, .call 0, some 0, [.val 3, .val 4, .val 5], [some 0, some 1, some 1], some 8⟩,
      ⟨some 7, .cast .wrap, some 3, [.val 6], [some 0], none⟩], .ret (some (.val 7))⟩]⟩

def signs.ops.s_q15_typed : Fn :=
  ⟨⟨⟨[8], false⟩, "ops.s_q15_typed", [], [5, 5], (some 5), [], none, none, false, false, false, false, (some 9), true⟩, [], some #[
    ⟨[(0, 5), (1, 5)], #[
      ⟨some 2, .cast .wrap, some 1, [.val 0], [some 5], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 1], [some 5], none⟩,
      ⟨some 4, .call 1, some 1, [.val 2, .val 3], [some 1, some 1], some 10⟩,
      ⟨some 5, .cast .wrap, some 5, [.val 4], [some 1], none⟩], .ret (some (.val 5))⟩]⟩

def signs.ops.s_field_typed : Fn :=
  ⟨⟨⟨[9], false⟩, "ops.s_field_typed", [], [2], (some 2), [], none, none, false, false, false, false, (some 11), true⟩, [], some #[
    ⟨[(0, 2)], #[
      ⟨some 1, .cast .wrap, some 1, [.val 0], [some 2], none⟩,
      ⟨some 2, .call 3, some 1, [.val 1], [some 1], some 12⟩,
      ⟨some 3, .cast .wrap, some 2, [.val 2], [some 1], none⟩], .ret (some (.val 3))⟩]⟩

def signs.ops.s_five_typed : Fn :=
  ⟨⟨⟨[10], false⟩, "ops.s_five_typed", [], [2, 2, 2, 2, 2], (some 2), [], none, none, false, false, false, false, (some 13), true⟩, [], some #[
    ⟨[(0, 2), (1, 2), (2, 2), (3, 2), (4, 2)], #[
      ⟨some 5, .cast .wrap, some 1, [.val 0], [some 2], none⟩,
      ⟨some 6, .cast .wrap, some 1, [.val 1], [some 2], none⟩,
      ⟨some 7, .cast .wrap, some 1, [.val 2], [some 2], none⟩,
      ⟨some 8, .cast .wrap, some 1, [.val 3], [some 2], none⟩,
      ⟨some 9, .cast .wrap, some 1, [.val 4], [some 2], none⟩,
      ⟨some 10, .call 5, some 1, [.val 5, .val 6, .val 7, .val 8, .val 9], [some 1, some 1, some 1, some 1, some 1], some 14⟩,
      ⟨some 11, .cast .wrap, some 2, [.val 10], [some 1], none⟩], .ret (some (.val 11))⟩]⟩

def signs.ops.s_ret8_typed : Fn :=
  ⟨⟨⟨[11], false⟩, "ops.s_ret8_typed", [], [2], (some 6), [], none, none, false, false, false, false, (some 15), true⟩, [], some #[
    ⟨[(0, 2)], #[
      ⟨some 1, .cast .wrap, some 1, [.val 0], [some 2], none⟩,
      ⟨some 2, .call 6, some 1, [.val 1], [some 1], some 16⟩,
      ⟨some 3, .cast .wrap, some 6, [.val 2], [some 1], none⟩], .ret (some (.val 3))⟩]⟩

def signs : Module := ⟨signs.tables, .checked, #[
    some signs.ops.s_mul_add,
    some signs.ops.s_q15,
    some signs.ops.s_insert,
    some signs.ops.s_field,
    some signs.ops.s_pack,
    some signs.ops.s_five,
    some signs.ops.s_ret8,
    some signs.ops.s_mul_add_typed,
    some signs.ops.s_q15_typed,
    some signs.ops.s_field_typed,
    some signs.ops.s_five_typed,
    some signs.ops.s_ret8_typed]⟩

abbrev signs.at.ops.s_mul_add : FnId := 0
abbrev signs.at.ops.s_q15 : FnId := 1
abbrev signs.at.ops.s_insert : FnId := 2
abbrev signs.at.ops.s_field : FnId := 3
abbrev signs.at.ops.s_pack : FnId := 4
abbrev signs.at.ops.s_five : FnId := 5
abbrev signs.at.ops.s_ret8 : FnId := 6
abbrev signs.at.ops.s_mul_add_typed : FnId := 7
abbrev signs.at.ops.s_q15_typed : FnId := 8
abbrev signs.at.ops.s_field_typed : FnId := 9
abbrev signs.at.ops.s_five_typed : FnId := 10
abbrev signs.at.ops.s_ret8_typed : FnId := 11

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_s_mul_add

def old_s_mul_add.code : List Slot :=
  [.word 0x9b220020#32, .word 0xd65f03c0#32]

def old_s_mul_add.unit : Fn where
  code := old_s_mul_add.code
  sig := ⟨[.x, .w, .w], .x, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.x, .w, .w], ⟨3, [(0, .full (.var .x 0)), (1, .low (.var .w 1)), (2, .low (.var .w 2))], .junk, 0, []⟩⟩]
  callees := []

def old_s_mul_add (x0 : BitVec 64) (w1 : BitVec 32) (w2 : BitVec 32) : BitVec 64 :=
  x0 + (w1.signExtend 64 * w2.signExtend 64)

def old_s_mul_add.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_mul_add.code fun _ => 0

lift_check old_s_mul_add

theorem old_s_mul_add.correct (img : Mem) (base : BitVec 64) (hl : old_s_mul_add.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (w2 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : (gpr s 2).setWidth 32 = w2) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_s_mul_add x0 w1 w2 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_mul_add.meets hl) [.x x0, .w w1, .w w2] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

stave_check old_s_mul_add Ir.Code.signs.at.ops.s_mul_add

theorem old_s_mul_add.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_mul_add.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (w2 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : (gpr s 2).setWidth 32 = w2) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_s_mul_add x0 w1 w2 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_mul_add [A64Stave.U x0, A64Stave.U w1, A64Stave.U w2] m
      fun v n => v = some (A64Stave.U (old_s_mul_add x0 w1 w2)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_mul_add.same W hl) [.x x0, .w w1, .w w2] hp rfl ⟨h0, h1, h2, trivial⟩).1 _ rfl

theorem old_s_mul_add.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_mul_add.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (x0 : BitVec 64) (w1 : BitVec 32) (w2 : BitVec 32) (h0 : gpr s 0 = x0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : (gpr s 2).setWidth 32 = w2) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_mul_add [A64Stave.U x0, A64Stave.U w1, A64Stave.U w2] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_mul_add.joined W hl hp x0 w1 w2 h0 h1 h2⟩

#print axioms old_s_mul_add.joined
#print axioms old_s_mul_add.bytes_ir
theorem old_s_mul_add.typed_ok : A64Stave.wrapOk Ir.Code.signs Ir.Code.signs.at.ops.s_mul_add_typed Ir.Code.signs.at.ops.s_mul_add [.i64, .i32, .i32] .i64 = true := by
  kernel_exact (Eq.refl true)

theorem old_s_mul_add.typed (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_mul_add.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (a0 : BitVec 64) (a1 : BitVec 32) (a2 : BitVec 32) (h0 : gpr s 0 = a0) (h1 : (gpr s 1).setWidth 32 = a1) (h2 : (gpr s 2).setWidth 32 = a2) :
    A64Stave.HasSig Ir.Code.signs Ir.Code.signs.at.ops.s_mul_add_typed [.i64, .i32, .i32] .i64 ∧
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_s_mul_add a0 a1 a2 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_mul_add_typed [A64Stave.I a0, A64Stave.I a1, A64Stave.I a2] m
      fun v n => v = some (A64Stave.I (old_s_mul_add a0 a1 a2)) ∧ n = m := by
  have h := A64Stave.entry_of (old_s_mul_add.same W hl) Ir.Code.signs.at.ops.s_mul_add_typed .i64 [A64Stave.TArg.mk .i64 a0, A64Stave.TArg.mk .i32 a1, A64Stave.TArg.mk .i32 a2] old_s_mul_add.typed_ok rfl hp rfl ⟨h0, h1, h2, trivial⟩
  kernel_exact And.intro h.1 (h.2.1 _ rfl)

#print axioms old_s_mul_add.typed

end old_s_mul_add

section old_s_q15

def old_s_q15.code : List Slot :=
  [.word 0x13003c21#32, .word 0x13003c00#32, .word 0x1b017c00#32, .word 0xd34f7800#32, .word 0xd65f03c0#32]

def old_s_q15.unit : Fn where
  code := old_s_q15.code
  sig := ⟨[.w, .w], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_s_q15 (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  let v5 : BitVec 64 := (((w0 <<< 16).sshiftRight 16 * (w1 <<< 16).sshiftRight 16).setWidth 64 >>> 15) &&& 0xffff#64
  v5.setWidth 32

def old_s_q15.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_q15.code fun _ => 0

lift_check old_s_q15

theorem old_s_q15.correct (img : Mem) (base : BitVec 64) (hl : old_s_q15.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_q15 w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_q15.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_s_q15 Ir.Code.signs.at.ops.s_q15

theorem old_s_q15.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_q15.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_q15 w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_q15 [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U (old_s_q15 w0 w1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_q15.same W hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_s_q15.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_q15.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_q15 [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_q15.joined W hl hp w0 w1 h0 h1⟩

#print axioms old_s_q15.joined
#print axioms old_s_q15.bytes_ir
theorem old_s_q15.typed_ok : A64Stave.wrapOk Ir.Code.signs Ir.Code.signs.at.ops.s_q15_typed Ir.Code.signs.at.ops.s_q15 [.i16, .i16] .i16 = true := by
  kernel_exact (Eq.refl true)

theorem old_s_q15.typed (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_q15.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (a0 : BitVec 16) (a1 : BitVec 16) (h0 : (gpr s 0).setWidth 32 = (a0.signExtend 32)) (h1 : (gpr s 1).setWidth 32 = (a1.signExtend 32)) :
    A64Stave.HasSig Ir.Code.signs Ir.Code.signs.at.ops.s_q15_typed [.i16, .i16] .i16 ∧
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_q15 (a0.signExtend 32) (a1.signExtend 32) ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_q15_typed [A64Stave.I a0, A64Stave.I a1] m
      fun v n => v = some (A64Stave.I ((old_s_q15 (a0.signExtend 32) (a1.signExtend 32)).setWidth 16)) ∧ n = m := by
  have h := A64Stave.entry_of (old_s_q15.same W hl) Ir.Code.signs.at.ops.s_q15_typed .i16 [A64Stave.TArg.mk .i16 a0, A64Stave.TArg.mk .i16 a1] old_s_q15.typed_ok rfl hp rfl ⟨h0, h1, trivial⟩
  kernel_exact And.intro h.1 (h.2.1 _ rfl)

#print axioms old_s_q15.typed

end old_s_q15

section old_s_insert

def old_s_insert.code : List Slot :=
  [.word 0x33181c20#32, .word 0xd65f03c0#32]

def old_s_insert.unit : Fn where
  code := old_s_insert.code
  sig := ⟨[.w, .w], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_s_insert (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  (w0 &&& 0xffff00ff#32) ||| ((w1 &&& 0xff#32) <<< 8)

def old_s_insert.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_insert.code fun _ => 0

lift_check old_s_insert

theorem old_s_insert.correct (img : Mem) (base : BitVec 64) (hl : old_s_insert.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_insert w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_insert.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_s_insert Ir.Code.signs.at.ops.s_insert

theorem old_s_insert.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_insert.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_insert w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_insert [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U (old_s_insert w0 w1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_insert.same W hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_s_insert.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_insert.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_insert [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_insert.joined W hl hp w0 w1 h0 h1⟩

#print axioms old_s_insert.joined
#print axioms old_s_insert.bytes_ir

end old_s_insert

section old_s_field

def old_s_field.code : List Slot :=
  [.word 0x934a5400#32, .word 0xd65f03c0#32]

def old_s_field.unit : Fn where
  code := old_s_field.code
  sig := ⟨[.w], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def old_s_field (w0 : BitVec 32) : BitVec 32 :=
  ((w0.setWidth 64 <<< 42).sshiftRight 52).setWidth 32

def old_s_field.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_field.code fun _ => 0

lift_check old_s_field

theorem old_s_field.correct (img : Mem) (base : BitVec 64) (hl : old_s_field.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_field w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_field.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_s_field Ir.Code.signs.at.ops.s_field

theorem old_s_field.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_field.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_field w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_field [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U (old_s_field w0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_field.same W hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_s_field.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_field.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_field [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_field.joined W hl hp w0 h0⟩

#print axioms old_s_field.joined
#print axioms old_s_field.bytes_ir
theorem old_s_field.typed_ok : A64Stave.wrapOk Ir.Code.signs Ir.Code.signs.at.ops.s_field_typed Ir.Code.signs.at.ops.s_field [.i32] .i32 = true := by
  kernel_exact (Eq.refl true)

theorem old_s_field.typed (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_field.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (a0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = a0) :
    A64Stave.HasSig Ir.Code.signs Ir.Code.signs.at.ops.s_field_typed [.i32] .i32 ∧
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_field a0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_field_typed [A64Stave.I a0] m
      fun v n => v = some (A64Stave.I (old_s_field a0)) ∧ n = m := by
  have h := A64Stave.entry_of (old_s_field.same W hl) Ir.Code.signs.at.ops.s_field_typed .i32 [A64Stave.TArg.mk .i32 a0] old_s_field.typed_ok rfl hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2.1 _ rfl)

#print axioms old_s_field.typed

end old_s_field

section old_s_pack

def old_s_pack.code : List Slot :=
  [.word 0x2a0003e0#32, .word 0xaa018000#32, .word 0xd65f03c0#32]

def old_s_pack.unit : Fn where
  code := old_s_pack.code
  sig := ⟨[.w, .w], .x, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_s_pack (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 64 :=
  w0.setWidth 64 ||| (w1.setWidth 64 <<< 32)

def old_s_pack.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_pack.code fun _ => 0

lift_check old_s_pack

theorem old_s_pack.correct (img : Mem) (base : BitVec 64) (hl : old_s_pack.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ gpr t 0 = old_s_pack w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_pack.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_s_pack Ir.Code.signs.at.ops.s_pack

theorem old_s_pack.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_pack.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∃ k t, runN k s = some t ∧ gpr t 0 = old_s_pack w0 w1 ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_pack [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U (old_s_pack w0 w1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_pack.same W hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_s_pack.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_pack.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ r, (∃ k t, runN k s = some t ∧ gpr t 0 = r ∧ Post 0 [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_pack [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_pack.joined W hl hp w0 w1 h0 h1⟩

#print axioms old_s_pack.joined
#print axioms old_s_pack.bytes_ir

end old_s_pack

section old_s_five

def old_s_five.code : List Slot :=
  [.word 0x4b010001#32, .word 0x1b030441#32, .word 0x6b04003f#32, .word 0x1a82d060#32, .word 0xd65f03c0#32]

def old_s_five.unit : Fn where
  code := old_s_five.code
  sig := ⟨[.w, .w, .w, .w, .w], .w, 0, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w, .w, .w, .w], ⟨5, [(0, .low (.var .w 0)), (1, .low (.var .w 1)), (2, .low (.var .w 2)), (3, .low (.var .w 3)), (4, .low (.var .w 4))], .junk, 0, []⟩⟩]
  callees := []

def old_s_five (w0 : BitVec 32) (w1 : BitVec 32) (w2 : BitVec 32) (w3 : BitVec 32) (w4 : BitVec 32) : BitVec 32 :=
  let v7 : BitVec 32 := if ((w0 - w1) + (w2 * w3)).sle w4 then w3 else w2
  v7

def old_s_five.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_five.code fun _ => 0

lift_check old_s_five

theorem old_s_five.correct (img : Mem) (base : BitVec 64) (hl : old_s_five.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (w2 : BitVec 32) (w3 : BitVec 32) (w4 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : (gpr s 2).setWidth 32 = w2) (h3 : (gpr s 3).setWidth 32 = w3) (h4 : (gpr s 4).setWidth 32 = w4) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_five w0 w1 w2 w3 w4 ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_five.meets hl) [.w w0, .w w1, .w w2, .w w3, .w w4] hp rfl ⟨h0, h1, h2, h3, h4, trivial⟩).1 _ rfl

stave_check old_s_five Ir.Code.signs.at.ops.s_five

theorem old_s_five.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_five.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (w2 : BitVec 32) (w3 : BitVec 32) (w4 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : (gpr s 2).setWidth 32 = w2) (h3 : (gpr s 3).setWidth 32 = w3) (h4 : (gpr s 4).setWidth 32 = w4) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_five w0 w1 w2 w3 w4 ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_five [A64Stave.U w0, A64Stave.U w1, A64Stave.U w2, A64Stave.U w3, A64Stave.U w4] m
      fun v n => v = some (A64Stave.U (old_s_five w0 w1 w2 w3 w4)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_five.same W hl) [.w w0, .w w1, .w w2, .w w3, .w w4] hp rfl ⟨h0, h1, h2, h3, h4, trivial⟩).1 _ rfl

theorem old_s_five.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_five.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (w2 : BitVec 32) (w3 : BitVec 32) (w4 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) (h2 : (gpr s 2).setWidth 32 = w2) (h3 : (gpr s 3).setWidth 32 = w3) (h4 : (gpr s 4).setWidth 32 = w4) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_five [A64Stave.U w0, A64Stave.U w1, A64Stave.U w2, A64Stave.U w3, A64Stave.U w4] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_five.joined W hl hp w0 w1 w2 w3 w4 h0 h1 h2 h3 h4⟩

#print axioms old_s_five.joined
#print axioms old_s_five.bytes_ir
theorem old_s_five.typed_ok : A64Stave.wrapOk Ir.Code.signs Ir.Code.signs.at.ops.s_five_typed Ir.Code.signs.at.ops.s_five [.i32, .i32, .i32, .i32, .i32] .i32 = true := by
  kernel_exact (Eq.refl true)

theorem old_s_five.typed (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_five.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (a0 : BitVec 32) (a1 : BitVec 32) (a2 : BitVec 32) (a3 : BitVec 32) (a4 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = a0) (h1 : (gpr s 1).setWidth 32 = a1) (h2 : (gpr s 2).setWidth 32 = a2) (h3 : (gpr s 3).setWidth 32 = a3) (h4 : (gpr s 4).setWidth 32 = a4) :
    A64Stave.HasSig Ir.Code.signs Ir.Code.signs.at.ops.s_five_typed [.i32, .i32, .i32, .i32, .i32] .i32 ∧
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_five a0 a1 a2 a3 a4 ∧ Post 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_five_typed [A64Stave.I a0, A64Stave.I a1, A64Stave.I a2, A64Stave.I a3, A64Stave.I a4] m
      fun v n => v = some (A64Stave.I (old_s_five a0 a1 a2 a3 a4)) ∧ n = m := by
  have h := A64Stave.entry_of (old_s_five.same W hl) Ir.Code.signs.at.ops.s_five_typed .i32 [A64Stave.TArg.mk .i32 a0, A64Stave.TArg.mk .i32 a1, A64Stave.TArg.mk .i32 a2, A64Stave.TArg.mk .i32 a3, A64Stave.TArg.mk .i32 a4] old_s_five.typed_ok rfl hp rfl ⟨h0, h1, h2, h3, h4, trivial⟩
  kernel_exact And.intro h.1 (h.2.1 _ rfl)

#print axioms old_s_five.typed

end old_s_five

section old_s_ret8

def old_s_ret8.code : List Slot :=
  [.word 0xd3432800#32, .word 0xd65f03c0#32]

def old_s_ret8.unit : Fn where
  code := old_s_ret8.code
  sig := ⟨[.w], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def old_s_ret8 (w0 : BitVec 32) : BitVec 32 :=
  ((w0.setWidth 64 >>> 3) &&& 0xff#64).setWidth 32

def old_s_ret8.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_s_ret8.code fun _ => 0

lift_check old_s_ret8

theorem old_s_ret8.correct (img : Mem) (base : BitVec 64) (hl : old_s_ret8.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_ret8 w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_s_ret8.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_s_ret8 Ir.Code.signs.at.ops.s_ret8

theorem old_s_ret8.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_ret8.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_ret8 w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_ret8 [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U (old_s_ret8 w0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_s_ret8.same W hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_s_ret8.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_ret8.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_ret8 [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_s_ret8.joined W hl hp w0 h0⟩

#print axioms old_s_ret8.joined
#print axioms old_s_ret8.bytes_ir
theorem old_s_ret8.typed_ok : A64Stave.wrapOk Ir.Code.signs Ir.Code.signs.at.ops.s_ret8_typed Ir.Code.signs.at.ops.s_ret8 [.i32] .i8 = true := by
  kernel_exact (Eq.refl true)

theorem old_s_ret8.typed (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_s_ret8.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (a0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = a0) :
    A64Stave.HasSig Ir.Code.signs Ir.Code.signs.at.ops.s_ret8_typed [.i32] .i8 ∧
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_s_ret8 a0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.signs Ir.Code.signs.at.ops.s_ret8_typed [A64Stave.I a0] m
      fun v n => v = some (A64Stave.I ((old_s_ret8 a0).setWidth 8)) ∧ n = m := by
  have h := A64Stave.entry_of (old_s_ret8.same W hl) Ir.Code.signs.at.ops.s_ret8_typed .i8 [A64Stave.TArg.mk .i32 a0] old_s_ret8.typed_ok rfl hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2.1 _ rfl)

#print axioms old_s_ret8.typed

end old_s_ret8

