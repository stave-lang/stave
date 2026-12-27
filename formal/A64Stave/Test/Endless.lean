import A64Stave
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def loops.types : Types where
  keys := #[
    .int false .w32]
  shapes := #[
    none]
  lays := #[
    ⟨4, 4, []⟩]

def loops.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := loops.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.forever",
    site "src/ops.stv" 15 19 "ops.seven"]
  statics := #[]
  main := none
  init := none
  cell := none

def loops.ops.forever : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.forever", [], [0], (some 0), [], (some "forever"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0)], #[
      ⟨some 1, .total .addWrap, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩], .br ⟨1, [.val 1]⟩⟩,
    ⟨[(2, 0)], #[
      ⟨some 3, .total .addWrap, some 0, [.val 2, .int 1 (some 0)], [some 0, some 0], none⟩], .br ⟨1, [.val 3]⟩⟩]⟩

def loops.ops.seven : Fn :=
  ⟨⟨⟨[1], false⟩, "ops.seven", [], [0], (some 0), [], (some "seven"), none, false, false, false, false, (some 1), true⟩, [], some #[
    ⟨[(0, 0)], #[], .ret (some (.int 7 (some 0)))⟩]⟩

def loops : Module := ⟨loops.tables, .checked, #[
    some loops.ops.forever,
    some loops.ops.seven]⟩

abbrev loops.at.ops.forever : FnId := 0
abbrev loops.at.ops.seven : FnId := 1

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_forever

def old_forever.code : List Slot :=
  [.word 0x11000400#32, .word 0x17ffffff#32]

def old_forever.unit : Fn where
  code := old_forever.code
  sig := ⟨[.w], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩,
    ⟨0, [.w], ⟨1, [(0, .full (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def old_forever.L0 (w0 : BitVec 32) : Option (BitVec 32) :=
  old_forever.L0 (w0 + 1#32)
partial_fixpoint

def old_forever (w0 : BitVec 32) : Option (BitVec 32) :=
  old_forever.L0 (w0 + 1#32)

def old_forever.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_forever.code fun _ => 0

lift_check old_forever

theorem old_forever.correct (img : Mem) (base : BitVec 64) (hl : old_forever.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∀ r, old_forever w0 = some r → ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    (old_forever w0 = none → ∀ k, (runN k s).isSome = true) := by
  have h := correct_of (old_forever.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

stave_check old_forever Ir.Code.loops.at.ops.forever

theorem old_forever.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_forever.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∀ r, old_forever w0 = some r → (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.loops Ir.Code.loops.at.ops.forever [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∧
    (old_forever w0 = none → (∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.loops Ir.Code.loops.at.ops.forever [A64Stave.U w0] m) := by
  have h := A64Stave.joined_of (old_forever.same W hl) [.w w0] hp rfl ⟨h0, trivial⟩
  kernel_exact And.intro h.1 (h.2 rfl)

theorem old_forever.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_forever.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.loops Ir.Code.loops.at.ops.forever [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m) ∨
    ((∀ k, (runN k s).isSome = true) ∧
    ∀ m, A64Stave.Endless W Ir.Code.loops Ir.Code.loops.at.ops.forever [A64Stave.U w0] m) := by
  kernel_exact A64Stave.bytes_ir_of (old_forever.same W hl) [.w w0] hp rfl ⟨h0, trivial⟩ rfl

#print axioms old_forever.joined
#print axioms old_forever.bytes_ir

end old_forever

section old_seven

def old_seven.code : List Slot :=
  [.word 0x528000e0#32, .word 0xd65f03c0#32]

def old_seven.unit : Fn where
  code := old_seven.code
  sig := ⟨[.w], .w, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 0, []⟩⟩]
  callees := []

def old_seven (w0 : BitVec 32) : BitVec 32 :=
  7#32

def old_seven.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_seven.code fun _ => 0

lift_check old_seven

theorem old_seven.correct (img : Mem) (base : BitVec 64) (hl : old_seven.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_seven w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_seven.meets hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

stave_check old_seven Ir.Code.loops.at.ops.seven

theorem old_seven.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_seven.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_seven w0 ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.loops Ir.Code.loops.at.ops.seven [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U (old_seven w0)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_seven.same W hl) [.w w0] hp rfl ⟨h0, trivial⟩).1 _ rfl

theorem old_seven.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_seven.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.loops Ir.Code.loops.at.ops.seven [A64Stave.U w0] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_seven.joined W hl hp w0 h0⟩

#print axioms old_seven.joined
#print axioms old_seven.bytes_ir

end old_seven


namespace A64Stave.Test

theorem forever_none (w0 : BitVec 32) : old_forever w0 = none := by
  have h : ∀ x, old_forever.L0 x = none := by
    intro x
    cases hr : old_forever.L0 x with
    | none => rfl
    | some r =>
      exact (old_forever.L0.partial_correctness (fun _ _ => False) (fun f hf a r h => hf _ _ h) x r hr).elim
  unfold old_forever
  exact h _

theorem seven_refused (W : Ir.World) {s : State} (w0 : BitVec 32) (R : BitVec 32 → Prop) :
    ¬ ((∀ r, old_forever w0 = some r → R r) ∧
      (old_forever w0 = none → (∀ k, (runN k s).isSome = true) ∧
        ∀ m, A64Stave.Endless W Ir.Code.loops Ir.Code.loops.at.ops.seven [A64Stave.U w0] m)) := fun h =>
  ((h.2 (forever_none w0)).2 .empty).not_spec ((old_seven.ir W [.w w0] .empty rfl).1 _ rfl)

#print axioms seven_refused

end A64Stave.Test
