import A64Stave.Plant
import A64Stave.Join
import IrCode.Text

set_option maxRecDepth 100000

set_option autoImplicit false

namespace Ir.Code

open Ir Ir.Code

def fixed.types : Types where
  keys := #[
    .int false .w32,
    .int true .w32,
    .bool,
    .int false .w64]
  shapes := #[
    none,
    none,
    none,
    none]
  lays := #[
    ⟨4, 4, []⟩,
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩]

def fixed.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := fixed.types
  decls := []
  strs := #[]
  sites := #[
    site "src/ops.stv" 1 19 "ops.k_lit"]
  statics := #[]
  main := none
  init := none
  cell := none

def fixed.ops.k_lit : Fn :=
  ⟨⟨⟨[0], false⟩, "ops.k_lit", [], [0, 0], (some 0), [], (some "k_lit"), none, false, false, false, false, (some 0), true⟩, [], some #[
    ⟨[(0, 0), (1, 0)], #[
      ⟨some 2, .cast .wrap, some 1, [.val 1], [some 0], none⟩,
      ⟨some 3, .cast .wrap, some 1, [.val 0], [some 0], none⟩,
      ⟨some 4, .total .le, some 2, [.val 2, .val 3], [some 1, some 1], none⟩], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 5, .total .eq, some 2, [.int 0 (some 3), .int 0 (some 3)], [some 3, some 3], none⟩], .cbr (.val 5) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[
      ⟨some 6, .total .eq, some 2, [.int 1 (some 3), .int 0 (some 3)], [some 3, some 3], none⟩], .cbr (.val 6) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.val 0))⟩,
    ⟨[], #[], .ret (some (.val 1))⟩,
    ⟨[], #[], .ret (some (.val 0))⟩,
    ⟨[], #[], .ret (some (.val 1))⟩]⟩

def fixed : Module := ⟨fixed.tables, .checked, #[
    some fixed.ops.k_lit]⟩

abbrev fixed.at.ops.k_lit : FnId := 0

end Ir.Code

open A64 A64Run
set_option linter.unusedVariables false

section old_k_lit

def old_k_lit.code : List Slot :=
  [.word 0x6b01001f#32, .word 0x5400006a#32, .word 0x52800022#32, .word 0x14000002#32, .word 0x52800002#32,
    .word 0x34000042#32, .word 0x2a0103e0#32, .word 0xd65f03c0#32]

def old_k_lit.unit : Fn where
  code := old_k_lit.code
  sig := ⟨[.w, .w], .w, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def old_k_lit (w0 : BitVec 32) (w1 : BitVec 32) : BitVec 32 :=
  if w1.sle w0 then
    if 0#32 == 0#32 then
      w0
    else
      w1
  else
    if 1#32 == 0#32 then
      w0
    else
      w1

def old_k_lit.Loaded (img : Mem) (base : BitVec 64) : Prop :=
  Placed img base old_k_lit.code fun _ => 0

lift_check old_k_lit

theorem old_k_lit.correct (img : Mem) (base : BitVec 64) (hl : old_k_lit.Loaded img base) (s : State)
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_k_lit w0 w1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t := by
  kernel_exact (correct_of (old_k_lit.meets hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

stave_check old_k_lit Ir.Code.fixed.at.ops.k_lit

theorem old_k_lit.joined (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_k_lit.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = old_k_lit w0 w1 ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.fixed Ir.Code.fixed.at.ops.k_lit [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U (old_k_lit w0 w1)) ∧ n = m := by
  kernel_exact (A64Stave.joined_of (old_k_lit.same W hl) [.w w0, .w w1] hp rfl ⟨h0, h1, trivial⟩).1 _ rfl

theorem old_k_lit.bytes_ir (W : Ir.World) {img : Mem} {base : BitVec 64} (hl : old_k_lit.Loaded img base) {s : State}
    (hp : Pre img base 0 s) (w0 : BitVec 32) (w1 : BitVec 32) (h0 : (gpr s 0).setWidth 32 = w0) (h1 : (gpr s 1).setWidth 32 = w1) :
    ∃ r, (∃ k t, runN k s = some t ∧ (gpr t 0).setWidth 32 = r ∧ Post 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79] s t) ∧
    ∀ m, Ir.Code.Spec W Ir.Code.fixed Ir.Code.fixed.at.ops.k_lit [A64Stave.U w0, A64Stave.U w1] m
      fun v n => v = some (A64Stave.U r) ∧ n = m :=
  ⟨_, old_k_lit.joined W hl hp w0 w1 h0 h1⟩

#print axioms old_k_lit.joined
#print axioms old_k_lit.bytes_ir

end old_k_lit

open A64Stave

refused_ir old_k_lit ir01 (Plant.arg 5 0 (.int 1 (some 3)))
refused_ir old_k_lit ir02 (Plant.arg 6 1 (.int 1 (some 3)))
refused_ir old_k_lit ir03 (Plant.op 6 (.total .ne))
refused_ir old_k_lit ir04 (Plant.term 1 Plant.turn)
refused_ir old_k_lit ir05 (Plant.term 6 (Plant.ret (.val 0)))
refused_model old_k_lit model01 (Plant.head 0 (Plant.yes Plant.swap))
refused_model old_k_lit model02 (Plant.head 0 (Plant.down 1 Plant.swap))
refused_model old_k_lit model03 (Plant.head 0 (Plant.down 1 (Plant.cnd fun c => .not c)))
refused_model old_k_lit model04 (Plant.head 0 (Plant.yes (Plant.cnd fun c => .not c)))
