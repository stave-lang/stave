import Wasm.VecEmit

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {T : Ir.Types} {kr k : Ir.Key} {g h : Bool}

def pairsWide (g : Bool) (a : Term) : Term :=
  .op2 (.bin .b64 .add) (.op1 (.extend .b32 false g) (.shuffle [0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11] a a))
    (.op1 (.extend .b32 false g) (.shuffle [4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15] a a))

theorem evens (a : BitVec 128) {i : Nat} (hi : i < 2) : at_ .b32 (Vec.shuffled [0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11] a a) i = at_ .b32 a (2 * i) := by
  have q := at_shuffled (s := .b32) (L := [0, 2, 0, 2]) (ls := [0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11]) (by decide) a a (show i < 4 by omega)
  rw [q]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

theorem odds (a : BitVec 128) {i : Nat} (hi : i < 2) : at_ .b32 (Vec.shuffled [4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15] a a) i = at_ .b32 a (2 * i + 1) := by
  have q := at_shuffled (s := .b32) (L := [1, 3, 1, 3]) (ls := [4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15]) (by decide) a a (show i < 4 by omega)
  rw [q]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl

theorem both_add {w : Nat} {a b c d : BitVec w} (h1 : a = c) (h2 : b = d) : a + b = c + d := by rw [h1, h2]

theorem addPairs32_sound (hr : Ir.Soft.shape T kr = ⟨laneTy h .b64, 2⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g .b32, 4⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecAddPairs [kr, k] [.bits (bytesOf a)] = .ok (bytesOf ((pairsWide g (.arg 0)).eval (two a a))) := by
  rw [lane_addPairs (n := 2) hr hk, laneTy_bytes, laneTy_bytes]
  refine congrArg _ (row_of .b64 fun i hi => ?_)
  have hi2 : i < 2 := hi
  unfold pairsWide
  rw [at_bin .b64 .add _ _ _ hi]
  have e1 := at_extend .b32 false g (two a a) (.shuffle [0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11] (.arg 0) (.arg 0)) (j := i) hi
  have e2 := at_extend .b32 false g (two a a) (.shuffle [4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15] (.arg 0) (.arg 0)) (j := i) hi
  have f1 : at_ .b32 ((Term.shuffle [0, 1, 2, 3, 8, 9, 10, 11, 0, 1, 2, 3, 8, 9, 10, 11] (.arg 0) (.arg 0)).eval (two a a)) (i + if false = true then Shape.b32.wide.count else 0) = at_ .b32 a (2 * i) := evens a hi2
  have f2 : at_ .b32 ((Term.shuffle [4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15] (.arg 0) (.arg 0)).eval (two a a)) (i + if false = true then Shape.b32.wide.count else 0) = at_ .b32 a (2 * i + 1) := odds a hi2
  rw [f1] at e1
  rw [f2] at e2
  rw [cell_of .b32 a (show 2 * i < 4 by omega), cell_of .b32 a (show 2 * i + 1 < 4 by omega), wide_num, wide_num, put_wide h, BitVec.ofInt_add]
  refine congrArg BitVec.toNat ?_
  refine Eq.trans ?_ (both_add e1 e2).symm
  exact (both_add (ext_ofInt g 64 _ (.inr (by decide))) (ext_ofInt g 64 _ (.inr (by decide)))).symm

theorem pairsWide_coded (g : Bool) : (pairsWide g (.arg 0)).coded = true := by cases g <;> decide +kernel

end

end Wasm.VecIr
