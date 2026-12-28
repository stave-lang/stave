import Wasm.VecNan

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

theorem row_mod (s : Shape) {f : Nat → Nat} {v : BitVec 128} (h : ∀ i, i < s.count → f i % 2 ^ s.bits = (at_ s v i).toNat) :
    row s.count s.bytes f = bytesOf v := by
  rw [← row_of s (f := fun i => f i % 2 ^ s.bits) h, ← octet_pow]
  unfold row
  rw [List.flatMap_def, List.flatMap_def, map_range_congr fun i _ => (bytes_mod s.bytes (f i)).symm]

theorem at_convert (g : Bool) (v : BitVec 128) {i : Nat} (hi : i < 4) :
    at_ .b32 (((VecOp.convert g).ints1 v).getD 0) i = BitVec.ofNat Shape.b32.bits (fromInt (num g (at_ .b32 v i))) := at_of .b32 _ hi

theorem at_truncSat (g : Bool) (v : BitVec 128) {i : Nat} (hi : i < 4) :
    at_ .b32 (((VecOp.truncSat g).ints1 v).getD 0) i = truncTo g (at_ .b32 v i).toNat := at_of .b32 _ hi

section

variable {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {st : List Value} {m : Memory}

theorem castF_sound {o : LaneOp} (ho : o = .vecCast ∨ o = .vecCastRound) (hr : Ir.Soft.shape T kr = ⟨fltEl .f32, 4⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g .b32, 4⟩) (a : BitVec 128) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (bytesOf ((Term.op1 (.convert g) (.arg 0)).eval (two a a))) := by
  have hb : (laneTy g .b32).bytes = 4 := laneTy_bytes g .b32
  rcases ho with rfl | rfl
  all_goals
    rw [lane_cell1 rfl hr hk, hb]
    refine congrArg _ (row_mod .b32 fun i hi => ?_)
    rw [show ((Term.op1 (.convert g) (.arg 0)).eval (two a a)) = ((VecOp.convert g).ints1 a).getD 0 from rfl, at_convert g a hi, BitVec.toNat_ofNat,
      show cell 4 (bytesOf a) i = (at_ .b32 a i).toNat from cell_of .b32 a hi]
    show Ir.Soft.Fmt.round _ _ _ _ % _ = _
    rw [wrap_num (Shape.pos .b32) g]
    rfl

theorem trunc_none {f : Ir.Soft.Fmt} {x : Nat} {n : Bool} {q : Nat} {e : Int} (h : f.read x = .fin n q e) : f.trunc? x ≠ none := by
  unfold Ir.Soft.Fmt.trunc?
  rw [h]
  dsimp only
  split <;> simp

theorem truncTo_ir (g : Bool) (x : Nat) :
    (Ir.Soft.convert .sat (fltEl .f32) (laneTy g .b32) x).getD 0 = (truncTo g x).toNat := by
  have hc : ∀ z : Int, (tyOf g 32).rep ((tyOf g 32).clamp z) = (if g then Vec.satS 32 z else Vec.satU 32 z).toNat := by
    intro z
    rw [rep_eq]
    cases g <;> rfl
  have hl : (tyOf g 32).clamp (-(2 ^ 64)) = (tyOf g 32).lo := by cases g <;> decide
  have hh : (tyOf g 32).clamp (2 ^ 64) = (tyOf g 32).hi := by cases g <;> decide
  unfold truncTo Ir.Soft.convert
  simp only [fltEl, laneTy, FltTy.width, Shape.bits]
  cases hr : (Ir.Soft.fmt .f32).read x with
  | nan =>
    have ht : (Ir.Soft.fmt .f32).trunc? x = none := by unfold Ir.Soft.Fmt.trunc?; rw [hr]
    rw [ht]; rfl
  | inf n =>
    have ht : (Ir.Soft.fmt .f32).trunc? x = none := by unfold Ir.Soft.Fmt.trunc?; rw [hr]
    rw [ht]
    cases n
    · simp only [Bool.false_eq_true, ite_false]
      rw [← hc, hh]; rfl
    · simp only [ite_true]
      rw [← hc, hl]; rfl
  | fin n q e =>
    cases ht : (Ir.Soft.fmt .f32).trunc? x with
    | none => exact absurd ht (trunc_none hr)
    | some p =>
      obtain ⟨z, w⟩ := p
      dsimp only
      rw [← hc]; rfl

theorem castSat_sound (hr : Ir.Soft.shape T kr = ⟨laneTy g .b32, 4⟩) (hk : Ir.Soft.shape T k = ⟨fltEl .f32, 4⟩) (a : BitVec 128) :
    Ir.Soft.lane T .vecCastSat [kr, k] [.bits (bytesOf a)] = .ok (bytesOf ((Term.op1 (.truncSat g) (.arg 0)).eval (two a a))) := by
  refine pair1 (s := .b32) rfl hr hk (laneTy_bytes g .b32) rfl fun i hi => ?_
  rw [truncTo_ir]
  exact congrArg _ (at_truncSat g a hi).symm

theorem nan_wide (x : Nat) (h : (Ir.Soft.fmt .f32).isNan x = true) :
    (Ir.Soft.fmt .f64).isNan ((Ir.Soft.fmt .f32).convert (Ir.Soft.fmt .f64) x) = true := by
  unfold Ir.Soft.Fmt.convert
  rw [(nan_read _ _).mp h]
  dsimp only
  rw [ite_eq_right (by decide), ite_eq_left (show (Ir.Soft.fmt .f32).mant ≤ (Ir.Soft.fmt .f64).mant by decide)]
  apply nan_quiet _ (by decide)
  have h1 := Nat.mod_lt x (Nat.two_pow_pos (Ir.Soft.fmt .f32).mant)
  have e1 : (Ir.Soft.fmt .f32).mant = 23 := rfl
  have e2 : (Ir.Soft.fmt .f64).mant = 52 := rfl
  have e3 : (Ir.Soft.fmt .f64).ebits = 11 := rfl
  have e4 : (Ir.Soft.fmt .f64).full = 2047 := by decide
  rw [e1] at h1
  rw [e1, e2, e3, e4]
  cases (Ir.Soft.fmt .f32).neg? x
  · rw [show (Ir.Soft.fmt .f64).inf false = 2047 * 2 ^ 52 by decide]
    omega
  · rw [show (Ir.Soft.fmt .f64).inf true = 2 ^ 63 + 2047 * 2 ^ 52 by decide]
    omega

theorem promote_gives (a : BitVec 128) :
    Gives (VecOp.promote.exec (.v128 a :: st) m) st m fun r => ∀ i, i < 2 →
      Near .f64 ((Ir.Soft.fmt .f32).convert (Ir.Soft.fmt .f64) (at_ .b32 a i).toNat) (at_ .b64 r i).toNat := by
  refine (picked_gives .f64 (fun i => VecOp.exec.promoted (at_ .b32 a i).toNat) st m).imp fun r h i hi => ?_
  have e := h i hi
  unfold VecOp.exec.promoted VecOp.exec.turn at e
  split at e
  · rename_i hn
    refine .inr ⟨nan_wide _ hn, ?_⟩
    split at e
    · simp only [Pick.allows, canonNan, Bool.and_eq_true] at e; exact e.1
    · simp only [Pick.allows, quietNan, Bool.and_eq_true] at e; exact e.1
  · exact near_exact e

theorem widenF_sound (hr : Ir.Soft.shape T kr = ⟨fltEl .f64, 2⟩) (hk : Ir.Soft.shape T k = ⟨fltEl .f32, 4⟩) (a : BitVec 128) :
    Gives (VecOp.promote.exec (.v128 a :: st) m) st m (FltRow .f64 (Ir.Soft.lane T .vecWidenLo [kr, k] [.bits (bytesOf a)])) := by
  refine (promote_gives a).imp fun r h => ⟨_, lane_widenLo (n := 2) hr hk _, fun i hi => ?_⟩
  have hi2 : i < 2 := hi
  rw [show cell (fltEl .f32).bytes (bytesOf a) i = (at_ .b32 a i).toNat from cell_of .b32 a (show i < 4 by omega)]
  exact h i hi

theorem widenHiF_sound (hr : Ir.Soft.shape T kr = ⟨fltEl .f64, 2⟩) (hk : Ir.Soft.shape T k = ⟨fltEl .f32, 4⟩) (a : BitVec 128) :
    Gives (VecOp.promote.exec (.v128 ((Term.shuffle (octets .b64 [1, 0]) (.arg 0) (.arg 0)).eval (two a a)) :: st) m) st m
      (FltRow .f64 (Ir.Soft.lane T .vecWidenHi [kr, k] [.bits (bytesOf a)])) := by
  refine (promote_gives _).imp fun r h => ⟨_, lane_widenHi (n := 2) hr hk _, fun i hi => ?_⟩
  have hi2 : i < 2 := hi
  have e := h i hi2
  rw [show cell (fltEl .f32).bytes (bytesOf a) (2 + i) = (at_ .b32 a (2 + i)).toNat from cell_of .b32 a (show 2 + i < 4 by omega)]
  have hg : groups .b32 (octets .b64 [1, 0]) [2, 3, 0, 1] = true := by decide
  have hs := at_shuffled hg a a (show i < Shape.b32.count from by show i < 4; omega)
  have hl : [2, 3, 0, 1].getD i 0 = 2 + i := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  rw [hl, ite_eq_left (show 2 + i < Shape.b32.count from by show 2 + i < 4; omega)] at hs
  rw [← hs]
  exact e

end

end Wasm.VecIr
