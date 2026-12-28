import Wasm.VecBytes
import Wasm.VecInt

set_option autoImplicit false

namespace Wasm.VecIr

open Ir (LaneOp TrapKind)
open Ir.Soft (El fmt)

def cell (b : Nat) (bs : List UInt8) (i : Nat) : Nat := Ir.nat ((bs.drop (i * b)).take b)

def row (n b : Nat) (f : Nat → Nat) : List UInt8 := (List.range n).flatMap fun i => Ir.bytes b (f i)

def flag (e : El) (p : Bool) : Nat := if p then 256 ^ e.bytes - 1 else 0

theorem lanes_cell (e : El) (n : Nat) (bs : List UInt8) :
    Ir.Soft.lanes ⟨e, n⟩ (.bits bs) = (List.range n).map (cell e.bytes bs) := rfl

theorem pack_row (e : El) (n : Nat) (f : Nat → Nat) : Ir.Soft.pack ⟨e, n⟩ ((List.range n).map f) = row n e.bytes f := by
  simp [Ir.Soft.pack, row, List.flatMap_map]

theorem bytes_full (b : Nat) : Ir.bytes b (256 ^ b - 1) = List.replicate b 0xff := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hp := Nat.pow_pos (n := b) (show 0 < 256 by decide)
    have h1 : (256 ^ (b + 1) - 1) / 256 = 256 ^ b - 1 := by rw [Nat.pow_succ]; omega
    have h2 : (256 ^ (b + 1) - 1) % 256 = 255 := by rw [Nat.pow_succ]; omega
    simp only [Ir.bytes, h1, ih, List.replicate_succ]
    congr 1
    apply UInt8.toNat_inj.mp
    simpa using h2

theorem bytes_none (b : Nat) : Ir.bytes b 0 = List.replicate b 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [Ir.bytes, Nat.zero_div, ih, List.replicate_succ]; rfl

theorem bytes_flag (e : El) (p : Bool) : Ir.bytes e.bytes (flag e p) = List.replicate e.bytes (if p then 0xff else 0) := by
  cases p
  · exact bytes_none _
  · exact bytes_full _

theorem flags_row (e : El) (n : Nat) (p : Nat → Bool) :
    Ir.Soft.flags ⟨e, n⟩ ((List.range n).map p) = row n e.bytes fun i => flag e (p i) := by
  simp only [Ir.Soft.flags, row, List.flatMap_map, bytes_flag]

theorem zip_range {α β γ : Type} (n : Nat) (f : Nat → α) (g : Nat → β) (h : α → β → γ) :
    ((List.range n).map f).zipWith h ((List.range n).map g) = (List.range n).map fun i => h (f i) (g i) := by
  rw [List.zipWith_map, List.zipWith_self]

theorem row_len (n b : Nat) (f : Nat → Nat) : (row n b f).length = n * b := by
  unfold row
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [bytes_len, Nat.succ_mul]

theorem row_part {n b i : Nat} (f : Nat → Nat) (hi : i < n) : ((row n b f).drop (i * b)).take b = Ir.bytes b (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : row (n + 1) b f = row n b f ++ Ir.bytes b (f n) := by simp [row, List.range_succ]
    rw [e]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · have h2 : i * b + b ≤ (row n b f).length := by rw [row_len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ih h]
    · subst h
      rw [List.drop_append_of_le_length (by rw [row_len]; exact Nat.le_refl _), List.drop_of_length_le (by rw [row_len]; exact Nat.le_refl _),
        List.nil_append, List.take_of_length_le (by rw [bytes_len]; exact Nat.le_refl _)]

theorem cell_row {n b i : Nat} (f : Nat → Nat) (hi : i < n) : cell b (row n b f) i = f i % 256 ^ b := by
  rw [cell, row_part f hi, nat_bytes]

theorem cell_lt {b i : Nat} {bs : List UInt8} : cell b bs i < 256 ^ b := by
  have h : ∀ l : List UInt8, Ir.nat l < 256 ^ l.length := by
    intro l
    induction l with
    | nil => simp [Ir.nat]
    | cons x l ih =>
      have e : Ir.nat (x :: l) = x.toNat + 256 * Ir.nat l := rfl
      have := x.toNat_lt
      rw [e, List.length_cons, Nat.pow_succ]; omega
  exact Nat.lt_of_lt_of_le (h _) (Nat.pow_le_pow_right (by decide) (by rw [List.length_take]; exact Nat.min_le_left _ _))

def or0 (r : Except TrapKind Nat) : Nat := r.toOption.getD 0

def cell1 (e r : El) : LaneOp → Option (Nat → Nat)
  | .vecNeg => some fun a => match e with | .flt w => (fmt w).flip a | _ => a
  | .vecAbs => some fun a => match e with | .flt w => a % (fmt w).sign true | _ => a
  | .vecSqrt => some fun a => match e with | .flt w => (fmt w).sqrt a | _ => a
  | .vecFloor => some fun a => match e with | .flt w => (fmt w).whole .floor a | _ => a
  | .vecCeil => some fun a => match e with | .flt w => (fmt w).whole .ceil a | _ => a
  | .vecRound => some fun a => match e with | .flt w => (fmt w).whole .round a | _ => a
  | .vecTrunc => some fun a => match e with | .flt w => (fmt w).whole .trunc a | _ => a
  | .vecAbsWrap => some fun a => match e with | .int t => t.rep (t.wrap a).natAbs | _ => a
  | .vecPopcount => some fun a => Ir.Soft.total e .popcount a 0
  | .vecClz => some fun a => Ir.Soft.total e .clz a 0
  | .vecNot => some fun a => Ir.Soft.total e .not a 0
  | .vecBswap => some fun a => Ir.Soft.total e .bswap a 0
  | .vecReverseBits => some fun a => Ir.Soft.total e .reverseBits a 0
  | .vecCast => some fun a => (Ir.Soft.convert .exact e r a).getD 0
  | .vecCastWrap => some fun a => (Ir.Soft.convert .wrap e r a).getD 0
  | .vecCastSat => some fun a => (Ir.Soft.convert .sat e r a).getD 0
  | .vecCastRound => some fun a => (Ir.Soft.convert .round e r a).getD 0
  | .maskNot => some fun a => flag r (!(a != 0))
  | .maskToVec | .maskRewiden => some fun a => flag r (a != 0)
  | _ => none

def cell2 (e r : El) : LaneOp → Option (Nat → Nat → Nat)
  | .vecAdd => some fun a b => or0 (Ir.Soft.arith e .add a b)
  | .vecSub => some fun a b => or0 (Ir.Soft.arith e .sub a b)
  | .vecMul => some fun a b => or0 (Ir.Soft.arith e .mul a b)
  | .vecDiv => some fun a b => or0 (Ir.Soft.arith e .div a b)
  | .vecCopysign => some fun a b => match e with | .flt w => (fmt w).bin .copysign a b | _ => 0
  | .vecMin => some (Ir.Soft.least e)
  | .vecMax => some (Ir.Soft.most e)
  | .vecMinNum => some fun a b => match e with | .flt w => (fmt w).bin .minNum a b | _ => 0
  | .vecMaxNum => some fun a b => match e with | .flt w => (fmt w).bin .maxNum a b | _ => 0
  | .vecMinX86 => some fun a b => if Ir.Soft.total e .lt a b != 0 then a else b
  | .vecMaxX86 => some fun a b => if Ir.Soft.total e .gt a b != 0 then a else b
  | .vecAddWrap => some (Ir.Soft.total e .addWrap)
  | .vecSubWrap => some (Ir.Soft.total e .subWrap)
  | .vecMulWrap => some (Ir.Soft.total e .mulWrap)
  | .vecAddSat => some (Ir.Soft.total e .addSat)
  | .vecSubSat => some (Ir.Soft.total e .subSat)
  | .vecMulSat => some (Ir.Soft.total e .mulSat)
  | .vecMulHi => some fun a b => match e with | .int t => t.rep (t.wrap a * t.wrap b / 2 ^ t.bits) | _ => 0
  | .vecAnd => some (Ir.Soft.total e .and)
  | .vecOr => some (Ir.Soft.total e .or)
  | .vecXor => some (Ir.Soft.total e .xor)
  | .vecAndnot => some fun a b => Ir.Soft.total e .and a (Ir.Soft.total e .not b 0)
  | .vecRotl => some (Ir.Soft.total e .rotl)
  | .vecRotr => some (Ir.Soft.total e .rotr)
  | .vecEq => some fun a b => flag r (Ir.Soft.total e .eq a b != 0)
  | .vecNe => some fun a b => flag r (Ir.Soft.total e .ne a b != 0)
  | .vecLt => some fun a b => flag r (Ir.Soft.total e .lt a b != 0)
  | .vecLe => some fun a b => flag r (Ir.Soft.total e .le a b != 0)
  | .vecGt => some fun a b => flag r (Ir.Soft.total e .gt a b != 0)
  | .vecGe => some fun a b => flag r (Ir.Soft.total e .ge a b != 0)
  | .maskAnd => some fun a b => flag r (a != 0 && b != 0)
  | .maskOr => some fun a b => flag r (a != 0 || b != 0)
  | .maskXor => some fun a b => flag r ((a != 0) != (b != 0))
  | _ => none

section

variable {T : Ir.Types} {kr ka kb kc : Ir.Key} {e er eb : El} {n : Nat}

theorem lane_cell1 {o : LaneOp} {f : Nat → Nat} (hf : cell1 e er o = some f) (hr : Ir.Soft.shape T kr = ⟨er, n⟩)
    (ha : Ir.Soft.shape T ka = ⟨e, n⟩) (a : List UInt8) :
    Ir.Soft.lane T o [kr, ka] [.bits a] = .ok (row n er.bytes fun i => f (cell e.bytes a i)) := by
  cases o <;> simp only [cell1] at hf <;> first | contradiction | skip
  all_goals
    cases hf
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, List.map_map]
    first
      | exact congrArg Except.ok (pack_row er n _)
      | exact congrArg Except.ok (flags_row er n _)

theorem lane_cell2 {o : LaneOp} {f : Nat → Nat → Nat} (hf : cell2 e er o = some f) (hr : Ir.Soft.shape T kr = ⟨er, n⟩)
    (ha : Ir.Soft.shape T ka = ⟨e, n⟩) (hb : Ir.Soft.shape T kb = ⟨e, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T o [kr, ka, kb] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => f (cell e.bytes a i) (cell e.bytes b i)) := by
  cases o <;> simp only [cell2] at hf <;> first | contradiction | skip
  all_goals
    cases hf
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, hb, lanes_cell, List.map_map,
      zip_range]
    first
      | exact congrArg Except.ok (pack_row er n _)
      | exact congrArg Except.ok (flags_row er n _)

end

end Wasm.VecIr
