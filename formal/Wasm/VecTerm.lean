import Wasm.VecType
import Wasm.VecCell

set_option autoImplicit false

namespace Wasm

inductive Term
  | arg (i : Nat)
  | const (v : BitVec 128)
  | op1 (op : VecOp) (a : Term)
  | op2 (op : VecOp) (a b : Term)
  | shift (s : Shape) (op : VecShift) (a : Term) (n : Nat)
  | select (a b c : Term)
  | shuffle (ls : List Nat) (a b : Term)
deriving DecidableEq, Repr

def Term.eval (ρ : Nat → BitVec 128) : Term → BitVec 128
  | .arg i => ρ i
  | .const v => v
  | .op1 op a => (op.ints1 (a.eval ρ)).getD 0
  | .op2 op a b => (op.ints2 (a.eval ρ) (b.eval ρ)).getD 0
  | .shift s op a n => Lanes.of s fun i => op.eval (Lanes.at_ s (a.eval ρ) i) n
  | .select a b c => (a.eval ρ &&& c.eval ρ) ||| (b.eval ρ &&& ~~~(c.eval ρ))
  | .shuffle ls a b => Vec.shuffled ls (a.eval ρ) (b.eval ρ)

def VecOp.one (op : VecOp) : Bool := (op.ints1 0).isSome
def VecOp.two (op : VecOp) : Bool := (op.ints2 0 0).isSome && (op.test 0).isNone && (op.ints1 0).isNone

theorem Term.exec_op1 {n : Nat} {op : VecOp} (hn : Vec.plainOp n = some op) (h : op.one = true) {ρ : Nat → BitVec 128}
    (a : Term) (st : List Value) (m : Memory) :
    (Vec.plain n).exec (.v128 (a.eval ρ) :: st) m = .ok (.v128 ((Term.op1 op a).eval ρ) :: st) m := by
  simp only [Vec.exec, hn]
  cases op <;> first | rfl | exact Bool.noConfusion h

theorem Term.exec_op2 {n : Nat} {op : VecOp} (hn : Vec.plainOp n = some op) (h : op.two = true) {ρ : Nat → BitVec 128}
    (a b : Term) (st : List Value) (m : Memory) :
    (Vec.plain n).exec (.v128 (b.eval ρ) :: .v128 (a.eval ρ) :: st) m = .ok (.v128 ((Term.op2 op a b).eval ρ) :: st) m := by
  simp only [Vec.exec, hn]
  cases op <;> first | rfl | exact Bool.noConfusion h

theorem Term.exec_shift {n : Nat} {s : Shape} {op : VecShift} (hn : Vec.plainOp n = some (.shift s op)) {ρ : Nat → BitVec 128}
    (a : Term) (k : BitVec 32) (st : List Value) (m : Memory) :
    (Vec.plain n).exec (.i32 k :: .v128 (a.eval ρ) :: st) m = .ok (.v128 ((Term.shift s op a k.toNat).eval ρ) :: st) m := by
  simp only [Vec.exec, hn]; rfl

theorem Term.exec_select {ρ : Nat → BitVec 128} (a b c : Term) (st : List Value) (m : Memory) :
    (Vec.plain 0x52).exec (.v128 (c.eval ρ) :: .v128 (b.eval ρ) :: .v128 (a.eval ρ) :: st) m =
      .ok (.v128 ((Term.select a b c).eval ρ) :: st) m := rfl

theorem Term.exec_shuffle {ls : List Nat} (h : Vec.lanesOk ls = true) {ρ : Nat → BitVec 128} (a b : Term) (st : List Value) (m : Memory) :
    (Vec.shuffle ls).exec (.v128 (b.eval ρ) :: .v128 (a.eval ρ) :: st) m = .ok (.v128 ((Term.shuffle ls a b).eval ρ) :: st) m := by
  simp only [Vec.exec, h, ite_true]; rfl

theorem Term.exec_const {ρ : Nat → BitVec 128} (v : BitVec 128) (st : List Value) (m : Memory) :
    (Vec.const v).exec st m = .ok (.v128 ((Term.const v).eval ρ) :: st) m := rfl

namespace VecIr

open Lanes
open Ir (LaneOp)
open Ir.Soft (El)

theorem octet_pow (s : Shape) : 256 ^ s.bytes = 2 ^ s.bits := by rw [pow8, s.octets]

theorem cell_of (s : Shape) (v : BitVec 128) {i : Nat} (hi : i < s.count) : cell s.bytes (bytesOf v) i = (at_ s v i).toNat := by
  rw [cell, lane_part s v hi, nat_bytes, octet_pow, Nat.mod_eq_of_lt (at_ s v i).isLt]

theorem row_of (s : Shape) {f : Nat → Nat} {v : BitVec 128} (h : ∀ i, i < s.count → f i = (at_ s v i).toNat) :
    row s.count s.bytes f = bytesOf v := by
  rw [← of_at s v, bytesOf_of, row, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [h i (List.mem_range.mp hi)]

section

variable {T : Ir.Types} {kr ka kb : Ir.Key} {e er : El} {s : Shape}

theorem pair1 {o : LaneOp} {f : Nat → Nat} (hf : cell1 e er o = some f) (hr : Ir.Soft.shape T kr = ⟨er, s.count⟩)
    (ha : Ir.Soft.shape T ka = ⟨e, s.count⟩) (h1 : er.bytes = s.bytes) (h2 : e.bytes = s.bytes) {a v : BitVec 128}
    (h : ∀ i, i < s.count → f (at_ s a i).toNat = (at_ s v i).toNat) :
    Ir.Soft.lane T o [kr, ka] [.bits (bytesOf a)] = .ok (bytesOf v) := by
  rw [lane_cell1 hf hr ha, h1, h2]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [cell_of s a hi, h i hi]

theorem pair2 {o : LaneOp} {f : Nat → Nat → Nat} (hf : cell2 e er o = some f) (hr : Ir.Soft.shape T kr = ⟨er, s.count⟩)
    (ha : Ir.Soft.shape T ka = ⟨e, s.count⟩) (hb : Ir.Soft.shape T kb = ⟨e, s.count⟩) (h1 : er.bytes = s.bytes)
    (h2 : e.bytes = s.bytes) {a b v : BitVec 128}
    (h : ∀ i, i < s.count → f (at_ s a i).toNat (at_ s b i).toNat = (at_ s v i).toNat) :
    Ir.Soft.lane T o [kr, ka, kb] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf v) := by
  rw [lane_cell2 hf hr ha hb, h1, h2]
  refine congrArg _ (row_of s fun i hi => ?_)
  rw [cell_of s a hi, cell_of s b hi, h i hi]

end

theorem at_bit (s : Shape) (v : BitVec 128) (i k : Nat) :
    (at_ s v i).getLsbD k = (decide (k < s.bits) && v.getLsbD (i * s.bits + k)) := get_bit _ _ _ _

theorem at_and (s : Shape) (a b : BitVec 128) (i : Nat) : at_ s (a &&& b) i = at_ s a i &&& at_ s b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [at_bit, BitVec.getLsbD_and, hk, decide_true, Bool.true_and]

theorem at_or (s : Shape) (a b : BitVec 128) (i : Nat) : at_ s (a ||| b) i = at_ s a i ||| at_ s b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [at_bit, BitVec.getLsbD_or, hk, decide_true, Bool.true_and]

theorem at_xor (s : Shape) (a b : BitVec 128) (i : Nat) : at_ s (a ^^^ b) i = at_ s a i ^^^ at_ s b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [at_bit, BitVec.getLsbD_xor, hk, decide_true, Bool.true_and]

theorem at_not (s : Shape) (a : BitVec 128) {i : Nat} (hi : i < s.count) : at_ s (~~~a) i = ~~~(at_ s a i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h : i * s.bits + k < 128 := by
    have := s.full
    have h2 : i * s.bits + s.bits ≤ s.count * s.bits := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    omega
  simp only [at_bit, BitVec.getLsbD_not, hk, h, decide_true, Bool.true_and]

theorem at_select (s : Shape) (a b c : BitVec 128) {i : Nat} (hi : i < s.count) {p : Bool} (h : at_ s c i = Vec.mask _ p) :
    at_ s ((a &&& c) ||| (b &&& ~~~c)) i = if p then at_ s a i else at_ s b i := by
  rw [at_or, at_and, at_and, at_not s c hi, h]
  cases p <;> simp [Vec.mask]

def splat (s : Shape) (x : BitVec s.bits) : BitVec 128 := of s fun _ => x

theorem at_splat (s : Shape) (x : BitVec s.bits) {i : Nat} (hi : i < s.count) : at_ s (splat s x) i = x := at_of s _ hi

end VecIr

end Wasm
