import IrCode.Arith
import Checked.Check
set_option autoImplicit false

namespace Ir.Code

open Checked (W128 Node ValOff Goal)

def num (n : Nat) : Val := .int (n : Int)
def node (n : Node) : Val := .agg [num n.k, num n.a, num n.b]
def valOff (v : ValOff) : Val := .agg [node v.n, w128 v.k]
def goal (g : Goal) : Val := .agg [node g.a, node g.b, w128 g.w]
def result {α : Type} (f : α → Val) : Except Nat α → Val
  | .ok a => .enm 0 [f a]
  | .error e => .enm 1 [num e]

section
variable {W : World} {m : Mem} {K : Post} {ty : Option Ty}

theorem int_width.spec (c : Nat) : Spec W wcheck wcheck.at.int_width [num c] m
    fun v n => v = some (num (W128.intWidth c)) ∧ n = m := by
  ir_open wcheck.int_width 10
  ir_eval [num]
  simp only [W128.intWidth, beq_iff_eq, beq_eq_false_iff_ne, ne_eq, Option.some.injEq, Val.int.injEq]
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩⟩
  · rw [ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem shl_one_pos {k : UInt64} (h : k.toNat < 64) : (1 : UInt64) ≤ 1 <<< k := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq]
  have : 2 ^ k.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  rw [Nat.mod_eq_of_lt (by simpa using this)]
  have : 0 < 1 * 2 ^ k.toNat := by simpa using Nat.two_pow_pos k.toNat
  exact this

theorem ofNat_small {n : Nat} (h : n < 64) : (UInt64.ofNat n).toNat < 64 := by
  rw [UInt64.toNat_ofNat']
  omega

theorem int_range.spec (s : Bool) (b : Nat) (hs : s = true → 1 ≤ b ∧ b ≤ 64) (hb : b < 2 ^ 32) :
    Spec W wcheck wcheck.at.int_range [.bool s, num b] m
    fun v n => v = some (.agg [w128 (W128.intRange s b).1, w128 (W128.intRange s b).2]) ∧ n = m := by
  ir_open wcheck.int_range 10
  cases s with
  | false =>
    by_cases h : 64 ≤ b
    · have h1 : (64 : Int) ≤ b := by omega
      ir_eval [num, h1, decide_true]
      rw [W128.intRange, ite_eq_left (by rfl), ite_eq_left h]
      rfl
    · have h1 : ¬ (64 : Int) ≤ b := by omega
      have h2 := ofNat_small (Nat.lt_of_not_le h)
      ir_eval [num, h1, decide_false, h2, shl_one_pos h2]
      rw [W128.intRange, ite_eq_left (by rfl), ite_eq_right h]
      rfl
  | true =>
    obtain ⟨h1, h2⟩ := hs rfl
    have h3 : (1 : Int) ≤ b := by omega
    have h4 : (b : Int) - 1 = ((b - 1 : Nat) : Int) := by omega
    have h6 : ((b - 1 : Nat) : Int) < 4294967296 := by omega
    have h5 := ofNat_small (show b - 1 < 64 by omega)
    ir_eval [num, h3, h4, h5, h6, shl_one_pos h5, ↓w_neg_raw.call]
    rfl

theorem node_eq.spec (x y : Node) : Spec W wcheck wcheck.at.node_eq [node x, node y] m
    fun v n => v = some (.bool (x == y)) ∧ n = m := by
  ir_open wcheck.node_eq 10
  ir_eval [num, node]
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  have e : ((⟨a, b, c⟩ : Node) == ⟨d, e, f⟩) = (((a : Int) == d) && ((b : Int) == e) && ((c : Int) == f)) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, Node.mk.injEq, Bool.and_eq_true]
    omega
  rw [e]
  refine ⟨fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun h => ?_⟩ <;> simp [*]

theorem node_val.spec (v : Nat) : Spec W wcheck wcheck.at.node_val [num v] m
    fun r n => r = some (node (Checked.nodeVal v)) ∧ n = m := by
  ir_open wcheck.node_val 10
  ir_eval [num, node]
  rfl

theorem node_len.spec (v : Nat) : Spec W wcheck wcheck.at.node_len [num v] m
    fun r n => r = some (node (Checked.nodeLen v)) ∧ n = m := by
  ir_open wcheck.node_len 10
  ir_eval [num, node]
  rfl

theorem int_range.call {s : Bool} {b : Nat} (hs : s = true → 1 ≤ b ∧ b ≤ 64) (hb : b < 2 ^ 32)
    (h : Fn.gives wcheck.int_range ty = true) : Callee W wcheck ty wcheck.at.int_range [.bool s, .int b] m K ↔
      K (some (.agg [w128 (W128.intRange s b).1, w128 (W128.intRange s b).2])) m :=
  Callee.iff (int_range.spec s b hs hb) rfl rfl (by ir_fits [wcheck.int_range, fn, hb]) h

theorem w_fits.spec (s : Bool) (b : Nat) (c : W128) (hs : s = true → 1 ≤ b ∧ b ≤ 64) (hb : b < 2 ^ 32) :
    Spec W wcheck wcheck.at.w_fits [.bool s, num b, w128 c] m
    fun v n => v = some (.bool (W128.fits s b c)) ∧ n = m := by
  ir_open wcheck.w_fits 10
  ir_eval [num, ↓int_range.call hs hb, ↓w_lt.call]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> unfold W128.fits <;> dsimp only <;> rw [h] <;> rfl

end

end Ir.Code
