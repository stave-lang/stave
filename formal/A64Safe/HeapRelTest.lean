import A64Safe.HeapTac
import A64Safe.HeapRel
import A64Safe.HeapOnce

set_option autoImplicit false
set_option linter.unusedVariables false

namespace A64Safe.HeapRelTest

open A64Safe.HeapTac

theorem right_back (n i : BitVec 64) (o : Nat) (h : 12 * i.toNat + o = 12 * n.toNat) (h1 : 1 ≤ i.toNat) (hb : 12 * n.toNat < 2 ^ 64) :
    o + 11 ≤ 12 * n.toNat ∧ 12 * (i - 1#64).toNat + (o + 12) = 12 * n.toNat := by heap_vc

theorem wrong_back : ¬ ∀ (n i : BitVec 64) (o : Nat), 12 * i.toNat + o = 12 * n.toNat → 12 * n.toNat < 2 ^ 64 →
    12 * (i - 1#64).toNat + (o + 12) = 12 * n.toNat := by
  intro h
  exact absurd (h 0#64 0#64 0 (by decide) (by decide)) (by decide)

example (n i : BitVec 64) (o : Nat) (h : 12 * i.toNat + o = 12 * n.toNat) (hb : 12 * n.toNat < 2 ^ 64) : True := by
  fail_if_success
    have : 12 * (i - 1#64).toNat + (o + 12) = 12 * n.toNat := by heap_vc
  trivial

theorem right_step (n i : BitVec 32) (h : i.toNat < n.toNat) : (i + 1#32).toNat ≤ n.toNat := by heap_vc

theorem wrong_step : ¬ ∀ v : BitVec 32, (v + 1#32).toNat = v.toNat + 1 := by
  intro h
  exact absurd (h (BitVec.allOnes 32)) (by decide)

example (v : BitVec 32) : True := by
  fail_if_success
    have : (v + 1#32).toNat = v.toNat + 1 := by heap_vc
  trivial

theorem right_tag (n : Nat) (h : 2 ≤ n) : A64Safe.Tag 1 0 (1 ≤ n) := by heap_vc

example (n : Nat) : True := by
  fail_if_success
    have : A64Safe.Tag 1 0 (1 ≤ n) := by heap_vc
  trivial

theorem right_stride (i n s k : Nat) (hk : i * s = k) (h : i + 1 ≤ n) : k + s ≤ n * s := by heap_vc

theorem wrong_stride : ¬ ∀ i n s k : Nat, i * s = k → i ≤ n → k + s ≤ n * s := by
  intro h
  exact absurd (h 1 1 1 1 rfl (Nat.le_refl _)) (by decide)

example (i n s k : Nat) (hk : i * s = k) (h : i ≤ n) : True := by
  fail_if_success
    have : k + s ≤ n * s := by heap_vc
  trivial

open A64 A64Run in
def pair (a : E) : Prog := .callP .x outBase [(.x, .var .x 0)] (.bind .x (.val (.lit 1)) (.callP .x outBase [(.x, a)] (.ret (.var .x 3))))

open A64 A64Run in
theorem right_once : A64Safe.Chk.once [] 1 false (pair (.var .x 0)) = .callP .x outBase [(.x, .var .x 0)] (.bind .x (.val (.lit 1)) (.bind .x (.val (.var .x 1)) (.ret (.var .x 3)))) := by decide

open A64 A64Run in
theorem wrong_once : A64Safe.Chk.once [] 1 false (pair (.bin .add (.var .x 0) (.lit 8))) = pair (.bin .add (.var .x 0) (.lit 8)) := by decide

theorem right_mid (x : BitVec 64) (h : x.toNat < 2 ^ 32) : (x &&& 4294967292#64).toNat + x.toNat % 4 = x.toNat := by heap_vc

theorem wrong_mid : ¬ ∀ x : BitVec 64, (x &&& 4294967292#64).toNat + x.toNat % 4 = x.toNat := by
  intro h
  exact absurd (h (BitVec.allOnes 64)) (by decide)

example (x : BitVec 64) : True := by
  fail_if_success
    have : (x &&& 4294967292#64).toNat + x.toNat % 4 = x.toNat := by heap_vc
  trivial

#print axioms A64Safe.HeapTac.sub_cut
#print axioms A64Safe.HeapTac.mask_cut
#print axioms right_once
#print axioms right_mid
#print axioms A64Safe.HeapTac.add_cut
#print axioms right_back
#print axioms right_step
#print axioms right_tag
#print axioms right_stride

end A64Safe.HeapRelTest
