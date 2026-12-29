import A64Safe.OutEnd

set_option autoImplicit false

namespace A64Safe.SignTest

theorem inside {g : BitVec 64} (hg : g.toNat + 12 < 2 ^ 64) {x : BitVec 32} (h : x.toNat ≤ 11) :
    (((g + x.signExtend 64) - g).toNat + 1 ≤ 12 ∨ False) ∧ (∀ v : BitVec 32, v.toNat < 256 → True) := by
  out_vc

theorem words {g : BitVec 64} (hg : g.toNat + 48 < 2 ^ 64) {x : BitVec 32} (h : x.toNat ≤ 11) :
    ((g + (x.signExtend 64 <<< 2)) - g).toNat + 4 ≤ 48 ∨ False := by
  out_vc

theorem one_more_no : ¬ ∀ (g : BitVec 64) (x : BitVec 32), x.toNat ≤ 12 → ((g + x.signExtend 64) - g).toNat + 1 ≤ 12 :=
  fun h => absurd (h 0#64 12#32 (by decide)) (by decide)

theorem no_bound_no : ¬ ∀ (g : BitVec 64) (x : BitVec 32), ((g + x.signExtend 64) - g).toNat + 1 ≤ 2 ^ 31 :=
  fun h => absurd (h 0#64 0xffffffff#32) (by decide)

example {g : BitVec 64} (hg : g.toNat + 12 < 2 ^ 64) {x : BitVec 32} (h : x.toNat ≤ 12) : True := by
  fail_if_success
    have : ((g + x.signExtend 64) - g).toNat + 1 ≤ 12 ∨ False := by out_vc
  trivial

example {g : BitVec 64} (hg : g.toNat + 12 < 2 ^ 64) {x : BitVec 32} (h : x.toNat ≤ 2 ^ 31) : True := by
  fail_if_success
    have : x.signExtend 64 = x.setWidth 64 := by rw [A64Safe.sign_small x 64 (by omega)]
  trivial

end A64Safe.SignTest

#print axioms A64Safe.sign_small
#print axioms A64Safe.SignTest.inside
