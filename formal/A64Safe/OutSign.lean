import A64Run.Tac

set_option autoImplicit false

namespace A64Safe

theorem sign_small {w : Nat} (x : BitVec w) (v : Nat) (h : 2 * x.toNat < 2 ^ w) : x.signExtend v = x.setWidth v :=
  BitVec.signExtend_eq_setWidth_of_msb_false (by rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]; cases w <;> simp_all [Nat.pow_succ] <;> omega)

end A64Safe
