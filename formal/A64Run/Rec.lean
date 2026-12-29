import A64Run.Block

set_option autoImplicit false

namespace A64Run

open A64

theorem rec_all {ι : Type} {entry : ι → BitVec 64} {Ok : ι → Nat → State → Prop} {Back : ι → State → State → Prop}
    (h : ∀ f m s, Ok f m s →
      (∀ g i t j, runN i s = some t → t.pc = entry g → j < m → Ok g j t → ∃ k u, runN k t = some u ∧ Back g t u) →
      ∃ k u, runN k s = some u ∧ Back f s u) (m : Nat) :
    ∀ f s, Ok f m s → ∃ k u, runN k s = some u ∧ Back f s u := by
  induction m using Nat.strongRecOn with
  | _ m ih => exact fun f s hs => h f m s hs fun g _ t j _ _ hj ht => ih j hj g t ht

theorem rec_stack {m j d k : Nat} (hj : j < m) (hk : k ≤ d) : k + (j + 1) * d ≤ (m + 1) * d := by
  have h1 : (j + 1) * d ≤ m * d := Nat.mul_le_mul_right d hj
  have h2 : (m + 1) * d = m * d + d := Nat.succ_mul m d
  omega

#print axioms rec_all

end A64Run
