import Checked.Cond

/-! # `instSem` on the ops the sources read -/

namespace Checked

section
variable {M : Module} {fn : Fn} {I : Inst}

theorem instSem_add {a b : Int} {t : Bool × Nat} (hop : I.op = .add) (ht : resInt M fn I = some t) :
    instSem M fn I [.int a, .int b] = if inR t (a + b) then .val (.int (a + b)) else .trap .overflow := by
  simp [instSem, hop, ht]

theorem instSem_sub {a b : Int} {t : Bool × Nat} (hop : I.op = .sub) (ht : resInt M fn I = some t) :
    instSem M fn I [.int a, .int b] = if inR t (a - b) then .val (.int (a - b)) else .trap .overflow := by
  simp [instSem, hop, ht]

theorem instSem_and {a b : Int} {bits : Nat} (hop : I.op = .and) (ht : resInt M fn I = some (false, bits))
    (ha : 0 ≤ a) (hb : 0 ≤ b) : instSem M fn I [.int a, .int b] = .val (.int ((a.toNat &&& b.toNat : Nat) : Int)) := by
  simp [instSem, hop, ht, ha, hb]

theorem instSem_rem {a b : Int} {bits : Nat} (hop : I.op = .rem) (ht : resInt M fn I = some (false, bits))
    (ha : 0 ≤ a) (hb : 0 < b) : instSem M fn I [.int a, .int b] = .val (.int (a % b)) := by
  have : b ≠ 0 := by omega
  simp [instSem, hop, ht, ha, hb, this]

theorem instSem_rem0 {a : Int} (hop : I.op = .rem) : instSem M fn I [.int a, .int 0] = .trap .divByZero := by
  simp [instSem, hop]

theorem instSem_shr {a k : Int} {bits : Nat} (hop : I.op = .shr) (ht : resInt M fn I = some (false, bits)) :
    instSem M fn I [.int a, .int k] =
      if 0 ≤ k ∧ k < bits then (if 0 ≤ a then .val (.int (a / 2 ^ k.toNat)) else .any) else .trap .overflow := by
  simp [instSem, hop, ht]

theorem instSem_shr_other {xs : List Val} (hop : I.op = .shr) (h : ∀ a k, xs ≠ [.int a, .int k]) :
    instSem M fn I xs = .stuck := by
  unfold instSem
  rw [hop]
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · rfl
  · cases x <;> rfl
  · cases x <;> cases y <;> first | rfl | exact absurd rfl (h _ _)
  · cases x <;> cases y <;> cases z <;> rfl

theorem instSem_cast {z : Int} {t : Bool × Nat} (hop : I.op = .cast ∨ I.op = .castWrap ∨ I.op = .castSat)
    (ht : resInt M fn I = some t) (hz : inR t z) : instSem M fn I [.int z] = .val (.int z) := by
  rcases hop with h | h | h <;> simp [instSem, h, ht, hz]

theorem instSem_sliceLen {x : Val} (hop : I.op = .sliceLen) : instSem M fn I [x] = .val (.int (lenOf x)) := by
  simp [instSem, hop]

theorem instSem_sliceMake {x : Val} {z : Int} (hop : I.op = .sliceMake) (hz : 0 ≤ z) :
    instSem M fn I [x, .int z] = .val (.slice z.toNat) := by
  simp [instSem, hop, hz]

theorem instSem_addrField {fld : Nat → Int} {k : Int} (hop : I.op = .addrField) (hk : 0 ≤ k) :
    instSem M fn I [.sref fld, .int k] = .val (.fptr fld k.toNat) := by
  simp [instSem, hop, hk]

theorem instSem_addrField_slice {n : Nat} {x : Val} (hop : I.op = .addrField) :
    instSem M fn I [.slice n, x] = .stuck := by
  simp [instSem, hop]

theorem instSem_load {fld : Nat → Int} {k : Nat} (hop : I.op = .load) (ht : (resInt M fn I).isSome = true) :
    instSem M fn I [.fptr fld k] = .val (.int (fld k)) := by
  simp [instSem, hop, ht]

theorem instSem_checkBounds {a b : Int} (hop : I.op = .checkBounds) :
    instSem M fn I [.int a, .int b] =
      if 0 ≤ a ∧ a < b then .unit else if 0 ≤ a ∧ 0 ≤ b then .trap .bounds else .any := by
  simp [instSem, hop]

end

end Checked
