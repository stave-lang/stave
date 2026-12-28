import Wasm.Binary
import Wasm.Valid

set_option autoImplicit false

namespace Wasm

def Module.load (b : ByteArray) : Except Fault Module :=
  match Module.read b with
  | .error e => .error e
  | .ok M =>
    if M.write.toArray = b.data then
      if M.fits = true then
        match M.invalid? with
        | none => .ok M
        | some w => .error ⟨0, w⟩
      else .error ⟨0, "a number or a list that is too large"⟩
    else .error ⟨0, "a number, a section or a name that is not written in the shortest way"⟩

theorem Module.load_ok {b : ByteArray} {M : Module} (h : Module.load b = .ok M) : b = ⟨M.write.toArray⟩ ∧ M.fits = true ∧ M.valid = true := by
  unfold Module.load at h
  split at h
  · cases h
  · split at h
    · rename_i hb
      split at h
      · rename_i hf
        split at h
        · rename_i hv
          cases h
          exact ⟨ByteArray.ext hb.symm, hf, by unfold Module.valid; rw [hv]; rfl⟩
        · cases h
      · cases h
    · cases h

theorem Module.load_write {M : Module} (hf : M.fits = true) (hv : M.valid = true) : Module.load ⟨M.write.toArray⟩ = .ok M := by
  unfold Module.load
  rw [Module.read_write hf]
  have hn : M.invalid? = none := by
    unfold Module.valid at hv
    exact Option.isNone_iff_eq_none.mp hv
  simp only [ite_true, hf]
  split
  · rfl
  · rename_i w e; rw [hn] at e; cases e

theorem Module.load_only {b : ByteArray} {M N : Module} (h : Module.load b = .ok M) (hf : N.fits = true) (hb : b = ⟨N.write.toArray⟩) : N = M := by
  have hm := Module.load_ok h
  have := Module.read_write hf
  rw [← hb, hm.1, Module.read_write hm.2.1] at this
  cases this
  rfl

theorem Module.load_inj {b c : ByteArray} {M : Module} (hb : Module.load b = .ok M) (hc : Module.load c = .ok M) : b = c :=
  (Module.load_ok hb).1.trans (Module.load_ok hc).1.symm

end Wasm
