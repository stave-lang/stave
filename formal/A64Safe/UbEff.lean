import A64Safe.UbStep

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

def effU (w : BitVec 32) : Option Arm64.Dst :=
  match decode w with
  | some (.udiv wd rd _ _) => some (.gpr rd (is64 wd))
  | some (.sdiv wd rd _ _) => some (.gpr rd (is64 wd))
  | some (.shiftReg _ wd rd _ _) => some (.gpr rd (is64 wd))
  | _ => effOf w

theorem put_only {s : State} {w : BitVec 32} {i : Instr} {wd : Width} {rd : Reg} {v : BitVec 64} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hd : decode w = some i)
    (he : execInstr s w i = .next (advance (s.writeGpr rd wd v))) : ∃ t, runN 1 s = some t ∧ Only (.gpr rd (is64 wd)) s t := by
  refine ⟨advance (s.writeGpr rd wd v), ?_, only_gpr s rd wd v⟩
  show (next1 s).bind (runN 0) = _
  have : next1 s = some (advance (s.writeGpr rd wd v)) := by
    unfold next1
    rw [next1_word ha hw hd, he]
  rw [this]
  rfl

theorem effU_ok {w : BitVec 32} {d : Arm64.Dst} (h : effU w = some d) {s : State} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) : ∃ t, runN 1 s = some t ∧ Only d s t := by
  unfold effU at h
  split at h
  · next hd => cases h; exact put_only ha hw hd rfl
  · next hd => cases h; exact put_only ha hw hd rfl
  · next hd => cases h; exact put_only ha hw hd rfl
  · exact effOf_ok h ha hw

end A64Safe.Ub
