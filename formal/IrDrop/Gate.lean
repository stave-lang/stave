import IrGate.Stages
import IrDrop.Hint
set_option autoImplicit false

namespace Ir.Drop

theorem irproof_dropped {ts : List ByteArray} {r : Report} (h : Gate.run Gate.wellCheck Gate.stages ts = .ok r) (hr : r.refused = [])
    (W : World) : ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ rows, rowFlaw ((I :: Ms).getLast (by simp)) rows = none →
      Placing W ((I :: Ms).getLast (by simp)) rows →
      RefinesOn (Kept ((I :: Ms).getLast (by simp)) (left ((I :: Ms).getLast (by simp)) rows)) W I
        (left ((I :: Ms).getLast (by simp)) rows) := by
  obtain ⟨I, Ms, h1, h2⟩ := Gate.irproof_whole h hr W
  exact ⟨I, Ms, h1, fun rows k hw => (rowFlaw_cut k).1.after ((rowFlaw_cut k).1.placed hw) h2⟩

theorem irproof_judged {ts : List ByteArray} {r : Report} (h : Gate.run Gate.wellCheck Gate.stages ts = .ok r) (hr : r.refused = [])
    (W : World) : ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ text map rows, judge ((I :: Ms).getLast (by simp)) text map = .ok rows →
      Placing W ((I :: Ms).getLast (by simp)) rows →
      RefinesOn (Kept ((I :: Ms).getLast (by simp)) (left ((I :: Ms).getLast (by simp)) rows)) W I
        (left ((I :: Ms).getLast (by simp)) rows) := by
  obtain ⟨I, Ms, h1, h2⟩ := irproof_dropped h hr W
  exact ⟨I, Ms, h1, fun _ _ rows k => h2 rows (judge_right k)⟩

end Ir.Drop
