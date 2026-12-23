import Calls.Site

open Checked Model

namespace Calls

def CALL_IND : Nat := 55

def ValueCallAt (P : Prog) (f : Frame) (g : Nat) (ys : List Val) : Prop :=
  ∃ B I zs, P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧ I.op = .other CALL_IND ∧
    evalArgs P.fn f.env I.args = some (.fn g :: zs) ∧ (ys = zs ∨ ∃ captured, ys = zs ++ [captured])

def SentAt (P : Prog) (f : Frame) (g : Nat) (ys : List Val) : Prop := CallAt P f g ys ∨ ValueCallAt P f g ys

theorem callAt_not_value {P : Prog} {f : Frame} {g h : Nat} {ys zs : List Val} (h₁ : CallAt P f g ys) :
    ¬ ValueCallAt P f h zs := by
  obtain ⟨B, I, xs, hB, hI, _, hs⟩ := h₁
  intro ⟨B', I', _, hB', hI', hop, _⟩
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  rw [(instSem_call_inv hs).1] at hop; cases hop

end Calls
