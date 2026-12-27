import X64Leaf.Sim.Pair

set_option autoImplicit false

namespace X64Leaf.Sim

open X64 (MemFn)
open A64Leaf (IrSymOutcome SymExpr SymEnv evalSymCond CanonIntsOk)

def JumpEnd (X : Ctx) (ρ : SymEnv) (ae : OutcomeEnd) (tgt : Ir.Bid) (args : List (Ir.Vid × Ir.Ty × SymExpr))
    (m' : Ir.Mem) (a' : X64.State) : Prop :=
  (∃ cs, ae = .atCut cs ∧ ∀ e, ArgVals X.T ρ args e →
    ∃ e', Through X.W X.M (initState X.f tgt e m') (initState X.f cs.blk e' m') ∧
      CutRelX64 X.T X.L X.c X.f cs X.a0 (initState X.f cs.blk e' m') a') ∨
  ∀ e, ArgVals X.T ρ args e → Dead X.W X.M (initState X.f tgt e m')

def JumpEnds : Prop :=
  ∀ (X : Ctx) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ao : Outcome) (io : IrSymOutcome)
    (ρ : SymEnv) (base : MemFn) (m' : Ir.Mem) (a' : X64.State) (tgt : Ir.Bid)
    (args : List (Ir.Vid × Ir.Ty × SymExpr)), io.end_ = .jump tgt args →
    LeafOk X → checkMatchPair X.M X.f X.fr ci blk ao io = .ok () →
    evalSymCond ρ ao.cond = true → evalSymCond ρ io.cond = true →
    CanonIntsOk ρ ci → BlockEnv X ρ base → IrFacts X.L X.c ρ io m' → LogOk X ρ ao.state →
    MachRel ρ base (Outcome.last X ao) a' → EndAt X X.cuts ao.end_ a' → JumpEnd X ρ ao.end_ tgt args m' a'

namespace Pair

open Pairs

theorem jump_ends (hM : MemGoal) : JumpEnds := by
  intro X ci blk ao io ρ base m' a' tgt args he hX hck ha hi hci hB hF hlog hmach hend
  obtain ⟨F, hE⟩ := pair_facts hck hci ha hi (by rw [he]; exact nofun)
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := last_same X ao
  have hkept := hM.keep X ρ base ao.state.writes hB hlog.writes
  have hcount := count_eq (ρ := ρ) F hF.all
  have hmemeq : a'.mem = applySymWrites ρ base ao.state.writes := by rw [hmach.mem, l2]
  have hmem : MemRel X.L X.c m' a'.mem := by
    rw [hmemeq]
    exact mem_rel_of hF.ok hF.disjoint hF.text hF.agree hkept.code hkept.frame
      (fun x hx => by rw [← hcount]; exact hkept.off x hx)
  let ss : SymState := { ao.state with pc := a'.rip }
  have H : Here X ρ base ss m' a' := by
    refine ⟨hB, ⟨rfl, ?_, ?_, ?_, hmemeq, ?_⟩, ⟨hlog.writes, hlog.reads⟩, hmem⟩
    · intro r; have := hmach.regs r; rw [l1] at this; exact this
    · intro r; have := hmach.xmm r; rw [l4] at this; exact this
    · have := hmach.flags; rw [l5] at this; exact this
    · have := hmach.memId; rw [l6, l2] at this; exact this
  unfold checkEnds at hE
  rw [he] at hE
  dsimp only at hE
  split at hE
  · rename_i hw
    exact .inr (fun e hargs => walk_ok (W := X.W) 64 tgt args e _ hw (find_of_args hargs))
  · rename_i args' hw
    split at hE
    · rename_i cs hae
      rw [hae] at hw hend
      refine .inl ⟨cs, hae, fun e hargs => ?_⟩
      obtain ⟨b, hb, e', hth, he'⟩ := walk_ok (W := X.W) (m := m') 64 tgt args e _ hw (find_of_args hargs)
      have h0 : cs.blk ≠ 0 := by
        intro h0; simp only [goalOf, h0, ite_true] at hb; cases hb
      simp only [goalOf, h0, ite_false, Option.some.injEq] at hb
      subst hb
      exact ⟨e', hth, cut_here (ss := ss) hM H hci he' hE hend.2 h0⟩
    · cases hE
  · cases hE

end Pair

end X64Leaf.Sim
