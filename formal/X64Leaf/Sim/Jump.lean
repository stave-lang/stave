import X64Leaf.Sim.Pair

set_option autoImplicit false

namespace X64Leaf.Sim

open X64 (MemFn)
open A64Leaf (IrSymOutcome SymExpr SymEnv evalSymCond CanonIntsOk)

def JumpEnds : Prop :=
  ∀ (X : Ctx) (cuts : List CutSpec) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ao : Outcome) (io : IrSymOutcome)
    (ρ : SymEnv) (base : MemFn) (m' : Ir.Mem) (a' : X64.State) (tgt : Ir.Bid)
    (args : List (Ir.Vid × Ir.Ty × SymExpr)), io.end_ = .jump tgt args →
    LeafOk X → checkMatchPair X.rr X.M X.f X.fr cuts ci blk ao io = .ok () →
    evalSymCond ρ ao.cond = true → evalSymCond ρ io.cond = true →
    CanonIntsOk ρ ci → BlockEnv X ρ base → IrFacts X.L X.c ρ io m' → LogOk X ρ ao.state →
    MachRel ρ base (Outcome.last X ao) a' → EndAt X X.cuts ao.end_ a' →
    ∀ e, ArgVals X.T ρ args e → JumpTo X cuts ao.end_ (initState X.f tgt e m') m' a'

namespace Pair

open Pairs

theorem jump_ends (hM : MemGoal) : JumpEnds := by
  intro X cuts ci blk ao io ρ base m' a' tgt args he hX hck ha hi hci hB hF hlog hmach hend e hargs
  obtain ⟨F, hE⟩ := pair_facts hck hci ha hi (by rw [he]; exact nofun)
  have H := here_end hM F hB hF hlog hmach
  unfold checkEnds at hE
  rw [he] at hE
  dsimp only at hE
  split at hE
  · rename_i hw
    exact .dead (walk_ok (W := X.W) 64 tgt args e _ hw (find_of_args hargs))
  · rename_i cs args' hw
    obtain ⟨hg, e', hth, he'⟩ := walk_ok (W := X.W) (m := m') 64 tgt args e _ hw (find_of_args hargs)
    obtain ⟨cs0, hae, hin, hpc, h0⟩ := goals_mem hg
    rw [hae] at hend
    exact .cut cs e' hin hth (cut_here hM H hci he' (by rw [A64Leaf.eval_simpAnd, ha, hi]; rfl) hE
      (hend.2.trans hpc.symm) h0)
  · rename_i val hw
    obtain ⟨v, hv, hs⟩ := walk_ok (W := X.W) (m := m') 64 tgt args e _ hw (find_of_args hargs)
    split at hE
    · rename_i hae
      rw [hae] at hend
      exact .ret v hs (ret_here hX H hci (by rw [A64Leaf.eval_simpAnd, ha, hi]; rfl) hE hend hv)
    · cases hE
  · rename_i k site hw
    have hs := walk_ok (W := X.W) (m := m') 64 tgt args e _ hw (find_of_args hargs)
    split at hE
    · rename_i pc stub hae
      obtain ⟨h1, h2⟩ := trap_here hM H hE
      exact .trap k site hs ⟨pc, stub, hae, h1, h2⟩
    · cases hE
  · cases hE

end Pair

end X64Leaf.Sim
