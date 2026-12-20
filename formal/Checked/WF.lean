import Checked.Sem
import Checked.Cfg

/-!
# What the IR verifier establishes and the checker relies on

`WF` is a hypothesis of the soundness theorems: block 0 has no predecessor, every value has one
definition, and every use in a reachable block is dominated by that definition. The IR verifier
(`verify.stv`) checks these; wcheck does not.
-/

namespace Checked

/-- Where a value is defined: param `j` of block `b`, or instruction `i` of block `b`. -/
inductive Site where
  | param (b j : Nat)
  | inst (b i : Nat)
deriving DecidableEq

def IsDef (bs : List Block) (v : Nat) : Site → Prop
  | .param b j => b < bs.length ∧ (blockAt bs b).params[j]? = some v
  | .inst b i => b < bs.length ∧ ∃ I, (blockAt bs b).insts[i]? = some I ∧ I.res = some v

/-- The definition at `s` is available before instruction `i` of block `b` (`i` = the number
of instructions: at the terminator). -/
def DomUse (bs : List Block) : Site → Nat → Nat → Prop
  | .param d _, b, _ => Dom bs d b
  | .inst d j, b, i => (d = b ∧ j < i) ∨ (d ≠ b ∧ Dom bs d b)

def Term.opnds : Term → List Opnd
  | .br _ a => a
  | .cbr c _ ta _ fa => c :: (ta ++ fa)
  | .switch s ts => s :: ts.flatMap (·.2)
  | .ret o => o.toList
  | .unreachable => []

structure WF (bs : List Block) : Prop where
  nonempty : bs ≠ []
  noEntryPred : ∀ u, u < bs.length → 0 ∉ (blockAt bs u).term.succs
  uniqueDef : ∀ v s1 s2, IsDef bs v s1 → IsDef bs v s2 → s1 = s2
  instUse : ∀ b i I v, Reachable bs b → b < bs.length → (blockAt bs b).insts[i]? = some I →
    Opnd.val v ∈ I.args → ∃ s, IsDef bs v s ∧ DomUse bs s b i
  termUse : ∀ b v, Reachable bs b → b < bs.length → Opnd.val v ∈ (blockAt bs b).term.opnds →
    ∃ s, IsDef bs v s ∧ DomUse bs s b (blockAt bs b).insts.length

end Checked
