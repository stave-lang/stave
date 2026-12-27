import Lean

namespace A64Run

open Lean Meta Elab Tactic in
elab "kernel_rfl" : tactic => liftMetaTactic fun g => do
  let t ← whnfR (← g.getType)
  let some (_, a, _) := t.eq? | throwError "kernel_rfl: the goal is not an equation"
  g.assign (← mkEqRefl a)
  return []

open Lean Meta Elab Tactic in
elab "kernel_exact " t:term : tactic => withMainContext do
  let g ← getMainGoal
  let e ← Term.withSynthesize <| Term.elabTerm t none
  g.assign (← instantiateMVars e)
  replaceMainGoal []

open Lean Elab Term in
elab "priv_step%" x:ident : term =>
  return .const (`A64 ++ x.getId) []

open Lean Meta Elab Tactic in
elab "priv_delta " x:ident : tactic => liftMetaTactic fun g => do
  let n := `A64 ++ x.getId
  let t ← instantiateMVars (← g.getType)
  let t ← deltaExpand t (· == n)
  let t ← Core.betaReduce t
  return [← g.replaceTargetDefEq t]

end A64Run

open Lean Elab Command in
run_cmd liftCoreM <| addDecl <| .defnDecl {
  name := `A64Run.tall, levelParams := [], type := .const ``Nat [], value := .lit (.natVal 0)
  hints := .regular 1000000, safety := .safe }

namespace A64Run

def onTop {α : Type} (x : α) : α := (fun _ => x) tall

@[simp] theorem onTop_eq {α : Type} (x : α) : onTop x = x := rfl

open Lean Elab Command Term Meta in
elab "low_def " n:ident " : " t:term " := " v:term : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let type ← instantiateMVars (← elabType t)
    let value ← elabTermEnsuringType v type
    synthesizeSyntheticMVarsNoPostponing
    addAndCompile (.defnDecl {
      name, levelParams := [], type, value := ← instantiateMVars value, hints := .regular 0, safety := .safe })

end A64Run
