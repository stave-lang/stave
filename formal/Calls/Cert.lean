import Checked.Examples
import Model

open Checked Model

namespace Calls

theorem checked_copy_ignores_inferred_rows (M : Module) (p : FnPlan) (fn : Fn) (a b c : List Nat) :
    checkedCopy M { p with entryChecks := a, entryJumps := b, entryCalls := c } fn = checkedCopy M p fn := rfl

section Certificates

def termOn (args : List Val) (k i : Nat) : Int :=
  if k = TM_PARAM then (match args[i]? with | some (.int z) => z | _ => 0)
  else if k = TM_LENPARAM then (match args[i]? with | some x => (lenOf x : Int) | none => 0)
  else 0

def RowOn (args : List Val) (r : SumRow) : Prop := termOn args r.ak r.ai - termOn args r.bk r.bi ≤ r.w.toInt

structure FnCert where
  w : FnWitness
  inferred : List SumRow := []
  inside : List CheckRow := []
  calls : List CpRow := []
  insideCalls : List CpRow := []

def FnCert.full (c : FnCert) : FnWitness := { c.w with pre := c.w.pre ++ c.inferred }

def certOf (cs : List FnCert) (g : Nat) : Option FnCert := cs.find? (fun c => c.w.func = g)

def callMeets (M : Module) (cs : List FnCert) (cx : Cx) (w : FnWitness) (r : CpRow) (prev : Option Nat) : E Unit := do
  chk (Cx.prevOk prev r.inst) RJ_CALL
  match cx.directCall r.inst, cx.fl[r.inst]? with
  | some (g, args, _), some (bk, _, _) => do
    chk (cx.encloses bk bk && (progAt M g).isSome) RJ_CALL
    let some callee := certOf cs g | .error RJ_CALL
    chk (r.rn == callee.full.pre.length && r.rlo + r.rn ≤ w.cg.length) RJ_CALL
    let _ ← (List.range r.rn).mapM (fun p => do
      let some cg := w.cg[r.rlo + p]? | .error RJ_CALL
      let goal ← cx.preGoal callee.full true g args p
      cx.proves w goal cg.lo cg.n bk r.inst)
    .ok ()
  | _, _ => .error RJ_CALL

def certPlan (M : Module) (cs : List FnCert) (c : FnCert) : E FnPlan := do
  chk (c.w.cp.isEmpty && c.w.cr.isEmpty) RJ_CALL
  let out ← checkFunc M c.w
  let cx ← newCx M c.w
  let ax : Cx := { cx with assume := true }
  let _ ← (List.range c.full.pre.length).mapM (fun k => cx.preGoal c.full false 0 [] k)
  let es ← Cx.rows (·.inst) (fun r p => ax.checkRow c.full r p) c.w.ent none
  let js ← Cx.rows (·.inst) (fun r p => ax.checkRow c.full r p) c.inside none
  let _ ← Cx.rows (·.inst) (fun r p => callMeets M cs cx c.full r p) c.calls none
  let _ ← Cx.rows (·.inst) (fun r p => callMeets M cs ax c.full r p) c.insideCalls none
  .ok { checks := out.insts, jumps := out.jumps, calls := c.calls.map (·.inst),
        entryChecks := out.entry ++ c.inside.map (·.inst), entryJumps := (es ++ js).filterMap id,
        entryCalls := c.insideCalls.map (·.inst) }

def pactOf (cs : List FnCert) (g : Nat) : Pact :=
  match certOf cs g with
  | some c => { pre := fun args => ∀ r ∈ c.full.pre, RowOn args r }
  | none => {}

def Accepted (M : Module) (cs : List FnCert) (pl : Plan) : Prop :=
  ∀ g, match certOf cs g with
    | some c => certPlan M cs c = .ok (pl g)
    | none => pl g = {}

end Certificates

end Calls
