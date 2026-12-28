import Lean
import IrCode.Text

set_option autoImplicit false

namespace IrAudit.Claims

open Lean Meta Elab Command Term

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def results : List Name := [`Ir.Gives, `Ir.Code.Spec]

def liftConsts : List Name := [`A64Stave.Same, `A64Stave.Refined, `A64Run.Returns, `A64Stave.Endless]

def floatsOkConst : Name := `A64Stave.FloatsOk

def speaksOfRuns (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && (`Ir.Code.Must :: results).contains x.constName!).isSome

def hasLiftConst (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && liftConsts.contains x.constName!).isSome

def hasFloatsOk (e : Expr) : Bool :=
  (e.find? fun x => x.isConst && x.constName! == floatsOkConst).isSome

def pathOf (M : Ir.Module) (f : Ir.FnId) : String := ((M.head? f).map (·.path)).getD "?"

unsafe def pathText (M f : Expr) : MetaM (String × Nat) := do
  let p ← evalExpr String (mkConst ``String) (mkApp2 (mkConst ``pathOf) M f)
  let n ← evalExpr Nat (mkConst ``Nat) f
  return (p, n)

def proves (goal : Expr) (tac : TSyntax `tactic) : TermElabM Bool :=
  withoutModifyingState <| withoutErrToSorry <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := 40000 * 1000 }) <| withCurrHeartbeats <|
      tryCatchRuntimeEx
        (do
          let g ← mkFreshExprMVar goal
          let rest ← Tactic.run g.mvarId! (Tactic.withoutRecover (Tactic.evalTactic tac))
          return rest.isEmpty && !(← instantiateMVars g).hasSorry)
        fun _ => return false

partial def walk (hyps : Array Expr) (e : Expr) (k : Array Expr → Expr → TermElabM Unit) : TermElabM Unit := do
  let e ← whnfR e
  if e.isForall then
    forallTelescope e fun xs b => walk (hyps ++ xs) b k
  else if e.isAppOfArity ``And 2 then
    walk hyps e.appFn!.appArg! k
    walk hyps e.appArg! k
  else if e.isAppOfArity ``Exists 2 then
    lambdaTelescope e.appArg! fun _ b => walk hyps b k
  else if results.any (e.isAppOf ·) then
    k hyps e

partial def fixedArg (e : Expr) : MetaM Bool := do
  let e ← whnfR e
  if e.isAppOfArity ``List.cons 3 then
    if e.appFn!.appArg!.hasFVar then fixedArg e.appArg! else return true
  else if e.isAppOf ``List.nil then return false
  else return !e.hasFVar

def judge (hyps : Array Expr) (as post : Expr) : TermElabM String := do
  for h in hyps do
    if speaksOfRuns (← instantiateMVars (← inferType h)) then
      return "rests on an unproved claim about a run"
  if ← fixedArg as then return "holds only for fixed arguments"
  let says ← forallTelescopeReducing (← inferType post) fun xs _ => mkForallFVars xs (post.beta xs)
  if ← proves says (← `(tactic| (intros; first | trivial | rfl | (simp; done)))) then
    return "says nothing about the result"
  if ← proves (mkConst ``False) (← `(tactic| first | contradiction | omega | (simp_all; done))) then
    return "its hypotheses contradict each other"
  return "ok"

def oneLine (s : String) : String :=
  " ".intercalate ((s.split fun c => c.isWhitespace).toList.map (·.toString) |>.filter (· != ""))

unsafe def audit (modules : List Name) : TermElabM Unit := do
  let env ← getEnv
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless modules.contains m do continue
    for info in d.constants do
      let .thmInfo t := info | continue
      count := count + 1
      let bad := (← collectAxioms t.name).toList.filter (· ∉ allowed)
      for a in bad do IO.println s!"pdd-axiom\t{t.name}\t{a}"
      let hasRun := speaksOfRuns t.type
      let hasLift := hasLiftConst t.type
      unless hasRun || hasLift do continue
      let said := oneLine ((← ppExpr t.type).pretty (width := 100000))
      if hasRun then
        walk #[] t.type fun hyps e => do
          let args := e.getAppArgs
          let #[_, M, f, as, _, post] := args | return
          if M.hasFVar || f.hasFVar then return
          let .const model _ := M | return
          let some i := env.getModuleIdxFor? model | return
          let some home := env.header.moduleNames[i.toNat]? | return
          let (path, id) ← pathText M f
          let verdict ← if bad.isEmpty then judge hyps as post else pure "rests on an axiom outside the allowed three"
          IO.println s!"pdd-claim\t{m}\t{t.name}\t{home}\t{id}\t{path}\t{verdict}\t{said}"
      if hasLift then
        let usesFloatsOk := hasFloatsOk t.type
        let verdict := if bad.isEmpty then "ok" else "rests on an axiom outside the allowed three"
        IO.println s!"pdd-lift\t{m}\t{t.name}\t{usesFloatsOk}\t{verdict}\t{said}"
  IO.println s!"pdd-done\t{count}"

syntax (name := staveAuditClaimsCmd) "#stave_audit_claims" "[" ident,* "]" : command

@[command_elab staveAuditClaimsCmd]
unsafe def elabAuditClaims : CommandElab
  | `(#stave_audit_claims [$mods,*]) =>
    liftTermElabM (audit (mods.getElems.toList.map (·.getId)))
  | _ => throwUnsupportedSyntax

end IrAudit.Claims
