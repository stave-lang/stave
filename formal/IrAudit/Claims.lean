import IrAudit.Links
import IrCode.Must

set_option autoImplicit false

namespace IrAudit.Claims

open Lean Meta Elab Command Term

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def resultConsts : List Name := [``Ir.Gives, ``Ir.Code.Spec]

def runConsts : List Name := [``Ir.step, `A64.step, `A64Run.step]

def liftConsts : List Name := [`A64Stave.Same, `A64Stave.Refined, `A64Run.Returns, `A64Stave.Endless]

def floatsOkConst : Name := `A64Stave.FloatsOk

def inside (env : Environment) (c : Name) : List Name :=
  match env.find? c with
  | some (.defnInfo v) => v.value.getUsedConstants.toList
  | some (.inductInfo v) => v.ctors.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants.toList)).getD []
  | _ => []

partial def search (env : Environment) (aims : List Name) : List Name → NameSet → Option NameSet
  | [], seen => some seen
  | c :: cs, seen =>
    if aims.contains c then none
    else if seen.contains c then search env aims cs seen
    else search env aims (inside env c ++ cs) (seen.insert c)

structure Aim where
  names : List Name
  clean : IO.Ref NameSet

def Aim.of (names : List Name) : BaseIO Aim := return ⟨names, ← IO.mkRef {}⟩

def Aim.reached (a : Aim) (e : Expr) : MetaM Bool := do
  match search (← getEnv) a.names e.getUsedConstants.toList (← a.clean.get) with
  | some seen => a.clean.set seen; return false
  | none => return true

structure Setting where
  roots : List Name
  results : Aim
  runs : Aim
  lifts : Aim
  floats : Aim

def Setting.of (modules : List Name) : BaseIO Setting :=
  return ⟨modules.map (·.getRoot), ← Aim.of resultConsts, ← Aim.of runConsts, ← Aim.of liftConsts, ← Aim.of [floatsOkConst]⟩

def Setting.owns (S : Setting) (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => ((env.header.moduleNames[i.toNat]?).map fun m => S.roots.contains m.getRoot).getD false
  | none => env.contains c

partial def codomain : Expr → Expr
  | .forallE _ _ b _ => codomain b
  | .mdata _ e => codomain e
  | e => e

def Setting.opens (S : Setting) (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo v) => S.owns env c && ((codomain v.type).isProp || (codomain v.type).isConstOf ``Bool)
  | _ => false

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

partial def walk (S : Setting) (hyps picked : Array Expr) (e : Expr) (k : Array Expr → Array Expr → Expr → TermElabM Unit) :
    TermElabM Unit := do
  let e ← whnfR e
  if e.isForall then
    forallTelescope e fun xs b => walk S (hyps ++ xs) picked b k
  else if e.isAppOfArity ``And 2 then
    walk S hyps picked e.appFn!.appArg! k
    walk S hyps picked e.appArg! k
  else if e.isAppOfArity ``Exists 2 then
    withLocalDeclD `x e.appFn!.appArg! fun x => walk S hyps (picked.push x) (e.appArg!.beta #[x]) k
  else
    match e.getAppFn with
    | .const c _ =>
      if S.opens (← getEnv) c then
        match ← unfoldDefinition? e with
        | some e => walk S hyps picked e k
        | none => k hyps picked e
      else k hyps picked e
    | _ => k hyps picked e

partial def facts (S : Setting) (h t : Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  let t := (← deltaExpand t (S.opens env)).consumeMData.headBeta
  if t.isAppOfArity ``And 2 then
    return (← facts S (.proj ``And 0 h) t.appFn!.appArg!) ++ (← facts S (.proj ``And 1 h) t.appArg!)
  if let .const c _ := t.getAppFn then
    if S.owns env c then
      if let some info := getStructureInfo? env c then
        let mut all := #[]
        for i in [0:info.fieldNames.size] do
          let p := .proj c i h
          all := all ++ (← facts S p (← inferType p))
        return all
  return #[t]

partial def equation (t : Expr) : Option (Expr × Expr) :=
  match t.eq? with
  | some (_, a, b) =>
    if b.isConstOf ``Bool.true && a.isAppOfArity ``BEq.beq 4 then some (a.getArg! 2, a.getArg! 3)
    else if b.isConstOf ``Bool.true && a.isAppOfArity ``Decidable.decide 2 then equation (a.getArg! 0)
    else some (a, b)
  | none => none

partial def elements (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.cons 3 then
    return #[Links.decoded e.appFn!.appArg!] ++ (← elements e.appArg!)
  return #[]

partial def fixedArg (e : Expr) : MetaM Bool := do
  let e ← whnfR e
  if e.isAppOfArity ``List.cons 3 then
    if e.appFn!.appArg!.hasFVar then fixedArg e.appArg! else return true
  else if e.isAppOf ``List.nil then return false
  else return !e.hasFVar

def pinned (args known : Array Expr) : Bool :=
  known.any fun t => match equation t with
    | some (a, b) =>
      let fixes := fun (x v : Expr) => (Links.decoded x).isFVar && args.contains (Links.decoded x) && !v.hasFVar
      fixes a b || fixes b a
    | none => false

def onRun : String := "rests on an unproved claim about a run"

def onClash : String := "its hypotheses contradict each other"

def liftVerdict (parts : Array String) : String :=
  if parts.isEmpty then "says nothing about a lifted function"
  else if parts.contains onRun then onRun
  else if parts.contains "ok" then "ok"
  else onClash

def assumed (S : Setting) (hyps : Array Expr) : TermElabM (Except String (Array Expr)) := do
  let mut known := #[]
  for h in hyps do
    let t ← instantiateMVars (← inferType h)
    if ← S.runs.reached t then return .error onRun
    if ← isProp t then known := known ++ (← facts S h t)
  let goal ← known.foldrM (fun t b => mkArrow t b) (mkConst ``False)
  if ← proves goal (← `(tactic| (intros; first | contradiction | omega | (simp_all; done)))) then
    return .error onClash
  return .ok known

def judge (S : Setting) (hyps picked : Array Expr) (W as m post : Expr) : TermElabM String := do
  match ← assumed S hyps with
  | .error why => return why
  | .ok known =>
    if picked.any fun x => [W, as, m].any (·.containsFVar x.fvarId!) then return "holds only for some arguments"
    if ← fixedArg as then return "holds only for fixed arguments"
    if pinned (← elements as) known then return "holds only for fixed arguments"
    let says ← forallTelescopeReducing (← inferType post) fun xs _ => mkForallFVars xs (post.beta xs)
    if ← proves says (← `(tactic| (intros; first | trivial | rfl | (simp; done)))) then
      return "says nothing about the result"
    return "ok"

unsafe def audit (modules : List Name) : TermElabM Unit := do
  let env ← getEnv
  let S ← Setting.of modules
  let mut count := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless modules.contains m do continue
    for info in d.constants do
      let .thmInfo t := info | continue
      count := count + 1
      let bad := (← collectAxioms t.name).toList.filter (· ∉ allowed)
      for a in bad do IO.println s!"pdd-axiom\t{t.name}\t{a}"
      let hasRun ← S.results.reached t.type
      let hasLift ← S.lifts.reached t.type
      unless hasRun || hasLift do continue
      let said := Links.oneLine ((← ppExpr t.type).pretty (width := 100000))
      let rows ← IO.mkRef 0
      let parts ← IO.mkRef #[]
      walk S #[] #[] t.type fun hyps picked e => do
        if (← S.lifts.reached e) || (← S.results.reached e) then
          let part := match ← assumed S hyps with | .error why => why | .ok _ => "ok"
          parts.modify (·.push part)
        unless resultConsts.any (e.isAppOf ·) do return
        let #[W, M, f, as, m', post] := e.getAppArgs | return
        if M.hasFVar || f.hasFVar then return
        let .const model _ := M | return
        let some i := env.getModuleIdxFor? model | return
        let some home := env.header.moduleNames[i.toNat]? | return
        let (path, id) ← pathText M f
        let verdict ← if bad.isEmpty then judge S hyps picked W as m' post else pure "rests on an axiom outside the allowed three"
        rows.modify (· + 1)
        IO.println s!"pdd-claim\t{m}\t{t.name}\t{home}\t{id}\t{path}\t{verdict}\t{said}"
      if hasLift then
        let verdict ← if bad.isEmpty then liftVerdict <$> parts.get else pure "rests on an axiom outside the allowed three"
        IO.println s!"pdd-lift\t{m}\t{t.name}\t{← S.floats.reached t.type}\t{verdict}\t{said}"
      else if (← rows.get) == 0 then
        IO.println s!"pdd-unread\t{m}\t{t.name}\t{said}"
  IO.println s!"pdd-done\t{count}"

syntax (name := staveAuditClaimsCmd) "#stave_audit_claims" "[" ident,* "]" : command

@[command_elab staveAuditClaimsCmd]
unsafe def elabAuditClaims : CommandElab
  | `(#stave_audit_claims [$mods,*]) =>
    liftTermElabM (audit (mods.getElems.toList.map (·.getId)))
  | _ => throwUnsupportedSyntax

end IrAudit.Claims
