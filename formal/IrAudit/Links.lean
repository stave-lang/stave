import Lean
import IrCode.Text

set_option autoImplicit false

namespace IrAudit.Links

open Lean Meta Elab Command Term

def results : List Name := [`Ir.Gives, `Ir.Code.Spec]

def encodings : List Name := [
  `Ir.Val.int, `Ir.Val.bool, `Nat.cast, `Int.ofNat,
  `UInt8.toNat, `UInt16.toNat, `UInt32.toNat, `UInt64.toNat, `USize.toNat,
  `Int8.toInt, `Int16.toInt, `Int32.toInt, `Int64.toInt, `ISize.toInt,
  `Ir.Code.u8, `Ir.Code.u16, `Ir.Code.u32, `Ir.Code.u64, `Ir.Code.word,
  `Ir.Code.i8, `Ir.Code.i16, `Ir.Code.i32, `Ir.Code.i64]

partial def decoded (e : Expr) : Expr :=
  let e := e.consumeMData
  if encodings.any (e.isAppOf ·) && e.getAppNumArgs > 0 then decoded e.appArg! else e

partial def elements (e : Expr) : MetaM (Option (Array Expr)) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.nil 1 then return some #[]
  if e.isAppOfArity ``List.cons 3 then
    return (← elements e.appArg!).map (#[decoded e.appFn!.appArg!] ++ ·)
  return none

partial def conjuncts (e : Expr) : MetaM (Array Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``And 2 then
    return (← conjuncts e.appFn!.appArg!) ++ (← conjuncts e.appArg!)
  return #[e]

partial def walk (hyps : Array Expr) (e : Expr) (k : Array Expr → Expr → MetaM Unit) : MetaM Unit := do
  let e ← whnfR e
  if e.isForall then
    forallTelescope e fun xs b => walk (hyps ++ xs) b k
  else if e.isAppOfArity ``And 2 then
    walk hyps e.appFn!.appArg! k
    walk hyps e.appArg! k
  else if results.any (e.isAppOf ·) then
    k hyps e

def distinctFrom (hyps xs : Array Expr) : Bool :=
  xs.all (fun x => x.isFVar && hyps.contains x) && xs.toList.eraseDups.length == xs.size

def modelOf (args : Array Expr) (v said : Expr) : MetaM (Option Name) := do
  let_expr Eq _ a b := said | return none
  let some r := if a == v then some b else if b == v then some a else none | return none
  let r ← whnfR r
  unless r.isAppOfArity ``Option.some 2 do return none
  let r := decoded r.appArg!
  let .const fn _ := r.getAppFn | return none
  return if r.getAppArgs == args then some fn else none

def oneLine (s : String) : String :=
  " ".intercalate ((s.split fun c => c.isWhitespace).toList.map (·.toString) |>.filter (· != ""))

unsafe def audit (modules : List Name) : MetaM Unit := do
  let env ← getEnv
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless modules.contains m do continue
    for info in d.constants do
      let .thmInfo t := info | continue
      unless (t.type.find? fun x => x.isConst && results.contains x.constName!).isSome do continue
      walk #[] t.type fun hyps e => do
        let #[W, M, f, as, m, post] := e.getAppArgs | return
        if M.hasFVar || f.hasFVar then return
        let .const model _ := M | return
        let some i := env.getModuleIdxFor? model | return
        let some home := env.header.moduleNames[i.toNat]? | return
        let some args ← elements as | return
        unless distinctFrom hyps (args ++ #[W, m]) do return
        let id ← evalExpr Nat (mkConst ``Nat) f
        let mut given : Array String := #[]
        for h in hyps do
          let ty ← instantiateMVars (← inferType h)
          if ← isProp ty then given := given.push (oneLine ((← ppExpr ty).pretty (width := 100000)))
        let fns ← forallTelescopeReducing (← inferType post) fun xs _ => do
          let some v := xs[0]? | return #[]
          (← conjuncts (post.beta xs)).filterMapM (modelOf args v)
        for fn in fns do
          IO.println s!"se-link\t{t.name}\t{home}\t{id}\t{fn}\t{" and ".intercalate given.toList}"
  IO.println "se-done"

syntax (name := staveAuditLinksCmd) "#stave_audit_links" "[" ident,* "]" : command

@[command_elab staveAuditLinksCmd]
unsafe def elabAuditLinks : CommandElab
  | `(#stave_audit_links [$mods,*]) =>
    liftTermElabM (audit (mods.getElems.toList.map (·.getId)))
  | _ => throwUnsupportedSyntax

end IrAudit.Links
