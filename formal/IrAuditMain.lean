import Lean

set_option autoImplicit false

open Lean

private def usage : String :=
  "usage:\n  iraudit claims MODULE...\n  iraudit links MODULE...\n  iraudit axioms [--min N] LIB..."

private def isValidModName (s : String) : Bool :=
  !s.isEmpty && (s.splitOn ".").all fun p =>
    !p.isEmpty && p.toList.all fun c => c.isAlphanum || c == '_' || c == '\''

private def parseAxiomsArgs : List String → Nat → List String → Option (Nat × List String)
  | [], floor, libs => if libs.isEmpty then none else some (floor, libs.reverse)
  | "--min" :: n :: rest, _, libs =>
    match n.toNat? with
    | some k => parseAxiomsArgs rest k libs
    | none => none
  | "--min" :: [], _, _ => none
  | arg :: rest, floor, libs =>
    if arg.startsWith "-" then none else parseAxiomsArgs rest floor (arg :: libs)

private def buildSource (auditMod : String) (mods : List String) (cmd : String) : String :=
  let lines := s!"import {auditMod}" :: mods.map (fun m => s!"import {m}") ++ [cmd, ""]
  "\n".intercalate lines

unsafe def runAudit (input : String) (mainMod : Name) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let opts := Lean.Elab.async.set {} false
  match ← Lean.Elab.runFrontend input opts "<iraudit>" mainMod with
  | some _ => return 0
  | none => return 1

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "claims" :: mods =>
    if mods.isEmpty || !mods.all isValidModName then
      IO.eprintln usage
      return 2
    let src := buildSource "IrAudit.Claims" mods s!"#stave_audit_claims [{", ".intercalate mods}]"
    runAudit src `IrAuditClaimsRun
  | "links" :: mods =>
    if mods.isEmpty || !mods.all isValidModName then
      IO.eprintln usage
      return 2
    let src := buildSource "IrAudit.Links" mods s!"#stave_audit_links [{", ".intercalate mods}]"
    runAudit src `IrAuditLinksRun
  | "axioms" :: rest =>
    match parseAxiomsArgs rest 0 [] with
    | none =>
      IO.eprintln usage
      return 2
    | some (floor, libs) =>
      unless libs.all isValidModName do
        IO.eprintln usage
        return 2
      let src := buildSource "IrAudit.Axioms" libs s!"#stave_check_axioms [{", ".intercalate libs}] {floor}"
      runAudit src `IrAuditAxiomsRun
  | _ =>
    IO.eprintln usage
    return 2
