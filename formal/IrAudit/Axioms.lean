import Lean.Elab.Command

set_option autoImplicit false

namespace IrAudit.Axioms

open Lean Elab Command

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

structure Seen where
  names : NameSet := {}
  axioms : List Name := []
  hidden : List Name := []

def matchLibrary (libraries : List Name) (m : Name) : Option Name :=
  libraries.find? fun l => l == m.getRoot || l == m || l.isPrefixOf m

def library (env : Environment) (libraries : List Name) (c : Name) : Option Name :=
  match env.getModuleIdxFor? c with
  | some i => do
    let m ← env.header.moduleNames[i.toNat]?
    matchLibrary libraries m
  | none =>
    if env.constants.map₂.contains c then
      matchLibrary libraries env.mainModule
    else
      none

def follow (env : Environment) (libraries : List Name) : Nat → List Name → Seen → Seen
  | 0, _, s => { s with hidden := `fuel :: s.hidden }
  | _, [], s => s
  | n + 1, c :: cs, s =>
    if s.names.contains c then follow env libraries n cs s
    else
      let s := { s with names := s.names.insert c }
      match env.find? c with
      | none => follow env libraries n cs { s with hidden := c :: s.hidden }
      | some info =>
        let more := info.getUsedConstantsAsSet.toList
        let s := match info with
          | .axiomInfo _ => { s with axioms := c :: s.axioms }
          | .opaqueInfo _ => if (library env libraries c).isSome then { s with hidden := c :: s.hidden } else s
          | _ => s
        follow env libraries n (more ++ cs) s

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def isWritten (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !env.isProjectionFn c &&
    ((declRangeExt.find? (level := .server) env c).isSome ||
     (declRangeExt.find? (level := .exported) env c).isSome)

def checkLibraries (libraries : List Name) (minFloor : Nat) : CommandElabM Unit := do
  let env ← getEnv
  let mut all : List Name := []
  let mut count : NameMap Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if let some lib := matchLibrary libraries m then
      for info in d.constants do
        if isTheorem info then
          all := info.name :: all
          if isWritten env info.name then
            count := count.insert lib ((count.find? lib).getD 0 + 1)
  if let some lib := matchLibrary libraries env.mainModule then
    for (_, info) in env.constants.map₂.toList do
      if isTheorem info then
        all := info.name :: all
        if isWritten env info.name then
          count := count.insert lib ((count.find? lib).getD 0 + 1)
  let s := follow env libraries 10000000 all {}
  let bad := s.axioms.filter (· ∉ allowed)
  unless bad.isEmpty do
    throwError "axioms outside the allowed three: {bad}"
  unless s.hidden.isEmpty do
    throwError "theorems rest on opaque definitions: {s.hidden}"
  let total := libraries.foldl (fun n l => n + (count.find? l).getD 0) 0
  unless total ≥ minFloor do
    throwError "only {total} theorems were read (minimum floor: {minFloor})"
  logInfo m!"{libraries.map (fun l => (l, (count.find? l).getD 0))}, {total} in all, axioms {s.axioms}"

syntax "#stave_check_axioms" "[" ident,* "]" num : command

elab_rules : command
  | `(#stave_check_axioms [$libs,*] $n) =>
    checkLibraries (libs.getElems.toList.map (·.getId)) n.getNat

end IrAudit.Axioms
