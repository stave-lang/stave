import Lean.Elab.Command
import StaveCore
import Checked
import Oracle
import Model
import Calls
import Linear
import Invariants
import Buffers
import Boundary
import Threads
import Joined
import Ir
import IrText
import IrRun
import IrRun.HelloInit
import IrKit
import IrWf
import IrElide
import IrCalls
import IrArms
import IrBase
import IrCode
import IrGate
import Core
import A64
import Arm64
import Arm64Test

open Lean

namespace Axioms

def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def libraries : List Name :=
  [`StaveCore, `Checked, `Oracle, `Model, `Calls, `Linear, `Invariants, `Buffers, `Boundary, `Threads, `Joined,
   `Core, `A64, `Arm64, `Arm64Test,
   `Ir, `IrText, `IrRun, `IrKit, `IrWf, `IrElide, `IrCalls, `IrArms, `IrBase, `IrCode, `IrGate]

structure Seen where
  names : NameSet := {}
  axioms : List Name := []
  hidden : List Name := []

def library (env : Environment) (c : Name) : Option Name := do
  let i ← env.getModuleIdxFor? c
  let m ← env.header.moduleNames[i.toNat]?
  let r := m.getRoot
  if r ∈ libraries then some r else none

def follow (env : Environment) : Nat → List Name → Seen → Seen
  | 0, _, s => { s with hidden := `fuel :: s.hidden }
  | _, [], s => s
  | n + 1, c :: cs, s =>
    if s.names.contains c then follow env n cs s
    else
      let s := { s with names := s.names.insert c }
      match env.find? c with
      | none => follow env n cs { s with hidden := c :: s.hidden }
      | some info =>
        let more := info.getUsedConstantsAsSet.toList
        let s := match info with
          | .axiomInfo _ => { s with axioms := c :: s.axioms }
          | .opaqueInfo _ => if (library env c).isSome then { s with hidden := c :: s.hidden } else s
          | _ => s
        follow env n (more ++ cs) s

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | _ => false

def isWritten (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !env.isProjectionFn c && (declRangeExt.find? (level := .server) env c).isSome

run_cmd
  let env ← getEnv
  let mut all : List Name := []
  let mut count : NameMap Nat := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m.getRoot ∈ libraries then
      for info in d.constants do
        if isTheorem info then
          all := info.name :: all
          if isWritten env info.name then count := count.insert m.getRoot ((count.find? m.getRoot).getD 0 + 1)
  let s := follow env 10000000 all {}
  let bad := s.axioms.filter (· ∉ allowed)
  unless bad.isEmpty do throwError "axioms outside the allowed three: {bad}"
  unless s.hidden.isEmpty do throwError "theorems rest on opaque definitions: {s.hidden}"
  let total := libraries.foldl (fun n l => n + (count.find? l).getD 0) 0
  unless total ≥ 2000 do throwError "only {total} theorems were read"
  logInfo m!"{libraries.map (fun l => (l, (count.find? l).getD 0))}, {total} in all, axioms {s.axioms}"

end Axioms
