import PtxThreads.Launch
import Ptx

open Ptx PtxThreads.Kernel

def base : Nat := 0x10000

def word (m : Bytes) (a : Nat) : Option Nat :=
  (List.range 4).foldr (fun k r => do
    let r ← r
    let b ← (m (.glob (BitVec.ofNat 64 (a + k)))).join
    pure (r * 256 + b.toNat)) (some 0)

def main (args : List String) : IO UInt32 := do
  let path :: blocks :: size :: rule :: steps :: more := args
    | throw (IO.userError "usage: file blocks size free|hold steps [parameters after the first]")
  let m ← match Ptx.read (← IO.FS.readFile path) with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"{path}: {e}")
  let blocks := blocks.toNat!
  let size := size.toNat!
  let ps := (m.entry?.map (·.head.params.length)).getD 0
  let u : Launch :=
    { mod := m, blocks := blocks, size := size, rule := if rule == "hold" then .hold else .free
      params := base :: more.map String.toNat! ++ List.replicate (ps - 1 - more.length) 0
      bytes := (List.range (max 256 (4 * blocks * size))).map fun k => (base + k, some 0#8) }
  match u.go steps.toNat! with
  | .same len mem =>
    let ws := (List.range (blocks * size)).map fun i => word mem (base + 4 * i)
    let show_ := (ws.take 6 ++ ws.drop (blocks * size - 2)).map fun w => (w.map toString).getD "-"
    IO.println s!"{path}: every schedule the same, {len} steps, words {" ".intercalate show_}"
    return 0
  | .race i j x =>
    IO.println s!"{path}: race of threads {j} and {i} at {match x with | .glob a => s!"global {a.toHex}" | .shared b a => s!"shared {a.toNat} of block {b}"}"
    return 1
  | .stuck i w =>
    IO.println s!"{path}: thread {i} stuck: {w}"
    return 1
