import Arm64.Decode
import Std.Data.HashMap

open Arm64

def main (args : List String) : IO Unit := do
  let mut seen : Std.HashMap String Nat := {}
  let mut lost : Array String := #[]
  for l in ← IO.FS.lines args.head! do
    match l.splitOn " " with
    | [w, c, at_] =>
      match (decodeInst (BitVec.ofNat 32 w.toNat!)).map instName with
      | some n => seen := seen.insert n (seen.getD n 0 + c.toNat!)
      | none => lost := lost.push s!"none {String.ofList (Nat.toDigits 16 w.toNat!)} {c} {at_}"
    | _ => throw (IO.userError l)
  for (n, c) in seen.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"{n} {c}"
  for l in lost do
    IO.println l
