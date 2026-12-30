import A64Safe.HeapRow
import A64Safe.RegionRow

set_option autoImplicit false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan

def unsaid (k : Nat) : Bool := k < 18 || (64 ≤ k && k < 72) || (80 ≤ k && k < 96)

def unsetAt (a : A64Run.OutPlan.Ask) : List Nat :=
  let ns := aimed a.code (a.code.zipIdx.map fun (s, i) => nodeO a.callees a.deals false a.code.length a.fret i s).toArray
  let given := (List.range a.args.length).map fun i => a.locs.getD i i
  let quiet (n : Node) : Node := match n.instr with
    | some (.ret _) => if given.contains 0 || a.fret then n else { n with use := [] }
    | _ => n
  match (liveness (ns.map quiet))[0]? with
  | some l => (l.filter fun k => unsaid k && !given.contains k).mergeSort
  | none => []

def regName (k : Nat) : String := if k < 64 then s!"x{k}" else s!"v{k - 64}"

def unsetRow (r : Req) : String :=
  match unsetAt (askOf { r with strangers := r.callees ++ r.strangers, callees := [] } []) with
  | [] => ""
  | l => s!"{r.name}\t\tunset\tunknown\t\treads {", ".intercalate (l.map regName)} on a path where nothing has written it since the entry, so what it does with that value may depend on garbage\n"

def asked (l : String) : Option Req :=
  if l.startsWith "region " then (A64Safe.RegionRow.wishOf (l.drop 7).toString).map (·.r)
  else reqOf l <|> (A64Safe.HeapRow.requestOf l).map (·.1)

end A64Safe.OutRow
