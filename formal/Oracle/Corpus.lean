import Lean
import StaveCore.Examples
import StaveCore.Examples.Reject

namespace Oracle

open Lean Elab Meta

/-- `progs_named% "p"`: every constant `StaveCore.p<digits>` of type `Prog`, sorted by name,
as a `List (String × Prog)`, so a new example is picked up without being listed by hand. -/
elab "progs_named% " pre:str : term => do
  let pre := pre.getString
  let isNum (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit
  let names := (← getEnv).constants.fold (init := (#[] : Array String)) fun acc n ci =>
    match n with
    | .str (.str .anonymous "StaveCore") s =>
      if s.startsWith pre && isNum (s.toList.drop pre.length) &&
          ci.type == mkConst ``StaveCore.Prog then acc.push s else acc
    | _ => acc
  let names := names.qsort (· < ·)
  let ty ← mkAppM ``Prod #[mkConst ``String, mkConst ``StaveCore.Prog]
  let elems ← names.toList.mapM fun s =>
    mkAppM ``Prod.mk #[mkStrLit s, mkConst (.str (.str .anonymous "StaveCore") s)]
  mkListLit ty elems

/-- The corpus programs, each well typed and run against the compiler. -/
def corpus : List (String × StaveCore.Prog) := progs_named% "p"

/-- Programs the core typing rejects. -/
def rejected : List (String × StaveCore.Prog) := progs_named% "n" ++ progs_named% "x"

end Oracle
