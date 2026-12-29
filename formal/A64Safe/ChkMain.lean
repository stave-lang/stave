import A64Safe.ChkText

set_option autoImplicit false

open A64 A64Run A64Run.OutPlan A64Safe.OutRow A64Safe.Chk

def main (argv : List String) : IO UInt32 := do
  let out := argv.headD "."
  let text ← (← IO.getStdin).readToEnd
  let mut pre : A64Safe.Ask := {}
  let mut L : List Want := []
  for l in ((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· ≠ "") do
    if l.startsWith "pre " then
      pre := preOf l
      L := wantsOf l
      continue
    match reqOf l with
    | none => IO.println s!"bad request: {l}"
    | some r0 =>
      let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
      let brks := brksOf r
      let row (pc kind : Nat) (v thm why : String) := s!"{r.name}\t{hx (4 * pc)}\tbrk:{kind}\t{v}\t{thm}\t{why}"
      let all (v why : String) := for (pc, k) in brks do IO.println (row pc k v "" why)
      if brks.isEmpty then IO.println s!"{r.name}\t\tnone\tproved\t\tno check left in the code"
      else if !r.odd.isEmpty then all "unknown" s!"not lifted: {oddsText r.odd}"
      else match planO (askOf r []) with
        | .error e => all "unknown" s!"not lifted: {e.text}"
        | .ok l =>
          let g := studyC pre L l (brks.map (·.1)) (argv.contains "why" || argv.contains "show")
          if argv.contains "show" then IO.eprint (showAll L l g (brks.map (·.1)))
          if argv.contains "why" then IO.eprint (showWhy L l g (brks.map (·.1)))
          let named := restsOn r l ++ if l.o.u.code.any isGot then ["got:fixed"] else []
          let given := if named.isEmpty then "" else s!"; [assume {" ".intercalate named}]"
          for (pc, k) in brks do
            if g.P.contains pc then IO.println (row pc k "open" s!"{r.name}.checked" ("no input reaches it" ++ given))
            else IO.println (row pc k "unknown" "" "no proof")
          if !g.P.isEmpty then
            IO.FS.writeFile (out ++ "/" ++ r.name ++ ".lean") (header ++ fnT r.name l ++ proofT r.name l g pre L)
      pre := {}
      L := []
  return 0
