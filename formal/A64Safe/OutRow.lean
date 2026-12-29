import A64Safe.OutText
import A64Safe.OutGuard
import A64Safe.OutHit

set_option autoImplicit false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit

def ptrParts (s : String) : Option (Nat × Count) :=
  if !s.startsWith "p" then none
  else
    let t := (s.drop 1).toString
    match t.splitOn "@", t.splitOn "*" with
    | [a, b], _ => (a.toNat?).bind fun a => (b.toNat?).map fun b => (a, .arg b)
    | _, [a, b] => (a.toNat?).bind fun a => (b.toNat?).map fun b => (a, .lit b)
    | [a], _ => (a.toNat?).map fun a => (a, .none)
    | _, _ => none

def fieldOf (s : String) : Option FieldSpec :=
  match s.splitOn ":" with
  | [offS, tgt] => do
    let off ← offS.toNat?
    let (sz, cnt) ← ptrParts tgt
    return { off := off, size := sz, cnt := cnt }
  | _ => none

def argOf (s : String) : Option Arg :=
  if s == "w" then some { wd := .w }
  else if s == "x" then some { wd := .x }
  else if s == "d" then some { wd := .x, fl := true }
  else if s.startsWith "p" then
    match s.splitOn "+" with
    | base :: fparts => do
      let (sz, cnt) ← ptrParts base
      let fields ← fparts.mapM fieldOf
      return { wd := .x, size := sz, cnt := cnt, fields := fields }
    | [] => none
  else none

def globOf? (s : String) : Option Nat :=
  if s.startsWith "$" then (s.drop 1).toString.toNat? else none

def gmapOf? (s : String) : Option (Nat × Nat × Nat) :=
  if s.startsWith "#" then
    match (s.drop 1).toString.splitOn ":" with
    | [k, m, off] => do
      let k ← k.toNat?
      let m ← m.toNat?
      let off ← off.toNat?
      some (k, m, off)
    | _ => none
  else none

structure Area where
  j : Nat
  sec : Nat
  off : Nat
  size : Nat
  guess : Bool
  deriving DecidableEq, Repr

def areaOf? (s : String) : Option Area :=
  if s.startsWith "^" then
    match ((s.drop 1).toString.splitOn ":").mapM (·.toNat?) with
    | some [j, sec, off, size, guess] => some ⟨j, sec, off, size, guess != 0⟩
    | _ => none
  else none

def isGlobTok (s : String) : Bool := s.startsWith "$" || s.startsWith "#" || s.startsWith "^"

def hasPac (u : Fn) : Bool :=
  u.code.any fun s => match s with
    | .word 0xd503233f#32 => true
    | .word 0xd50323bf#32 => true
    | _ => false

def locsOf (l : List Arg) : List Nat := Id.run do
  let mut x := 0
  let mut d := 64
  let mut out : List Nat := []
  for a in l do
    if a.fl then
      out := out ++ [d]
      d := d + 1
    else
      out := out ++ [x]
      x := x + 1
  return if l.any (·.fl) then out else []

structure Req where
  name : String
  ret : Width
  fret : Bool
  args : List Arg
  callees : List String
  strangers : List String
  code : List Slot
  data : List (BitVec 64)
  odd : List String
  globs : List Nat := []
  gmap : List (Nat × Nat × Nat) := []
  areas : List Area := []
  merged : List Nat := []

def hexOf (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def reqOf (l : String) : Option Req :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "fn" :: name :: ret :: argc :: rest => do
    let args ← (rest.take argc.toNat!).mapM argOf
    let rest := rest.drop argc.toNat!
    let cc := (rest.headD "0").toNat!
    let cs := (rest.drop 1).take cc
    let known := cs.filter (!·.startsWith "!")
    let strange := cs.filter (·.startsWith "!")
    let order := known ++ strange
    let raw := rest.drop (1 + cc)
    let globs0 := raw.filterMap globOf?
    let gmap0 := raw.filterMap gmapOf?
    let blobs := blobsOf raw
    let rmap := rmapOf raw
    let globs := globs0 ++ blobs.map fun bs => bs.length
    let gmap := gmap0 ++ rmap.map fun (k, b, off) => (k, globs0.length + b, off)
    let codeRaw := raw.filter fun s => !isMeta s && !isGlobTok s
    let slot (s : String) : Slot :=
      if let some d := dataSlot? s then d
      else if s.startsWith "@" then .call (order.idxOf (cs.getD ((s.drop 1).toString.toNat!) ""))
      else .word (BitVec.ofNat 32 (hexOf s))
    return { name := name, ret := (if ret == "w" then .w else .x), fret := ret == "d", args := args, callees := known
             strangers := strange.map fun s => (s.drop 1).toString, code := codeRaw.map slot, data := dataOf raw
             odd := codeRaw.filter (·.startsWith "!"), globs := globs, gmap := gmap, areas := raw.filterMap areaOf? }
  | _ => none

def askOf (r : Req) (cs : List Callee) : Ask :=
  { code := r.code, args := r.args.map (·.wd), ret := r.ret, callees := cs, locs := locsOf r.args, fret := r.fret, data := r.data, globs := r.globs, gmap := r.gmap }

def allArgsOf (r : Req) : List Arg :=
  r.args ++ r.globs.map fun sz => { wd := .x, size := 1, cnt := .lit sz }

def Req.widen (r : Req) (sec : Nat) : Req :=
  match r.areas.filter (·.sec == sec) with
  | [] => r
  | a :: t =>
    let gone := t.map (·.j)
    let keep := (List.range r.globs.length).filter fun j => !gone.contains j
    let idx (j : Nat) : Nat := keep.idxOf (if gone.contains j then a.j else j)
    let more (j : Nat) : Nat := (((a :: t).find? (·.j == j)).map (·.off)).getD 0
    { r with
      globs := keep.map fun j => if j == a.j then a.size else r.globs.getD j 0
      gmap := r.gmap.map fun (k, j, off) => (k, idx j, off + more j)
      areas := (r.areas.filter (·.sec != sec)).map fun b => { b with j := idx b.j }
      merged := idx a.j :: r.merged.map idx }

def Req.crossed (r : Req) (s : Seen) : Option Nat :=
  match s.bad with
  | none => none
  | some (_, c, e, _) =>
    let (i, d) := nearest c e.a
    (r.areas.find? fun a => r.args.length + a.j == i).bind fun a =>
      if 0 ≤ d + a.off && d + a.off + e.n ≤ a.size then some a.sec else none

def settle : Nat → Req → OLifted → Seen → R (Req × OLifted × Seen)
  | 0, r, l, s => return (r, l, s)
  | n + 1, r, l, s =>
    match r.crossed s with
    | none => return (r, l, s)
    | some sec =>
      let wide := r.widen sec
      match planO (askOf wide []) with
      | .error _ => return (r, l, { s with bad := none })
      | .ok l => do settle n wide l (← drive l (allArgsOf wide) lvls 14 160)

def sizeText (r : Req) : String :=
  String.join ((r.merged.map fun m => s!"; g{m} is a whole section of {r.globs.getD m 0} bytes, an index from one variable into the next is not seen") ++
    (r.areas.filter (·.guess)).map fun a => s!"; no symbol gives the size of g{a.j}, {r.globs.getD a.j 0} bytes are taken")

def countText (args : List Arg) (argc : Nat) (c : Cx) : String :=
  ", ".intercalate ((c.as.zip args).zipIdx.map fun ((v, a), j) =>
    if a.size > 0 then s!"{bufName argc j args.length} -> {match (c.bufs.find? (·.1 == j)) with | some (_, _, n) => toString n | none => "?"} bytes" else s!"a{j} = {natOf v}")

structure Verdict where
  row : String
  more : String := ""
  facts : String := ""
  lean : String := ""

def startOf (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) : State :=
  let q : Mach := writeFields { z := noMem, seed := seed, fields := c.fields } c.fields
  let at_ (k : Nat) : BitVec 64 := BitVec.ofNat 64 (((c.as.zipIdx.find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0)
  poised 0x10000#64 0x7fff0000#64 l.o.u.sig.depth ((List.range 8).map at_)
    (r.code.filterMap fun s => match s with | .word w => some w | _ => none)
    (c.bufs.toList.map fun (_, p, n) => (p, (List.range n).map fun k => BitVec.ofNat 8 (byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat))
    ((List.range 8).map fun k => at_ (64 + k))

def stopOf (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) : Option Nat :=
  if !r.strangers.isEmpty || !r.data.isEmpty || !r.globs.isEmpty then none else
  (stopsAt 2000 (startOf r l c seed)).bind fun pc =>
    let k := (pc - 0x10000#64).toNat / 4
    match r.code[k]? with
    | some (.word w) => if w == 0xd65f03c0#32 then none else some k
    | _ => none

def hitText (r : Req) (l : OLifted) (c : Cx) (e : Ev) (seed : UInt64) : String :=
  if !r.strangers.isEmpty || !r.data.isEmpty || !r.globs.isEmpty then "" else
  if c.bufs.any (fun (_, _, n) => n > 4096) then "" else
  if c.bufs.foldl (fun acc (_, _, n) => acc + n) 0 > 16384 then "" else
  let words := r.code.filterMap fun s => match s with | .word w => some s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}#32" | _ => none
  let hex (n : Nat) (w : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"
  let q : Mach := writeFields { z := noMem, seed := seed, fields := c.fields } c.fields
  let bufs := c.bufs.toList.map fun (_, p, n) =>
    s!"({hex p.toNat 64}, {ls (fun k => s!"{(byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat}#8") (List.range n)})"
  let depth := l.o.u.sig.depth
  let at_ (k : Nat) : Nat := ((c.as.zipIdx.find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0
  let regs (b : Nat) : String := ls (fun k => hex (at_ (b + k)) 64) (List.range 8)
  s!"def {r.name}.start : State :=\n  A64Safe.poised 0x10000#64 0x7fff0000#64 {depth} {regs 0}\n    {wrapWords words}\n    [{", ".intercalate bufs}]{if r.args.any (·.fl) then "\n    " ++ regs 64 else ""}\n\n" ++
  s!"theorem {r.name}.leaves : ∃ i t, i < 2000 ∧ runN i {r.name}.start = some t ∧ t.pc = {hex (0x10000 + 4 * e.pc) 64} ∧ next1 t = none :=\n  A64Safe.stops_run 2000 _ _ (by kernel_rfl)\n\n#print axioms {r.name}.leaves\n\n"

def outsideRow (r : Req) (l : OLifted) (seen : Seen) : R Verdict := do
  let head := s!"{r.name}\t"
  let pac := if hasPac l.o.u then "; assumes a CPU without pointer authentication (paciasp/autiasp leave x30 unchanged)" else ""
  let mark := if r.strangers.isEmpty then "" else s!"; assumes of {", ".intercalate r.strangers}: it returns, keeps x19-x30, sp, d8-d15, the caller's frame and the code, and leaves everything mapped, so a use after free does not show"
  let ptrs := r.args.zipIdx.filterMap fun (a, j) => if a.size > 0 then some s!"a{j}" else none
  let gnames := r.globs.zipIdx.map fun (_, m) => s!"g{m}"
  let allPtrs := ptrs ++ gnames
  let fspecs := fieldSpecsOf r.args
  let fnote := if r.strangers.isEmpty && !fspecs.isEmpty then
    s!"; assumes of {", ".intercalate (fspecs.zipIdx.map fun ((_, oi, fs), k) => s!"f{k} at a{oi}+{fs.off}")}: valid pointer slots holding mapped buffers apart from writes"
    else ""
  let argc := r.args.length
  let lent := if allPtrs.isEmpty then "" else s!"; assumes of {", ".intercalate allPtrs}: mapped for the whole length, not past the end of the address space, apart from the function's frame and code" ++ sizeText r
  let allA := allArgsOf r
  let whole := l.blocks.all fun b => plain b.body
  let own := if whole then "" else " while the run stays in its own frame area and reads there only bytes that it wrote; no proof that it does"
  if let some (_, c, e, seed) := seen.bad then
    let (i, d) := nearest c e.a
    let t := hitText r l c e seed
    let none_ := if t != "" then "" else if r.strangers.isEmpty then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
    return ⟨head ++ s!"{hx (4 * e.pc)}\toutside\tinput\t{if t != "" then r.name ++ ".leaves" else ""}\t{if e.st then "store" else "load"} of {e.n} bytes at {bufName argc i r.globs.length}{if d < 0 then s!" - {-d}" else s!" + {d}"} with {countText allA argc c}{none_}{sizeText r}{mark}{pac}", "", "", t⟩
  if let some (c, p, seed) := seen.slip then
    let size := l.o.u.size
    let away := p.away size
    let pc := if away && seen.deep.isNone then stopOf r l c seed else none
    let t := match pc with | some k => hitText r l c ⟨k, 0#64, p.n, p.st, .plain⟩ seed | none => ""
    let none_ := if t != "" then "" else if r.strangers.isEmpty then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
    let what := if away then s!"{if p.st then "store" else "load"} of {p.n} bytes at byte {p.off.toInt} of the function's own frame area, which has {size}" else s!"read of bytes {p.off.toNat} to {p.off.toNat + p.n - 1} of the own frame area, never written"
    return ⟨head ++ s!"{match pc with | some k => hx (4 * k) | none => ""}\t{if away then "outside" else "unwritten"}\tinput\t{if t != "" then r.name ++ ".leaves" else ""}\t{what}; arguments {countText allA argc c}{none_}{sizeText r}{mark}{pac}", "", "", t⟩
  if let some _ := seen.deep then
    return ⟨head ++ s!"\toutside\tunknown\t\tloads a pointer from memory and accesses through it{mark}{pac}", "", "", ""⟩
  if r.args.any fun a => a.size > 0 && a.cnt == .none then return ⟨head ++ s!"\toutside\tunknown\t\ta pointer argument without a length{pac}", "", "", ""⟩
  if r.args.any fun a => a.fields.any fun fs => fs.cnt == .none then return ⟨head ++ s!"\toutside\tunknown\t\ta pointer field without a length{pac}", "", "", ""⟩
  let (s, wide, weak) ← study l allA seen
  let said := String.join ((List.range l.blocks.length).map fun h =>
    let ps := (l.names.toArray[h]!).toArray
    s!"{r.name} {hx (4 * (l.o.u.heads.toArray[h]!).pc)} ({", ".intercalate ps.toList}): {if h == 0 then "" else factsTx ps s.facts[h]! argc r.globs.length}\n")
  if !weak.isEmpty then return ⟨head ++ s!"{", ".intercalate (weak.map fun p => hx (4 * p))}\toutside\tunknown\t\tno relation found that keeps the access inside; {seen.runs} runs stay inside{mark}{pac}", "", said, ""⟩
  let t := (Paper.mk r.name s r.globs r.gmap).src r.strangers
  let t' := (Paper.mk r.name wide r.globs r.gmap).src r.strangers
  return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}", if t' == t then "" else t', said, t⟩

inductive Told where
  | yes
  | no (why : String)
  | late

def allowed : List String := ["propext", "Classical.choice", "Quot.sound"]

def onlyAllowed (log : String) (thm : String) : Bool :=
  let key := s!"'{thm}' depends on axioms: ["
  match log.splitOn key with
  | [_, rest] => ((rest.splitOn "]").headD "?").splitOn "," |>.all fun a => allowed.contains a.trimAscii.toString
  | _ => (log.splitOn s!"'{thm}' does not depend on any axioms").length == 2

def ask1 (secs : Nat) (file thm : String) : IO Told := do
  let r ← IO.Process.output { cmd := "timeout", args := #[toString secs, "lean", file] }
  if r.exitCode == 124 then return .late
  if r.exitCode != 0 then return .no "Lean refuses the proof that the search wrote"
  return if onlyAllowed r.stdout thm then .yes else .no "the theorem is missing or rests on other axioms"

def sealRow (out : String) (secs : Nat) (row : String) : IO String := do
  match row.splitOn "\t" with
  | [f, pc, "outside", v, thm, why] =>
    if thm == "" || !["open", "part", "input"].contains v then return row else
    let base := out ++ "/" ++ f
    let a ← ask1 secs (base ++ ".lean") thm
    let more ← (System.FilePath.mk (base ++ ".more")).pathExists
    let b ← match a with
      | .yes => pure a
      | _ => if !more then pure a else do
        IO.FS.writeFile (base ++ "_more.lean") (← IO.FS.readFile (base ++ ".more"))
        match ← ask1 secs (base ++ "_more.lean") thm with
        | .yes => pure .yes
        | c => pure (match a, c with | .late, _ => a | _, c => c)
    let line (v thm why : String) := "\t".intercalate [f, pc, "outside", v, thm, why]
    return match b with
      | .yes => if v == "input" then row else line (if v == "open" then "proved" else "unknown") thm (why.replace ", once Lean accepts the theorem" "")
      | .no e => line "unknown" "" s!"{e}; {if v == "input" then why else "all runs stay inside"}"
      | .late => line "unknown" "" s!"no answer of Lean in {secs} seconds; {if v == "input" then why else "all runs stay inside"}"
  | _ => return row

def sealAll (out : String) (secs jobs : Nat) (rows : String) : IO String := do
  let mut left := (rows.splitOn "\n").filter (· ≠ "")
  let mut done := ""
  for _ in [0:left.length] do
    if left.isEmpty then break
    let ts ← (left.take jobs).mapM fun r => IO.asTask (sealRow out secs r) .dedicated
    for t in ts do done := done ++ (← IO.ofExcept t.get) ++ "\n"
    left := left.drop jobs
  return done

def study1 (r : Req) (l : OLifted) : Verdict × List String :=
  ((do
    let (r, l, seen) ← settle (r.areas.length + 1) r l (← drive l (allArgsOf r) lvls 14 160)
    let far : Seen ← if seen.bad.isSome || seen.slip.isSome || l.blocks.all (fun b => plain b.body) then pure seen else drive l (allArgsOf r) [65, 129, 257, 513] 3 1100
    let seen : Seen := { seen with slip := far.slip }
    return (← outsideRow r l seen, ← accessRows r.name (askOf r []) l (allArgsOf r) r.args.length seen) : R (Verdict × List String)).run 0x1234567).1

def rowText (line : String) : String :=
  match reqOf line with
  | none => "bad request"
  | some r => match planO (askOf { r with strangers := r.callees ++ r.strangers, callees := [] } []) with
    | .error e => e.text
    | .ok l => (study1 { r with strangers := r.callees ++ r.strangers, callees := [] } l).1.row

def runAll (argv : List String) (lines : List String) : IO UInt32 := do
  let out := argv.headD "."
  let mut rows := ""
  for l in lines do
    match reqOf l with
    | none => IO.println s!"bad request: {l}"
    | some r0 =>
      let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
      if !r.odd.isEmpty then rows := rows ++ s!"{r.name}\t\toutside\tunknown\t\tnot lifted: {oddsText r.odd}\n"
      else
        match planO (askOf r []) with
        | .error e => rows := rows ++ s!"{r.name}\t\toutside\tunknown\t\tnot lifted: {e.text}\n"
        | .ok l =>
          let (v, acc) := study1 r l
          rows := rows ++ String.join (acc.map (· ++ "\n")) ++ v.row ++ "\n"
          if argv.contains "facts" then IO.eprint v.facts
          for (t, e) in [(v.lean, ".lean"), (v.more, ".more")] do if t != "" then
            IO.FS.writeFile (out ++ "/" ++ r.name ++ e) ("import A64Safe.OutEnd\nimport A64Safe.OutHit\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n" ++ t)
  if let some s := argv.find? (·.startsWith "check") then
    rows ← sealAll out (((s.splitOn "=").getD 1 "60").toNat?.getD 60) 4 rows
  IO.print rows
  IO.FS.writeFile (out ++ "/rows.tsv") rows
  return 0

end A64Safe.OutRow
