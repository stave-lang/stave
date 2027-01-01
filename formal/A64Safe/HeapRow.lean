import A64Safe.HeapText
import A64Safe.HeapCalm
import A64Safe.HeapDrop
import A64Safe.OutRow

set_option autoImplicit false

namespace A64Safe.HeapRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Safe.Heap
open A64Safe.OutRow (R rnd below pick Mach byteAt readAt writeAt anyVal natOf valOf widOf mixH hx)

def split1 (s : String) (c : String) : List String := if s == "-" || s == "" then [] else s.splitOn c

def signs (s : String) : Option (List (Nat × Bool)) := (split1 s ",").mapM fun p =>
  if p.endsWith "s" then ((p.dropEnd 1).toString.toNat?).map (·, true) else p.toNat?.map (·, false)

def kindOf (s : String) : Option (Width × Kind) :=
  match s.splitOn ":" with
  | ["w"] => some (.w, .word)
  | ["x"] => some (.x, .word)
  | ["d"] => some (.x, .flt)
  | ["B", m, c, as, n] => do return (.x, .buf ⟨← m.toNat?, ← signs as, ← c.toNat?⟩ (n == "1"))
  | ["P", m, c, as, n] => do return (.x, .blk ⟨← m.toNat?, ← signs as, ← c.toNat?⟩ (n != "0"))
  | ["O", t, n] => do return (.x, .obj (← t.toNat?) (n == "1"))
  | ["R", t, m, c, as] => do return (.x, .arr (← t.toNat?) ⟨← m.toNat?, ← signs as, ← c.toNat?⟩)
  | _ => none

def mwOf : Nat → Option MemWidth
  | 1 => some .b
  | 2 => some .h
  | 4 => some .w
  | 8 => some .x
  | _ => none

def cellOf (s : String) : Option (Nat × Heap.Cell) :=
  match s.splitOn "." with
  | [o, "L", t, n, c, g] => do return (← o.toNat?, .link (← t.toNat?) (n == "1") (c == "1") g.toNat?)
  | [o, "V", b, j] => do return (← o.toNat?, .val (← (b.toNat?).bind mwOf) (← j.toNat?))
  | _ => none

def pairsOf (s : String) : Option (List (Nat × Nat)) := (split1 s "+").mapM fun p => match p.splitOn "*" with
  | [a, b] => do return (← a.toNat?, ← b.toNat?)
  | _ => none

def farOf1 (s : String) : Option Far :=
  match s.splitOn "." with
  | [j, n, c, ts, ps] => do return ⟨← j.toNat?, n == "1", ⟨← c.toNat?, ← pairsOf ts, ← pairsOf ps⟩⟩
  | _ => none

def shapeOf (s : String) : Option Shape :=
  match s.splitOn ":" with
  | z :: cs :: bs :: more => do return ⟨← z.toNat?, ← (split1 cs ",").mapM cellOf, ← (split1 bs ",").mapM farOf1, more.contains "H", more.contains "F"⟩
  | _ => none

def isMine (l : String) : Bool :=
  let ws := (l.splitOn " ").filter (· ≠ "")
  let plain := (((ws.drop 4).take ((ws[3]?.bind (·.toNat?)).getD 0)).all fun s => (kindOf s).isSome)
  (ws.any fun s => s.startsWith "~" || s.startsWith "B:" || s.startsWith "O:" || s.startsWith "R:" || s.startsWith "P:") ||
    plain && ws.any ["!malloc", "!calloc", "!free"].contains && !ws.any (·.startsWith "?")

def plainArg (s : String) : String := if s.startsWith "B:" || s.startsWith "O:" || s.startsWith "R:" || s.startsWith "P:" then "x" else s

def requestOf (l : String) : Option (OutRow.Req × Want) :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "fn" :: name :: ret :: argc :: rest => do
    let n ← argc.toNat?
    let args ← (rest.take n).mapM kindOf
    let shapes ← (rest.filter (·.startsWith "~")).mapM fun s => shapeOf (s.drop 1).toString
    let r ← OutRow.reqOf (" ".intercalate ("fn" :: name :: ret :: argc :: (rest.take n).map plainArg ++ (rest.drop n).filter (!·.startsWith "~")))
    return ({ r with strangers := r.callees ++ r.strangers, callees := [] }, ⟨args, shapes, r.globs, if r.deals.any (fun d => match d.2.back with | .fresh _ => true | _ => false) then (args.zipIdx.filter fun (a, _) => a.2 == .word).map (·.2) else [],
      ((rest.take n).zipIdx.filter fun (s, _) => (s.startsWith "B:" || s.startsWith "P:") && s.endsWith ":2").map (·.2), r.datas, #[]⟩)
  | _ => none

def describe (w : Want) (c : Cx1) : String :=
  ", ".intercalate (w.args.zipIdx.map fun ((_, k), j) =>
    let v := natOf (c.as[j]?.getD default)
    match k with
    | .buf _ _ | .blk _ _ => if v == 0 then s!"a{j} = null" else s!"a{j} -> {c.lens.getD j 0} bytes"
    | .arr _ _ => s!"a{j} -> {c.lens.getD j 0} bytes of objects"
    | .obj _ _ => if v == 0 then s!"a{j} = null" else s!"a{j} -> object"
    | _ => s!"a{j} = {v}")

def placeText (w : Want) (c : Cx1) (a : BitVec 64) : String :=
  let spots : List (String × BitVec 64 × Nat) := (w.bufIds.map fun i => (if i < w.args.length then s!"a{i}" else s!"g{i - w.args.length}", c.base.getD i 0#64, c.lens.getD i 0)) ++
    (c.objs.toList.map fun (o : Obj) => (s!"an object of {(shapeAt w.shapes o.t).size} bytes", o.a, (shapeAt w.shapes o.t).size)) ++
    (c.fars w.shapes).map fun (_, _, p, n) => (s!"a buffer of {n} bytes behind a field", p, n)
  match (spots.filter fun s => s.2.1 != 0#64).mergeSort (fun x y => (a - x.2.1).toInt.natAbs ≤ (a - y.2.1).toInt.natAbs) with
  | (n, p, _) :: _ => let d := (a - p).toInt; if a.toNat < 65536 then "null" ++ (if a == 0#64 then "" else s!" + {a.toNat}") else if d < 0 then s!"{n} - {-d}" else s!"{n} + {d}"
  | [] => s!"address {a.toNat}"

def spotsOf (w : Want) (c : Cx1) : List (BitVec 64 × Nat) :=
  let l : List (BitVec 64 × Nat) := ((w.bufIds.filter (· < w.args.length)).map fun i => (c.base.getD i 0#64, c.lens.getD i 0)) ++ (c.objs.toList.map fun (o : Obj) => (o.a, (shapeAt w.shapes o.t).size)) ++
    (c.fars w.shapes).map fun (_, _, p, n) => (p, n)
  l.filter fun s => s.1 != 0#64 && s.2 > 0

def hit1 (r : OutRow.Req) (w : Want) (l : OLifted) (c : Cx1) (_pc : Nat) (seed : UInt64) : Option (String × BitVec 64 × List String) := do
  let spots := spotsOf w c
  let q := startMem c seed
  let bufs := spots.map fun (p, n) =>
    (p, (List.range n).map fun k => BitVec.ofNat 8 (byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat)
  let at_ (k : Nat) : BitVec 64 := BitVec.ofNat 64 (((c.as.toList.zipIdx.find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0)
  let regs := (List.range 8).map at_
  let floats := (List.range 8).map fun k => at_ (64 + k)
  let canaryVal (m : Nat) : BitVec 64 := BitVec.ofNat 64 (natOf (c.as.toList.getD (r.args.length + m) default))
  let (lk, start) ← OutRow.linkFn r l.o.u.sig.depth 0 [] true bufs regs floats canaryVal
  let u ← stopState 4000 start
  if !OutRow.isPlacedFault lk.fnCode u false then failure
  let hex (n : Nat) (w : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"
  let thm := s!"theorem {r.name}.leaves (u : Unsaid) : ∃ i t, i < 4000 ∧ runN i ({r.name}.start u) = some t ∧ t.pc = {hex u.pc.toNat 64} ∧ next1 t = none :=\n  A64Safe.stops_run 4000 _ _ (by kernel_rfl)"
  return (OutRow.linkedText r.name lk regs floats (r.args.any (·.fl)) thm, u.pc, lk.tags)

def edgesOf (st : Study1) (seen : Seen1) (tries : Nat) : R (List Edge1) := do
  let mut m := seen.trans.map fun _ l => few l 250
  for h in List.range st.l.blocks.length do
    for _ in [0:tries] do
      if let some t ← trial1 st st.facts h st.facts[h]! then
        if let some (h', d) := t.to then
          let l := m.getD (h, h') #[]
          if l.size < 900 then m := m.insert (h, h') (l.push (t.src, d))
  return m.toList

structure Told1 where
  rows : List String
  lean : String := ""
  more : String := ""
  facts : String := ""
  last : String := ""

def apartOf (w : Want) : Bool :=
  let link (c : Heap.Cell) : Bool := match c with | .link .. => true | _ => false
  let near := (w.args.filter (·.2.isPtr)).length + w.globs.length
  2 ≤ near + (w.shapes.map fun s => s.bufs.length + (s.cells.filter (link ·.2)).length).sum

def tell (r : OutRow.Req) (w : Want) (l : OLifted) (drops : List (Nat × Nat) := []) (hushed : Option Hushed := none) : R Told1 := do
  let w := { w with lits := OutRow.litsOf l }
  let ns := l.o.u.heads.map (·.params.length)
  let origin := l.blocks
  let l := if hushed.isSome then { l with blocks := A64Safe.Chk.hush l.blocks } else l
  let base := l.blocks
  let bs := A64Safe.Chk.onces ns base
  let (ns, l) := if A64Safe.Chk.fitting ns base && bs != base then (ns, { l with blocks := bs }) else ([], l)
  let row (pc kind v thm why : String) : String := "\t".intercalate [r.name, pc, kind, v, thm, why]
  let pac := OutRow.cpuNote l
  let wild := l.blocks.any fun b => b.moves.any fun m => match m with | .ask _ g => g ≥ regBase | _ => false
  let loose := r.unknown ++ if wild then ["the function that a pointer leads to"] else []
  let kept := (l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .deal _ _ D _ _ => some D.name | _ => none).eraseDups
  let stops := OutRow.stopsOf l
  let heapy := !noHeap w.shapes || w.args.any fun (_, k) => match k with | .blk .. => true | _ => false
  let mark := (if kept.isEmpty then "" else s!"; rests on the contract of {", ".intercalate kept}") ++ if loose.isEmpty then "" else s!"; assumes of {", ".intercalate loose}: it returns, keeps x19-x30, sp, d8-d15, the caller's frame and the code, and leaves everything mapped, so a use after free does not show"
  let names := (if w.args.any (·.2.isPtr) then ["buffers"] else []) ++ (if apartOf w then ["objects:apart"] else []) ++ (if w.shapes.isEmpty then [] else ["fields"]) ++
    (if w.shapes.any fun s => s.cells.any fun (_, c) => match c with | .link _ _ true none => true | _ => false then ["links"] else []) ++
    (if w.globs.isEmpty then [] else ["globals"]) ++ (if OutRow.hasPac l.o.u then ["no_pac"] else []) ++ (if heapy then ["blocks"] else []) ++
    OutRow.contractNames kept ++ r.unknown.map (fun s => s!"callee:{s}") ++ OutRow.byPointer r l ++ (if hushed.isSome then ["addresses"] else [])
  let quiet := if hushed.isSome then "; no check of the compiler is reached; each pointer argument is aligned for its type, and each pointer lies with all its bytes in the lower 2 ^ 52 addresses" else ""
  let given := (if names.isEmpty then "" else s!"; [assume {" ".intercalate names}]") ++ quiet ++ mark ++ pac
  let given := if names.contains "links" then given ++ "; following the links ends and no node is reached twice, so a ring, a pair of links in both directions, a link to the parent and a node inside another object are left out" else given
  let seen ← drive1 w l [0, 1, 2, 3, 5, 8, 9, 16, 17, 33] 14 260
  let seen ← if seen.bad.isSome || seen.slip.isSome || seen.maybe.isSome || kept.isEmpty || !w.shapes.isEmpty then pure seen else do
    let big ← drive1 w l [255, 256, 257, 4096, 16384, 65535, 65536] 2 60
    pure { seen with bad := big.bad }
  let noThm (t : String) : String := if t != "" then "" else if r.strangers.isEmpty then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
  let badWit (c : Cx1) (e : Evt) (wit : String × BitVec 64 × List String) : Told1 :=
    let (t, addr, ts) := wit
    let was (p : BitVec 64) : Bool := e.dead.any fun (q, n) => (p - q).toNat < n || p == q
    let kind := if e.why == "a call through a null pointer" then "null" else if e.why != "" then (if was e.a then "freed_twice" else "contract") else if e.a.toNat < 65536 then "null" else if was e.a then "freed" else "outside"
    let what := if e.why != "" then e.why else if e.sp then s!"a callee is asked to {if e.st then "write" else "read"} {e.len} bytes at" else s!"{if e.st then "store" else "load"} of {e.len} bytes at"
    let spot := if e.why == "a call through a null pointer" then "" else if was e.a then " memory that was given to free" else " " ++ placeText w c e.a
    ⟨[row (hx (addr - 0x10000#64).toNat) kind "input" (r.name ++ ".leaves") s!"{what}{spot} with {describe w c}{OutRow.searchTags r ts}"], t, "", "", ""⟩
  let slipWit (c : Cx1) (st : Bool) (off : BitVec 64) (n : Nat) (wit : String × BitVec 64 × List String) : Told1 :=
    let (t, addr, ts) := wit
    let size := l.o.u.size
    ⟨[row (hx (addr - 0x10000#64).toNat) "outside" "input" (r.name ++ ".leaves") s!"{if st then "store" else "load"} of {n} bytes at byte {off.toInt} of the function's own frame area, which has {size}; arguments {describe w c}{OutRow.searchTags r ts}"], t, "", "", ""⟩
  if let some (c, e, seed) := seen.bad then
    if let some wit := hit1 r w l c e.pc seed then
      return badWit c e wit
    let witPac := (if names.isEmpty then "" else s!"; [assume {" ".intercalate names}]") ++ pac
    let was (p : BitVec 64) : Bool := e.dead.any fun (q, n) => (p - q).toNat < n || p == q
    let kind := if e.why == "a call through a null pointer" then "null" else if e.why != "" then (if was e.a then "freed_twice" else "contract") else if e.a.toNat < 65536 then "null" else if was e.a then "freed" else "outside"
    let what := if e.why != "" then e.why else if e.sp then s!"a callee is asked to {if e.st then "write" else "read"} {e.len} bytes at" else s!"{if e.st then "store" else "load"} of {e.len} bytes at"
    let spot := if e.why == "a call through a null pointer" then "" else if was e.a then " memory that was given to free" else " " ++ placeText w c e.a
    return ⟨[row (hx (4 * e.pc)) kind "input" "" s!"{what}{spot} with {describe w c}{noThm ""}{mark}{witPac}"], "", "", "", ""⟩
  if let some (c, st, off, n, seed) := if l.blocks.any fun b => tested b.body then none else seen.slip then
    let size := l.o.u.size
    let away := off.toNat + n > size
    if away then
      if let some wit := hit1 r w l c 0 seed then
        return slipWit c st off n wit
    let vague := if OutRow.sureOf l then OutRow.beside l loose away else OutRow.guessed
    return ⟨[row "" (if away then "outside" else "unwritten") (if vague == "" && loose.isEmpty then "input" else "unknown") "" s!"{if st then "store" else "load"} of {n} bytes at byte {off.toInt} of the function's own frame area, which has {size}; arguments {describe w c}{if vague == "" then noThm "" else vague}{mark}{pac}"], "", "", "", ""⟩
  if !seen.odd.isEmpty then return ⟨[row "" "outside" "unknown" "" s!"a call of {", ".intercalate seen.odd} with a text or with memory of the own frame{given}"], "", "", "", ""⟩
  if let some pc := seen.maybe then return ⟨[row (hx (4 * pc)) "outside" "unknown" "" s!"the access is not known to stay inside after an answer of a callee, a free of a buffer, or a load from a table of pointers{given}"], "", "", "", ""⟩
  let far ← drive1 w l (lvls1 w) 16 420 (some seen) (bend w)
  if let some (c, e, seed) := far.bad then
    if let some wit := hit1 r w l c e.pc seed then
      return badWit c e wit
  if let some (c, st, off, n, seed) := if l.blocks.any fun b => tested b.body then none else far.slip then
    if off.toNat + n > l.o.u.size then
      if let some wit := hit1 r w l c 0 seed then
        return slipWit c st off n wit
  if far.bad.isSome || far.slip.isSome then return ⟨[row "" "outside" "unknown" "" s!"no relation found that keeps the access inside; {seen.runs} runs stay inside{given}"], "", "", "", ""⟩
  if let some pc := far.maybe then return ⟨[row (hx (4 * pc)) "outside" "unknown" "" s!"the access is not known to stay inside after an answer of a callee, a free of a buffer, or a load from a table of pointers{given}"], "", "", "", ""⟩
  let seen := far
  let st0 := begin w l seen
  let ⟨st, wide, kept', weak⟩ ← study2 st0 40 150
  let wide := thinned wide
  let kept' := thinned kept'
  let drops ← withDrops kept' drops
  let tw (s : Study1) (strict : Bool) (mes : Option (Array (List Mes1))) : Tw := ⟨w, s, strict, mes, false, [], ns, if hushed.isSome then origin else base, hushed⟩
  let said := String.join ((List.range l.blocks.length).map fun h =>
    s!"{r.name} {hx (4 * (l.o.u.heads.toArray[h]!).pc)} ({", ".intercalate ((l.names.toArray)[h]!)}): {" ∧ ".intercalate (factL (tw st false none) h ((l.names.toArray)[h]!) "L" "A" "N")}\n")
  if !st0.missing.isEmpty then return ⟨[row "" "outside" "unknown" "" s!"no place in the given memory fits all runs of {st0.missing.length} accesses{given}"], "", "", said, ""⟩
  if !weak.isEmpty then return ⟨[row (", ".intercalate (weak.map fun p => hx (4 * p))) "outside" "unknown" "" s!"no relation found that keeps the access inside; {seen.runs} runs stay inside{given}"], "", "", said, ""⟩
  let whole := l.blocks.all plainB
  let many := l.blocks.any fun b => b.moves.any fun m => !lone m
  let gmap := r.gmap
  let once := ", once Lean accepts the theorem"
  let own := if whole then "" else " while the run stays in its own frame area and reads there only bytes that it wrote; no proof that it does"
  let out := row "" "outside" (if whole then "open" else "part") (r.name ++ ".outside") s!"no access outside the given memory{if kept.isEmpty then "" else ", every call is given what its contract asks"}{own}{once}{given}"
  let strange := !r.strangers.isEmpty || many
  let loose := srcT r.name (tw wide false none) gmap strange
  if !whole then
    return ⟨[out, row "" "whole" "unknown" "" "an indexed own frame: no theorem on the end of the run"], srcT r.name (tw st false none) gmap strange, loose, said, srcT r.name { tw kept' false none with drops := drops } gmap strange⟩
  let mes := findMes st (← edgesOf st seen 120)
  let ends := row "" "whole" "open" (r.name ++ ".settled") s!"the run ends and returns{if stops.isEmpty then "" else s!" or stops in {", ".intercalate stops}, which does not return"}, no division by 0, no smallest / -1, no shift amount past the width{if (OutRow.shiftRows r).isEmpty then "" else ", shifts of vectors apart"}{once}{given}"
  match mes with
  | some m => return ⟨[out, ends], srcT r.name { tw st true (some m) with many := many } gmap strange, loose, said ++ s!"{r.name} {repr m}\n", srcT r.name { tw kept' true (some m) with many := many, drops := drops } gmap strange⟩
  | none => return ⟨[out, row "" "end" "unknown" "" "no measure found that falls in every turn"], srcT r.name (tw st false none) gmap strange, loose, said, srcT r.name { tw kept' false none with drops := drops } gmap strange⟩

def dropOf (s : String) : Option (Nat × Nat) :=
  match s.splitOn ":" with
  | ["drop", h, k] => do return (← h.toNat?, ← k.toNat?)
  | _ => none

def special (l : String) (calm : OutRow.Req → OLifted → Option Hushed := fun _ _ => none) : Option (Told1 × String) :=
  let ws := (l.splitOn " ").filter (· ≠ "")
  let drops := ws.filterMap dropOf
  let l := if drops.isEmpty then l else " ".intercalate (ws.filter fun s => (dropOf s).isNone)
  if !isMine l then none else
  match requestOf l with
  | none => some (⟨[], "", "", "", ""⟩, "")
  | some (r, w) =>
    let fail (s : String) : Option (Told1 × String) := some (⟨["\t".intercalate [r.name, "", "outside", "unknown", "", s]], "", "", "", ""⟩, r.name)
    if !r.odd.isEmpty then fail s!"not lifted: {oddsText r.odd}"
    else match planO (OutRow.askOf r []) with
      | .error e => fail s!"not lifted: {e.text}"
      | .ok l =>
        let one (h : Option Hushed) : Told1 := ((tell r w l drops h).run 0x1234567).1
        let t := match calm r l with
          | none => one none
          | some h => let t := one (some h); if t.lean == "" then one none else t
        some t |>.map fun t => ({ t with rows := OutRow.shiftRows r ++ OutRow.strayRows r ++ OutRow.writeRows r l ++ t.rows }, r.name)

def liftedOf (l : String) : Option (OutRow.Req × OLifted) := do
  let ws := ((l.splitOn " ").filter (· ≠ "")).filter fun s => (dropOf s).isNone
  let (r, _) ← requestOf (" ".intercalate ws)
  if !r.odd.isEmpty then none
  let l ← (planO (OutRow.askOf r [])).toOption
  return (r, l)

def writeMine (out : String) (facts : Bool) (l : String) (hushed : Option Hushed := none) : IO (Option String) := do
  match special l fun _ _ => hushed with
  | none => return none
  | some (_, "") => return some s!"bad request: {l}\n"
  | some (t, name) =>
    if facts then IO.eprint t.facts
    for (s, e) in [(t.lean, ".lean"), (t.more, ".more"), (t.last, ".last")] do if s != "" then
      IO.FS.writeFile (out ++ "/" ++ name ++ e) ((if hushed.isSome then "import A64Safe.HeapCalm\nimport A64Safe.ChkParts\nimport A64Safe.LiveVc\n" else "import A64Safe.HeapOnce\n") ++ "import A64Run.KnowTable\nimport A64Safe.HeapTac\nimport A64Safe.OutHit\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n" ++ (if e == ".last" then "set_option maxHeartbeats 1000000\n" else "") ++ "\nopen A64 A64Run A64Safe.Heap\n\n" ++ s)
    return some (String.join (t.rows.map (· ++ "\n")))

end A64Safe.HeapRow
