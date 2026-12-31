import A64Safe.OutText
import A64Safe.OutGuard
import A64Safe.OutHit
import A64Safe.OutAllFind
import A64Safe.LentFind
import A64Safe.KnowAim
import A64Safe.Fixed
import A64Safe.EndFind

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
  else if s == "f" then some { wd := .x, live := true }
  else if s.startsWith "t" then (s.drop 1).toString.toNat?.map fun z => { wd := .x, size := z, text := true }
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

def sectOf? (s : String) : Option (Nat × List (BitVec 8)) :=
  if s.startsWith "^=" then
    match (s.drop 2).toString.splitOn ":" with
    | [k, b] => k.toNat?.bind fun k => (hexBytes? b).map fun b => (k, b)
    | _ => none
  else none

def restOf? (s : String) : Option String := if s.startsWith "&?" then some (s.drop 2).toString else none

structure Table where
  names : List String
  sec : String
  deriving DecidableEq, Repr

def tabOf? (s : String) : Option (Nat × Table) :=
  if s.startsWith "=" then
    match (s.drop 1).toString.splitOn ":" with
    | [j, names, sec] => if sec == "" then none else j.toNat?.map fun j => (j, ⟨(names.splitOn ",").filter (· ≠ ""), sec⟩)
    | _ => none
  else none

def wordOf? (s : String) : Option (Nat × Nat) :=
  if s.startsWith "?" then
    match ((s.drop 1).toString.splitOn ":").mapM (·.toNat?) with
    | some [j, d] => some (j, d)
    | _ => none
  else none

def wordsFrom (n : Nat) : List (Nat × Nat) → List Nat × List (Nat × Nat)
  | [] => ([], [])
  | (j, d) :: t =>
    let (gs, ws) := if d == 0 then ([0], [(j, n)]) else ([8, 0], [(j, n), (n, n + 1)])
    let (gs', ws') := wordsFrom (n + gs.length) t
    (gs ++ gs', ws ++ ws')

def isGlobTok (s : String) : Bool := s.startsWith "?" || s.startsWith "=" || s.startsWith "$" || s.startsWith "#" || s.startsWith "^" || s.startsWith "&"

def firmOf? (s : String) : Option (Nat × String) :=
  if s.startsWith "&!" then
    match (s.drop 2).toString.splitOn ":" with
    | [k] => k.toNat?.map fun k => (k, "")
    | [k, sec] => k.toNat?.map fun k => (k, sec)
    | _ => none
  else none

def heldOf? (s : String) : Option (Nat × Deal) :=
  if s.startsWith "&" then
    match (s.drop 1).toString.splitOn "|" with
    | [k, spec] => k.toNat?.bind fun k => (Deal.parse s!"the function that the call at +0x{String.ofList (Nat.toDigits 16 (4 * k))} reaches" spec).map fun D => (regBase + k, D)
    | _ => none
  else none

def dealOf? (s : String) : Option Deal :=
  match s.splitOn "|" with
  | [n] => Deal.find n
  | [n, spec] => Deal.parse n spec
  | _ => none

def hasPac (u : Fn) : Bool :=
  u.code.any fun s => match s with
    | .word w => pacHint w
    | _ => false

def hasAtom (u : Fn) : Bool :=
  u.code.any fun s => match s with
    | .word w => match A64.decode w with
      | some i => (A64Run.atomOf i).isSome || (match i with | .clrex _ => true | _ => false)
      | none => (lax w).isSome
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

inductive ArgForm where
  | null (c : Count)
  | upto (k : Nat)
  | cases (k : Nat) (l : List (Nat × Nat × Nat))
  deriving Repr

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
  deals : List (Nat × Deal) := []
  ghosts : List Nat := []
  datas : List (Nat × List (BitVec 8)) := []
  tabs : List (Nat × Table) := []
  words : List (Nat × Nat) := []
  edges : List Border.Edge := []
  strays : List Nat := []
  held : List (Nat × Aim.Src) := []
  firm : List (Nat × String) := []
  fixed : Bool := false
  rests : List String := []
  sects : List (Nat × List (BitVec 8)) := []
  forms : List (Nat × ArgForm) := []
  line : String := ""

def section_ : String := "globals:section"

def Req.names (r : Req) : List String := (r.rests ++ if r.merged.isEmpty && !r.areas.any (·.guess) then [] else [section_]).eraseDups

def Req.hazy (r : Req) : List Nat := (List.range r.globs.length).filter fun m =>
  r.firm.any (·.1 == m) && !r.tabs.any (·.1 == m) && (r.datas.lookup m).map (·.length) != r.globs[m]?

def tableName (s : String) : String := if s == "" then "table:fixed" else "table:fixed:" ++ s

def Req.zeroNames (r : Req) (text : String) : List String :=
  if (text.splitOn "A64Safe.ZerosHold").length < 2 then [] else
  let said := match text.splitOn " : A64Safe.Zeros := " with
    | _ :: t :: _ => (t.splitOn "\n").headD ""
    | _ => ""
  (((List.range r.globs.length).filter fun m => (said.splitOn s!"(g{m}, ").length > 1).map fun m => tableName ((r.firm.lookup m).getD "")).eraseDups

def Req.solid (r : Req) : List Nat := (r.datas.filter fun (m, b) => !b.isEmpty && b.length ≤ 512 && r.globs[m]? == some b.length).map (·.1)

def Req.still (r : Req) : List Nat := (r.datas.map (·.1) ++ r.tabs.map (·.1) ++ r.firm.map (·.1)).eraseDups

def Req.fixedNames (r : Req) : List String :=
  ((r.tabs.map (·.2.sec) ++ if r.fixed then r.solid.map fun m => (r.firm.lookup m).getD "" else []).eraseDups).map tableName

def Req.placeOf (r : Req) (m : Nat) : String := match r.firm.lookup m with
  | none | some "" => ""
  | some s => " in " ++ s

def Req.unknown (r : Req) : List String := (r.strangers.zipIdx.filter fun (_, g) => !r.deals.any (·.1 == g)).map (·.1)

def hexOf (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def twice (n : Nat) (gmap : List (Nat × Nat × Nat)) (code : List Slot) : Bool :=
  gmap.any fun (k, _, _) => k < n || code.any (isGotAt k)

def reqOf0 (l : String) : Option Req :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "fn" :: name :: ret :: argc :: rest => do
    let n ← argc.toNat?
    let args ← (rest.take n).mapM argOf
    let rest := rest.drop n
    let cc ← (rest.headD "0").toNat?
    let cs := (rest.drop 1).take cc
    let known := cs.filter (!·.startsWith "!")
    let strange := cs.filter (·.startsWith "!")
    let order := known ++ strange
    let raw := rest.drop (1 + cc)
    let globs0 := raw.filterMap globOf?
    let gmap0 := raw.filterMap gmapOf?
    let blobs := blobsOf raw
    let rmap := rmapOf raw
    let solid := globs0 ++ blobs.map fun bs => bs.length
    let texts := (args.zipIdx.filter fun (a, _) => a.text).map (·.2)
    let (more, words) := wordsFrom (solid.length + texts.length) (raw.filterMap wordOf?)
    let globs := solid ++ (texts.map fun _ => 0) ++ more
    let args := args.zipIdx.map fun (a, i) => if a.text then { a with cnt := .arg (args.length + solid.length + texts.idxOf i) } else a
    let deals := (order.zipIdx.filterMap fun (s, g) => (dealOf? (if s.startsWith "!" then (s.drop 1).toString else s)).map fun D => (g, D)) ++ raw.filterMap heldOf?
    let gmap := gmap0 ++ rmap.map fun (k, b, off) => (k, globs0.length + b, off)
    let codeRaw := raw.filter fun s => !isMeta s && !isGlobTok s
    let slot (s : String) : Slot :=
      if let some d := dataSlot? s then d
      else if s.startsWith "@" then .call (order.idxOf (cs.getD ((s.drop 1).toString.toNat!) ""))
      else .word (BitVec.ofNat 32 (hexOf s))
    return { name := name, ret := (if ret == "w" then .w else .x), fret := ret == "d", args := args, callees := known
             strangers := strange.map (fun s => (((s.drop 1).toString.splitOn "|").headD "")), deals := deals
             ghosts := (List.range texts.length).map (solid.length + ·), datas := blobs.zipIdx.map fun (b, i) => (globs0.length + i, b)
             code := codeRaw.map slot, data := dataOf raw
             odd := codeRaw.filter (·.startsWith "!") ++ if twice (dataOf raw).length gmap (codeRaw.map slot) then ["!both:constant"] else [], globs := globs, gmap := gmap, areas := raw.filterMap areaOf?
             tabs := raw.filterMap tabOf?, words := words, edges := Border.edgesOf raw, strays := Border.oddsOf raw, firm := raw.filterMap firmOf?, rests := raw.filterMap restOf?, sects := raw.filterMap sectOf? }
  | _ => none

def askOf (r : Req) (cs : List Callee) : A64Run.OutPlan.Ask :=
  { code := r.code, args := r.args.map (·.wd), ret := r.ret, callees := cs, locs := locsOf r.args, fret := r.fret, data := r.data, globs := r.globs, gmap := r.gmap, deals := r.deals
    edges := (Border.places r.edges).map fun e => (e.below, e.size) }

def reqOf (l : String) : Option Req :=
  (reqOf0 l).map fun r =>
    let ps := Aim.pins (askOf r []) ((r.args.zipIdx.filter fun (a, _) => a.size > 0 || a.text || a.live).map (·.2)) (((l.splitOn " ").filter (·.startsWith "&")).filterMap Aim.srcOf?)
    { r with deals := r.deals ++ ps.map (fun (k, _, D) => (k, D)), held := ps.map fun (k, s, _) => (k, s) }

def allArgsOf (r : Req) : List Arg :=
  r.args ++ r.globs.zipIdx.map fun (sz, m) =>
    if r.ghosts.contains m then { wd := .x, ghost := true }
    else if sz == 0 && r.words.any (·.2 == m) then { wd := .x, ghost := true, held := true }
    else { aim := (r.words.lookup m).map (r.args.length + ·), wd := .x, size := 1, cnt := .lit sz, data := (r.datas.lookup m).getD [], tab := (r.tabs.lookup m).isSome, fix := r.fixed && r.solid.contains m }

def allArgsL (r : Req) (l : OLifted) : List Arg :=
  let as := allArgsOf r
  as ++ blockArgs l as.length

def joined (parts : List (Nat × List (BitVec 8))) : List (BitVec 8) :=
  (parts.mergeSort fun a b => a.1 ≤ b.1).foldl (fun l p => if p.1 == l.length then l ++ p.2 else l) []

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
      ghosts := r.ghosts.map idx
      datas := (r.datas.filter fun (j, _) => !gone.contains j && j != a.j).map (fun (j, b) => (idx j, b)) ++
        (match (r.sects.lookup sec).filter (·.length == a.size) with
          | some l => [(idx a.j, l)]
          | none => match joined ((a :: t).filterMap fun b => (r.datas.lookup b.j).map fun l => (b.off, l)) with | [] => [] | l => [(idx a.j, l)])
      firm := (r.firm.map (fun p => (idx p.1, p.2)) ++ r.datas.map (fun p => (idx p.1, ""))).eraseDups
      tabs := (r.tabs.filter fun (j, _) => !gone.contains j && j != a.j).map fun (j, n) => (idx j, n)
      words := r.words.map fun (j, k) => (idx j, idx k)
      deals := r.deals.filter fun (k, _) => !r.held.any fun (q, s) => q == k && s.isCell
      merged := idx a.j :: r.merged.map idx }

def Req.crossed (r : Req) (s : Seen) : Option Nat :=
  match s.bad with
  | none => none
  | some (_, c, e, _) =>
    let (i, d) := nearest c e.a
    (r.areas.find? fun a => r.args.length + a.j == i).bind fun a =>
      if 0 ≤ d + a.off && d + a.off + (if e.why == "" then e.n else 1) ≤ a.size then some a.sec else none

def settle : Nat → Req → OLifted → Seen → R (Req × OLifted × Seen)
  | 0, r, l, s => return (r, l, s)
  | n + 1, r, l, s =>
    match r.crossed s with
    | none => return (r, l, s)
    | some sec =>
      let wide := r.widen sec
      match planO (askOf wide []) with
      | .error _ => return (r, l, { s with bad := none })
      | .ok l => do settle n wide l (← drive l (allArgsL wide l) lvls 14 160)

def sizeText (r : Req) : String :=
  String.join ((r.merged.map fun m => s!"; g{m} is a whole section of {r.globs.getD m 0} bytes, an index from one variable into the next is not seen") ++
    (r.areas.filter (·.guess)).map fun a => s!"; no symbol gives the size of g{a.j}, {r.globs.getD a.j 0} bytes are taken")

def countText (args : List Arg) (argc : Nat) (c : Cx) : String :=
  ", ".intercalate (((c.as.zip args).zipIdx.filter fun ((v, a), _) => !a.block || natOf v != 0).map fun ((v, a), j) =>
    if a.size > 0 then s!"{bufName argc j ((args.filter fun a => !a.block).length - argc)} -> {match (c.bufs.find? (·.1 == j)) with | some (_, _, n) => toString n | none => "?"} bytes" else s!"a{j} = {natOf v}")

structure Verdict where
  row : String
  more : String := ""
  facts : String := ""
  lean : String := ""

def onlyWords (r : Req) : Bool :=
  r.code.all fun s => match s with | .word _ => true | _ => false

def startOf (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) : State :=
  let q : Mach := startMach c seed
  let at_ (k : Nat) : BitVec 64 := BitVec.ofNat 64 (((c.as.zipIdx.find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0)
  poised 0x10000#64 0x7fff0000#64 l.o.u.sig.depth ((List.range 8).map at_)
    (r.code.filterMap fun s => match s with | .word w => some w | _ => none)
    (c.bufs.toList.map fun (_, p, n) => (p, (List.range n).map fun k => BitVec.ofNat 8 (byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat))
    ((List.range 8).map fun k => at_ (64 + k))

def stopOf (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) : Option Nat :=
  if !r.strangers.isEmpty || !r.data.isEmpty || !r.globs.isEmpty || !onlyWords r then none else
  (stopsAt 2000 (startOf r l c seed)).bind fun pc =>
    let k := (pc - 0x10000#64).toNat / 4
    match r.code[k]? with
    | some (.word w) => if w == 0xd65f03c0#32 then none else some k
    | _ => none

def hitText (r : Req) (l : OLifted) (c : Cx) (e : Ev) (seed : UInt64) : String :=
  if !r.strangers.isEmpty || !r.data.isEmpty || !r.globs.isEmpty || !onlyWords r then "" else
  if c.bufs.any (fun (_, _, n) => n > 4096) then "" else
  if c.bufs.foldl (fun acc (_, _, n) => acc + n) 0 > 16384 then "" else
  let words := r.code.filterMap fun s => match s with | .word w => some s!"0x{String.ofList (Nat.toDigits 16 w.toNat)}#32" | _ => none
  let hex (n : Nat) (w : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"
  let q : Mach := startMach c seed
  let bufs := c.bufs.toList.map fun (_, p, n) =>
    s!"({hex p.toNat 64}, {ls (fun k => s!"{(byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat}#8") (List.range n)})"
  let depth := l.o.u.sig.depth
  let at_ (k : Nat) : Nat := ((c.as.zipIdx.find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0
  let regs (b : Nat) : String := ls (fun k => hex (at_ (b + k)) 64) (List.range 8)
  s!"def {r.name}.start (u : Unsaid) : State :=\n  A64Safe.poised 0x10000#64 0x7fff0000#64 {depth} {regs 0}\n    {wrapWords words}\n    [{", ".intercalate bufs}]{if r.args.any (·.fl) then "\n    " ++ regs 64 else ""} (unsaid := u)\n\n" ++
  s!"theorem {r.name}.leaves (u : Unsaid) : ∃ i t, i < 2000 ∧ runN i ({r.name}.start u) = some t ∧ t.pc = {hex (0x10000 + 4 * e.pc) 64} ∧ next1 t = none :=\n  A64Safe.stops_run 2000 _ _ (by kernel_rfl)\n\n#print axioms {r.name}.leaves\n\n"

def isFree : Move → Bool
  | .deal _ _ D _ _ => D.frees.isSome
  | _ => false

def isFresh : Move → Bool
  | .deal _ _ D _ _ => match D.back with
    | .fresh _ => true
    | _ => false
  | _ => false

def nexts (l : OLifted) (h : Nat) : List Nat := ((l.blocks[h]?).map fun b => (jumpEs b.body).map (·.1)).getD []

def reach (l : OLifted) : Nat → List Nat → List Nat
  | 0, hs => hs
  | n + 1, hs => reach l n (hs ++ hs.flatMap (nexts l)).eraseDups

def cpuNote (l : OLifted) : String :=
  let pac := if hasPac l.o.u then "; assumes a CPU without pointer authentication (hints such as paciasp and autiasp leave x30 unchanged)" else ""
  let words := l.o.u.code.filterMap fun s => match s with | .word w => some w | _ => none
  let pac := pac ++ tableNote words ++ wideNote words
  let pac := pac ++ if l.o.u.code.any isGot then "; an address that the code reads from the table of addresses is that of the variable this object defines, and nothing writes the table [assume got:fixed]" else ""
  pac ++ (if hasAtom l.o.u then "; reads atomic instructions as one thread runs them, an exclusive store may fail [assume one_thread] [assume aligned:atomic]" else "") ++
    (if noTls l.o.u.code then "" else "; a thread-local variable lies at its offset from the thread pointer, and no other thread has its address [assume tls:block]")

def outNames (kept : List String) : List String :=
  if kept.any (·.startsWith "__aarch64_") then ["one_thread", "aligned:atomic"] else []

def sureOf (l : OLifted) : Bool := l.blocks.all fun b => b.moves.all fun m => match m with | .free => false | _ => true

def guessed : String := "; the run needs a value that the model leaves open, so it decides nothing"

def dimmed : String := "; the run invented bytes of a constant table, so it decides nothing"

def dim (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) (steps : Nat := 1200) : R Bool := do
  let hazy := r.hazy.map (r.args.length + ·)
  if hazy.isEmpty then return false
  let bs := l.blocks.toArray
  let spots := c.bufs.toList.filter fun (i, _, _) => hazy.contains i
  let mut c := c
  let mut q : Mach := startMach c seed
  let mut h := 0
  let mut as := c.as.take c.bArg
  let mut ps := c.provs.take c.bArg
  for _ in [0:steps] do
    let (x, q') ← goBlk false l.o.u.sig.ret bs[h]! as { q with tr := #[] } ps
    for e in q'.tr do
      if !e.st && spots.any fun (_, p, n) => (e.a - p).toNat + (if e.why == "" then e.n else 1) ≤ n then return true
      if !isDeep c e && !inside1 c e then return false
    q := q'
    c := c.relive q'.blocks
    match x with
    | .ret _ | .stuck _ => return false
    | .jump h' as' ps' =>
      h := h'
      as := as'
      ps := ps'
  return false

def beside (l : OLifted) (loose : List String) (away : Bool) : String :=
  if away then (if firm l.o.u then "" else "; the area was guessed and the frame goes on beside it, so it decides nothing")
  else if loose.isEmpty then "" else "; a callee may have written them, so it decides nothing"

def strayRows (r : Req) : List String := r.strays.map fun k => s!"{r.name}\t{hx (4 * k)}\tcrosses\tunknown\t\t{Border.oddText}"

def writeRows (r : Req) (l : OLifted) : List String :=
  (Fixed.writes l r.args.length r.globs.length r.still).map fun k =>
    s!"{r.name}\t{hx (4 * k)}\ttable_write\tunknown\t\ta store here may reach a constant table, and the theorem about accesses does not tell a store from a load"

def shiftRows (r : Req) : List String :=
  r.code.zipIdx.filterMap fun (s, k) => match s with
    | .word w => if vecShift w then some s!"{r.name}\t{hx (4 * k)}\tshift\tunknown\t\t{vecShiftText}" else none
    | _ => none

def keptOf (l : OLifted) : List String :=
  (l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .deal _ _ D _ _ => some D.name | _ => none).eraseDups

def contractNames (kept : List String) : List String :=
  kept.map Aim.nameOf ++ outNames kept

def stopsOf (l : OLifted) : List String :=
  (l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .deal _ _ D _ _ => if D.gone then some (Aim.bare D.name) else none | _ => none).eraseDups

def ledTo (r : Req) (l : OLifted) : Option (List String) :=
  let start := Aim.startOf r.args.length r.globs.length [] ((r.args.zipIdx.filter fun (a, _) => a.size > 0 || a.text || a.live).map (·.2))
  let ps := (Aim.lives l.blocks.toArray start).filter fun (pc, _) => !r.deals.any (·.1 == regBase + pc)
  let asked := l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .ask _ g => if g ≥ regBase then some (g - regBase) else none | _ => none
  let names : Nat × Aim.Src → Option (List String) := fun (_, s) => match s with
    | .cell j => (r.tabs.lookup j).map fun (t : Table) => t.names
    | _ => none
  if ps.isEmpty || asked.any (fun pc => !ps.any (·.1 == pc)) then none else (ps.mapM names).map fun (l : List (List String)) => l.flatten.eraseDups

def byPointer (r : Req) (l : OLifted) : List String :=
  if l.blocks.any fun b => b.moves.any fun m => match m with | .ask _ g => g ≥ regBase | _ => false then (ledTo r l).elim ["callee:pointer"] (·.map ("callee:" ++ ·)) else []

def restsOn (r : Req) (l : OLifted) : List String :=
  contractNames (keptOf l) ++ r.unknown.map ("callee:" ++ ·) ++ byPointer r l

def premisesOf (mark text : String) : List String :=
  (((text.splitOn s!" ({mark}").drop 1).map fun s => "a" ++ (s.takeWhile Char.isDigit).toString).eraseDups

def roomNames (text : String) : List String :=
  (premisesOf "hnn" text).map ("not_null:" ++ ·) ++ (premisesOf "hzp" text).map ("ends:" ++ ·) ++ if (text.splitOn " (hap").length > 1 then ["objects:apart"] else []

def roomNote (text : String) : String :=
  let names := roomNames text
  let of (head : String) : String := ", ".intercalate ((names.filter (·.startsWith head)).map fun n => (n.drop head.length).toString)
  if names.isEmpty then "" else
    (if of "not_null:" == "" then "" else s!"; a pointer to a function is not null: {of "not_null:"}") ++ (if of "ends:" == "" then "" else s!"; a text ends with a zero byte: {of "ends:"}") ++
      (if names.contains "objects:apart" then "; the buffers lie apart from each other" else "") ++ s!" [assume {" ".intercalate names}]"

def outsideRow (r : Req) (l : OLifted) (seen : Seen) (ends : Option Ends.Cert := none) : R Verdict := do
  let head := s!"{r.name}\t"
  let pac := cpuNote l
  let loose := r.unknown
  let wild := l.blocks.any fun b => b.moves.any fun m => match m with | .ask _ g => g ≥ regBase | _ => false
  let aims := if wild then ledTo r l else none
  let loose := loose ++ if wild then aims.getD ["the function that a pointer leads to"] else []
  let kept := keptOf l
  let mark := (if r.tabs.isEmpty then "" else s!"; {", ".intercalate (r.tabs.map fun (j, t) => s!"g{j} in {t.sec}")}: a constant table in a section that the object marks as read-only after the start; it holds no null, and nothing writes it") ++ (if r.words.isEmpty then "" else s!"; {", ".intercalate (r.words.map fun (j, _) => s!"g{j}")}: the word that the stack check compares and the place that leads to it, both apart from the buffers, and nothing writes them while the function runs") ++ (if kept.isEmpty then "" else s!"; rests on the contract of {", ".intercalate kept}") ++ if loose.isEmpty then "" else s!"; assumes of {", ".intercalate loose}: it returns, keeps x19-x30, sp, d8-d15, the caller's frame and the code, and leaves everything mapped, so a use after free does not show"
  let ptrs := r.args.zipIdx.filterMap fun (a, j) => if a.size > 0 then some s!"a{j}" else none
  let gnames := r.globs.zipIdx.map fun (_, m) => s!"g{m}"
  let allPtrs := ptrs ++ gnames
  let fspecs := fieldSpecsOf r.args
  let fnote := if r.strangers.isEmpty && !fspecs.isEmpty then
    s!"; assumes of {", ".intercalate (fspecs.zipIdx.map fun ((_, oi, fs), k) => s!"f{k} at a{oi}+{fs.off}")}: valid pointer slots holding mapped buffers apart from writes"
    else ""
  let argc := r.args.length
  let lent := if allPtrs.isEmpty then "" else s!"; assumes of {", ".intercalate allPtrs}: mapped for the whole length, not past the end of the address space, apart from the function's frame and code" ++ sizeText r
  let allA := allArgsL r l
  let whole := l.blocks.all fun b => plainB b
  let sure := sureOf l
  let own := if whole then "" else " while the run stays in its own frame area and reads there only bytes that it wrote; no proof that it does"
  let names := contractNames kept ++ r.unknown.map (fun n => "callee:" ++ n) ++ (if wild then (if seen.stray then none else aims).elim ["callee:pointer"] (·.map ("callee:" ++ ·)) else [])
  let names := names ++ r.names ++ r.fixedNames ++ (if r.words.isEmpty then [] else ["guard:fixed"])
  let mark := mark ++ if r.fixed then s!"; {", ".intercalate (r.solid.map fun m => s!"g{m}{r.placeOf m}")}: a constant table with the bytes of the object, and nothing writes it: in a function that stores, each other buffer lies apart from it" else ""
  let pac := pac ++ if names.isEmpty then "" else s!"; [assume {" ".intercalate names}]"
  let zeros (t : String) : String := match r.zeroNames t with | [] => "" | l => s!"; a constant table with the bytes of the object, and nothing writes it [assume {" ".intercalate l}]"
  if let some (_, c, e, seed) := seen.bad then
    let murky ← dim r l c seed
    let sure := sure && !murky
    let e := { e with sure := e.sure && !murky }
    let guessed := if murky then dimmed else guessed
    if e.why != "" then
      let what := if e.n ≥ 2 ^ 63 then e.why else
        let (i, d) := nearest c e.a
        s!"{e.why} is asked to {if e.st then "write" else "read"} {e.n} bytes at {bufName argc i r.globs.length}{if d < 0 then s!" - {-d}" else s!" + {d}"}"
      return ⟨head ++ s!"{hx (4 * e.pc)}\tcontract\t{if e.sure then "input" else "unknown"}\t\t{what} with {countText allA argc c}{if e.sure then "; seen in a run of the model, no theorem" else if murky then dimmed else ""}{sizeText r}{mark}{pac}", "", "", ""⟩
    let (i, d) := nearest c e.a
    let t := hitText r l c e seed
    let none_ := if t != "" then "" else if !sure then guessed else if e.sure then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
    return ⟨head ++ s!"{hx (4 * e.pc)}\toutside\t{if t != "" || sure && e.sure then "input" else "unknown"}\t{if t != "" then r.name ++ ".leaves" else ""}\t{if e.st then "store" else "load"} of {e.n} bytes at {bufName argc i r.globs.length}{if d < 0 then s!" - {-d}" else s!" + {d}"} with {countText allA argc c}{none_}{sizeText r}{mark}{pac}", "", "", t⟩
  if let some (c, p, seed) := seen.slip then
    let murky ← dim r l c seed
    let sure := sure && !murky && !seen.slipMade
    let guessed := if murky then dimmed else guessed
    let size := l.o.u.size
    let away := p.away size
    let pc := if away && seen.deep.isNone then stopOf r l c seed else none
    let t := match pc with | some k => hitText r l c ⟨k, 0#64, p.n, p.st, .plain, "", true⟩ seed | none => ""
    let none_ := if t != "" then "" else if !sure then guessed else if loose.isEmpty then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
    let vague := if t != "" then "" else beside l loose away
    let what := if away then s!"{if p.st then "store" else "load"} of {p.n} bytes at byte {p.off.toInt} of the function's own frame area, which has {size}" else s!"read of bytes {p.off.toNat} to {p.off.toNat + p.n - 1} of the own frame area, never written"
    return ⟨head ++ s!"{match pc with | some k => hx (4 * k) | none => ""}\t{if away then "outside" else "unwritten"}\t{if ((sure && vague == "") || t != "") && loose.isEmpty then "input" else "unknown"}\t{if t != "" then r.name ++ ".leaves" else ""}\t{what}; arguments {countText allA argc c}{if vague == "" then none_ else vague}{sizeText r}{mark}{pac}", "", "", t⟩
  if let some _ := seen.deep then
    return ⟨head ++ s!"\toutside\tunknown\t\tloads a pointer from memory and accesses through it{mark}{pac}", "", "", ""⟩
  if r.args.any fun a => a.size > 0 && a.cnt == .none then return ⟨head ++ s!"\toutside\tunknown\t\ta pointer argument without a length{pac}", "", "", ""⟩
  if r.args.any fun a => a.fields.any fun fs => fs.cnt == .none then return ⟨head ++ s!"\toutside\tunknown\t\ta pointer field without a length{pac}", "", "", ""⟩
  if let some (p, c) := if r.tabs.isEmpty && r.words.isEmpty then Lent.lend l r.args r.globs else none then
    let n := l.blocks.length
    let s : Study := ⟨l, allA, Array.replicate n #[], Array.replicate n #[], Array.replicate n [], [], marksOf l.o.u.code⟩
    if let some t := Lent.rewrite r.name r.args r.globs ((Paper.mk r.name s r.globs r.gmap [] []).src r.strangers) p c then
      return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote t}{zeros t}", "", "", t⟩
  if let some (q, c, rs) := ends then
    let n := l.blocks.length
    let s : Study := ⟨l, allA, Array.replicate n #[], Array.replicate n #[], Array.replicate n [], [], marksOf l.o.u.code⟩
    if let some t := Ends.rewrite r.name r.args r.globs ((Paper.mk r.name s r.globs r.gmap [] []).src r.strangers) q c rs then
      return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote t}{zeros t}", "", "", t⟩
  let (s, wide, weak) ← study l allA seen
  let said := String.join ((List.range l.blocks.length).map fun h =>
    let ps := (l.names.toArray[h]!).toArray
    s!"{r.name} {hx (4 * (l.o.u.heads.toArray[h]!).pc)} ({", ".intercalate ps.toList}): {if h == 0 then "" else factsTx ps s.facts[h]! argc r.globs.length}\n")
  if !weak.isEmpty then return ⟨head ++ s!"{", ".intercalate (weak.map fun p => hx (4 * p))}\toutside\tunknown\t\tno relation found that keeps the access inside; {seen.runs} runs stay inside{mark}{pac}", "", said, ""⟩
  let t := (Paper.mk r.name s r.globs r.gmap (r.tabs.map (·.1)) r.words).src r.strangers
  let t' := (Paper.mk r.name wide r.globs r.gmap (r.tabs.map (·.1)) r.words).src r.strangers
  return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote t}{zeros t}", if t' == t then "" else t', said, t⟩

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

def spread (a : A64Run.OutPlan.Ask) : Nat := Id.run do
  let cap := 1000000
  let ns := nodesO a.callees a.deals false a.code a.fret
  let loops := loopHeads ns
  let mut sz : Array Nat := Array.replicate ns.size 1
  for _ in [0:ns.size] do
    let old := sz
    for pc in (List.range ns.size).reverse do
      sz := sz.set! pc (min cap (ns[pc]!.succ.foldl (fun n s => if loops.contains s || s ≥ ns.size then n else n + sz[s]!) 1))
    if sz == old then break
  return (0 :: loops).foldl (fun n h => n + sz[h]!) 0

def recut (r : Req) (l : OLifted) (seen : Seen) (v : Verdict) : R (OLifted × Seen × Verdict) := do
  if (v.row.splitOn "no relation found").length < 2 then return (l, seen, v)
  let a := { askOf r [] with cutMin := 1000000 }
  if spread a > 4000 then return (l, seen, v)
  match planO a with
  | .error _ => return (l, seen, v)
  | .ok l' =>
    if l'.blocks.length == l.blocks.length then return (l, seen, v)
    let seen' ← drive l' (allArgsL r l') lvls 14 160
    if seen'.bad.isSome || seen'.slip.isSome then return (l, seen, v)
    let v' ← outsideRow r l' seen'
    if v'.lean == "" then return (l, seen, v) else return (l', seen', v')

def rooted (r : Req) (l : OLifted) (seen : Seen) (v : Verdict) : R (Option Verdict) := do
  if (v.row.splitOn "no relation found").length < 2 || r.solid.isEmpty || !dry l.blocks then return none
  let r := { r with fixed := true }
  let v' ← outsideRow r l (← drive l (allArgsL r l) lvls 14 160)
  return if v'.lean == "" then none else some v'

def study1 (r : Req) (l : OLifted) : Verdict × List String :=
  ((do
    let (r, l, seen) ← settle (r.areas.length + 1) r l (← drive l (allArgsL r l) lvls 14 160)
    let far : Seen ← if seen.bad.isSome || seen.slip.isSome || l.blocks.all (fun b => plainB b) then pure seen else drive l (allArgsL r l) [65, 129, 257, 513] 3 1100
    let seen : Seen ← if seen.bad.isSome || far.slip.isSome || (l.blocks.all fun b => b.moves.all fun m => match m with | .deal .. => false | _ => true) then pure seen else do
      let big ← drive l (allArgsL r l) [255, 256, 257, 4096, 16384, 65535, 65536] 2 60
      pure { seen with bad := big.bad }
    let seen : Seen := { seen with slip := far.slip, slipMade := far.slipMade }
    let (l, seen, v) ← recut r l seen (← outsideRow r l seen)
    let acc ← accessRows r.name (askOf r []) l (allArgsL r l) r.args.length seen
    let acc := writeRows r l ++ acc
    if let some v ← rooted r l seen v then return (v, acc)
    if seen.bad.isSome || seen.slip.isSome then return (v, acc)
    let (t, more) := if v.lean == "" then ("", []) else All.tell r.name l r.args r.globs r.edges r.strays v.lean
    if t == "" && r.tabs.isEmpty && r.words.isEmpty && r.strangers.isEmpty then
      if let some c := Ends.lend l r.args r.globs then
        let v ← outsideRow r l seen (some c)
        let (t, more) := All.tell r.name l r.args r.globs r.edges r.strays v.lean
        if t != "" then return ({ v with lean := v.lean ++ t }, acc ++ more)
    if v.lean == "" then return (v, acc)
    return ({ v with lean := v.lean ++ t, more := if v.more == "" then "" else v.more ++ t }, acc ++ more) : R (Verdict × List String)).run 0x1234567).1

def stopText (r : Req) (e : A64Run.Stop) : String :=
  match e with
  | .outside pc => match r.code[pc - 1]? with
    | some (.call g) => match (r.callees ++ r.strangers)[g]? with
      | some n => s!"the code ends behind a call of {n} {place (pc - 1)}, and nothing states that {n} never returns"
      | none => e.text
    | _ => e.text
  | _ => e.text

def rowText (line : String) : String :=
  match reqOf line with
  | none => "bad request"
  | some r => match planO (askOf { r with strangers := r.callees ++ r.strangers, callees := [] } []) with
    | .error e => e.text
    | .ok l => (study1 { r with strangers := r.callees ++ r.strangers, callees := [] } l).1.row

def paperHead : String := "import A64Safe.LiveVc\nimport A64Run.KnowTable\nimport A64Safe.OutHit\nimport A64Safe.LentPart\nimport A64Safe.EndText\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"

def paperOf (t : String) : String :=
  (if (t.splitOn "A64Safe.Excl.").length > 1 then "import A64Safe.ExclEnd\n" else "") ++ paperHead ++ t

def unproven : String := "; seen in a run of the model, no theorem"

def loosely : String := "; the border of that variable is a guess, so it decides nothing"

def stamped (l rows : String) : String :=
  let raw := l.splitOn " "
  let unsure := (raw.filterMap areaOf?).any (·.guess)
  let tabs := (raw.filterMap tabOf?).map (·.1)
  let dark := (raw.filterMap firmOf?).any fun (j, _) => j < (raw.filterMap globOf?).length && !tabs.contains j
  let names := (raw.filterMap restOf? ++ if unsure then [section_] else []).eraseDups
  let tag := s!"; [assume {" ".intercalate names}]"
  let tame (s : String) : String := match s.splitOn "\t" with
    | [f, pc, kind, "input", "", why] =>
      let no (t : String) : String := "\t".intercalate [f, pc, kind, "unknown", "", why.replace unproven "" ++ t]
      if dark then no dimmed else if unsure && (why.splitOn " at g").length > 1 then no loosely else s
    | _ => s
  "\n".intercalate ((rows.splitOn "\n").map fun s => if s == "" then s else tame s ++ if names.isEmpty || (s.splitOn tag).length > 1 then "" else tag)

def runAll (argv : List String) (lines : List String) (mine : String → Bool → String → IO (Option String) := fun _ _ _ => pure none) : IO UInt32 := do
  let out := argv.headD "."
  let mut rows := ""
  for l in lines do
    if let some t ← mine out (argv.contains "facts") l then
      rows := rows ++ stamped l t
      continue
    match reqOf l with
    | none => IO.println s!"bad request: {l}"
    | some r0 =>
      let r := { r0 with strangers := r0.callees ++ r0.strangers, callees := [] }
      if !r.odd.isEmpty then rows := rows ++ s!"{r.name}\t\toutside\tunknown\t\tnot lifted: {oddsText r.odd}\n"
      else
        match planO (askOf r []) with
        | .error e => rows := rows ++ s!"{r.name}\t\toutside\tunknown\t\tnot lifted: {stopText r e}\n"
        | .ok l =>
          let (v, acc) := study1 r l
          rows := rows ++ String.join ((shiftRows r ++ acc).map (· ++ "\n")) ++ v.row ++ "\n"
          if argv.contains "facts" then IO.eprint v.facts
          for (t, e) in [(v.lean, ".lean"), (v.more, ".more")] do if t != "" then
            IO.FS.writeFile (out ++ "/" ++ r.name ++ e) (paperOf t)
  if let some s := argv.find? (·.startsWith "check") then
    rows ← sealAll out (((s.splitOn "=").getD 1 "60").toNat?.getD 60) 4 rows
  IO.print rows
  IO.FS.writeFile (out ++ "/rows.tsv") rows
  return 0

end A64Safe.OutRow
