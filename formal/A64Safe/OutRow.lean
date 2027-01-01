import A64Safe.OutText
import A64Safe.OutGuard
import A64Safe.OutHit
import A64Safe.OutAllFind
import A64Safe.LentFind
import A64Safe.KnowAim
import A64Safe.Fixed
import A64Safe.EndFind
import A64Safe.LinkSearch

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

def nullFnOf? (s : String) : Option Nat :=
  if s.startsWith "&n:" then (s.drop 3).toString.toNat? else none

def boolArgOf? (s : String) : Option Nat :=
  if s.startsWith "&b:" then (s.drop 3).toString.toNat? else none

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
  nullFnArgs : List Nat := []
  boolArgs : List Nat := []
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
      else if s.startsWith "!" then .word 0#32
      else .word (BitVec.ofNat 32 (hexOf s))
    return { name := name, ret := (if ret == "w" then .w else .x), fret := ret == "d", args := args, callees := known
             strangers := strange.map (fun s => (((s.drop 1).toString.splitOn "|").headD "")), deals := deals
             ghosts := (List.range texts.length).map (solid.length + ·), datas := blobs.zipIdx.map fun (b, i) => (globs0.length + i, b)
             code := codeRaw.map slot, data := dataOf raw
             odd := codeRaw.filter (·.startsWith "!") ++ if twice (dataOf raw).length gmap (codeRaw.map slot) then ["!both:constant"] else [], globs := globs, gmap := gmap, areas := raw.filterMap areaOf?
             tabs := raw.filterMap tabOf?, words := words, edges := Border.edgesOf raw, strays := Border.oddsOf raw, firm := raw.filterMap firmOf?, rests := raw.filterMap restOf?, sects := raw.filterMap sectOf?, nullFnArgs := raw.filterMap nullFnOf?, boolArgs := raw.filterMap boolArgOf? }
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
  ", ".intercalate (((c.as.zip args).zipIdx.filter fun ((v, a), j) => (j < argc || a.size > 0) && (!a.block || natOf v != 0) && !(j >= argc && (a.ghost || a.held))).map fun ((v, a), j) =>
    if a.size > 0 then s!"{bufName argc j ((args.filter fun a => !a.block).length - argc)} -> {match (c.bufs.find? (·.1 == j)) with | some (_, _, n) => toString n | none => "?"} bytes" else s!"a{j} = {natOf v}")

structure Verdict where
  row : String
  more : String := ""
  facts : String := ""
  lean : String := ""
  hit : Option (Cx × UInt64) := none
  leaves : String := ""

def onlyWords (r : Req) : Bool :=
  r.code.all fun s => match s with | .word _ => true | _ => false

def isRoSec (s : String) : Bool :=
  s == ".rodata" || s == ".data.rel.ro" || s.startsWith ".rodata." || s.startsWith ".data.rel.ro."

def leBytes64 (v : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun k => v.extractLsb' (8 * k) 8

def slotScale : LoMem → Nat
  | .ldr mw _ _ | .str mw _ => mw.scale
  | .fldr | .fstr => 3

def slotBase? : LoMem → Option (BitVec 32)
  | .ldr .b false .w => some 0x39400000#32
  | .ldr .h false .w => some 0x79400000#32
  | .ldr .w false .w => some 0xb9400000#32
  | .ldr .x false .x => some 0xf9400000#32
  | .ldr .b true .w => some 0x39c00000#32
  | .ldr .b true .x => some 0x39800000#32
  | .ldr .h true .w => some 0x79c00000#32
  | .ldr .h true .x => some 0x79800000#32
  | .ldr .w true .x => some 0xb9800000#32
  | .str .b .w => some 0x39000000#32
  | .str .h .w => some 0x79000000#32
  | .str .w .w => some 0xb9000000#32
  | .str .x .x => some 0xf9000000#32
  | .fldr => some 0xfd400000#32
  | .fstr => some 0xfd000000#32
  | _ => none

def encodeSlot (pc : BitVec 64) (callee : Nat → Option (BitVec 64)) (data : Nat → Option (BitVec 64)) : Slot → Option (BitVec 32)
  | .word w => some w
  | .call k => do
    let dst ← callee k
    let d : Int := (dst.toNat : Int) - (pc.toNat : Int)
    if d % 4 != 0 then none else
    let imm := d / 4
    if -0x2000000 ≤ imm && imm < 0x2000000 then some (0x94000000#32 ||| (BitVec.ofInt 26 imm).setWidth 32) else none
  | .tail k => do
    let dst ← callee k
    let d : Int := (dst.toNat : Int) - (pc.toNat : Int)
    if d % 4 != 0 then none else
    let imm := d / 4
    if -0x2000000 ≤ imm && imm < 0x2000000 then some (0x14000000#32 ||| (BitVec.ofInt 26 imm).setWidth 32) else none
  | .page rd k => do
    let dst ← data k
    let d : Int := ((pageOf dst).toNat : Int) - ((pageOf pc).toNat : Int)
    if d % 4096 != 0 then none else
    let imm := d / 4096
    if -0x100000 ≤ imm && imm < 0x100000 then
      let u := BitVec.ofInt 21 imm
      some (0x90000000#32 ||| ((u.extractLsb' 0 2).setWidth 32 <<< 29) ||| ((u.extractLsb' 2 19).setWidth 32 <<< 5) ||| rd.setWidth 32)
    else none
  | .addLo rd rn k => do
    let dst ← data k
    some (0x91000000#32 ||| ((dst &&& 0xfff#64).setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .adrAt rd k => do
    let dst ← data k
    let d : Int := (dst.toNat : Int) - (pc.toNat : Int)
    if -0x100000 ≤ d && d < 0x100000 then
      let u := BitVec.ofInt 21 d
      some (0x10000000#32 ||| ((u.extractLsb' 0 2).setWidth 32 <<< 29) ||| ((u.extractLsb' 2 19).setWidth 32 <<< 5) ||| rd.setWidth 32)
    else none
  | .gotLo rt rn g _ => do
    let dst ← data g
    if dst.toNat % 8 != 0 then none else
    let imm12 := ((dst &&& 0xfff#64) >>> 3).setWidth 32
    some (0xf9400000#32 ||| (imm12 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .memLo op rt rn k => do
    let dst ← data k
    let base ← slotBase? op
    let sc := slotScale op
    if dst.toNat % (1 <<< sc) != 0 then none else
    let imm12 := ((dst &&& 0xfff#64) >>> sc).setWidth 32
    some (base ||| (imm12 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .loadD rt rn k => do
    let dst ← data k
    if dst.toNat % 8 != 0 then none else
    let imm12 := ((dst &&& 0xfff#64) >>> 3).setWidth 32
    some (0xfd400000#32 ||| (imm12 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .loadQ rt rn k => do
    let dst ← data k
    if dst.toNat % 16 != 0 then none else
    let imm12 := ((dst &&& 0xfff#64) >>> 4).setWidth 32
    some (0x3dc00000#32 ||| (imm12 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .litAt op rt k => do
    let dst ← data k
    let d : Int := (dst.toNat : Int) - (pc.toNat : Int)
    if d % 4 != 0 then none else
    let imm := d / 4
    if !(-0x40000 ≤ imm && imm < 0x40000) then none else
    let base ← match op with
      | .ldr .w false .w => some 0x18000000#32
      | .ldr .x false .x => some 0x58000000#32
      | .ldr .w true .x => some 0x98000000#32
      | _ => none
    some (base ||| ((BitVec.ofInt 19 imm).setWidth 32 <<< 5) ||| rt.setWidth 32)
  | .tabLo rd rn k _ false _ => do
    let dst ← data k
    some (0x91000000#32 ||| ((dst &&& 0xfff#64).setWidth 32 <<< 10) ||| (rn.setWidth 32 <<< 5) ||| rd.setWidth 32)
  | .tabLo _ _ _ _ true _ | .tls .. => none

def plainCallName (s : String) : String := (((s.dropWhile (· == '!')).toString.splitOn "|").headD "")

def roGlobsOk (r : Req) : Bool :=
  r.odd.isEmpty &&
  r.tabs.isEmpty && r.merged.isEmpty && !r.areas.any (·.guess) && r.hazy.isEmpty &&
  !r.code.any (fun s => match s with
    | .tls .. | .tabLo _ _ _ _ true _ => true
    | .word w => match A64.decode w with
      | some (.mrs _ sr) => sr != .nzcv
      | _ => false
    | _ => false) &&
  r.globs.zipIdx.all fun (sz, m) =>
    if sz == 0 then true
    else if r.words.any (fun p => p.1 == m || p.2 == m) then true
    else match r.datas.lookup m, r.firm.lookup m with
      | some bs, some sec => bs.length == sz && isRoSec sec
      | _, _ => false

def overlap (a : BitVec 64) (an : Nat) (b : BitVec 64) (bn : Nat) : Bool :=
  if an == 0 || bn == 0 then false else
  let a0 := a.toNat
  let b0 := b.toNat
  a0 < b0 + bn && b0 < a0 + an

structure Linked where
  fnCode : List (BitVec 64 × List (BitVec 32))
  memParts : List (BitVec 64 × List (BitVec 8))
  depth : Nat
  tags : List String

def estStackDepth (code : List Slot) : Nat := Id.run do
  let mut acc : Nat := 0
  for s in code do
    if let .word w := s then
      let v := w.toNat
      if v &&& 0xff8003ff == 0xd10003ff then
        let imm := (v >>> 10) &&& 0xfff
        let sh := (v >>> 22) &&& 1
        acc := acc + (if sh == 1 then imm <<< 12 else imm)
      else if v &&& 0x3bc003e0 == 0x298003e0 then
        let imm7 := (v >>> 15) &&& 0x7f
        if imm7 ≥ 64 then acc := acc + (128 - imm7) * 16
      else if v &&& 0x3b200fe0 == 0x38000fe0 then
        let imm9 := (v >>> 12) &&& 0x1ff
        if imm9 ≥ 256 then acc := acc + (512 - imm9)
  let padded := max 512 (acc + 512)
  let aligned := (padded + 15) / 16 * 16
  return min 4096 aligned

def linkFn (root : Req) (rootDepth : Nat) (extraDepth : Nat) (allReqs : List Req) (rootOnly : Bool)
    (extraBufs : List (BitVec 64 × List (BitVec 8))) (regs : List (BitVec 64)) (floats : List (BitVec 64))
    (canaryVal : Nat → BitVec 64) : Option (Linked × State) := do
  let maxFns := if rootOnly then 1 else 16
  let mut queue : List Req := [root]
  let mut placed : List (String × Req × BitVec 64) := [(root.name, root, 0x10000#64)]
  let mut qi := 0
  while qi < queue.length do
    let some cur := queue[qi]? | break
    qi := qi + 1
    if !roGlobsOk cur || cur.code.length * 4 > 0x10000 then failure
    let callNames := cur.callees ++ cur.strangers
    let usedCalls := cur.code.filterMap fun s => match s with | .call g | .tail g => some g | _ => none
    for g in usedCalls.eraseDups do
      if !rootOnly then
        if let some nm := (callNames[g]?).map plainCallName then
          let matchesName (n : String) := plainCallName n == nm || plainCallName n == "old_" ++ nm
          if !placed.any (fun p => matchesName p.1) then
            if let some target := allReqs.find? fun q => matchesName q.name then
              if roGlobsOk target && target.code.length * 4 ≤ 0x10000 && placed.length < maxFns then
                let base := BitVec.ofNat 64 (0x10000 + placed.length * 0x10000)
                placed := placed ++ [(target.name, target, base)]
                queue := queue ++ [target]
  let mut fnCode : List (BitVec 64 × List (BitVec 32)) := []
  let mut synParts : List (BitVec 64 × List (BitVec 8)) := []
  let mut tags : List String := []
  let mut nextLit : Nat := 0x300000
  let mut nextGot : Nat := 0x380000
  let mut nextGlob : Nat := 0x400000
  let mut totalDepth := rootDepth + extraDepth
  for (_, r, base) in placed do
    if r.name != root.name then
      totalDepth := totalDepth + (match planO (askOf { r with callees := [], strangers := r.callees ++ r.strangers } []) with
        | .ok l => l.o.u.sig.depth
        | .error _ => estStackDepth r.code)
    let align16 (n : Nat) := (n + 15) / 16 * 16
    let litBase := BitVec.ofNat 64 (align16 nextLit)
    let gotBase := BitVec.ofNat 64 (align16 nextGot)
    let gotSlots := (r.code.filterMap fun s => match s with | .gotLo _ _ g k => some (g, k) | _ => none).eraseDups
    let gotIds := gotSlots.map (·.1)
    let mut globAddrs : List (Nat × BitVec 64) := []
    for (sz, m) in r.globs.zipIdx do
      let need := sz > 0 || r.words.any (fun p => p.1 == m || p.2 == m)
      if need then
        let bytes := max 8 sz
        let ga := BitVec.ofNat 64 (align16 nextGlob)
        globAddrs := globAddrs ++ [(m, ga)]
        nextGlob := align16 nextGlob + max 0x10000 ((bytes + 0xfff) / 0x1000 * 0x1000 + 0x1000)
        if nextGlob ≥ 0x70000000 then failure
    if !r.words.isEmpty && !tags.contains "guard:fixed" then tags := tags ++ ["guard:fixed"]
    if !gotSlots.isEmpty && !tags.contains "got:fixed" then tags := tags ++ ["got:fixed"]
    for (m, _) in r.datas do
      if let some sec := r.firm.lookup m then
        let tn := tableName sec
        if !tags.contains tn then tags := tags ++ [tn]
    for (m, ga) in globAddrs do
      if let some bs := r.datas.lookup m then
        synParts := synParts ++ [(ga, bs)]
      else if r.words.any (·.1 == m) then
        let target := (r.words.lookup m).bind (List.lookup · globAddrs)
        let v := match target with | some tg => tg | none => canaryVal m
        synParts := synParts ++ [(ga, leBytes64 v)]
      else if r.words.any (·.2 == m) then
        synParts := synParts ++ [(ga, leBytes64 (canaryVal m))]
    let dataFn (k : Nat) : Option (BitVec 64) :=
      if gotIds.contains k then some (gotBase + BitVec.ofNat 64 ((gotIds.idxOf k) * 16))
      else match r.gmap.find? (·.1 == k) with
        | some (_, m, off) => (globAddrs.lookup m).map (· + BitVec.ofNat 64 off)
        | none => if k < r.data.length then some (litBase + BitVec.ofNat 64 (k * 8)) else none
    for (v, k) in r.data.zipIdx do
      synParts := synParts ++ [(litBase + BitVec.ofNat 64 (k * 8), leBytes64 v)]
    nextLit := align16 nextLit + max 16 (r.data.length * 8)
    for (g, k) in gotSlots do
      let ga ← dataFn g
      let kv ← dataFn k
      synParts := synParts ++ [(ga, leBytes64 kv)]
    nextGot := align16 nextGot + max 16 (gotSlots.length * 16)
    if nextLit ≥ 0x380000 || nextGot ≥ 0x400000 then failure
    let callNames := r.callees ++ r.strangers
    let calleeFn (g : Nat) : Option (BitVec 64) :=
      (callNames[g]?).map fun s =>
        let nm := plainCallName s
        ((placed.find? fun p => plainCallName p.1 == nm || plainCallName p.1 == "old_" ++ nm).map (·.2.2)).getD 0x280000#64
    let mut words : List (BitVec 32) := []
    for (sl, idx) in r.code.zipIdx do
      let pc := base + BitVec.ofNat 64 (4 * idx)
      let w ← encodeSlot pc calleeFn dataFn sl
      words := words ++ [w]
    if words.any widened && !tags.contains "isa:wide" then tags := tags ++ ["isa:wide"]
    fnCode := fnCode ++ [(base, words)]
  let depth := if totalDepth > 65536 then 0 else totalDepth
  if totalDepth > 65536 then failure
  let sp := 0x7fff0000#64
  let stackLow := sp - BitVec.ofNat 64 depth
  if extraBufs.length > 200 then failure
  if extraBufs.any (fun (_, bs) => bs.length > 4096) then failure
  if extraBufs.foldl (fun acc (_, bs) => acc + bs.length) 0 > 20480 then failure
  let codeParts := fnCode.map fun (b, ws) => (b, bytesOfWords ws)
  let reserved := (0x280000#64, 16) :: (codeParts ++ synParts).map (fun (q, qs) => (q, qs.length)) ++ [(stackLow, depth)]
  for (p, bs) in extraBufs do
    if p.toNat + bs.length > 2 ^ 64 then failure
    if reserved.any (fun (q, qlen) => overlap p bs.length q qlen) then failure
  let memParts := synParts ++ extraBufs
  let mem :=
    if depth > 4096 then layoutZero (codeParts ++ memParts) stackLow depth
    else layout (codeParts ++ (stackLow, List.replicate depth 0#8) :: memParts)
  let start : State := { State.empty with
    pc := 0x10000#64
    sp := sp
    gprs := fun r => regs.getD r.val 0#64
    vregs := fun r => (floats.getD r.val 0#64).setWidth 128
    mem := mem }
  return (⟨fnCode, memParts, depth, tags⟩, start)

def isPlacedFault (fnCode : List (BitVec 64 × List (BitVec 32))) (u : State) (isOwn : Bool) : Bool :=
  let inside := fnCode.any fun (b, ws) =>
    u.pc.toNat ≥ b.toNat && u.pc.toNat < b.toNat + 4 * ws.length && (u.pc.toNat - b.toNat) % 4 == 0 &&
      match ws[(u.pc.toNat - b.toNat) / 4]? with
      | some w => w != 0xd65f03c0#32
      | none => false
  if !inside then false
  else if !isOwn then true
  else
    let uFull : State := { u with mem := fun a => match u.mem a with
      | some b => some b
      | none => if a.toNat < 0x70000000 || a.toNat ≥ 0x7fff0000 then some 0#8 else none }
    (next1 uFull).isSome || match A64Run.step u with
      | .fault (.udf _) _ => true
      | .trap (.brk _) _ => true
      | _ => false

def linkedText (name : String) (lk : Linked) (regs floats : List (BitVec 64)) (hasFl : Bool) (thmBody : String) : String :=
  let hex (n : Nat) (w : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"
  let regsTx (l : List (BitVec 64)) : String := ls (fun v => hex v.toNat 64) l
  let codeParts := lk.fnCode.map fun (b, ws) =>
    s!"({hex b.toNat 64}, A64Safe.bytesOfWords {wrapWords (ws.map fun w => hex w.toNat 32)})"
  let memParts := lk.memParts.map fun (p, bs) =>
    s!"({hex p.toNat 64}, {ls (fun b => s!"{b.toNat}#8") bs})"
  let stackLow := 0x7fff0000 - lk.depth
  let memTx :=
    if lk.depth > 4096 then
      s!"A64Safe.layoutZero [{", ".intercalate (codeParts ++ memParts)}] {hex stackLow 64} {lk.depth}"
    else
      let stackPart := s!"({hex stackLow 64}, List.replicate {lk.depth} 0#8)"
      s!"A64Safe.layout [{", ".intercalate (codeParts ++ stackPart :: memParts)}]"
  s!"def {name}.start (u : Unsaid) : State :=\n  \{ State.empty with\n    pc := 0x10000#64\n    sp := 0x7fff0000#64\n    gprs := fun r => ({regsTx regs}).getD r.val 0#64\n    vregs := fun r => (({if hasFl || !floats.all (· == 0#64) then regsTx floats else "[]"}).getD r.val 0#64).setWidth 128\n    mem := {memTx}\n    unsaid := u }\n\n" ++
  thmBody ++ s!"\n\n#print axioms {name}.leaves\n\n"

def linkWitness (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) (allReqs : List Req := []) (isOwn : Bool := false)
    (initBufs : Option (List (BitVec 64 × List (BitVec 8))) := none) : Option (String × BitVec 64 × List String) := do
  let argc := r.args.length
  let extraBufs := match initBufs with
    | some bs => bs
    | none =>
      let q : Mach := startMach c seed
      c.bufs.toList.filterMap fun (i, p, n) =>
        if i < argc || i ≥ argc + r.globs.length then
          if n == 0 then none else
          some (p, (List.range n).map fun k => BitVec.ofNat 8 (byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat)
        else none
  let at_ (k : Nat) : BitVec 64 := BitVec.ofNat 64 (((((c.as.take argc).zipIdx).find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0)
  let regs := (List.range 8).map at_
  let floats := (List.range 8).map fun k => at_ (64 + k)
  let canaryVal (m : Nat) : BitVec 64 := BitVec.ofNat 64 (natOf (c.as.getD (argc + m) default))
  let (lk, start) ← linkFn r l.o.u.sig.depth 0 allReqs (!isOwn) extraBufs regs floats canaryVal
  let fuel := if isOwn then 8000 else 4000
  let u ← stopState fuel start
  if !isPlacedFault lk.fnCode u isOwn then failure
  let hex (n : Nat) (w : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"
  let thm := s!"theorem {r.name}.leaves (u : Unsaid) : ∃ i t, i < {fuel} ∧ runN i ({r.name}.start u) = some t ∧ t.pc = {hex u.pc.toNat 64} ∧ next1 t = none :=\n  A64Safe.stops_run {fuel} _ _ (by kernel_rfl)"
  return (linkedText r.name lk regs floats (r.args.any (·.fl)) thm, u.pc, lk.tags)

def linkArith (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) (bad : BadArith) (pc : Nat)
    (initBufs : Option (List (BitVec 64 × List (BitVec 8))) := none) : Option (String × List String) := do
  let argc := r.args.length
  let extraBufs := match initBufs with
    | some bs => bs
    | none =>
      let q : Mach := startMach c seed
      c.bufs.toList.filterMap fun (i, p, n) =>
        if i < argc || i ≥ argc + r.globs.length then
          if n == 0 then none else
          some (p, (List.range n).map fun k => BitVec.ofNat 8 (byteAt q (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat)
        else none
  let at_ (k : Nat) : BitVec 64 := BitVec.ofNat 64 (((((c.as.take argc).zipIdx).find? fun (_, j) => l.o.u.sig.locs.getD j j == k).map fun (v, _) => natOf v).getD 0)
  let regs := (List.range 8).map at_
  let floats := (List.range 8).map fun k => at_ (64 + k)
  let canaryVal (m : Nat) : BitVec 64 := BitVec.ofNat 64 (natOf (c.as.getD (argc + m) default))
  let (lk, start) ← linkFn r l.o.u.sig.depth 0 [] true extraBufs regs floats canaryVal
  let target := 0x10000#64 + BitVec.ofNat 64 (4 * pc)
  let fuel := 4000
  if !arithAt bad target fuel start then failure
  let bName := match bad with | .div0 => "div0" | .minus => "minus" | .shift => "shift"
  let hex (n : Nat) (w : Nat) : String := s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"
  let thm := s!"theorem {r.name}.leaves (u : Unsaid) : ∃ i t, i < {fuel} ∧ runN i ({r.name}.start u) = some t ∧ t.pc = {hex target.toNat 64} ∧ A64Safe.arithHit .{bName} t = true :=\n  A64Safe.arith_run .{bName} {hex target.toNat 64} {fuel} _ (by kernel_rfl)"
  return (linkedText r.name lk regs floats (r.args.any (·.fl)) thm, lk.tags)

def stopOf (r : Req) (l : OLifted) (c : Cx) (seed : UInt64) : Option Nat :=
  (linkWitness r l c seed).map fun (_, pc, _) => (pc - 0x10000#64).toNat / 4

def codeHints (code : List Slot) : List Nat := Id.run do
  let mut out : List Nat := []
  for s in code do
    if out.length ≥ 24 then break
    if let .word w := s then
      let v := w.toNat
      let h :=
        if v &&& 0x1f800000 == 0x11000000 || v &&& 0x1f800000 == 0x71000000 then (v >>> 10) &&& 0xfff
        else if v &&& 0x7f800000 == 0x52800000 then (v >>> 5) &&& 0xffff
        else 0
      if h != 0 && !out.contains h then out := out ++ [h]
  return out

private def calleeMatchesName (n nm : String) : Bool :=
  plainCallName n == nm || plainCallName n == "old_" ++ nm

private def reachableReqs (root : Req) (allReqs : List Req) : List Req := Id.run do
  if allReqs.isEmpty then return [root]
  let mut queue : List Req := [root]
  let mut seen : List String := [root.name]
  let mut qi := 0
  while qi < queue.length && queue.length < 16 do
    let some cur := queue[qi]? | break
    qi := qi + 1
    let callNames := cur.callees ++ cur.strangers
    let usedCalls := cur.code.filterMap fun s => match s with | .call g | .tail g => some g | _ => none
    for g in usedCalls.eraseDups do
      if let some nm := (callNames[g]?).map plainCallName then
        if !seen.any (fun s => calleeMatchesName s nm) then
          if let some target := allReqs.find? fun q => calleeMatchesName q.name nm then
            if queue.length < 16 then
              seen := seen ++ [target.name]
              queue := queue ++ [target]
  return queue

def allCodeHints (root : Req) (allReqs : List Req) : List Nat := Id.run do
  let mut out : List Nat := []
  for q in reachableReqs root allReqs do
    for h in codeHints q.code do
      if out.length ≥ 24 then return out
      if !out.contains h then out := out ++ [h]
  return out

def searchLink (r : Req) (allReqs : List Req) (isOwn : Bool) (knownDepth : Option Nat := none) : Option LinkSearch.Hit :=
  let rootDepth := match knownDepth with
    | some d => min 65536 (max 256 d)
    | none => estStackDepth r.code
  let hasFl := r.args.any (·.fl)
  let forms : List (Nat × LinkSearch.FormKind) := r.forms.map fun (j, f) =>
    match f with
    | .null c => (j, .null c)
    | .upto k => (j, .upto k)
    | .cases k ls => (j, .cases k ls)
  let arithKinds := ((reachableReqs r allReqs).flatMap fun q =>
    q.code.flatMap fun s => match s with | .word w => LinkSearch.insnArithKinds w | _ => []).eraseDups
  let spec : LinkSearch.Spec :=
    { name := r.name
      args := r.args
      forms := forms
      locs := locsOf r.args
      hasFl := hasFl
      rootDepth := rootDepth
      hints := allCodeHints r allReqs
      isOwn := isOwn
      arithKinds := arithKinds
      nullFnArgs := r.nullFnArgs
      boolArgs := r.boolArgs }
  let linker : LinkSearch.Linker := fun extraBufs regs floats canary extraDepth =>
    (linkFn r rootDepth extraDepth allReqs (!isOwn) extraBufs regs floats canary).map fun (lk, start) =>
      let codeWords := lk.fnCode.flatMap (·.2)
      let tags := (lk.tags ++
        (if codeWords.any pacHint then ["no_pac"] else []) ++
        (if codeWords.any (fun w => match A64.decode w with
          | some i => (A64Run.atomOf i).isSome || (match i with | .clrex _ => true | _ => false)
          | none => (lax w).isSome) then ["one_thread", "aligned:atomic"] else [])).eraseDups
      let codeParts := lk.fnCode.map fun (b, ws) => (b, bytesOfWords ws)
      let stackLow := 0x7fff0000#64 - BitVec.ofNat 64 lk.depth
      let fastMem :=
        if lk.depth > 4096 then
          let baseMem := LinkSearch.fastLayout (codeParts ++ lk.memParts)
          fun a => match baseMem a with
            | some b => some b
            | none => zeroMem stackLow lk.depth a
        else
          LinkSearch.fastLayout (codeParts ++ (stackLow, List.replicate lk.depth 0#8) :: lk.memParts)
      let fastState := { start with mem := fastMem }
      ⟨lk.fnCode, start, fastState, tags, fun thm => linkedText r.name lk regs floats hasFl thm⟩
  let isFault : LinkSearch.FaultCheck := fun fnCode u => isPlacedFault fnCode u true
  LinkSearch.search spec linker isFault

def searchTags (r : Req) (extra : List String) : String :=
  let all := (r.rests ++ extra).eraseDups
  if all.isEmpty then "" else s!"; [assume {" ".intercalate all}]"

def hitText (r : Req) (l : OLifted) (c : Cx) (_e : Ev) (seed : UInt64) : String :=
  ((linkWitness r l c seed).map (·.1)).getD ""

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
  let withTags (extra : List String) : String :=
    let all := (names ++ extra).eraseDups
    cpuNote l ++ if all.isEmpty then "" else s!"; [assume {" ".intercalate all}]"
  let pac := withTags []
  let zeros (t : String) : String := match r.zeroNames t with | [] => "" | l => s!"; a constant table with the bytes of the object, and nothing writes it [assume {" ".intercalate l}]"
  if let some (_, c, e, seed) := seen.bad then
    let murky ← dim r l c seed
    let sure := sure && !murky
    let e := { e with sure := e.sure && !murky }
    let guessed := if murky then dimmed else guessed
    if e.why != "" then
      if e.why == "a call through a null pointer" then
        if let some h := searchLink r [] false (some l.o.u.sig.depth) then
          return ⟨head ++ s!"{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}", "", "", h.lean, none, ""⟩
      let what := if e.n ≥ 2 ^ 63 then e.why else
        let (i, d) := nearest c e.a
        s!"{e.why} is asked to {if e.st then "write" else "read"} {e.n} bytes at {bufName argc i r.globs.length}{if d < 0 then s!" - {-d}" else s!" + {d}"}"
      return ⟨head ++ s!"{hx (4 * e.pc)}\tcontract\t{if e.sure then "input" else "unknown"}\t\t{what} with {countText allA argc c}{if e.sure then "; seen in a run of the model, no theorem" else if murky then dimmed else ""}{sizeText r}{mark}{pac}", "", "", "", some (c, seed), ""⟩
    let (i, d) := nearest c e.a
    let badNullFn := r.nullFnArgs.any fun j => natOf (c.as.getD j default) != 0
    let wit := if badNullFn then none else linkWitness r l c seed
    let t := (wit.map (·.1)).getD ""
    if t == "" && seen.deep.isNone then
      if let some h := searchLink r [] false (some l.o.u.sig.depth) then
        return ⟨head ++ s!"{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}", "", "", h.lean, none, ""⟩
    let witPc := match wit with | some (_, pc, _) => hx (pc - 0x10000#64).toNat | none => hx (4 * e.pc)
    let witPac := match wit with | some (_, _, ts) => searchTags r ts | none => pac
    let none_ := if t != "" then "" else if !sure then guessed else if e.sure then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
    return ⟨head ++ s!"{witPc}\toutside\t{if t != "" || sure && e.sure then "input" else "unknown"}\t{if t != "" then r.name ++ ".leaves" else ""}\t{if e.st then "store" else "load"} of {e.n} bytes at {bufName argc i r.globs.length}{if d < 0 then s!" - {-d}" else s!" + {d}"} with {countText allA argc c}{none_}{sizeText r}{if t != "" then "" else mark}{witPac}", "", "", t, some (c, seed), ""⟩
  if let some (c, p, seed) := seen.slip then
    let murky ← dim r l c seed
    let sure := sure && !murky && !seen.slipMade
    let guessed := if murky then dimmed else guessed
    let size := l.o.u.size
    let away := p.away size
    let badNullFn := r.nullFnArgs.any fun j => natOf (c.as.getD j default) != 0
    let wit := if away && seen.deep.isNone && !badNullFn then linkWitness r l c seed else none
    let pc := wit.map fun (_, addr, _) => (addr - 0x10000#64).toNat / 4
    let t := (wit.map (·.1)).getD ""
    if away && t == "" && seen.deep.isNone then
      if let some h := searchLink r [] false (some l.o.u.sig.depth) then
        return ⟨head ++ s!"{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}", "", "", h.lean, none, ""⟩
    let witPac := match wit with | some (_, _, ts) => searchTags r ts | none => pac
    let none_ := if t != "" then "" else if !sure then guessed else if loose.isEmpty then "; seen in a run of the model, no theorem" else "; seen in a run of the model with invented answers of the callee, no theorem"
    let vague := if t != "" then "" else beside l loose away
    let what := if away then s!"{if p.st then "store" else "load"} of {p.n} bytes at byte {p.off.toInt} of the function's own frame area, which has {size}" else s!"read of bytes {p.off.toNat} to {p.off.toNat + p.n - 1} of the own frame area, never written"
    return ⟨head ++ s!"{match pc with | some k => hx (4 * k) | none => ""}\t{if away then "outside" else "unwritten"}\t{if ((sure && vague == "") || t != "") && loose.isEmpty then "input" else "unknown"}\t{if t != "" then r.name ++ ".leaves" else ""}\t{what}; arguments {countText allA argc c}{if vague == "" then none_ else vague}{sizeText r}{if t != "" then "" else mark}{witPac}", "", "", t, none, ""⟩
  if let some _ := seen.deep then
    return ⟨head ++ s!"\toutside\tunknown\t\tloads a pointer from memory and accesses through it{mark}{pac}", "", "", "", none, ""⟩
  if r.args.any fun a => a.size > 0 && a.cnt == .none then return ⟨head ++ s!"\toutside\tunknown\t\ta pointer argument without a length{pac}", "", "", "", none, ""⟩
  if r.args.any fun a => a.fields.any fun fs => fs.cnt == .none then return ⟨head ++ s!"\toutside\tunknown\t\ta pointer field without a length{pac}", "", "", "", none, ""⟩
  if let some (p, c) := if r.tabs.isEmpty && r.words.isEmpty then Lent.lend l r.args r.globs else none then
    let n := l.blocks.length
    let s : Study := ⟨l, allA, Array.replicate n #[], Array.replicate n #[], Array.replicate n [], [], marksOf l.o.u.code⟩
    if let some t := Lent.rewrite r.name r.args r.globs ((Paper.mk r.name s r.globs r.gmap [] []).src r.strangers) p c then
      return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote t}{zeros t}", "", "", t, none, ""⟩
  if let some (q, c, rs) := ends then
    let n := l.blocks.length
    let s : Study := ⟨l, allA, Array.replicate n #[], Array.replicate n #[], Array.replicate n [], [], marksOf l.o.u.code⟩
    if let some t := Ends.rewrite r.name r.args r.globs ((Paper.mk r.name s r.globs r.gmap [] []).src r.strangers) q c rs then
      return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote t}{zeros t}", "", "", t, none, ""⟩
  let (s, wide, weak) ← study l allA seen
  let said := String.join ((List.range l.blocks.length).map fun h =>
    let ps := (l.names.toArray[h]!).toArray
    s!"{r.name} {hx (4 * (l.o.u.heads.toArray[h]!).pc)} ({", ".intercalate ps.toList}): {if h == 0 then "" else factsTx ps s.facts[h]! argc r.globs.length}\n")
  if !weak.isEmpty then
    if let some h := searchLink r [] false (some l.o.u.sig.depth) then
      return ⟨head ++ s!"{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}", "", "", h.lean, none, ""⟩
    return ⟨head ++ s!"{", ".intercalate (weak.map fun p => hx (4 * p))}\toutside\tunknown\t\tno relation found that keeps the access inside; {seen.runs} runs stay inside{mark}{pac}", "", said, "", none, ""⟩
  let t := (Paper.mk r.name s r.globs r.gmap (r.tabs.map (·.1)) r.words).src r.strangers
  let t' := (Paper.mk r.name wide r.globs r.gmap (r.tabs.map (·.1)) r.words).src r.strangers
  return ⟨head ++ s!"\toutside\t{if whole then "open" else "part"}\t{r.name}.outside\tno access outside the buffers{own}, once Lean accepts the theorem{lent}{fnote}{mark}{pac}{roomNote t}{zeros t}", if t' == t then "" else t', said, t, none, ""⟩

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
    if (v.row.splitOn s!"\t{r.name}.leaves\t").length > 1 then return (v, acc)
    let v := (← rooted r l seen v).getD v
    if seen.bad.isSome || seen.slip.isSome || seen.deep.isSome then return (v, acc)
    let (t, more) := if v.lean == "" then ("", []) else All.tell r.name l r.args r.globs r.edges r.strays v.lean
    if t == "" && r.tabs.isEmpty && r.words.isEmpty && r.strangers.isEmpty then
      if let some c := Ends.lend l r.args r.globs then
        let v ← outsideRow r l seen (some c)
        let (t, more) := All.tell r.name l r.args r.globs r.edges r.strays v.lean
        if t != "" then return ({ v with lean := v.lean ++ t }, acc ++ more)
    if v.lean == "" then return (v, acc)
    if t == "" && more.any (fun row => match row.splitOn "\t" with
      | _ :: _ :: k :: st :: _ => ["div0", "min_div", "shift", "frame", "unwritten"].contains k && st == "unknown"
      | _ => false) then
      if let some h := searchLink r [] false (some l.o.u.sig.depth) then
        let wrow := s!"{r.name}\t{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}"
        return ({ v with leaves := h.lean }, acc ++ more ++ [wrow])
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
        | .error e =>
          match searchLink r [] false with
          | some h =>
            rows := rows ++ s!"{r.name}\t{hx (h.pc - 0x10000#64).toNat}\t{h.kind}\tinput\t{r.name}.leaves\t{h.detail}{searchTags r h.tags}\n"
            IO.FS.writeFile (out ++ "/" ++ r.name ++ ".lean") (paperOf h.lean)
          | none =>
            rows := rows ++ s!"{r.name}\t\toutside\tunknown\t\tnot lifted: {stopText r e}\n"
        | .ok l =>
          let (v, acc) := study1 r l
          rows := rows ++ String.join ((shiftRows r ++ acc).map (· ++ "\n")) ++ v.row ++ "\n"
          if argv.contains "facts" then IO.eprint v.facts
          for (t, e) in [(v.lean, ".lean"), (v.more, ".more"), (v.leaves, ".leaves")] do if t != "" then
            IO.FS.writeFile (out ++ "/" ++ r.name ++ e) (paperOf t)
  if let some s := argv.find? (·.startsWith "check") then
    rows ← sealAll out (((s.splitOn "=").getD 1 "60").toNat?.getD 60) 4 rows
  IO.print rows
  IO.FS.writeFile (out ++ "/rows.tsv") rows
  return 0

end A64Safe.OutRow
