import A64Run.Print

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run.Emit

open A64 A64Run A64Run.Plan A64Run.Print

def ls {α : Type} (f : α → String) (l : List α) : String :=
  "[" ++ ", ".intercalate (l.map f) ++ "]"

def srcW : Width → String
  | .w => ".w"
  | .x => ".x"

def srcE : E → String
  | .lit n => s!".lit {n}"
  | .var k i => s!".var {srcW k} {i}"
  | _ => "BAD"

def srcRV : RV → String
  | .full e => s!".full ({srcE e})"
  | .low e => s!".low ({srcE e})"
  | .init r => s!".init {r}"
  | .frame k => s!".frame {k}"
  | .ptr k s e => s!".ptr {k} {s} ({srcE e})"
  | .page i => s!".page {i}"
  | .roPage k b off => s!".roPage {k} {b} {off}"
  | .ro b e => s!".ro {b} ({srcE e})"
  | .gpage k e => s!".gpage {k} ({srcE e})"
  | .quad a b => s!".quad ({srcE a}) ({srcE b})"
  | .spot (.code t) => s!".spot (.code {t})"
  | .spot (.tab i j) => s!".spot (.tab {i} {j})"
  | .spot (.rel i j t) => s!".spot (.rel {i} {j} {t})"
  | .spot .tp => ".spot .tp"
  | .spot (.tpHi i) => s!".spot (.tpHi {i})"
  | .spot (.pg i) => s!".spot (.pg {i})"
  | .junk => ".junk"

def srcRegs (l : List (Nat × RV)) : String :=
  let one := ls fun (p : Nat × RV) => s!"({p.1}, {srcRV p.2})"
  let k := l.length - scratchD.length
  if l.drop k = scratchD then (if k = 0 then "scratchD" else s!"{one (l.take k)} ++ scratchD") else one l

def srcMW : MemWidth → String
  | .b => ".b"
  | .h => ".h"
  | .w => ".w"
  | .x => ".x"

def srcSt (st : St) : String :=
  s!"⟨{st.n}, {srcRegs st.regs}, .junk, {st.sp}, {ls (fun (c : Cell) => s!"⟨{c.off}, {srcMW c.wd}, {srcRV c.rv}⟩") st.cells}⟩"

def srcHead (h : Head) : String :=
  s!"⟨{h.pc}, {ls srcW h.params}, {srcSt h.st}⟩"

def srcLoMem : LoMem → String
  | .ldr mw signed w => s!".ldr {srcMW mw} {signed} {srcW w}"
  | .str mw w => s!".str {srcMW mw} {srcW w}"
  | .fldr => ".fldr"
  | .fstr => ".fstr"

def packed (l : List Nat) : List (Nat × Nat) :=
  l.foldr (fun e out => match out with
    | (x, n) :: t => if x = e then (x, n + 1) :: t else (e, 1) :: out
    | [] => [(e, 1)]) []

def srcRuns (l : List Nat) : String :=
  let ps := packed l
  if ps.length * 2 < l.length then "(" ++ " ++ ".intercalate (ps.map fun (e, n) => s!"List.replicate {n} {e}") ++ ")"
  else ls toString l

def srcSlot : Slot → String
  | .word w => s!".word 0x{String.ofList (Nat.toDigits 16 w.toNat)}#32"
  | .call k => s!".call {k}"
  | .page rd k => s!".page {rd.toNat} {k}"
  | .loadD rt rn k => s!".loadD {rt.toNat} {rn.toNat} {k}"
  | .loadQ rt rn k => s!".loadQ {rt.toNat} {rn.toNat} {k}"
  | .tail k => s!".tail {k}"
  | .addLo rd rn k => s!".addLo {rd.toNat} {rn.toNat} {k}"
  | .adrAt rd k => s!".adrAt {rd.toNat} {k}"
  | .tls hi rd rn k => s!".tls {hi} {rd.toNat} {rn.toNat} {k}"
  | .gotLo rt rn g k => s!".gotLo {rt.toNat} {rn.toNat} {g} {k}"
  | .memLo op rt rn k => s!".memLo ({srcLoMem op}) {rt.toNat} {rn.toNat} {k}"
  | .litAt op rt k => s!".litAt ({srcLoMem op}) {rt.toNat} {k}"
  | .tabLo rd rn k mw rel es => s!".tabLo {rd.toNat} {rn.toNat} {k} {srcMW mw} {rel} {srcRuns es}"

def srcSig (g : Sig) : String :=
  s!"⟨{ls srcW g.args}, {srcW g.ret}, {g.depth}, {ls toString g.keep}, {g.exact}, {ls toString g.locs}, {g.fret}⟩"

def hex16 (v : BitVec 64) : String :=
  let s := String.ofList (Nat.toDigits 16 v.toNat)
  String.ofList (List.replicate (16 - s.length) '0') ++ s

def wrapWords (l : List String) : String := Id.run do
  let mut out := "["
  let mut col := 5
  let mut first := true
  for s in l do
    if !first then
      out := out ++ ","
      col := col + 1
      if col + s.length > 108 then
        out := out ++ "\n    "
        col := 4
      else
        out := out ++ " "
        col := col + 1
    out := out ++ s
    col := col + s.length
    first := false
  return out ++ "]"

instance : Inhabited Prog := ⟨.ret (.lit 0)⟩

structure Done where
  name : String
  lifted : Lifted
  total : Bool
  deriving Inhabited

def succs (p : Prog) : List Nat := (jumps p).map (·.1) |>.eraseDups

partial def closure (bodies : Array Prog) (from_ : List Nat) : List Nat := Id.run do
  let mut seen : List Nat := []
  let mut work := from_
  while !work.isEmpty do
    match work with
    | [] => break
    | h :: t =>
      work := t
      if !seen.contains h then
        seen := h :: seen
        work := succs bodies[h]! ++ work
  return seen

def groups (bodies : List Prog) : List (List Nat) := Id.run do
  let bs := bodies.toArray
  let n := bs.size
  let reach := (List.range n).map fun h => closure bs (succs bs[h]!)
  let r (a b : Nat) : Bool := (reach[a]!).contains b
  let mut out : List (List Nat) := []
  let mut done : List Nat := []
  let mut fuel := n + 1
  while done.length < n && fuel > 0 do
    fuel := fuel - 1
    for h in List.range n do
      if !done.contains h then
        let grp := (List.range n).filter fun j => j == h || (r h j && r j h)
        let ready := grp.all fun g => (succs bs[g]!).all fun j => grp.contains j || done.contains j
        if ready then
          out := out ++ [grp]
          done := done ++ grp
  return out

def isCyclic (bodies : List Prog) : Bool :=
  (groups bodies).any fun g => g.length > 1 ||
    g.any fun h => (succs (bodies[h]!)).contains h

def isTotal (l : Lifted) : Bool := l.total && !isCyclic l.bodies

def blockName (f : String) (l : Lifted) (zone : Bool) (h : Nat) : String :=
  if h == 0 then (if zone then s!"{f}.start" else f)
  else s!"{f}.L{String.ofList (Nat.toDigits 16 (4 * (l.u.heads[h]!).pc))}"

def defs (callees : List Done) (f : String) (l : Lifted) : String := Id.run do
  let total := isTotal l
  let zone := l.u.size != 0
  let rw := l.u.sig.ret
  let env : Style := {
    blocks := (List.range l.bodies.length).map (blockName f l zone)
    callees := callees.map (·.name), partial_ := !total, mem := zone, rw := rw }
  let retTy := if total then tyOf rw else s!"Option ({tyOf rw})"
  let mut out := ""
  for g in groups l.bodies do
    let recursive := g.length > 1 || g.any fun h => (succs (l.bodies[h]!)).contains h
    if g.length > 1 then out := out ++ "mutual\n\n"
    for h in g do
      let hd := l.u.heads[h]!
      let ps := params hd.params (l.names[h]!)
      let ns : Names := (ps.zipIdx).map fun ((s, w), i) => (i, ⟨s, w, 2⟩)
      out := out ++ s!"def {blockName f l zone h}{binders ps}{if zone then " (m : Mem)" else ""} : {retTy} :=\n"
      out := out ++ pp env 2 hd.st.n ns (l.bodies[h]!)
      if recursive then out := out ++ "partial_fixpoint\n"
      out := out ++ "\n"
    if g.length > 1 then out := out ++ "end\n\n"
  if zone then
    let ps := params (l.u.heads[0]!).params (l.names[0]!)
    out := out ++ s!"def {f}{binders ps} : {retTy} :=\n  {f}.start{String.join (ps.map fun p => " " ++ p.1)} noMem\n\n"
  return out

def unitSrc (callees : List Done) (f : String) (l : Lifted) : String :=
  let u := l.u
  s!"def {f}.code : List Slot :=\n  {wrapWords (u.code.map srcSlot)}\n\n" ++
  (if u.data.isEmpty then "" else s!"def {f}.data : List (BitVec 64) :=\n  {wrapWords (u.data.map fun v => s!"0x{hex16 v}#64")}\n\n") ++
  (if u.blobs.isEmpty then "" else s!"def {f}.blobs : List (List (BitVec 8)) :=\n  {ls (fun bs => ls (fun b => s!"0x{String.ofList (Nat.toDigits 16 b.toNat)}#8") bs) u.blobs}\n\n") ++
  (if u.rmap.isEmpty then "" else s!"def {f}.rmap : List (Nat × Nat × Nat) :=\n  {ls (fun (k, b, o) => s!"({k}, {b}, {o})") u.rmap}\n\n") ++
  s!"def {f}.unit : Fn where\n  code := {f}.code\n  sig := {srcSig u.sig}\n  lo := {u.lo}\n  size := {u.size}\n" ++
  s!"  heads := [\n    {",\n    ".intercalate (u.heads.map srcHead)}]\n" ++
  s!"  callees := {ls (fun (d : Done) => s!"⟨{d.name}.unit.sig, {d.total}⟩") callees}\n" ++
  (if u.data.isEmpty then "" else s!"  data := {f}.data\n") ++
  (if u.blobs.isEmpty then "" else s!"  blobs := {f}.blobs\n") ++
  (if u.rmap.isEmpty then "" else s!"  rmap := {f}.rmap\n") ++ "\n"

def vals (ps : List (String × Width)) : String :=
  ls (fun (p : String × Width) => s!"{srcW p.2} {p.1}") ps

def fnParams (d : Done) : List (String × Width) :=
  params (d.lifted.u.heads[0]!).params (d.lifted.names[0]!)

def app (f : String) (ps : List (String × Width)) : String :=
  f ++ String.join (ps.map fun p => " " ++ p.1)

def resText : Width → Bool → String
  | .w, false => "(gpr t 0).setWidth 32"
  | .x, false => "gpr t 0"
  | .w, true => "(low64 t 0).setWidth 32"
  | .x, true => "low64 t 0"

def loadedSrc (callees : List Done) (f : String) (data : Nat := 0) : String := Id.run do
  let n := callees.length
  if data != 0 then
    let vs := (List.range n).map fun i => s!"c{i}"
    let ds := (List.range data).map fun i => s!"d{i}"
    let gs := (callees.zip vs).map fun (d, v) => s!" ∧\n    {d.name}.Loaded img {v}"
    let to := if n == 0 then "(fun _ => 0)" else s!"(fun k => [{", ".intercalate vs}].getD k 0)"
    let at_ := s!"(fun k => [{", ".intercalate ds}].getD k 0)"
    return s!"def {f}.Loaded (img : Mem) (base : BitVec 64) : Prop :=\n  ∃ {" ".intercalate (vs ++ ds)} : BitVec 64,\n    Placed img base {f}.code {to} {at_} ∧\n    Holds img {f}.data {at_}{String.join gs}\n\n"
  if n == 0 then return s!"def {f}.Loaded (img : Mem) (base : BitVec 64) : Prop :=\n  Placed img base {f}.code fun _ => 0\n\n"
  let vs := (List.range n).map fun i => s!"c{i}"
  let gs := (callees.zip vs).map fun (d, v) => s!"{d.name}.Loaded img {v}"
  return s!"def {f}.Loaded (img : Mem) (base : BitVec 64) : Prop :=\n  ∃ {" ".intercalate vs} : BitVec 64, Placed img base {f}.code (fun k => [{", ".intercalate vs}].getD k 0) ∧\n    {" ∧ ".intercalate gs}\n\n"

def argHyps (g : Sig) (ps : List (String × Width)) : String :=
  String.join (ps.zipIdx.map fun ((s, w), i) =>
    let k := g.key i
    let at_ := if k < 64 then s!"gpr s {k}" else s!"low64 s {k - 64}"
    match w with
    | .w => s!" (h{i} : ({at_}).setWidth 32 = {s})"
    | .x => s!" (h{i} : {at_} = {s})")

def anon (n : Nat) : String :=
  if n == 0 then "trivial" else "⟨" ++ String.join ((List.range n).map fun i => s!"h{i}, ") ++ "trivial⟩"

def correctSrc (f : String) (l : Lifted) : String :=
  let u := l.u
  let ps := params (l.u.heads[0]!).params (l.names[0]!)
  let call := app f ps
  let post := s!"Post {u.sig.depth} {ls toString u.sig.keep} s t"
  let use := s!"correct_of ({f}.meets hl) {vals ps} hp rfl {anon ps.length}"
  let res := resText u.sig.ret u.sig.fret
  let head := s!"theorem {f}.correct (img : Mem) (base : BitVec 64) (hl : {f}.Loaded img base) (s : State)\n    (hp : Pre img base {u.sig.depth} s){binders ps}{argHyps u.sig ps} :\n"
  if isTotal l then
    head ++ s!"    ∃ k t, runN k s = some t ∧ {res} = {call} ∧ {post} := by\n  kernel_exact ({use}).1 _ rfl\n\n"
  else if u.sig.exact then
    head ++ s!"    (∀ r, {call} = some r → ∃ k t, runN k s = some t ∧ {res} = r ∧ {post}) ∧\n    ({call} = none → ∀ k, (runN k s).isSome = true) := by\n  have h := {use}\n  kernel_exact And.intro h.1 (h.2 rfl)\n\n"
  else
    head ++ s!"    ∀ r, {call} = some r → ∃ k t, runN k s = some t ∧ {res} = r ∧ {post} := by\n  kernel_exact ({use}).1\n\n"

def checks (callees : List Done) (f : String) (l : Lifted) : String :=
  loadedSrc callees f l.u.data.length ++ s!"lift_check {f}{String.join (callees.map fun d => " " ++ d.name)}\n\n" ++ correctSrc f l

def emitFn (callees : List Done) (f : String) (l : Lifted) : String :=
  unitSrc callees f l ++ defs callees f l ++ checks callees f l

end A64Run.Emit
