import A64Safe
import A64Safe.Reach
import A64Safe.Edges
import A64Run.Emit
import A64Run.Why

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

open A64 (Width)
open A64Run A64Run.Emit A64Run.Print A64Safe

namespace A64Safe.Main

structure Item where
  d : Done
  callees : List String
  brks : List Nat
  never : Bool
  quiet : Bool
  calls : Hunt.Asked
  args : List Width
  far : Reach.Far := {}
  pac : Bool := false
  table : Bool := false
  edges : List Border.Edge := []
  odd : List Nat := []

def hexNat? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun n c => n.bind fun n =>
    if c.isDigit then some (n * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87)) else none) (some 0)

def width? : String → Option Width
  | "w" => some .w
  | "x" => some .x
  | "d" => some .x
  | _ => none

def placesOf (l : List String) : List Nat :=
  if l.contains "d" then
    (l.foldl (fun (o, x, d) a => if a == "d" then (o ++ [d], x, d + 1) else (o ++ [x], x + 1, d)) (([] : List Nat), 0, 64)).1
  else []

def floatsIn : Prog → List (Width × Nat)
  | .ret _ | .jump _ _ => []
  | .bind _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => floatsIn k
  | .ite _ a b => floatsIn a ++ floatsIn b
  | .callT w g _ k => (if fbase ≤ g then [(w, g - fbase)] else []) ++ floatsIn k

def floatRows (ps : List Prog) : List (String × String) :=
  let l := ps.flatMap floatsIn
  let toInt := [(Width.x, 10), (Width.x, 11), (Width.w, 0), (Width.w, 1)]
  (if l.contains (.x, 3) then [("fdiv", "a float division by zero gives an infinity or a NaN; it does not trap, in the old code and in Stave")] else []) ++
    (if l.any toInt.contains then [("to_int", "a float outside the range of the integer type gives the nearest limit of that type, a NaN gives 0; it does not trap, in the old code and in the printed as|")] else [])

def slot? (s : String) : Option Slot :=
  if let some d := dataSlot? s then some d
  else if s.startsWith "@" then ((s.drop 1).toString.toNat?).map .call
  else ((hexNat? s).filter (· < 2 ^ 32)).map fun n => .word (BitVec.ofNat 32 n)

def isBrk : Slot → Bool
  | .word w => match A64.decode w with
    | some (.brk _) => true
    | _ => false
  | _ => false

def wordsOf (code : List Slot) : List (BitVec 32) := code.filterMap fun s => match s with | .word w => some w | _ => none

def hasPac (code : List Slot) : Bool :=
  code.any fun s => match s with | .word w => pacHint w | _ => false

def pacNote : String :=
  "; assumes a CPU without pointer authentication (hints such as paciasp and autiasp leave x30 unchanged)"

def hex (n : Nat) : String := "+0x" ++ String.ofList (Nat.toDigits 16 n)

def said : Why → String
  | .wild => "access outside the function's own frame area"
  | .raw => "read of bytes never written"
  | .callee => "callee gives no result"
  | .div0 => "divisor 0, ARM gives 0"
  | .minus => "smallest number / -1, ARM wraps"
  | .shift => "shift amount not below the width, ARM cuts it"
  | .cross => "index passes a place where another array may begin or end"
  | .near => "index reaches a place that may belong to another array"
  | .wrap => "wraps"
  | .args => "arguments of a call"

def tag : Why → String
  | .wild => "outside" | .raw => "unwritten" | .callee => "callee" | .div0 => "div0" | .minus => "min_div" | .shift => "shift"
  | .cross => "crosses" | .near => "beside" | .wrap => "wrap" | .args => "arguments"

def whys : List Why := [.wild, .raw, .callee, .div0, .minus, .shift, .cross, .near, .wrap, .args]

def whyOf (c : Nat) : Why := (whys.find? fun y => y.num == numOf c).getD .wrap

def codesQ : Q → List Nat
  | .bind _ _ k => codesQ k
  | .ite _ t f => codesQ t ++ codesQ f
  | .callT _ _ _ k => codesQ k
  | .callP pc _ _ _ k => code .callee pc :: codesQ k
  | .load pc _ _ _ k => code .wild pc :: code .raw pc :: codesQ k
  | .store pc _ _ _ _ k => code .wild pc :: codesQ k
  | .loadN pc _ _ _ k => code .wild pc :: code .raw pc :: codesQ k
  | .storeN pc _ _ _ _ k => code .wild pc :: codesQ k
  | .note pc c k => code c.why pc :: codesQ k
  | _ => []

def valText (vs : List Val) : String :=
  ", ".intercalate (vs.map fun v => match v with
    | .w v => toString v.toNat
    | .x v => toString v.toNat)

def valSrc (vs : List Val) : String :=
  ls (fun v => match v with
    | .w v => s!".w {v.toNat}#32"
    | .x v => s!".x {v.toNat}#64") vs

def roams : Prog → Bool
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k => roams k
  | .ite _ t f => roams t || roams f
  | .load _ o k | .store _ _ o _ k | .loadN _ o k | .storeN _ _ o _ k => !Border.isLit o || roams k
  | _ => false

def leanName (n : String) : String :=
  "old_" ++ n.map fun c => if c == '.' then '_' else c

structure Row where
  addr : String
  kind : String
  verdict : String
  thm : String
  detail : String

def callsOf (cs : List Item) : Hunt.Asked :=
  let arr := cs.toArray
  let qs := arr.map fun i => let l := quests i.d.lifted.u i.d.lifted.bodies
    (l.toArray, Hunt.steers l (i.d.lifted.u.heads.map fun h => h.params.length))
  let runs (w : Width) (g : Nat) (as : List Val) : Hunt.Reply w :=
    match arr[g]?, qs[g]? with
    | none, _ | _, none => .stop
    | some i, some (q, keep) => match Hunt.run i.calls (fun _ _ => []) i.d.lifted.u.sig.ret 0 q keep [] Hunt.calleeRounds 0 0 as #[] [] (0, []) with
      | (.ret r, _) => .val (BitVec.ofNat w.bits r)
      | (.long, _) | (.late _, _) => .late
      | _ => .stop
  ⟨fun w g as => if fbase ≤ g then fopT w g as else match runs w g as with
    | .val v => v
    | _ => 0, runs⟩

def read (done : List (String × Item)) : List String → Except String Item
  | name :: ret :: argc :: rest => do
    let some n := argc.toNat? | .error "bad request"
    let some args := (rest.take n).mapM width? | .error "bad argument type"
    let locs := placesOf (rest.take n)
    let fret := ret == "d"
    let some ret := width? ret | .error "bad result type"
    if locs.any fun k => k = 8 ∨ k = 72 then .error "arguments on the stack"
    let rest := rest.drop n
    let some cc := (rest.headD "").toNat? | .error "bad request"
    let callees := (rest.drop 1).take cc
    let raw := rest.drop (1 + cc)
    let ds ← callees.mapM fun g => match done.lookup g with
      | some d => .ok d
      | none => .error s!"callee {g} is not lifted"
    let some code := (raw.filter (!isMeta ·)).mapM slot? | .error s!"not lifted: {oddsText raw}"
    let brks := code.zipIdx.filterMap fun (s, i) => if isBrk s then some i else none
    let slots := code.map fun s => if isBrk s then .word 0x14000000#32 else s
    let blobs := blobsOf raw
    let rmap := rmapOf raw
    match Plan.plan slots args ret (ds.map fun i => ⟨i.d.lifted.u.sig, i.d.total⟩) (locs := locs) (fret := fret) (data := dataOf raw) (blobs := blobs) (rmap := rmap) with
    | .error e => .error s!"not lifted: {e.text}"
    | .ok l =>
      if l.bodies.any tested then .error "not lifted: orr puts a value without a known bound on an address of the own frame"
      else if l.bodies.any A64Run.Plan.hasRoCall || (!l.u.blobs.isEmpty && !callees.isEmpty) then
        .error "dynamic read-only table"
      else
        let cs := if blobs.isEmpty then callsOf ds else .of (roCalls blobs)
        .ok ⟨⟨name, l, isTotal l⟩, callees, brks, false, true, cs, args, {}, hasPac code || ds.any (·.pac), tableNote (wordsOf code) != "" || ds.any (·.table), Border.edgesOf raw, Border.oddsOf raw⟩
  | _ => .error "bad request"

def saidAt (traps : String → Bool) (p : Reach.Place) : String :=
  if p.2 == Reach.endCode then (if traps p.1 then s!"a brk or a loop without end in {p.1}" else s!"loop without end in {p.1}") else s!"{p.1} {hex (4 * pcOf p.2)} {tag (whyOf p.2)}"

def farRows (traps : String → Bool) (ds : List (String × Item)) (hit : Nat → Option Hunt.Hit) (tried : Nat) (open_ : List Reach.Place) (thm : String) : List (Reach.Place × Row) :=
  let fs := ds.map fun (n, d) => (n, d.far)
  let one := (Reach.farsOf fs).zipIdx.map fun (p, k) =>
    let via := (fs.filter fun (_, d) => d.listed.contains p).map (·.1)
    let text := s!"the call of {", ".intercalate via}"
    (p, match hit (Reach.farBase + k) with
      | some x => (if p.2 != Reach.endCode && whyOf p.2 == .cross then
          ⟨"", "callee", "unknown", "", s!"{text} reaches {saidAt traps p}, an error only if the border named there is right; arguments {valText x.as}"⟩
        else ⟨"", "callee", "input", "", s!"{text} reaches {saidAt traps p}; arguments {valText x.as}"⟩ : Row)
      | none => if open_.contains p then ⟨"", "callee", "unknown", "", s!"no proof that {text} never reaches {saidAt traps p}, and no input found in {tried} tries"⟩
        else ⟨"", "callee", "proved", s!"within_{(via.headD "").map fun x => if x == '.' then '_' else x}", s!"for all inputs: {text} passes arguments with which {saidAt traps p} is not reached"⟩)
  one ++ (fs.filter fun (_, d) => d.supposed).map fun (n, _) => (("", 0), ⟨"", "callee", "if_one_array", thm, s!"{n} has rows that are no error only if an area of its frame is one array"⟩)

def hexes (l : List Nat) : String := ", ".intercalate ((l.eraseDups.mergeSort).map fun pc => hex (4 * pc))

def arrayRow (at_ all_ : String) (r : Rng) (marks : List Nat) (hit : Option Hunt.Hit) (tried : Nat) : Row :=
  let some_ := match hit with
    | some x => s!"; arguments {valText x.as} pass one of them"
    | none => s!"; no input found in {tried} tries that passes one of them"
  ⟨at_, "beside", "if_one_array", all_, s!"for all inputs the index stays in bytes {r.1} to {r.2 - 1} of the frame area; that is no error if these bytes are one array, which the binary does not say: the index passes {" ".intercalate (marks.map toString)}, where other instructions use a fixed place, begin, or stop reading{some_}"⟩

def cutText (c : Border.Cut) (past : String) : String :=
  let below := if c.below.isEmpty then "" else s!"; the index at {hexes c.below} ends right before it"
  let from_ := if c.from_.isEmpty then "" else s!"; the index at {hexes c.from_} begins there"
  s!"the index goes past byte {c.at_} of the frame area, where one array may end and the next begin. This border is a guess, the binary does not say where arrays end: an error if it is right, none if both sides are one array; {past}{below}{from_}"

def lateText (as : List Val) : String :=
  s!"; with the arguments {valText as} the callee still runs after {Hunt.calleeRounds} rounds, it may be endless or only long"

structure Result where
  item : Item
  rows : List Row
  cfg : Cfg
  ok : Bool
  hits : List Hunt.Hit
  asm : Asm := {}
  ask : Asm := {}
  lines : Border.Lines := {}
  steps : List Reach.Step := []

def thmOf (c : Nat) : String := s!"{tag (whyOf c)}_{String.ofList (Nat.toDigits 16 (4 * pcOf c))}"

def shown (i : Item) (c : Cfg) (h : Hunt.Hit) : Bool :=
  h.code < 2 ^ 40 && whyOf h.code != .wrap && (c.sk.contains h.code || whyOf h.code == .near) && h.visits ≤ 30 && i.callees.isEmpty

def codeAt (done : List (String × Item)) (i : Item) : Reach.Code :=
  let ds := i.callees.filterMap fun c => done.lookup c
  ⟨i.d.name, i.d.lifted.u, i.d.lifted.bodies, i.calls,
    ds.map (fun d => if d.d.total || !d.never then none else some (d.d.lifted.u.sig.args, d.d.lifted.u.sig.ret)), (i.callees.zip ds).map fun (n, d) => (n, d.far), {}⟩

def study (done : List (String × Item)) (i : Item) (tries : Nat) : Result := Id.run do
  let u := i.d.lifted.u
  let ps := i.d.lifted.bodies
  let ds := i.callees.filterMap fun c => done.lookup c
  let me := codeAt done i
  let cs := me.cs
  let fars := me.ds
  let f := Find.find u ps cs {} (fars.zipIdx.filterMap fun ((_, d), g) => if d.listed.isEmpty then none else some g)
  let (f, edge, own, astray) := Border.foundIn i.edges u ps f
  let f := Trim.found u ps f
  let ok := certified u ps f.cfg f.asm
  let ask : Asm := { cross := f.asm.cross, near := edge.reach }
  let qs := quests u ps ask
  let codes := (qs.flatMap codesQ).eraseDups
  let wraps := codes.filter fun c => whyOf c == .wrap
  let sites := codes.filter fun c => whyOf c != .wrap
  let left := if ok then f.left else sites
  let bh := u.heads.zipIdx.filterMap fun (h, k) => if i.brks.contains h.pc then some (k, h.pc) else none
  let ends := ok && f.cfg.term
  let clean := ends && left.all fun c => 3 ≤ numOf c
  let all_ := if clean then "strict" else "guarded"
  let end_ := if clean then "strict" else "ends"
  let ks := (ps.flatMap Find.lits).eraseDups.take 60
  let hard := !left.isEmpty || !ends || fars.any fun d => !d.2.listed.isEmpty
  let most := 250 * max tries 1000
  let h := Hunt.hunt i.calls u ps ks bh (if hard then tries else 0) (if hard then 20000 else 300)
    ⟨((left.filter fun c => whyOf c != .wrap).mergeSort fun a b => numOf a ≤ numOf b).map ({ code := · }) ++ Reach.goalsOf fars, !ends && !i.d.total,
      Reach.touchOf fars (Reach.farsOf fars), if hard then max 8 (min 40 (80 / max (Reach.farsOf fars).length 1)) * tries else 0, if hard then 100 * tries else 0, most⟩ ask
  let hit (c : Nat) := h.hits.find? (·.code == c)
  let mut rows : List Row := (i.odd ++ astray).eraseDups.map fun pc => ⟨hex (4 * pc), "crosses", "unknown", "", Border.oddText⟩
  for c in sites do
    let y := whyOf c
    let at_ := hex (4 * pcOf c)
    let spot := pcOf c
    let r : Row := if let some r := (if left.contains c then none else if y == .near then f.asm.near.lookup spot else none) then
        arrayRow at_ all_ r ((edge.marks.lookup spot).getD []) (hit c) h.tried
      else if !left.contains c then
        let more := match y with
          | .wild => s!", inside the {u.size} bytes of the own frame area"
          | .cross => match f.asm.cross.lookup spot with
            | some r => s!" the index stays in bytes {r.1} to {r.2 - 1} of the frame area{(own.lookup spot).getD ""}"
            | none => ""
          | _ => ""
        ⟨at_, tag y, "proved", all_, s!"for all inputs{more}"⟩
      else if let some e := (if y == .cross then edge.cuts.find? (·.pc == spot) else none) then
        match hit c with
        | some x => ⟨at_, tag y, "unknown", if shown i f.cfg x then thmOf c else "", cutText e s!"arguments {valText x.as} go past it"⟩
        | none => ⟨at_, tag y, "unknown", "", cutText e s!"no proof that the index stays on one side, and no input found in {h.tried} tries that goes past it"⟩
      else match hit c with
        | some x => if y == .cross && ((own.lookup spot).any fun t => (t.splitOn "border:base").length > 1) then
            ⟨at_, tag y, "unknown", "", s!"no proof that the index stays in the place of one variable, and nothing shows from which variable the code starts; arguments {valText x.as} leave it"⟩
          else ⟨at_, tag y, "input", if shown i f.cfg x then thmOf c else "", s!"{if y == .cross && (own.lookup spot).isSome then "index leaves the bytes of its variable" else said y}; arguments {valText x.as}{if x.used then "" else "; the answer for these arguments is the same with another result there"}{if y == .cross then ((own.lookup spot).map Border.assumed).getD "" else ""}"⟩
        | none => ⟨at_, tag y, "unknown", "", s!"no proof, and no input found in {h.tried} tries{match (if y == .callee then h.late.lookup spot else none) with | some as => lateText as | none => ""}"⟩
    rows := rows ++ [r]
  for b in i.brks do
    let r : Row := match bh.find? (·.2 == b) with
      | none => ⟨hex (4 * b), "brk", if ends then "proved" else "absent", if ends then end_ else "", "no path of the model leads to it"⟩
      | some _ => if ends then ⟨hex (4 * b), "brk", "proved", end_, "for all inputs, brk read as a jump to itself"⟩
        else match hit (Hunt.brkCode b) with
          | some x => ⟨hex (4 * b), "brk", "input", "", s!"the old code traps here; arguments {valText x.as}"⟩
          | none => ⟨hex (4 * b), "brk", "unknown", "", s!"no proof, and no input found in {h.tried} tries"⟩
    rows := rows ++ [r]
  let missing := (Reach.farsOf fars).zipIdx.filterMap fun (p, k) => if (hit (Reach.farBase + k)).isSome then none else some p
  let (steps, still) := if ok && Reach.passed f.cfg then Reach.outward me f.asm missing "within_" else ([], missing)
  let farther := farRows (fun n => (done.lookup n).any (!·.brks.isEmpty)) (i.callees.zip ds) hit h.tried still all_
  rows := rows ++ farther.map (·.2)
  if !i.d.total then
    let r : Row :=
      if ends then ⟨"", "end", "proved", end_, if left.any (fun c => numOf c < 3) then "every run ends or stops at a listed access" else "every run ends"⟩
      else match h.round, h.long with
        | some (as, n), _ => ⟨"", "end", "input", "", s!"runs without end, the values that steer it are the same again within {n} rounds; arguments {valText as}"⟩
        | none, some as => ⟨"", "end", "unknown", "", s!"no end found and no proof of one: with the arguments {valText as} the loop still runs after 20000 rounds, and no state was seen twice; it may be endless or only long"⟩
        | none, none => ⟨"", "end", "unknown", "", if let some p := h.late.head? then s!"no proof that it ends{lateText p.2}" else if bh.isEmpty then s!"no proof that it ends; {h.tried} inputs end" else "a run that reaches brk has no end in the model, see the row of brk"⟩
    rows := rows ++ [r]
  if ps.any roams then
    rows := rows ++ [⟨"", "arrays", "hint", "", s!"array lengths are not in the binary: an index past an end that stays inside the {u.size} bytes of the own frame area shows only where a row crosses or beside lists it"⟩]
  for (k, text) in floatRows ps do
    rows := rows ++ [⟨"", k, "hint", "", text⟩]
  for (s, k) in u.code.zipIdx do
    if match s with | .word w => vecShift w | _ => false then rows := rows ++ [⟨hex (4 * k), "shift", "unknown", "", vecShiftText⟩]
  for c in wraps do
    if let some x := hit c then rows := rows ++ [⟨hex (4 * pcOf c), "wrap", "hint", "", s!"the result does not fit in the width, often wanted; arguments {valText x.as}"⟩]
  if h.cut then rows := rows.map fun r => if r.verdict == "unknown" then { r with detail := s!"{r.detail}; the search for an input was cut after {most} loop rounds" } else r
  let open_ (r : Row) := r.verdict == "input" || r.verdict == "unknown"
  let own := (sites.filter fun c => rows.any fun r => open_ r && r.addr == hex (4 * pcOf c) && r.kind == tag (whyOf c)).map fun c => (i.d.name, c)
  let own := own ++ (if rows.any fun r => open_ r && r.kind == "end" then [(i.d.name, Reach.endCode)] else [])
  let listed := (own ++ (farther.filter fun p => open_ p.2).map (·.1)).eraseDups
  return ⟨{ i with never := clean, quiet := rows.all fun r => r.verdict == "proved" || r.verdict == "absent" || r.verdict == "hint",
                   far := Reach.farOf { me with asm := { cross := f.asm.cross.filter fun (pc, _) => left.contains (code .cross pc) } } listed (rows.any (·.verdict == "if_one_array")) }, rows, f.cfg, ok, h.hits, f.asm, ask, edge, steps⟩

def wt : Width → String
  | .w => ".w"
  | .x => ".x"

def linSrc (l : Lin) : String := s!"⟨{l.c}, {ls (fun p => s!"({p.1}, {p.2})") l.l}⟩"

def rngSrc (r : Rng) : String := s!"({r.1}, {r.2})"

def factSrc (f : Fact) : String := s!"⟨{wt f.w}, {linSrc f.l}, {f.lo}, {f.hi}⟩"

def askSrc (p : Ask) : String := s!"⟨{ls rngSrc p.rs}, {ls factSrc p.fs}⟩"

def invSrc (I : Inv) : String :=
  s!"⟨{ls rngSrc I.bs}, {ls (fun (f : Fact) => s!"⟨{wt f.w}, {linSrc f.l}, {f.lo}, {f.hi}⟩") I.fs}, {I.z}, {ls (fun (r : Width × Lin) => s!"({wt r.1}, {linSrc r.2})") I.rank}, {ls (fun (p : Nat × Lin) => s!"({p.1}, {linSrc p.2})") I.up}⟩"

def asmSrc (a : Asm) : String :=
  let at_ (l : List (Nat × Rng)) := ls (fun (pc, r) => s!"({pc}, {rngSrc r})") l
  if a.cross.isEmpty && a.near.isEmpty && a.needs.isEmpty then "" else s!" ⟨{at_ a.cross}, {at_ a.near}, {ls (fun (g, rs) => s!"({g}, {askSrc rs})") a.needs}⟩"

def cfgSrc (c : Cfg) : String :=
  s!"⟨{ls toString c.M}, {ls toString c.sk}, {c.term}, {ls (fun p => ls wt p) c.ps},\n  [" ++ ",\n   ".intercalate (c.invs.map invSrc) ++
    s!"],\n  {ls (fun (o : Option (List Width × Width)) => match o with | none => "none" | some (l, w) => s!"some ({ls wt l}, {wt w})") c.cs}, {c.cut}" ++
    s!", {ls (fun l => ls (fun (x, w) => s!"({x}, {wt w})") l) c.cells}, {ls (fun (r : Nat × Nat × Nat) => s!"({r.1}, {r.2.1}, {r.2.2})") c.room}⟩"

def chunk (r : Result) (ds : List (String × Item)) (proved : Bool) : String := Id.run do
  let i := r.item
  let f := leanName i.d.name
  let u := i.d.lifted.u
  let ps := params (u.heads[0]!).params (i.d.lifted.names[0]!)
  let cs := i.callees.filterMap fun c => ds.lookup c
  let C := if cs.isEmpty then (if u.blobs.isEmpty then "noCalls" else s!"(roCalls {f}.blobs)") else if proved then (if u.blobs.isEmpty then s!"{f}.calls" else s!"(roCalls {f}.blobs {f}.calls)") else (if u.blobs.isEmpty then "noCalls" else s!"(roCalls {f}.blobs)")
  let all := if ps.isEmpty then "" else s!"∀{binders ps}, "
  let mut out := s!"section safe_{f}\n\n"
  if !proved then
    out := out ++ s!"def {f}.progs : List Prog := A64Safe.progsOf {f}.unit\n\n"
  if r.ok then
    out := out ++ s!"def {f}.care : A64Safe.Cfg :=\n  {cfgSrc r.cfg}\n\n"
    out := out ++ s!"theorem {f}.certified : A64Safe.certified {f}.unit {f}.progs {f}.care{asmSrc r.asm} = true := by kernel_rfl\n\n"
    let hF := if C == "noCalls" || u.blobs.isEmpty == false && cs.isEmpty then "A64Safe.floats_none" else "(by intro w j as; cases w <;> kernel_rfl)"
    let hC := if r.cfg.cs.all Option.isNone then s!"A64Safe.calls_none {hF} rfl rfl" else
      let one (o : Option (List Width × Width) × Item) : String := match o.1 with
        | none => "trivial"
        | some _ => s!"{leanName o.2.d.name}.never_none"
      s!"A64Safe.calls_of {hF} (by kernel_exact {(r.cfg.cs.zip cs).foldr (fun p acc => s!"(And.intro {one p} {acc})") "trivial"})"
    out := out ++ s!"theorem {f}.calls_ok : A64Safe.CallsOk {f}.care {C} := {hC}\n\n"
    if i.never then
      out := out ++ s!"theorem {f}.strict : {all}A64Safe.Strict {f}.unit {f}.progs {C} {ls toString r.cfg.sk} {A64Run.Emit.vals ps}{asmSrc r.asm} := by\n  kernel_exact A64Safe.strict_all {f}.certified {f}.calls_ok (by kernel_rfl)\n#print axioms {f}.strict\n\n"
      if !proved && !u.blobs.isEmpty && cs.isEmpty then
        let vals := s!"{A64Run.Emit.vals ps} {ls toString u.sig.locs}"
        out := out ++ s!"theorem {f}.lifted : {f}.unit.checkRo {f}.progs = true := by kernel_rfl\n\n"
        out := out ++ s!"theorem {f}.machine \{img : Mem} \{base : BitVec 64} \{rbase : Nat → BitVec 64} \{s : State}\n    (hl : ∃ data, Placed img base {f}.unit.code (fun _ => 0#64) data ∧ A64Run.Holds img {f}.unit.data data ∧ RMapOk {f}.unit.blobs img rbase {f}.unit.rmap data)\n    (hp : Pre img base {u.sig.depth} s){binders ps} (ha : ArgsAt s {vals}) :\n    ∃ r, Returns {u.sig.depth} {ls toString u.sig.keep} {wt u.sig.ret} s r {u.sig.fret} :=\n  A64Safe.ro_returns (u := {f}.unit) {f}.lifted (by kernel_rfl) ({f}.strict{String.join (ps.map fun p => " " ++ p.1)}) hl (fun _ _ h => by cases h)\n    (floatOk_of (by kernel_exact fop_refl .w) (by kernel_exact fop_refl .x)) (roOk_roCalls _ _ (by decide)) hp rfl ha\n#print axioms {f}.machine\n\n"
      if proved && !i.d.total then
        let post := s!"Post {u.sig.depth} {ls toString u.sig.keep} s t"
        out := out ++ s!"theorem {f}.never_none : {all}∃ r, {app f ps} = some r := by\n  have h := fun as hw => A64Safe.total_of {f}.checked (by kernel_rfl) {f}.eqs {f}.certified {f}.calls_ok (by kernel_rfl) (by kernel_rfl) as hw\n{if ps.isEmpty then "" else s!"  intro{String.join (ps.map fun p => " " ++ p.1)}\n"}  kernel_exact h {A64Run.Emit.vals ps} rfl\n#print axioms {f}.never_none\n\n"
        out := out ++ s!"theorem {f}.returns (img : Mem) (base : BitVec 64) (hl : {f}.Loaded img base) (s : State)\n    (hp : Pre img base {u.sig.depth} s){binders ps}{argHyps u.sig ps} :\n    ∃ r k t, {app f ps} = some r ∧ runN k s = some t ∧ {resText u.sig.ret u.sig.fret} = r ∧ {post} := by\n  obtain ⟨r, h⟩ := {app (f ++ ".never_none") ps}\n  obtain ⟨k, t, h1, h2, h3⟩ := (correct_of ({f}.meets hl) {A64Run.Emit.vals ps} hp rfl {tup ps}).1 r (by kernel_exact h)\n  exact ⟨r, k, t, h, h1, h2, h3⟩\n#print axioms {f}.returns\n\n"
    else
      if r.cfg.term then
        out := out ++ s!"theorem {f}.ends : ∀ as, as.map Val.wd = paramsAt {f}.unit 0 → A64Safe.Ends {f}.unit {f}.progs {C} {f}.care.sk as{asmSrc r.asm} :=\n  A64Safe.ends_all {f}.certified {f}.calls_ok (by kernel_rfl)\n#print axioms {f}.ends\n\n"
      out := out ++ s!"theorem {f}.guarded : ∀ as, as.map Val.wd = paramsAt {f}.unit 0 → A64Safe.Guarded {f}.unit {f}.progs {C} {f}.care.sk as{asmSrc r.asm} :=\n  A64Safe.guarded_all {f}.certified {f}.calls_ok\n#print axioms {f}.guarded\n\n"
  for h in r.hits do
    if shown i r.cfg h then
      out := out ++ s!"theorem {f}.{thmOf h.code} : A64Safe.Shows {f}.unit {f}.progs {C} {repr (whyOf h.code)} {pcOf h.code} {valSrc h.as}{asmSrc r.ask} :=\n  A64Safe.shows_of {h.visits + 1} (by kernel_rfl)\n#print axioms {f}.{thmOf h.code}\n\n"
  if r.ok && proved then
    for s in r.steps do
      if let some d := ds.lookup s.fn then
        let g := leanName s.fn
        let C := if d.callees.isEmpty then "noCalls" else s!"{g}.calls"
        let asm := if (asmSrc s.asm).isEmpty then " {}" else asmSrc s.asm
        let pre := askSrc s.pre
        out := out ++ s!"def {f}.{s.label}.care : A64Safe.Cfg :=\n  {cfgSrc s.cfg}\n\n"
        out := out ++ s!"theorem {f}.{s.label}.certified : A64Safe.certified {g}.unit {g}.progs {f}.{s.label}.care{asm} {pre} = true := by kernel_rfl\n\n"
        out := out ++ s!"theorem {f}.{s.label} : A64Safe.Within {g}.unit {g}.progs {C} {f}.{s.label}.care.sk {pre}{asm} :=\n  A64Safe.within_of {f}.{s.label}.certified (A64Safe.calls_same {g}.calls_ok rfl)\n#print axioms {f}.{s.label}\n\n"
        if s.cfg.term then
          out := out ++ s!"theorem {f}.{s.label}.ends : A64Safe.EndsWithin {g}.unit {g}.progs {C} {f}.{s.label}.care.sk {pre}{asm} :=\n  A64Safe.ends_within_of {f}.{s.label}.certified (A64Safe.calls_same {g}.calls_ok rfl) rfl\n#print axioms {f}.{s.label}.ends\n\n"
  return out ++ s!"end safe_{f}\n\n"
where
  tup (ps : List (String × Width)) : String := anon ps.length

def provable (i : Item) : Bool :=
  i.brks.isEmpty && i.args.length ≤ 8 && i.d.lifted.u.blobs.isEmpty

structure Seen where
  never : Bool
  quiet : Bool
  good : Bool

def Seen.text (x : Seen) : String :=
  let t := (if x.never then "n" else "") ++ (if x.quiet then "q" else "") ++ (if x.good then "g" else "")
  if t.isEmpty then "-" else t

def Seen.of (s : String) : Seen := ⟨s.contains 'n', s.contains 'q', s.contains 'g'⟩

def farWords (f : Reach.Far) : List String := (if f.supposed then ["array"] else []) ++ f.listed.map (fun p => s!"{p.2}@{p.1}") ++
  f.cross.map fun (pc, r) => s!"{pc}:{r.1}:{r.2}"

def farRead (c : Reach.Code) (ws : List String) : Reach.Far :=
  let cross := ws.filterMap fun w => match (w.splitOn ":").map String.toNat? with
    | [some pc, some lo, some hi] => some (pc, lo, hi)
    | _ => none
  Reach.farOf { c with asm := { cross := cross } } (ws.filterMap fun w => match w.splitOn "@" with
    | n :: a :: rest => n.toNat?.map fun n => ("@".intercalate (a :: rest), n)
    | _ => none) (ws.contains "array")

def sure (r : Row) : Bool := r.verdict == "proved" || r.verdict == "if_one_array"

@[noinline] def force {α : Type} (f : Unit → α) : IO α := do return f ()

def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let a ← IO.monoMsNow
  let x ← force f
  return (x, (← IO.monoMsNow) - a)

def refusedRows (name e : String) (rest : List String) : String := Id.run do
  let mut rows := s!"{name}\t\tmodel\tunknown\t\t{e}\n"
  let argc := ((rest.drop 2).headD "").toNat?.getD 0
  let cc := ((rest.drop (3 + argc)).headD "").toNat?.getD 0
  for (s, k) in (rest.drop (4 + argc + cc)).zipIdx do
    if ((slot? s).map isBrk).getD false then rows := rows ++ s!"{name}\t{hex (4 * k)}\tbrk\tunknown\t\tthe function is not lifted\n"
  return rows

def unwritten (i : Item) : String :=
  if 8 < i.args.length then s!"the program finds a certificate, but the lifter proves at most 8 arguments, not {i.args.length}"
  else if !i.brks.isEmpty then "the program finds a certificate, but a function with brk and callees gets no theorem"
  else "the program finds a certificate, but a callee has no theorem"

def wideOf (done : List (String × Item)) : Nat → Item → Bool
  | 0, _ => true
  | n + 1, i => wideNote (wordsOf i.d.lifted.u.code) != "" || i.callees.any fun c => match done.lookup c with
    | some d => wideOf done n d
    | none => true

def rowsOf (name : String) (r : Result) (written : Bool) (wide : Bool := false) : String := Id.run do
  let mut rows := ""
  let pn := (if r.item.pac then pacNote else "") ++ (if r.item.table then "; [assume effects:table]" else "") ++ if wide || wideNote (wordsOf r.item.d.lifted.u.code) != "" then "; [assume isa:wide]" else ""
  if r.rows.all (·.verdict == "hint") then rows := rows ++ (if r.ok && written then s!"{name}\t\tnone\tproved\tstrict\tevery run ends, and no access, division or shift by a register in these words can fail; a wrap of + - * is at most a hint, and not every one is listed{pn}\n"
    else s!"{name}\t\tnone\tunknown\t\tno certificate{pn}\n")
  for x in r.rows.map fun x => if written || !sure x then x else { x with verdict := "unknown", detail := unwritten r.item } do rows := rows ++ s!"{name}\t{x.addr}\t{x.kind}\t{x.verdict}\t{if written then x.thm else ""}\t{x.detail}{pn}\n"
  return rows

def leanOf (done : List (String × Item)) (i : Item) (r : Result) (proved written : Bool) : String :=
  let cs := i.callees.filterMap fun c => (done.lookup c).map fun d => { d.d with name := leanName c }
  let f := leanName i.d.name
  (if proved then emitFn cs f i.d.lifted else if i.callees.isEmpty then unitSrc cs f i.d.lifted else "") ++ (if written then chunk r done proved else "")

def header : String := "import A64Safe\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run\n\n"

def titles : String := "function\taddress\tkind\tverdict\ttheorem\tdetail\n"

end A64Safe.Main

open A64Safe A64Safe.Main in
def main (argv : List String) : IO UInt32 := do
  let (index, argv) := match argv with
    | "--index" :: f :: rest => (some f, rest)
    | _ => (none, argv)
  let (req, rowsFile, leanFile, tries) ← match argv with
    | [a, b, c, e] => pure (a, b, c, e.toNat?.getD 3000)
    | _ => IO.eprintln "usage: a64safe [--index FILE] REQUEST ROWS LEAN TRIES"; return 2
  let rowsTo ← IO.FS.Handle.mk rowsFile .write
  let leanTo ← IO.FS.Handle.mk leanFile .write
  let indexTo ← index.mapM fun f => IO.FS.Handle.mk f .write
  let tell (l : String) : IO Unit := indexTo.forM fun h => do h.putStr (l ++ "\n"); h.flush
  rowsTo.putStr titles
  leanTo.putStr header
  let mut at_ := header.utf8ByteSize
  let mut done : List (String × Item) := []
  let mut good : List String := []
  let mut known : List (String × Seen × List String) := []
  for l in (← IO.FS.lines req) do
    match (l.splitOn " ").filter (· ≠ "") with
    | "known" :: name :: flags :: more => known := (name, Seen.of flags, more) :: known
    | "fn" :: rest =>
      let name := rest.headD "?"
      let old := known.lookup name
      if old.isNone then tell s!"start\t{name}"
      let (got, t0) ← timed fun _ => read done rest
      match got, old with
      | .error _, some _ => pure ()
      | .ok i, some (x, more) =>
        done := (name, { i with never := x.never, quiet := x.quiet, far := farRead (codeAt done i) more }) :: done
        if x.good then good := name :: good
      | .error e, none =>
        rowsTo.putStr (refusedRows name e rest)
        rowsTo.flush
        tell s!"done\t{name}\tr\t{at_}\t0\t{t0}\t0"
      | .ok i, none =>
        let (r, t1) ← timed fun _ => study done i tries
        let proved := provable i && i.callees.all good.contains
        let r := if proved || !r.item.never then r else { r with item := { r.item with never := r.item.never && i.callees.isEmpty } }
        let now : Item := { r.item with never := r.item.never && proved }
        done := (name, now) :: done
        if proved then good := name :: good
        let written := proved || i.callees.isEmpty
        let text := leanOf done i r proved written
        rowsTo.putStr (rowsOf name r written (wideOf done (done.length + 1) r.item))
        rowsTo.flush
        leanTo.putStr text
        leanTo.flush
        tell s!"done\t{name}\t{(Seen.mk now.never now.quiet proved).text}\t{at_}\t{text.utf8ByteSize}\t{t0}\t{t1}{String.join ((farWords now.far).map ("\t" ++ ·))}"
        at_ := at_ + text.utf8ByteSize
    | _ => pure ()
  return 0
