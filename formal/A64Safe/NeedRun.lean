import A64Safe.NeedPrint
import A64Safe.OutRow

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print A64Safe.OutRow

structure Guess1 where
  f : Found
  w : Work
  wide : Work
  weak : List Nat
  bads : Array Smp := #[]
  deriving Inhabited

def Guess1.cost (g : Guess1) : Nat := g.weak.length * 100 + (g.f.tight.filter (!·)).length

def isGap : Cd → Bool
  | .mod (.gap _ _) _ _ => true
  | _ => false

def condSets (s : Shape) (f : Found) : List (List Cd) := Id.run do
  let gaps : List Cd := s.pairs.filterMap fun (i, j) => let k := (s.argOf j).size; if k > 1 then some (.mod (.gap i j) k 0) else none
  let mut out : List (List Cd) := if gaps.isEmpty then [] else [gaps]
  let num (t : Tm) (bits : Nat) : List (List Cd) :=
    [[.rel .le (.lit 1) t], [.rel .le t (.lit (2 ^ bits - 2))], [.rel .le t (.lit (2 ^ (bits - 1) - 1))], [.rel .le (.lit 1) t, .rel .le t (.lit (2 ^ (bits - 1) - 1))],
     [.rel .le t (.lit (2 ^ (bits - 1) - 2))]]
  for (a, i) in s.args.zipIdx do
    if a.size == 0 && !a.fl && f.parts.any (·.uses fun t => t == .arg i || t == .sarg i) then
      out := out ++ (num (.arg i) a.wd.bits).map (gaps ++ ·)
  for (p, off, mw) in s.nums do
    if f.parts.any (·.uses (· == .cell p off mw)) then out := out ++ ((num (.cell p off mw) (8 * mw.bytes)).take 3).map (gaps ++ ·)
  return out

def retOf (f : Found) (lk : Look) (cond : List Cd) (rw : Width) : Ret := Id.run do
  let s := f.s
  let rows := lk.rows.filter fun r => r.done && !r.off && cond.all (condHolds s r.m)
  if rows.size < 30 then return .any
  let all := Array.range rows.size
  let (fs, gs) := feats s rows
  let more := widen fs
  let fit (idx : Array Nat) (y : Array Nat) : Option (Tm × Bool) :=
    match exact fs more #[] y false 0 idx #[] with
    | some t => some (t, true)
    | none =>
      let t := coverOf fs more [1, 2, 4, 8, 16] idx y #[]
      if (match t with | .lit n => decide (n > 65536) | _ => false) then none else some (t, false)
  for k in [0:s.parts.size] do
    let at_ (i : Nat) : BitVec 64 := rows[i]!.ret - s.baseOf rows[i]!.m k
    let live := all.filter fun i => rows[i]!.ret.toNat != 0 || (s.baseOf rows[i]!.m k).toNat == 0
    if rw == .x && live.size ≥ 10 && live.all (fun i => (at_ i).toNat < 2 ^ 26) && live.any (fun i => (s.baseOf rows[i]!.m k).toNat != 0) then
      let y := (Array.range rows.size).map fun i => (at_ i).toNat
      match fit live y with
      | some (t, true) => return .into k t t (live.size < rows.size)
      | some (t, false) => return .into k (.lit 0) t (live.size < rows.size)
      | none => return .any
  let half := 2 ^ (rw.bits - 1)
  let y := rows.map fun r => r.ret.toNat
  let pos := all.filter fun i => y[i]! < half
  if pos.size < 20 then return .any
  match fit pos y with
  | some (t, same) =>
    if pos.size == rows.size then return .num (if same then t else .lit 0) t
    else return .signed rw t
  | none => return .any

def study1 (r : Req) (l : OLifted) (f : Found) (cond : List Cd) (ret : Ret) (deep : Bool := false) : R Guess1 := do
  let s := trim f
  let (s, cond) := (cond.foldl (fun (s : Shape) c =>
    let add (s : Shape) (t : Tm) : Shape := match t with
      | .cell p off mw => if s.nums.contains (p, off, mw) then s else { s with nums := s.nums.push (p, off, mw) }
      | _ => s
    match c with
    | .rel _ x y => add (add s x) y
    | _ => s) s, cond)
  let s := (match ret with
    | .num a b | .into _ a b _ => [a, b]
    | .signed _ b => [b]
    | .any => []).foldl (fun s t => addUses f.s s t) s
  let lk ← look s l 300 1500 false
  let holds := (s.kids.map fun (_, p, _) => p) ++ (s.nums.toList.map (·.1)) ++ s.zeros.toList.map (·.1)
  let writers := (f.parts.zipIdx.filter fun (p, _) => p.wr != .lit 0).map (·.2)
  let base : Plan := { s := s, parts := f.parts, l := l, cond := cond, ret := ret }
  let (w, wide, weak, bads) ← studyN base lk deep
  let later := l.blocks.zipIdx.any fun (b, h) => b.moves.any (fun m => match m with | .store .. => true | _ => false) &&
    ((jumpEs b.body).any (fun j => !w.alive[j.1]!.isEmpty) || lk.hits.any fun e => e.1 == h)
  let apart := if later then writers.flatMap fun i => (holds.eraseDups.filter (· != i)).map fun j => (i, j) else []
  let set (w : Work) : Work := { w with p := { w.p with apart := apart } }
  return ⟨f, set w, set wide, weak, bads⟩

def narrow (s : Shape) (lk : Look) (cond : List Cd) : Look :=
  { lk with rows := lk.rows.filter fun r => cond.all (condHolds s r.m) }

structure Tried where
  g : Guess1
  bare : Option Guess1 := none
  lk : Look
  deriving Inhabited

def seek (r : Req) (l : OLifted) : R (Except String Tried) := do
  let (s, lk) ← dig (start r.args r.globs) l
  let some f := fitParts s lk |
    let gone := (lk.rows.filter (·.done)).size
    return .error (if !lk.wild.isEmpty then s!"an address that no parameter leads to at +0x{hexNat (4 * (lk.wild[0]!).1)}"
      else if lk.stuck > 0 then "a step that the search cannot run" else s!"only {gone} of {lk.rows.size} runs end")
  let ret0 := retOf f lk [] l.o.u.sig.ret
  let mut best ← study1 r l f [] ret0
  let mut cond : List Cd := []
  if !best.weak.isEmpty && best.weak != [retFar] && !f.tight.all id then
    if let some f' := fitParts s lk true then
      if f'.parts != f.parts then
        let g ← study1 r l f' [] ret0
        if g.weak.isEmpty || g.weak == [retFar] then best := g
  if !best.weak.isEmpty && best.weak != [retFar] then
    let g ← study1 r l best.f [] ret0 true
    if g.cost < best.cost || g.weak == [retFar] then best := g
  let first := best
  let mut turns := 4
  let calm (g : Guess1) : Bool := g.weak.isEmpty || g.weak == [retFar]
  if best.cost > 0 && best.weak != [retFar] then
    for c in condSets s f do
      if best.cost > 0 && turns > 0 && (calm first || c.all isGap || !first.bads.any fun m => c.all (condHolds first.w.p.s m)) then
        match fitParts s (narrow s lk c) with
        | some f' =>
          if f'.tight.all id || !calm first then
            turns := turns - 1
            let g ← study1 r l f' c (retOf f' lk c l.o.u.sig.ret)
            if g.cost < best.cost then
              best := g
              cond := c
        | none => pure ()
  let bare ← if best.w.p.ret == .any then pure none else do
    pure (some (← study1 r l best.f cond .any))
  if best.weak == [retFar] then return .ok ⟨bare.getD best, none, lk⟩
  return .ok ⟨best, bare, lk⟩

def bytesAt (w : Work) (m : Smp) (k n : Nat) : List Nat := Id.run do
  let q := (w.p.s.fill m).2
  let b := (baseOf (w.p.cx w.gs m) (w.p.s.pid k)).1 + BitVec.ofNat 64 (w.p.s.tm m (w.p.parts.toArray[k]!).off)
  return (List.range n).map fun i => (q.byte (UInt64.ofNat (b + BitVec.ofNat 64 i).toNat)).toNat

def outsAt (l : OLifted) (as : List Val) (M : Mem) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | f + 1, k => match outer l.o.u.sig.ret noCalls l.blocks k 0 as noMem M [] with
    | .error (.outside pc) => some (k, pc)
    | .error .fuel => outsAt l as M f (2 * k)
    | _ => none

def tightOf (w : Work) (rows : Array Row) (k : Nat) : Option (String × Nat) := Id.run do
  let p := w.p
  let pt := p.parts.toArray[k]!
  let sorted := rows.filter (fun r => r.done && !r.off && p.cond.all (condHolds p.s r.m) && (r.reach[k]!).any && (p.s.args.length < 1 || true)) |>.toList
  let size (r : Row) : Nat := p.parts.foldl (fun n q => n + Nat.max (p.s.tm r.m q.rd) (p.s.tm r.m q.wr)) 0
  for r in (sorted.filter fun r => size r ≤ 160 && Nat.max (p.s.tm r.m pt.rd) (p.s.tm r.m pt.wr) > 0).take 40 do
    let m := r.m
    let lens := p.parts.zipIdx.map fun (q, j) => let n := Nat.max (p.s.tm m q.rd) (p.s.tm m q.wr); if j == k then n - 1 else n
    let starts := p.parts.zipIdx.map fun (q, j) => (baseOf (p.cx w.gs m) (p.s.pid j)).1.toNat + p.s.tm m q.off
    let img := (starts.zip lens).zipIdx.map fun ((b, n), j) => (b, bytesAt w m j n)
    let as : List Val := (p.s.args.zipIdx.map fun (a, i) => valOf a.wd (m.vals[i]!)) ++ (List.range p.s.globs.length).map fun j => .x (BitVec.ofNat 64 (p.s.valAt m (.glob j)))
    if let some (n, pc) := outsAt p.l as (lent img) 10 1 then
      let vs := ls (fun v => match v with | Val.w v => s!".w {hexNat v.toNat}#32" | Val.x v => s!".x {hexNat v.toNat}#64") as
      let mt := ls (fun (b, l) => s!"({hexNat b}, {ls toString l})") img
      return some (s!"outer F.fn.u.sig.ret noCalls F.blocks {n} 0 {vs} noMem (A64Safe.Need.lent {mt}) [] = .error (.outside {pc})", pc)
  return none

def tightText (w : Work) (rows : Array Row) (f : String) : String × List (Nat × Bool) := Id.run do
  let mut facts : List String := []
  let mut seen : List (Nat × Bool) := []
  for (q, k) in w.p.parts.zipIdx do
    let glob := match q.base with | .glob _ => true | _ => false
    if !glob && !(isLit0 q.rd && isLit0 q.wr) then
      match tightOf w rows k with
      | some (t, _) => facts := facts ++ [t.replace "F." (f ++ ".")]; seen := seen ++ [(k, true)]
      | none => seen := seen ++ [(k, false)]
  if facts.isEmpty then return ("", seen)
  let goal := " ∧\n    ".intercalate facts
  let pf := match facts.length with | 1 => "by kernel_rfl" | _ => "⟨" ++ ", ".intercalate (facts.map fun _ => "by kernel_rfl") ++ "⟩"
  return (s!"theorem {f}.tight :\n    {goal} := {pf}\n\n#print axioms {f}.tight\n", seen)

def condText : Cd → String
  | .rel .eq x y => s!"{x.text} = {y.text}"
  | .rel .le x y => s!"{x.text} <= {y.text}"
  | .mod x k c => s!"{x.text} % {k} = {c}"
  | _ => "true"

def retText : Ret → String
  | .any => ""
  | .num a b => if a == b then s!"result = {a.text}" else s!"result in {a.text} .. {b.text}"
  | .signed _ b => s!"result < 0 or <= {b.text}"
  | .into p a b null => s!"result = {if null then "null or " else ""}p{p} + {if a == b then a.text else s!"({a.text} .. {b.text})"}"

def asksReal (l : List Part) : Bool :=
  l.any fun p => match p.base with | .glob _ => false | _ => !(isLit0 p.rd && isLit0 p.wr)

def globText (l : List Part) : List String :=
  l.zipIdx.filterMap fun (p, k) => match p.base with
    | .glob m => some s!"p{k}=g{m}: {p.rd.text} bytes of the object that may be read and written"
    | _ => none

def globNote (r : Req) : String :=
  let names := (r.names ++ r.fixedNames ++ (if r.words.isEmpty then [] else ["guard:fixed"]) ++ if r.globs.isEmpty then [] else ["globals"]).eraseDups
  if names.isEmpty then "" else s!"; [assume {" ".intercalate names}]"

def Work.text (w : Work) (f : Found) : String :=
  "; ".intercalate (([needText f] ++ globText w.p.parts ++ (if asksReal w.p.parts then ["a pointer is null only where it needs 0 bytes"] else []) ++ w.p.cond.map condText ++ (w.p.apart.map fun (q : Nat × Nat) => s!"p{q.1} written, apart from p{q.2}") ++ [retText w.p.ret]).filter (· != ""))

structure Agree where
  signs : List (Option Tm) := []
  why : List String := []
  deriving Inhabited

def agrees (w : Work) (rows : Array Row) (l : List Sign) : Agree := Id.run do
  let rows := rows.filter fun r => !r.off && r.done && w.p.cond.all (condHolds w.p.s r.m)
  let sg := signs w l
  let s := w.p.s
  let mut why : List String := if rows.isEmpty then ["no finished run"] else []
  for ((q, t), k) in (w.p.parts.zip sg).zipIdx do
    let glob := match q.base with | .glob _ => true | _ => false
    if !glob && !(isLit0 q.rd && isLit0 q.wr) then
      match t with
      | none => why := why ++ [s!"length of p{k}"]
      | some t =>
        if !(rows.all fun r => s.tm r.m q.back == 0 && s.tm r.m q.off + Nat.max (s.tm r.m q.rd) (s.tm r.m q.wr) ≤ s.tm r.m t) then
          why := why ++ [s!"length of p{k}: more than {t.text}"]
  let cs := w.p.cond.filter fun c => match c with | .mod (.gap _ _) _ _ => false | _ => true
  return ⟨sg, why ++ cs.map condText ++ (laps w l).map fun (i, j) => s!"p{i} apart from p{j}"⟩

structure Answer1 where
  verdict : String
  thm : String := ""
  roots : String := ""
  need : String := ""
  detail : String := ""
  rests : String := ""

def leanSays (secs : Nat) (file : String) (thms : List String) : IO (Told × String) := do
  let r ← IO.Process.output { cmd := "timeout", args := #[toString secs, "lean", file] }
  if r.exitCode == 124 then return (.late, r.stdout)
  if r.exitCode != 0 && (r.stdout ++ r.stderr).contains "unknown module prefix" then return (.no "Lean does not find the library of the proofs", r.stdout)
  if r.exitCode != 0 then return (.no "Lean refuses the proof that the search wrote", r.stdout)
  return (if thms.all (onlyAllowed r.stdout) then .yes else .no "the theorem is missing or rests on other axioms", r.stdout)

def tellAll (file : String) (secs : Nat) (thm : String) (src : String) (more : List (String × String)) : IO (Told × List String) := do
  IO.FS.writeFile file (header ++ src ++ String.join (more.map (·.2)))
  if secs == 0 then return (.late, [])
  let (a, log) ← leanSays secs file (thm :: more.map (·.1))
  if let .yes := a then return (a, more.map (·.1))
  if more.isEmpty || !onlyAllowed log thm then return (a, [])
  let good := more.filter fun (n, _) => onlyAllowed log n
  IO.FS.writeFile (file ++ ".refused") (header ++ src ++ String.join (more.map (·.2)))
  IO.FS.writeFile file (header ++ src ++ String.join (good.map (·.2)))
  let (b, _) ← leanSays secs file (thm :: good.map (·.1))
  if let .yes := b then return (b, good.map (·.1))
  return (b, [])

def bared (r : Req) : Req :=
  { r with
    strangers := r.callees ++ r.strangers, callees := []
    args := r.args.map fun a => if a.text then { a with text := false, cnt := .none } else a
    globs := r.globs.take (r.globs.length - r.ghosts.length), ghosts := [] }

def answer (out : String) (secs : Nat) (sigs : Signs) (r : Req) : IO Answer1 := do
  let r := bared r
  if !r.odd.isEmpty then return { verdict := "unknown", detail := s!"not lifted: {oddsText r.odd}" }
  match planO (askOf r []) with
  | .error e => return { verdict := "unknown", detail := s!"not lifted: {e.text}" }
  | .ok l =>
    if l.o.free then return { verdict := "unknown", detail := s!"calls other code: {", ".intercalate r.strangers}" }
    match ((seek r l).run 0x1234567).1 with
    | .error e => return { verdict := "unknown", detail := e }
    | .ok t =>
      let file := out ++ "/" ++ r.name ++ ".need.lean"
      let thm := r.name ++ ".need"
      let sign := (sigs.lookup r.name).getD []
      let calm := t.g.weak.isEmpty || t.g.weak == [retFar]
      let tries : List Work := [t.g.w] ++ (t.bare.map fun g => g.w).toList ++ [t.g.wide] ++ (t.bare.map fun g => g.wide).toList
      let mut told : Told := .no "no plan"
      if !calm then IO.FS.writeFile (out ++ "/" ++ r.name ++ ".weak") (toString t.g.weak ++ "\n" ++ (t.g.w.src r.name).1)
      let mut good : Option Work := none
      let mut seen : List (Nat × Bool) := []
      let mut has : List String := []
      let mut ag : Agree := agrees t.g.w t.lk.rows sign
      if calm then
        for w in tries do
          if good.isNone then
            let rows := (((look w.p.s l 260 400 true).run 0x77).1).rows
            let a := agrees w rows sign
            let (src, sig) := w.src r.name a.signs
            let (lt, sn) := tightText w rows r.name
            let more := (if lt == "" then [] else [(r.name ++ ".tight", lt)]) ++ (if a.why.isEmpty then [(r.name ++ ".rooted", sig)] else [])
            let (b, ok) ← tellAll file secs thm src more
            told := b
            if secs == 0 || (match b with | .yes => true | _ => false) then
              good := some w
              ag := a
              has := ok
              seen := sn.map fun (k, x) => (k, x && ok.contains (r.name ++ ".tight"))
      if good.isNone && calm then IO.FS.writeFile file (header ++ (t.g.w.src r.name).1)
      let text (w : Work) : String := w.text t.g.f
      match good with
      | none => return { verdict := "unknown", roots := if ag.why.isEmpty then "agrees" else "needs", need := text t.g.w,
                         detail := if calm then (match told with | .no e => e | .late => s!"no answer of Lean in {secs} seconds" | .yes => "") else "the relations of the search do not keep the accesses inside" }
      | some w =>
        let tight := seen.all (·.2)
        let far := seen.filterMap fun (k, b) => if b then none else some s!"p{k}"
        let rooted := has.contains (r.name ++ ".rooted")
        let why := if ag.why.isEmpty && !rooted then ["the proof of the comparison is missing"] else ag.why
        return { verdict := if secs == 0 then "open" else "proved", thm := if rooted then r.name ++ ".rooted" else thm, roots := if rooted then "agrees" else "needs", need := text w,
                 detail := (if tight then s!"one byte less is too little at the input of {r.name}.tight, not shown for other inputs" else s!"the need may be too large: {", ".intercalate far}") ++
                   (if why.isEmpty then "" else s!"; not in the signature: {", ".intercalate why}"), rests := cpuNote l ++ globNote r }

def Answer1.under (a : Answer1) (who : Who) : Answer1 :=
  match who.open_ with
  | none => a
  | some t => { a with roots := if a.roots == "agrees" then "called" else a.roots, detail := s!"{a.detail}; {t}" }

def rowOf (name : String) (who : Who) (a : Answer1) : String :=
  let a := a.under who
  "\t".intercalate [name, a.verdict, a.thm, a.roots, a.need, "", a.detail ++ a.rests]

def bareName (n : String) : String := ((if n.startsWith "old_" then (n.drop 4).toString else n).replace "." "_")

def safeRow (name : String) (who : Who) (a : Answer1) : String :=
  let a := a.under who
  let good := a.verdict == "proved" && a.roots == "agrees"
  "\t".intercalate [name, "", "need", if good then "proved" else "unknown", if good then a.thm else "",
    s!"needs: {a.need}; {a.detail}{a.rests}{if good then s!"; [assume need:{bareName name}]" else ""}"]

def runNeeds (argv : List String) (lines : List String) : IO UInt32 := do
  let out := argv.headD "."
  let num (key : String) (d : Nat) : Nat := (argv.findSome? fun a => if a.startsWith key then (a.drop key.length).toString.toNat? else none).getD d
  let secs := num "check=" 0
  let jobs := max 1 (num "jobs=" 4)
  let text ← match argv.find? (·.startsWith "sig=") with
    | some a => IO.FS.readFile (a.drop 4).toString
    | none => pure ""
  let sigs := signsOf text
  let whos := whosOf text
  let one (line : String) : IO (String × Answer1) := do
    match reqOf line with
    | none => return (line.takeWhile (· != ' ') |>.toString, { verdict := "unknown", detail := "the request cannot be read" })
    | some r => return (r.name, ← answer out secs sigs r)
  let work := lines.toArray
  let calls := (lines.filterMap reqOf).map fun r => (r.name, r.callees ++ r.strangers)
  let who (n : String) : Who :=
    ((whos.lookup n).getD .lost).join ((calls.filter fun (m, cs) => m != n && cs.any fun c => bareName c == bareName n).map fun q => bareName q.1)
  let next ← IO.mkRef 0
  let done ← IO.mkRef (Array.replicate work.size (none : Option (String × Answer1)))
  let go : IO Unit := do
    for _ in [0:work.size] do
      let k ← next.modifyGet fun n => (n, n + 1)
      if h : k < work.size then
        let t0 ← IO.monoMsNow
        let a ← try one work[k] catch e => pure ((work[k].splitOn " ").getD 1 "?", { verdict := "unknown", detail := s!"stopped: {e}" })
        done.modify (·.set! k (some a))
        let h ← IO.FS.Handle.mk (out ++ "/needs.part") .append
        h.putStrLn (rowOf a.1 (who a.1) a.2 ++ s!"\t{(← IO.monoMsNow) - t0}")
  IO.FS.writeFile (out ++ "/needs.part") ""
  let ts ← (List.range jobs).mapM fun _ => IO.asTask go .dedicated
  for t in ts do IO.ofExcept t.get
  let rows := ((← done.get).toList.filterMap id)
  IO.FS.writeFile (out ++ "/needs.tsv") (String.join (rows.map fun (n, a) => rowOf n (who n) a ++ "\n"))
  for (n, a) in rows do IO.println (safeRow n (who n) a)
  return 0

end A64Safe.Need
