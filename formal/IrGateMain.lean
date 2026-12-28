import IrGate
import IrGate.Fast
open Ir Ir.Gate Ir.Face

structure Asked where
  name : String := ""
  part : Nat × Nat := (0, 1)
  quiet : Bool := false
  only : String := ""
  args : List String := []

def ask : List String → Except String Asked
  | "--name" :: n :: l => (ask l).map fun a => { a with name := n }
  | "--only" :: n :: l => (ask l).map fun a => { a with only := n }
  | "--quiet" :: l => (ask l).map fun a => { a with quiet := true }
  | "--part" :: k :: n :: l => match k.toNat?, n.toNat? with
    | some k, some n => if k < n then (ask l).map fun a => { a with part := (k, n) } else .error "--part wants K below N"
    | _, _ => .error "--part wants two numbers"
  | a :: l => if a.startsWith "--" then .error s!"unknown flag {a}" else (ask l).map fun r => { r with args := a :: r.args }
  | [] => .ok {}

def texts (files : List String) : IO (List ByteArray) := files.mapM fun (f : String) => IO.FS.readBinFile f

def oneLine (s : String) : String := (s.replace "\n" " ").replace "\t" " "

def fitsUnrefused (ss : List Stage) (reads : Array Module) (refused : List Refusal) (r : Refusal) : Bool :=
  match ss[r.stage]?, reads[r.stage]?, reads[r.stage + 1]? with
  | some s, some A, some B => refused.any (·.stage < r.stage) && (s.check A B r.fn).toOption.isSome
  | _, _, _ => false

structure Later where
  stage : Nat
  fn : FnId
  look : Pair.Look
  ms : Nat

def Later.bad (l : Later) : Bool := !l.look.good

abbrev Known := Std.TreeMap Nat (List Later)

def Known.of (l : List Later) : Known := l.foldl (fun m x => m.insert x.fn (x :: m.getD x.fn [])) ∅

def Known.at_ (m : Known) (k : Nat) (f : FnId) : Option Later := (m.getD f []).find? (·.stage == k)

def beyond (ss : List Stage) (reads : List Module) (known : Nat → FnId → Option Later) (rs : List Refusal) : IO (List Later) := do
  let steps := (ss.zip (reads.zip (reads.drop 1))).zipIdx
  let ts ← rs.mapM fun r => IO.asTask ((steps.drop (r.stage + 1)).mapM fun ((s, A, B), k) => do
    if let some l := known k r.fn then return { l with ms := 0 }
    let g ← glance s.check A B r.fn
    return (⟨k, r.fn, g.look, g.ms⟩ : Later))
  return (← ts.mapM fun t => IO.ofExcept t.get).flatten

def slowestOf (l : List Nat) : Nat := l.foldl max 0

def named (A B : Module) (f : FnId) : String := if (B.fn? f).isSome then fnFace B f else fnFace A f

def levels (ss : List Stage) (Ms : List Module) : Option String :=
  (ss.zip (Ms.zip (Ms.drop 1))).findSome? fun (s, A, B) =>
    let want := if s.name == "elide" then (some Level.lowered, Level.checked) else (if s.name == "calls1" then some .checked else none, .opt)
    if want.1.all (· == A.level) && want.2 == B.level then none
    else some s!"the step {s.name} has a text of another level before or after it"

def leansIn (r : Stage) (sober : Bool) (A B : Module) (m : Marks) : List Leaning :=
  let on := ((slices 64 (List.range B.fns.size)).map fun part => Task.spawn fun _ => part.filterMap fun f =>
    if (B.fn? f).isNone then none else some (f, if m.getD f 0 == 4 then (r.given A B f).map (·.name) else [])).flatMap Task.get
  let some_ := on.any (!·.2.isEmpty)
  if sober && !some_ then [] else
  ((slices 64 on).map fun part => Task.spawn fun _ => part.filterMap fun (f, names) =>
    let l : Leaning := ⟨f, names, if sober then !Elide.begins A f else r.inner A B f⟩
    if !l.on.isEmpty || l.own then some l else none).flatMap Task.get

def tooSlow : Nat := 10000

def hopLeans (t : Opt.Hop) (A B : Module) : List String :=
  (((slices 64 (List.range B.fns.size)).map fun part => Task.spawn fun _ => part.flatMap fun f =>
    if (B.fn? f).isNone then [] else (t.given A B f).map (·.name)).flatMap Task.get).eraseDups

def tellSlow (name step : String) (M : Module) (f : FnId) (ms : Nat) : IO Unit :=
  if ms ≥ tooSlow then IO.println s!"slow\t{name}\t{fnFace M f}\t{step}\t{ms} ms" else return

def inRooms (name : String) (ss : List Step) (I : Module) (Ms : List Module) (ht : ∀ M ∈ Ms, M.tab = I.tab) (on : List Nat) (told : Known) (known : Known) (more : Nat) (rest : List String) : IO Unit := do
  let t0 ← IO.monoMsNow
  match ← summit wellCheck (ss.map (·.rung)) I Ms ht with
  | .error w => IO.println s!"stopped\t{name} with a spare region\t{kindOf w}\t{oneLine (saying nothing w)}"
  | .ok x =>
    let roomy := fun (k : Nat) => (ss[k]?.map Step.roomy).getD false
    if !x.on.any roomy then return
    let step := fun (k : Nat) => ((ss[k]?).map (·.rung.plain.name)).getD "?"
    let readAt := (I :: Ms).toArray
    let kept := (x.report.texts 0 I Ms).toArray
    let names := (x.on.flatMap fun k => match ss[k]?, kept[k]?, kept[k + 1]? with
      | some s, some A, some B => hopLeans s.hop A B
      | _, _, _ => []) ++ rest |>.eraseDups
    let same := fun (k : Nat) (f : FnId) => if roomy k || on.contains k != x.on.contains k then none else known.at_ k f
    let later ← beyond (mixed x.on 0 (ss.map (·.rung.plain)) (ss.map (·.rung.wide))) (I :: Ms) same x.report.refused
    let row := fun (A B : Module) (f : FnId) (k : Nat) (w : Why) => do
      if roomy k || (told.at_ k f).isNone then
        IO.println s!"roomed\t{name}\t{named A B f}\t{step k}\t{kindOf w}\t{mark A B [f]}\t{oneLine (saying A w)}"
    for r in x.report.refused do row (kept[r.stage]?.getD nothing) (readAt[r.stage + 1]?.getD nothing) r.fn r.stage r.why
    for l in later do
      if let .refused w := l.look then row (readAt[l.stage]?.getD nothing) (readAt[l.stage + 1]?.getD nothing) l.fn l.stage w
    let slow := x.laps.zipIdx.flatMap (fun (l, k) => l.slow.map fun (ms, f) => (k, f, ms)) ++ later.map fun l => (l.stage, l.fn, l.ms)
    for (k, f, ms) in slow do tellSlow name s!"{step k} with a spare region" (readAt[k + 1]?.getD nothing) f ms
    let n := x.report.refused.length + (later.filter Later.bad).length + more
    let word := if n == 0 then "whole" else "in parts"
    IO.println s!"rooms\t{name}\t{word} under a spare region{String.join (names.map (", " ++ ·))}\t{n} refused"
    IO.println s!"time\t{name}\twith a spare region\t{(← IO.monoMsNow) - t0} ms\t{x.laps.foldl (fun n l => max n l.rounds) 0} rounds\t{slowestOf (slow.map (·.2.2))} ms for one function"

structure Judged where
  refused : Nat
  rounds : Nat
  under : List String
  rooms : Nat → List String → IO Unit

def judged (name : String) (steps : List Step) (stopped : Why → IO UInt32) (I : Module) (Ms : List Module) (same : ∀ M ∈ Ms, M.tab = I.tab) : IO (Except UInt32 Judged) := do
  let rs := steps.map (·.sole)
  let plain := rs.map (·.plain)
  let wide := rs.map (·.wide)
  match ← summit wellCheck rs I Ms same with
  | .error w => return .error (← stopped w)
  | .ok x =>
    let on := x.on
    let ss := mixed on 0 plain wide
    let step := fun (k : Nat) => ((plain[k]?).map (·.name)).getD "?"
    if let some w := levels plain (I :: Ms) then
      IO.println s!"stopped\t{name}\ttext\t{w}"
      return .error 2
    let reads := I :: Ms
    let readAt := reads.toArray
    let refused := x.report.refused
    let kept := (x.report.texts 0 I Ms).toArray
    let pair := fun (r : Refusal) => (kept[r.stage]?.getD nothing, readAt[r.stage + 1]?.getD nothing)
    let marks := refused.map fun r => Task.spawn fun _ =>
      let near := if step r.stage == "elide" then around (pair r).2 r.fn else []
      (mark (pair r).1 (pair r).2 (r.fn :: near), fitsUnrefused ss readAt refused r)
    let row := fun (A B : Module) (f : FnId) (k : Nat) (kind mark said : String) =>
      IO.println s!"refused\t{name}\t{named A B f}\t{step k}\t{kind}\t{mark}\t{oneLine said}"
    for (r, m) in refused.zip marks do
      let (A, B) := pair r
      let (kind, said) := if m.get.2 then ("callee", "it holds a copy of a function that was refused in a step before") else
        (kindOf r.why, match r.why with
          | .callee g => s!"it calls {if (A.head? g).isSome then pathOf A g else pathOf B g}, which the first text lacks"
          | w => saying A w)
      row A B r.fn r.stage kind m.get.1 said
    let t2 ← IO.monoMsNow
    let looks ← beyond ss reads (fun _ _ => none) refused
    let t3 ← IO.monoMsNow
    for l in looks do
      if let .refused w := l.look then
        let A := readAt[l.stage]?.getD nothing
        let B := readAt[l.stage + 1]?.getD nothing
        row A B l.fn l.stage (kindOf w) (mark A B [l.fn]) (saying A w)
    let later := (looks.filter Later.bad).length
    for ((s, l), k) in (plain.zip x.laps).zipIdx do
      let t := l.marks.tally
      let held := refused.filter fun r => r.stage ≤ k && ((pair r).1.fn? r.fn).isSome
      let here := looks.filter (·.stage == k)
      let at_ := fun (p : Pair.Look → Bool) => (here.filter fun l => p l.look).length
      let bad := (refused.filter (·.stage == k)).length + at_ (!·.good)
      IO.println s!"stage\t{name}\t{s.name}\t{t.same - held.length + at_ (· matches .same)} equal\t{t.fits + at_ (· matches .fits)} accepted\t{bad} refused"
      IO.println s!"time\t{name}\t{s.name}\t{l.ms} ms\t{l.rounds} rounds\t{slowestOf (l.slow.map (·.1) ++ here.map (·.ms))} ms for one function"
      for (ms, f) in l.slow ++ here.map (fun l => (l.ms, l.fn)) do tellSlow name s.name (readAt[k + 1]?.getD nothing) f ms
    if !refused.isEmpty then
      IO.println s!"time\t{name}\tafter a refusal\t{t3 - t2} ms\t{refused.length} functions\t{slowestOf (looks.map (·.ms))} ms for one function"
    IO.println s!"time\t{name}\twell-formed\t{x.well} ms\t{reads.length} texts"
    let leaning := on.flatMap fun k => match wide[k]?, kept[k]?, kept[k + 1]?, x.laps[k]? with
      | some r, some A, some B, some l => (leansIn r ((rs[k]?.map (·.owns.isSome)).getD false) A B l.marks).map (k, ·)
      | _, _, _, _ => []
    let under := fun (l : List (Nat × Leaning)) => ", ".intercalate (l.flatMap (·.2.on)).eraseDups
    for (k, l) in leaning do
      if !l.on.isEmpty then
        IO.println s!"under\t{name}\t{fnFace (kept[k + 1]?.getD nothing) l.fn}\t{step k}\t{under [(k, l)]}\t{if l.own then "its own entry is not promised" else "its own entry is promised"}"
    let begun := (List.range I.fns.size).filter (Elide.begins I)
    let named := fun (l : List String) => l.flatMap fun p => begun.filter (pathOf I · == p)
    let doors := if I.tab.target.startsWith "wasm32" then named ["runtime.start.entry_wasm"] ++ I.tab.main.toList
      else match named ["runtime.start.entry"] with
        | [] => begun
        | l => l
    for k in on do
      let l := leaning.filter (·.1 == k)
      let door := fun f => s!"{pathOf I f} is {if l.any fun l => l.2.fn == f && l.2.own then "not promised" else "promised"}"
      let all := (List.range (kept[k + 1]?.getD nothing).fns.size).filter fun f => ((kept[k + 1]?.getD nothing).fn? f).isSome
      IO.println s!"rests\t{name}\t{step k}\t{under l}\t{(l.filter fun l => !l.2.on.isEmpty).length} functions\t{(l.filter (·.2.own)).length} of {all.length} functions without a promise about their own entry\tfrom the loaded program {if doors.isEmpty then "no start is promised" else ", then ".intercalate (doors.map door)}"
    return .ok ⟨refused.length + later, x.laps.foldl (fun n l => max n l.rounds) 0, if on.isEmpty then [] else [under leaning], fun more rest => do
      if refused.any fun r => (steps[r.stage]?.map Step.roomy).getD false then
        let said := refused.map (fun r => (⟨r.stage, r.fn, .refused r.why, 0⟩ : Later)) ++ looks.filter Later.bad
        inRooms name steps I Ms same on (.of said) (.of looks) more rest⟩

def tellProgram (name : String) (v : Judged) (t0 : Nat) : IO UInt32 := do
  let word := if v.refused != 0 then "in parts" else if v.under.isEmpty then "whole" else s!"whole under {", ".intercalate v.under.eraseDups}"
  IO.println s!"program\t{name}\t{word}\t{v.refused} refused\t{v.rounds} rounds\t{(← IO.monoMsNow) - t0} ms"
  return if v.refused != 0 then 1 else if v.under.isEmpty then 0 else 4

theorem tab_of {I : Module} {Ms : List Module} (h : ∀ M ∈ Ms, M.tab = I.tab) {k : Nat} {A : Module} (hA : (I :: Ms)[k]? = some A) : A.tab = I.tab := by
  rcases List.mem_cons.mp (List.mem_of_getElem? hA) with e | e
  · rw [e]
  · exact h A e

def offWord (name : String) (steps : List Step) (stopped : Why → IO UInt32) (I : Module) (Ms : List Module) (same : ∀ M ∈ Ms, M.tab = I.tab) :
    IO (Option (Except UInt32 Judged)) := do
  let some k := (List.range steps.length).find? fun k => (steps[k]?.map (·.sole.plain.name)) == some "site" | return none
  let some s := steps[k]? | return none
  match (I :: Ms)[k]?, h : (I :: Ms)[k + 1]? with
  | some A, some B =>
    let t0 ← IO.monoMsNow
    let all := (List.range B.fns.size).filter fun f => (B.fn? f).isSome
    let moved := all.filter fun f => A.body? f != B.body? f
    if moved.all fun f => (s.sole.plain.check A B f).toOption.isSome then return none
    match Opt.Word.worded A B with
    | .error w =>
      IO.println s!"word\t{name}\tsite\trefused\t{oneLine w}"
      return none
    | .ok ⟨P, C, kept⟩ =>
      let C := { C with tab := B.tab }
      if !P.check A C then
        let off := (List.range (max A.fns.size C.fns.size)).filter fun q => !P.fnOk A C q
        IO.println s!"word\t{name}\tsite\trefused\tthe plan does not hold{if off.isEmpty then "" else ": "}{", ".intercalate ((off.take 8).map (fnFace C))}"
        return none
      let t1 ← IO.monoMsNow
      let front ← judged name (steps.take k) stopped I (Ms.take k) fun M hM => same M (List.mem_of_mem_take hM)
      let .ok front := front | return some front
      let through := moved.filter fun f => !kept.contains f
      IO.println s!"stage\t{name}\tsite\t{all.length - moved.length} equal\t{through.length} accepted\t{kept.length} refused"
      IO.println s!"time\t{name}\tsite\t{t1 - t0} ms\t1 rounds\t0 ms for one function"
      let last := steps.length == k + 1
      for f in kept do
        if last then IO.println s!"refused\t{name}\t{named A B f}\tsite\tsearch\t{mark A B [f]}\tthe word of the call-site store is read where it may differ"
        else IO.println s!"word\t{name}\tsite\tkept\t{fnFace B f}"
      let lost := if last then kept.length else 0
      for f in through do IO.println s!"under\t{name}\t{fnFace B f}\tsite\tWord\tits own entry is promised"
      IO.println s!"rests\t{name}\tsite\tWord\t{through.length} functions\t0 of {all.length} functions without a promise about their own entry\tfrom every start where the word of the call-site store stays apart"
      let hB := tab_of same h
      let back ← judged name (steps.drop (k + 1)) stopped C (Ms.drop (k + 1)) fun M hM => (same M (List.mem_of_mem_drop hM)).trans hB.symm
      let .ok back := back | return some back
      return some (.ok ⟨front.refused + back.refused + lost, max front.rounds back.rounds, front.under ++ "Word" :: back.under, fun _ _ => front.rooms (back.refused + lost) ("Word" :: back.under)⟩)
  | _, _ => return none

def report (a : Asked) (steps : List Step) (files : List String) : IO UInt32 := do
  let name := if a.name == "" then files.headD "" else a.name
  let plain := steps.map (·.sole.plain)
  if files.length != plain.length + 1 then
    IO.eprintln s!"irproof: {plain.length + 1} texts are needed, {files.length} are given"
    return 2
  let ts ← texts files
  let t0 ← IO.monoMsNow
  let stopped := fun (w : Why) => do
    IO.println s!"stopped\t{name}\t{kindOf w}\t{oneLine (saying nothing w)}"
    return (2 : UInt32)
  let ⟨read, hread⟩ ← IO.lazyPure fun _ => (⟨Read.texts ts, rfl⟩ : { r : Except Why (List Module) // r = Read.texts ts })
  match read, hread with
  | .error w, _ =>
    if kindOf w == "unsupported" then
      IO.println s!"refused\t{name}\tall of {(name.splitOn " ").headD ""}\treader\tunsupported\tnone\t{oneLine (saying nothing w)}"
      return 3
    stopped w
  | .ok [], _ => stopped (.text 1 "no text")
  | .ok (I :: Ms), hread =>
  let t1 ← IO.monoMsNow
  IO.println s!"time\t{name}\treader\t{t1 - t0} ms\t{files.length} texts"
  have same : ∀ M ∈ Ms, M.tab = I.tab := fun M hM => (Read.texts_same hread.symm (by simp [hM]) (by simp)).1
  let parts ← match ← offWord name steps stopped I Ms same with
    | some parts => pure parts
    | none => judged name steps stopped I Ms same
  match parts with
  | .error c => return c
  | .ok v =>
    let c ← tellProgram name v t0
    v.rooms 0 []
    return c

def wellCases (s : String) : List (String × ByteArray) :=
  ((("\n" ++ s).splitOn "\n== ").drop 1).map fun c => match c.splitOn "\n" with
    | name :: ls => (name, ("\n".intercalate ls ++ if ls.getLast? == some "" then "" else "\n").toUTF8)
    | [] => ("", .empty)

def wellIn (file : String) : IO (Nat × Nat) := do
  let mut refused := 0
  let mut bad := 0
  for (name, text) in wellCases (← IO.FS.readFile file) do
    let r := match Read.texts [text] with
      | .ok [M] => wellCheck M
      | .ok _ => .error (.text 1 "no text")
      | .error w => .error w
    match r, name.startsWith "right " with
    | .ok _, true => IO.println s!"  well-formed {name}: accepted"
    | .error w, false =>
      refused := refused + 1
      IO.println s!"  well-formed {name}: refused, {oneLine (saying nothing w)}"
    | .ok _, false =>
      bad := bad + 1
      IO.println s!"FAULT: well-formed {name}: accepted"
    | .error w, true =>
      bad := bad + 1
      IO.println s!"FAULT: well-formed {name}: refused, {oneLine (saying nothing w)}"
  return (refused, bad)

def cases : List (String × Stage) := [("elide", Elide.stage), ("calls", Calls.stage), ("arms", Arms.spare), ("base", Base.stage)] ++
  [("load", "load"), ("slot", "slot"), ("parts", "mem"), ("scalar", "scalar"), ("loops", "loops"), ("late", "late")].filterMap fun (d, n) => (Gate.steps.find? (·.rung.plain.name == n)).map fun s => (d, s.rung.wide)

def plantedIn (dir : String) : IO UInt32 := do
  let open_ := (← IO.FS.readFile s!"{dir}/open.txt").splitOn "\n" |>.filter (· != "")
  let mut bad := 0
  let mut n := 0
  let mut w := 0
  let mut h := 0
  let mut opens := 0
  let mut waits := 0
  for (name, s) in cases do
    let old := ["elide", "calls", "arms", "base"].contains name
    for (d, on, change) in [(s!"{dir}/{name}", "", id), (s!"{dir}/{name}", "on wasm32: ", onWasm)] ++ if old then [(s!"{dir}/wasm/{name}", "wasm32: ", id)] else [] do
      let v := planted { s with name } ((← texts [d ++ "/in.ir", d ++ "/out.ir"]).map change) (← IO.FS.readFile (d ++ "/list.txt")) open_
      for l in v.lines do IO.println s!"  {on}{l}"
      for l in v.opens do IO.println s!"open: {on}{l}"
      for l in v.faults do IO.println s!"FAULT: {on}{l}"
      if on == "" && !v.waits.isEmpty then IO.println s!"waiting: {name}: {v.waits.length} faults and their twins differ or agree as they should when they run, and no checker judges this step yet"
      if on == "" then waits := waits + v.waits.length
      let k := (v.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
      if on == "" then n := n + k else w := w + k
      opens := opens + v.opens.length
      bad := bad + v.faults.length
  let mut g := 0
  for (name, s) in cases.filter fun c => ["elide", "calls", "arms", "base", "load"].contains c.1 do
    let d := s!"{dir}/gpu/{name}"
    let v := planted { s with name } (← texts [d ++ "/in.ir", d ++ "/out.ir"]) (← IO.FS.readFile (d ++ "/list.txt")) open_
    for l in v.lines do IO.println s!"  gpu-sm86: {l}"
    for l in v.opens do IO.println s!"open: gpu-sm86: {l}"
    for l in v.faults do IO.println s!"FAULT: gpu-sm86: {l}"
    let k := (v.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
    if k == 0 then
      IO.println s!"FAULT: gpu-sm86: no planted fault of {name} was refused"
      bad := bad + 1
    g := g + k
    opens := opens + v.opens.length
    bad := bad + v.faults.length
  let vh := planted Arms.spare (← texts [s!"{dir}/hal/in.ir", s!"{dir}/hal/out.ir"]) (← IO.FS.readFile s!"{dir}/hal/list.txt") open_
  for l in vh.lines do IO.println s!"  aarch64-none: {l}"
  for l in vh.opens do IO.println s!"open: aarch64-none: {l}"
  for l in vh.faults do IO.println s!"FAULT: aarch64-none: {l}"
  h := (vh.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
  opens := opens + vh.opens.length
  bad := bad + vh.faults.length
  for l in open_ do
    unless cases.any fun c => l.startsWith (c.1 ++ " ") do
      IO.println s!"FAULT: open.txt names no stage: {l}"
      bad := bad + 1
  let (ill, worse) ← wellIn s!"{dir}/wf.txt"
  bad := bad + worse
  if n == 0 || w <= n || g == 0 || h == 0 || ill == 0 then IO.println "FAULT: no planted fault was refused"
  IO.println s!"{n} planted faults refused, {w} on wasm32, {g} on gpu-sm86, {h} on aarch64-none, {ill} ill-formed texts refused, {opens} twins without a fault still refused, {waits} planted faults of steps without a checker, {bad} faults of the gate"
  return if bad == 0 && n > 0 && w > n && g > 0 && h > 0 && ill > 0 then 0 else 1

def plantedOne (stageName dir : String) : IO UInt32 := do
  let some (_, s) := cases.find? (·.1 == stageName) | do IO.eprintln s!"irproof: no stage {stageName}"; return 2
  let v := planted s (← texts [dir ++ "/in.ir", dir ++ "/out.ir"]) (← IO.FS.readFile (dir ++ "/list.txt")) []
  for l in v.lines do IO.println s!"  {l}"
  for l in v.opens do IO.println s!"open: {l}"
  for l in v.faults do IO.println s!"FAULT: {l}"
  let k := (v.lines.filter fun l => (l.splitOn ": refused, ").length > 1).length
  IO.println s!"{k} planted faults refused, {v.opens.length} twins without a fault still refused, {v.faults.length} faults of the gate"
  return if v.faults.isEmpty && k > 0 then 0 else 1

def present : List Step := Gate.steps.filter (·.rung.ready)

def spoil (a : Asked) (step : Nat) (name : String) (files : List String) : IO UInt32 := do
  let some s := ((cases.find? (·.1 == name)).map (·.2)) <|> ((present.find? (·.rung.plain.name == name)).map (·.rung.wide)) |
    do IO.eprintln s!"irproof: no stage {name}"; return 2
  match Read.texts (← texts files) with
  | .ok [A, B] =>
    let mut r : Spoiled := {}
    let mut fns := 0
    for f in [0:B.fns.size] do
      if f % a.part.2 != a.part.1 || !(pathOf B f).startsWith a.only || (A.fn? f).isNone || A.head? f != B.head? f then continue
      if A.body? f != B.body? f && (s.check A B f).toOption.isNone then continue
      fns := fns + 1
      r := spoilOne s A B step f r
    unless a.quiet do for l in r.lines do IO.println l
    IO.println s!"{fns} functions, {total r.planted} faults {r.planted}, {r.unwell} no longer a well-formed text, {total r.through} accepted {r.through}, {r.bad} of them differ when they run"
    return if r.bad == 0 && total r.planted > 0 then 0 else 1
  | .ok _ => IO.eprintln "irproof: two texts are needed"; return 2
  | .error w => IO.println s!"stopped\t{a.name}\t{kindOf w}"; return 2

def counts (a : Asked) (files : List String) : IO UInt32 := do
  match Read.texts (← texts files) with
  | .error w => IO.println s!"stopped\t{a.name}\t{kindOf w}"; return 2
  | .ok [] => IO.eprintln "irproof: no text"; return 2
  | .ok Ms =>
    for (M, f) in Ms.zip files do
      let c := countOf (fun p => p.startsWith a.only) M
      IO.println s!"count\t{a.name}\t{(f.splitOn "/").getLastD f}\t{c.text}"
    return 0

def textOf : String → String
  | "elide" => "ir" | "calls1" => "inline1" | "calls" => "inline" | "arms" => "clean" | "base" => "opt" | "late" => "proved" | "swept" => "late" | n => n

def tellSteps : IO UInt32 := do
  for s in present do IO.println s!"{s.rung.plain.name}:{textOf s.rung.plain.name}"
  return 0

def chosen (s : String) : Option (List Step) :=
  if s == "apart" then some [.plain { plain := Apart.never, wide := Apart.stage }]
  else if s == "all" then some present
  else if s == "opt" then some (present.filter (·.rung.plain.name != "elide"))
  else (s.splitOn ",").mapM fun n => Gate.steps.find? (·.rung.plain.name == n)

def usage : String :=
  "irproof steps
irproof all [--name ROOT] LIR TEXT..
irproof opt [--name ROOT] IR TEXT..
irproof STEP[,STEP..] [--name ROOT] TEXT TEXT..
irproof apart [--name ROOT] TEXT TEXT
irproof planted DIR
irproof planted-one STAGE DIR
irproof spoil [--quiet] [--part K N] [--only PREFIX] STEP STAGE IN OUT
irproof counts [--name ROOT] [--only PREFIX] TEXT.."

def main (args : List String) : IO UInt32 := do
  match ask args with
  | .error m => IO.eprintln s!"irproof: {m}"; return 2
  | .ok a => match a.args with
    | ["steps"] => tellSteps
    | ["planted", dir] => plantedIn dir
    | ["planted-one", stageName, dir] => plantedOne stageName dir
    | "spoil" :: step :: s :: files => match step.toNat? with
      | some n => spoil a (max 1 n) s files
      | none => IO.eprintln usage; return 2
    | "counts" :: files => counts a files
    | word :: files => match chosen word with
      | some rs => report a rs files
      | none => IO.eprintln usage; return 2
    | [] => IO.eprintln usage; return 2
