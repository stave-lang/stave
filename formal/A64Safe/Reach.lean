import A64Safe.Border
import A64Safe.Final
import A64Safe.Hunt

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Reach

open A64 A64Run A64Safe

abbrev Place := String × Nat

def endCode : Nat := 2 ^ 42

def farBase : Nat := 2 ^ 41

structure Marks where
  run : List Val → List Place

structure Seeker where
  run : Nat → Hunt.Way → List Val → Hunt.Seen

structure Step where
  fn : String
  label : String
  pre : Ask
  cfg : Cfg
  asm : Asm

structure Far where
  listed : List Place := []
  marks : Marks := ⟨fun _ => []⟩
  seek : Place → Seeker := fun _ => ⟨fun _ _ _ => .lost⟩
  within : Ask → List Place → String → List Step × List Place := fun _ l _ => ([], l)
  supposed : Bool := false
  cross : List (Nat × Rng) := []

structure Code where
  name : String
  u : Fn
  ps : List Prog
  calls : Hunt.Asked
  cs : List (Option (List Width × Width))
  ds : List (String × Far)
  asm : Asm := {}

def farsOf (ds : List (String × Far)) : List Place := (ds.flatMap (·.2.listed)).eraseDups

def touchOf (ds : List (String × Far)) (far : List Place) : Hunt.Touch :=
  let arr := (ds.map (·.2)).toArray
  fun g as => match arr[g]? with
    | some d => if d.listed.isEmpty then [] else (d.marks.run as).filterMap fun p => (far.idxOf? p).map (farBase + ·)
    | none => []

def marksOf (c : Code) (listed : List Place) : Marks :=
  let far := farsOf c.ds
  let touch := touchOf c.ds far
  let ql := quests c.u c.ps c.asm
  let qs := ql.toArray
  let keep := Hunt.steers ql (c.u.heads.map fun h => h.params.length)
  .mk fun as =>
    let (e, l, _) := Hunt.run c.calls touch c.u.sig.ret 0 qs keep [] Hunt.calleeRounds 0 0 as #[] [] (0, [])
    let l := match e with
      | .stop y pc => code y pc :: l
      | .round => endCode :: l
      | _ => l
    (l.filterMap fun x => if farBase ≤ x && x < endCode then far[x - farBase]? else some (c.name, x)).filter listed.contains

def goalOf (ds : List (String × Far)) (p : Place) (c : Nat) : Hunt.Goal :=
  let gs := ds.zipIdx.filterMap fun ((_, d), g) => if d.listed.contains p then some g else none
  let to := (ds.map fun (_, d) => if d.listed.contains p then d.seek p else ⟨fun _ _ _ => .lost⟩).toArray
  ⟨c, gs, fun g seed l as => match to[g]? with
    | some f => f.run seed l as
    | none => .lost⟩

def goalsOf (ds : List (String × Far)) : List Hunt.Goal := (farsOf ds).zipIdx.map fun (p, k) => goalOf ds p (farBase + k)

def seekOf (c : Code) (p : Place) : Seeker :=
  let x := if p.1 == c.name then { code := p.2 } else goalOf c.ds p farBase
  let qs := Hunt.aims x (quests c.u c.ps c.asm)
  .mk fun seed l as => (Hunt.follow c.calls x seed qs 400 0 as #[] l []).1

def passed (c : Cfg) : Bool := !c.sk.any fun x => numOf x == Why.args.num

def outward (c : Code) (asm : Asm) (want : List Place) (label : String) : List Step × List Place :=
  let subs := c.ds.zipIdx.map fun ((n, d), g) =>
    let mine := want.filter d.listed.contains
    if mine.isEmpty then ([], []) else match asm.needs.lookup g with
      | some rs => d.within rs mine (label ++ n.map fun x => if x == '.' then '_' else x)
      | none => ([], mine)
  (subs.flatMap (·.1), (subs.flatMap (·.2)).eraseDups)

def withinOf (c : Code) (pre : Ask) (want : List Place) (label : String) : List Step × List Place :=
  let far := c.ds.zipIdx.filterMap fun ((_, d), g) => if d.listed.any want.contains then some g else none
  let f := Trim.found c.u c.ps (Border.use c.u c.ps (Find.find c.u c.ps c.cs pre far) c.asm.cross c.asm.near) pre
  if !certified c.u c.ps f.cfg f.asm pre then ([], want) else
  let own := want.filter fun p => p.1 == c.name && (if p.2 == endCode then !f.cfg.term else f.cfg.sk.contains p.2)
  let (steps, rest) := if passed f.cfg then outward c f.asm want (label ++ "__") else ([], want.filter fun p => p.1 != c.name)
  (⟨c.name, label, pre, f.cfg, f.asm⟩ :: steps, own ++ rest)

def farOf (c : Code) (listed : List Place) (supposed : Bool) : Far :=
  ⟨listed, marksOf c listed, seekOf c, withinOf c, supposed, c.asm.cross⟩

end A64Safe.Reach
