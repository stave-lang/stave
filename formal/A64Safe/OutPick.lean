import A64Safe.OutInv

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit

structure Study where
  l : OLifted
  args : List Arg
  seen : Array (Array (Cx × Array Val))
  atoms : Array (Array Atom)
  facts : Array (List Fact)
  near : List (Nat × Nat) := []
  deriving Inhabited

def valOf (w : Width) (n : Nat) : Val :=
  match w with
  | .w => .w (BitVec.ofNat 32 n)
  | .x => .x (BitVec.ofNat 64 n)

def widOf : Val → Width
  | .w _ => .w
  | .x _ => .x

def baseOf (c : Cx) (b : Nat) : BitVec 64 × Nat :=
  match c.bufs.find? (·.1 == b) with
  | some (_, p, n) => (p, n)
  | none => (0#64, 0)

def setAtom (c : Cx) (as : Array Val) (a : Atom) (v : Nat) : Array Val :=
  match a with
  | .par i => as.set! i (valOf (widOf as[i]!) v)
  | .off i b k => as.set! i (.x ((baseOf c b).1 + BitVec.ofNat 64 v - BitVec.ofNat 64 k))
  | .neg i => as.set! i (.x (0#64 - BitVec.ofNat 64 v))
  | .arg _ => as

def Atom.idx : Atom → Option Nat
  | .par i | .off i _ _ | .neg i => some i
  | .arg _ => none

def solve (c : Cx) (as : Array Val) (f : Fact) (not_ : List Nat) : R (Array Val) := do
  match f with
  | .eq l r =>
    if l.val c as == r.val c as then return as
    let opts := (l.ts.map fun t => (t, true)) ++ (r.ts.map fun t => (t, false))
    let opts := (opts.filter fun ((_, a), _) => match a.idx with | some i => !not_.contains i | none => false).toArray
    if opts.isEmpty then return as
    let ((k, a), left) := opts[← below opts.size]!
    let cur : Int := k * a.val c as
    let d : Int := (r.val c as : Int) - l.val c as
    let want : Int := if left then cur + d else cur - d
    if want < 0 || want % k != 0 then return as
    return setAtom c as a (want / k).toNat
  | _ => return as

def newVal (s : Study) (c : Cx) (as : Array Val) (a : Atom) : R Nat := do
  let cs := (ends s.args).map fun j => natOf (c.as[j]?.getD default)
  let cur := a.val c as
  match ← below 9 with
  | 8 => return 0
  | 0 => return cur + (← pick #[1, 2, 3, 4, 8, 16])
  | 1 => return cur - (← pick #[1, 2, 3, 4, 8, 16])
  | 2 => match a with
    | .off _ b _ => return (baseOf c b).2 - (← below 9)
    | _ => return (cs.headD 5) - (← below 3)
  | 3 => match a with
    | .off _ b _ => return (baseOf c b).2 + (← below 9)
    | _ => return (cs.headD 5) + (← below 3)
  | 4 => match a with
    | .off _ b _ => below ((baseOf c b).2 + 8)
    | _ => below ((cs.headD 5) + 2)
  | 5 => below 40
  | 6 => return ((← below 4) + 1) * (cs.headD 5)
  | _ => anyVal 64

def gen (s : Study) (h : Nat) (fs : List Fact) : R (Option (Cx × Array Val)) := do
  let pool := s.seen[h]!
  if pool.isEmpty then return none
  for _ in [0:24] do
    let (c, as0) ← pick pool
    if h == 0 then return some (c, as0)
    let c ← match ← below 5 with
      | 0 => do
        let c' := sized s.args c (← below 3000)
        pure (if c'.bufs.all (fun (_, p, n) => p.toNat + n < 2 ^ 64) then c' else c)
      | _ => pure c
    let mut as := as0
    let ats := s.atoms[h]!
    if !ats.isEmpty then
      let mut hit : List Nat := []
      for _ in [0:← below 4] do
        let a ← pick ats
        as := setAtom c as a (← newVal s c as a)
        hit := (a.idx.getD 0) :: hit
      let les := (fs.filterMap fun f => match f with | .le l r => some (Fact.eq l r) | _ => none).toArray
      if !les.isEmpty then
        for _ in [0:← below 3] do as ← solve c as (← pick les) []
      for _ in [0:3] do
        for f in fs do
          if !f.holds c as then as ← solve c as f hit
    if fs.all (·.holds c as) then return some (c, as)
  return none

structure Trial where
  bad : Option Ev := none
  lost : List (Nat × Fact × Option Fact) := []

def weaker (c : Cx) (as : Array Val) : Fact → Option Fact
  | .le ⟨ts, k⟩ r =>
    let l := (Lin.mk ts 0).val c as
    let v := r.val c as
    if l ≤ v && v < l + k && (!ts.isEmpty || l < v) then some (.le ⟨ts, v - l⟩ r) else none
  | _ => none

def provsOfAtoms (ats : Array Atom) : List Prov :=
  ats.toList.map fun a =>
    match a with
    | .off _ b _ => .buf b
    | _ => .plain

def trial (s : Study) (facts : Array (List Fact)) (h : Nat) (fs : List Fact) : R (Option Trial) := do
  let some (c, as) ← gen s h fs | return none
  let ps := if h == 0 then c.provs else provsOfAtoms s.atoms[h]!
  let q0 := writeFields { z := noMem, seed := ← rnd, fields := c.fields } c.fields
  let (x, q) ← goBlk true s.l.o.u.sig.ret s.l.blocks.toArray[h]! as.toList q0 ps
  let bad := q.tr.find? fun e => !isDeep c e && !inside1 c e
  let lost := match x with
    | .jump h' as' _ => (facts[h']!.filter fun f => !f.holds c as'.toArray).map fun f => (h', f, weaker c as'.toArray f)
    | _ => []
  return some ⟨bad, lost⟩

def fits (s : Study) (facts : Array (List Fact)) (h : Nat) (fs : List Fact) (n : Nat) : R Bool := do
  for _ in [0:n] do
    match ← trial s facts h fs with
    | none => pure ()
    | some t => if t.bad.isSome || !t.lost.isEmpty then return false
  return true

def rank (f : Fact) : Nat :=
  match f with
  | .le ⟨_ :: _, _⟩ ⟨[(_, .arg _)], _⟩ => 5
  | .le ⟨[], _⟩ ⟨[(_, .arg _)], _⟩ => 0
  | .le ⟨[], _⟩ _ => 4
  | .le _ ⟨[], _⟩ => 3
  | .le ⟨[(_, .arg _)], _⟩ _ => 1
  | .le _ _ => 2
  | .mod _ _ _ => 1
  | .eq _ ⟨[], _⟩ => 7
  | .eq _ _ => 6

def nearby (s : Study) : R Study := do
  let mut s := s
  for h in List.range s.facts.size do
    if h != 0 then
      for a in s.atoms[h]! do
        if let .off i b 0 := a then
          let mut ok := true
          for _ in [0:400] do
            if let some (c, as) ← gen s h s.facts[h]! then
              if (baseOf c b).1.toNat + a.val c as ≥ 2 ^ 64 then ok := false
          if ok then s := { s with near := (h, i) :: s.near }
  return s

def study (l : OLifted) (args : List Arg) (seen : Seen) : R (Study × Study × List Nat) := do
  let hs := (List.range l.blocks.length).toArray
  let np (h : Nat) := (l.o.u.heads[h]?.map (·.params.length)).getD 0
  let atoms := hs.map fun h => ((List.range (np h)).map (atomOf args seen.heads[h]!)).toArray
  let facts := hs.map fun h => if h == 0 then [] else guess args (np h) seen.heads[h]!
  let mut s : Study := ⟨l, args, seen.heads, atoms, facts, []⟩
  for _ in [0:12] do
    let mut any := false
    for h in hs do
      for _ in [0:600] do
        if let some t ← trial s s.facts h s.facts[h]! then
          if !t.lost.isEmpty then
            any := true
            s := { s with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) s.facts }
    if !any then break
  let mut weak : List Nat := []
  for h in hs do
    for _ in [0:600] do
      if let some t ← trial s s.facts h s.facts[h]! then
        if let some e := t.bad then if !weak.contains e.pc then weak := weak ++ [e.pc]
  let mut wide := s
  if weak.isEmpty then
    for (round, hi) in [(0, 3), (1, 8), (2, 8)] do
      for h in hs do
        for r in [0:hi] do
          if round > 0 || r == 2 then
            for f in s.facts[h]! do
              if rank f == r then
                let fs := s.facts[h]!.filter (· != f)
                if ← fits s (s.facts.set! h fs) h fs 1200 then s := { s with facts := s.facts.set! h fs }
      if round == 0 then wide := s
  return (← nearby s, ← nearby wide, weak)

end A64Safe.OutRow
