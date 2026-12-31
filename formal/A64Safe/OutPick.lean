import A64Safe.OutInv
import A64Safe.PassFacts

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
  marks : Array Nat := #[]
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
  | .low i => as.set! i (.x (BitVec.ofNat 64 (natOf as[i]! / 2 ^ 32 * 2 ^ 32 + v % 2 ^ 32)))
  | .arg _ => as

def Atom.idx : Atom → Option Nat
  | .par i | .off i _ _ | .neg i | .low i => some i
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

def loose (a : Arg) : Bool := a.size == 0 && !a.ghost && !a.block && !a.live && !a.fl

def bent (args : List Arg) (c : Cx) : R Cx := do
  let cs := ends args
  let js := ((List.range args.length).filter fun j => (args[j]?.map loose).getD false && !cs.contains j).toArray
  if js.isEmpty then return c
  let j ← pick js
  let cur := natOf (c.as.getD j default)
  let v ← match ← below 10 with
    | 0 => pure 0
    | 1 => below 4
    | 8 | 9 => wise c.lits
    | 2 | 3 => below 48
    | 4 => return { c with as := c.as.set j (valOf (widOf (c.as.getD j default)) (cur + (← below 9))) }
    | 5 => return { c with as := c.as.set j (valOf (widOf (c.as.getD j default)) (cur - (← below 9))) }
    | 6 => below 1200
    | _ => anyVal 64
  return { c with as := c.as.set j (valOf (widOf (c.as.getD j default)) v) }

def marksOf (code : List Slot) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for c in code do
    if let .word w := c then
      let w := w.toNat
      let v := if w &&& 0x1f800000 == 0x11000000 then (w >>> 10) % 4096
        else if w &&& 0x7f800000 == 0x52800000 then (w >>> 5) % 65536
        else if w &&& 0x3fe00800 == 0x3a400800 then (w >>> 16) % 32
        else 0
      if v != 0 && !out.contains v && out.size < 64 then out := out.push v
  return out

def vary (s : Study) (c : Cx) (as : Array Val) : R (Cx × Array Val) := do
  if s.marks.isEmpty then return (c, as)
  let cs := ends s.args
  let mut as := as
  let mut vs := c.as.toArray
  for (a, i) in s.args.zipIdx do
    if a.size == 0 && !a.fl && !a.ghost && !a.block && !a.live && !cs.contains i && i < vs.size && (← below 2) == 0 then
      let v := valOf (widOf vs[i]!) (← nearVal s.marks)
      as := as.set! i v
      vs := vs.set! i v
  return ({ c with as := vs.toList }, as)

def counts (args : List Arg) : List Nat :=
  (ends args).eraseDups.filter fun j => !((args.toArray[j]?.map (·.block)).getD false)

def sizedBy (args : List Arg) (c : Cx) (f : Nat → Nat) : Cx :=
  (counts args).foldl (fun c j =>
    let d := sized args c (f j)
    let bufs := (c.bufs.zip d.bufs).map fun (b, b') =>
        let own : Bool := match args.toArray[b.1]? with
          | some a => (match a.cnt with | .arg k => k == j | _ => false)
          | none => match c.fieldMeta.find? (·.1 == b.1) with
            | some (_, _, fs) => (match fs.cnt with | .arg k => k == j | _ => false)
            | none => false
        if own then b' else b
    { d with
      as := c.as.zipIdx.map fun (v, i) => if i == j then d.as[i]?.getD v else v
      bufs := bufs
      zeros := c.zeros.map fun (p, n) => if c.data.any (·.1 == p) then (p, n) else (p, ((bufs.find? fun b => b.2.1 == p).map (·.2.2)).getD n) }) c

def fewer (args : List Arg) (c : Cx) : R Cx := do
  if (counts args).length < 2 then return c
  let l ← (List.range args.length).mapM fun _ => do if (← below 3) == 0 then below 4 else below 64
  return sizedBy args c fun j => l[j]?.getD 0

def short (args : List Arg) (c : Cx) : R Cx := do
  let k ← match ← below 3 with
    | 0 => below 3
    | _ => below 3000
  let c' := sized args c k
  return if c'.bufs.all (fun (_, p, n) => p.toNat + n < 2 ^ 64) then c' else c

def most : Fact → Option (Atom × Nat)
  | .le ⟨[(1, a)], 0⟩ ⟨[], k⟩ => some (a, k)
  | _ => none

def raised (args : List Arg) (c : Cx) (k : Nat) : R Cx := do
  let c' := sized args c (k + 1 + (← below 64))
  return if (← below 4) != 0 && c'.bufs.all (fun (_, p, n) => p.toNat + n < 2 ^ 64) then c' else c

def gen (s : Study) (h : Nat) (fs : List Fact) (rim : Option (Atom × Nat) := none) : R (Option (Cx × Array Val)) := do
  let pool := s.seen[h]!
  if pool.isEmpty then return none
  for _ in [0:24] do
    let (c, as0) ← pick pool
    if let (0, some (a, k)) := (h, rim) then
      let c ← raised s.args c k
      let c := match a with
        | .arg j => if (ends s.args).contains j || !(s.args[j]?.map loose).getD false then c else { c with as := c.as.modify j fun v => valOf (widOf v) (k + 1) }
        | _ => c
      return some (c, (c.as.take c.bArg).toArray)
    if h == 0 then
      let c ← if (← below 2) == 0 then fewer s.args c else pure c
      let c ← if (← below 4) == 0 then bent s.args c else pure c
      let c ← if (← below 5) == 0 then short s.args c else pure c
      return some (← vary s c (c.as.take c.bArg).toArray)
    let c ← match ← below 4 with
      | 0 => bent s.args c
      | _ => pure c
    let c ← match ← below (if (counts s.args).length < 2 then 5 else 8) with
      | 5 | 6 | 7 => fewer s.args c
      | 0 => do
        let c' ← short s.args c
        let c' ← if (← below 2) == 0 then fewer s.args c' else pure c'
        pure (if c'.bufs.all (fun (_, p, n) => p.toNat + n < 2 ^ 64) then c' else c)
      | 1 | 2 => pure (← vary s c c.as.toArray).1
      | _ => pure c
    let c ← if c.sites.isEmpty then pure c else
      match ← below 2 with
      | 0 => do
        let k ← below c.sites.length
        let d ← pick #[1, 2, 3, 4, 8, 16, 40, 100000]
        let up ← below 2
        pure (c.relive (c.blocks.modify k fun (p, n) => if p == 0#64 then (if up == 0 then (p, n) else (BitVec.ofNat 64 (0x500000000000 + k * 0x10000000), d)) else (p, if up == 0 then n - d else n + d)))
      | _ => pure c
    let c ← if c.sites.length < 2 then pure c else
      match ← below 8 with
      | 0 => do
        let k ← below c.sites.length
        let j ← below c.sites.length
        let p := (c.blocks[j]?.getD (0#64, 0)).1
        pure (if k == j then c else c.relive (c.blocks.modify k fun _ => (p, 0)))
      | _ => pure c
    let c := if c.sites.isEmpty then c else fs.foldl (fun c f => match f with
      | .eq ⟨[(1, .arg j)], k⟩ ⟨ts, n⟩ =>
        if j < c.bArg || (j - c.bArg) % 2 == 0 || natOf (c.as.getD j default) == 0 then c else
        let v := (Lin.mk ts n).val c as0 - k
        c.relive (c.blocks.modify ((j - c.bArg) / 2) fun (p, _) => (p, v))
      | _ => c) c
    let c ← match rim with
      | some (_, k) => raised s.args c k
      | none => pure c
    let mut as := as0
    let ats := s.atoms[h]!
    if !ats.isEmpty then
      let mut hit : List Nat := []
      if let some (a, k) := rim then
        as := setAtom c as a k
        hit := (a.idx.map ([·])).getD []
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

def aimAt (s : Study) (mode : Nat) (q : Mach) : Mach :=
  if mode == 0 then { q with near := #[0], lits := #[] } else { q with near := s.marks }

structure Trial where
  bad : Option Ev := none
  lost : List (Nat × Fact × Option Fact) := []
  next : Option (Nat × Cx × Array Val) := none

def weaker (c : Cx) (as : Array Val) : Fact → Option Fact
  | .le ⟨t :: ts, k0⟩ ⟨[], k⟩ =>
    let v := (Lin.mk (t :: ts) k0).val c as
    if v ≤ 2 * k + 64 then some (.le ⟨t :: ts, k0⟩ ⟨[], v⟩) else none
  | .le ⟨ts, k⟩ r =>
    let l := (Lin.mk ts 0).val c as
    let v := r.val c as
    if l ≤ v && v < l + k && (!ts.isEmpty || l < v) then some (.le ⟨ts, v - l⟩ r) else none
  | .eq l r =>
    if c.ghosts.isEmpty && c.sites.isEmpty && (l.ts.isEmpty || r.ts.isEmpty) then none
    else if l.val c as ≤ r.val c as then some (.le l r) else some (.le r l)
  | _ => none

def provsOfAtoms (ats : Array Atom) : List Prov :=
  ats.toList.map fun a =>
    match a with
    | .off _ b _ => .buf b
    | _ => .plain

def trial (s : Study) (facts : Array (List Fact)) (h : Nat) (fs : List Fact) (rim : Option (Atom × Nat) := none) : R (Option Trial) := do
  let some (c, as) ← gen s h fs rim | return none
  let ps := if h == 0 then c.provs.take c.bArg else provsOfAtoms s.atoms[h]!
  let q0 := aimAt s (← below 4) (startMach c (← rnd) false)
  let (x, q) ← goBlk true s.l.o.u.sig.ret s.l.blocks.toArray[h]! as.toList q0 ps
  let bad := q.tr.find? fun e => !isDeep c e && !inside1 c e
  let lost := match x with
    | .jump h' as' _ =>
      let c := c.relive q.blocks
      (facts[h']!.filter fun f => !f.holds c as'.toArray).map fun f => (h', f, weaker c as'.toArray f)
    | _ => []
  return some ⟨bad, lost, match x with | .jump h' as' _ => some (h', c, as'.toArray) | _ => none⟩

def stroll (s : Study) (tries deep : Nat) : R (Array (Array (Cx × Array Val))) := do
  let blocks := s.l.blocks.toArray
  let mut got : Array (Array (Cx × Array Val)) := (List.replicate s.seen.size #[]).toArray
  if s.seen[0]!.isEmpty then return got
  for _ in [0:tries] do
    let (c0, as0) ← pick s.seen[0]!
    let c0 ← if (← below 2) == 0 then fewer s.args c0 else pure c0
    let as0 := (c0.as.take c0.bArg).toArray
    let (c1, as) ← if (← below 2) == 0 then vary s c0 as0 else pure (c0, as0)
    let mut h := 0
    let mut as := as
    let mut c := c1
    let mode ← below 4
    for _ in [0:deep] do
      let ps := if h == 0 then c.provs.take c.bArg else provsOfAtoms s.atoms[h]!
      let q0 := aimAt s mode (startMach c (← rnd) false)
      let (x, q) ← goBlk true s.l.o.u.sig.ret blocks[h]! as.toList q0 ps
      if (q.tr.find? fun e => !isDeep c e && !inside1 c e).isSome then break
      c := c.relive q.blocks
      match x with
      | .jump h' as' _ =>
        as := as'.toArray
        h := h'
        let sm := (c, as)
        let n := got[h]!.size
        if n < 600 then got := got.modify h (·.push sm)
        else
          let k ← below 1200
          if k < 600 then got := got.modify h (·.set! k sm)
      | _ => break
  return got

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
  | .null _ _ _ => 1
  | .eq _ ⟨[], _⟩ => 7
  | .eq _ _ => 6

def nearby (s : Study) : Study :=
  { s with near := (List.range s.facts.size).flatMap fun h => if h == 0 then [] else
      s.atoms[h]!.toList.filterMap fun a => match a with
        | .off i _ 0 => some (h, i)
        | _ => none }

def fill (s : Study) (np : Nat → Nat) : R Study := do
  let mut s := s
  let mut empty := (List.range s.seen.size).filter fun h => s.seen[h]!.isEmpty
  for _ in [0:6] do
    if empty.isEmpty then break
    let mut got : Array (Array (Cx × Array Val)) := (List.replicate s.seen.size #[]).toArray
    for h in List.range s.seen.size do
      if !s.seen[h]!.isEmpty then
        for _ in [0:2000] do
          if let some t ← trial s s.facts h s.facts[h]! then
            if let some (h', c, as) := t.next then
              if empty.contains h' && got[h']!.size < 400 then got := got.modify h' (·.push (c, as))
    let found := empty.filter fun h => !got[h]!.isEmpty
    if found.isEmpty then break
    for h in found do
      let ss := got[h]!
      s := { s with
        seen := s.seen.set! h ss
        atoms := s.atoms.set! h ((List.range (np h)).map (atomOf s.args ss)).toArray
        facts := s.facts.set! h (guess s.args (np h) ss) }
    empty := empty.filter fun h => !found.contains h
  return s

def settled (s : Study) (hs : Array Nat) (tries : Nat) : R Study := do
  let mut s := s
  for _ in [0:12] do
    let mut any := false
    for h in hs do
      for _ in [0:tries] do
        if let some t ← trial s s.facts h s.facts[h]! then
          if !t.lost.isEmpty then
            any := true
            s := { s with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) s.facts }
    if !any then break
  return s

def bounded (fs : List Fact) (a : Atom) : Bool :=
  fs.any fun f => match a, f with
    | .arg _, .eq l r => (l.ts ++ r.ts).map (·.2) == [a]
    | .arg _, .le l r => l.ts.map (·.2) == [a] && r.ts.isEmpty
    | _, f => match f with
    | .eq l r => (l.ts ++ r.ts).any (·.2 == a)
    | .le l _ => l.ts.any (·.2 == a)
    | .mod _ _ _ => false
    | .null _ _ _ => false

def bounds (s : Study) (np : Nat → Nat) (tries : Nat) (tight : Bool) : R Study := do
  let free := ((s.args.zipIdx.filter fun (a, i) => a.size == 0 && !a.fl && !a.ghost && !a.block && !a.live && !(ends s.args).contains i).map fun (_, i) => Atom.arg i).toArray
  let atoms := s.atoms.map (· ++ free)
  let mut got : Array (Array (Option (Nat × Nat))) := atoms.map fun l => l.map fun _ => none
  let mut pool : Array (Array (Cx × Array Val)) := atoms.map fun _ => #[]
  for h in List.range s.seen.size do
    for _ in [0:2 * tries] do
      if let some t ← trial s s.facts h s.facts[h]! then
        if let some (h', c, as) := t.next then
          let vs := atoms[h']!.map fun a => a.val c as
          if pool[h']!.size < 400 then pool := pool.modify h' (·.push (c, as))
          else
            let k ← below 1600
            if k < 400 then pool := pool.modify h' (·.set! k (c, as))
          got := got.modify h' fun l => (l.zip vs).map fun (b, v) => match b with
            | none => some (v, v)
            | some (x, y) => some (min x v, max y v)
  let mut s := s
  for h in List.range s.seen.size do
    if h != 0 then
      for (a, b) in atoms[h]!.zip got[h]! do
        if let some (x, y) := b then
          let old := s.facts[h]!.findSome? fun f => match f with
            | .le ⟨[(1, a')], 0⟩ ⟨[], z⟩ => if a' == a then some (f, z) else none
            | _ => none
          match old with
          | some (f, z) => if tight && y < z then s := { s with facts := s.facts.modify h fun l => l.map fun g => if g == f then .le ⟨[(1, a)], 0⟩ ⟨[], y⟩ else g }
          | none =>
            if y ≤ 4096 && !bounded s.facts[h]! a then
              let fs := [Fact.le ⟨[(1, a)], 0⟩ ⟨[], y⟩] ++ (if 1 ≤ x && x ≤ 64 then [Fact.le ⟨[], x⟩ ⟨[(1, a)], 0⟩] else [])
              s := { s with facts := s.facts.modify h (· ++ fs) }
      if pool[h]!.size ≥ 40 then
        let more := guess s.args (np h) pool[h]!
        s := { s with facts := s.facts.modify h fun l => (l ++ more).eraseDups }
  return s

def lose (l : List Fact) (f : Fact) (g : Option Fact) : List Fact :=
  let left := l.filter (· != f)
  match f with
  | .le _ ⟨[], _⟩ => left
  | _ => (left ++ g.toList).eraseDups

def amended (s : Study) (hs : Array Nat) (tries turns : Nat) : R (Study × Bool) := do
  let rims (s : Study) (h : Nat) := ((if h == 0 then s.facts.toList.flatten else s.facts[h]!).filterMap most).eraseDups.toArray
  let mut s := s
  let mut hurt := false
  for _ in [0:turns] do
    let mut any := false
    for h in hs do
      for i in [0:tries] do
        let ks := rims s h
        let rim := if i % 2 == 0 || ks.isEmpty then none else ks[i / 2 % ks.size]?
        if let some t ← trial s s.facts h s.facts[h]! rim then
          if !t.lost.isEmpty then
            any := true
            s := { s with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => lose l f g) s.facts }
    if !any then return (s, hurt)
    hurt := true
  return (s, hurt)

def pared (s : Study) (hs : Array Nat) : R (Study × Study) := do
  let mut s := s
  let mut wide := s
  for (round, hi) in [(0, 3), (1, 8), (2, 8)] do
    for h in hs do
      for r in [0:hi] do
        if (round > 0 || r == 2) && !(s.seen[h]!).isEmpty then
          for f in s.facts[h]! do
            if rank f == r then
              let fs := s.facts[h]!.filter (· != f)
              if ← fits s (s.facts.set! h fs) h fs 1200 then s := { s with facts := s.facts.set! h fs }
    if round == 0 then wide := s
  return (s, wide)

def unhurt (s : Study) (hs : Array Nat) (tries : Nat) : R Bool := do
  for h in hs do
    for _ in [0:tries] do
      if let some t ← trial s s.facts h s.facts[h]! then
        if t.bad.isSome then return false
  return true

def study (l : OLifted) (args : List Arg) (seen : Seen) : R (Study × Study × List Nat) := do
  let hs := (List.range l.blocks.length).toArray
  let np (h : Nat) := (l.o.u.heads[h]?.map (·.params.length)).getD 0
  let look (heads : Array (Array (Cx × Array Val))) := hs.map fun h => ((List.range (np h)).map (atomOf args heads[h]!)).toArray
  let s0 : Study := ⟨l, args, seen.heads, look seen.heads, hs.map fun _ => [], [], marksOf l.o.u.code⟩
  let more ← stroll s0 3000 40
  let heads := hs.map fun h => if h == 0 then seen.heads[0]! else seen.heads[h]! ++ more[h]!
  let facts ← hs.mapM fun h => if h == 0 then return [] else return (guess args (np h) heads[h]! ++ (← guardsOf l args heads h)).eraseDups
  let mut s ← fill { s0 with seen := heads, atoms := look heads, facts := facts } np
  s := { s with facts := (List.range s.facts.size).toArray.map fun h => if h != 0 && s.seen[h]!.isEmpty then [.eq ⟨[], 1⟩ ⟨[], 0⟩] else s.facts[h]! }
  let tries := if l.o.u.code.any (fun c => match c with | .tabLo .. => true | _ => false) then 4000 else 1500
  s ← settled s hs tries
  for k in [0:5] do
    let old := s.facts
    s ← settled (← bounds s np tries (k < 3)) hs tries
    if s.facts == old then break
  let mut weak : List Nat := []
  for h in hs do
    for _ in [0:600] do
      if let some t ← trial s s.facts h s.facts[h]! then
        if let some e := t.bad then if !weak.contains e.pc then weak := weak ++ [e.pc]
  if !weak.isEmpty then return (nearby s, nearby s, weak)
  let (thin, wide) ← pared s hs
  let seed ← get
  let (_, hurt) ← amended thin hs tries 1
  let (_, hurt') ← amended wide hs tries 1
  if !hurt && !hurt' then
    set seed
    return (nearby thin, nearby wide, weak)
  let (firm, _) ← amended s hs tries 48
  if !(← unhurt firm hs 600) then return (nearby thin, nearby wide, weak)
  let (thin', wide') ← pared firm hs
  return (nearby (if hurt then thin' else thin), nearby wide', weak)

end A64Safe.OutRow
