import A64Safe.NeedFind

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Safe.OutRow

def Shape.word (s : Shape) (m : Smp) (i : Nat) : Nat := m.vals[i]?.getD 0

def Shape.argOf (s : Shape) (i : Nat) : Arg := (s.args[i]?).getD { wd := .x }

def Shape.cellVal (s : Shape) (m : Smp) (p off : Nat) (mw : MemWidth) : Nat :=
  if (s.baseOf m p).toNat == 0 then 0
  else match s.kids.find? fun (_, p', o) => p' == p && o == off && mw == .x with
    | some (k, _, _) => (s.baseOf m k).toNat
    | none => s.valAt m (.num p off mw)

def Shape.tm (s : Shape) (m : Smp) : Tm → Nat
  | .lit n => n
  | .arg i => s.word m i
  | .sarg i =>
    let b := (s.argOf i).wd.bits
    if s.word m i < 2 ^ (b - 1) then s.word m i else 0
  | .gap i j => (BitVec.ofNat 64 (s.word m i) - BitVec.ofNat 64 (s.word m j)).toNat
  | .cell p off mw => s.cellVal m p off mw
  | .first p => match s.zeros.toList.find? (·.1 == p) with
    | some (_, mw) => s.valAt m (.zero p mw)
    | none => 0
  | .add a b => s.tm m a + s.tm m b
  | .sub a b => s.tm m a - s.tm m b
  | .mul a b => s.tm m a * s.tm m b
  | .min a b => Nat.min (s.tm m a) (s.tm m b)
  | .max a b => Nat.max (s.tm m a) (s.tm m b)
  | .div a k => s.tm m a / k
  | .up a k => (s.tm m a + (k - 1)) / k * k
  | .ite o x y a b => if o.P (s.tm m x) (s.tm m y) then s.tm m a else s.tm m b

def Tm.times (k : Nat) (t : Tm) : Tm :=
  match k, t with
  | 1, t => t
  | k, .lit n => .lit (k * n)
  | k, t => .mul (.lit k) t

def Tm.plus (t : Tm) (c : Int) : Tm :=
  match t, c with
  | t, .ofNat 0 => t
  | .lit n, c => .lit ((n : Int) + c).toNat
  | t, .ofNat n => .add t (.lit n)
  | t, .negSucc n => .sub t (.lit (n + 1))

structure Feat where
  t : Tm
  x : Array Nat
  deriving Inhabited

def pickAt (idx : Array Nat) (x : Array Nat) : Array Nat := idx.map fun i => x[i]!

def lineOf (x y : Array Nat) : Option (Nat × Int) := Id.run do
  let mut a : Option (Nat × Nat) := none
  let mut b : Option (Nat × Nat) := none
  for i in [0:x.size] do
    if y[i]! > 0 then
      match a with
      | none => a := some (x[i]!, y[i]!)
      | some (u, _) => if x[i]! != u && (match b with | none => true | some (v, _) => (x[i]! : Int) - u > (v : Int) - u) then b := some (x[i]!, y[i]!)
  match a, b with
  | some (u, p), some (v, q) =>
    let dx : Int := (v : Int) - u
    let dy : Int := (q : Int) - p
    if dy % dx != 0 then return none
    let m := dy / dx
    if m < 1 || m > 4096 then return none
    let c : Int := (p : Int) - m * u
    if c.natAbs > 4096 then return none
    for i in [0:x.size] do
      if (y[i]! : Int) != max 0 (m * x[i]! + c) then return none
    return some (m.toNat, c)
  | _, _ => return none

def distinct (x : Array Nat) : Nat := (x.foldl (fun (l : List Nat) v => if l.length > 5 || l.contains v then l else v :: l) []).length

def lineFit (fs : Array Feat) (idx : Array Nat) (y : Array Nat) (cut : Array Nat) : Option Tm := Id.run do
  let y' := pickAt idx y
  if y'.size == 0 then return some (.lit 0)
  if y'.all (· == y'[0]!) && cut.all (fun i => y[i]! ≤ y'[0]!) then return some (.lit y'[0]!)
  for f in fs do
    let x := pickAt idx f.x
    if distinct x ≥ 3 then
      if let some (m, c) := lineOf x y' then
        if cut.all fun i => (y[i]! : Int) ≤ max 0 ((m : Int) * f.x[i]! + c) then return some ((f.t.times m).plus c)
  let top := y'.foldl max 0
  let low := (idx.filter fun i => y[i]! < top)
  if low.size ≥ 4 && (y'.filter (· == top)).size ≥ 3 then
    let yl := pickAt low y
    for f in fs do
      let x := pickAt low f.x
      if distinct x ≥ 3 then
        if let some (m, c) := lineOf x yl then
          let line (i : Nat) : Int := min (top : Int) (max 0 ((m : Int) * f.x[i]! + c))
          if idx.all (fun i => (y[i]! : Int) == line i) && cut.all (fun i => (y[i]! : Int) ≤ line i) then
            return some (.min ((f.t.times m).plus c) (.lit top))
  return none

structure Split where
  o : Rel1
  a : Tm
  b : Tm
  yes : Array Bool
  deriving Inhabited

def widen (fs : Array Feat) : Array Feat := Id.run do
  let mut out : Array Feat := #[]
  let two (t : Tm) (x : Array Nat) (l : Array Feat) : Array Feat := l.push ⟨t, x⟩
  for h : i in [0:fs.size] do
    for h' : j in [0:fs.size] do
      if i < j then
        let f := fs[i]
        let g := fs[j]!
        out := two (.min f.t g.t) (f.x.zipWith Nat.min g.x) out
        out := two (.mul f.t g.t) (f.x.zipWith (· * ·) g.x) out
        out := two (.add f.t g.t) (f.x.zipWith (· + ·) g.x) out
        out := two (.max f.t g.t) (f.x.zipWith Nat.max g.x) out
        out := two (.min (.add f.t (.lit 1)) g.t) (f.x.zipWith (fun a b => Nat.min (a + 1) b) g.x) out
        out := two (.min f.t (.add g.t (.lit 1))) (f.x.zipWith (fun a b => Nat.min a (b + 1)) g.x) out
      if i != j then
        let f := fs[i]
        let g := fs[j]!
        out := two (.sub f.t g.t) (f.x.zipWith (· - ·) g.x) out
  for f in fs do
    for k in [2, 4, 8, 16, 3, 32, 64] do
      out := out.push ⟨.div f.t k, f.x.map (· / k)⟩
      out := out.push ⟨.up f.t k, f.x.map fun v => (v + (k - 1)) / k * k⟩
    out := out.push ⟨.max f.t (.lit 1), f.x.map (Nat.max · 1)⟩
  return out

def splitsOf (fs guards : Array Feat) (marks : List Nat := []) : Array Split := Id.run do
  let mut out : Array Split := #[]
  for f in guards ++ fs do
    out := out.push ⟨.eq, f.t, .lit 0, f.x.map (· == 0)⟩
  for h : i in [0:fs.size] do
    for h' : j in [0:fs.size] do
      if i != j then
        let f := fs[i]
        let g := fs[j]!
        out := out.push ⟨.le, f.t, g.t, f.x.zipWith (fun a b => decide (a ≤ b)) g.x⟩
        for c in [1, 2, 3, 4, 6, 8, 12, 16] do
          out := out.push ⟨.le, f.t.plus (Int.ofNat c), g.t, f.x.zipWith (fun (a b : Nat) => decide (a + c ≤ b)) g.x⟩
  for f in fs do
    for c in ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 19, 20, 31, 32, 63, 64, 127, 128, 255, 256, 1023, 1024, 4095, 4096] ++ marks.flatMap fun k => [k - 1, k]).eraseDups do
      out := out.push ⟨.le, f.t, .lit c, f.x.map fun a => decide (a ≤ c)⟩
      if c ≤ 12 then out := out.push ⟨.eq, f.t, .lit c, f.x.map (· == c)⟩
  return out

def exact (fs more : Array Feat) (sp : Array Split) (y : Array Nat) (deep : Bool) : Nat → Array Nat → Array Nat → Option Tm
  | 0, idx, cut => match lineFit fs idx y cut with
    | some t => some t
    | none => if deep then none else lineFit more idx y cut
  | d + 1, idx, cut => match exact fs more sp y (deep || d > 0) 0 idx cut with
    | some t => some t
    | none => Id.run do
      let mut best : Option Tm := none
      for s in sp do
        if best.isNone then
          let yes := idx.filter fun i => s.yes[i]!
          let no := idx.filter fun i => !s.yes[i]!
          if yes.size ≥ 3 && no.size ≥ 3 then
            let cy := cut.filter fun i => s.yes[i]!
            let cn := cut.filter fun i => !s.yes[i]!
            match lineFit fs yes y cy with
            | some a => match exact fs more sp y (deep || d > 0) d no cn with
              | some b => best := some (.ite s.o s.a s.b a b)
              | none => pure ()
            | none => match lineFit fs no y cn with
              | some b => match exact fs more sp y (deep || d > 0) d yes cy with
                | some a => best := some (.ite s.o s.a s.b a b)
                | none => pure ()
              | none => pure ()
      return best

def patOf (idx : Array Nat) (f : Nat → Nat) : UInt64 := idx.foldl (fun h i => mixHash h (hash (f i))) 7

def slimF (idx : Array Nat) (old fs : Array Feat) : Array Feat := Id.run do
  let mut seen : Std.HashSet UInt64 := old.foldl (fun s f => s.insert (patOf idx fun i => f.x[i]!)) {}
  let mut out : Array Feat := #[]
  for f in fs do
    let h := patOf idx fun i => f.x[i]!
    if !seen.contains h then
      seen := seen.insert h
      out := out.push f
  return out

def slimS (idx : Array Nat) (sp : Array Split) : Array Split := Id.run do
  let mut seen : Std.HashSet UInt64 := {}
  let mut out : Array Split := #[]
  for s in sp do
    let h := patOf idx fun i => if s.yes[i]! then 1 else 0
    let h' := patOf idx fun i => if s.yes[i]! then 0 else 1
    let n := (idx.filter fun i => s.yes[i]!).size
    if n ≥ 3 && idx.size - n ≥ 3 && !seen.contains h && !seen.contains h' then
      seen := seen.insert h
      out := out.push s
  return out

def exactQ (ev : Tm → Nat → Nat) (fs more : Array Feat) (sp : Array Split) (y : Array Nat) (idx cut : Array Nat) : Option Tm := Id.run do
  let step (n k : Nat) : Nat := max 1 (n / k)
  let mut sub := (Array.range idx.size).filterMap fun i => if i % step idx.size 90 == 0 then some idx[i]! else none
  let mut subc := (Array.range cut.size).filterMap fun i => if i % step cut.size 40 == 0 then some cut[i]! else none
  for depth in [1, 2] do
    let mut go := true
    for _ in [0:5] do
      if go then
        let all := sub ++ subc
        let fs' := slimF all #[] fs
        let more' := if depth == 1 then slimF all fs' more else #[]
        let sp' := slimS all sp
        match exact fs' more' (sp'.extract 0 (if depth == 1 then 250 else 60)) y (depth > 1) depth sub subc with
        | none => go := false
        | some t =>
          let bad := idx.filter fun i => ev t i != y[i]!
          let badc := cut.filter fun i => ev t i < y[i]!
          if bad.isEmpty && badc.isEmpty then return some t
          sub := sub ++ bad.extract 0 12
          subc := subc ++ badc.extract 0 12
  return none

def coverOf (fs more : Array Feat) (sizes : List Nat) (idx : Array Nat) (y : Array Nat) (cut : Array Nat) : Tm := Id.run do
  let y' := pickAt idx y
  let yc := pickAt cut y
  let top := (y' ++ yc).foldl max 0
  let slack (t : Array Nat) : Nat := (t.zip y').foldl (fun s (a, b) => s + Nat.min (a - b) 400) 0
  let hits (t : Array Nat) : Nat := (t.zip y').foldl (fun s (a, b) => if a == b then s + 1 else s) 0
  let mut best : Tm := .lit top
  let mut cost := if hits (y'.map fun _ => top) ≥ 4 then slack (y'.map fun _ => top) * 2 else 2 ^ 60
  for (g, pen) in (fs.map fun f => (f, 1)) ++ (more.map fun f => (f, 3)) do
    let x := pickAt idx g.x
    let xc := pickAt cut g.x
    if distinct x ≥ 3 then
      for m in sizes do
        let c := ((x ++ xc).zip (y' ++ yc)).foldl (fun (c : Int) (a, b) => max c ((b : Int) - m * a)) (-(2 ^ 62 : Int))
        if c.natAbs ≤ 64 then
          let t := x.map fun (a : Nat) => ((m : Int) * (a : Int) + c).toNat
          let k := slack t * (2 + pen) / 2 + pen
          if k < cost && hits t ≥ 3 then
            cost := k
            best := (g.t.times m).plus c
  return best

def coverAt (ev : Tm → Nat → Nat) (fs more : Array Feat) (sp : Array Split) (sizes : List Nat) (y : Array Nat) (idx cut : Array Nat) : Tm := Id.run do
  let side (s : Split) (b : Bool) (l : Array Nat) : Array Nat := l.filter fun i => s.yes[i]! == b
  let mut out : Option (Split × Bool) := none
  let mut size := 0
  for s in sp do
    for b in [true, false] do
      let l := side s b idx
      if l.size ≥ 3 && l.size > size && l.size < idx.size && (l ++ side s b cut).all fun i => y[i]! == 0 then
        out := some (s, b)
        size := l.size
  match out with
  | some (s, b) =>
    let rest := coverOf fs more sizes (side s (!b) idx) y (side s (!b) cut)
    if (side s b idx).all fun i => ev rest i == 0 then return rest
    return if b then .ite s.o s.a s.b (.lit 0) rest else .ite s.o s.a s.b rest (.lit 0)
  | none => return coverOf fs more sizes idx y cut

structure Fit where
  t : Tm
  tight : Bool
  deriving Inhabited, Repr

structure Found where
  s : Shape
  parts : List Part
  tight : List Bool
  deriving Inhabited

def ptrArgs (s : Shape) : List Nat := (s.args.zipIdx.filter fun (a, _) => a.size > 0).map (·.2)

def feats (s : Shape) (rows : Array Row) : Array Feat × Array Feat := Id.run do
  let col (t : Tm) : Feat := ⟨t, rows.map fun r => s.tm r.m t⟩
  let mut fs : Array Feat := #[]
  for (a, i) in s.args.zipIdx do
    if a.size == 0 && !a.fl then
      let f := col (.arg i)
      let g := col (.sarg i)
      fs := fs.push f
      if f.x != g.x then fs := fs.push g
  for (p, off, mw) in s.nums do fs := fs.push (col (.cell p off mw))
  for (p, _) in s.zeros do fs := fs.push (col (.first p))
  let plain := fs
  for f in plain do
    for k in s.shifts.take 4 do if fs.size < 14 then fs := fs.push (col (.div f.t (2 ^ k)))
    for m in s.masks.take 4 do if fs.size < 14 then fs := fs.push (col (.sub f.t (.mul (.lit (m + 1)) (.div f.t (m + 1)))))
  for (i, j) in s.pairs do fs := fs.push (col (.gap i j))
  let gs := (ptrArgs s).map (fun i => col (.arg i)) ++ s.kids.map fun (_, p, off) => col (.cell p off .x)
  return (fs, gs.toArray)

def Tm.uses (q : Tm → Bool) : Tm → Bool
  | .add a b | .sub a b | .mul a b | .min a b | .max a b => a.uses q || b.uses q
  | .div a _ | .up a _ => a.uses q
  | .ite _ x y a b => x.uses q || y.uses q || a.uses q || b.uses q
  | t => q t

def fitParts (s : Shape) (lk : Look) (plain : Bool := false) : Option Found := Id.run do
  let rows := lk.rows.filter fun r => !r.off
  if (rows.filter (·.done)).size < 40 then return none
  let (fs, gs) := feats s rows
  let more := if plain then #[] else widen fs
  let sp := if plain then #[] else splitsOf fs gs s.marks
  let all := (Array.range rows.size).filter fun i => rows[i]!.done
  let cuts := (Array.range rows.size).filter fun i => !rows[i]!.done
  let sizes := (((s.args.map fun (a : Arg) => a.size).filter (· > 0)) ++ (lk.loads.toList.map fun (t : Nat × Nat × Int × Nat × Bool) => t.2.2.2.1) ++ [1, 2, 4, 8, 12, 16, 24]).eraseDups
  let ev (t : Tm) (i : Nat) : Nat := s.tm rows[i]!.m t
  let fit (idx : Array Nat) (y : Array Nat) : Fit := match exactQ ev fs more sp y idx cuts with
    | some t => ⟨t, true⟩
    | none => ⟨coverAt ev fs more sp sizes y idx cuts, false⟩
  let mut parts : List Part := []
  let mut tight : List Bool := []
  for (b, k) in s.parts.toList.zipIdx do
    match b with
    | .glob m =>
      let n := Tm.lit (s.globs.toArray[m]?.getD 0)
      parts := parts ++ [{ base := b, rd := n, wr := n }]
      tight := tight ++ [true]
    | _ =>
      let re := rows.map fun r => r.reach[k]!
      let hit := all.filter fun i => re[i]!.any
      let sane := hit.filter fun i => re[i]!.lo.natAbs < 2 ^ 34 && (max re[i]!.hiR re[i]!.hiW).natAbs < 2 ^ 34
      let calm := all.filter fun i => !re[i]!.any || sane.contains i
      if hit.isEmpty then
        parts := parts ++ [{ base := b }]
        tight := tight ++ [true]
      else
        let neg := sane.any fun i => re[i]!.lo < 0
        let back : Fit := if neg then fit calm (re.map fun r => (-(min r.lo 0)).toNat) else ⟨.lit 0, true⟩
        let backAt := rows.map fun r => s.tm r.m back.t
        let up (h : Int) (i : Nat) : Nat := if h == 0 && !(re[i]!.any) then 0 else (h + backAt[i]!).toNat
        let hiR := (Array.range rows.size).map fun i => if re[i]!.hiR == 0 && backAt[i]! == 0 then 0 else if re[i]!.any then up re[i]!.hiR i else 0
        let hiW := (Array.range rows.size).map fun i => if re[i]!.hiW == 0 && backAt[i]! == 0 then 0 else if re[i]!.any then up re[i]!.hiW i else 0
        let reads := re.any fun r => r.hiR != 0 || (r.any && r.hiW == 0)
        let writes := re.any fun r => r.hiW != 0
        let r : Fit := if reads then fit calm hiR else ⟨.lit 0, true⟩
        let w : Fit := if writes then fit calm hiW else ⟨.lit 0, true⟩
        let held := s.kids.any (fun (_, q, _) => q == k) || s.nums.any (fun (q, _, _) => q == k)
        let far := !neg && !held && (sane.filter fun i => re[i]!.lo > 0).size * 2 > sane.size
        let off := if far then exactQ ev fs more sp (re.map fun r => r.lo.toNat) sane #[] else none
        let lens := rows.zipIdx.map fun (_, i) => (max re[i]!.hiR re[i]!.hiW - re[i]!.lo).toNat
        match off with
        | some (.lit _) | none =>
          parts := parts ++ [{ base := b, rd := r.t, wr := w.t, back := back.t }]
          tight := tight ++ [r.tight && w.tight && back.tight]
        | some o =>
          let l := fit calm lens
          if l.t.uses (· == .first k) || o.uses (· == .first k) then
            parts := parts ++ [{ base := b, rd := r.t, wr := w.t, back := back.t }]
            tight := tight ++ [r.tight && w.tight && back.tight]
            continue
          parts := parts ++ [{ base := b, rd := if reads then l.t else .lit 0, wr := if writes then l.t else .lit 0, off := o }]
          tight := tight ++ [l.tight]
  return some ⟨s, parts, tight⟩

def Part.uses (q : Tm → Bool) (p : Part) : Bool := p.rd.uses q || p.wr.uses q || p.off.uses q || p.back.uses q

def start (args : List Arg) (globs : List Nat) : Shape :=
  { args := args, globs := globs
    parts := ((args.zipIdx.filter fun (a, _) => a.size > 0).map fun (_, i) => Base.arg i).toArray ++ ((List.range globs.length).map Base.glob).toArray }

def doneShare (lk : Look) : Nat := (lk.rows.filter (·.done)).size * 100 / (max 1 lk.rows.size)

def busyShare (lk : Look) : Nat := (lk.rows.filter fun r => r.done && r.reach.any (·.any)).size * 100 / (max 1 lk.rows.size)

def pairUp (s : Shape) (l : OLifted) : R Shape := do
  let lk ← look s l 60 300 true
  if doneShare lk ≥ 90 then return s
  let ps := ptrArgs s
  let mut best := (doneShare lk + 15, s)
  let mut busy := 0
  for i in ps do
    for j in ps do
      if i != j then
        let s' := { s with pairs := [(i, j)] }
        let lk ← look s' l 60 300 true
        if doneShare lk > best.1 || (doneShare lk + 8 > best.1 && best.2.pairs != [] && busyShare lk > busy + 20) then
          best := (doneShare lk, s')
          busy := busyShare lk
  return best.2

def eLits (f : E → List Nat) : E → List Nat
  | .bin o a b => f (.bin o a b) ++ eLits f a ++ eLits f b
  | .shi o a k => f (.shi o a k) ++ eLits f a
  | .not a | .low a | .sx a => eLits f a
  | _ => []

def shiftOf : E → List Nat
  | .shi .lsr _ k => if 0 < k && k < 32 then [k] else []
  | .shi .asr _ k => if 0 < k && k < 32 then [k] else []
  | _ => []

def maskOf : E → List Nat
  | .bin .and _ (.lit m) => if m < 65536 && 0 < m && (m + 1) &&& m == 0 then [m] else []
  | _ => []

def cLits : Cnd → List Nat
  | .cmp _ _ (.lit a) (.lit b) => [a, b]
  | .cmp _ _ (.lit a) _ => [a]
  | .cmp _ _ _ (.lit b) => [b]
  | .and a b | .or a b => cLits a ++ cLits b
  | .not a => cLits a
  | _ => []

def rhsAll (f : E → List Nat) (g : Cnd → List Nat) : Rhs → List Nat
  | .val e => eLits f e
  | .sel c a b => g c ++ eLits f a ++ eLits f b

def progAll (f : E → List Nat) (g : Cnd → List Nat) : Prog → List Nat
  | .ret e => eLits f e
  | .bind _ r k => rhsAll f g r ++ progAll f g k
  | .ite c a b => g c ++ progAll f g a ++ progAll f g b
  | .jump _ as => as.flatMap fun (_, e) => eLits f e
  | .callP _ _ as k | .callT _ _ as k => as.flatMap (fun (_, e) => eLits f e) ++ progAll f g k
  | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => progAll f g k

def moveAll (f : E → List Nat) (g : Cnd → List Nat) : Move → List Nat
  | .bind _ r => rhsAll f g r
  | .load _ _ a => eLits f a
  | .store _ _ a _ v => eLits f a ++ eLits f v
  | _ => []

def mined (l : OLifted) (f : E → List Nat) (g : Cnd → List Nat) : List Nat :=
  (l.blocks.flatMap fun b => b.moves.flatMap (moveAll f g) ++ progAll f g b.body).eraseDups

def dig (s0 : Shape) (l : OLifted) : R (Shape × Look) := do
  let s0 := { s0 with shifts := mined l shiftOf (fun _ => []), masks := mined l maskOf (fun _ => []),
                      marks := (mined l (fun _ => []) cLits).filter fun k => 8 < k && k < 65536
                      alpha := (mined l (fun _ => []) cLits).filter fun k => k < 256 }
  let mut s ← pairUp s0 l
  let mut lk ← look s l 80 400 true
  for _ in [0:8] do
    if !lk.new.isEmpty && s.parts.size < 14 then
      let add := lk.new.toList.filter fun (p, off) => !s.parts.contains (.at p off)
      if add.isEmpty then break
      s := { s with parts := s.parts ++ (add.take 6).toArray.map (fun (p, off) => Base.at p off)
                    nums := s.nums.filter fun (p, off, _) => !add.contains (p, off) }
    else
      let slots := s.kids.map fun (_, p, off) => (p, off)
      let steady (k : Nat) : Bool := lk.loads.all fun (_, k', _, _, same) => k' != k || same
      let add := (lk.loads.toList.filterMap fun (_, k, d, n, same) =>
        if same && d ≥ 0 && steady k && !slots.contains (k, d.toNat) then
          match n with
          | 1 => some (k, d.toNat, MemWidth.b)
          | 2 => some (k, d.toNat, MemWidth.h)
          | 4 => some (k, d.toNat, MemWidth.w)
          | 8 => some (k, d.toNat, MemWidth.x)
          | _ => none
        else none).eraseDups.filter fun t => !s.nums.contains t
      let zs := (s.parts.toList.zipIdx.filterMap fun (b, k) =>
        if steady k || s.zeros.any (·.1 == k) then none else
          match lk.loads.toList.find? fun (_, k', _, _, same) => k' == k && !same with
          | some (_, _, _, n, _) => some (k, match n with | 1 => MemWidth.b | 2 => .h | 4 => .w | _ => .x)
          | none => none)
      if (add.isEmpty || s.nums.size ≥ 10) && zs.isEmpty then break
      s := { s with nums := s.nums ++ (add.take 10).toArray, zeros := s.zeros ++ zs.toArray }
    lk ← look s l 80 400 true
  return (s, ← look s l 400 1500 false)

def addUses (s0 s : Shape) (t : Tm) : Shape :=
  { s with
    nums := s.nums ++ (s0.nums.filter fun (p, off, mw) => !s.nums.contains (p, off, mw) && t.uses (· == .cell p off mw))
    zeros := s.zeros ++ (s0.zeros.filter fun (p, mw) => !s.zeros.contains (p, mw) && t.uses (· == .first p)) }

def trim (f : Found) : Shape :=
  let used (q : Tm → Bool) : Bool := f.parts.any (·.uses q)
  { f.s with
    nums := (f.s.nums.filter fun (p, off, mw) => used fun t => t == .cell p off mw) ++
      ((f.s.kids.filter fun (_, p, off) => used fun t => t == .cell p off .x).map fun (_, p, off) => (p, off, .x)).toArray
    zeros := f.s.zeros.filter fun (p, _) => used fun t => t == .first p }

def Tm.text : Tm → String
  | .lit n => toString n
  | .arg i => s!"a{i}"
  | .sarg i => s!"max(a{i}, 0)"
  | .gap i j => s!"(a{i} - a{j})"
  | .cell p off mw => s!"p{p}[+{off}].{mw.bytes}"
  | .first p => s!"len0(p{p})"
  | .add a b => s!"{a.text} + {b.text}"
  | .sub a b => s!"({a.text} - {b.text})"
  | .mul (.lit k) (.arg i) => s!"{k}*a{i}"
  | .mul a b => s!"({a.text})*({b.text})"
  | .min a b => s!"min({a.text}, {b.text})"
  | .max a b => s!"max({a.text}, {b.text})"
  | .div a k => s!"({a.text})/{k}"
  | .up a k => s!"up({a.text}, {k})"
  | .ite o x y a b => s!"({x.text} {match o with | .eq => "=" | .le => "<="} {y.text} ? {a.text} : {b.text})"

def Base.text (l : List Base) : Base → String
  | .arg i => s!"a{i}"
  | .glob m => s!"g{m}"
  | .at p off => s!"*(p{p}+{off})"

def needText (f : Found) : String :=
  let bs := f.parts.map (·.base)
  "; ".intercalate (((f.parts.zip f.tight).zipIdx.filterMap fun ((p, t), k) =>
    match p.base with
    | .glob _ => none
    | _ =>
      let from_ := if p.back != .lit 0 then s!"-{p.back.text}" else p.off.text
      let one (what : String) (n : Tm) : List String := if n == .lit 0 then [] else [s!"{what} {n.text}"]
      let ws := one "read" p.rd ++ one "write" p.wr
      if ws.isEmpty then none else
        some s!"p{k}={p.base.text bs}{if from_ == "0" then "" else s!" from {from_}"}: {", ".intercalate ws}{if t then "" else " (may be too large)"}"))

end A64Safe.Need
