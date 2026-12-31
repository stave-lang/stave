import A64Safe.HeapRel

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.HeapRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Safe.Heap
open A64Safe.OutRow (R rnd below pick Mach byteAt readAt writeAt anyVal natOf valOf widOf mixH allEq)

inductive Reg1 where
  | buf (i : Nat)
  | obj (t : Nat) (r : Ref)
  | far (t i : Nat) (r : Ref)
  | blk (r : Ref)
  deriving DecidableEq, Repr

inductive Atom1 where
  | par (i : Nat)
  | off (i : Nat) (g : Reg1) (k : Nat)
  | neg (i : Nat)
  | up (i k : Nat)
  | src (j : Nat)
  | mul (i j : Nat)
  | gv (j : Nat) (r : Ref)
  | size (g : Reg1)
  deriving DecidableEq, Repr

instance : Inhabited Atom1 := ⟨.par 0⟩

structure Lin1 where
  ts : List (Nat × Atom1)
  c : Nat := 0
  deriving DecidableEq, Repr, Inhabited

inductive Fact1 where
  | eq (l r : Lin1)
  | le (l r : Lin1)
  | mod (l : Lin1) (k c : Nat)
  | own (r : Ref) (t : Nat) (null : Bool) (lv : Nat)
  | blk (r : Ref) (null : Bool) (n : Lin1) (pos : Bool)
  | alive
  | is (i j : Nat)
  | less (a b : Ref)
  | there (j : Nat)
  | twin (i j : Nat)
  | apart (i j : Nat)
  | full
  deriving DecidableEq, Repr

instance : Inhabited Fact1 := ⟨.full⟩

def Samp.ref (s : Samp) (r : Ref) : Option (BitVec 64) := refV s.c (envOf s.as.toList) r

def Samp.objAt (s : Samp) (t : Nat) (r : Ref) : Option Obj := (s.ref r).bind fun a => s.c.objs.find? fun o => o.a == a && o.t == t

def Samp.reg (w : Want) (s : Samp) : Reg1 → Option (BitVec 64 × Nat)
  | .buf i => (s.c.base[i]?).map fun p => (p, s.c.lens.getD i 0)
  | .obj t r => (s.objAt t r).map fun o => (o.a, (shapeAt w.shapes t).size)
  | .far t i r => (s.objAt t r).bind fun o => match (shapeAt w.shapes t).bufs[i]? with
    | some f => some (o.g f.j, lenV o.gs s.c.par f.len)
    | none => none
  | .blk r => (s.ref r).bind fun a => s.blks.find? (·.1 == a)

def Atom1.val? (w : Want) (s : Samp) : Atom1 → Option Nat
  | .par i => (s.as[i]?).map natOf
  | .off i g k => (s.reg w g).bind fun (p, _) => (s.as[i]?).map fun v => (BitVec.ofNat 64 (natOf v + k) - p).toNat
  | .neg i => (s.as[i]?).map fun v => (0#64 - BitVec.ofNat 64 (natOf v)).toNat
  | .up i k => (s.as[i]?).map fun v => (BitVec.ofNat 64 (natOf v + k)).toNat
  | .src j => s.c.par[j]?
  | .mul i j => (s.as[i]?).bind fun v => (s.c.par[j]?).map fun n => natOf v * n
  | .gv j r => (s.ref r).bind fun a => (s.c.objs.find? (·.a == a)).bind fun o => (o.gs.lookup j).map (·.toNat)
  | .size g => (s.reg w g).map (·.2)

def Atom1.val (w : Want) (s : Samp) (a : Atom1) : Nat := (a.val? w s).getD 0

def Lin1.val (w : Want) (s : Samp) (l : Lin1) : Nat := l.ts.foldl (fun n (k, a) => n + k * a.val w s) l.c

def Fact1.holds (w : Want) (s : Samp) : Fact1 → Bool
  | .eq l r => l.val w s == r.val w s
  | .le l r => l.val w s ≤ r.val w s
  | .mod l k m => l.val w s % k == m
  | .own r t null lv =>
    let top := if lv == 2 then s.L else if lv == 1 then s.A else s.c.top
    match s.ref r with
    | none => false
    | some a => (null && a == 0#64 && 0 < top) || s.c.objs.any fun o => o.a == a && o.t == t && o.rk < top
  | .blk r null n pos => match s.ref r with
    | none => false
    | some a => (null && a == 0#64) || (pos && n.val w s == 0) || s.blks.any fun (p, m) => p == a && m == n.val w s
  | .alive => s.A == s.c.top
  | .twin i j => (s.as[i]?).map natOf == (s.as[j]?).map natOf
  | .apart i j => match s.as[i]?, s.as[j]? with | some a, some b => natOf a == 0 || natOf a != natOf b | _, _ => false
  | .there j => match s.c.base[j]? with | some p => p != 0#64 | none => false
  | .less a b => match s.ref a, s.ref b with | some x, some y => s.c.rk x < s.c.rk y | _, _ => false
  | .is i j => (s.as[i]?).map natOf == (s.c.base[j]?).map (·.toNat)
  | .full => s.L == s.c.top

def maxVar : E → Nat
  | .lit _ => 0
  | .var _ i => i + 1
  | .bin _ a b | .mulh _ a b => max (maxVar a) (maxVar b)
  | .shi _ a _ | .not a | .low a | .sx a | .bit _ a => maxVar a

def Ref.vars : Ref → Nat
  | .at e => maxVar e
  | .cell _ r => Ref.vars r
  | _ => 0

def Ref.uses (i : Nat) : Ref → Bool
  | .at (.var _ j) => i == j
  | .at (.bin _ (.var _ j) _) => i == j
  | .cell _ r => Ref.uses i r
  | _ => false

def few {α : Type} (a : Array α) (n : Nat) : Array α := if a.size ≤ n then a else (Array.range n).filterMap fun i => a[i * a.size / n]?

def lvl (w : Want) (ss : Array Samp) (r : Ref) (t : Nat) (null : Bool) : List Fact1 :=
  ([2, 1, 0].map fun k => Fact1.own r t null k).find? (fun f => ss.all (f.holds w)) |>.toList

def sizeLins (w : Want) (np : Nat) : List Lin1 :=
  let ws := (w.args.zipIdx.filter fun (a, _) => a.2 == .word).map fun (_, j) => Atom1.src j
  let ats := ws ++ (List.range np).map Atom1.par
  let ks := ([1, 2, 4, 8, 12, 16, 24, 32, 40, 48] ++ w.shapes.map fun (x : Shape) => x.size).eraseDups
  ats.flatMap fun a => ks.map fun k => ⟨[(k, a)], 0⟩

def blkOf (w : Want) (np : Nat) (ss : Array Samp) (i : Nat) : List Fact1 := Id.run do
  let val (s : Samp) : BitVec 64 := BitVec.ofNat 64 (natOf (s.as[i]?.getD default))
  if ss.any fun s => widOf (s.as[i]?.getD default) != .x then return []
  let live := ss.filterMap fun s => (s.blks.find? (·.1 == val s)).map fun b => (s, b.2)
  let some (_, m0) := live[0]? | return []
  if !ss.all fun s => val s == 0#64 || s.blks.any (·.1 == val s) then
    if !ss.all fun s => val s == 0#64 || (val s).toNat ≥ 0x300000000000 then return []
  let null := ss.any fun s => val s == 0#64
  let r := Ref.at (.var .x i)
  let fits (n : Lin1) : Bool := live.all fun (s, m) => n.val w s == m
  let sizes := if live.all fun (_, m) => m == m0 then [Lin1.mk [] m0] else
    (sizeLins w np).filterMap fun l => do
      let (s, m) ← live[0]?
      let c := m - l.val w s
      if l.val w s ≤ m && c ≤ 4096 then some { l with c := c } else none
  let some n := sizes.find? fits | return []
  let f := Fact1.blk r null n false
  if ss.all (f.holds w) then return [f]
  let f := Fact1.blk r null n true
  return if ss.all (f.holds w) then [f] else []

def ownOf (w : Want) (ss : Array Samp) (i : Nat) : List Fact1 := Id.run do
  let val (s : Samp) : BitVec 64 := BitVec.ofNat 64 (natOf (s.as[i]?.getD default))
  let some s0 := ss.find? fun s => val s != 0#64 | return []
  if widOf (s0.as[i]?.getD default) != .x then return []
  let cands := s0.c.objs.toList.filterMap fun o => let d := (val s0 - o.a).toInt; if near d then some (d, o.t) else none
  let ok := cands.filter fun (d, t) => ss.all fun s => (d == 0 && val s == 0#64) || s.c.objs.any fun o => o.t == t && (val s - o.a).toInt == d
  match ok.mergeSort (fun a b => a.1.natAbs ≤ b.1.natAbs) with
  | (d, t) :: _ =>
    let null := d == 0 && ss.any fun s => val s == 0#64
    let r := Ref.at (shiftBy (.var .x i) d)
    return lvl w ss r t null
  | [] => return []

def isOf (w : Want) (ss : Array Samp) (i : Nat) : List Fact1 :=
  if ss.isEmpty || widOf ((ss[0]!).as[i]?.getD default) != .x then [] else
  let js := (List.range (w.args.length + w.globs.length)).filter fun j =>
    (match w.args[j]? with | some (_, k) => k.isPtr | none => true) && ss.all fun s => Fact1.holds w s (.is i j)
  match js with
  | [] => []
  | j :: _ => .is i j :: match w.args[j]? with
    | some (_, .blk ..) =>
      let l := w.lenOf j
      let f := Fact1.blk (.par j) (ss.any fun s => s.c.base[j]? == some 0#64) ⟨l.ps.map fun p => (p.1, .src p.2), l.c⟩ false
      if ss.all (f.holds w) then [f] else []
    | some (_, .obj t null) => lvl w ss (.par j) t (null && ss.any fun s => s.c.base[j]? == some 0#64)
    | _ => []

def regText (w : Want) (ss : Array Samp) (i : Nat) (self : Bool) (bases : List Nat := []) : Option Atom1 := Id.run do
  let val (s : Samp) : BitVec 64 := BitVec.ofNat 64 (natOf (s.as[i]?.getD default))
  let some s0 := ss.find? fun s => val s != 0#64 | return none
  if widOf (s0.as[i]?.getD default) != .x then return none
  let close (s : Samp) (g : Reg1) : Option Int := (s.reg w g).bind fun (p, m) => let d := (val s - p).toInt; if (d.natAbs < 2 ^ 23 || d ≥ 0 && d.toNat ≤ m) && p != 0#64 then some d else none
  let refs (a : BitVec 64) : List Ref := (refsOf w s0.c s0.as.size (envOf s0.as.toList) a).filter fun r => !Ref.uses i r
  let ptrs := (List.range (w.args.length + w.globs.length)).filter fun j => match w.args[j]? with | some (_, .buf ..) | some (_, .arr ..) => true | some _ => false | none => true
  let regs := (bases.filter (· != i)).map (fun j => Reg1.blk (.at (.var .x j))) ++ ptrs.map Reg1.buf ++
    ((s0.c.fars w.shapes).filter fun (_, _, p, _) => (val s0 - p).toInt.natAbs < 2 ^ 23).flatMap (fun (o, fi, _, _) => (refs o.a).map fun r => Reg1.far o.t fi r) ++
    (if self then [] else (s0.c.objs.toList.filter fun o => (val s0 - o.a).toInt.natAbs < 2 ^ 23).flatMap fun o => (refs o.a).map fun r => Reg1.obj o.t r)
  for g in regs do
    if ss.all fun s => (close s g).isSome then
      return some (.off i g ((ss.map fun s => (close s g).getD 0).foldl min 0).natAbs)
  return none

def numOf (w : Want) (ss : Array Samp) (i : Nat) : Atom1 :=
  let val (s : Samp) : Nat := natOf (s.as[i]?.getD default)
  let under := (ss.map val).filter (· ≥ 2 ^ 64 - 64)
  if ss.all (fun s => val s == 0 || val s ≥ 2 ^ 63) && ss.any (fun s => val s != 0) then .neg i
  else if !under.isEmpty && ss.all fun s => widOf (s.as[i]?.getD default) == .x && (val s < 2 ^ 63 || val s ≥ 2 ^ 64 - 64) then .up i (2 ^ 64 - under.foldl min (2 ^ 64))
  else .par i

def one1 (a : Atom1) (k : Nat := 1) : List (Nat × Atom1) := if k == 0 then [] else [(k, a)]

def mkEq1 (l r : List (Nat × Atom1)) (c : Int) : Fact1 :=
  if c ≥ 0 then .eq ⟨l, 0⟩ ⟨r, c.toNat⟩ else .eq ⟨l, (-c).toNat⟩ ⟨r, 0⟩

def ratio (x y : Array Int) : List (Nat × Nat) :=
  match (x.zip y).find? fun (a, b) => a != x[0]! && b != y[0]! with
  | none => []
  | some (a, b) =>
    let (p, q) := ((a - x[0]!).natAbs, (b - y[0]!).natAbs)
    let g := Nat.gcd p q
    if p / g ≤ 4096 && q / g ≤ 4096 then [(q / g, p / g)] else []

def guess1 (w : Want) (sizes : List Nat) (atoms srcs cnts muls : List Atom1) (first : Array Samp) (ss : Array Samp) : List Fact1 := Id.run do
  if ss.isEmpty then return []
  let mults : List Nat := (sizes ++ [1, 2, 4, 8]).eraseDups
  let col (a : Atom1) : Array Int := ss.map fun s => (a.val w s : Int)
  let cols := atoms.map fun a => (a, col a)
  let args' := srcs.map fun a => (a, col a)
  let ccols := cnts.map fun a => (a, col a)
  let zip (x y : Array Int) (f : Int → Int → Int) : Array Int := (x.zip y).map fun (a, b) => f a b
  let mut out : List Fact1 := []
  let mut fixed : List Atom1 := []
  for (a, x) in cols do
    if let some c := allEq x then
      out := out ++ [.eq ⟨one1 a, 0⟩ ⟨[], c.toNat⟩]
      fixed := a :: fixed
    else
      let mut hit := false
      for (n, y) in args' do
        for g in mults do
          if !hit then
            if let some c := allEq (zip x y fun a b => a - (g : Int) * b) then
              if c.natAbs ≤ 4096 && (g == 1 || cnts.contains n) then
                out := out ++ [mkEq1 (one1 a) (one1 n g) c]
                hit := true
      if hit then fixed := a :: fixed
  let free := cols.filter fun (a, _) => !fixed.contains a
  let mut rest := free
  let coefs : List (Nat × Nat) := [(1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (1, 8), (8, 1), (1, 16), (16, 1), (2, 4), (4, 2), (4, 8), (8, 4), (1, 12), (1, 24), (1, 32), (12, 1), (24, 1)]
  while true do
    match rest with
    | [] => break
    | (a, x) :: t =>
      rest := t
      for (b, y) in t do
        let mut hit := false
        for (ka, kb) in coefs ++ ratio x y do
          if !hit then
            if let some c := allEq (zip x y fun a b => (ka : Int) * a - (kb : Int) * b) then
              if c.natAbs ≤ 4096 then
                out := out ++ [mkEq1 (one1 a ka) (one1 b kb) c]
                hit := true
          if !hit then
            for (n, z) in ccols do
              for g in mults do
                if !hit then
                  if let some c := allEq (zip (zip x y fun a b => (ka : Int) * a + (kb : Int) * b) z fun s n => s - (g : Int) * n) then
                    if c.natAbs ≤ 4096 then
                      out := out ++ [mkEq1 (one1 a ka ++ one1 b kb) (one1 n g) c]
                      hit := true
                  if !hit then
                    if let some c := allEq (zip (zip x y fun a b => (ka : Int) * a - (kb : Int) * b) z fun s n => s - (g : Int) * n) then
                      if c.natAbs ≤ 4096 then
                        out := out ++ [mkEq1 (one1 a ka) (one1 b kb ++ one1 n g) c]
                        hit := true
          if !hit then
            if let some c := allEq (zip x y fun a b => (ka : Int) * a + (kb : Int) * b) then
              if c.natAbs ≤ 4096 then
                out := out ++ [mkEq1 (one1 a ka ++ one1 b kb) [] c]
                hit := true
  let words := args'.filter fun (a, x) => !cnts.contains a && (allEq x).isNone
  let vars := free ++ ccols ++ words ++ (muls.filter fun a => match a with | .mul i _ => free.any fun f => f.1 == .par i | _ => false).map fun a => (a, col a)
  if free.length ≥ 2 || !words.isEmpty || vars.length > free.length + ccols.length then
    let rows := (Array.range ss.size).map fun i => (vars.map fun (_, x) => x[i]!).toArray.push 1
    let rel := OutRow.relations (((List.range vars.length).map fun i => some (OutRow.Atom.par i)).toArray.push none) rows
    let back (l : OutRow.Lin) : Lin1 := ⟨l.ts.filterMap fun (k, a) => match a with | .par i => (vars[i]?).map fun v => (k, v.1) | _ => none, l.c⟩
    out := out ++ rel.filterMap fun f => match f with
      | .eq l r =>
        let (l, r) := (back l, back r)
        if (l.ts ++ r.ts).any (fun (_, a) => !srcs.contains a) && (l.ts ++ r.ts).length ≥ 2 then some (.eq l r) else none
      | _ => none
  let low (x : Array Int) : Int := x.foldl min (x[0]!)
  let high (x : Array Int) : Int := x.foldl max (x[0]!)
  for (n, z) in ccols do
    let lo := low z
    if lo ≥ 1 && lo ≤ 64 then out := out ++ [.le ⟨[], lo.toNat⟩ ⟨one1 n, 0⟩]
    let gs := z.foldl (fun g v => Nat.gcd g (v - z[0]!).natAbs) 0
    for m in [16, 8, 4, 2] do
      if gs % m == 0 && gs != 0 then
        out := out ++ [.mod ⟨one1 n, 0⟩ m ((z[0]!).toNat % m)]
        break
  let novel (f : Fact1) : Bool := first.any fun s => !f.holds w s
  for (n, y) in args' do
    let hi := (high y).toNat
    if (w.lits.contains hi || w.lits.contains (hi + 1)) && novel (.le ⟨one1 n, 0⟩ ⟨[], hi⟩) then out := out ++ [.le ⟨one1 n, 0⟩ ⟨[], hi⟩]
    for (m, z) in args' do
      let d := low (zip y z fun a b => b - a)
      if n != m && d ≥ 0 && d ≤ 64 && novel (.le ⟨one1 n, d.toNat⟩ ⟨one1 m, 0⟩) then out := out ++ [.le ⟨one1 n, d.toNat⟩ ⟨one1 m, 0⟩]
  for (a, x) in free do
    for (n, z) in ccols do
      for g in mults do
        let d := low (zip x z fun a n => (g : Int) * n - a)
        if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one1 a, d.toNat⟩ ⟨one1 n g, 0⟩]
        let d := low (zip x z fun a n => a - (g : Int) * n)
        if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one1 n g, d.toNat⟩ ⟨one1 a, 0⟩]
        let u := high (zip x z fun a n => (g : Int) * n - a)
        if u > 0 && [1, 3, 7, 15, 31, 63].any (fun k => (g : Int) * k == u) && high z ≥ 16 then out := out ++ [.le ⟨one1 n g, 0⟩ ⟨one1 a, u.toNat⟩]
    let lo := low x
    if lo ≥ 1 && lo ≤ 64 then out := out ++ [.le ⟨[], lo.toNat⟩ ⟨one1 a, 0⟩]
    let hi := high x
    let few := (ss.zip x).filterMap fun (s, v) => if (cnts.all fun j => j.val w s ≤ 10) then some v else none
    if hi ≤ 4096 && (cnts.isEmpty || few.any (· == hi)) then out := out ++ [.le ⟨one1 a, 0⟩ ⟨[], hi.toNat⟩]
    let gs := x.foldl (fun g v => Nat.gcd g (v - x[0]!).natAbs) 0
    for ms in [sizes, [64, 32, 16, 8, 4, 2]] do
      for m in ms do
        if m > 1 && gs % m == 0 && gs != 0 then
          out := out ++ [.mod ⟨one1 a, 0⟩ m ((x[0]!).toNat % m)]
          break
  for (a, x) in free do
    for (b, y) in free do
      if a != b then
        let d := low (zip x y fun a b => b - a)
        if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one1 a, d.toNat⟩ ⟨one1 b, 0⟩]
  return out.eraseDups

def apartsOf (w : Want) (ss : Array Samp) (owns : List (Nat × List Fact1)) : List Fact1 :=
  let solid := owns.filterMap fun (i, o) => (o.findSome? fun f => match f with | .blk _ _ n false => some n | _ => none).bind fun n =>
    if ss.all fun s => 0 < n.val w s then some (i, o.any fun f => match f with | .is .. => true | _ => false) else none
  solid.flatMap fun (i, a) => (solid.filter fun (j, b) => i < j && !(a && b) && ss.all fun s => (Fact1.apart i j).holds w s).map fun (j, _) => Fact1.apart i j

def anyFree (l : OLifted) : Bool := l.blocks.any fun b => b.moves.any fun m => match m with | .deal _ _ D _ _ => D.frees.isSome | _ => false

structure Study1 where
  w : Want
  l : OLifted
  seen : Array (Array Samp)
  atoms : Array (List Atom1)
  facts : Array (List Fact1)
  notes : Std.HashMap Nat (Note × Keep)
  missing : List Nat := []

def noteRef : Note → List Ref
  | .obj _ r _ | .far _ _ r | .new r | .any _ r _ _ _ _ => [r]
  | .buf _ => []

def subRefs : Ref → List Ref
  | .cell j r => .cell j r :: subRefs r
  | r => [r]

def refsAt (w : Want) (np : Nat) (ss : Array Samp) (rs : List Ref) : List Fact1 :=
  ((rs.flatMap subRefs).eraseDups.filter fun r => Ref.vars r ≤ np && match r with | .cell .. => true | _ => false).filterMap fun r => do
    let s0 ← ss[0]?
    let a ← ss.findSome? fun s => match s.ref r with | some a => if a != 0#64 then some (s, a) else none | none => none
    let o ← a.1.c.objs.find? (·.a == a.2)
    let null := ss.any fun s => s.ref r == some 0#64
    (lvl w ss r o.t null).head?

def gvs (w : Want) (np : Nat) (ss : Array Samp) (own : List Fact1) : List Atom1 :=
  let pars := w.args.zipIdx.filterMap fun ((_, k), j) => match k with | .obj t false => some (Ref.par j, t) | _ => none
  let refs := pars ++ own.filterMap fun f => match f with | .own r t false _ => some (r, t) | _ => none
  let cands := refs.flatMap fun (r, t) => (countGhosts (shapeAt w.shapes t)).eraseDups.map fun j => Atom1.gv j r
  let same (a b : Atom1) : Bool := ss.all fun s => a.val w s == b.val w s
  cands.foldl (fun out a => if out.any (same a) then out else out ++ [a]) []

def begin (w : Want) (l : OLifted) (seen : Seen1) : Study1 := Id.run do
  let mut notes : Std.HashMap Nat (Note × Keep) := {}
  let mut missing : List Nat := []
  for (id, evs) in seen.evs.toList do
    match noteFor w evs with
    | some nt => notes := notes.insert id (if (evs[0]?.map (·.2.st)).getD false then keepFor w evs nt else (nt, .safe))
    | none => missing := id :: missing
  let sizes := ((w.shapes.map (·.size)) ++ (w.shapes.flatMap fun s => s.bufs.flatMap fun f => f.len.ts.map (·.1)) ++
    w.args.filterMap fun (_, k) => k.len?.map (·.m)).filter (· > 0) |>.eraseDups
  let mut facts := #[]
  let mut atoms := #[]
  for h in List.range l.blocks.length do
    let np := (l.o.u.heads[h]?.map (·.params.length)).getD 0
    let ss := few (seen.heads[h]!) 1000
    if h == 0 || ss.isEmpty then
      facts := facts.push [.full, .alive]
      atoms := atoms.push []
    else
      let used := (notes.toList.filter fun (id, _) => id / 1000 == h).flatMap fun (_, nt, _) => noteRef nt
      let owns := (List.range np).map fun i => (i, match isOf w ss i with | [] => (match blkOf w np ss i with | [] => ownOf w ss i | l => l) | l => l)
      let bases := owns.filterMap fun (i, o) => if o.any (fun f => match f with | .blk .. => true | _ => false) then some i else none
      let nums := owns.map fun (i, o) => (regText w ss i (!o.isEmpty) bases).getD (numOf w ss i)
      let nums := (nums.zip owns).filterMap fun (a, i, o) => if o.isEmpty then some a else match a, o with | _, .is .. :: _ => none | _, .blk .. :: _ => none | .off .., _ => some a | _, _ => none
      let inAtoms := nums.flatMap fun a => match a with | .off _ (.far _ _ r) _ | .off _ (.obj _ r) _ => [r] | _ => []
      let own := (owns.flatMap (·.2))
      let own := (own ++ refsAt w np ss (used ++ inAtoms)).eraseDups
      let gv := gvs w np ss own
      let words := (w.args.zipIdx.filter fun (a, _) => a.2 == .word).map fun (_, j) => Atom1.src j
      let lens := (w.ghosts.zipIdx.filter fun (j, _) => match (w.args[j]?).bind (·.2.len?) with | some l => !l.as.isEmpty | none => true).map fun (_, k) => Atom1.src (w.args.length + k)
      let cnts := (w.counts.map Atom1.src) ++ lens ++ gv
      let prods := (w.args.flatMap fun (_, k) => match k.len? with | some l => if l.as.length > 1 then l.as.map (·.1) else [] | none => []).eraseDups
      let muls := nums.flatMap fun a => match a with | .par i => prods.map fun j => Atom1.mul i j | _ => []
      let num := guess1 w sizes nums (words ++ lens ++ gv) cnts muls (few (seen.heads[0]!) 600) ss
      let full := (if ss.all fun s => s.L == s.c.top then [Fact1.full] else []) ++ (if ss.all fun s => s.A == s.c.top then [Fact1.alive] else [])
      let reps := own.filterMap fun f => match f with | .own r _ _ _ => some r | _ => none
      let falls := if !w.shapes.any (·.heap) then [] else reps.flatMap fun a => (reps.filter fun b => a != b && ss.all fun s => (Fact1.less a b).holds w s).map fun b => Fact1.less a b
      let there := (w.args.zipIdx.filter fun ((_, k), j) => (match k with | .buf _ null => null | _ => false) && ss.all fun s => s.c.base[j]? != some 0#64).map fun (_, j) => Fact1.there j
      let held := (owns.filter fun (_, o) => match o with | [] | .is .. :: _ => false | _ => true).map (·.1)
      let twins := held.flatMap fun i => (held.filter fun j => i < j && ss.all fun s => (s.as[i]?).map natOf == (s.as[j]?).map natOf).take 1 |>.map fun j => Fact1.twin i j
      let aparts := if anyFree l then apartsOf w ss owns else []
      facts := facts.push (full ++ own ++ twins ++ aparts ++ falls ++ there ++ num)
      atoms := atoms.push nums
  return ⟨w, l, seen.heads, atoms, facts, notes, missing⟩

def setAtom1 (w : Want) (s : Samp) (a : Atom1) (v : Nat) : Samp :=
  let put (i : Nat) (x : BitVec 64) : Samp := { s with as := s.as.set! i (valOf (widOf (s.as[i]?.getD default)) x.toNat) }
  match a with
  | .par i => put i (BitVec.ofNat 64 v)
  | .off i g k => match s.reg w g with | some (p, _) => put i (p + BitVec.ofNat 64 v - BitVec.ofNat 64 k) | none => s
  | .neg i => put i (0#64 - BitVec.ofNat 64 v)
  | .up i k => put i (BitVec.ofNat 64 v - BitVec.ofNat 64 k)
  | _ => s

def Atom1.idx : Atom1 → Option Nat
  | .par i | .off i _ _ | .neg i | .up i _ => some i
  | _ => none

def solve1 (w : Want) (s : Samp) (f : Fact1) (not_ : List Nat) : R Samp := do
  match f with
  | .eq l r =>
    if l.val w s == r.val w s then return s
    let opts := (l.ts.map fun t => (t, true)) ++ (r.ts.map fun t => (t, false))
    let opts := (opts.filter fun ((_, a), _) => match a.idx with | some i => !not_.contains i | none => false).toArray
    if opts.isEmpty then return s
    let ((k, a), left) := opts[← below opts.size]!
    let cur : Int := k * a.val w s
    let d : Int := (r.val w s : Int) - l.val w s
    let want : Int := if left then cur + d else cur - d
    if want < 0 || want % k != 0 then return s
    return setAtom1 w s a (want / k).toNat
  | _ => return s

def countOf (w : Want) (s : Samp) (a : Atom1) : Nat :=
  match a with
  | .off _ g _ => ((s.reg w g).map (·.2)).getD 5
  | _ => match w.counts.head? with | some j => natOf (s.c.as[j]?.getD default) | none => 5

def newVal1 (w : Want) (s : Samp) (a : Atom1) : R Nat := do
  let cur := a.val w s
  let n := countOf w s a
  match ← below 9 with
  | 8 => return 0
  | 0 => return cur + (← pick #[1, 2, 3, 4, 8, 16])
  | 1 => return cur - (← pick #[1, 2, 3, 4, 8, 16])
  | 2 => return (← pick #[1, 1, 2, 4, 8]) * n - (← below 9)
  | 3 => return n + (← below 9)
  | 4 => below (n + 8)
  | 5 => if (← below 2) == 0 then below 40 else return cur + 2 ^ 32
  | 6 => return ((← below 4) + 1) * n
  | _ => anyVal 64

def gen1 (st : Study1) (h : Nat) (fs : List Fact1) : R (Option Samp) := do
  let pool := st.seen[h]!
  if pool.isEmpty then return none
  if h == 0 && (← below 2) == 0 then return some (← fresh st.w)
  for _ in [0:16] do
    let mut s ← pick pool
    if h == 0 then return some s
    let ats := (st.atoms[h]!).toArray
    if !ats.isEmpty then
      let mut hit : List Nat := []
      for _ in [0:← below 4] do
        let a ← pick ats
        s := setAtom1 st.w s a (← newVal1 st.w s a)
        hit := (a.idx.getD 0) :: hit
      let les := (fs.filterMap fun f => match f with | .le l r => some (Fact1.eq l r) | _ => none).toArray
      if !les.isEmpty then
        for _ in [0:← below 3] do s ← solve1 st.w s (← pick les) []
      for _ in [0:3] do
        for f in fs do
          if !f.holds st.w s then s ← solve1 st.w s f hit
    if fs.all (·.holds st.w s) then return some s
  return none

def weaker1 (w : Want) (s : Samp) : Fact1 → Option Fact1
  | .le ⟨ts, k⟩ r =>
    let l := (Lin1.mk ts 0).val w s
    let v := r.val w s
    if l ≤ v && v < l + k && (!ts.isEmpty || l < v) then some (.le ⟨ts, v - l⟩ r) else none
  | .own r t null lv =>
    let less := (List.range lv).reverse.map fun k => Fact1.own r t null k
    let more := if null then [] else (List.range (lv + 1)).reverse.map fun k => Fact1.own r t true k
    (less ++ more).find? (·.holds w s)
  | .blk r null n false => let f := Fact1.blk r null n true; if f.holds w s then some f else none
  | _ => none

def scramble (S : List Shape) (c : Cx1) (L : Nat) (q : Mach) : R Mach := do
  let mut q := q
  for o in c.objs do
    if o.rk ≥ L then
      for (f, cl) in (shapeAt S o.t).cells do
        let v ← anyVal (8 * cl.bytes)
        q := writeAt q (match cl with | .val mw _ => mw | _ => .x) (o.a + BitVec.ofNat 64 f) (BitVec.ofNat 64 v)
  return q

structure Trial1 where
  src : Samp
  bad : Option Evt := none
  lost : List (Nat × Fact1 × Option Fact1) := []
  to : Option (Nat × Samp) := none
  evs : Array Evt := #[]

def trial1 (st : Study1) (facts : Array (List Fact1)) (h : Nat) (fs : List Fact1) (s0 : Option Samp := none) : R (Option Trial1) := do
  let some s ← (match s0 with | some s => pure (some s) | none => gen1 st h fs) | return none
  let q ← scramble st.w.shapes s.c s.L (startMem s.c (← rnd) st.w.lits)
  let go (q : Mach) := goBlk1 st.w.shapes s.c h true st.l.o.u.sig.ret st.l.blocks.toArray[h]! s.as.toList { q := q, L := s.L, A := s.A, blks := s.blks, skew := true }
  let (x, r) ← go q
  let (x, r) ← if (r.evs.all fun e => e.st || e.sp) || (← below 3) == 0 then pure (x, r) else go (← edged st.w s.c s.L r.evs q)
  if !r.odd.isEmpty then return none
  let bad := r.evs.find? fun e => match st.notes[e.id]? with
    | some (nt, _) => !noteFits st.w s.c e nt
    | none => true
  let new := r.evs.filter fun e => !st.notes.contains e.id
  match x with
  | .jump lp =>
    let d : Samp := ⟨s.c, lp.as.toArray, r.L, r.A, r.blks⟩
    let lost := (facts[lp.h]!.filter fun f => !f.holds st.w d).map fun f => (lp.h, f, weaker1 st.w d f)
    return some ⟨s, bad, lost, some (lp.h, d), new⟩
  | _ => return some ⟨s, bad, [], none, new⟩

def fits1 (st : Study1) (facts : Array (List Fact1)) (h : Nat) (fs : List Fact1) (n : Nat) : R Bool := do
  let mut met := 0
  for _ in [0:n] do
    match ← trial1 st facts h fs with
    | none => pure ()
    | some t =>
      met := met + 1
      if t.bad.isSome || !t.lost.isEmpty then return false
  return met * 10 ≥ n

def rank1 : Fact1 → Nat
  | .le ⟨[], 1⟩ ⟨[(1, .par _)], 0⟩ => 9
  | .le ⟨[(1, .par _)], 1⟩ ⟨[(1, .src _)], 0⟩ => 9
  | .le ⟨_ :: _, _⟩ ⟨[(_, .src _)], _⟩ => 5
  | .le ⟨_ :: _, _⟩ ⟨[(_, .gv _ _)], _⟩ => 5
  | .le ⟨[], _⟩ ⟨[(_, .src _)], _⟩ => 0
  | .le ⟨[], _⟩ _ => 4
  | .le _ ⟨[], _⟩ => 3
  | .le ⟨[(_, .src _)], _⟩ _ => 1
  | .le _ _ => 2
  | .mod ⟨[(_, .src _)], _⟩ _ _ => 1
  | .mod _ _ _ => 9
  | .eq _ ⟨[], _⟩ => 7
  | .eq _ _ => 6
  | _ => 9

def inArr (w : Want) (f : Fact1) : Bool :=
  let hit (l : Lin1) := l.ts.any fun (_, a) => match a with
    | .off _ (.buf j) _ => match w.args[j]? with | some (_, .arr ..) => true | _ => false
    | _ => false
  match f with | .eq l r | .le l r => hit l || hit r | .mod l _ _ => hit l | _ => false

def known1 (f : Fact1) : Bool :=
  let only (l : Lin1) := l.ts.all fun (_, a) => match a with | .src _ => true | _ => false
  match f with
  | .eq l r | .le l r => only l && only r
  | .mod l _ _ => only l
  | _ => false

structure Plans where
  st : Study1
  wide : Study1
  kept : Study1
  weak : List Nat

def study2 (st0 : Study1) (rounds tries : Nat) : R Plans := do
  let mut st := st0
  let hs := List.range st.l.blocks.length
  for _ in [0:rounds] do
    let mut any := false
    for h in hs do
      for _ in [0:tries] do
        if let some t ← trial1 st st.facts h st.facts[h]! then
          if !t.lost.isEmpty then
            any := true
            st := { st with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) st.facts }
    if !any then break
  for _ in [0:12] do
    let mut any := false
    for h in hs do
      for _ in [0:min 900 (max 150 (16000 / max hs.length 1))] do
        if let some t ← trial1 st st.facts h st.facts[h]! then
          if !t.lost.isEmpty then
            any := true
            st := { st with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) st.facts }
    if !any then break
  let mut lack : Std.HashMap Nat (Array (Cx1 × Evt)) := {}
  for h in hs do
    for _ in [0:300] do
      if let some t ← trial1 st st.facts h st.facts[h]! then
        for e in t.evs do lack := lack.insert e.id ((lack.getD e.id #[]).push (t.src.c, e))
  for (id, evs) in lack.toList do
    if let some nt := noteFor st.w evs then
      st := { st with notes := st.notes.insert id (if (evs[0]?.map (·.2.st)).getD false then keepFor st.w evs nt else (nt, .safe)) }
  let mut weak : List Nat := []
  for h in hs do
    for _ in [0:tries] do
      if let some t ← trial1 st st.facts h st.facts[h]! then
        if let some e := t.bad then if !weak.contains e.pc then weak := weak ++ [e.pc]
  let mut wide := st
  let all := st
  if weak.isEmpty then
    for (round, hi) in [(0, 3), (1, 8), (2, 8)] do
      for h in hs do
        for r in [0:hi] do
          if round > 0 || r == 2 then
            for f in st.facts[h]! do
              if rank1 f == r && !inArr st.w f then
                let fs := st.facts[h]!.filter (· != f)
                if ← fits1 st (st.facts.set! h fs) h fs 1200 then st := { st with facts := st.facts.set! h fs }
      if round == 0 then wide := st
  let kept := { wide with facts := (Array.range wide.facts.size).map fun h => wide.facts[h]! ++ (all.facts[h]!.filter fun f => known1 f && !wide.facts[h]!.contains f) }
  return ⟨st, wide, kept, weak⟩

inductive Mes1 where
  | const (n : Nat)
  | diff (a b : Lin1)
  | rank (r : Ref)
  deriving DecidableEq, Repr

instance : Inhabited Mes1 := ⟨.const 0⟩

def Mes1.val (w : Want) (s : Samp) : Mes1 → Nat
  | .const n => n
  | .diff a b => a.val w s - b.val w s
  | .rank r => ((s.ref r).map s.c.rk).getD 0

def mesCands (st : Study1) (guess : Bool) (h : Nat) : Array Mes1 := Id.run do
  let w := st.w
  let own := st.facts[h]!.filterMap fun f => match f with | .own r _ _ _ => some (Mes1.rank r) | _ => none
  let ats := st.atoms[h]!
  let one (a : Atom1) (k : Nat := 1) : Lin1 := ⟨[(k, a)], 0⟩
  let gv := (st.facts[h]!.flatMap fun f => match f with | .eq l r | .le l r => (l.ts ++ r.ts).map (·.2) | _ => []).filter fun a => match a with | .gv .. | .src _ => true | _ => false
  let cnts := ((w.counts.map Atom1.src) ++ (List.range w.ghosts.length).map (fun k => Atom1.src (w.args.length + k)) ++ gv).eraseDups
  let words := ((w.args.zipIdx.filter fun (a, _) => a.2 == .word).map fun (_, j) => Atom1.src j)
  let caps := st.facts[h]!.filterMap fun f => match f with | .le ⟨[(1, a)], d⟩ ⟨[], c⟩ => some (Mes1.diff ⟨[], c + d⟩ (one a)) | _ => none
  let sizes : List Nat := ((w.shapes.map (·.size)) ++ (w.shapes.flatMap fun s => s.bufs.flatMap fun f => f.len.ts.map (·.1)) ++ w.args.filterMap fun (_, k) => k.len?.map (·.m)).filter (· > 0)
  let ks : List Nat := ([1, 2, 4, 8] ++ sizes).eraseDups
  let mut out : List Mes1 := own ++ caps
  for a in ats do
    out := out ++ [.diff (one a) ⟨[], 0⟩]
    if let .off _ g _ := a then
      let blk := if let .blk r := g then st.facts[h]!.findSome? fun f => match f with | .blk r' _ n _ => if r' == r then some n else none | _ => none else none
      out := out ++ match g, blk with | _, some n => [.diff n (one a)] | .blk _, _ => [] | _, _ => [.diff (one (.size g)) (one a)]
  for a in ats do
    for n in (cnts ++ words).eraseDups do
      for g in ks do out := out ++ [.diff (one n g) (one a)]
  for a in ats do
    for b in ats do
      if a != b then out := out ++ [.diff (one a) (one b)]
  if !guess then return out.toArray
  for a in ats do
    let hi := (few st.seen[h]! 300).foldl (fun m s => max m (a.val w s)) 0
    if hi ≤ 65536 then out := out ++ [.diff ⟨[], hi + 1⟩ (one a)]
  return out.toArray

abbrev Edge1 := (Nat × Nat) × Array (Samp × Samp)

def joined (es : List Edge1) (a b : Nat) : Bool := Id.run do
  let mut on := [a]
  for _ in es do
    for ((x, y), _) in es do
      if on.contains x && !on.contains y then on := y :: on
  return on.contains b && (a != b || es.any fun ((x, y), _) => x == a && y == a)

def comps (hs : List Nat) (es : List Edge1) : List (List Nat) := Id.run do
  let reach (a b : Nat) : Bool := a == b || joined es a b
  let mut left := hs
  let mut out : List (List Nat) := []
  for _ in hs do
    match left with
    | [] => break
    | h :: _ =>
      let c := left.filter fun x => reach h x && reach x h
      out := out ++ [c]
      left := left.filter fun x => !c.contains x
  let mut sorted : List (List Nat) := []
  let mut rest := out
  for _ in out do
    match rest.find? fun c => rest.all fun d => d == c || !(c.any fun x => d.any fun y => joined es x y) with
    | some c =>
      sorted := sorted ++ [c]
      rest := rest.filter (· != c)
    | none => break
  return sorted ++ rest

def oneRound (w : Want) (cands : Nat → Array Mes1) (es : List Edge1) : Option ((Nat → Mes1) × List Edge1) := Id.run do
  let tab := es.map fun ((h, h'), l) =>
    let l := few l 500
    ((h, h'), (cands h).map (fun (m : Mes1) => l.map fun (t : Samp × Samp) => m.val w t.1), (cands h').map fun (m : Mes1) => l.map fun (t : Samp × Samp) => m.val w t.2)
  let rel (sv dv : Array (Array Nat)) (c c' : Nat) : Nat := Id.run do
    let x := sv[c]!
    let y := dv[c']!
    let mut strict := true
    for k in [0:x.size] do
      if y[k]! > x[k]! then return 0
      if y[k]! == x[k]! then strict := false
    return if strict then 2 else 1
  let hs := (es.flatMap fun ((a, b), _) => [a, b]).eraseDups
  for ((h, h'), sv, dv) in tab do
    for c in [0:(cands h).size] do
      let more := if h == h' then [c] else List.range (cands h').size
      for c' in more do
        if rel sv dv c c' == 2 then
          let mut asg : List (Nat × Nat) := if h == h' then [(h, c)] else [(h, c), (h', c')]
          let mut ok := true
          let okWith (asg : List (Nat × Nat)) : Bool := tab.all fun ((a, b), s, d) =>
            match asg.lookup a, asg.lookup b with
            | some x, some y => rel s d x y ≥ 1
            | _, _ => true
          if !okWith asg then continue
          for _ in hs do
            for x in hs do
              if ok && (asg.lookup x).isNone && es.any fun ((a, b), _) => (a == x && (asg.lookup b).isSome) || (b == x && (asg.lookup a).isSome) then
                match (List.range (cands x).size).find? fun k => okWith ((x, k) :: asg) with
                | some k => asg := (x, k) :: asg
                | none => ok := false
          if ok then
            let left := (es.zip tab).filterMap fun (e, ((a, b), s, d)) => match asg.lookup a, asg.lookup b with
              | some x, some y => if rel s d x y == 2 then none else some e
              | _, _ => some e
            let f (x : Nat) : Mes1 := match asg.lookup x with | some k => (cands x)[k]! | none => .const 0
            return some (f, left)
  return none

def findMesIn (st : Study1) (guess : Bool) (trans : List Edge1) : Option (Array (List Mes1)) := Id.run do
  let hs := List.range st.l.blocks.length
  let tabs := (hs.map (mesCands st guess)).toArray
  let mut out : Array (List Mes1) := (hs.map fun _ => []).toArray
  let mut es := trans
  for _ in [0:8] do
    let cs := comps hs es
    let at_ (h : Nat) : Nat := (cs.findIdx? (·.contains h)).getD 0
    if es.any fun ((a, b), _) => at_ a != at_ b then out := hs.foldl (fun o h => o.modify h fun l => l ++ [.const (at_ h)]) out
    es := es.filter fun ((a, b), _) => at_ a == at_ b
    if es.isEmpty then return some (if out.all (·.isEmpty) then out.map fun _ => [.const 0] else out)
    match oneRound st.w (fun h => tabs[h]!) es with
    | none => return none
    | some (f, left) =>
      out := hs.foldl (fun o h => o.modify h fun l => l ++ [f h]) out
      es := left
  return none

def findMes (st : Study1) (trans : List Edge1) : Option (Array (List Mes1)) := (findMesIn st false trans).or (findMesIn st true trans)

end A64Safe.HeapRow
