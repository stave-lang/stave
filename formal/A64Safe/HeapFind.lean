import A64Safe.OutText
import A64Safe.OutPick
import A64Safe.HeapEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.HeapRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Safe.Heap
open A64Safe.OutRow (R rnd below pick Mach byteAt readAt writeAt anyVal natOf valOf widOf mixH dealValue Prov ProvEnv provOf provE provRhs)

structure LenA where
  m : Nat := 0
  as : List (Nat × Bool) := []
  c : Nat := 0
  deriving DecidableEq, Repr, Inhabited

inductive Kind where
  | word
  | flt
  | buf (l : LenA) (null : Bool)
  | obj (t : Nat) (null : Bool)
  | arr (t : Nat) (l : LenA)
  | blk (l : LenA) (null : Bool)
  deriving DecidableEq, Repr, Inhabited

def Kind.isPtr : Kind → Bool
  | .buf _ _ | .obj _ _ | .arr _ _ | .blk _ _ => true
  | _ => false

structure Want where
  args : List (Width × Kind)
  shapes : List Shape
  globs : List Nat := []
  sizes : List Nat := []
  empties : List Nat := []
  datas : List (Nat × List (BitVec 8)) := []
  lits : Array Nat := #[]
  deriving Inhabited

def Kind.ghost : Kind → Bool
  | .buf l null | .blk l null => null || l.as.length > 1 || l.as.any (·.2)
  | .arr _ l => l.as.length > 1 || l.as.any (·.2)
  | _ => false

def Kind.len? : Kind → Option LenA
  | .buf l _ | .blk l _ => some l
  | .arr _ l => some l
  | _ => none

def Want.ghosts (w : Want) : List Nat := (w.args.zipIdx.filter fun (a, _) => a.2.ghost).map (·.2)

def Want.lenOf (w : Want) (j : Nat) : Len :=
  match w.args[j]? with
  | some (_, k) =>
    if k.ghost then ⟨0, [], [(1, w.args.length + w.ghosts.idxOf j)]⟩
    else match k.len? with
      | some l => ⟨l.c, [], l.as.map fun a => (l.m, a.1)⟩
      | none => ⟨0, [], []⟩
  | none => ⟨w.globs.getD (j - w.args.length) 0, [], []⟩

def Want.bufIds (w : Want) : List Nat :=
  ((w.args.zipIdx.filter fun (a, _) => match a.2 with | .buf .. => true | _ => false).map (·.2)) ++ (List.range w.globs.length).map (w.args.length + ·)

structure Obj where
  t : Nat
  a : BitVec 64
  rk : Nat
  gs : List (Nat × BitVec 64)
  deriving Inhabited

structure Cx1 where
  as : Array Val
  par : Array Nat
  base : Array (BitVec 64)
  lens : Array Nat
  objs : Array Obj
  init : Array (MemWidth × BitVec 64 × BitVec 64)
  top : Nat
  fixed : List (MemWidth × BitVec 64 × BitVec 64) := []
  blks : List (BitVec 64 × Nat) := []
  deriving Inhabited

structure Bld where
  objs : Array Obj := #[]
  init : Array (MemWidth × BitVec 64 × BitVec 64) := #[]
  next : Nat := 0
  deriving Inhabited

abbrev B1 := StateT Bld R

def spot : B1 (BitVec 64) := do
  let b ← get
  set { b with next := b.next + 1 }
  return BitVec.ofNat 64 (0x200000000000 + b.next * 0x1000000 + 16 * (← (below 4096 : R Nat)))

def Obj.g (o : Obj) (j : Nat) : BitVec 64 := (o.gs.lookup j).getD 0#64

def lenV (gs : List (Nat × BitVec 64)) (par : Array Nat) (l : Len) : Nat :=
  l.c + (l.ts.map fun p => p.1 * ((gs.lookup p.2).getD 0#64).toNat).sum + (l.ps.map fun p => p.1 * par.getD p.2 0).sum

def countGhosts (s : Shape) : List Nat := s.bufs.flatMap fun f => f.len.ts.map (·.2)

def grow (S : List Shape) (par : Array Nat) (lvl : Nat) : Nat → Nat → B1 (BitVec 64)
  | 0, _ => return 0#64
  | fuel + 1, t => do
    let s := shapeAt S t
    let a ← spot
    let cnts := countGhosts s
    let mut gs : List (Nat × BitVec 64) := []
    let mut todo : Array (MemWidth × BitVec 64 × BitVec 64) := #[]
    for (_, c) in s.cells do
      if let .val mw j := c then
        if cnts.contains j then
          let v ← match ← (below 4 : R Nat) with
            | 0 => pure lvl
            | 1 => (below 4 : R Nat)
            | _ => (below (lvl + 2) : R Nat)
          gs := (j, BitVec.ofNat 64 (v % 2 ^ (8 * mw.bytes))) :: gs
    for f in s.bufs do
      if (gs.lookup f.j).isNone then
        let p ← if f.null && ((f.len.ts.isEmpty && f.len.ps.isEmpty) || lenV gs par f.len == 0) && (← (below 4 : R Nat)) < 2 then pure 0#64 else spot
        gs := (f.j, p) :: gs
    for (o, c) in s.cells do
      match c with
      | .val mw j =>
        let v ← match gs.lookup j with
          | some v => pure v
          | none => do
            let v ← (anyVal (8 * mw.bytes) : R Nat)
            pure (BitVec.ofNat 64 v)
        if (gs.lookup j).isNone then gs := (j, v) :: gs
        todo := todo.push (mw, a + BitVec.ofNat 64 o, v)
      | .link u null _ g =>
        let v ← if null && (fuel == 0 || (← (below 3 : R Nat)) == 0) then pure 0#64 else grow S par lvl fuel u
        if let some j := g then gs := (j, v) :: gs
        todo := todo.push (.x, a + BitVec.ofNat 64 o, v)
    modify fun b => { b with objs := b.objs.push ⟨t, a, b.objs.size + 1, gs⟩, init := b.init ++ todo }
    return a

def sgn (w : Width) (n : Nat) : Nat := if n < 2 ^ (w.bits - 1) then n else 0

def argLen (w : Want) (as : Array Val) (k : Kind) (a : Nat) : Nat :=
  match k.len? with
  | none => 0
  | some l =>
    let vs := l.as.map fun (j, s) =>
      let n := natOf (as[j]?.getD default)
      if s then sgn ((w.args[j]?.map (·.1)).getD .x) n else n
    let n := (if l.as.isEmpty then 0 else l.m * vs.foldl (· * ·) 1) + l.c
    match k with
    | .buf _ true | .blk _ true => if a == 0 then 0 else n
    | _ => n

def measureCx (w : Want) (as : Array Val) : Array Nat × Array Nat :=
  let lens := (w.args.zipIdx.map fun ((_, k), i) => argLen w as k (natOf (as[i]?.getD default))) ++ w.globs
  ((as.toList.take w.args.length).map natOf ++ w.ghosts.map (fun j => lens.getD j 0) |>.toArray, lens.toArray)

def Want.counts (w : Want) : List Nat := w.sizes ++ (w.args.flatMap fun (_, k) => match k.len? with | some l => l.as.map (·.1) | none => []) ++ (w.shapes.flatMap fun s => s.bufs.flatMap fun f => f.len.ps.map (·.2)) |>.eraseDups

def entry1 (w : Want) (lvl : Nat) (bend : Array Val → R (Array Val) := pure) : R Cx1 := do
  let cs := w.counts
  let many := w.args.any fun (_, k) => match k.len? with | some l => l.as.length > 1 | none => false
  let mut vals : Array Val := #[]
  for ((wd, k), i) in w.args.zipIdx do
    let v ← if k.isPtr then (do return 0x7000000000 + i * 0x10000000 + 16 * (← below 4096))
      else if cs.contains i then (do
        let signed := w.args.any fun (_, k) => match k.len? with | some l => l.as.contains (i, true) | none => false
        if signed && (← below 6) == 0 then return 2 ^ wd.bits - 1 - (← below 40)
        else if many || cs.head? != some i && (← below 3) != 0 then (do if (← below 4) == 0 then below 70 else below 9) else return lvl)
      else (do
        match ← below 8 with
        | 0 => return lvl
        | 1 => return lvl + 1
        | 2 => return (← rnd).toNat
        | 3 => return 2 ^ 31 - 1 + (← below 3)
        | 4 => return 2 ^ 32 - 1
        | _ => below 7)
    let v ← match k with
      | .buf _ true | .obj _ true | .blk _ true => if (← below 4) == 0 then pure 0 else pure v
      | _ => pure v
    vals := vals.push (valOf wd v)
  vals ← bend vals
  for (sz, m) in w.globs.zipIdx do vals := vals.push (.x (BitVec.ofNat 64 (0x5000000000 + m * 0x10000000)))
  for i in w.empties do
    if (measureCx w vals).2.getD i 1 == 0 && (← below 2) == 0 then vals := vals.set! i (.x 0#64)
  let (par0, lens0) := measureCx w vals
  let mut b : Bld := {}
  for ((_, k), i) in w.args.zipIdx do
    match k with
    | .obj t _ =>
      if natOf vals[i]! != 0 then
        let (a, b') ← (grow w.shapes par0 lvl 6 t).run b
        b := b'
        vals := vals.set! i (.x a)
    | .arr t _ =>
      let s := shapeAt w.shapes t
      let p := BitVec.ofNat 64 (natOf vals[i]!)
      for e in [0:min 64 (lens0[i]! / max s.size 1)] do
        let (a, b') ← (grow w.shapes par0 lvl 6 t).run b
        let q := p + BitVec.ofNat 64 (e * s.size)
        b := { b' with
          objs := b'.objs.map fun o => if o.a == a then { o with a := q } else o
          init := b'.init.map fun (mw, x, v) => (mw, (if (x - a).toNat < s.size then x - a + q else x), v) }
    | _ => pure ()
  let (par, lens) := measureCx w vals
  let table := w.datas.flatMap fun (m, bs) => bs.zipIdx.map fun (x, i) => (MemWidth.b, BitVec.ofNat 64 (0x5000000000 + m * 0x10000000 + i), x.setWidth 64)
  return ⟨vals, par, vals.map fun v => BitVec.ofNat 64 (natOf v), lens, b.objs, b.init ++ table.toArray, b.objs.size + 1, table,
    (w.args.zipIdx.filter fun ((_, k), i) => (match k with | .blk .. => true | _ => false) && natOf vals[i]! != 0).map fun (_, i) => (BitVec.ofNat 64 (natOf vals[i]!), lens.getD i 0)⟩

def Cx1.rk (c : Cx1) (a : BitVec 64) : Nat := ((c.objs.find? (·.a == a)).map (·.rk)).getD 0

structure Evt where
  id : Nat
  pc : Nat
  st : Bool
  mw : MemWidth
  l : Pull
  w : Width
  n : Nat
  ρ : Env
  aE : E
  a : BitVec 64
  v : BitVec 64
  L : Nat
  A : Nat
  len : Nat
  sp : Bool := false
  asked : Bool := false
  why : String := ""
  blks : List (BitVec 64 × Nat) := []
  dead : List (BitVec 64 × Nat) := []
  prov : Prov := .plain

instance : Inhabited Evt := ⟨⟨0, 0, false, .x, ⟨.x, false, .x⟩, .x, 0, envOf [], .lit 0, 0#64, 0#64, 0, 0, 0, false, false, "", [], [], .plain⟩⟩

structure Run1 where
  q : Mach
  L : Nat
  A : Nat
  evs : Array Evt := #[]
  blks : List (BitVec 64 × Nat) := []
  dead : List (BitVec 64 × Nat) := []
  asked : Bool := false
  over : Bool := false
  skew : Bool := false
  odd : List String := []
  written : Std.HashMap UInt64 Prov := {}
  stackWritten : Std.HashMap Nat Prov := {}

def hitCells (S : List Shape) (o : Obj) (a : BitVec 64) (n : Nat) : List (Nat × Heap.Cell × Nat) :=
  let d := (a - o.a).toInt
  ((shapeAt S o.t).cells.zipIdx.filter fun ((f, c), _) => d < f + c.bytes && (f : Int) < d + n).map fun ((f, c), i) => (f, c, i)

def conform (S : List Shape) (c : Cx1) (o : Obj) (a v : BitVec 64) (n : Nat) : Option Nat :=
  match hitCells S o a n with
  | [(f, .link u null chain none, i)] =>
    if n == 8 && a == o.a + BitVec.ofNat 64 f && ((v == 0#64 && null) || c.objs.any fun p => p.a == v && p.t == u && (!chain || p.rk < o.rk)) then some i else none
  | _ => none

def storeL (S : List Shape) (c : Cx1) (L : Nat) (a v : BitVec 64) (n : Nat) : Nat :=
  c.objs.foldl (fun L o => if (hitCells S o a n).isEmpty || (conform S c o a v n).isSome then L else min L o.rk) L

def overlaps1 (a : BitVec 64) (k : Nat) (b : BitVec 64) (n : Nat) : Bool := !clear a k b n

def subId (id j : Nat) : Nat := id + 1000000 * (j + 1)

def argE (as : List Given) (i : Nat) (off : Size) : E := match as[i]?, off with
  | some (.val .x e), .lit 0 => e
  | some (.val .x e), .lit k => plus e (BitVec.ofNat 64 k)
  | _, _ => .lit 0

def isModeledPtr (S : List Shape) (c : Cx1) (a : BitVec 64) : Bool :=
  c.objs.any fun o =>
    let s := shapeAt S o.t
    s.cells.any fun (off, cell) =>
      a == o.a + BitVec.ofNat 64 off &&
      match cell with
      | .link .. => true
      | .val .x j => s.bufs.any (·.j == j)
      | _ => false

def provLoad1 (S : List Shape) (c : Cx1) (r : Run1) (l : Pull) (a : BitVec 64) : Prov :=
  if l.mw == .x then
    if isModeledPtr S c a then .buf 0
    else match r.written.get? (UInt64.ofNat a.toNat) with
      | some .deep => .deep
      | some _ => .buf 0
      | none => .deep
  else .plain

def goDeal (S : List Shape) (c : Cx1) (id pc : Nat) (D : Deal) (as : List Given) (n : Nat) (ρ : Env) (pe : ProvEnv) (r : Run1) : R (BitVec 64 × Prov × Run1) := do
  let vs := as.map (Given.ev ρ)
  if !D.strs.isEmpty || !D.cells.isEmpty || as.any (fun a => match a with | .own _ _ => true | _ => false) then
    return (0#64, .plain, { r with odd := (if r.odd.contains D.name then r.odd else D.name :: r.odd), over := true })
  let M : Mem := fun _ => none
  let mut r := r
  let ev (j : Nat) (st : Bool) (aE : E) (a : BitVec 64) (len : Nat) (why : String) (r : Run1) : Evt :=
    ⟨subId id j, pc, st, .b, ⟨.b, false, .x⟩, .x, n, ρ, aE, a, 0#64, r.L, r.A, len, true, r.asked, why, r.blks, r.dead, if why != "" then .buf 0 else provE pe aE⟩
  let on (p : Span) : Bool := p.when_.ev M M vs && !(p.null && (argAt vs p.at_).isNull)
  let at_ (p : Span) : BitVec 64 := (match argAt vs p.at_ with | .val (.x a) => a | _ => 0#64) + BitVec.ofNat 64 (sizeN vs [] p.off)
  for (p, j) in D.spans.zipIdx do
    let len := lenN vs [] p
    if on p && len > 0 then
      r := { r with evs := r.evs.push (ev j p.wr (argE as p.at_ p.off) (at_ p) len "" r) }
  for (i, j) in D.apart do
    match D.spans[i]?, D.spans[j]? with
    | some a, some b =>
      if on a && on b && overlaps1 (at_ a) (sizeN vs [] a.size) (at_ b) (sizeN vs [] b.size) then
        r := { r with evs := r.evs.push (ev j true (.lit 0) (at_ b) (sizeN vs [] b.size) s!"{D.name} is given two ranges that overlap" r) }
    | _, _ => pure ()
  if let some i := D.frees then
    match argAt vs i with
    | .val (.x p) =>
      if p != 0#64 then
        let e := ev D.spans.length true (argE as i (.lit 0)) p 1 "" r
        match c.objs.find? fun o => o.a == p && o.rk < r.A && (shapeAt S o.t).heap with
        | some o => r := { r with evs := r.evs.push e, A := o.rk, L := min r.L o.rk, blks := r.blks.filter (·.2 > 0), dead := (p, (shapeAt S o.t).size) :: r.dead }
        | none =>
          if r.blks.any (·.1 == p) then r := { r with evs := r.evs.push (if r.blks.any (fun b => b.1 == p && b.2 > 0) then e else { e with len := 0 }), blks := r.blks.filter (·.1 != p), dead := r.blks.filter (·.1 == p) ++ r.dead }
          else r := { r with evs := r.evs.push { e with why := s!"{D.name} is given a pointer that is not a live block" }, over := true }
      else
        r := { r with evs := r.evs.push (ev D.spans.length true (argE as i (.lit 0)) p 0 "" r) }
        if S.any (·.heap) then r := { r with A := 0, L := 0 }
    | _ => pure ()
  if D.gone then return (0#64, .plain, { r with over := true })
  let (v, _) ← dealValue vs [] [] D.back
  let rp : Prov := match D.back with
    | .fresh _ => .buf 0
    | .same i | .inside i _ | .into i _ =>
      match as[i]? with
      | some (.val .x e) => provE pe e
      | _ => .buf 0
    | _ => .plain
  let off ← if r.skew then below 16 else pure 0
  let v := match D.back with | .fresh _ => if v == 0#64 || off > 8 then v else v + BitVec.ofNat 64 off | _ => v
  if let .fresh s := D.back then
    if v != 0#64 then r := { r with blks := (v, sizeN vs [] s) :: r.blks.filter (·.2 > 0) }
  if !D.tidy then return (v, rp, { r with q := { r.q with seed := ← rnd, w := {} }, L := 0, written := {} })
  let s ← rnd
  for p in D.spans do
    let len := lenN vs [] p
    if p.wr && on p && len > 0 then
      let a := at_ p
      r := { r with
        q := { r.q with w := (List.range (min len 2048)).foldl (fun w i => let x := UInt64.ofNat (a + BitVec.ofNat 64 i).toNat; w.insert x (mixH x s >>> 9).toUInt8) r.q.w }
        L := c.objs.foldl (fun L o => if (hitCells S o a len).isEmpty then L else min L o.rk) r.L
        written := r.written.fold (fun m k pv => if overlaps1 (BitVec.ofNat 64 k.toNat) 8 a len then m else m.insert k pv) {} }
  return (v, rp, r)

def goM (S : List Shape) (c : Cx1) (h : Nat) : List Move → Nat → Nat → Env → ProvEnv → Run1 → R (Nat × Env × ProvEnv × Run1)
  | [], _, n, ρ, pe, r => return (n, ρ, pe, r)
  | .bind w x :: t, k, n, ρ, pe, r => goM S c h t (k + 1) (n + 1) (ρ.set n (Val.mk w (x.ev ρ w))) (pe.set n (provRhs ρ pe x)) r
  | .load pc l aE :: t, k, n, ρ, pe, r =>
    let a := aE.ev ρ .x
    let v := readAt r.q l a
    let vp := provLoad1 S c r l a
    let ap := provE pe aE
    goM S c h t (k + 1) (n + 1) (ρ.set n (Val.mk l.wd (of64 l.wd v))) (pe.set n vp)
      { r with evs := r.evs.push ⟨h * 1000 + k, pc, false, l.mw, l, l.wd, n, ρ, aE, a, v, r.L, r.A, l.mw.bytes, false, r.asked, "", r.blks, r.dead, ap⟩ }
  | .store pc mw aE w v :: t, k, n, ρ, pe, r =>
    let a := aE.ev ρ .x
    let ap := provE pe aE
    let vp := provE pe v
    let v := zx w (v.ev ρ w)
    let written := if mw == .x then r.written.insert (UInt64.ofNat a.toNat) vp else r.written.erase (UInt64.ofNat (a.toNat - a.toNat % 8))
    goM S c h t (k + 1) n ρ pe { r with q := writeAt r.q mw a v, L := storeL S c r.L a v mw.bytes, written := written, evs := r.evs.push ⟨h * 1000 + k, pc, true, mw, ⟨mw, false, w⟩, w, n, ρ, aE, a, v, r.L, r.A, mw.bytes, false, r.asked, "", r.blks, r.dead, ap⟩ }
  | .ask _ _ :: t, k, n, ρ, pe, r => do
    let x ← anyVal 64
    let d ← anyVal 64
    let s ← rnd
    goM S c h t (k + 1) (n + 2) ((ρ.set n (.x (BitVec.ofNat 64 x))).set (n + 1) (.x (BitVec.ofNat 64 d))) ((pe.set n .plain).set (n + 1) .plain) { r with q := c.fixed.foldl (fun q (mw, a, v) => writeAt q mw a v) { r.q with seed := s, w := {} }, L := 0, A := if still S then r.A else 0, blks := [], asked := true, written := {} }
  | .deal pc _ D _ as :: t, k, n, ρ, pe, r => do
    let (v, rp, r) ← goDeal S c (h * 1000 + k) pc D as n ρ pe r
    let d ← anyVal 64
    if r.over then return (n + 2, ρ, pe, r)
    goM S c h t (k + 1) (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x (BitVec.ofNat 64 d))) ((pe.set n rp).set (n + 1) .plain) r
  | .live pc aE :: t, k, n, ρ, pe, r =>
    if aE.ev ρ .x == 0#64 then
      return (n, ρ, pe, { r with over := true, evs := r.evs.push ⟨h * 1000 + k, pc, false, .x, ⟨.x, false, .x⟩, .x, n, ρ, aE, 0#64, 0#64, r.L, r.A, 1, true, r.asked, "a call through a null pointer", r.blks, r.dead, provE pe aE⟩ })
    else goM S c h t (k + 1) n ρ pe r
  | .fop w g as :: t, k, n, ρ, pe, r => goM S c h t (k + 1) (n + 1) (ρ.set n (Val.mk w (fopT w g (argVals ρ as)))) (pe.set n .plain) r
  | .free :: t, k, n, ρ, pe, r => do
    goM S c h t (k + 1) (n + 1) (ρ.set n (.x (BitVec.ofNat 64 (← anyVal 64)))) (pe.set n .plain) { r with asked := true }

def nodes : Prog → Nat
  | .ret _ => 1
  | .bind _ _ k | .callT _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => nodes k
  | .callP _ _ _ k => nodes k + 1
  | .ite _ a b => nodes a + nodes b + 1
  | .jump _ _ => 1

structure Leap where
  id : Nat
  h : Nat
  as : List Val
  n : Nat
  ρ : Env
  ps : List Prov := []

inductive Out1 where
  | ret (r : BitVec 64)
  | jump (l : Leap)
  | stuck (st : Bool) (off : BitVec 64) (n : Nat)

def goB (S : List Shape) (c : Cx1) (h : Nat) (free : Bool) (rw : Width) : Prog → Nat → Nat → Env → ProvEnv → Run1 → R (Out1 × Run1)
  | .ret e, _, _, ρ, _, r => return (.ret (zx rw (e.ev ρ rw)), r)
  | .bind w x k, i, n, ρ, pe, r => goB S c h free rw k i (n + 1) (ρ.set n (Val.mk w (x.ev ρ w))) (pe.set n (provRhs ρ pe x)) r
  | .ite cd t f, i, n, ρ, pe, r => if cd.ev ρ then goB S c h free rw t (i + 1) n ρ pe r else goB S c h free rw f (i + 1 + nodes t) n ρ pe r
  | .jump g as, i, n, ρ, pe, r => return (.jump ⟨h * 1000 + i, g, argVals ρ as, n, ρ, as.map (fun (_, e) => provE pe e)⟩, r)
  | .callT w g as k, i, n, ρ, pe, r => goB S c h free rw k i (n + 1) (ρ.set n (Val.mk w (noCalls.t w g (argVals ρ as)))) (pe.set n .plain) r
  | .callP w g as k, i, n, ρ, pe, r =>
    match as with
    | [(_, aE), (_, .lit pc)] =>
      let l := pullOf w (g - outBase)
      let a := aE.ev ρ .x
      let v := readAt r.q l a
      let vp := provLoad1 S c r l a
      let ap := provE pe aE
      goB S c h free rw k (i + 1) (n + 1) (ρ.set n (Val.mk w (of64 w v))) (pe.set n vp) { r with evs := r.evs.push ⟨h * 1000 + i, pc, false, l.mw, l, w, n, ρ, aE, a, v, r.L, r.A, l.mw.bytes, false, r.asked, "", r.blks, r.dead, ap⟩ }
    | _ => return (.stuck false 0#64 0, r)
  | .load w off k, i, n, ρ, pe, r => do
    match ldW r.q.z (off.ev ρ .x) w with
    | some v =>
      let vp := if w == .x then (r.stackWritten.get? (off.ev ρ .x).toNat).getD .plain else .plain
      goB S c h free rw k i (n + 1) (ρ.set n (Val.mk w v)) (pe.set n vp) r
    | none =>
      if free then goB S c h free rw k i (n + 1) (ρ.set n (Val.mk w (BitVec.ofNat w.bits (← anyVal w.bits)))) (pe.set n .plain) r
      else return (.stuck false (off.ev ρ .x) (bytesOf w), r)
  | .store w size off v k, i, n, ρ, pe, r =>
    match stW size r.q.z (off.ev ρ .x) w (v.ev ρ w) with
    | some z =>
      let sw := if w == .x then r.stackWritten.insert (off.ev ρ .x).toNat (provE pe v) else r.stackWritten.erase ((off.ev ρ .x).toNat - (off.ev ρ .x).toNat % 8)
      goB S c h free rw k i n ρ pe { r with q := { r.q with z := z }, stackWritten := sw }
    | none => if free then goB S c h free rw k i n ρ pe r else return (.stuck true (off.ev ρ .x) (bytesOf w), r)
  | .loadN h1 off k, i, n, ρ, pe, r => do
    match ldN r.q.z (off.ev ρ .x) h1 with
    | some v => goB S c h free rw k i (n + 1) (ρ.set n (Val.mk .w v)) (pe.set n .plain) r
    | none =>
      if free then goB S c h free rw k i (n + 1) (ρ.set n (Val.mk .w (BitVec.ofNat 32 ((← anyVal 32) % 2 ^ (8 * nBytes h1))))) (pe.set n .plain) r
      else return (.stuck false (off.ev ρ .x) (nBytes h1), r)
  | .storeN h1 size off v k, i, n, ρ, pe, r =>
    match stN size r.q.z (off.ev ρ .x) h1 (v.ev ρ .w) with
    | some z => goB S c h free rw k i n ρ pe { r with q := { r.q with z := z }, stackWritten := r.stackWritten.erase ((off.ev ρ .x).toNat - (off.ev ρ .x).toNat % 8) }
    | none => if free then goB S c h free rw k i n ρ pe r else return (.stuck true (off.ev ρ .x) (nBytes h1), r)

def goBlk1 (S : List Shape) (c : Cx1) (h : Nat) (free : Bool) (rw : Width) (b : Blk) (as : List Val) (r : Run1) (ps : List Prov := []) : R (Out1 × Run1) := do
  let (n, ρ, pe, r) ← goM S c h b.moves 0 as.length (envOf as) (provOf ps) r
  if r.over then return (.ret 0#64, r)
  goB S c h free rw b.body b.moves.length n ρ pe r

structure Place where
  p : BitVec 64
  len : Nat
  note : Obj → Nat → Bool := fun _ _ => false

def Cx1.fars (S : List Shape) (c : Cx1) : List (Obj × Nat × BitVec 64 × Nat) :=
  c.objs.toList.flatMap fun o => (shapeAt S o.t).bufs.zipIdx.filterMap fun (f, i) =>
    let p := o.g f.j
    if f.null && p == 0#64 then none else some (o, i, p, lenV o.gs c.par f.len)

def inside (a p : BitVec 64) (k n : Nat) : Bool := (a - p).toNat + k ≤ n

def goodE (w : Want) (c : Cx1) (e : Evt) : Bool :=
  let (a, k) := (e.a, e.len)
  e.why == "" && ((w.bufIds.any fun i => inside a (c.base.getD i 0#64) k (c.lens.getD i 0)) || (e.blks.any fun (p, n) => inside a p k n) || k == 0 ||
  (c.objs.any fun o => o.rk < e.A && inside a o.a k (shapeAt w.shapes o.t).size) || (c.fars w.shapes).any fun (o, _, p, n) => o.rk < e.A && inside a p k n)

def startMem (c : Cx1) (seed : UInt64) (lits : Array Nat := #[]) : Mach := c.init.foldl (fun q (mw, a, v) => writeAt q mw a v) { z := noMem, seed := seed, lits := lits }

structure Samp where
  c : Cx1
  as : Array Val
  L : Nat
  A : Nat
  blks : List (BitVec 64 × Nat) := []
  deriving Inhabited

structure Trans where
  src : Samp
  dst : Samp
  leap : Leap

structure Seen1 where
  heads : Array (Array Samp)
  met : Array Nat
  evs : Std.HashMap Nat (Array (Cx1 × Evt)) := {}
  trans : Std.HashMap (Nat × Nat) (Array (Samp × Samp)) := {}
  bad : Option (Cx1 × Evt × UInt64) := none
  slip : Option (Cx1 × Bool × BitVec 64 × Nat × UInt64) := none
  runs : Nat := 0
  loops : Nat := 0
  hit : List (Nat × Nat) := []
  maybe : Option Nat := none
  odd : List String := []

def capped {α : Type} (m : Std.HashMap Nat (Array α)) (k cap : Nat) (x : α) : R (Std.HashMap Nat (Array α)) := do
  let l := m.getD k #[]
  if l.size < cap then return m.insert k (l.push x)
  let j ← below (2 * cap)
  return if j < cap then m.insert k (l.set! j x) else m

def Seen1.take (S : List Shape) (s : Seen1) (c : Cx1) (evs : Array Evt) : R Seen1 := do
  let mut s := s
  for e in evs do
    s := { s with evs := ← capped s.evs e.id 300 (c, e) }
  return s

def drive1 (w : Want) (l : OLifted) (lvls : List Nat) (tries steps : Nat) (on : Option Seen1 := none) (bend : Array Val → R (Array Val) := pure) : R Seen1 := do
  let mut s : Seen1 := on.getD { heads := (l.blocks.map fun _ => #[]).toArray, met := (l.blocks.map fun _ => 0).toArray }
  let bs := l.blocks.toArray
  for lvl in lvls do
    for _ in [0:tries] do
      let c ← entry1 w lvl bend
      let seed ← rnd
      let mut r : Run1 := { q := startMem c seed (if on.isSome then w.lits else #[]), L := c.top, A := c.top, blks := c.blks }
      let mut h := 0
      let mut as := c.as
      let mut ps : List Prov := w.args.zipIdx.map (fun ((_, k), i) => if k.isPtr then .buf i else .plain) ++ (List.range w.globs.length).map (fun m => .buf (w.args.length + m))
      let mut fuel := steps
      s := { s with runs := s.runs + 1 }
      while fuel > 0 do
        fuel := fuel - 1
        let here : Samp := ⟨c, as, r.L, r.A, r.blks⟩
        let old := steps - fuel
        let dice : Nat ← below (old / 15 + 1)
        let keep := old < 30 || dice == 0
        if !keep then pure () else
        if (s.heads[h]!).size < 1500 then s := { s with heads := s.heads.modify h (·.push here) }
        else
          let k ← below (s.met[h]! + 1)
          if k < 1500 then s := { s with heads := s.heads.modify h (·.set! k here) }
        s := { s with met := s.met.modify h (· + 1) }
        let (x, r') ← goBlk1 w.shapes c h false l.o.u.sig.ret bs[h]! as.toList { r with evs := #[] } ps
        s ← s.take w.shapes c r'.evs
        for o in r'.odd do if !s.odd.contains o then s := { s with odd := o :: s.odd }
        if let some e := r'.evs.find? fun e => !goodE w c e then
          let close := fun (a : BitVec 64) => let near := fun (p : BitVec 64) => (a - p).toInt.natAbs < 2 ^ 23
            c.base.any near || c.objs.any (fun o => near o.a) || e.blks.any (fun b => near b.1) || e.dead.any (fun b => near b.1) || (c.fars w.shapes).any fun (_, _, p, _) => near p
          let base := fun a => (w.args.zipIdx.any fun ((_, k), j) => k.isPtr && c.base[j]? == some a) || (c.fars w.shapes).any fun (_, _, p, _) => p == a
          let deepPtr := e.why == "" && match e.prov with
            | .deep => true
            | .blur _ => !close e.a
            | _ => false
          if e.asked || deepPtr || e.why == "a call through a null pointer" || !w.globs.isEmpty && e.a.toNat ≥ 65536 && !close e.a || e.why.endsWith "not a live block" && base e.a && !(e.dead.any fun (q, _) => q == e.a) then s := { s with maybe := some e.pc }
          else if s.bad.isNone then s := { s with bad := some (c, e, seed) }
          break
        r := r'
        match x with
        | .ret _ => break
        | .stuck st off n =>
          if s.slip.isNone then s := { s with slip := some (c, st, off, n, seed) }
          break
        | .jump lp =>
          let key := (h, lp.h)
          let t := s.trans.getD key #[]
          let there : Samp := ⟨c, lp.as.toArray, r.L, r.A, r.blks⟩
          if !keep then pure () else
          if t.size < 300 then s := { s with trans := s.trans.insert key (t.push (here, there)) }
          else
            let j ← below 600
            if j < 300 then s := { s with trans := s.trans.insert key (t.set! j (here, there)) }
          h := lp.h
          as := lp.as.toArray
          ps := lp.ps
        if fuel == 0 then s := { s with loops := s.loops + 1 }
  return s

def refV (c : Cx1) (ρ : Env) : Ref → Option (BitVec 64)
  | .at e => some (e.ev ρ .x)
  | .par j => c.base[j]?
  | .gh _ => none
  | .cell j r => (refV c ρ r).bind fun a => (c.objs.find? (·.a == a)).bind fun o => o.gs.lookup j

def near (d : Int) : Bool := d.natAbs ≤ 4096

def shiftBy (e : E) (d : Int) : E := if d == 0 then e else plus e (BitVec.ofInt 64 (-d))

def scaled (w : Want) (n : Nat) (ρ : Env) (a : BitVec 64) : List Ref :=
  let sizes := (w.args.filterMap fun (_, k) => match k with | .arr t _ => some (shapeAt w.shapes t).size | _ => none).eraseDups
  let vs := List.range n
  sizes.flatMap fun z => vs.flatMap fun b => match ρ b with
    | .x p => if p == 0#64 || (a - p).toNat ≥ 2 ^ 24 then [] else vs.filterMap fun i =>
        if i != b && (match ρ i with | .x v => a == p + v && v != 0#64 && v.toNat % (max z 1) == 0 | .w _ => false) then some (Ref.at (.bin .add (.var .x b) (.var .x i))) else
        let (v, e) : BitVec 64 × E := match ρ i with | .x v => (v, .var .x i) | .w v => (v.setWidth 64, .low (.var .w i))
        if i != b && v != 0#64 && v.toNat < 2 ^ 24 && a == p + v * BitVec.ofNat 64 z then
          some (Ref.at (.bin .add (.var .x b) (if 2 ^ z.log2 == z then .shi .lsl e z.log2 else .bin .mul e (.lit z)))) else none
    | .w _ => []

def baseRefs (w : Want) (c : Cx1) (n : Nat) (ρ : Env) (a : BitVec 64) : List Ref :=
  let vars := (List.range n).filterMap fun i => match ρ i with
    | .x v => let d := (v - a).toInt; if near d then some (d.natAbs, Ref.at (shiftBy (.var .x i) d)) else none
    | .w _ => none
  let exact := (vars.filter (·.1 == 0)).map (·.2)
  let off := (vars.filter (·.1 != 0)).map (·.2)
  let pars := (List.range (w.args.length + w.globs.length)).filterMap fun j => if (match w.args[j]? with | some (_, k) => k.isPtr | none => true) && c.base[j]? == some a then some (Ref.par j) else none
  exact ++ pars ++ off ++ scaled w n ρ a

def cellRefs (w : Want) (c : Cx1) (n : Nat) (ρ : Env) (a : BitVec 64) : List Ref :=
  c.objs.toList.flatMap fun o => o.gs.flatMap fun (j, v) => if v == a && a != 0#64 then (baseRefs w c n ρ o.a).map (Ref.cell j) else []

def refsOf (w : Want) (c : Cx1) (n : Nat) (ρ : Env) (a : BitVec 64) : List Ref :=
  let deep := c.objs.toList.flatMap fun o => o.gs.flatMap fun (j, v) => if v == a && a != 0#64 then (cellRefs w c n ρ o.a).map (Ref.cell j) else []
  baseRefs w c n ρ a ++ cellRefs w c n ρ a ++ deep

def notesOf (w : Want) (c : Cx1) (e : Evt) : List Note :=
  let k := e.len
  let more (a : BitVec 64) : List Ref := let d := (e.a - a).toInt; if near d && e.aE != .lit 0 then [Ref.at (shiftBy e.aE d)] else []
  (e.blks.filter fun (p, n) => inside e.a p k n).flatMap (fun (p, _) => (refsOf w c e.n e.ρ p ++ more p).map Note.new) ++
  (c.objs.toList.filter fun o => o.rk < e.A && inside e.a o.a k (shapeAt w.shapes o.t).size).flatMap (fun o =>
    let cell := if e.sp then none else (hitCells w.shapes o e.a k).findSome? fun (f, cl, i) =>
      if e.a == o.a + BitVec.ofNat 64 f && cl.bytes == k && o.rk < e.L then some i else none
    (refsOf w c e.n e.ρ o.a ++ more o.a).flatMap fun r => match cell with | some i => [.obj o.t r (some i), .obj o.t r none] | none => [.obj o.t r none]) ++
  ((c.fars w.shapes).filter fun (o, _, p, n) => o.rk < e.A && inside e.a p k n).flatMap (fun (o, i, _, _) => (refsOf w c e.n e.ρ o.a).map fun r => .far o.t i r) ++
  w.bufIds.zipIdx.filterMap fun (i, b) => if inside e.a (c.base.getD i 0#64) k (c.lens.getD i 0) then some (.buf b) else none

def noteFits (w : Want) (c : Cx1) (e : Evt) (nt : Note) : Bool :=
  let k := e.len
  if e.why != "" then false else if k == 0 then true else
  let objAt (t : Nat) (r : Ref) : Option Obj := (refV c e.ρ r).bind fun a => c.objs.find? fun o => o.a == a && o.t == t && o.rk < e.A
  match nt with
  | .buf b => let i := w.bufIds.getD b 0; inside e.a (c.base.getD i 0#64) k (c.lens.getD i 0)
  | .new r => match refV c e.ρ r with
    | some p => e.blks.any fun (q, n) => q == p && inside e.a p k n
    | none => false
  | .obj t r cl => match objAt t r with
    | none => false
    | some o => inside e.a o.a k (shapeAt w.shapes t).size && match cl with
      | none => true
      | some i => match (shapeAt w.shapes t).cells[i]? with
        | some (f, cell) => o.rk < e.L && e.a == o.a + BitVec.ofNat 64 f && cell.bytes == k
        | none => false
  | .far t i r => match objAt t r with
    | none => false
    | some o => (c.fars w.shapes).any fun (o', i', p, n) => o'.a == o.a && i' == i && inside e.a p k n
  | .any t r _ _ _ cs => match objAt t r with
    | none => false
    | some o => o.rk < e.L && inside e.a o.a k (shapeAt w.shapes t).size && cs.any fun i => match (shapeAt w.shapes t).cells[i]? with
      | some (f, cell) => e.a == o.a + BitVec.ofNat 64 f && cell.bytes == k
      | none => false

def widen (w : Want) (evs : Array (Cx1 × Evt)) (nt : Note) : Note :=
  match nt with
  | .obj t r none =>
    let links := (shapeAt w.shapes t).cells.zipIdx.filterMap fun ((_, c), i) => match c with | .link u n ch _ => some (i, u, n, ch) | _ => none
    let tries := (links.map (·.2)).eraseDups.filterMap fun (u, n, ch) =>
      let nt' := Note.any t r u n ch ((links.filter (·.2 == (u, n, ch))).map (·.1))
      if evs.all fun (c, e) => !e.st && !e.sp && e.l.wd == .x && noteFits w c e nt' then some nt' else none
    tries.headD nt
  | _ => nt

def noteFor (w : Want) (evs : Array (Cx1 × Evt)) : Option Note := do
  let (c, e) ← (evs.find? fun x => x.2.len > 0).or evs[0]?
  if e.len == 0 then return .new (.at e.aE)
  ((notesOf w c e).find? fun nt => evs.all fun (c, e) => noteFits w c e nt).map (widen w evs)

def keepFor (w : Want) (evs : Array (Cx1 × Evt)) (nt : Note) : Note × Keep :=
  match nt with
  | .obj t r _ =>
    let hits := evs.map fun (c, e) => match (refV c e.ρ r).bind fun a => c.objs.find? (fun (o : Obj) => o.a == a) with
      | none => (true, none)
      | some o => (e.len == 0 || (hitCells w.shapes o e.a e.len).isEmpty, if e.sp then none else conform w.shapes c o e.a e.v e.len)
    if hits.all (·.1) then (.obj t r none, .safe)
    else match hits[0]?.bind (·.2) with
      | some i => if hits.all fun h => h.2 == some i then (.obj t r (some i), .put) else (.obj t r none, .drop)
      | none => (.obj t r none, .drop)
  | nt => (nt, .safe)

end A64Safe.HeapRow
