import A64Safe.NeedFit
import A64Safe.OutText

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print A64Safe.OutRow

structure Ghost where
  t : Tm
  raw : String
  facts : String
  why : String
  deriving Inhabited

structure Plan where
  s : Shape
  parts : List Part
  l : OLifted
  apart : List (Nat × Nat) := []
  ret : Ret := .any
  cond : List Cd := []
  deriving Inhabited

def retFar : Nat := 2 ^ 40

def Plan.base (p : Plan) (k : Nat) : String :=
  match p.s.parts[k]? with
  | some (.arg i) => s!"a{i}"
  | some (.glob m) => s!"g{m}"
  | _ => s!"p{k}"

def numIx (p : Plan) (q off : Nat) (mw : MemWidth) : Nat := (p.s.nums.findIdx? (· == (q, off, mw))).getD 999

def offTx (b : String) (off : Nat) : String := if off == 0 then b else s!"({b} + {off}#64)"

def relTx (o : Rel1) (x y : String) : String := match o with | .eq => s!"{x} = {y}" | .le => s!"{x} ≤ {y}"

def widthOf (p : Plan) (i : Nat) : Width := (p.s.argOf i).wd

def wordTx (p : Plan) (i : Nat) : String := match widthOf p i with | .w => s!"(a{i}.setWidth 64)" | .x => s!"a{i}"

def rawTm (p : Plan) : Tm → String
  | .lit n => toString n
  | .arg i => s!"a{i}.toNat"
  | .sarg i => s!"A64Safe.Need.posV ({wS (widthOf p i)} a{i})"
  | .gap i j => s!"({wordTx p i} - {wordTx p j}).toNat"
  | .cell q off mw => s!"A64Safe.Need.cellN M {mwS mw} {offTx (p.base q) off}"
  | .first q => s!"z{q}"
  | .add a b => s!"({rawTm p a} + {rawTm p b})"
  | .sub a b => s!"({rawTm p a} - {rawTm p b})"
  | .mul a b => s!"({rawTm p a} * {rawTm p b})"
  | .min a b => s!"(Nat.min ({rawTm p a}) ({rawTm p b}))"
  | .max a b => s!"(Nat.max ({rawTm p a}) ({rawTm p b}))"
  | .div a k => s!"({rawTm p a} / {k})"
  | .up a k => s!"(({rawTm p a} + ({k} - 1)) / {k} * {k})"
  | .ite o x y a b => s!"(if {relTx o (rawTm p x) (rawTm p y)} then {rawTm p a} else {rawTm p b})"

def addGhost (gs : List Ghost) (t : Tm) (raw : String) (facts : String → String) (why : String) : List Ghost × String :=
  match gs.findIdx? (·.t == t) with
  | some k => (gs, s!"e{k}")
  | none => let n := s!"e{gs.length}"; (gs ++ [⟨t, raw, facts n, why⟩], n)

def shape (p : Plan) (gs : List Ghost) (t : Tm) : List Ghost × String :=
  match t with
  | .lit n => (gs, toString n)
  | .arg i => (gs, s!"a{i}.toNat")
  | .sarg i =>
    let k := 2 ^ ((widthOf p i).bits - 1)
    addGhost gs t (rawTm p t) (fun e => s!"(a{i}.toNat < {k} → {e} = a{i}.toNat) ∧ ({k} ≤ a{i}.toNat → {e} = 0)")
      s!"A64Safe.Need.{match widthOf p i with | .w => "pos_w" | .x => "pos_x"} a{i}"
  | .gap i j => addGhost gs t (rawTm p t) (fun e => s!"{e} = ({wordTx p i} - {wordTx p j}).toNat") "rfl"
  | .cell q off mw => (gs, s!"n{numIx p q off mw}")
  | .first q => (gs, s!"z{q}")
  | .add a b => let (gs, x) := shape p gs a; let (gs, y) := shape p gs b; (gs, s!"({x} + {y})")
  | .sub a b => let (gs, x) := shape p gs a; let (gs, y) := shape p gs b; (gs, s!"({x} - {y})")
  | .mul (.lit k) b => let (gs, y) := shape p gs b; (gs, s!"({k} * {y})")
  | .mul a b =>
    let (gs, x) := shape p gs a
    let (gs, y) := shape p gs b
    addGhost gs t (rawTm p t) (fun e => s!"{e} = {x} * {y}") "rfl"
  | .min a b =>
    let (gs, x) := shape p gs a
    let (gs, y) := shape p gs b
    addGhost gs t (rawTm p t) (fun e => s!"{e} ≤ {x} ∧ {e} ≤ {y} ∧ ({e} = {x} ∨ {e} = {y})") "A64Safe.Need.min_g"
  | .max a b =>
    let (gs, x) := shape p gs a
    let (gs, y) := shape p gs b
    addGhost gs t (rawTm p t) (fun e => s!"{x} ≤ {e} ∧ {y} ≤ {e} ∧ ({e} = {x} ∨ {e} = {y})") "A64Safe.Need.max_g"
  | .div a k => let (gs, x) := shape p gs a; addGhost gs t (rawTm p t) (fun e => s!"{e} = {x} / {k}") "rfl"
  | .up a k => let (gs, x) := shape p gs a; addGhost gs t (rawTm p t) (fun e => s!"{e} = ({x} + {k - 1}) / {k} * {k}") "rfl"
  | .ite o u v a b =>
    let (gs, x) := shape p gs u
    let (gs, y) := shape p gs v
    let (gs, c) := shape p gs a
    let (gs, d) := shape p gs b
    addGhost gs t (rawTm p t) (fun e => s!"({relTx o x y} → {e} = {c}) ∧ (¬ ({relTx o x y}) → {e} = {d})") "A64Safe.Need.ite_g"

structure PartTx where
  start : String
  rd : String
  wr : String
  rdRaw : String
  wrRaw : String
  startRaw : String
  startEq : String
  deriving Inhabited

def isLit0 (t : Tm) : Bool := t == .lit 0

def Plan.texts (p : Plan) : List Ghost × List PartTx := Id.run do
  let mut gs : List Ghost := []
  let mut out : List PartTx := []
  for (q, k) in p.parts.zipIdx do
    let (g1, rd) := shape p gs q.rd
    let (g2, wr) := shape p g1 q.wr
    let (g3, off) := shape p g2 q.off
    let (g4, back) := shape p g3 q.back
    gs := g4
    let b := p.base k
    let mk (off back : String) : String :=
      match isLit0 q.off, isLit0 q.back with
      | true, true => b
      | false, true => s!"({b} + BitVec.ofNat 64 ({off}))"
      | true, false => s!"({b} - BitVec.ofNat 64 ({back}))"
      | false, false => s!"({b} - BitVec.ofNat 64 ({back}) + BitVec.ofNat 64 ({off}))"
    let simple := isLit0 q.off && isLit0 q.back
    out := out ++ [{ start := if simple then b else s!"q{k}", rd := rd, wr := wr, rdRaw := rawTm p q.rd, wrRaw := rawTm p q.wr,
                     startRaw := mk (rawTm p q.off) (rawTm p q.back), startEq := if simple then "" else mk off back }]
  for c in p.cond do
    match c with
    | .rel _ x y => gs := (shape p (shape p gs x).1 y).1
    | .mod x _ _ => gs := (shape p gs x).1
    | _ => pure ()
  match p.ret with
  | .num a b => gs := (shape p (shape p gs a).1 b).1
  | .into _ a b _ => gs := (shape p (shape p gs a).1 b).1
  | .signed _ b => gs := (shape p gs b).1
  | .any => pure ()
  return (gs, out)

def condTx (f : Tm → String) : Cd → String
  | .rel o x y => relTx o (f x) (f y)
  | .mod x k c => s!"{f x} % {k} = {c}"
  | _ => "True"

def condHolds (s : Shape) (m : Smp) : Cd → Bool
  | .rel o x y => decide (o.P (s.tm m x) (s.tm m y))
  | .mod x k c => s.tm m x % k == c
  | _ => true

structure CellT where
  part : Nat
  addr : String
  need : String
  body : String → String
  kind : Nat
  n : Nat
  mw : MemWidth
  val : String
  deriving Inhabited

def Plan.cells (p : Plan) (ps : List PartTx) : List CellT :=
  let pt (k : Nat) : PartTx := ps.toArray[k]?.getD default
  let k1 := p.s.kids.map fun (k, q, off) =>
    let a := offTx (p.base q) off
    { part := q, addr := a, need := s!"{off + 8} ≤ {(pt q).rd}", body := fun M => s!"A64Safe.Need.Cell {M} 8 {a} p{k}", kind := 0, n := 8, mw := .x, val := s!"p{k}" }
  let k2 := p.s.nums.toList.zipIdx.map fun ((q, off, mw), j) =>
    let a := offTx (p.base q) off
    { part := q, addr := a, need := s!"{off + mw.bytes} ≤ {(pt q).rd}", body := fun M => s!"A64Safe.Need.CellN {M} {mwS mw} {a} n{j}", kind := 1, n := mw.bytes, mw := mw, val := s!"n{j}" }
  let k3 := p.s.zeros.toList.map fun (q, mw) =>
    let o := s!"{mw.bytes} * z{q}"
    let a := s!"({p.base q} + BitVec.ofNat 64 ({o}))"
    { part := q, addr := a, need := s!"{o} + {mw.bytes} ≤ {(pt q).rd}", body := fun M => s!"A64Safe.Need.Cell {M} {mw.bytes} {a} 0#64", kind := 2, n := mw.bytes, mw := mw, val := "" }
  k1 ++ k2 ++ k3

def nodes : E → Nat
  | .bin _ a b | .mulh _ a b => nodes a + nodes b + 1
  | .shi _ a _ | .not a | .low a | .sx a | .bit _ a => nodes a + 1
  | _ => 1

def subE (f : Nat → Option (Width × E)) : E → Option E
  | .lit n => some (.lit n)
  | .var k i => (f i).bind fun (w, e) => match e, k with
    | .var k' j, _ => if k == w || k' == .w then some (.var k' j) else some (.var k j)
    | e, .x => if w == .x then some e else some (.low e)
    | e, .w => some (.low e)
  | .bin o a b => (subE f a).bind fun x => (subE f b).map fun y => .bin o x y
  | .shi o a k => (subE f a).map fun x => .shi o x k
  | .not a => (subE f a).map .not
  | .low a => (subE f a).map .low
  | .sx a => (subE f a).map .sx
  | _ => none

def small1 (w : Width) (e : Option E) : Option (Width × E) := e.bind fun e => if nodes e ≤ 9 then some (w, e) else none

def subTop (f : Nat → Option (Width × E)) (w : Width) (e : E) : Option (Width × E) :=
  match e with
  | .var k i => match f i with
    | some (w', e') => if w' == w && k == w then some (w, e') else small1 w (subE f e)
    | none => none
  | e => small1 w (subE f e)

def symWalk (f : Nat → Option (Width × E)) (n : Nat) : Prog → List (Nat × List (Option (Width × E)))
  | .bind w (.val e) k => let v := subTop f w e; symWalk (fun i => if i == n then v else f i) (n + 1) k
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .loadN _ _ k => symWalk (fun i => if i == n then none else f i) (n + 1) k
  | .store _ _ _ _ k | .storeN _ _ _ _ k => symWalk f n k
  | .ite _ a b => symWalk f n a ++ symWalk f n b
  | .jump h as => [(h, as.map fun (w, e) => subTop f w e)]
  | .ret _ => []

def symBlk (b : Blk) (ps : List (Option (Width × E))) : List (Nat × List (Option (Width × E))) :=
  let (f, n) := b.moves.foldl (fun ((f, n) : (Nat → Option (Width × E)) × Nat) m => match m with
    | .bind w (.val e) => let v := subTop f w e; ((fun i => if i == n then v else f i), n + 1)
    | .store .. | .live .. => (f, n)
    | .ask .. | .deal .. => ((fun i => if i == n || i == n + 1 then none else f i), n + 2)
    | _ => ((fun i => if i == n then none else f i), n + 1)) ((fun i => (ps[i]?).getD none), ps.length)
  symWalk f n b.body

def symsOf (l : OLifted) (ws : List Width) : Array (List (Option (Width × E))) := Id.run do
  let bs := l.blocks.toArray
  let mut cur : Array (Option (List (Option (Width × E)))) := bs.map fun _ => none
  cur := cur.set! 0 (some (ws.zipIdx.map fun (w, i) => some (w, .var w i)))
  for _ in [0:4 * bs.size + 8] do
    let mut any := false
    for h in [0:bs.size] do
      if let some ps := cur[h]! then
        for (h', vs) in symBlk bs[h]! ps do
          if h' != 0 then
            match cur[h']! with
            | none => cur := cur.set! h' (some vs); any := true
            | some old =>
              let new := old.zipWith (fun a b => if a == b then a else none) vs
              if new != old then cur := cur.set! h' (some new); any := true
    if !any then break
  return cur.zipIdx.map fun (c, h) => if h == 0 then [] else c.getD []

structure Work where
  p : Plan
  gs : List Ghost
  ps : List PartTx
  cells : List CellT
  pargs : List Arg
  names : List String
  alive : Array (List Nat)
  st : Study
  lk : Look
  want : Array (List Nat) := #[]
  syms : Array (List (Option (Width × E))) := #[]
  deriving Inhabited

def Work.sym (w : Work) (h i : Nat) : Option (Width × E) := ((w.syms[h]?.getD [])[i]?).getD none

def Work.symAll (w : Work) (h : Nat) : List (Nat × Width × E) := ((w.syms[h]?.getD []).zipIdx).filterMap fun (e, i) => e.map fun (k, e) => (i, k, e)

def Work.fixSyms (w : Work) (h : Nat) (c : Cx) (as : Array Val) : Array Val :=
  let ρ := envOf (c.as.take (w.p.s.args.length + w.p.s.globs.length))
  (w.symAll h).foldl (fun as (i, k, e) => as.set! i (Val.mk k (e.ev ρ k))) as

def Plan.keyName (p : Plan) (k : PK) : String :=
  match k with
  | .arg i => s!"a{i}.toNat"
  | .glob m => s!"g{m}.toNat"
  | .kid k => s!"p{k}.toNat"
  | .num q off mw => s!"n{numIx p q off mw}"
  | .zero q _ => s!"z{q}"
  | .ghost j => s!"e{j}"

def Plan.farOf (p : Plan) (m : Smp) (q : Part) : Nat :=
  (if q.back == .lit 0 then p.s.tm m q.off else 0) + Nat.max (p.s.tm m q.rd) (p.s.tm m q.wr)

def Plan.cx (p : Plan) (gs : List Ghost) (m : Smp) : Cx :=
  let vals := m.vals.toList ++ gs.map fun g => p.s.tm m g.t
  let as := vals.zipIdx.map fun (v, i) => match p.s.args[i]? with
    | some a => valOf a.wd v
    | none => .x (BitVec.ofNat 64 v)
  let bufs := p.parts.zipIdx.map fun (q, k) =>
    (p.s.pid k, p.s.baseOf m k - BitVec.ofNat 64 (p.s.tm m q.back), p.farOf m q)
  { as := as, bufs := bufs.toArray }

def Tm.atoms (f : Tm → Option Nat) : Tm → List Nat
  | .add a b | .sub a b | .mul a b | .min a b | .max a b => a.atoms f ++ b.atoms f
  | .div a _ | .up a _ => a.atoms f
  | .ite _ x y a b => x.atoms f ++ y.atoms f ++ a.atoms f ++ b.atoms f
  | t => (f t).toList

def Tm.mults : Tm → List Nat
  | .mul (.lit k) b => k :: b.mults
  | .add a b | .sub a b | .mul a b | .min a b | .max a b => a.mults ++ b.mults
  | .div a _ | .up a _ => a.mults
  | .ite _ x y a b => x.mults ++ y.mults ++ a.mults ++ b.mults
  | _ => []

def Plan.pargs (p : Plan) (gs : List Ghost) (wide : List Nat := []) : List Arg :=
  let keys := p.s.keys
  let ix (k : PK) : Option Nat := keys.findIdx? (· == k)
  let f (t : Tm) : Option Nat := match t with
    | .arg i | .sarg i => if (p.s.argOf i).size > 0 then none else some i
    | .cell q off mw => ix (.num q off mw)
    | .first q => ix ((p.s.zeros.find? (·.1 == q)).map (fun (q, w) => PK.zero q w) |>.getD (.ghost 0))
    | _ => none
  let ints := (p.s.args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map (·.2)
  let used := (if ints.length ≤ 3 then ints else []) ++ (p.parts.flatMap fun q => [q.rd, q.wr, q.off, q.back].flatMap fun t => t.atoms f) ++ (List.range gs.length).map (keys.length + ·)
  keys.map (fun k => match k with
    | .arg i => { p.s.argOf i with cnt := .none, fields := [] }
    | .glob _ => { wd := .x, size := 1 }
    | .kid _ => { wd := .x, size := 8 }
    | _ => { wd := .x }) ++ gs.map (fun _ => { wd := .x }) ++
    [{ wd := .x, fl := true, fields := used.eraseDups.map fun j => ⟨0, 0, .arg j⟩ }] ++
    (((p.parts.flatMap fun q => [q.rd, q.wr, q.off, q.back].flatMap Tm.mults) ++ wide).eraseDups.filter fun k => 1 < k && k ≤ 4096).map fun k => { wd := .x, fl := true, size := k }

def rebase (ats : Array OutRow.Atom) (c c' : Cx) (as : Array Val) : Array Val := Id.run do
  let mut out := as
  for a in ats do
    if let .off i b k := a then
      let d := BitVec.ofNat 64 (natOf as[i]!) - (baseOf c b).1
      out := out.set! i (.x ((baseOf c' b).1 + d))
  return out

def roomy (p : Plan) (c : Cx) : Bool := c.bufs.all fun (_, b, n) => b.toNat + n < 2 ^ 64

structure Item where
  m : Smp
  c : Cx
  as : Array Val

structure Pool where
  items : Array (Array Item)

def shake (w : Work) (m : Smp) : R Smp := do
  let keys := w.p.s.keys.toArray
  let free := (Array.range keys.size).filter fun i => match keys[i]! with
    | .arg i => (w.p.s.argOf i).size == 0
    | .num _ _ _ | .zero _ _ => true
    | _ => false
  if free.isEmpty && w.p.s.pairs.isEmpty then return m
  let mut vals := m.vals
  let turns := 1 + (← below 2)
  for _ in [0:if free.isEmpty then 0 else turns] do
    let i ← pick free
    let bits := match keys[i]! with | .arg i => (w.p.s.argOf i).wd.bits | .num _ _ mw => 8 * mw.bytes | _ => 30
    let v ← match ← below 6 with
      | 0 => below 3000
      | 1 => below 3000
      | 2 => anyVal bits
      | _ => pick littles
    vals := vals.set! i (v % 2 ^ bits)
  for (i, j) in w.p.s.pairs do
    if vals[j]! != 0 && (← below 3) == 0 then
      let sz := (w.p.s.argOf j).size
      vals := vals.set! i (vals[i]! - vals[i]! % sz + (← below sz))
  for (k, idx) in w.p.s.keys.zipIdx do
    if let .num p off .x := k then
      if let some (kk, _, _) := w.p.s.kids.find? fun (_, p', o) => p' == p && o == off then vals := vals.set! idx (vals[w.p.s.pid kk]!)
  return { m with vals := vals }

def newValN (st : Study) (c : Cx) (as : Array Val) (a : OutRow.Atom) : R Nat := do
  match a with
  | .off _ b _ =>
    match ← below 8 with
    | 0 => return 2 ^ 64 - 1 - (← below 20)
    | 1 => return (baseOf c b).2 - (← below 9)
    | _ => newVal st c as a
  | _ => match ← below 6 with
    | 0 => return a.val c as + 1 + (← below 3)
    | 1 => match as[← below as.size]? with
      | some v => return natOf v
      | none => return 0
    | _ => newVal st c as a

def genN (w : Work) (pool : Pool) (h : Nat) (fs : List Fact) : R (Option Item) := do
  let items := pool.items[h]!
  if items.isEmpty then return none
  for _ in [0:24] do
    let k ← below items.size
    let some it := items[k]? | return none
    let m ← match ← below 4 with
      | 0 => shake w it.m
      | 1 => do
        let j ← below items.size
        pure ((items[j]?.map (·.m)).getD it.m)
      | _ => pure it.m
    let c := w.p.cx w.gs m
    if roomy w.p c && w.p.cond.all (condHolds w.p.s m) then
      if h == 0 then
        let n := it.as.size
        return some { m := m, c := c, as := (c.as.take n).toArray }
      let ats := w.st.atoms[h]!
      let mut as := w.fixSyms h c (rebase ats it.c c it.as)
      if !ats.isEmpty then
        let mut hit : List Nat := []
        for _ in [0:← below 4] do
          let a ← pick ats
          as := setAtom c as a (← newValN w.st c as a)
          hit := (a.idx.getD 0) :: hit
        let les := (fs.filterMap fun f => match f with | .le l r => some (Fact.eq l r) | _ => none).toArray
        if !les.isEmpty then
          for _ in [0:← below 3] do as ← solve c as (← pick les) []
        for _ in [0:3] do
          for f in fs do
            if !f.holds c as then as ← solve c as f hit
          as := w.fixSyms h c as
      if fs.all (·.holds c as) then return some { m := m, c := c, as := as }
  return none

structure Trial1 where
  bad : Option Nat := none
  lost : List (Nat × Fact × Option Fact) := []
  dead : List (Nat × Nat) := []
  m : Smp
  next : Option (Nat × Item) := none

def provs1 (w : Work) (ats : Array OutRow.Atom) : List Pv :=
  ats.toList.map fun a => match a with
    | .off _ b _ => match (List.range w.p.s.parts.size).find? fun k => w.p.s.pid k == b with
      | some k => .buf k
      | none => .plain
    | _ => .plain

def retHolds (s : Shape) (m : Smp) (r : BitVec 64) : Ret → Bool
  | .any => true
  | .num a b => s.tm m a ≤ r.toNat && r.toNat ≤ s.tm m b
  | .signed w b => r.toNat ≤ s.tm m b || 2 ^ (w.bits - 1) ≤ r.toNat
  | .into p a b null => (null && r.toNat == 0) || (s.tm m a ≤ (r - s.baseOf m p).toNat && (r - s.baseOf m p).toNat ≤ s.tm m b)

def trialN (w : Work) (pool : Pool) (facts : Array (List Fact)) (alive : Array (List Nat)) (h : Nat) (fs : List Fact) : R (Option Trial1) := do
  let some it ← genN w pool h fs | return none
  let known := (w.p.s.cellsOf it.m).filter fun (_, _, _, id) => h == 0 || alive[h]!.contains id
  let known := known.filter fun (a, n, _, id) => it.c.bufs.any fun (_, b, len) => (a - b).toNat + n ≤ len
  let bases := (Array.range w.p.s.parts.size).map (w.p.s.baseOf it.m)
  let ps := if h == 0 then (List.range it.as.size).map (fun i => match w.p.s.parts.findIdx? fun b => b == .arg i || b == .glob (i - w.p.s.args.length) with
    | some k => Pv.buf k | none => .plain) else provs1 w w.st.atoms[h]!
  let q0 : Run1 := { z := noMem, seed := ← rnd, free := true, known := known, bases := bases, alpha := (w.p.s.alpha ++ it.as.toList.map natOf).toArray }
  let (x, q) ← stepBlk w.p.l.o.u.sig.ret w.p.l.blocks.toArray[h]! it.as.toList ps q0
  let ok (e : Nat × BitVec 64 × Nat × Bool) : Bool :=
    w.p.parts.zipIdx.any fun (pt, k) =>
      let b := (baseOf it.c (w.p.s.pid k)).1 + BitVec.ofNat 64 (w.p.s.tm it.m pt.off)
      (e.2.1 - b).toNat + e.2.2.1 ≤ w.p.s.tm it.m (if e.2.2.2 then pt.wr else pt.rd)
  let bad := (q.acc.find? fun e => !ok e).map (·.1)
  match x with
  | .jump h' as' _ =>
    let lost := (facts[h']!.filter fun f => !f.holds it.c as'.toArray).map fun f => (h', f, weaker it.c as'.toArray f)
    let dead := (alive[h']!.filter fun id => q.gone.contains id || (h != 0 && !alive[h]!.contains id)).map fun id => (h', id)
    return some ⟨bad, lost, dead, it.m, some (h', ⟨it.m, it.c, as'.toArray⟩)⟩
  | .ret r _ => return some ⟨if bad.isNone && !retHolds w.p.s it.m r w.p.ret then some retFar else bad, [], [], it.m, none⟩
  | _ => return some ⟨bad, [], [], it.m, none⟩

def fitsN (w : Work) (pool : Pool) (facts : Array (List Fact)) (h : Nat) (fs : List Fact) (n : Nat) : R Bool := do
  for _ in [0:n] do
    match ← trialN w pool facts w.alive h fs with
    | none => pure ()
    | some t => if t.bad.isSome || !t.lost.isEmpty then return false
  return true

def wants (l : OLifted) (lk : Look) (n : Nat) : Array (List Nat) := Id.run do
  let mut w : Array (List Nat) := (Array.range n).map fun h => (lk.hits.toList.filterMap fun (h', _, id) => if h' == h then some id else none).eraseDups
  for _ in [0:n + 1] do
    for h in [0:n] do
      for j in jumpEs l.blocks.toArray[h]!.body do
        w := w.modify h fun a => (a ++ w[j.1]!).eraseDups
  return w

def lowGap (l r : Array Int) : Option Nat := Id.run do
  let mut m : Int := 1000
  for i in [0:l.size] do
    let d := r[i]! - l[i]!
    if d < m then m := d
    if d < 0 then return none
  return if m ≤ 64 then some m.toNat else none

def pairFacts (ats cnts : List OutRow.Atom) (mults : List Nat) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.size < 20 then return []
  let ss := ss.extract 0 250
  let col (k : Nat) (a : OutRow.Atom) : Array Int := ss.map fun (c, as) => ((k * a.val c as : Nat) : Int)
  let vars := ats.filter fun a =>
    let x := col 1 a
    x.any (· != x[0]!) && x.all (· < 2 ^ 40)
  let big := (mults.filter (1 < ·)).take 2
  let falls := big.map (fun k => (k, 1)) ++ [(1, 1)] ++ big.map fun k => (1, k)
  let sums := (1, 1) :: big.flatMap fun k => [(k, 1), (1, k)]
  let mut out : List Fact := []
  for (a, i) in vars.zipIdx do
    for (b, j) in vars.zipIdx do
      if i != j then
        if let some f := falls.findSome? fun (ka, kb) => (lowGap (col ka a) (col kb b)).map fun m => Fact.le ⟨[(ka, a)], m⟩ ⟨[(kb, b)], 0⟩ then
          out := out ++ [f]
      if i < j then
        for n in cnts do
          if let some f := sums.findSome? fun (ka, kb) =>
              (lowGap ((col ka a).zipWith (· + ·) (col kb b)) (col (max ka kb) n)).map fun m => Fact.le ⟨[(ka, a), (kb, b)], m⟩ ⟨[(max ka kb, n)], 0⟩ then
            out := out ++ [f]
  return out.take 14

def studyN (p : Plan) (lk : Look) (deep : Bool := false) : R (Work × Work × List Nat × Array Smp) := do
  let l := p.l
  let (gs, ps) := p.texts
  let cells := p.cells ps
  let pargs := p.pargs gs (lk.loads.toList.map fun (_, _, _, n, _) => n)
  let np (h : Nat) := (l.o.u.heads[h]?.map (·.params.length)).getD 0
  let hs := (List.range l.blocks.length).toArray
  let sane := lk.rows.map fun r => !r.off && p.cond.all (condHolds p.s r.m)
  let items := lk.heads.map fun hd => (hd.filter fun (t, _, _, _, _) => sane[t]?.getD false).map fun (_, m, as, _, _) => ({ m := m, c := p.cx gs m, as := as } : Item)
  let small := items.map fun l => l.filter fun it => it.c.bufs.all fun (_, _, n) => n < 2 ^ 26
  let items := (items.zip small).map fun (a, b) => if b.size ≥ 20 then b else a
  let alive := hs.map fun h =>
    let g := (lk.heads[h]!.filter fun (t, _, _, _, _) => sane[t]?.getD false).foldl (fun (g : List Nat) (_, _, _, _, x) => x.foldl (fun g i => if g.contains i then g else i :: g) g) []
    (List.range cells.length).filter fun i => !g.contains i
  let want := wants l lk hs.size
  let alive := (alive.zip want).map fun (a, b) => a.filter b.contains
  let ss := items.map fun l => l.map fun it => (it.c, it.as)
  let atoms := hs.map fun h => ((List.range (np h)).map (atomOf pargs ss[h]!)).toArray
  let bare (h : Nat) : OutRow.Atom → Bool
    | .arg _ => true
    | .par i => items[h]!.all fun it => natOf (it.as[i]!) ≥ 2 ^ 32
    | _ => false
  let syms := symsOf l (p.s.args.map (·.wd) ++ p.s.globs.map fun _ => .x)
  let plainAt (h i : Nat) : Bool := match ((syms[h]!)[i]?).getD none with | some (_, .var _ _) => true | _ => false
  let odd (h : Nat) : Fact → Bool
    | .mod l _ _ => l.ts.all fun (_, a) => bare h a
    | .eq l r => (l.ts ++ r.ts).all fun (_, a) => match a.idx with | some i => plainAt h i | none => true
    | _ => false
  let cntIx := pargs.flatMap fun a => a.fields.filterMap fun f => match f.cnt with | .arg j => some j | _ => none
  let cntAt : List OutRow.Atom := cntIx.eraseDups.map .arg
  let multsN := (pargs.filterMap fun a => if a.size > 1 && a.size ≤ 64 then some a.size else none).eraseDups
  let tidy (h : Nat) (it : Item) : Bool := atoms[h]!.all fun a => match a with
    | .off i b _ => (BitVec.ofNat 64 (natOf it.as[i]!) - (baseOf it.c b).1).toInt.natAbs < 2 ^ 27
    | _ => true
  let factsAt (pool : Pool) (h : Nat) : List Fact :=
    if h == 0 then [] else
    let ss := (pool.items[h]!.filter (tidy h)).map fun it => (it.c, it.as)
    let base := guess pargs (np h) ss
    let more := if !deep then [] else (pairFacts (atoms[h]!.toList.filter fun a => match a.idx with | some i => !plainAt h i | none => true) cntAt multsN ss).filter fun f => !base.contains f
    ((base ++ more).filter fun f => !odd h f).filter fun f => pool.items[h]!.all fun it => f.holds it.c it.as
  let facts := hs.map (factsAt ⟨items⟩)
  let st : Study := { l := l, args := pargs, seen := #[], atoms := atoms, facts := facts }
  let names := p.s.keys.map p.keyName ++ (List.range gs.length).map fun j => s!"e{j}"
  let mut w : Work := { p := p, gs := gs, ps := ps, cells := cells, pargs := pargs, names := names, alive := alive, st := st, lk := lk, want := want, syms := syms }
  let mut pool : Pool := ⟨items⟩
  let mut calm := 0
  for round in [0:20] do
    let mut any := false
    let mut fresh : Array (Array Item) := hs.map fun _ => #[]
    for h in hs do
      for _ in [0:if calm == 0 then 260 else 900] do
        if let some t ← trialN w pool w.st.facts w.alive h w.st.facts[h]! then
          if !t.lost.isEmpty || !t.dead.isEmpty then
            any := true
            w := { w with alive := t.dead.foldl (fun a (h, id) => a.modify h (·.filter (· != id))) w.alive }
            if round < 9 then
              if let some (h', it) := t.next then
                if fresh[h']!.size < 60 then fresh := fresh.modify h' (·.push it)
            else
              w := { w with st := { w.st with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) w.st.facts } }
    calm := if any then 0 else calm + 1
    if calm ≥ 2 then break
    if round < 9 then
      for h in hs do
        if !fresh[h]!.isEmpty then
          pool := ⟨pool.items.set! h (pool.items[h]! ++ fresh[h]!)⟩
          w := { w with st := { w.st with facts := w.st.facts.set! h (factsAt pool h) } }
  let mut weak : List Nat := []
  let mut bads : Array Smp := #[]
  for h in hs do
    for _ in [0:260] do
      if let some t ← trialN w pool w.st.facts w.alive h w.st.facts[h]! then
        if let some pc := t.bad then
          if !weak.contains pc then weak := weak ++ [pc]
          if pc != retFar && bads.size < 60 then bads := bads.push t.m
  let mut wide := w
  if weak.isEmpty then
    for (round, hi) in [(0, 3), (1, 8), (2, 8)] do
      for h in hs do
        for r in [0:hi] do
          if round > 0 || r == 2 then
            for f in w.st.facts[h]! do
              if rank f == r then
                let fs := w.st.facts[h]!.filter (· != f)
                if ← fitsN w pool (w.st.facts.set! h fs) h fs 300 then w := { w with st := { w.st with facts := w.st.facts.set! h fs } }
      if round == 0 then wide := w
  return (w, wide, weak, bads)

end A64Safe.Need
