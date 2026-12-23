import Linear.Row
import Linear.Words

open Checked Model

namespace Linear

structure Product where
  res : Nat
  left : Nat
  right : Nat
deriving DecidableEq, Repr

structure StepCert where
  place : Nat
  proofs : List (List Use)
deriving DecidableEq, Repr

structure BlockCert where
  inv : List Row := []
  typed : List Node := []
  products : List Product := []
  up : Option Nat := none
  proved : List StepCert := []
deriving DecidableEq, Repr

structure ProductStep where
  small : Nat
  large : Nat
  gap : Int
  uses : List Use
deriving DecidableEq, Repr

structure CheckCert where
  inst : Nat
  below : List Use
  nonneg : List Use := []
  steps : List ProductStep := []
deriving DecidableEq, Repr

structure FitCert where
  inst : Nat
  below : List Use
  above : List Use
deriving DecidableEq, Repr

structure EdgeCert where
  src : Nat
  target : Nat
  proofs : List (List Use)
  products : List Nat := []
deriving DecidableEq, Repr

structure Cert where
  blocks : List BlockCert
  edges : List EdgeCert
  checks : List CheckCert := []
  jumps : List (Nat × List (List Use)) := []
  post : List Row := []
  rets : List EdgeCert := []
  never : List (Nat × List (List Use)) := []
  fits : List FitCert := []
  calls : List Nat := []
deriving DecidableEq, Repr

def proofsSize (ps : List (List Use)) : Nat := (ps.map (fun p => p.length + 1)).sum

def rowsSize (rs : List Row) : Nat := (rs.map (fun r => r.terms.length + 1)).sum

def Cert.size (c : Cert) : Nat :=
  (c.blocks.map (fun B => rowsSize B.inv + B.typed.length + B.products.length
      + (B.proved.map (fun s => proofsSize s.proofs + 1)).sum + 1)).sum
    + (c.edges.map (fun E => proofsSize E.proofs + E.products.length + 1)).sum
    + (c.checks.map (fun K => K.below.length + K.nonneg.length + (K.steps.map (fun S => S.uses.length + 1)).sum + 1)).sum
    + (c.jumps.map (fun J => proofsSize J.2 + 1)).sum
    + rowsSize c.post
    + (c.rets.map (fun E => proofsSize E.proofs + E.products.length + 1)).sum
    + (c.never.map (fun J => proofsSize J.2 + 1)).sum
    + (c.fits.map (fun F => F.below.length + F.above.length + 1)).sum
    + c.calls.length
    + 1

structure Affine where
  terms : Lin
  rest : Int
deriving DecidableEq, Repr

def Affine.eval (ρ : Node → Int) (a : Affine) : Int := a.terms.eval ρ + a.rest

def Affine.plus (a b : Affine) : Affine := ⟨a.terms ++ b.terms, a.rest + b.rest⟩

def Affine.times (c : Int) (a : Affine) : Affine := ⟨a.terms.times c, c * a.rest⟩

def Affine.minus (a b : Affine) : Affine := a.plus (b.times (-1))

def number (z : Int) : Affine := ⟨[], z⟩

def one (n : Node) : Affine := ⟨[(1, n)], 0⟩

def atMost (a b : Affine) (w : Int) : Row := ⟨a.terms ++ b.terms.times (-1), b.rest + w - a.rest⟩

def equal (a b : Affine) : List Row := [atMost a b 0, atMost b a 0]

def TRUE : Row := ⟨[], 0⟩

def exactlyTwo : List Row → List Row
  | [] => [TRUE, TRUE]
  | [r] => [r, TRUE]
  | r :: s :: _ => [r, s]

def intType (P : Prog) (v : Nat) : Option (Bool × Nat) := (P.fn.valTy[v]?).bind (tyInt P.M)

def rangeRows (P : Prog) (n : Node) : List Row :=
  exactlyTwo (
    if n.k = ND_VAL then
      match intType P n.a with
      | some t => [atMost (number (W128.loZ t.1 t.2)) (one n) 0, atMost (one n) (number (W128.hiZ t.1 t.2)) 0]
      | none => []
    else if n.k = ND_LEN then [atMost (number 0) (one n) 0]
    else [])

def rangeOf (P : Prog) : Opnd → Option (Int × Int)
  | .val v => (intType P v).map (fun t => (W128.loZ t.1 t.2, W128.hiZ t.1 t.2))
  | .const c =>
    match P.fn.consts[c]? with
    | some (.int w) => some (w.toInt, w.toInt)
    | _ => none
  | _ => none

def intOpnd (P : Prog) : Opnd → Option Affine
  | .val v => (intType P v).map (fun _ => one (nodeVal v))
  | .const c =>
    match P.fn.consts[c]? with
    | some (.int w) => some (number w.toInt)
    | _ => none
  | _ => none

def natOpnd (P : Prog) (o : Opnd) : Option Affine :=
  match rangeOf P o with
  | some (lo, _) => if 0 ≤ lo then intOpnd P o else none
  | none => none

def arith (P : Prog) (I : Inst) : Option Affine :=
  match I.args with
  | [x, y] => do
    let a ← intOpnd P x
    let b ← intOpnd P y
    if I.op = .add then some (a.plus b)
    else if I.op = .sub then some (a.minus b)
    else if I.op = .other MUL then
      if b.terms = [] then some (a.times b.rest)
      else if a.terms = [] then some (b.times a.rest)
      else none
    else none
  | _ => none

def wrapped (m : Level) (P : Prog) (I : Inst) : Option Affine :=
  if m = .full then
    match I.args with
    | [x, y] => do
      let a ← intOpnd P x
      let b ← intOpnd P y
      if I.op = .other ADD_WRAP then some (a.plus b)
      else if I.op = .other SUB_WRAP then some (a.minus b)
      else none
    | _ => none
  else none

def fitGoals (t : Bool × Nat) (e : Affine) : List Row :=
  [atMost (number (W128.loZ t.1 t.2)) e 0, atMost e (number (W128.hiZ t.1 t.2)) 0]

def bitRows (m : Level) (P : Prog) (I : Inst) (bits : Nat) (v : Affine) : Option (List Row) :=
  match I.args with
  | [x, y] => do
    let a ← natOpnd P x
    let b ← natOpnd P y
    if I.op = .subSat then some [atMost (a.minus b) v 0, atMost v a 0]
    else if I.op = .and then some [atMost v a 0, atMost v b 0]
    else if I.op = .rem then some [atMost v b (-1), atMost v a 0]
    else if I.op = .shr then
      if b.terms = [] ∧ b.rest < bits then
        let unit : Int := 2 ^ b.rest.toNat
        some [atMost (v.times unit) a 0, atMost a (v.times unit) (unit - 1)]
      else some [atMost v a 0]
    else if m = .full ∧ I.op = .other DIV then
      if b.terms = [] then some [atMost (v.times b.rest) a 0, atMost a (v.times b.rest) (b.rest - 1)]
      else some [atMost v a 0]
    else none
  | _ => none

def copied (P : Prog) (I : Inst) (t : Bool × Nat) : Option Affine :=
  if I.op = .sliceLen then
    match I.args with
    | [.val s] => some (one (nodeLen s))
    | [.str n] => some (number n)
    | _ => none
  else if I.op = .cast ∨ I.op = .castWrap ∨ I.op = .castSat then
    match I.args with
    | [x] => do
      let (lo, hi) ← rangeOf P x
      if W128.loZ t.1 t.2 ≤ lo ∧ hi ≤ W128.hiZ t.1 t.2 then intOpnd P x else none
    | _ => none
  else none

def resultRows (m : Level) (P : Prog) (I : Inst) (r : Nat) : List Row :=
  if I.op = .sliceMake then
    match I.args with
    | [_, y] => ((natOpnd P y).map (fun n => equal (one (nodeLen r)) n)).getD []
    | _ => []
  else
    match intType P r with
    | none => []
    | some t =>
      match arith P I, copied P I t with
      | some e, _ => equal (one (nodeVal r)) e
      | none, some e => equal (one (nodeVal r)) e
      | none, none => if t.1 then [] else (bitRows m P I t.2 (one (nodeVal r))).getD []

def passedRows (P : Prog) (I : Inst) : List Row :=
  match I.args with
  | [x, y] =>
    match natOpnd P x, natOpnd P y with
    | some i, some n => if I.op = .checkBounds then [atMost i n (-1)] else []
    | _, _ => []
  | _ => []

def RESULT : Nat := NONE

def passed (P : Prog) (n : Node) (isInt : Bool) : Opnd → Option Affine
  | .val v => some (one { n with a := v })
  | .str len => if n.k = ND_LEN then some (number len) else none
  | .const c => if n.k = ND_VAL ∧ isInt then intOpnd P (.const c) else none
  | _ => none

def substWith (f : Node → Option Affine) : Lin → Option Affine
  | [] => some (number 0)
  | (c, n) :: rest => do
    let a ← f n
    let b ← substWith f rest
    some ((a.times c).plus b)

def Row.through (f : Node → Option Affine) (r : Row) : Option Row :=
  (substWith f r.terms).map (fun a => ⟨a.terms, r.bound - a.rest⟩)

structure Promise where
  params : List Nat
  rows : List Row
  needs : List Row := []

abbrev Promises := Nat → Promise

def noPromises : Promises := fun _ => { params := [], rows := [] }

def onArgs (P : Prog) (params : List Nat) (args : List Opnd) (n : Node) : Option Affine :=
  if n.k = ND_VAL ∨ n.k = ND_LEN then (params.idxOf? n.a).bind (fun i => (args[i]?).bind (passed P n true)) else none

def onCall (P : Prog) (params : List Nat) (args : List Opnd) (res : Option Nat) (n : Node) : Option Affine :=
  if n.a = RESULT then res.map (fun r => one { n with a := r }) else onArgs P params args n

def PROMISE : Nat := 3

def callRows (P : Prog) (S : Promises) (I : Inst) : List Row :=
  match I.op, I.args with
  | .call, .func g :: args =>
    if I.args.length ≤ WIDTH ∧ (P.M.fns[g]?).any (fun fn => !fn.known.contractFailed) then
      ((S g).rows.take 2).filterMap (fun r =>
        if r.terms.length ≤ PROMISE ∧ r.terms.all (fun t => t.2.k = ND_VAL || t.2.k = ND_LEN)
        then r.through (onCall P (S g).params args I.res) else none)
    else []
  | _, _ => []

def needless (S : Promises) (I : Inst) : Bool :=
  match I.args with
  | .func g :: _ => (S g).needs = []
  | _ => true

def instRows (m : Level) (P : Prog) (S : Promises) (shown : Bool) (I : Inst) : List Row :=
  exactlyTwo (
    if I.op = .call then (if shown || needless S I then callRows P S I else [])
    else match I.res with
      | some r =>
        match shown, wrapped m P I with
        | true, some e => equal (one (nodeVal r)) e
        | _, _ => resultRows m P I r
      | none => passedRows P I)

structure Index where
  inst : Nat → Option (Nat × Nat)
  param : Nat → Option (Nat × Nat)

def paramSites (bs : List Block) : List (Nat × Nat × Nat) :=
  bs.zipIdx.flatMap (fun B => B.1.params.zipIdx.map (fun p => (B.2, p.2, p.1)))

def indexOf (bs : List Block) : Index where
  inst := (flat bs).foldl (fun f s => match s.2.2.res with
    | some r => upd f r (some (s.1, s.2.1))
    | none => f) (fun _ => none)
  param := (paramSites bs).foldl (fun f s => upd f s.2.2 (some (s.1, s.2.1))) (fun _ => none)

def Index.kept (ix : Index) (b j v : Nat) : Bool :=
  match ix.inst v with
  | some (d, i) => decide (d ≠ b) || decide (i < j)
  | none => true

def Index.paramOf (ix : Index) (t : Nat) (params : List Nat) (v : Nat) : Option Nat :=
  match ix.param v with
  | some (d, k) => if d = t ∧ params[k]? = some v then some k else none
  | none => none

def Index.inside (ix : Index) (chain : List Nat) (v : Nat) : Bool :=
  (ix.inst v).all (fun s => chain.contains s.1) && (ix.param v).all (fun s => chain.contains s.1)

def compareOf (ix : Index) (b : Nat) (insts : List Inst) : Nat → Opnd → Bool → Option (Inst × Bool)
  | fuel + 1, .val v, holds => do
    let (d, j) ← ix.inst v
    let I ← insts[j]?
    if d = b ∧ I.res = some v then
      if I.op = .not then
        match I.args with
        | [x] => compareOf ix b insts fuel x (!holds)
        | _ => none
      else some (I, holds)
    else none
  | _, _, _ => none

def rowsWhen (P : Prog) (I : Inst) (holds : Bool) : Option (List Row) :=
  match I.args with
  | [x, y] => do
    let a ← intOpnd P x
    let b ← intOpnd P y
    match I.op, holds with
    | .lt, true | .ge, false => some [atMost a b (-1)]
    | .ge, true | .lt, false => some [atMost b a 0]
    | .le, true | .gt, false => some [atMost a b 0]
    | .gt, true | .le, false => some [atMost b a (-1)]
    | .eq, true | .ne, false => some (equal a b)
    | _, _ => none
  | _ => none

def productOf (P : Prog) (I : Inst) : Option Product :=
  match I.args, I.res with
  | [.val a, .val b], some r =>
    if I.op = .other MUL ∧ (intType P a).isSome ∧ (intType P b).isSome ∧ (intType P r).isSome then some ⟨r, a, b⟩
    else none
  | _, _ => none

def upOf (c : Cert) (b : Nat) : Option Nat :=
  match (c.blocks[b]?).bind (·.up) with
  | some d => if d < b then some d else none
  | none => none

def chainFrom (c : Cert) : Nat → Nat → List Nat
  | 0, b => [b]
  | fuel + 1, b =>
    b :: (match upOf c b with
      | some d => chainFrom c fuel d
      | none => [])

def Cert.chain (c : Cert) (b : Nat) : List Nat := chainFrom c b b

def BlockCert.shown (k : BlockCert) (j : Nat) : Bool := k.proved.any (fun s => s.place = j)

def ownRows (m : Level) (P : Prog) (S : Promises) (B : Block) (k : BlockCert) : List Row :=
  k.inv ++ k.typed.flatMap (rangeRows P) ++ B.insts.zipIdx.flatMap (fun p => instRows m P S (k.shown p.2) p.1)

def ownProducts (P : Prog) (B : Block) (k : BlockCert) : List (Option Product) :=
  k.products.map some ++ B.insts.map (productOf P)

def atBlock {α : Type} (P : Prog) (c : Cert) (f : Block → BlockCert → List α) (d : Nat) : List α :=
  match P.bs[d]?, c.blocks[d]? with
  | some B, some k => f B k
  | _, _ => []

def fromAbove {α : Type} (P : Prog) (c : Cert) (f : Block → BlockCert → List α) (b : Nat) : List α :=
  (c.chain b).tail.reverse.flatMap (atBlock P c f)

structure View where
  block : Block
  inv : List Row
  carried : List Product
  proved : List StepCert
  chain : List Nat
  base : Nat
  facts : List Row
  start : Nat
  products : List (Option Product)

def viewOf (m : Level) (P : Prog) (S : Promises) (c : Cert) (b : Nat) (B : Block) (k : BlockCert) : View where
  block := B
  inv := k.inv
  carried := k.products
  proved := k.proved
  chain := c.chain b
  base := (fromAbove P c (ownRows m P S) b).length + (k.inv.length + 2 * k.typed.length)
  facts := fromAbove P c (ownRows m P S) b ++ ownRows m P S B k
  start := (fromAbove P c (ownProducts P) b).length + k.products.length
  products := fromAbove P c (ownProducts P) b ++ ownProducts P B k

def viewsOf (m : Level) (P : Prog) (S : Promises) (c : Cert) : List View :=
  (P.bs.zip c.blocks).zipIdx.map (fun p => viewOf m P S c p.2 p.1.1 p.1.2)

def View.before (V : View) (j : Nat) : List Row := V.facts.take (V.base + 2 * j)

def View.product (V : View) (j ref : Nat) : Option Product :=
  if ref < V.start + j then (V.products[ref]?).join else none

def Opnd.stays (named : Nat → Bool) : Opnd → Bool
  | .val v => named v
  | _ => true

def closed (ix : Index) (chain : List Nat) (B : Block) (k : BlockCert) : Bool :=
  k.inv.all (fun r => r.terms.all (fun t => ix.inside chain t.2.a))
    && k.products.all (fun p => ix.inside chain p.res && ix.inside chain p.left && ix.inside chain p.right)
    && B.insts.all (fun I => decide (WIDTH < I.args.length) ||
      (I.args.all (Opnd.stays (ix.inside chain)) && I.res.all (ix.inside chain)))

def closedAt (P : Prog) (ix : Index) (c : Cert) (d : Nat) : Bool :=
  match P.bs[d]?, c.blocks[d]? with
  | some B, some k => closed ix (c.chain d) B k
  | _, _ => false

def commonFactor (p q : Product) : Option (Nat × Nat × Nat) :=
  if p.right = q.right then some (p.left, q.left, p.right)
  else if p.right = q.left then some (p.left, q.right, p.right)
  else if p.left = q.right then some (p.right, q.left, p.left)
  else if p.left = q.left then some (p.right, q.right, p.left)
  else none

structure Scaling where
  lower : Row
  upper : Row

def scalingOf (P : Prog) (V : View) (j : Nat) (s : ProductStep) : Option Scaling := do
  let p ← V.product j s.small
  let q ← V.product j s.large
  let (a, b, w) ← commonFactor p q
  let factor ← natOpnd P (.val w)
  some {
    lower := atMost ((one (nodeVal a)).plus (number s.gap)) (one (nodeVal b)) 0
    upper := atMost ((one (nodeVal p.res)).plus (factor.times s.gap)) (one (nodeVal q.res)) 0 }

def condRows (P : Prog) (ix : Index) (b : Nat) (V : View) (c : Opnd) (holds : Bool) : Option (List Row) :=
  (compareOf ix b V.block.insts (NOT_DEPTH + 1) c holds).bind (fun k => rowsWhen P k.1 k.2)

structure Edge where
  src : Nat
  target : Nat
  args : List Opnd
  cond : Option (Opnd × Bool)

def termEdges (b : Nat) : Term → List Edge
  | .br t a => [⟨b, t, a, none⟩]
  | .cbr c t ta f fa => [⟨b, t, ta, some (c, true)⟩, ⟨b, f, fa, some (c, false)⟩]
  | .switch _ ts => ts.map (fun p => ⟨b, p.1, p.2, none⟩)
  | _ => []

def edgesOf (bs : List Block) : List Edge := bs.zipIdx.flatMap (fun B => termEdges B.2 B.1.term)

def retsOf (bs : List Block) : List (Nat × Option Opnd) :=
  bs.zipIdx.flatMap (fun B => match B.1.term with
    | .ret o => [(B.2, o)]
    | _ => [])

def onEdge (P : Prog) (ix : Index) (t : Nat) (params : List Nat) (args : List Opnd) (n : Node) : Option Affine :=
  match ix.paramOf t params n.a with
  | none => some (one n)
  | some k => (args[k]?).bind (passed P n (intType P n.a).isSome)

def onReturn (P : Prog) (o : Option Opnd) (n : Node) : Option Affine :=
  if n.a = RESULT then o.bind (passed P n true) else some (one n)

def Timed.of (b : Bool) (cost : Nat) : Timed Bool := ⟨b, cost⟩

def Timed.and (a b : Timed Bool) : Timed Bool :=
  ⟨a.val && b.val, a.cost + if a.val then b.cost else 0⟩

infixr:35 " andThen " => Timed.and

def Timed.each {α : Type} (l : List α) (f : α → Timed Bool) : Timed Bool :=
  ⟨l.all (fun a => (f a).val), (l.map (fun a => (f a).cost + 1)).sum + 1⟩

def proveAll (facts : List Row) (goals : List Row) (proofs : List (List Use)) : Timed Bool :=
  .of (goals.length = proofs.length) 1 andThen
  .each (goals.zip proofs) (fun g => prove facts g.2 g.1)

def proveThrough (facts : List Row) (f : Node → Option Affine) (rows : List Row) (proofs : List (List Use)) : Timed Bool :=
  .of (rows.length = proofs.length) 1 andThen
  .each (rows.zip proofs) (fun g =>
    match (if g.1.terms.length ≤ WIDTH then g.1.through f else none) with
    | some goal => .of true (WIDTH + 1) andThen prove facts g.2 goal
    | none => .of false (WIDTH + 1))

def operandsKept (ix : Index) (b j : Nat) (I : Inst) : Bool :=
  decide (WIDTH < I.args.length) || I.args.all (Opnd.stays (ix.kept b j))

def nestOk (P : Prog) (ix : Index) (c : Cert) (b : Nat) (k : BlockCert) : Timed Bool :=
  match k.up with
  | none => .of true 1
  | some d => .of (decide (d < b) && closedAt P ix c d) 2

def stepOk (m : Level) (P : Prog) (S : Promises) (V : View) (s : StepCert) : Timed Bool :=
  match V.block.insts[s.place]? with
  | none => .of false 1
  | some I =>
    if I.op = .call then
      match I.args with
      | .func g :: args => .of true 1 andThen proveThrough (V.before s.place) (onArgs P (S g).params args) (S g).needs s.proofs
      | _ => .of false 1
    else
      match wrapped m P I, I.res.bind (intType P) with
      | some e, some t => .of true 4 andThen proveAll (V.before s.place) (fitGoals t e) s.proofs
      | _, _ => .of false 4

def callOk (P : Prog) (sites : List (Nat × Nat × Inst)) (views : List View) (q : Nat) : Timed Bool :=
  .of (match sites[q]? with
    | some (b, j, I) =>
      match I.args, views[b]? with
      | .func g :: _, some V => decide (I.op = .call) && (progAt P.M g).isSome && V.proved.any (fun s => s.place = j)
      | _, _ => false
    | none => false) 4

def indexOk (P : Prog) (ix : Index) : Timed Bool :=
  .each (flat P.bs) (fun s =>
    .of (s.2.2.res.all (fun r => ix.inst r = some (s.1, s.2.1)) && operandsKept ix s.1 s.2.1 s.2.2) (WIDTH + 1)) andThen
  .each (paramSites P.bs) (fun s => .of (ix.param s.2.2 = some (s.1, s.2.1)) 1)

def rowOk (names : Nat → Bool) (r : Row) : Timed Bool :=
  .of (r.terms.length ≤ WIDTH) 1 andThen
  .each r.terms (fun t => .of ((t.2.k = ND_VAL || t.2.k = ND_LEN) && names t.2.a) 1)

def blockOk (ix : Index) (b : Nat) (V : View) : Timed Bool :=
  .each V.inv (rowOk (ix.kept b 0)) andThen
  .each V.carried (fun p =>
    .of (decide (b ≠ 0) && ix.kept b 0 p.res && ix.kept b 0 p.left && ix.kept b 0 p.right) 3)

def sameProduct (f : Node → Option Affine) (V : View) (p : Product) (ref : Nat) : Bool :=
  match V.product V.block.insts.length ref with
  | some q =>
    decide (f (nodeVal p.res) = some (one (nodeVal q.res))) && decide (f (nodeVal p.left) = some (one (nodeVal q.left)))
      && decide (f (nodeVal p.right) = some (one (nodeVal q.right)))
  | none => false

def edgeOk (P : Prog) (ix : Index) (views : List View) (e : Edge) (k : EdgeCert) : Timed Bool :=
  .of (k.src = e.src ∧ k.target = e.target) 1 andThen
  match views[e.src]?, views[e.target]? with
  | some V, some T =>
    let rows := match e.cond with
      | some (c, holds) => (condRows P ix e.src V c holds).getD []
      | none => []
    let place := onEdge P ix e.target T.block.params e.args
    .of (T.chain.tail.head?.all (V.chain.contains ·)) 2 andThen
    .of (T.carried.length = k.products.length) 20 andThen
    .each (T.carried.zip k.products) (fun p => .of (sameProduct place V p.1 p.2) 8) andThen
    proveThrough (V.facts ++ rows) place T.inv k.proofs
  | _, _ => .of false 1

def checkOk (P : Prog) (sites : List (Nat × Nat × Inst)) (views : List View) (k : CheckCert) : Timed Bool :=
  match sites[k.inst]? with
  | some (b, j, ⟨.checkBounds, [x, n], _, _⟩) =>
    match views[b]?, intOpnd P x, intOpnd P n with
    | some V, some i, some len =>
      .each k.steps (fun s => match scalingOf P V j s with
        | some r => .of true 8 andThen prove (V.before j) s.uses r.lower
        | none => .of false 8) andThen
      prove (V.before j ++ k.steps.map (fun s => ((scalingOf P V j s).map (·.upper)).getD TRUE)) k.below
        (atMost i len (-1)) andThen
      if (natOpnd P x).isSome then .of true 1 else prove (V.before j) k.nonneg (atMost (number 0) i 0)
    | _, _, _ => .of false 1
  | _ => .of false 1

def branchOk (P : Prog) (ix : Index) (views : List View) (holds : Bool) (k : Nat × List (List Use)) : Timed Bool :=
  match views[k.1]? with
  | some V =>
    match V.block.term with
    | .cbr c _ _ _ _ =>
      match condRows P ix k.1 V c holds with
      | some goals => .of true 20 andThen proveAll V.facts goals k.2
      | none => .of false 20
    | _ => .of false 1
  | none => .of false 1

def fitOk (P : Prog) (sites : List (Nat × Nat × Inst)) (views : List View) (k : FitCert) : Timed Bool :=
  match sites[k.inst]? with
  | some (b, j, I) =>
    match views[b]?, I.res.bind (intType P), arith P I with
    | some V, some t, some e =>
      prove (V.before j) k.below (atMost (number (W128.loZ t.1 t.2)) e 0) andThen
      prove (V.before j) k.above (atMost e (number (W128.hiZ t.1 t.2)) 0)
    | _, _, _ => .of false 1
  | none => .of false 1

def fromEntry (ix : Index) (params : List Nat) (v : Nat) : Bool :=
  decide (v = RESULT) || ((ix.inst v).isNone && (ix.paramOf 0 params v).isSome)

def postOk (P : Prog) (ix : Index) (edges : List Edge) (views : List View) (c : Cert) : Timed Bool :=
  let rets := retsOf P.bs
  if c.post = [] then .of (c.rets = []) 1 else
    .each c.post (rowOk (fromEntry ix (blockAt P.bs 0).params)) andThen
    .of (edges.all (fun e => decide (e.target ≠ 0))) (c.edges.length + 1) andThen
    .of (rets.length = c.rets.length) (P.bs.length + 1) andThen
    .each (rets.zip c.rets) (fun r =>
      match views[r.1.1]? with
      | some V => .of (r.2.src = r.1.1) 1 andThen proveThrough V.facts (onReturn P r.1.2) c.post r.2.proofs
      | none => .of false 1)

def closedCost (B : Block) (k : BlockCert) : Nat := rowsSize k.inv + 3 * k.products.length + (WIDTH + 2) * B.insts.length

def buildCost (m : Level) (P : Prog) (S : Promises) (c : Cert) : Nat :=
  (List.zipWith (fun B k => rowsSize (ownRows m P S B k) + (ownProducts P B k).length + closedCost B k
    + B.insts.length + B.params.length + 1) P.bs c.blocks).sum + 1

def acceptAt (m : Level) (P : Prog) (S : Promises) (c : Cert) : Timed Bool :=
  let ix := indexOf P.bs
  let sites := flat P.bs
  let edges := edgesOf P.bs
  let views := viewsOf m P S c
  .of (P.bs.length = c.blocks.length) (buildCost m P S c) andThen
  indexOk P ix andThen
  .each c.blocks.zipIdx (fun k => nestOk P ix c k.2 k.1) andThen
  .each views.zipIdx (fun V => blockOk ix V.2 V.1) andThen
  .each views (fun V => .each V.proved (stepOk m P S V)) andThen
  .of (edges.length = c.edges.length) (c.edges.length + P.bs.length + 1) andThen
  .each (edges.zip c.edges) (fun e => edgeOk P ix views e.1 e.2) andThen
  .each c.checks (checkOk P sites views) andThen
  .each c.jumps (branchOk P ix views true) andThen
  .each c.never (branchOk P ix views false) andThen
  .each c.fits (fitOk P sites views) andThen
  .each c.calls (callOk P sites views) andThen
  postOk P ix edges views c

def acceptWith (P : Prog) (S : Promises) (c : Cert) : Timed Bool := acceptAt .plain P S c

def accept (P : Prog) (c : Cert) : Timed Bool := acceptWith P noPromises c

def acceptFull (P : Prog) (c : Cert) : Timed Bool := acceptAt .full P noPromises c

def RowsHold (σ : Env) (rs : List Row) : Prop := ∀ r ∈ rs, r.Holds (nodeInt σ)

def Cert.pre (c : Cert) : List Row := ((c.blocks[0]?).map (·.inv)).getD []

def paramNode (args : List Val) (ps : List Nat) (n : Node) : Int :=
  match ps.idxOf? n.a with
  | none => 0
  | some i =>
    match args[i]? with
    | none => 0
    | some x =>
      if n.k = ND_VAL then (match x with | .int z => z | _ => 0)
      else if n.k = ND_LEN then lenOf x
      else 0

def resultNode (args : List Val) (ps : List Nat) (v : Option Val) (n : Node) : Int :=
  if n.a = RESULT then
    match v with
    | none => 0
    | some x =>
      if n.k = ND_VAL then (match x with | .int z => z | _ => 0)
      else if n.k = ND_LEN then lenOf x
      else 0
  else paramNode args ps n

def Asked (S : Promises) (g : Nat) (ys : List Val) : Prop :=
  ∀ r ∈ (S g).needs, r.Holds (paramNode ys (S g).params)

def Promised (S : Promises) (C : CallRel) : Prop :=
  ∀ g ys v, C g ys v → Asked S g ys → ∀ r ∈ (S g).rows, r.Holds (resultNode ys (S g).params v)

end Linear
