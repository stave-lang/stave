import IrLate.Verify
set_option autoImplicit false

namespace Ir.Late.Seek

open Elide Checked
open Elide.Seek (Fact facts fromBlock gather chain Laid Told Reads readsOf vowsOf rowsFor swearAll only owned lost pairing shape testOf called)

abbrev Spot := Nat
def spot (n : Node) : Spot := ((n.a * 4294967296 + n.b) * 8) + n.k

abbrev Graph := Std.TreeMap Spot (List Fact)

def put (G : Graph) (f : Fact) : Graph := G.insert (spot f.frm) (f :: G.getD (spot f.frm) [])

def rangeOf (cx : Cx) (v : Nat) : List Fact :=
  let t := cx.intTyOf v
  if t.1 then facts SRC_RANGE v (.ok [(NZERO, nodeVal v, W128.negRaw (W128.intRange t.2.1 t.2.2).1), (nodeVal v, NZERO, (W128.intRange t.2.1 t.2.2).2)])
  else []

abbrev Seen := Std.TreeMap Nat Unit

def valsOf (fs : List Fact) (s : Seen) : Seen :=
  let add := fun (s : Seen) (n : Node) => if n.k == ND_VAL then s.insert n.a () else s
  fs.foldl (fun s f => add (add s f.frm) f.to) s

abbrev Best := Std.TreeMap Spot (Int × List Fact)

def relax (G : Graph) (st : Best × List Node) (n : Node) : Best × List Node :=
  match st.1[spot n]? with
  | none => st
  | some (d, p) => (G.getD (spot n) []).foldl (fun st f =>
      let e := d + f.z
      match st.1[spot f.to]? with
      | some (o, _) => if e < o then (st.1.insert (spot f.to) (e, f :: p), f.to :: st.2) else st
      | none => (st.1.insert (spot f.to) (e, f :: p), f.to :: st.2)) st

def settle (G : Graph) : Nat → Best × List Node → Best
  | 0, st => st.1
  | n + 1, st => if st.2.isEmpty then st.1 else settle G n (st.2.reverse.foldl (relax G) (st.1, []))

structure Field where
  graph : Graph
  zero : Best

def reachFrom (G : Graph) (a : Node) : Best := settle G 24 (((∅ : Best).insert (spot a) (0, [])), [a])

def fieldAt (l : Laid) (more : List Fact) (b k : Nat) (vs : List Nat) : Field :=
  let fs := more ++ gather l.sight.hints.par l.per b k
  let seen := valsOf fs (vs.foldl (fun s v => s.insert v ()) (∅ : Seen))
  let G := seen.foldl (fun G v _ => (rangeOf l.cx v).foldl put G) (fs.foldl put (∅ : Graph))
  ⟨G, reachFrom G NZERO⟩

def least (D : Best) (n : Node) : Option Int := (D[spot n]?).map (·.1)
def wayTo (D : Best) (n : Node) : Option (List WEdge) := (D[spot n]?).map fun p => p.2.reverse.map Fact.edge

def toWord (z : Int) : W128 := words z

def bounded (T : Types) (cx : Cx) (args : List Ir.Opnd) (D : Node → Best) (r : SumRow) : Option (List WEdge) :=
  (goalAt T cx args r).bind fun g =>
    if g.a == g.b && 0 ≤ g.w.toInt then some [] else
    match (D g.a)[spot g.b]? with
    | some (d, p) => if d ≤ g.w.toInt then some (p.reverse.map Fact.edge) else none
    | none => none

def nodeOf (T : Types) (cx : Cx) (args : List Ir.Opnd) (k : Nat) : Option ValOff := sideOf T cx args TM_PARAM k

def spanOf (o : Arith) (bits : Nat) (T : Types) (cx : Cx) (args : List Ir.Opnd) (fl : Field) : List Span :=
  match nodeOf T cx args 0, nodeOf T cx args 1 with
  | some a, some b =>
    let fromA := reachFrom fl.graph a.n
    let fromB := reachFrom fl.graph b.n
    let hi (D : Best) (v : ValOff) := (least D NZERO).map fun d => words (d + v.k.toInt)
    let lo (v : ValOff) := (least fl.zero v.n).map fun d => words (d - v.k.toInt)
    let xhi := if a.n == NZERO then some a.k else hi fromA a
    let yhi := if b.n == NZERO then some b.k else hi fromB b
    let xlo := if a.n == NZERO then some (words (-a.k.toInt)) else lo a
    let ylo := if b.n == NZERO then some (words (-b.k.toInt)) else lo b
    match o with
    | .sub =>
      let low := (least fromB a.n).map fun d => words (d + b.k.toInt - a.k.toInt)
      let top := (least fromA b.n).map fun d => words (d + a.k.toInt - b.k.toInt)
      [{ low := low }, { xlo, yhi }, { low := low, xhi, ylo }, { xlo, yhi, xhi, ylo }, { low := low, top := top }]
    | .shl => [{ yhi := some (words (bits - 1)), ylo := some (words 0) }]
    | _ => [{ xhi, yhi }, { xhi, xlo, yhi, ylo }]
  | _, _ => []

abbrev Sides := Ir.Opnd → Option Box

def better (o : Option W128) (z : Option Int) : Option W128 := match o, z with
  | some w, some z => if w.toInt < z then some w else none
  | o, _ => o

def Span.trim (s : Span) (a b : Option Box) : Span :=
  { s with xhi := better s.xhi (a.map (·.2)), xlo := better s.xlo (a.map (-·.1)), yhi := better s.yhi (b.map (·.2)), ylo := better s.ylo (b.map (-·.1)) }

def comings (x : Array Ir.Block) : Std.TreeMap Nat (List (List Ir.Opnd)) :=
  x.foldl (fun m b => (exits b.term).foldl (fun m t => m.insert t.blk (t.args :: m.getD t.blk [])) m) ∅

def narrow (T : Types) (H : Hulls) (r : Vid) (t : Ty) (b : Option Box) : Hulls :=
  match b, T.key t with
  | some b, .int g w => if (IT.mk g w.bits).lo < b.1 || b.2 < (IT.mk g w.bits).hi then H.insert r b else H
  | _, _ => H

def joined (S : Sides) (j : Nat) : List (List Ir.Opnd) → Option Box
  | [] => none
  | [a] => (a[j]?).bind S
  | a :: as => match (a[j]?).bind S, joined S j as with
    | some p, some q => some (join p q)
    | _, _ => none

def hullPass (T : Elide.Tab) (K : Kinds) (from_ : Std.TreeMap Nat (List (List Ir.Opnd))) (x : Array Ir.Block) (H : Hulls) : Hulls :=
  x.toList.zipIdx.foldl (fun H b =>
    let H := if b.2 == 0 then H else
      let ways := from_.getD b.2 []
      b.1.params.zipIdx.foldl (fun H p => narrow T.B.types H p.1.1 p.1.2 (joined (side T.B.types H K) p.2 ways)) H
    b.1.insts.foldl (fun H i => match i.res, i.ty with
      | some r, some t => narrow T.B.types H r t (H.inst T K i)
      | _, _ => H) H) H

def rise (T : Elide.Tab) (K : Kinds) (from_ : Std.TreeMap Nat (List (List Ir.Opnd))) (x : Array Ir.Block) (wide : Bool) (H : Hulls) : Hulls :=
  let whole := fun (t : Ty) => match T.B.types.key t with
    | .int g w => some ((IT.mk g w.bits).lo, (IT.mk g w.bits).hi)
    | _ => none
  let known := fun (H : Hulls) (o : Ir.Opnd) => match o with
    | .val v => H[v]?
    | o => side T.B.types H ∅ o
  let grow := fun (H : Hulls) (r : Vid) (t : Ty) (b : Box) => match whole t with
    | none => H
    | some k => match H[r]? with
      | none => H.insert r b
      | some a => if b.within a then H else H.insert r
          (if wide then (if b.1 < a.1 then k.1 else a.1, if a.2 < b.2 then k.2 else a.2) else join a b)
  x.toList.zipIdx.foldl (fun H b =>
    let ways := from_.getD b.2 []
    let H := b.1.params.zipIdx.foldl (fun H p => match whole p.1.2 with
      | none => H
      | some k =>
        let H := if b.2 == 0 then grow H p.1.1 p.1.2 k else H
        ways.foldl (fun H w => match w[p.2]? with
          | none => grow H p.1.1 p.1.2 k
          | some o => match known H o, o with
            | some q, _ => grow H p.1.1 p.1.2 q
            | none, .val v => if (K[v]?.bind whole).isSome then H else grow H p.1.1 p.1.2 k
            | none, _ => grow H p.1.1 p.1.2 k) H) H
    b.1.insts.foldl (fun H i => match i.res, i.ty with
      | some r, some t => match whole t with
        | none => H
        | some k =>
          let late := i.args.any fun o => match o with
            | .val v => (H[v]?).isNone && (K[v]?.bind whole).isSome
            | _ => false
          if late then H else grow H r t ((H.inst T K i).getD k)
      | _, _ => H) H) H

def hullsOf (T : Elide.Tab) (x : Array Ir.Block) : Hulls :=
  let K := kinds x
  let from_ := comings x
  let top := (List.range 3).foldl (fun H _ => hullPass T K from_ x H) ∅
  let up := (List.range 6).foldl (fun H n => rise T K from_ x (2 ≤ n) H) ∅
  let up := up.foldl (fun m v b => match (K[v]?).bind fun t => match T.B.types.key t with
    | .int g w => some ((IT.mk g w.bits).lo, (IT.mk g w.bits).hi)
    | _ => none with
    | some k => if k.1 < b.1 || b.2 < k.2 then m.insert v b else m
    | none => m) ∅
  let down := (List.range 2).foldl (fun H _ => hullPass T K from_ x H) up
  if down.stand T x then down else top

abbrev Arrivals := Std.TreeMap Nat (Std.TreeMap Nat (Target × Hulls))

def orderOf (x : Array Ir.Block) : List Bid :=
  let visit := fun (st : Std.TreeMap Bid Unit × List Bid × List Bid) => st.2.1.foldl (fun st b => match x[b]? with
    | some k => (exits k.term).foldl (fun st u => if st.1.contains u.blk then st else (st.1.insert u.blk (), u.blk :: st.2.1, u.blk :: st.2.2)) st
    | none => st) (st.1, [], st.2.2)
  ((List.range x.size).foldl (fun st _ => if st.2.1.isEmpty then st else let n := visit st; (n.1, n.2.1.reverse, n.2.2)) ((∅ : Std.TreeMap Bid Unit).insert 0 (), [0], [0])).2.2.reverse

def flowsSafe (T : Elide.Tab) (H : Hulls) (x : Array Ir.Block) : Flows :=
  let K := kinds x
  let next := Scene.after T H K
  let ways := fun (b : Ir.Block) (R : Rows) => (b.insts.toList.foldl next (opening H R)).ways b.term
  let known := side T.B.types H K
  let put := fun (E : Arrivals) (b : Nat) (ws : List (Target × Hulls)) =>
    ws.zipIdx.foldl (fun E w => E.insert w.1.1.blk ((E.getD w.1.1.blk ∅).insert (b * 1024 + w.2) w.1)) E
  let first := x.toList.zipIdx.foldl (fun E b => put E b.2 (ways b.1 [])) (∅ : Arrivals)
  let row := fun (d : Ir.Block) (from_ : List (Target × Hulls)) (v : Vid) =>
    let j := d.params.findIdx fun p => p.1 == v
    let at_ := fun (w : Target × Hulls) => if j < d.params.length then (w.1.args[j]?).bind (side T.B.types w.2 K) else w.2[v]?
    let box := from_.foldl (fun (a : Option (Option Box)) w => match a with
      | none => some (at_ w)
      | some a => some (match a, at_ w with | some p, some q => some (join p q) | _, _ => none)) none
    match box.join, known (.val v) with
    | some b, some k => if k.1 < b.1 || b.2 < k.2 then some (v, b) else none
    | _, _ => none
  let sweep := fun (st : Flows × Arrivals) => x.toList.zipIdx.foldl (fun (st : Flows × Arrivals) b =>
    if b.2 == 0 then st else
    let from_ := (st.2.getD b.2 ∅).values
    let vs : List Vid := match from_ with
      | [] => []
      | w :: _ => b.1.params.map (·.1) ++ (w.2.foldl (fun l v k => if H[v]? == some k || b.1.params.any (·.1 == v) then l else v :: l) ([] : List Vid))
    match vs.filterMap (row b.1 from_) with
    | [] => st
    | R => (st.1.insert b.2 R, put st.2 b.2 (ways b.1 R))) st
  (sweep (sweep (∅, first))).1

def settled (T : Elide.Tab) (K : Kinds) (x : Array Ir.Block) (F : Flows) (ways : Nat → Rows → List (Target × Hulls)) : Nat → Flows → Flows
  | 0, _ => F
  | n + 1, G =>
    let bad := (List.range x.size).foldl (fun bad b => (ways b (G.getD b [])).foldl (fun (bad : Std.TreeMap Nat (List Vid)) w =>
      match x[w.1.blk]?, G[w.1.blk]? with
      | some d, some R => match R.filter fun p => !lands T.B.types K w.2 w.1 d [p] with
        | [] => bad
        | l => bad.insert w.1.blk (l.map (·.1) ++ bad.getD w.1.blk [])
      | _, _ => bad) bad) (∅ : Std.TreeMap Nat (List Vid))
    if bad.isEmpty then G else
      settled T K x F ways n (bad.foldl (fun G b vs =>
        let olds := F.getD b []
        G.insert b ((G.getD b []).filterMap fun p => if vs.contains p.1 then olds.find? fun q => q.1 == p.1 && q != p else some p)) G)

def constants (x : Array Ir.Block) : List Int :=
  let ints := fun (s : Std.TreeMap Int Unit) (os : List Ir.Opnd) => os.foldl (fun s o => match o with | .int z _ => s.insert z () | _ => s) s
  (x.foldl (fun s b => (Elide.Seek.targets b.term).foldl (fun s t => ints s t.args)
    (b.insts.foldl (fun s i => match i.op with
      | .arith _ | .total _ | .cast _ | .checkBounds | .sliceMake | .call _ => ints s i.args
      | _ => s) s)) (∅ : Std.TreeMap Int Unit)).keys

def passedOn (H : Hulls) (known : Ir.Opnd → Option Box) (d : Option Ir.Block) (b : Nat) (olds : Rows) (from_ : List (Target × Hulls)) : Rows :=
  match from_, d with
  | w :: l, some d => if b == 0 then [] else w.2.foldl (fun R v k => if H[v]? == some k || d.params.any (·.1 == v) then R else
      match l.foldl (fun (a : Option Box) w => a.bind fun p => (w.2[v]?).map (join p)) (some k), known (.val v) with
      | some b, some k => if (k.1 < b.1 || b.2 < k.2) && !(olds.any fun q => q.1 == v && q.2.within b) then (v, b) :: R else R
      | _, _ => R) []
  | _, _ => []

def flowsPlain (T : Elide.Tab) (H : Hulls) (x : Array Ir.Block) : Flows :=
  let F := flowsSafe T H x
  let K := kinds x
  let ways := fun (b : Nat) (R : Rows) => match x[b]? with
    | some k => (k.insts.toList.foldl (Scene.after T H K) (opening H R)).ways k.term
    | none => []
  let known := side T.B.types H K
  let first := (orderOf x).foldl (fun (st : Flows × Std.TreeMap Nat (List (Target × Hulls))) b =>
    let olds := F.getD b []
    let from_ := st.2.getD b []
    let news := passedOn H known (x[b]?) b olds from_
    let R := news ++ olds.filter fun q => !(news.any (·.1 == q.1))
    (if R.isEmpty then st.1 else st.1.insert b R, (ways b R).foldl (fun E w => E.insert w.1.blk (E.getD w.1.blk [] ++ [w])) st.2)) (∅, ∅)
  settled T K x F ways 40 first.1

def arrive (T : Types) (K : Kinds) (d : Ir.Block) (from_ : List (Target × Hulls)) (whole : Vid → Option Box) : Rows :=
  d.params.zipIdx.filterMap fun p =>
    let at_ := fun (w : Target × Hulls) => (w.1.args[p.2]?).bind (side T w.2 K)
    let box := match from_ with
      | [] => none
      | w :: l => l.foldl (fun a w => match a, at_ w with | some p, some q => some (join p q) | _, _ => none) (at_ w)
    match box, whole p.1.1 with
    | some b, some k => if k.1 < b.1 || b.2 < k.2 then some (p.1.1, (max b.1 k.1, min b.2 k.2)) else none
    | _, _ => none

def widened (n : Nat) (marks : List Int) (whole : Vid → Option Box) (R A : Rows) : Rows :=
  R.filterMap fun p => match A.lookup p.1, whole p.1 with
    | some a, some k =>
      let lo := if p.2.1 ≤ a.1 then p.2.1 else marks.foldl (fun l m => if m ≤ a.1 && l < m && (n < 4 || m ≤ 1) then m else l) k.1
      let hi := if a.2 ≤ p.2.2 then p.2.2 else marks.foldl (fun h m => if a.2 ≤ m && m < h && (n < 8 || (2 ^ (n - 7) : Int) ≤ m) then m else h) k.2
      if k.1 < lo || hi < k.2 then some (p.1, (lo, hi)) else none
    | _, _ => none

abbrev Heads := Std.TreeMap Nat Rows

def inOrder (x : Array Ir.Block) : List Bid :=
  let next := fun (b : Bid) => ((x[b]?).map fun k => (exits k.term).map (·.blk)).getD []
  let steps := x.foldl (fun n k => n + (exits k.term).length + 1) 1
  ((List.range steps).foldl (fun (st : List (Bid × List Bid) × Std.TreeMap Bid Unit × List Bid) _ => match st.1 with
    | [] => st
    | (b, []) :: l => (l, st.2.1, b :: st.2.2)
    | (b, t :: ts) :: l => if st.2.1.contains t then ((b, ts) :: l, st.2) else ((t, next t) :: (b, ts) :: l, st.2.1.insert t (), st.2.2))
    ([(0, next 0)], (∅ : Std.TreeMap Bid Unit).insert 0 (), [])).2.2

def flowsOnce (T : Elide.Tab) (H : Hulls) (x : Array Ir.Block) (F : Flows) (total : Nat → Nat) (order : List Bid) (B : Heads) :
    Flows × Std.TreeMap Nat (List (Target × Hulls)) × Heads :=
  let K := kinds x
  let known := side T.B.types H K
  order.foldl (fun st b => match x[b]? with
    | none => st
    | some d =>
      let olds := F.getD b []
      let from_ := st.2.1.getD b []
      let mine := if b == 0 then [] else (B[b]?).getD (arrive T.B.types K d from_ fun v => (olds.lookup v).or (known (.val v)))
      let news := mine ++ passedOn H known (some d) b olds from_
      let R := news ++ olds.filter fun q => !(news.any (·.1 == q.1))
      let out := (d.insts.toList.foldl (Scene.after T H K) (opening H R)).ways d.term
      (if R.isEmpty then st.1 else st.1.insert b R, out.foldl (fun E w => E.insert w.1.blk (E.getD w.1.blk [] ++ [w])) st.2.1,
        if from_.length < total b && (B.contains b || !mine.isEmpty) then st.2.2.insert b mine else st.2.2)) (∅, ∅, ∅)

def flowsOf (T : Elide.Tab) (H : Hulls) (x : Array Ir.Block) : Flows :=
  let F := flowsPlain T H x
  let K := kinds x
  let known := side T.B.types H K
  let into := comings x
  let total := fun b => (into.getD b []).length
  let order := inOrder x
  let marks := (constants x).flatMap fun c => [c - 1, c, c + 1]
  let start := flowsOnce T H x F total order ∅
  if start.2.2.isEmpty then F else
  let grow := fun (n : Nat) (p : Flows × Std.TreeMap Nat (List (Target × Hulls)) × Heads) =>
    p.2.2.foldl (fun (B : Heads) b R => match x[b]? with
      | none => B
      | some d =>
        let whole := fun v => ((F.getD b []).lookup v).or (known (.val v))
        B.insert b (widened n (if n < 20 then marks else []) whole R (arrive T.B.types K d (p.2.1.getD b []) whole))) ∅
  let last := (List.range 40).foldl (fun (st : (Flows × Std.TreeMap Nat (List (Target × Hulls)) × Heads) × Bool) n =>
    if st.2 then st else
    let B := grow n st.1
    if B.toList == st.1.2.2.toList then (st.1, true) else (flowsOnce T H x F total order B, false)) (start, false)
  let ways := fun (b : Nat) (R : Rows) => match x[b]? with
    | some k => (k.insts.toList.foldl (Scene.after T H K) (opening H R)).ways k.term
    | none => []
  settled T K x F ways 16 last.1.1

def heed (x : Array Ir.Block) (start : List Vid) : Std.TreeMap Vid Unit :=
  if start.isEmpty then ∅ else
  let from_ := comings x
  let vals := fun (os : List Ir.Opnd) => os.flatMap Opnd.uses
  let defs := x.toList.zipIdx.foldl (fun (D : Std.TreeMap Vid (List Vid)) b =>
    let ways := from_.getD b.2 []
    let D := b.1.params.zipIdx.foldl (fun D p => D.insert p.1.1 (vals (ways.filterMap (·[p.2]?)))) D
    b.1.insts.foldl (fun D i => match i.res, i.op with
      | some r, .sliceLen | some r, .arith .add | some r, .arith .sub | some r, .total .addWrap | some r, .total .subWrap | some r, .total .and => D.insert r (vals i.args)
      | some r, .sliceMake => D.insert r (vals (i.args.drop 1))
      | _, _ => D) D) (∅ : Std.TreeMap Vid (List Vid))
  let defs := x.foldl (fun D b => b.insts.foldl (fun D i => match i.op, i.args with
    | .total .lt, [.val v, .val w] | .total .le, [.val v, .val w] | .total .gt, [.val v, .val w] | .total .ge, [.val v, .val w] =>
      (D.insert v (w :: D.getD v [])).insert w (v :: (D.insert v (w :: D.getD v [])).getD w [])
    | _, _ => D) D) defs
  let go := fun (st : Std.TreeMap Vid Unit × List Vid) => st.2.foldl (fun (st : Std.TreeMap Vid Unit × List Vid) v =>
    if st.1.contains v then st else (st.1.insert v (), D_ defs v ++ st.2)) (st.1, [])
  ((List.range 40).foldl (fun st _ => if st.2.isEmpty then st else go st) (∅, start)).1
where
  D_ (D : Std.TreeMap Vid (List Vid)) (v : Vid) : List Vid := D.getD v []

def mindOf (x : Array Ir.Block) (l : List Ir.Inst) : Mind := ⟨128, heed x (l.flatMap fun i => i.args.flatMap Opnd.uses)⟩

def unsure (T : Elide.Tab) (H : Hulls) (F : Flows) (x : Array Ir.Block) (l : List Ir.Inst) : List Ir.Inst :=
  if l.isEmpty then [] else
  let K := kinds x
  x.toList.zipIdx.flatMap fun b => if !(b.1.insts.any fun i => isCheck i && l.contains i) then [] else
    (b.1.insts.toList.foldl (fun (st : Scene × List Ir.Inst) i =>
      (st.1.after T H K i, if isCheck i && l.contains i && !safe (side T.B.types st.1.now K) i then i :: st.2 else st.2)) (opening H (F.getD b.2 []), [])).2

structure Run where
  steps : List (Option Vid × List Tie × List Cond)
  last : Sides

def prunes (n : Nat) (one_ : Binds → Binds) (G : Binds) : Binds :=
  match n with
  | 0 => ∅
  | n + 1 =>
    let size := fun (G : Binds) => G.foldl (fun n _ l => n + l.length) 0
    let N := one_ G
    if size N == size G then N else prunes n one_ N

def linked (E : List Tie) (w : Vid) (up : Bool) : List (Vid × Int) :=
  let spot := fun (p : Bool × Vid) => 2 * p.2 + (if p.1 then 1 else 0)
  let go := fun (M : Std.TreeMap Nat Int) => E.foldl (fun M t =>
    let (p, q) := if up then (spot t.lo, spot t.hi) else (spot t.hi, spot t.lo)
    match M[p]?, M[q]? with
    | some d, some e => if e < d + t.k then M.insert q (d + t.k) else M
    | some d, none => M.insert q (d + t.k)
    | none, _ => M) M
  ((go (go (go (go ((∅ : Std.TreeMap Nat Int).insert (2 * w) 0))))).toList.filter fun p => p.1 % 2 == 0 && p.1 != 2 * w && 0 ≤ p.2).map fun p => (p.1 / 2, min p.2 1)

def bindsOf (T : Elide.Tab) (H : Hulls) (F : Flows) (x : Array Ir.Block) (m : Mind) (more : Bool) : Binds :=
  if m.keys.isEmpty then ∅ else
  let K := kinds x
  let runs : Array Run := (x.toList.zipIdx.map fun b =>
    let st := b.1.insts.toList.foldl (fun (st : Scene × List (Option Vid × List Tie × List Cond)) i => (st.1.after T H K i, match i.res with
      | some r => if m.keys.contains r then (some r, (ties T (side T.B.types st.1.now K) i r).filter m.has, []) :: st.2 else match condsOf T m i r with
        | [] => st.2
        | l => (some r, [], l) :: st.2
      | none => match i.op, i.args with
        | .checkBounds, [.val x, .val y] => if m.keys.contains x && m.keys.contains y then (none, [⟨(false, x), (false, y), 1⟩], []) :: st.2 else st.2
        | _, _ => st.2)) (opening H (F.getD b.2 []), [])
    ⟨st.2.reverse, side T.B.types st.1.now K⟩).toArray
  let fin := fun (b : Nat) (start : List Tie) => (((runs[b]?).map (·.steps)).getD []).foldl
    (fun (k : Knot) p => ⟨(p.2.1 ++ k.ties.filter fun t => p.1.all fun r => t.free r).take m.room,
      (p.2.2 ++ k.conds.filter fun c => p.1.all fun r => c.free r).take m.room⟩) { ties := start }
  let out := fun (b : Nat) (start : List Tie) => (((x[b]?).map fun k => (fin b start).ways k.term).getD []).toArray
  let from_ : Std.TreeMap Nat (List (Nat × Nat × Target)) := x.toList.zipIdx.foldl (fun M b => ((({} : Knot).ways b.1.term).zipIdx).foldl (fun M u => M.insert u.1.1.blk (M.getD u.1.1.blk [] ++ [(b.2, u.2, u.1.1)])) M) ∅
  let guess := fun (S : Sides) (E : List Tie) (u : Target) (d : Ir.Block) =>
    let ps := d.params.zip u.args
    let news := ps.flatMap fun p => match p.2 with
      | .val w => if !(m.keys.contains p.1.1 && m.keys.contains w) then [] else
        let r := p.1.1
        ([⟨(false, r), (false, w), 0⟩, ⟨(false, w), (false, r), 0⟩] : List Tie) ++
          E.flatMap fun t => (if t.lo == (false, w) then [{ t with lo := (false, r) }] else []) ++ (if t.hi == (false, w) then [{ t with hi := (false, r) }] else [])
      | .int z _ => if !m.keys.contains p.1.1 then [] else
        (m.keys.keys.filterMap fun w => match S (.val w) with
          | some b => if (z < b.1 || more && z == b.1) && !d.params.any (·.1 == w) then some ⟨(false, p.1.1), (false, w), if z < b.1 then 1 else 0⟩ else none
          | none => none).take (if more then 24 else 8)
      | _ => []
    let ours := fun (v : Vid) => d.params.any (·.1 == v)
    let far := if !more then [] else (ps.filter fun p => m.keys.contains p.1.1).flatMap fun p => match p.2 with
      | .val w =>
        let up := linked E w true
        ((up.filter (!ours ·.1)).map fun q => (⟨(false, p.1.1), (false, q.1), q.2⟩ : Tie)) ++
          (up.flatMap fun q => (ps.filter fun o => o.2 == .val q.1 && m.keys.contains o.1.1).map fun o => ⟨(false, p.1.1), (false, o.1.1), q.2⟩) ++
          ((linked E w false).filter (!ours ·.1)).map fun q => ⟨(false, q.1), (false, p.1.1), q.2⟩
      | .int z _ => (ps.filter fun o => o.1.1 != p.1.1 && m.keys.contains o.1.1).filterMap fun o => match S o.2 with
        | some b => if z ≤ b.1 then some ⟨(false, p.1.1), (false, o.1.1), if z < b.1 then 1 else 0⟩ else none
        | none => none
      | _ => []
    ((news.filter fun t => !(ours t.lo.2 && ours t.hi.2)) ++ far ++ E.filter fun t => !ours t.lo.2 && !ours t.hi.2).take m.room
  let start := ((orderOf x).filterMap fun b => (x[b]?).map (·, b)).foldl (fun (st : Binds × Std.TreeMap Nat (Array (Target × List Tie))) b =>
    let G := if b.2 == 0 then [] else match (from_.getD b.2 []).find? fun p => st.2.contains p.1 with
      | some (p, j, u) =>
        let G := guess (((runs[p]?).map (·.last)).getD fun _ => none) ((((st.2.getD p #[])[j]?).map (·.2)).getD []) u b.1
        let less := if (from_.getD b.2 []).length < 2 then [] else G.filterMap fun t =>
          if 0 < t.k && (b.1.params.any fun p => p.1 == t.lo.2 || p.1 == t.hi.2) then some { t with k := 0 } else none
        let ours := fun (t : Tie) => b.1.params.any fun p => p.1 == t.lo.2 || p.1 == t.hi.2
        (G.filter ours ++ less ++ G.filter (!ours ·)).eraseDups.take m.room
      | none => []
    (if G.isEmpty then st.1 else st.1.insert b.2 G, st.2.insert b.2 (out b.2 G))) ((∅ : Binds), ∅)
  let one_ := fun (G : Binds) =>
    let E : Array (Array (Target × List Tie)) := ((List.range x.size).map fun b => out b (G.getD b [])).toArray
    G.foldl (fun N d l => match x[d]? with
      | some k =>
        let l := l.filter fun t => (from_.getD d []).all fun p => match runs[p.1]? with
          | some r => carried r.last ((((E[p.1]?).bind (·[p.2.1]?)).map (·.2)).getD []) p.2.2 k t
          | none => false
        if l.isEmpty then N else N.insert d l
      | none => N) ∅
  prunes 40 one_ start.1

def sceneSides (T : Elide.Tab) (H : Hulls) (F : Flows) (x : Array Ir.Block) (b k : Nat) : Sides := side T.B.types (sceneAt T H (kinds x) F x b k).now (kinds x)

def easeAt (T : Elide.Tab) (S : Sides) (l : Laid) (more : List Fact) (i : Ir.Inst) (b k : Nat) : Option Ease :=
  match i.op, T.B.types.key (i.ty.getD 0) with
  | .arith o, .int g w =>
    let sx := (i.args[0]?).bind S
    let sy := (i.args[1]?).bind S
    if (Span.fill {} sx sy).enough ⟨g, w.bits⟩ o then some ⟨b, k, {}, []⟩ else
    let fl := fieldAt l more b k (i.args.flatMap Opnd.uses)
    let from_ := fun n => if n == NZERO then fl.zero else reachFrom fl.graph n
    (((spanOf o w.bits T.B.types l.cx i.args fl).map (Span.trim · sx sy)).filter fun s => (s.fill sx sy).enough ⟨g, w.bits⟩ o).findSome? fun s =>
      (s.rows.mapM (bounded T.B.types l.cx i.args from_)).map fun why => ⟨b, k, s, why⟩
  | _, _ => none

def lay (A : Ir.Module) (x : Array Ir.Block) (vows : List Vow := []) (places : List Elide.Place := []) (fields : List (Vid × Nat) := []) : Except Why Laid :=
  let D := Dom.find x
  let vt := Elide.Seek.classes A.tab.types x
  let roots := ((x[0]?).map fun b => b.params.map (·.1)).getD []
  let c : Sight := { vt, cs := constants x, hints := ⟨D.up, D.deep.map (· != 0), #[]⟩, roots, vows, places, fields }
  match (tabOf A c).body x with
  | none => .error (.unsupported "an argument or constant the checked fragment does not have")
  | some bs =>
    let c := { c with hints := { c.hints with site := Elide.Seek.sites vt.size bs } }
    match Checked.Fast.context ((tabOf A c).mod bs) 0 c.hints with
    | none => .error (.unsupported "a body that is not well formed")
    | some cx =>
      let cx : Cx := { cx with assume := true }
      let lo := Checked.Fast.starts bs
      let reads := bs.zipIdx.flatMap fun p => if !cx.reach p.2 then [] else p.1.insts.zipIdx.filterMap fun i =>
        (Elide.Seek.readOf vows.length i.1).map (·, lo.getD p.2 0 + i.2)
      let per := (bs.zipIdx.map fun p => if cx.reach p.2 then fromBlock vows cx reads p.2 (lo.getD p.2 0) p.1 else []).toArray
      .ok ⟨c, bs, cx, per⟩

def layWith (A : Ir.Module) (f : FnId) (x : Array Ir.Block) (fields : Bool) (rows : FnId → List SumRow) : Except Why (Laid × List Oath) :=
  let r := if fields then readsOf A f x else {}
  match lay A x (vowsOf A x rows ++ r.vows) r.places r.fields with
  | .ok l => .ok (l, r.oaths)
  | .error w => .error w

structure Wish where
  ren : Array Bid
  tests : List Bid
  gaps : List (Bid × Nat)
  softs : List (Bid × Nat × Ir.Inst)

def wishes (A M : Ir.Module) (x y : Array Ir.Block) (ρ : Old) : Except Why Wish :=
  let (ren, ts) := pairing x y
  let c : Elide.Cert := { vt := #[], cs := [], hints := ⟨#[], #[], #[]⟩, gaps := [], tests := ts.map (⟨·, [], []⟩), ren }
  match shape A M c x y with
  | some w => .error w
  | none =>
    let gaps := (List.range x.size).flatMap fun b => match x[b]?, y[c.at b]? with
      | some p, some q => if p.insts.size == q.insts.size then [] else ((lost A M p.insts.toList q.insts.toList).1).map (b, ·)
      | _, _ => []
    let softs := if ρ.isEmpty then [] else x.toList.zipIdx.flatMap fun p => p.1.insts.toList.zipIdx.filterMap fun q =>
      if q.1.res.any fun r => (ρ[r]?).isSome then some (p.2, q.2, q.1) else none
    .ok ⟨ren, ts, gaps, softs⟩

def reasonAt (l : Laid) (more : List Fact) (q b k : Nat) : Option (List WEdge) :=
  match l.cx.readCheck q with
  | .ok (_, _, goals, _) =>
    let g := goals.g0
    if g.a == g.b && 0 ≤ g.w.toInt then some [] else
    let vs := [g.a, g.b].filterMap fun n => if n.k == ND_VAL then some n.a else none
    let G := (fieldAt l more b k vs).graph
    match (reachFrom G g.a)[spot g.b]? with
    | some (d, p) => if d ≤ g.w.toInt then some (p.reverse.map Fact.edge) else none
    | none => none
  | .error _ => none

structure Proof where
  cert : Elide.Cert
  eases : Eases

def Proof.edges (p : Proof) : List WEdge := p.cert.edges ++ p.eases.list.flatMap fun e => e.why.flatten

def reasons (A : Ir.Module) (R : List SumRow) (w : Wish) (S : Nat → Nat → Sides) (H : Hulls) (F : Flows) (G : Binds × Mind) (l : Laid) : Except Why Proof :=
  let more := owned l.cx R
  let lo := Checked.Fast.starts l.bs
  match w.gaps.mapM (m := Except Why) fun g => match reasonAt l more (lo.getD g.1 0 + g.2) g.1 g.2 with
    | some es => .ok (⟨g.1, g.2, es⟩ : Gap)
    | none => .error (.noReason g.1 g.2) with
  | .error w => .error w
  | .ok gs => match w.tests.mapM (m := Except Why) fun b => match testOf l.cx l.sight.hints.par l.per more b with
      | some t => .ok t
      | none => .error (.noReason b 0) with
    | .error w => .error w
    | .ok ts => match w.softs.mapM (m := Except Why) fun s => match easeAt (tabOf A l.sight) (S s.1 s.2.1) l more s.2.2 s.1 s.2.1 with
        | some e => .ok e
        | none => .error (.noReason s.1 s.2.1) with
      | .error w => .error w
      | .ok es => .ok ⟨{ l.sight with gaps := gs, tests := ts, ren := w.ren }, { l.sight with list := es, hulls := H, flows := F, binds := G.1, mind := G.2 }⟩

def promised (A M : Ir.Module) (f : FnId) (R : List SumRow) (x : Array Ir.Block) (w : Wish) (S : Nat → Nat → Sides) (H : Hulls) (F : Flows) (G : Binds × Mind) (fields : Bool) : Nat → List Told → Except Why Proof
  | 0, _ => .error (.search 0 "too many conditions that called functions promise")
  | n + 1, bad => match layWith A f x fields (rowsFor M bad) with
    | .error w => .error w
    | .ok (l, _) => match reasons A R w S H F G l with
      | .error w => .error w
      | .ok c =>
        let used := l.used c.edges
        match layWith A f x fields (only used) with
        | .error w => .error w
        | .ok (l, os) => match reasons A R w S H F G l with
          | .error w => .error w
          | .ok c => match swearAll A M fields bad 256 used os with
            | .ok os => .ok { c with cert := { c.cert with oaths := os }, eases := { c.eases with oaths := os } }
            | .error (some t) => promised A M f R x w S H F G fields n (t :: bad)
            | .error none => .error (.search 0 "too many conditions that called functions promise")

def bareTab (A : Ir.Module) : Elide.Tab := tabOf A { vt := #[], cs := [], hints := ⟨#[], #[], #[]⟩ }

abbrev Missed := (Bid × Nat) × Ir.Inst × Bool

def prop (T : Elide.Tab) (H : Hulls) (F : Flows) (x : Array Ir.Block) (more : Bool) : Nat → List Missed → List Missed
  | 0, _ => []
  | n + 1, l =>
    let mind := mindOf x (unsure T H F x (l.map (·.2.1)))
    let G := bindsOf T H F x mind more
    let K := kinds x
    let lost := (l.filter fun g => !(g.2.2 || (let v := viewAt T H K mind F G x g.1.1 g.1.2; parted (side T.B.types v.1.now K) v.2.ties g.2.1))).map (·.2.1)
    let r := if lost.isEmpty then l else l.filter fun g => !lost.contains g.2.1
    if r.length == l.length then l else prop T H F x more n r

def settles (T : Elide.Tab) (H : Hulls) (F : Flows) (x : Array Ir.Block) (l : List Ir.Inst) (G : Binds × Mind) : Bool :=
  let K := kinds x
  x.toList.zipIdx.all fun b => !(b.1.insts.any fun i => isCheck i && l.contains i) ||
    (b.1.insts.toList.foldl (fun (st : View × Bool) i => let S := side T.B.types st.1.1.now K
      (both T H K G.2 st.1 i, st.2 && (!(isCheck i && l.contains i) || safe S i || parted S st.1.2.ties i))) ((opening H (F.getD b.2 []), { ties := G.1.getD b.2 [] }), true)).2

def backs (A M : Ir.Module) (x y : Array Ir.Block) (H : Hulls) (F : Flows) : List (Bid × Nat × Ir.Inst) :=
  match wishes A M x y ∅ with
  | .error _ => []
  | .ok w =>
    let T := bareTab A
    let gaps : List Missed := w.gaps.filterMap fun g => ((x[g.1]?).bind (·.insts[g.2]?)).bind fun i =>
      if isCheck i then some (g, i, safe (sceneSides T H F x g.1 g.2) i) else none
    let kept := x.toList.zipIdx.flatMap fun b =>
      let away := (w.gaps.filter (·.1 == b.2)).map (·.2)
      b.1.insts.toList.zipIdx.filterMap fun i => if isCheck i.1 && !away.contains i.2 then some i.1 else none
    let gaps := gaps.filter fun g => !kept.contains g.2.1
    let few := prop T H F x false 6 gaps
    let held := if few.length == gaps.length then few else
      let many := prop T H F x true 6 gaps
      if few.length < many.length then many else few
    held.map fun g => ((w.ren[g.1.1]?).getD g.1.1, g.1.2 - (w.gaps.filter fun h => h.1 == g.1.1 && h.2 < g.1.2).length, g.2.1)

def effort : Nat := 6000000

def Wish.work (w : Wish) (x : Array Ir.Block) : Nat := (w.gaps.length + w.tests.length + w.softs.length) * x.foldl (fun n b => n + b.insts.size + 1) 1

def find (A M : Ir.Module) (f : FnId) (R : List SumRow) (x y : Array Ir.Block) (ρ : Past) (webs : List Web) (wide : Bool) : Except Why Proof :=
  match wishes A M x y ρ.old with
  | .error w => .error w
  | .ok w =>
    let w := { w with softs := w.softs.filter fun s => !webs.any (·.spots.contains (s.1, s.2.1)) }
    if w.work x > effort then .error (.search 0 "too many reasons to look for in a function of this size") else
    let H := if ρ.none then ∅ else hullsOf (bareTab A) x
    let F := if ρ.none then ∅ else flowsOf (bareTab A) H x
    let woven := webs.flatMap fun w => w.spots.filterMap fun p => (x[p.1]?).bind (·.insts[p.2]?)
    let puts := (ρ.back.map (·.2.2)).filter fun i => !woven.contains i
    let mind : Mind := mindOf x (unsure (bareTab A) H F x puts)
    let few : Binds × Mind := (bindsOf (bareTab A) H F x mind false, mind)
    let G : Binds × Mind := if settles (bareTab A) H F x puts few then few else (bindsOf (bareTab A) H F x mind true, mind)
    let S := sceneSides (bareTab A) H F x
    let from_ (vows : List Vow) : Except Why Proof := match lay A x vows with
      | .error w => .error w
      | .ok l => reasons A R w S H F G l
    match from_ [] with
    | .error (.noReason b k) =>
      let vows := vowsOf A x fun _ => []
      match if vows.isEmpty then .error (.noReason b k) else from_ vows with
      | .error (.noReason b k) => match promised A M f R x w S H F G false 64 [] with
        | .ok c => .ok c
        | .error _ => if !wide then .error (.noReason b k) else match promised A M f R x w S H F G true 64 [] with
          | .ok c => .ok c
          | .error _ => .error (.noReason b k)
      | r => r
    | r => r

end Ir.Late.Seek
