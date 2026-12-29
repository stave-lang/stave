import IrLate.Seek
set_option autoImplicit false

namespace Ir.Late.Weave

open Elide

abbrev Grid := Array Int
abbrev Vids := Std.TreeMap Vid Unit

def void : Int := -1208925819614629174706176
def far : Int := 1180591620717411303424

structure Board where
  poles : Array Nat
  index : Std.TreeMap Nat Nat

def boardOf (ps : List Nat) : Board := ⟨ps.toArray, ps.zipIdx.foldl (fun m p => m.insert p.1 p.2) ∅⟩
def Board.size (B : Board) : Nat := B.poles.size
def Board.blank (B : Board) : Grid := (List.range B.size).foldl (fun g i => g.set! (i * B.size + i) 0) (Array.replicate (B.size * B.size) void)

def cell (n : Nat) (g : Grid) (i j : Nat) : Int := g[i * n + j]!

def push (n : Nat) (g : Grid) (u v : Nat) (k : Int) : Option Grid :=
  if k ≤ cell n g u v || far < k || k < -far then some g else
  let back := cell n g v u
  if back != void && 0 < back + k then none else
  let row := (List.range n).filterMap fun j => let b := cell n g v j; if b == void then none else some (j, b)
  some <| Nat.fold n (fun i _ g =>
    let a := cell n g i u
    if a == void then g else row.foldl (fun g p => let c := a + k + p.2; if c > cell n g i p.1 then g.set! (i * n + p.1) c else g) g) g

abbrev State := Option Grid

structure Spark where
  frm : Nat
  to : Nat
  k : Int
  need : List (Nat × Nat × Int)

def sparks (B : Board) (g : Grid) (l : Link) : List Spark :=
  let n := B.size
  let keep := fun (s : Spark) => if s.need.any (·.2.2 == void) then none else some s
  match l with
  | .le _ _ _ => []
  | .gap r x y c => match B.index[r]?, B.index[x]?, B.index[y]? with
    | some r, some x, some y =>
      let low := fun v => cell n g 0 v
      let top := fun v => cell n g v 0
      [keep ⟨r, x, low y - c, [(0, y, low y)]⟩, keep ⟨x, r, top y + c, [(y, 0, top y)]⟩, keep ⟨y, x, low r - c, [(0, r, low r)]⟩, keep ⟨x, y, top r + c, [(r, 0, top r)]⟩].filterMap id
    | _, _, _ => []
  | .ne a b k => match B.index[a]?, B.index[b]? with
    | some a, some b => (if cell n g a b == k then [⟨a, b, k + 1, [(a, b, k)]⟩] else []) ++ (if cell n g b a == -k then [⟨b, a, 1 - k, [(b, a, -k)]⟩] else [])
    | _, _ => []
  | .mul r x c => match B.index[r]?, B.index[x]? with
    | some r, some x =>
      let low := cell n g 0 x
      let top := cell n g x 0
      [keep ⟨0, r, low * c, [(0, x, low)]⟩, keep ⟨r, 0, top * c, [(x, 0, top)]⟩].filterMap id
    | _, _ => []
  | .area r x y => match B.index[r]?, B.index[x]?, B.index[y]? with
    | some r, some x, some y =>
      let a := cell n g 0 x
      let b := cell n g 0 y
      let c := cell n g x 0
      let d := cell n g y 0
      if a < 0 || b < 0 then [] else
      [keep ⟨0, r, a * b, [(0, x, a), (0, y, b)]⟩, keep ⟨r, 0, -(c * d), [(0, x, 0), (0, y, 0), (x, 0, c), (y, 0, d)]⟩].filterMap id
    | _, _, _ => []
  | .turn r x c m => match B.index[r]?, B.index[x]? with
    | some r, some x =>
      let first := [(r, 0, cell n g r 0), (0, x, cell n g 0 x)]
      let next := [(x, 0, cell n g x 0), (0, r, cell n g 0 r)]
      let on := fun (l : List (Nat × Nat × Int)) (k : Int) => l.all (·.2.2 != void) && decide (0 < (l.map (·.2.2)).sum + k)
      if on first c then [⟨x, r, c - m, first⟩, ⟨r, x, m - c, first⟩]
      else if on next (m - c) then [⟨x, r, c, next⟩, ⟨r, x, -c, next⟩] else []
    | _, _ => []

def settle (B : Board) (links : List Link) (gaps : List Link) (s : State) : State :=
  let s := links.foldl (fun (s : State) l => match l, s with
    | .le a b k, some g => match B.index[a]?, B.index[b]? with
      | some a, some b => push B.size g a b k
      | _, _ => s
    | _, _ => s) s
  let bent := gaps ++ links.filter fun l => match l with | .le _ _ _ => false | _ => true
  if bent.isEmpty then s else
  Nat.fold 3 (fun _ _ (s : State) => bent.foldl (fun (s : State) l => match s with
    | some g => (sparks B g l).foldl (fun (s : State) p => s.bind fun g => push B.size g p.frm p.to p.k) s
    | none => none) s) s

def forget (B : Board) (r : Vid) (g : Grid) : Grid :=
  [spot r, lenSpot r].foldl (fun g p => match B.index[p]? with
    | some i => Nat.fold B.size (fun j _ g => if i == j then g else (g.set! (i * B.size + j) void).set! (j * B.size + i) void) g
    | none => g) g

structure Step where
  pos : Nat
  kill : Option Vid
  links : List Link
  mild : List Link

structure Part where
  steps : List Step
  ways : List (Target × List Link)
  last : Net
  scene : Hulls
  soft : List Link
  by_ : Option Clue

structure Plan where
  T : Elide.Tab
  H : Hulls
  K : Kinds
  F : Flows
  x : Array Block
  B : Board
  keys : Vids
  parts : Std.TreeMap Bid Part
  gaps : Std.TreeMap Bid (List Link)
  order : List Bid
  preds : Std.TreeMap Bid (List Bid)
  born : Std.TreeMap Vid Bid
  marks : List Int

def softly (T : Types) (N : Hulls) (K : Kinds) (keys : Vids) : List Link :=
  keys.foldl (fun l v _ => match side T N K (.val v) with
    | some b => .le 0 (spot v) (min 0 b.1) :: .le (spot v) 0 (-(max 0 b.2)) :: l
    | none => .le 0 (lenSpot v) 0 :: l) []

def firmly (T : Types) (N : Hulls) (K : Kinds) (os : List Opnd) : List Link :=
  (os.flatMap Opnd.uses).flatMap fun v => match side T N K (.val v) with
    | some b => [.le 0 (spot v) b.1, .le (spot v) 0 (-b.2)]
    | none => []

def mildly (T : Types) (N : Hulls) (K : Kinds) (v : Vid) : List Link := match side T N K (.val v) with
  | some b => [.le 0 (spot v) b.1, .le (spot v) 0 (-b.2)]
  | none => [.le 0 (lenSpot v) 0]

def bent : Link → Bool | .le _ _ _ => false | _ => true

def partOf (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (keys : Vids) (clues : Std.TreeMap Vid Clue) (b : Bid) (k : Block) : Part :=
  let start : Pair := (opening H (F.getD b []), {})
  let r := k.insts.toList.zipIdx.foldl (fun (st : Pair × List Step) i =>
    let d := st.1.1.after T H K i.1
    let new := (Net.after T K keys st.1.1 d {} i.1).links
    ((d, st.1.2.after T K keys st.1.1 d i.1), if new.isEmpty && !(i.1.res.any keys.contains) then st.2 else ⟨i.2, i.1.res, new, ((i.1.res.filter keys.contains).map (mildly T.B.types d.now K)).getD []⟩ :: st.2)) (start, [])
  let far_ : Option Clue := match k.term with
    | .cbr (.val v) _ _ => clues[v]?
    | _ => none
  let net : Net := { links := [], clues := far_.toList }
  { steps := r.2.reverse, ways := net.ways T.B.types k.term, last := r.1.2, scene := r.1.1.now, soft := softly T.B.types start.1.now K keys, by_ := far_ }

def clueMap (T : Elide.Tab) (K : Kinds) (keys : Vids) (x : Array Block) : Std.TreeMap Vid Clue × Std.TreeMap Vid Bid :=
  x.toList.zipIdx.foldl (fun m b => b.1.insts.foldl (fun m i => match i.res with
    | some r => ((((clueOf T K i r).filter fun c => c.yes.any (known keys) || c.no.any (known keys)).foldl (fun m c => m.insert r c) m.1), m.2.insert r b.2)
    | none => m) (m.1, b.1.params.foldl (fun m p => m.insert p.1 b.2) m.2)) (∅, ∅)

def arrive (P : Plan) (p : Part) (u : Target) (d : Block) (g : Grid) : Grid :=
  let n := P.B.size
  let sides := fun v => side P.T.B.types p.scene P.K (.val v)
  let from_ := P.B.poles.map fun q => match moved1 P.T.B.types u d q with
    | some r => match P.B.index[r.1]? with
      | some i => (some (i, r.2), (none : Option Box))
      | none => (none, if r.1 % 3 == 1 then (sides (r.1 / 3)).map fun b => (b.1 + r.2, b.2 + r.2) else none)
    | none => (none, none)
  let shift := fun (a b c : Int) => if a == void then void else a - b + c
  let low := fun (q : Option (Nat × Int) × Option Box) => match q with
    | (some (i, c), _) => shift (cell n g 0 i) 0 c
    | (_, some b) => b.1
    | _ => void
  let top := fun (q : Option (Nat × Int) × Option Box) => match q with
    | (some (i, c), _) => shift (cell n g i 0) c 0
    | (_, some b) => -b.2
    | _ => void
  let lows := from_.map low
  let tops := from_.map top
  Array.ofFn (n := n * n) fun ij =>
    let i := ij.val / n
    let j := ij.val % n
    if i == j then 0 else
    let through := let a := tops[i]!; let b := lows[j]!; if a == void || b == void then void else a + b
    match from_[i]!, from_[j]! with
    | (some (a, c), _), (some (b, d), _) => max (shift (cell n g a b) c d) through
    | _, _ => through

def least_ (a b : Grid) : Grid := Array.zipWith (fun x y => if x ≤ y then x else y) a b

def judges : Op → Bool | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge | .checkBounds => true | _ => false

def literals (x : Array Block) (order : List Bid) : List Int :=
  let found := order.foldl (fun (s : Std.TreeMap Int Unit) b => ((x[b]?).map (·.insts.foldl (fun s i => if !judges i.op then s else i.args.foldl (fun s a => match a with
    | .int c _ => if c.natAbs ≤ 65536 then s.insert (-c) () else s
    | _ => s) s) s)).getD s) (Std.TreeMap.ofList [(1, ()), (0, ()), (-1, ())])
  found.toList.reverse.map (·.1) ++ ([31, 32, 63, 64] : List Nat).flatMap fun n => [2 - 2 ^ n, 1 - 2 ^ n]

def widen (marks : List Int) (late : Bool) (old new : Grid) : Grid := Array.zipWith (fun x y => if x ≤ y then x else if late then void else (marks.find? (· ≤ y)).getD void) old new

def endOf (P : Plan) (b : Bid) (p : Part) (g : Grid) (upto : Nat) : State × List Link :=
  p.steps.foldl (fun (st : State × List Link) s => if s.pos < upto then
      let s0 := match s.kill, st.1 with
        | some r, some g => some (forget P.B r g)
        | _, s => s
      let gaps := match s.kill with | some r => st.2.filter (Link.free r) | none => st.2
      let gaps := s.links.filter bent ++ gaps
      (settle P.B (s.mild ++ s.links) gaps s0, gaps)
    else st) (settle P.B p.soft (P.gaps.getD b []) (some g), P.gaps.getD b [])

abbrev Heads := Std.TreeMap Bid Grid

def outs (P : Plan) (b : Bid) (p : Part) (g : Grid) : List (Target × State) :=
  let e := endOf P b p g (p.steps.foldl (fun n s => max n (s.pos + 1)) 0)
  p.ways.map fun w => (w.1, settle P.B (firmly P.T.B.types p.scene P.K w.1.args ++ w.2) e.2 e.1)

structure Tide where
  heads : Heads := ∅
  sent : Std.TreeMap Bid (List (Bid × Grid)) := ∅
  dirty : Vids := ∅
  visits : Std.TreeMap Bid Nat := ∅

def pour (P : Plan) (h : Tide) (b : Bid) : Tide :=
  match P.parts[b]?, h.heads[b]? with
  | some p, some g => (outs P b p g).zipIdx.foldl (fun h w => match P.parts.contains w.1.1.blk, P.x[w.1.1.blk]?, w.1.2 with
      | true, some d, some g =>
        let n := arrive P p w.1.1 d g
        let key := b * 4096 + w.2
        { h with sent := h.sent.insert w.1.1.blk ((key, n) :: (h.sent.getD w.1.1.blk []).filter (·.1 != key)), dirty := h.dirty.insert w.1.1.blk () }
      | _, _, _ => h) h
  | _, _ => h

def joinAt (h : Tide) (b : Bid) : Option Grid := match (h.sent.getD b []).map (·.2) with
  | [] => none
  | g :: gs => some (gs.foldl least_ g)

def sweep (P : Plan) (h : Tide) : Tide :=
  P.order.foldl (fun h b => if !h.dirty.contains b then h else
    let h := { h with dirty := h.dirty.erase b }
    if b == 0 then (if h.visits.contains 0 then h else pour P { h with heads := h.heads.insert 0 P.B.blank, visits := h.visits.insert 0 1 } 0) else
    match joinAt h b, h.heads[b]? with
    | none, _ => h
    | some n, none => pour P { h with heads := h.heads.insert b n, visits := h.visits.insert b 1 } b
    | some n, some o =>
      let k := h.visits.getD b 0
      let n := if k < 3 then least_ o n else widen P.marks (8 < k) o n
      if n == o then h else pour P { h with heads := h.heads.insert b n, visits := h.visits.insert b (k + 1) } b) h

def refine_ (P : Plan) (h : Tide) : Tide :=
  P.order.foldl (fun h b => if b == 0 then h else match joinAt h b with
    | some n => if h.heads[b]? == some n then h else pour P { h with heads := h.heads.insert b n } b
    | none => h) h

def flood (P : Plan) : Tide :=
  let h := Nat.fold 40 (fun _ _ (h : Tide) => if h.dirty.isEmpty then h else sweep P h) { dirty := (∅ : Vids).insert 0 () }
  refine_ P (refine_ P h)

inductive Root where
  | free
  | head
  | bent (l : Link) (need : List (Nat × Nat × Int))

structure Arc where
  frm : Nat
  to : Nat
  k : Int
  root : Root

abbrev Trail := List (Array (Int × Option Arc))

def travel (arcs : Array Arc) (n : Nat) (u v : Nat) (k : Int) : Nat → Array (Int × Option Arc) → Trail → Option Trail
  | 0, d, t => if k ≤ (d[v]!).1 then some (d :: t) else none
  | m + 1, d, t => if k ≤ (d[v]!).1 then some (d :: t) else
    let e := arcs.foldl (fun (e : Array (Int × Option Arc)) a =>
      let s := (d[a.frm]!).1
      if s == void then e else if (e[a.to]!).1 < s + a.k then e.set! a.to (s + a.k, some a) else e) (d.map fun p => (p.1, none))
    travel arcs n u v k m e (d :: t)

def unwind : Trail → Nat → List Arc → List Arc
  | [], _, l => l
  | d :: t, v, l => match (d[v]!).2 with
    | some a => unwind t a.frm (a :: l)
    | none => unwind t v l

structure Needs where
  links : List Link := []
  clue : Bool := false

def arcsOf (P : Plan) (now : Grid) (free_ : List Link) (head : Option Grid) (gaps : List Link) : Array Arc :=
  let n := P.B.size
  let plain := free_.filterMap fun l => match l with
    | .le a b k => match P.B.index[a]?, P.B.index[b]? with
      | some a, some b => some ⟨a, b, k, .free⟩
      | _, _ => none
    | _ => none
  let loose := plain.foldl (fun g a => if cell n g a.frm a.to < a.k then g.set! (a.frm * n + a.to) a.k else g) P.B.blank
  let mix := fun (p : Nat) => match P.B.index[p]? with
    | some i => [(now.set! i (cell n loose 0 i)).set! (i * n) (cell n loose i 0)]
    | none => []
  let grids : Link → List Grid := fun l => match l with
    | .turn r x _ _ => loose :: mix r ++ mix x ++ [now]
    | _ => [loose, now]
  let split : Link → List Spark := fun l => match l with
    | .ne a b k => match P.B.index[a]?, P.B.index[b]? with
      | some a, some b => (if k < cell n now a b then [⟨a, b, k + 1, [(a, b, k)]⟩] else []) ++ (if -k < cell n now b a then [⟨b, a, 1 - k, [(b, a, -k)]⟩] else [])
      | _, _ => []
    | _ => (grids l).foldl (fun st g => (sparks P.B g l).foldl (fun st s => if st.any (fun t => (t.frm, t.to, t.k, t.need) == (s.frm, s.to, s.k, s.need)) then st else s :: st) st) []
  let bends := gaps.flatMap fun l => (split l).map fun s => ⟨s.frm, s.to, s.k, .bent l s.need⟩
  let heads := match head with
    | none => []
    | some g => (List.range n).flatMap fun i => (List.range n).filterMap fun j => let k := cell n g i j; if i == j || k == void then none else some ⟨i, j, k, .head⟩
  (plain ++ bends ++ heads).toArray

abbrev Goal := Nat × Nat × Int

def explain (P : Plan) (arcs : Array Arc) (headGaps : List Link) : Nat → List (Goal × List Goal) → List Link → List Goal → Option (List Link)
  | 0, [], acc, _ => some acc
  | 0, _ :: _, _, _ => none
  | _ + 1, [], acc, _ => some acc
  | m + 1, ((u, v, k), over) :: rest, acc, done =>
    if over.isEmpty && done.contains (u, v, k) then explain P arcs headGaps m rest acc done else
    let over := (u, v, k) :: over
    let open_ := arcs.filter fun a => match a.root with
      | .bent _ need => !need.any fun g => over.any fun h => g.1 == h.1 && g.2.1 == h.2.1 && h.2.2 ≤ g.2.2
      | _ => true
    let start := (Array.replicate P.B.size ((void, none) : Int × Option Arc)).set! u (0, none)
    match travel open_ P.B.size u v k 8 start [] with
    | none => none
    | some t =>
      let path := unwind t v []
      let acc := path.foldl (fun acc a => match a.root with
        | .free => acc
        | .head => let l := Link.le P.B.poles[a.frm]! P.B.poles[a.to]! a.k; if acc.contains l then acc else l :: acc
        | .bent l _ => if headGaps.contains l && !acc.contains l then l :: acc else acc) acc
      let more := path.flatMap fun a => match a.root with | .bent _ n => n.map (·, over) | _ => []
      explain P arcs headGaps m (more ++ rest) acc ((u, v, k) :: done)

def absurd_ : Link := .le 0 0 1

def linksAt (P : Plan) (b : Bid) (p : Part) (upto : Nat) : List Link × List Link :=
  p.steps.foldl (fun (st : List Link × List Link) s => if s.pos < upto then
      let drop := fun (l : List Link) => match s.kill with | some r => l.filter (Link.free r) | none => l
      (s.links ++ s.mild ++ drop st.1, drop st.2)
    else st) ([], P.gaps.getD b [])

def headAt (P : Plan) (h : Tide) (b : Bid) (p : Part) (upto : Nat) : Option Grid :=
  (h.heads[b]?).map fun g => p.steps.foldl (fun g s => if s.pos < upto then (match s.kill with | some r => forget P.B r g | none => g) else g) g

structure Site where
  now : State
  links : List Link
  old : List Link
  head : Option Grid

def siteOf (P : Plan) (h : Tide) (b : Bid) (p : Part) (upto : Nat) (more : List Link) : Site :=
  let ls := linksAt P b p upto
  let s := match h.heads[b]? with
    | some g => let e := endOf P b p g upto; settle P.B more e.2 e.1
    | none => none
  ⟨s, more ++ ls.1, ls.2, headAt P h b p upto⟩

def reasonsFor (P : Plan) (h : Tide) (b : Bid) (p : Part) (s : Site) (goals : List (Nat × Nat × Int)) : Option (List Link) :=
  if (h.heads[b]?).isNone then some [absurd_] else
  let (now, goals) := match s.now with
    | some g => (g, goals)
    | none => (((s.links.foldl (fun (g : Grid) l => match l with
        | .le _ _ _ => (settle P.B [l] [] (some g)).getD g
        | _ => g) ((s.head.bind fun g => settle P.B p.soft [] (some g)).getD P.B.blank))), [(0, 0, 1)])
  let arcs := arcsOf P now (p.soft ++ s.links) s.head (s.links.filter bent ++ s.old)
  let tries := if goals == [(0, 0, 1)] then goals ++ (List.range P.B.size).map fun i => (i, i, 1) else goals
  match explain P arcs s.old 60 (goals.map (·, [])) [] [] with
  | some r => some r
  | none => if tries.length == goals.length then none else tries.findSome? fun g => explain P arcs s.old 60 [(g, [])] [] []

structure Yarn where
  heads : Std.TreeMap Bid Net := ∅
  todo : List (Bid × Link) := []
  clued : List (Bid × Clue) := []
  ok : Bool := true
  bad : List (Bid × Bid × Link) := []

def Yarn.ask (y : Yarn) (b : Bid) (l : Link) : Yarn :=
  let n := y.heads.getD b {}
  if n.links.contains l then y else { y with heads := y.heads.insert b { n with links := l :: n.links }, todo := (b, l) :: y.todo }

def Yarn.askClue (y : Yarn) (b : Bid) (c : Clue) : Yarn :=
  let n := y.heads.getD b {}
  if n.clues.contains c then y else { y with heads := y.heads.insert b { n with clues := c :: n.clues }, clued := (b, c) :: y.clued }

def goalOf (P : Plan) : Link → Option (Nat × Nat × Int)
  | .le a b k => match P.B.index[a]?, P.B.index[b]? with
    | some a, some b => some (a, b, k)
    | _, _ => none
  | _ => none

def upTo (p : Part) : Nat := p.steps.foldl (fun n s => max n (s.pos + 1)) 0

def feed (P : Plan) (h : Tide) (y : Yarn) (q : Bid) (p : Part) (w : Target × List Link) (d : Block) (l : Link) : Yarn :=
  match l.move P.T.B.types w.1 d with
  | none => { y with ok := false, bad := [(q, w.1.blk, l)] }
  | some l =>
    let extra := firmly P.T.B.types p.scene P.K w.1.args
    let s := siteOf P h q p (upTo p) (extra ++ w.2)
    let clue := fun (y : Yarn) => match p.by_ with
      | some c => if p.last.clues.contains c then y else y.askClue q c
      | none => y
    if s.links.contains l && !extra.contains l then (if w.2.contains l then clue y else y) else
    let dead := s.now.isNone
    match dead, goalOf P l with
    | false, none => if s.old.contains l then y.ask q l else { y with ok := false, bad := [(q, w.1.blk, l)] }
    | _, g => match reasonsFor P h q p s (if dead then [(0, 0, 1)] else g.toList) with
      | some r =>
        let y := r.foldl (fun y l => y.ask q l) y
        if w.2.isEmpty then y else
        let bare := siteOf P h q p (upTo p) extra
        let alone := if bare.now.isNone == dead then reasonsFor P h q p bare (if dead then [(0, 0, 1)] else g.toList) else none
        if alone.any (·.all r.contains) then y else clue y
      | none => { y with ok := false, bad := [(q, w.1.blk, l)] }

def spin (P : Plan) (h : Tide) : Nat → Yarn → Yarn
  | 0, y => { y with ok := y.todo.isEmpty && y.clued.isEmpty && y.ok }
  | n + 1, y => if !y.ok then y else match y.todo with
    | (b, l) :: rest =>
      let y := { y with todo := rest }
      let y := match P.x[b]? with
        | none => { y with ok := false }
        | some d => (P.preds.getD b []).foldl (fun y q => match P.parts[q]? with
          | some p => p.ways.foldl (fun y w => if w.1.blk == b then feed P h y q p w d l else y) y
          | none => { y with ok := false }) y
      spin P h n (if b == 0 then { y with ok := false } else y)
    | [] => match y.clued with
      | [] => y
      | (b, c) :: rest =>
        let y := { y with clued := rest }
        let y := (P.preds.getD b []).foldl (fun y q => match P.parts[q]? with
          | some p => if p.last.clues.contains c then y else if (h.heads[q]?).isNone then y.ask q absurd_ else y.askClue q c
          | none => { y with ok := false }) y
        spin P h n (if b == 0 then { y with ok := false } else y)

structure Atlas where
  defs : Std.TreeMap Vid Inst := ∅
  params : Std.TreeMap Vid (Bid × Nat) := ∅
  into : Std.TreeMap Nat (List (List Opnd)) := ∅
  preds : Std.TreeMap Bid (List Bid) := ∅
  order : List Bid := []
  dom : Dom

def atlasOf (x : Array Block) : Atlas :=
  { defs := x.foldl (fun m b => b.insts.foldl (fun m i => match i.res with | some r => m.insert r i | none => m) m) ∅
    params := x.toList.zipIdx.foldl (fun m b => b.1.params.zipIdx.foldl (fun m p => m.insert p.1.1 (b.2, p.2)) m) ∅
    into := Seek.comings x
    preds := x.toList.zipIdx.foldl (fun m b => ((exits b.1.term).map (·.blk)).eraseDups.foldl (fun m t => m.insert t (b.2 :: m.getD t [])) m) ∅
    order := (List.range x.size).map id
    dom := Dom.find x }

def regionOf (a : Atlas) (size : Nat) (b : Bid) : Vids :=
  (Nat.fold (size + 1) (fun _ _ (st : List Bid × Vids) => match st.1 with
    | [] => st
    | b :: l => (a.preds.getD b []).foldl (fun st q => if st.2.contains q then st else (q :: st.1, st.2.insert q ())) (l, st.2)) ([b], (∅ : Vids).insert b ())).2

def solid : Op → Bool
  | .arith _ | .total _ | .cast _ | .select | .sliceLen | .sliceMake => true
  | _ => false

def kin (a : Atlas) (rel : Std.TreeMap Vid (List Vid)) (v : Vid) : List Vid :=
  let first := match a.defs[v]? with
    | some i => if solid i.op then i.args.flatMap Opnd.uses else []
    | none => match a.params[v]? with
      | some (b, j) => (a.into.getD b []).flatMap fun as => ((as[j]?).map Opnd.uses).getD []
      | none => []
  (first ++ rel.getD v []).eraseDups

def climbs (a : Atlas) : Nat → List Vid → Std.TreeMap Vid (List Vid) → Std.TreeMap Vid (List Vid)
  | 0, _, m => m
  | n + 1, vs, m =>
    let (m, next) := vs.foldl (fun (st : Std.TreeMap Vid (List Vid) × List Vid) v => match a.defs[v]? with
      | some i => if i.op != .select && solid i.op then (i.args.flatMap Opnd.uses).foldl (fun st w =>
          let old := st.1.getD w []
          if old.contains v then st else (st.1.insert w (v :: old), w :: st.2)) st else st
      | none => st) (m, [])
    climbs a n next m

def relOf (x : Array Block) (a : Atlas) (region : Vids) : Std.TreeMap Vid (List Vid) :=
  let both := fun (st : Std.TreeMap Vid (List Vid) × List Vid) (i : Inst) => match i.args with
    | [.val p, .val q] => ((st.1.insert p (q :: st.1.getD p [])).insert q (p :: st.1.getD q []), p :: q :: st.2)
    | [.val p, _] => (st.1, p :: st.2)
    | [_, .val q] => (st.1, q :: st.2)
    | _ => st
  let (m, tops) := region.foldl (fun m b _ => match x[b]? with
    | some k =>
      let m := k.insts.foldl (fun m i => if i.op == .checkBounds then both m i else m) m
      match k.term with
      | .cbr (.val v) _ _ => match a.defs[v]? with | some i => both m i | none => m
      | .switch (.val v) _ _ => (m.1, v :: m.2)
      | _ => m
    | none => m) (∅, [])
  climbs a 3 tops.eraseDups m

def number (T : Types) (K : Kinds) (v : Vid) : Bool := match K[v]? with
  | some t => match T.key t with | .int _ _ => true | _ => false
  | none => false
def longish (T : Types) (K : Kinds) (v : Vid) : Bool := match K[v]? with
  | some t => match T.key t with | .slice _ _ | .str => true | .ref _ u | .ptr _ u => T.wide u | _ => false
  | none => false

def near (T : Types) (K : Kinds) (a : Atlas) (rel : Std.TreeMap Vid (List Vid)) (room : Nat) (start : List Vid) : List Vid :=
  let fit := fun v => number T K v || longish T K v
  let st := Nat.fold 400 (fun _ _ (st : List Vid × List Vid × Vids × Nat) =>
    if room ≤ st.2.2.2 then st else match st.1 with
    | [] => match st.2.1 with
      | [] => st
      | l => (l.reverse, [], st.2.2)
    | v :: l => ((kin a rel v).filter fit).foldl (fun st w => if st.2.2.1.contains w || room ≤ st.2.2.2 then st else (st.1, w :: st.2.1, st.2.2.1.insert w (), st.2.2.2 + 1)) (l, st.2))
    (start, [], start.foldl (fun m v => m.insert v ()) (∅ : Vids), start.length)
  st.2.2.1.toList.map (·.1)

def planOf (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (x : Array Block) (a : Atlas) (order : List Bid) (region : Vids) (vs : List Vid) : Plan :=
  let keys := vs.foldl (fun m v => m.insert v ()) (∅ : Vids)
  let B := boardOf (0 :: vs.map fun v => if longish T.B.types K v then lenSpot v else spot v)
  let (clues, born) := clueMap T K keys x
  let parts := region.foldl (fun m b _ => match x[b]? with | some k => m.insert b (partOf T H K F keys clues b k) | none => m) (∅ : Std.TreeMap Bid Part)
  let own := parts.map fun _ p => p.last.links.filter bent
  let gaps := parts.map fun b _ => (Nat.fold x.size (fun _ _ (st : Bid × List Link) =>
    let u := a.dom.par st.1
    if u == st.1 || a.dom.depth st.1 ≤ 1 then st else (u, own.getD u [] ++ st.2)) (b, [])).2
  { T, H, K, F, x, B, keys, parts, gaps, order := order.filter region.contains, preds := a.preds, born, marks := literals x (order.filter region.contains) }

def wanted (P : Plan) (s : Site) (i : Inst) : List (Nat × Nat × Int) :=
  match i.args.map (point P.T.B.types), s.now with
  | [some p, some q], some g => match P.B.index[p.1]?, P.B.index[q.1]? with
    | some u, some v =>
      let n := P.B.size
      match i.op with
      | .checkBounds => [(u, v, p.2 - q.2 + 1)]
      | .arith o =>
        let ends := [(0, u, cell n g 0 u), (u, 0, cell n g u 0), (0, v, cell n g 0 v), (v, 0, cell n g v 0)]
        let ends := if o == .sub then (u, v, cell n g u v) :: (v, u, cell n g v u) :: ends else ends
        (ends.filter fun e => e.1 != e.2.1 && e.2.2 != void)
      | _ => []
    | _, _ => []
  | _, _ => [(0, 0, 1)]

structure Loom where
  T : Elide.Tab
  H : Hulls
  K : Kinds
  F : Flows
  x : Array Block
  atlas : Atlas
  order : List Bid

def loomOf (T : Elide.Tab) (H : Hulls) (F : Flows) (x : Array Block) : Loom := ⟨T, H, kinds x, F, x, atlasOf x, (Seek.inOrder x)⟩

abbrev Item := Bid × Nat × Inst

def weave (L : Loom) (room : Nat) (t : Item) : Option Web :=
  let region := regionOf L.atlas L.x.size t.1
  let rel := relOf L.x L.atlas region
  let vs := near L.T.B.types L.K L.atlas rel room (t.2.2.args.flatMap Opnd.uses).eraseDups
  let P := planOf L.T L.H L.K L.F L.x L.atlas L.order region vs
  let h := flood P
  match P.parts[t.1]? with
  | none => none
  | some p =>
    let s := siteOf P h t.1 p t.2.1 (firmly L.T.B.types (sceneAt L.T L.H L.K L.F L.x t.1 t.2.1).now L.K t.2.2.args)
    match reasonsFor P h t.1 p s (wanted P s t.2.2) with
    | none => none
    | some r =>
      let y := spin P h 600 (r.foldl (fun y l => y.ask t.1 l) {})
      if !y.ok then none else
      let w : Web := { keys := P.keys, heads := y.heads, spots := [(t.1, t.2.1)] }
      if w.holds L.T L.H L.K L.F L.x && w.serves L.T L.H L.K L.F L.x t.1 t.2.1 t.2.2 then some w else none

def serve (L : Loom) (ws : List Web) (t : Item) : Option (List Web) :=
  match ws.findIdx? fun w => { w with spots := [(t.1, t.2.1)] }.serves L.T L.H L.K L.F L.x t.1 t.2.1 t.2.2 with
  | some k => some (ws.zipIdx.map fun w => if w.2 == k then { w.1 with spots := (t.1, t.2.1) :: w.1.spots } else w.1)
  | none => (([12, 32, 56] : List Nat).findSome? fun r => weave L r t).map (· :: ws)

def serveAll (L : Loom) (ts : List Item) : List Web × List Item :=
  ts.foldl (fun st t => match serve L st.1 t with
    | some ws => (ws, st.2)
    | none => (st.1, t :: st.2)) ([], [])

def missing (A : Module) (x : Array Block) (ρ : Past) (w : Seek.Wish) (H : Hulls) (F : Flows) : List Item :=
  match Seek.lay A x (Elide.Seek.vowsOf A x fun _ => []) with
  | .error _ => []
  | .ok l =>
    let more := Elide.Seek.owned l.cx []
    let lo := Checked.Fast.starts l.bs
    let gaps := w.gaps.filterMap fun g => ((x[g.1]?).bind (·.insts[g.2]?)).bind fun i =>
      if isCheck i && !ρ.held i && (Seek.reasonAt l more (lo.getD g.1 0 + g.2) g.1 g.2).isNone then some (g.1, g.2, i) else none
    let softs := w.softs.filter fun s => (Seek.easeAt (tabOf A l.sight) (Seek.sceneSides (Seek.bareTab A) H F x s.1 s.2.1) l more s.2.2 s.1 s.2.1).isNone
    gaps ++ softs

def placesOf (x : Array Block) (i : Inst) : List Item :=
  x.toList.zipIdx.flatMap fun b => b.1.insts.toList.zipIdx.filterMap fun j => if j.1 == i then some (b.2, j.2, i) else none

def again (A M : Module) (x y : Array Block) (ρ : Past) : Option (Past × List Web) :=
  match Seek.wishes A M x y ρ.old with
  | .error _ => none
  | .ok w =>
    if w.work x > Seek.effort then none else
    let T := Seek.bareTab A
    let H := Seek.hullsOf T x
    let F := Seek.flowsOf T H x
    let lost := missing A x ρ w H F
    if lost.isEmpty then none else
    let L := loomOf T H F x
    let checks := (lost.filter fun t => isCheck t.2.2).map (·.2.2)
    let done := checks.eraseDups.foldl (fun (st : List Web × List Inst) i => match (placesOf x i).foldlM (serve L) st.1 with
      | some ws => (ws, i :: st.2)
      | none => st) ([], [])
    let ws := (lost.filter fun t => !isCheck t.2.2).foldl (fun ws t => (serve L ws t).getD ws) done.1
    if ws.isEmpty then none else
    let held := w.gaps.filterMap fun g => ((x[g.1]?).bind (·.insts[g.2]?)).bind fun i => if isCheck i && (ρ.held i || done.2.contains i) then some (g, i) else none
    some (⟨ρ.old, held.map fun g => ((w.ren[g.1.1]?).getD g.1.1, g.1.2 - (w.gaps.filter fun h => h.1 == g.1.1 && h.2 < g.1.2).length, g.2)⟩, ws)

def retry (A N : Module) (f : FnId) (ρ : Past) : Option (Past × List Web) :=
  match A.body? f, N.body? f with
  | some x, some y => again A N x y ρ
  | _, _ => none

end Ir.Late.Weave
