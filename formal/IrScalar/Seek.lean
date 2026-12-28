import IrArms.Seek
import IrScalar.Path
import IrScalar.Meet
set_option autoImplicit false

namespace Ir.Scalar

open Tab Seek Arms

structure Style extends Manner where
  cap : Nat := 0
  wide : Bool := false
  steps : Nat := 10
  passes : Nat := 6
  snap : Bool := false
  hold : Bool := false

structure Order where
  top : Std.TreeMap Nat Nat := ∅
  out : Std.TreeMap Nat Nat := ∅

def Order.at (o : Order) (d : Place) : Nat := o.out.getD d.out.blk 0 * 1000000 + o.top.getD ((d.low.getLast?).getD d.top).blk 0

structure Memo where
  order : Order := {}
  now : Nat := 0
  index : Std.TreeMap Nat (List (List Nat × Nat)) := ∅
  tally : Std.TreeMap Nat Nat := ∅
  places : Array (Place × Option Deed) := #[]
  todo : List Nat := []
  used : Nat := 0
  seeds : List (List Nat × Place) := []
  grown : List (List Nat × Place) := []

def Memo.find (m : Memo) (k : List Nat) : Option Nat := ((m.index.getD (listKey k) []).find? (·.1 == k)).map (·.2)

def one (w : Script → Script) : Deed → Deed :=
  match w .ret with
  | .top _ => .top
  | .out _ => .out
  | .both _ => .both
  | .drop _ => .drop
  | .enter ps _ => .enter ps
  | .leave _ => .leave
  | _ => id

def two (w : Script → Script → Script) : Deed → Deed → Deed :=
  match w .ret .ret with
  | .forkTop _ _ => .forkTop
  | .forkOut _ _ => .forkOut
  | .split j _ _ => .split j
  | .case j z _ _ => .case j z
  | _ => fun s _ => s

def stop (w : Nat → Script) (k : Nat) : Deed := match w 0 with | .call _ => .call k | _ => .cut k

def last : Script → Deed | .dead => .dead | _ => .ret

def reads (b : Block) (v : Vid) : Bool :=
  (match b.term with | .switch (.val w) _ _ => w == v | .cbr (.val w) _ _ => w == v | _ => false) ||
    b.insts.any fun a => match a.op with
      | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge | .enumTag => a.args.contains (.val v)
      | _ => false

def tested (bs : Array Block) : Nat → Bid → Vid → Bool
  | 0, _, _ => false
  | n + 1, b, v => match bs[b]? with
    | some k => reads k v || k.insts.isEmpty && match k.term with
        | .br t => match bs[t.blk]? with
            | some q => (t.args.zip q.params).any fun p => p.1 == .val v && tested bs n t.blk p.2.1
            | none => false
        | _ => false
    | none => false

def mark (tab : Tab) : Nat → Tm → List Nat
  | _, .bool b => [if b then 2 else 1]
  | 0, _ => []
  | n + 1, .name k =>
    (match tab.truth[k]? with | some b => [if b then 4 else 3] | none => []) ++
    match tab.nodes[k]? with
    | some (.app (.enumMake i) _ _ as) => (10 + i) :: as.flatMap (mark tab n)
    | some (.app .make _ _ as) => (as.flatMap (mark tab n)) ++ [5]
    | some (.bool b) => [if b then 2 else 1]
    | _ => []
  | _, _ => []

def marks (tab : Tab) (t : Tm) : List Nat :=
  match mark tab 3 t, t with
  | [], .int z => [100 + z.toNat, if z < 0 then (-z).toNat else 0]
  | m, _ => m

def side (sh : Std.TreeMap Nat Seek.Shape) (tab : Tab) (which : Nat) (h : Half) : List Nat :=
  match liveAt sh h with
  | none => []
  | some live => live.foldl (init := []) fun l v _ => match h.env[v]? with
    | some t => let m := mark tab 3 t; if m.isEmpty then l else which :: v :: m ++ l
    | none => l

def asked (tab : Tab) (which : Nat) (head : Bool) (h : Half) : List Nat :=
  if h.pos != 0 then [] else match h.body[h.blk]? with
    | some b => b.params.flatMap fun p => match h.env[p.1]? with
      | some t =>
        let m := match t with | .int _ => if head then [] else marks tab t | _ => mark tab 3 t
        if m.isEmpty || !tested h.body 8 h.blk p.1 then [] else which :: p.1 :: m
      | none => []
    | none => []

def signature (s : Arms.Plan) (wide : Bool) (x : Cfg) : List Nat :=
  asked x.tab 1 (s.leading x.top) x.top ++ asked x.tab 2 (s.headB.contains x.out.blk) x.out ++
    if wide then side s.shA x.tab 3 x.top ++ side s.shB x.tab 4 x.out ++ x.low.flatMap (side s.shA x.tab 5) else []

def expand (inv : Std.TreeMap Nat Nat) (tab : Tab) : Nat → Tm → Option Tm
  | n, .name j => match inv[j]? with
    | some i => some (.name i)
    | none => match n, tab.nodes[j]? with
      | n + 1, some (.app op ty tys as) => (as.mapM (expand inv tab n)).map (.app op ty tys)
      | n + 1, some (.elem b i k) => (expand inv tab n b).bind fun b => (expand inv tab n i).map (.elem b · k)
      | n + 1, some (.off b k) => (expand inv tab n b).map (.off · k)
      | _, _ => none
  | _, t => some t

def inverse (σ : Array (Option Tm)) : Std.TreeMap Nat Nat :=
  σ.toList.zipIdx.foldl (fun m p => match p.1 with | some (.name j) => if m.contains j then m else m.insert j p.2 | _ => m) ∅

structure Facts where
  truth : List (Tm × Bool) := []
  passed : List Tm := []

def kept (hold : Bool) (rs : Aid) (T : Tables) (e : Place) (x : Cfg) : Facts :=
  let inv := inverse (guess rs T e x)
  ⟨x.tab.truth.foldl (init := []) fun l i b => match expand inv x.tab 4 (.name i) with | some t => (t, b) :: l | none => l,
    if !hold then [] else x.tab.passed.foldl (init := []) fun l i _ => if inv.contains i then l else
      match expand inv x.tab 3 (.name i) with | some t => t :: l | none => l⟩

def Facts.both (p q : Facts) : Facts :=
  ⟨p.truth.filter fun a => q.truth.any fun b => b.2 == a.2 && b.1.same a.1, p.passed.filter fun a => q.passed.any a.same⟩

def enrich (e : Place) (l : Facts) : Place :=
  let r := l.truth.foldl (init := (e.tab, e.truth)) fun r p =>
    let q := r.1.put p.1
    match q.2 with
    | .name k => (q.1, if r.2.any (·.1 == k) then r.2 else (k, p.2) :: r.2)
    | _ => r
  let u := l.passed.foldl (init := (r.1, e.passed)) fun u t =>
    let q := u.1.put t
    match q.2 with
    | .name k => (q.1, if u.2.contains k then u.2 else k :: u.2)
    | _ => u
  { e with nodes := u.1.nodes, truth := r.2, passed := u.2 }

def arrive (s : Arms.Plan) (y : Style) (m : Memo) (x : Cfg) : Memo × Nat :=
  let base := keyOf x
  let n := m.tally.getD (listKey base) 0
  let key := if y.cap == 0 then base else
    let g := base ++ 0 :: signature s y.wide x
    if (m.find g).isSome || n < y.cap then g else base
  let rs : Aid := ⟨s.J.rules, s.soft⟩
  let T := s.J.A.tab
  let fresh := fun (_ : Unit) =>
    let d := join s.opts.keep s.shA s.shB x.tab (raw x) x
    enrich d (kept y.hold rs T d x)
  match m.find key with
  | some k => match m.places[k]? with
    | some (d, _) =>
      if fits rs T d x then (m, k) else
        let e := if s.manner.keen then
            merge ⟨d.tab, x.tab, rs, T, guess rs T d x, T.types.keys.findIdx? (· == .bool), ∅⟩ s.opts.keep s.shA s.shB d x
          else join s.opts.keep s.shA s.shB d.tab d x
        let e := match d.open_ s.J.home s.homeB with
          | some z => enrich e ((kept y.hold rs T e x).both (kept y.hold rs T e z))
          | none => e
        ({ m with places := m.places.set! k (e, none), todo := k :: m.todo, grown := if m.order.at e ≤ m.now then (key, e) :: m.grown.filter (·.1 != key) else m.grown }, k)
    | none => (m, k)
  | none =>
    let k := m.places.size
    let d := match m.seeds.find? (·.1 == key) with
      | some (_, d) => if fits rs T d x then d else fresh ()
      | none => fresh ()
    ({ m with
        places := m.places.push (d, none)
        index := m.index.insert (listKey key) ((key, k) :: m.index.getD (listKey key) [])
        tally := m.tally.insert (listKey base) (n + 1)
        todo := k :: m.todo }, k)

def pairKey (a b : Tm) : Nat := mixKey (min a.key b.key) (max a.key b.key)

def marked (T : Types) (tab : Tab) : Std.TreeMap Nat Unit :=
  tab.truth.foldl (init := ∅) fun s k _ => match compared T tab k with | some (_, a, b) => s.insert (pairKey a b) () | none => s

def ripe (T : Types) (tab : Tab) (seen : Std.TreeMap Nat Unit) (k : Nat) : Bool :=
  let told := fun t => match t with | Tm.name j => tab.truth.contains j || tab.ints.contains j | _ => false
  !tab.truth.contains k && match compared T tab k with
    | some (_, a, b) => a.same b || told a || told b || seen.contains (pairKey a b)
    | none => false

def halves (tab : Tab) : List Nat :=
  tab.truth.foldl (init := []) fun l (i : Nat) (c : Bool) => match tab.nodes[i]? with
    | some (Tm.app (.total .and) _ _ [a, b]) => if c then operands a ++ operands b ++ l else l
    | some (Tm.app (.total .or) _ _ [a, b]) => if c then l else operands a ++ operands b ++ l
    | _ => l
where operands (t : Tm) : List Nat := match t with | .name j => if tab.truth.contains j then [] else [j] | _ => []

def learnt (J : Court) (x : Cfg) (from_ : Nat) (all : Bool) : Option (Nat × Cfg) :=
  if x.tab.truth.isEmpty && x.tab.ints.isEmpty then none else
  let T := J.A.tab.types
  let try_ := fun k => (infer J x k).map (k, ·)
  match if all then (halves x.tab).findSome? try_ else none with
  | some r => some r
  | none =>
    let seen := marked T x.tab
    (List.range' from_ (x.tab.size - from_)).findSome? fun k => if ripe T x.tab seen k then try_ k else none

def replaced (x y : Half) : List (Vid × Nat) :=
  y.env.foldl (init := []) fun l (v : Nat) (t : Tm) => match t, x.env[v]? with | Tm.bool _, some (Tm.name k) => (v, k) :: l | _, _ => l

structure Past where
  top : List (Vid × Nat) := []
  out : List (Vid × Nat) := []

def Past.after (p : Past) (x y : Cfg) : Past := ⟨replaced x.top y.top ++ p.top, replaced x.out y.out ++ p.out⟩

def Past.back (p : Past) (s : Arms.Plan) (x : Cfg) : Option (List (Vid × Nat) × List (Vid × Nat)) :=
  let T := s.J.A.tab.types
  let pick := fun (sh : Std.TreeMap Nat Seek.Shape) (h : Half) (l : List (Vid × Nat)) =>
    let live := liveAt sh h
    l.filter fun q => live.elim true (·.contains q.1) && match h.env[q.1]?, sharp T x.tab q.2 with | some (Tm.bool b), some c => b == c | _, _ => false
  let l := pick s.shA x.top p.top
  let r := pick s.shB x.out p.out
  if l.isEmpty && r.isEmpty then none else some (l, r)

def standingFacts (T : Types) (x : Cfg) : List Nat :=
  let names := fun (h : Half) (s : Std.TreeMap Nat Unit) => h.env.foldl (init := s) fun s _ t => match t with | Tm.name k => s.insert k () | _ => s
  let held := names x.top (names x.out ∅)
  x.tab.truth.foldl (init := []) fun l k _ => if held.contains k && firm T x.tab k then k :: l else l

def decided (step : Cfg → Option Cfg) (side : Cfg → Half) : Nat → Cfg → Bool
  | 0, x => branches (side x) && (step x).isSome
  | n + 1, x => if branches (side x) then (step x).isSome else match (side x).code with
    | some (.inl a) => a.op.pure && (step x).elim false (decided step side n)
    | _ => false

def snaps (s : Arms.Plan) (x : Cfg) : Option Cfg := if decided (oneOut s.court) Cfg.out 3 x then oneOut s.court x else none

def trail (s : Arms.Plan) (style : Style) : Nat → Memo → Alone → Past → Cfg → List Nat → Nat → Bool → Bool → Bool → Except (Why × Memo) (Memo × Deed)
  | 0, m, _, _, _, _, _, _, _, _ => .error (.limit, m)
  | n + 1, m, w, p, x, k :: ks, seen, mid, i, o => match infer s.court x k with
    | some y => (trail s style n m w (p.after x y) y ks seen mid i o).map fun r => (r.1, .infer k r.2)
    | none => trail s style n m w p x ks seen mid i o
  | n + 1, m, w, p, x, [], seen, mid, i, o =>
    if m.used ≥ s.opts.steps then .error (.limit, m) else
    let m := { m with used := m.used + 1 }
    match if seen == 0 || seen < x.tab.size then learnt s.court x seen (seen == 0) else none with
    | some (k, y) => (trail s style n m w (p.after x y) y [] 0 mid i o).map fun r => (r.1, .infer k r.2)
    | none =>
    let seen := x.tab.size
    match Arms.next s x mid i o with
    | .one wrap y i o => (trail s style n m (w.move x y) p y [] seen mid i o).map fun r => (r.1, one wrap r.2)
    | .past top wrap y =>
      let key := if top then standing x.top x.low else standing x.out []
      let laps := if top then w.top else w.out
      if laps.count key > s.opts.laps then
        .error (apart x s!"a loop of the {if top then "input" else "output"} that the other side does not walk", m)
      else
        let w := w.move x y
        let w := if top then { w with top := key :: laps } else { w with out := key :: laps }
        (trail s style n m w p y [] seen false (i || top) (o || !top)).map fun r => (r.1, one wrap r.2)
    | .two wrap y z => do
      let mid := turns s x mid o
      let r ← trail s style n m w (p.after x y) y [] 0 mid i o
      let q ← trail s style n r.1 w (p.after x z) z [] 0 mid i o
      return (q.1, two wrap r.2 q.2)
    | .done t => .ok (m, last t)
    | .land wrap y =>
      let cuts := match wrap 0 with | .cut _ => true | _ => false
      match if cuts && style.snap then snaps s y else none with
      | some z => (trail s style n m (w.move y z) p z [] seen mid i true).map fun r => (r.1, one .out r.2)
      | none => match if cuts then p.back s y else none with
        | some (a, b) => let r := arrive s style m (bring s.court y a b); .ok (r.1, .bring a b (stop wrap r.2))
        | none => let r := arrive s style m y; .ok (r.1, stop wrap r.2)
    | .stuck => .error (apart x "no step fits", m)

def back (bs : Array Block) : Nat → List (Bid × Bool) → Std.TreeSet Nat → List Nat → List Nat
  | 0, _, _, l | _, [], _, l => l
  | n + 1, (b, true) :: r, s, l => back bs n r s (b :: l)
  | n + 1, (b, false) :: r, s, l =>
    if s.contains b then back bs n r s l else
      back bs n (((bs[b]?).elim [] fun k => k.term.succs.map (·, false)) ++ (b, true) :: r) (s.insert b) l

def ranks (bs : Array Block) : Std.TreeMap Nat Nat :=
  mapOf (back bs (bs.foldl (fun n b => n + b.term.succs.length + 3) 3) [(0, false)] ∅ []).zipIdx

def Order.of (o : Order) (m : Memo) (k : Nat) : Nat := (m.places[k]?).elim 0 fun p => o.at p.1

def settle (s : Arms.Plan) (style : Style) (order : Order) : Nat → Memo → Except (Why × Memo) Memo
  | 0, m => .error (.limit, m)
  | n + 1, m => match m.todo with
    | [] => .ok m
    | k0 :: rest0 =>
      let k := (rest0.foldl (fun b k => let v := order.of m k; if v < b.2 then (k, v) else b) (k0, order.of m k0)).1
      let rest := m.todo.filter (· != k)
      match m.places[k]? with
      | some (d, none) => match d.open_ s.J.home s.homeB with
        | some x => do
          let r ← trail s style s.opts.steps { m with todo := rest, now := order.at d } {} {} x (standingFacts s.J.A.tab.types x) 0 false false false
          let places := match r.1.places[k]? with
            | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
            | none => r.1.places
          settle s style order n { r.1 with places := places }
        | none => .error (.search 0 "a place has no body", m)
      | _ => settle s style order n { m with todo := rest }

def rounds (s : Arms.Plan) (style : Style) (order : Order) (x : Cfg) (first : Option Why) :
    Nat → List (List Nat × Place) → Nat → Except (Why × Nat) Memo
  | 0, _, used => .error (first.getD .limit, used)
  | n + 1, seeds, used => match settle s style order s.opts.rounds (arrive s style { seeds := seeds, used := used, order := order } x).1 with
    | .ok m => .ok m
    | .error (w, m) =>
      if m.grown.isEmpty then .error (first.getD w, m.used) else
        rounds s style order x (some (first.getD w)) n (m.grown ++ seeds.filter fun p => !m.grown.any (·.1 == p.1)) m.used

def weight (M : Module) (f : FnId) : Nat := ((M.body? f).getD #[]).foldl (fun n b => n + b.insts.size + 1) 0

def finish (A B : Module) (f : FnId) (x : Cfg) (m : Memo) : Except Why Proof :=
  match m.places.toList.mapM fun p => p.2.map (p.1, ·) with
  | some l => .ok ⟨missing A B f, x.top.pick, l.toArray⟩
  | none => .error (.search 0 "a place has no script")

def seekIn (kit : Kit) (opts : Options) (style : Style) (soft : Bool) (A B : Module) (f : FnId) (left : Nat) : Except Why Proof × Nat :=
  match ready kit { opts with steps := min left (2000 + style.steps * (weight A f + weight B f)) } style.toManner soft A B f with
  | .error w => (.error w, 0)
  | .ok p => match rounds p.1 style ⟨ranks p.2.top.body, ranks p.2.out.body⟩ p.2 none style.passes [] 0 with
    | .ok m => (finish A B f p.2 m, left - m.used)
    | .error (w, used) => (.error w, left - used)

def styles : List Style :=
  [{ cap := 8 }, { cap := 8, snap := true }, { cap := 8, hold := true }, { cap := 8, over := true }, { cap := 8, keen := true }, { cap := 8, wide := true, snap := true },
    { cap := 8, over := true, snap := true }, { cap := 8, wide := true }, { cap := 8, keen := true, thru := true }, { cap := 8, lone := true },
    { cap := 8, over := true, keen := true }, { cap := 40, wide := true, steps := 40 }, {}]

def tries (kit : Kit) (opts : Options) (soft : Bool) (A B : Module) (f : FnId) (first : Why) : Nat → List Style → Except Why Proof
  | 0, _ | _, [] => .error first
  | left, m :: ms => match seekIn kit opts m soft A B f left with
    | (.ok c, _) => .ok c
    | (.error _, left) => tries kit opts soft A B f first left ms

def allowance (w : Nat) : Nat := min (8000 + 16 * w) (80000000 / (w + 1))

def seek (kit : Kit) (opts : Options) (soft : Bool) (A B : Module) (f : FnId) : Except Why Proof :=
  match seekIn kit opts { cap := 8 } soft A B f (allowance (weight A f + weight B f)) with
  | (.ok c, _) => .ok c
  | (.error w, left) => (tries kit opts soft A B f w left (styles.drop 1)).mapError (excuse soft A B f)

end Ir.Scalar
