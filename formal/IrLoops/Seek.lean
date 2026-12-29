import IrLoops.Path
import IrLoops.Twin
set_option autoImplicit false

namespace Ir.Loops

open Tab Arms

def slip (p : Tm × Tm) : List (Tm × Tm) → List (Tm × Tm)
  | [] => [p]
  | q :: l => if order p.1 ≤ order q.1 then p :: q :: l else q :: slip p l

def ordered (l : List (Tm × Tm)) : List (Tm × Tm) := l.foldr slip []

def pieces (w : Sides) (a b : Tm) : Option Parts :=
  match w.parts a b with | some p => some p | none => w.reversed a b

def blends (f : Seek.Mix → Tm → Tm → Seek.Mix × Tm) : Seek.Mix → List (Tm × Tm) → Seek.Mix × List Tm
  | m, [] => (m, [])
  | m, (a, b) :: l => let r := f m a b; let q := blends f r.1 l; (q.1, r.2 :: q.2)

def blend (w : Sides) : Nat → Seek.Mix → Tm → Tm → Seek.Mix × Tm
  | 0, m, a, b =>
    if a.atom && a.same b && (match a with | .name _ => false | _ => true) then (m, a) else
    match Mix.known m a b with
    | some t => (m, t)
    | none => m.add (mixKey a.key b.key) a b (.name m.nodes.size)
  | n + 1, m, a, b =>
    if a.atom && a.same b && (match a with | .name _ => false | _ => true) then (m, a) else
    let key := mixKey a.key b.key
    match Mix.known m a b with
    | some t => (m, t)
    | none =>
      let free := fun (_ : Unit) => match w.other m a b with
        | some t => m.add key a b t
        | none => m.add key a b (.name m.nodes.size)
      match pieces w a b, Seek.look w.S a, Seek.look w.T b with
      | some p, _, _ =>
        let r := blends (blend w n) m p.kids
        if r.2.any (Arms.fresh m.nodes.size r.1) && (w.other m a b).isSome then free () else r.1.add key a b (.app p.op p.ty p.tys r.2)
      | _, .elem p i s, .elem q j s' =>
        if s = s' then
          let r := blend w n m p q; let u := blend w n r.1 i j; u.1.add key a b (.elem r.2 u.2 s)
        else free ()
      | _, .off p k, .off q k' =>
        if k = k' then let r := blend w n m p q; r.1.add key a b (.off r.2 k) else free ()
      | _, _, _ => free ()

structure Ends where
  left : Std.TreeMap Nat Tm := ∅
  right : Std.TreeMap Nat Tm := ∅
  whole : Std.TreeMap Nat (Tm × Tm) := ∅

def endsOf (m : Seek.Mix) : Ends :=
  m.seen.foldl (init := {}) fun e _ l => l.foldl (init := e) fun e p => match p.2.2 with
    | .name k => if e.right.contains k then e else
      { left := e.left.insert k p.1, right := e.right.insert k p.2.1,
        whole := match p.2.1 with | .name j => if e.whole.contains j then e.whole else e.whole.insert j (p.1, p.2.2) | _ => e.whole }
    | _ => e

def trapped : Tm → Bool | .app op _ _ _ => !op.sure | _ => false

structure Load where
  mix : Seek.Mix
  whole : Std.TreeMap Nat (Tm × Tm)

def hold (m : Seek.Mix) (t : Tm) : Seek.Mix × Nat :=
  match m.nodes.toList.findIdx? (·.same t) with
  | some k => (m, k)
  | none => ({ m with nodes := m.nodes.push t }, m.nodes.size)

def carries (f : Load → Tm → Option (Load × Tm × Tm)) : Load → List Tm → Option (Load × List Tm × List Tm)
  | c, [] => some (c, [], [])
  | c, u :: us => match f c u with
    | some r => (carries f r.1 us).map fun q => (q.1, r.2.1 :: q.2.1, r.2.2 :: q.2.2)
    | none => none

def carry (w : Sides) : Nat → Load → Tm → Option (Load × Tm × Tm)
  | 0, c, t => match t with
    | .name j => (c.whole[j]?).map fun p => (c, p)
    | t => if t.atom then some (c, t, t) else none
  | n + 1, c, t => match t with
    | .name j => match c.whole[j]?, w.T.nodes[j]? with
      | some p, _ => some (c, p)
      | none, some (.app op ty tys us) => (carries (carry w n) c us).bind fun r =>
        let a := match w.S.look (.app op ty tys r.2.1) with
          | some i => some (Tm.name i)
          | none => shorter w.rules w.tables op ty tys r.2.1
        a.map fun a =>
          let q := hold r.1.mix (.app op ty tys r.2.2)
          (⟨q.1, r.1.whole.insert j (a, .name q.2)⟩, a, .name q.2)
      | _, _ => none
    | t => if t.atom then some (c, t, t) else none

def proven (w : Sides) (m : Seek.Mix) : Seek.Mix :=
  let rs := w.rules.rules
  let e := endsOf m
  let one := (List.range m.nodes.size).foldl (init := []) fun l k => match m.nodes[k]? with
    | some t => if trapped t && goes rs w.tables w.S (t.sub fun i => (e.left[i]?).getD (.name i)) &&
          goes rs w.tables w.T (t.sub fun i => (e.right[i]?).getD (.name i)) then k :: l else l
    | none => l
  let r := w.T.passed.foldl (init := (⟨{ m with passed := one }, e.whole⟩ : Load)) fun c j _ => if c.whole.contains j then c else match w.T.nodes[j]? with
    | some (.app op ty tys us) => if op.sure then c else match carries (carry w 4) c us with
      | some r => if goes rs w.tables w.S (.app op ty tys r.2.1) then
          let q := hold r.1.mix (.app op ty tys r.2.2)
          { r.1 with mix := { q.1 with passed := if q.1.passed.contains q.2 then q.1.passed else q.2 :: q.1.passed } }
        else c
      | none => c
    | _ => c
  r.mix

def truths (S U : Tab) (m : Seek.Mix) : Seek.Mix :=
  m.seen.foldl (init := m) fun m _ l => l.foldl (init := m) fun m p => match p with
    | (.name i, .name j, .name k) => match S.truth[i]?, U.truth[j]? with
      | some b, some c => if b = c then { m with truth := (k, b) :: m.truth } else m
      | _, _ => m
    | _ => m

def bring (w : Sides) : Nat → Load → Tm → Option (Load × Tm × Tm)
  | 0, c, t => carry w 0 c t
  | n + 1, c, t => match t with
    | .name j => match c.whole[j]?, w.T.nodes[j]? with
      | some p, _ => some (c, p)
      | none, some u =>
        let put := fun (r : Load) (a b : Tm) => (w.S.look a).map fun i =>
          let q := hold r.mix b
          ((⟨q.1, r.whole.insert j (.name i, .name q.2)⟩ : Load), Tm.name i, Tm.name q.2)
        match u with
        | .app op ty tys us => (carries (bring w n) c us).bind fun r => put r.1 (.app op ty tys r.2.1) (.app op ty tys r.2.2)
        | .off b k => (bring w n c b).bind fun r => put r.1 (.off r.2.1 k) (.off r.2.2 k)
        | _ => none
      | _, _ => none
    | t => if t.atom then some (c, t, t) else none

def alikes (m : Seek.Mix) (t : Tm) : List (Tm × Tm) := match t with
  | .int _ => m.seen.foldl (fun l _ q => q.foldl (fun l p => if p.2.1 == t && p.1 != t then (p.1, p.2.2) :: l else l) l) []
  | _ => []

def choices : List (List (Tm × Tm)) → List (List Tm × List Tm)
  | [] => [([], [])]
  | l :: ls => (choices ls).flatMap fun r => l.map fun p => (p.1 :: r.1, p.2 :: r.2)

def upheld (w : Sides) (m : Seek.Mix) : Seek.Mix :=
  let r := w.T.truth.foldl (init := (⟨m, (endsOf m).whole⟩ : Load)) fun c j b => match w.T.nodes[j]? with
    | some (.app (.total o) ty tys us) =>
      if o == .lt || o == .le || o == .ge then match carries (bring w 6) c us with
        | some r =>
          let l := choices ((us.zip (r.2.1.zip r.2.2)).map fun p => p.2 :: alikes m p.1)
          l.foldl (init := c) fun c p => match w.S.look (.app (.total o) ty tys p.1) with
            | some i => if w.S.truth[i]? == some b then
                let q := hold (if c.mix.nodes.size < r.1.mix.nodes.size then r.1 else c).mix (.app (.total o) ty tys p.2)
                { (if c.mix.nodes.size < r.1.mix.nodes.size then r.1 else c) with
                  mix := { q.1 with truth := if q.1.truth.contains (q.2, b) then q.1.truth else (q.2, b) :: q.1.truth } }
              else c
            | none => c
        | none => c
      else c
    | _ => c
  r.mix

def merge (w : Sides) (facts : Bool) (depth : Nat) (shA shB : Std.TreeMap Nat Seek.Shape) (d : Place) (x : Cfg) : Place :=
  let lives := fun (sh : Std.TreeMap Nat Seek.Shape) (h : Half) => let l := Seek.liveAt sh h; fun v => l.elim true (·.contains v)
  let all := paired (lives shB x.out) d.out.env x.out.env ++ paired (lives shA x.top) d.top.env x.top.env ++
    ((d.low.zip x.low).flatMap fun p => paired (lives shA p.2) p.1.env p.2.env) ++ paired (fun _ => true) d.slots x.slots
  let w := { w with origins := all.foldl (fun s p => match p.2 with | .name i => if s.contains i then s else s.insert i p.1 | _ => s) ∅ }
  let m := (ordered all).foldl (fun m p => (blend w depth m p.1 p.2).1) ({} : Seek.Mix)
  let env := fun (keep : Nat → Bool) (l : List (Nat × Tm)) (e : Std.TreeMap Nat Tm) =>
    l.filterMap fun p => if keep p.1 then (e[p.1]?).map fun t => (p.1, (blend w depth m p.2 t).2) else none
  let spot := fun (sh : Std.TreeMap Nat Seek.Shape) (s : Spot) (h : Half) => { s with env := env (lives sh h) s.env h.env }
  let out := spot shB d.out x.out
  let top := spot shA d.top x.top
  let low := (d.low.zip x.low).map fun p => spot shA p.1 p.2
  let slots := env (fun _ => true) d.slots x.slots
  let m := truths w.S w.T (proven w m)
  let m := if facts then upheld w m else m
  { nodes := m.nodes, passed := m.passed, truth := m.truth, top := top, low := low, out := out, slots := slots, lays := d.lays }

structure Memo where
  index : Std.TreeMap Nat (List (List Nat × Nat)) := ∅
  places : Array (Place × Option Script) := #[]
  todo : List Nat := []
  used : Nat := 0

def Memo.find (m : Memo) (k : List Nat) : Option Nat := ((m.index.getD (Seek.listKey k) []).find? (·.1 == k)).map (·.2)

def arrive (s : Arms.Plan) (facts : Bool) (m : Memo) (x : Cfg) : Memo × Nat :=
  let key := Seek.keyOf x
  let rs : Aid := s.court.aid
  let T := s.J.A.tab
  let no := T.types.keys.findIdx? (· == .bool)
  match m.find key with
  | some k => match m.places[k]? with
    | some (d, _) =>
      if fits rs T d x then (m, k) else
        ({ m with places := m.places.setIfInBounds k (merge ⟨d.tab, x.tab, rs, T, guess rs T d x, no, ∅⟩ facts s.opts.keep s.shA s.shB d x, none), todo := k :: m.todo }, k)
    | none => (m, k)
  | none =>
    let k := m.places.size
    let r := Seek.raw x
    let d := merge ⟨x.tab, x.tab, rs, T, #[], no, ∅⟩ facts s.opts.keep s.shA s.shB r x
    ({ m with
        places := m.places.push (d, none)
        index := m.index.insert (Seek.listKey key) ((key, k) :: m.index.getD (Seek.listKey key) [])
        todo := k :: m.todo }, k)

inductive Next
  | one (wrap : Script → Script) (x : Cfg) (i o : Bool)
  | two (wrap : Script → Script → Script) (x y : Cfg)
  | done (s : Script)
  | land (wrap : Nat → Script) (x : Cfg)
  | past (top : Bool) (wrap : Script → Script) (x : Cfg)
  | stuck

structure Way extends Arms.Plan where
  first : Nat
  clones : Bool
  twin : Option (Std.TreeMap Nat Nat) := none
  fresh : Std.TreeMap Nat Unit := ∅
  bars : Std.TreeMap Nat Unit := ∅

def joins (sh : Std.TreeMap Nat Seek.Shape) (f : FnId) (b : Nat) : Bool := match sh[f]? with | some s => s.joins.contains b | none => false

def Way.common (s : Way) (h : Half) : Bool := h.pos == 0 && !s.fresh.contains h.blk && joins s.shA s.fn h.blk && joins s.shB s.fn h.blk

def Way.clone (s : Way) (h : Half) : Bool := match s.twin with
  | some m => h.pos == 0 && m.contains h.blk
  | none => s.clones && h.pos == 0 && s.first ≤ h.blk && joins s.shB s.fn h.blk

def Way.stopIn (s : Way) (h : Half) : Bool := if s.clones then h.pos == 0 && joins s.shA s.fn h.blk else s.common h

def Way.bar (s : Way) (h : Half) : Bool := h.pos == 0 && s.bars.contains h.blk

def Way.stopOut (s : Way) (h : Half) : Bool := s.common h || s.clone h || s.bar h

def Way.pairs (s : Way) (x : Cfg) : Bool := s.stopIn x.top && s.stopOut x.out && match s.twin.bind (·[x.out.blk]?) with
  | some b => x.top.blk == b
  | none => x.top.blk == x.out.blk || s.clone x.out || s.bar x.out

def Way.holds (s : Way) (x : Cfg) : Bool := s.fresh.contains x.out.blk && x.top.pos == 0 && joins s.shA s.fn x.top.blk

def tests (s : Way) (x : Cfg) (h : Half) : Option Next :=
  match Seek.caseIn h s.J.A.tab x.tab with
  | some (j, z) => some (.two (.case j z) { x with tab := x.tab.test j z true } { x with tab := x.tab.test j z false })
  | none => match (openCond x.tab h).bind (teachAny s.court x) with
    | some (j, y, z) => some (.two (.split j) y z)
    | none => none

def forkIn (s : Way) (x : Cfg) : Option Next :=
  (tests s x x.top).orElse fun _ => match splitTop s.J x with | some [y, z] => some (.two .forkTop y z) | _ => none

def forkAt (s : Way) (x : Cfg) : Option Next :=
  (tests s x x.out).orElse fun _ => match splitOut s.J x with | some [y, z] => some (.two .forkOut y z) | _ => none

def leadTo (J : Court) (b : Inst) : Nat → Nat → Cfg → Option Nat
  | 0, _, _ => none
  | n + 1, c, x => if meets J x b then some c else (ahead J x).bind (leadTo J b n (c + 1))

def hoisted (s : Way) (x : Cfg) : Option Next :=
  match x.out.code with
  | some (.inl b) => if !b.op.pure then none else
    ((leadTo s.court b 96 0 x).bind fun c => (early s.court x c).map fun y => .one (.early c) y false true)
  | _ => none

def laps (J : Court) (q : Job) : Nat → Nat → Lap → Option Nat
  | 0, _, _ => none
  | n + 1, c, s =>
    if s.at_ = q.lanes then match s.x.top.code, lapTop J q s with
      | some (.inl _), some t => laps J q n (c + 1) t
      | _, _ => some c
    else (lapTop J q s).bind (laps J q n (c + 1))

def widened (s : Way) (x : Cfg) (i : Bool) : Option Next :=
  match x.out.code with
  | some (.inl b) => (blockOut s.J.A.tab x b 4000).bind fun r => (laps s.court r.1 4000 0 r.2).bind fun c =>
      (early s.court x (c - 1)).map fun y => .one (.early (c - 1)) y i true
  | _ => none

def meet (s : Way) (x : Cfg) : Option Next :=
  match twoBoth s.J x with
  | some y => some (.one .both y true true)
  | none => (twoCall s.J x).map (.land .call)

def next (s : Way) (x : Cfg) (i o : Bool) : Next :=
  if isDead x then .done .dead else
  if ends s.J x then .done .ret else
  let ts := i && s.stopIn x.top
  let os := o && s.stopOut x.out && (i || !s.bar x.out)
  if ts && os && s.pairs x then .land .cut x else
  let held := s.holds x
  match if !held || os then none else (Arms.oneOut s.court x).map fun y => Next.one .out y i true with
  | some n => n
  | none => match if s.fresh.isEmpty then none else widened s x i with
  | some n => n
  | none => match if !held || os then none else forkAt s x with
  | some n => n
  | none => match if ts then none else Arms.oneTop s.court x with
  | some y => .one .top y true o
  | none => match if os then none else Arms.oneOut s.court x with
  | some y => .one .out y i true
  | none =>
  let free := if ts || os then none else meet s x
  match free with
  | some n => n
  | none => match if os then none else hoisted s x with
  | some (.one w y _ o) => .one w y i o
  | _ => match if ts then none else forkIn s x with
  | some n => n
  | none => match if os then none else forkAt s x with
  | some n => n
  | none => match if ts then Arms.oneTop s.court x else none with
  | some y => .past true .top y
  | none => match if os then Arms.oneOut s.court x else none with
  | some y => .past false .out y
  | none => match if ts || os then meet s x else none with
  | some n => n
  | none => match oneDrop x with
  | some y => .one .drop y true o
  | none => if ts && os then .land .cut x else .stuck

def trail (s : Way) : Nat → Memo → Seek.Alone → Cfg → Bool → Bool → Except Why (Memo × Script)
  | 0, _, _, _, _, _ => .error .limit
  | n + 1, m, w, x, i, o =>
    if m.used ≥ s.opts.steps then .error .limit else
    let m := { m with used := m.used + 1 }
    match next s x i o with
    | .one wrap y i o => match trail s n m (w.move x y) y i o with
      | .ok r => .ok (r.1, wrap r.2)
      | .error e => .error e
    | .past top wrap y =>
      let key := if top then Seek.standing x.top x.low else Seek.standing x.out []
      let laps := if top then w.top else w.out
      if laps.count key > s.opts.laps then .error (Seek.apart x s!"a loop of the {if top then "input" else "output"} that the other side does not walk")
      else
        let w := w.move x y
        let w := if top then { w with top := key :: laps } else { w with out := key :: laps }
        match trail s n m w y (i || top) (o || !top) with
        | .ok r => .ok (r.1, wrap r.2)
        | .error e => .error e
    | .two wrap y z => match trail s n m w y i o with
      | .ok r => match trail s n r.1 w z i o with
        | .ok q => .ok (q.1, wrap r.2 q.2)
        | .error e => .error e
      | .error e => .error e
    | .done t => .ok (m, t)
    | .land wrap y => let r := arrive s.toPlan (!s.fresh.isEmpty) m y; .ok (r.1, wrap r.2)
    | .stuck => .error (Seek.apart x "no step fits")

def finish (s : Way) : Nat → Memo → Except Why Memo
  | 0, _ => .error .limit
  | n + 1, m => match m.todo with
    | [] => .ok m
    | k :: rest => match m.places[k]? with
      | some (d, none) => match d.open_ s.J.home s.homeB with
        | some x => match trail s s.opts.steps { m with todo := rest } {} x false false with
          | .ok r => finish s n { r.1 with places := match r.1.places[k]? with
              | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.setIfInBounds k (d', some r.2)
              | none => r.1.places }
          | .error e => .error e
        | none => .error (.search 0 "a place has no body")
      | _ => finish s n { m with todo := rest }

def scripts : List (Place × Option Script) → Option (List (Place × Script))
  | [] => some []
  | (d, some t) :: l => (scripts l).map ((d, t) :: ·)
  | (_, none) :: _ => none

def heads (M : Module) (f : FnId) : Nat := match M.body? f with | some bs => (headsOf bs).size | none => 0

def bulk (M : Module) (f : FnId) : Nat := match M.body? f with | some bs => bs.foldl (fun n b => n + b.insts.size) 0 | none => 0

def blocks (M : Module) (f : FnId) : Nat := match M.body? f with | some bs => bs.size | none => 0

def twinned (A B : Module) (f : FnId) : Option (Std.TreeMap Nat Nat) :=
  match A.body? f, B.body? f with
  | some a, some b => let m := twins a b (Seek.shape a).joins (Seek.shape b).joins; if m.isEmpty then none else some m
  | _, _ => none

def renamed (A B : Module) (f : FnId) : Std.TreeMap Nat Nat :=
  match A.body? f, B.body? f with
  | some a, some b => twins a b (Seek.shape a).joins (Seek.shape b).joins 0
  | _, _ => ∅

def rows (bs : Array Block) : Nat :=
  bs.foldl (fun n b => b.insts.foldl (fun n i => if i.op = .vecMem .store then n + 1 else n) n) 0

def wider (A B : Module) (f : FnId) : Bool :=
  match A.body? f, B.body? f with
  | some a, some b => rows a < rows b
  | _, _ => false

def consts (b : Block) : List Int :=
  b.insts.toList.flatMap fun i => i.args.filterMap fun o => match o with | .int z _ => some z | _ => none

def newOnes (A B : Module) (f : FnId) : Std.TreeMap Nat Unit :=
  match A.body? f, B.body? f with
  | some as, some bs => (List.range bs.size).foldl (init := ∅) fun m k => match as[k]?, bs[k]? with
    | some a, some b => if alike a b && consts a == consts b then m else m.insert k ()
    | _, _ => m.insert k ()
  | _, _ => ∅

def barsOf (B : Module) (f : FnId) (fresh : Std.TreeMap Nat Unit) : Std.TreeMap Nat Unit :=
  match B.body? f with
  | some bs => fresh.foldl (init := ∅) fun m k _ => match bs[k]? with
    | some b => match b.term with
      | .cbr _ y _ => match bs[y.blk]? with
        | some d =>
          let back := match d.term with | .br t => t.blk == k | _ => false
          let wide := d.insts.any fun i => decide (i.op = .vecMem .store)
          let near := b.insts.any fun i => match i.args with | [_, .int z _] => decide (z ≤ 16384) | _ => false
          if back && wide && !near then m.insert k () else m
        | none => m
      | _ => m
    | none => m
  | none => ∅

def walk (kit : Kit) (opts : Seek.Options) (soft : Bool) (A B : Module) (f : FnId) (twin : Option (Std.TreeMap Nat Nat) := none) : Except Why Cert :=
  match ready kit opts {} soft A B f with
  | .ok (s, x) =>
    let fresh := if wider A B f then newOnes A B f else ∅
    match finish { toPlan := s, first := blocks A f, clones := heads A f != heads B f, twin, fresh, bars := barsOf B f fresh } opts.rounds (arrive s (!fresh.isEmpty) {} x).1 with
    | .ok m => match scripts m.places.toList with
      | some l => .ok ⟨[], x.top.pick, l.toArray⟩
      | none => .error (.search 0 "a place has no script")
    | .error e => .error e
  | .error e => .error e

def opts (n : Nat) : Seek.Options := { keep := 6, steps := if n < 2500 then 20000 else 4000, rounds := 4000 }

def seekWith (soft : Bool) (A B : Module) (f : FnId) : Except Why Cert :=
  let n := bulk A f
  let m := bulk B f
  let alike := heads A f == heads B f
  let near := alike && n ≤ m && m ≤ n + 4
  let old := fun (_ : Unit) => (Arms.seek Arms.kit Arms.opts soft A B f).map Cert.of
  let own := fun (_ : Unit) => walk Arms.kit (opts n) soft A B f
  if wider A B f then
    let plain := fun (_ : Unit) => walk Arms.kit { opts n with steps := 20000 } soft A B f
    let moved := fun (_ : Unit) => walk Arms.kit { opts n with steps := 20000 } soft A B f (some (renamed A B f))
    if heads B f < heads A f then match moved () with
      | .ok c => .ok c
      | .error w => match plain () with | .ok c => .ok c | .error _ => .error w
    else match plain () with
      | .ok c => .ok c
      | .error w => match moved () with | .ok c => .ok c | .error _ => .error w
  else
  if near then own () else if 2500 < n then old () else
  if alike then match own () with
    | .ok c => .ok c
    | .error w => match old () with | .ok c => .ok c | .error _ => .error w
  else
    let next := fun (_ : Unit) => match twinned A B f with
      | some m => walk Arms.kit { opts n with steps := 80000 } soft A B f (some m)
      | none => .error .limit
    match old () with
    | .ok c => .ok c
    | .error w => match next () with
      | .ok c => .ok c
      | .error _ => match own () with | .ok c => .ok c | .error _ => .error w

def seek (soft : Bool) : Search := lone (seekWith soft)

def check : Check := checkWith Arms.kit (seek false)

theorem sound {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) : Refines W A B :=
  checkWith_sound Arms.kit (seek false) hA hB h

def stage : Stage := .of "loops" check sound

end Ir.Loops
