import IrKit.Sound
import IrKit.Dom
set_option autoImplicit false

namespace Ir

open Tab

namespace Seek

abbrev Vars := Std.TreeMap Vid Unit

def Vars.of (l : List Vid) (s : Vars) : Vars := l.foldl (fun s v => s.insert v ()) s

def without (s : Vars) (l : List Vid) : Vars := l.foldl (fun s v => s.erase v) s

def backInst (s : Vars) (i : Inst) : Vars :=
  Vars.of (i.args.flatMap Opnd.uses) (match i.res with | some r => s.erase r | none => s)

def liveEnd (ins : Array Vars) (t : Term) : Vars :=
  Vars.of t.uses (t.succs.foldl (fun s b => (ins[b]?.getD ∅).foldl (fun s v _ => s.insert v ()) s) ∅)

def liveFrom (ins : Array Vars) (b : Block) (pos : Nat) : Vars :=
  (b.insts.toList.drop pos).foldr (fun i s => backInst s i) (liveEnd ins b.term)

def liveRound (bs : Array Block) (ins : Array Vars) : Array Vars :=
  let one := fun (i : Nat) (ins : Array Vars) => match bs[i]? with
    | some b => ins.set! i (without (liveFrom ins b 0) (b.params.map (·.1)))
    | none => ins
  let order := List.range bs.size
  order.foldl (fun ins i => one i ins) (order.foldr one ins)

def total (ins : Array Vars) : Nat := ins.foldl (fun n s => n + s.size) 0

def liveIn (bs : Array Block) : Nat → Array Vars → Array Vars
  | 0, ins => ins
  | n + 1, ins => let next := liveRound bs ins; if total next == total ins then next else liveIn bs n next

def joins (bs : Array Block) : Std.TreeMap Nat Unit :=
  let count := bs.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (m.getD s 0 + 1)) m) (∅ : Std.TreeMap Nat Nat)
  count.foldl (fun s b n => if n ≥ 2 then s.insert b () else s) ∅

structure Shape where
  live : Array Vars
  joins : Std.TreeMap Nat Unit

def shape (bs : Array Block) : Shape := ⟨liveIn bs (bs.size + 2) (Array.replicate bs.size ∅), joins bs⟩

def shapes (home : Std.TreeMap Nat Home) : Std.TreeMap Nat Shape := home.map fun _ h => shape h.body

def Shape.at (s : Shape) (bs : Array Block) (blk pos : Nat) : Vars :=
  match bs[blk]? with
  | some b => let l := liveFrom s.live b pos; if pos = 0 then without l (b.params.map (·.1)) |> Vars.of (b.params.map (·.1)) else l
  | none => ∅

structure Mix where
  seen : Std.TreeMap Nat (List (Tm × Tm × Tm)) := ∅
  first : Std.TreeMap Nat Tm := ∅
  nodes : Array Tm := #[]
  passed : List Nat := []
  truth : List (Nat × Bool) := []

def look (tab : Tab) (t : Tm) : Tm := match t with | .name i => (tab.nodes[i]?).getD t | _ => t

def Mix.add (m : Mix) (key : Nat) (a b : Tm) (t : Tm) : Mix × Tm :=
  ({ m with
      nodes := m.nodes.push t
      seen := m.seen.insert key ((a, b, .name m.nodes.size) :: m.seen.getD key [])
      first := match a with | .name i => if m.first.contains i then m.first else m.first.insert i b | _ => m.first },
    .name m.nodes.size)

mutual
def Mix.go (S T : Tab) : Nat → Mix → Tm → Tm → Mix × Tm
  | n, m, a, b =>
    if a.atom && a.same b && (match a with | .name _ => false | _ => true) then (m, a) else
    let key := mixKey a.key b.key
    match (m.seen.getD key []).find? fun p => p.1.same a && p.2.1.same b with
    | some p => (m, p.2.2)
    | none => match n with
      | 0 => m.add key a b (.name m.nodes.size)
      | n + 1 => match look S a, look T b with
        | .app op ty tys as, .app op' ty' tys' bs =>
          if op = op' && ty = ty' && tys = tys' && as.length = bs.length then
            let r := Mix.gos S T n m (as.zip bs); r.1.add key a b (.app op ty tys r.2)
          else m.add key a b (.name m.nodes.size)
        | .elem p i s, .elem q j s' =>
          if s = s' then
            let r := Mix.go S T n m p q; let u := Mix.go S T n r.1 i j; u.1.add key a b (.elem r.2 u.2 s)
          else m.add key a b (.name m.nodes.size)
        | .off p k, .off q k' =>
          if k = k' then let r := Mix.go S T n m p q; r.1.add key a b (.off r.2 k) else m.add key a b (.name m.nodes.size)
        | _, _ => m.add key a b (.name m.nodes.size)
def Mix.gos (S T : Tab) : Nat → Mix → List (Tm × Tm) → Mix × List Tm
  | _, m, [] => (m, [])
  | n, m, (a, b) :: l => let r := Mix.go S T n m a b; let q := Mix.gos S T n r.1 l; (q.1, r.2 :: q.2)
end

def known (m : Mix) (t : Tm) : Bool := match t with | .name i => m.first.contains i | _ => true

def isFree (nodes : Array Tm) (k : Nat) : Bool := match nodes[k]? with | some (.name _) | none => true | _ => false

def Mix.seenFacts (S T : Tab) (m : Mix) : Mix :=
  m.seen.foldl (init := m) fun m _ l => l.foldl (init := m) fun m p => match p with
    | (.name i, .name j, .name k) =>
      let m := if S.passed.contains i && T.passed.contains j && !isFree m.nodes k then { m with passed := k :: m.passed } else m
      match S.truth[i]?, T.truth[j]? with
      | some b, some c => if b = c then { m with truth := (k, b) :: m.truth } else m
      | _, _ => m
    | _ => m

def Mix.facts (S T : Tab) (m : Mix) : Mix :=
  S.passed.foldl (init := m.seenFacts S T) fun m i _ => match S.nodes[i]? with
    | some t => if !m.first.contains i && t.kids.all (known m) then
        match T.look (t.sub fun j => m.first.getD j (.name j)) with
        | some j => if T.passed.contains j then
            let r := Mix.go S T 2 m (.name i) (.name j)
            match r.2 with
            | .name k => if isFree r.1.nodes k then r.1 else { r.1 with passed := k :: r.1.passed }
            | _ => r.1
          else m
        | none => m
      else m
    | none => m

def mixEnv (S T : Tab) (depth : Nat) (m : Mix) (keep : Nat → Bool) (l : List (Nat × Tm)) (env : Std.TreeMap Nat Tm) :
    Mix × List (Nat × Tm) :=
  l.foldr (fun p r => if keep p.1 then match env[p.1]? with
      | some t => let q := Mix.go S T depth r.1 p.2 t; (q.1, (p.1, q.2) :: r.2)
      | none => r
    else r) (m, [])

def liveAt (sh : Std.TreeMap Nat Shape) (h : Half) : Option Vars := (sh[h.fn]?).map fun s => s.at h.body h.blk h.pos

def mixSpot (S T : Tab) (depth : Nat) (sh : Std.TreeMap Nat Shape) (m : Mix) (s : Spot) (h : Half) : Mix × Spot :=
  let live := liveAt sh h
  let r := mixEnv S T depth m (fun v => live.elim true (·.contains v)) s.env h.env
  (r.1, { s with env := r.2 })

def Spot.of (h : Half) : Spot := ⟨h.fn, h.blk, h.pos, h.env.toList, h.pick, h.dest⟩

def raw (x : Cfg) : Place :=
  { nodes := x.tab.nodes, top := Spot.of x.top, low := x.low.map Spot.of, out := Spot.of x.out, slots := x.slots.toList, lays := x.lays }

def join (depth : Nat) (shA shB : Std.TreeMap Nat Shape) (S : Tab) (d : Place) (x : Cfg) : Place :=
  let m : Mix := {}
  let o := mixSpot S x.tab depth shB m d.out x.out
  let t := mixSpot S x.tab depth shA o.1 d.top x.top
  let l := (d.low.zip x.low).foldr (fun p r => let q := mixSpot S x.tab depth shA r.1 p.1 p.2; (q.1, q.2 :: r.2)) (t.1, [])
  let u := mixEnv S x.tab depth l.1 (fun _ => true) d.slots x.slots
  let m := u.1.facts S x.tab
  { nodes := m.nodes, passed := m.passed, truth := m.truth, top := t.2, low := l.2, out := o.2, slots := u.2, lays := d.lays }

def keyOf (x : Cfg) : List Nat :=
  x.out.blk :: x.out.pos :: (x.top :: x.low).flatMap fun h => [h.fn, h.blk, h.pos]

def firstFree (T : Types) (x : Cfg) (b : Block) : Option (List Nat) :=
  (slotLays T b).foldlM (init := []) fun ps l =>
    ((List.range x.lays.length).find? fun i => !x.picks.contains i && !ps.contains i &&
      match x.lays[i]? with | some q => q.size == l.size && q.align == l.align | none => false).map fun i => ps ++ [i]

structure Options where
  expand : Bool := false
  homes : Module → Module → FnId → List FnId := fun _ _ _ => []
  picks : Types → Cfg → Block → Option (List Nat) := firstFree
  keep : Nat := 3
  steps : Nat := 200000
  laps : Nat := 1
  rounds : Nat := 20000

structure Memo where
  index : Std.TreeMap Nat (List (List Nat × Nat)) := ∅
  places : Array (Place × Option Script) := #[]
  todo : List Nat := []
  used : Nat := 0

def listKey (l : List Nat) : Nat := l.foldl mixKey 11

def Memo.find (m : Memo) (k : List Nat) : Option Nat := ((m.index.getD (listKey k) []).find? (·.1 == k)).map (·.2)

structure Setup where
  J : Judge
  homeB : Std.TreeMap Nat Home
  shA : Std.TreeMap Nat Shape
  shB : Std.TreeMap Nat Shape
  opts : Options

def land (s : Setup) (m : Memo) (x : Cfg) : Memo × Nat :=
  let key := keyOf x
  match m.find key with
  | some k => match m.places[k]? with
    | some (d, _) =>
      if d.fits x then (m, k) else
        ({ m with places := m.places.set! k (join s.opts.keep s.shA s.shB d.tab d x, none), todo := k :: m.todo }, k)
    | none => (m, k)
  | none =>
    let k := m.places.size
    let d := join s.opts.keep s.shA s.shB x.tab (raw x) x
    ({ m with
        places := m.places.push (d, none)
        index := m.index.insert (listKey key) ((key, k) :: m.index.getD (listKey key) [])
        todo := k :: m.todo }, k)

def stops (sh : Std.TreeMap Nat Shape) (h : Half) : Bool :=
  h.pos == 0 && match sh[h.fn]? with | some s => s.joins.contains h.blk | none => false

def callOf (h : Half) : Option (Inst × FnId) :=
  match h.code with
  | some (.inl a) => a.op.callee.map (a, ·)
  | _ => none

inductive Next
  | one (wrap : Script → Script) (x : Cfg) (i o : Bool)
  | two (wrap : Script → Script → Script) (x y : Cfg)
  | done (s : Script)
  | land (wrap : Nat → Script) (x : Cfg)
  | past (top : Bool) (wrap : Script → Script) (x : Cfg)
  | stuck

def condOf (s : Setup) (x : Cfg) : Option (Nat × Cfg) :=
  match x.out.code with
  | some (.inl a) => match a.op, a.args with
    | .select, c :: _ =>
      let r := x.out.read s.J.A.tab x.tab c
      match r.2.2 with
      | .name j => if (r.1.truthOf (.name j)).isNone && j < x.tab.size then some (j, x) else none
      | _ => none
    | _, _ => none
  | _ => none

def caseIn (h : Half) (T : Tables) (tab : Tab) : Option (Nat × Int) :=
  match h.code with
  | some (.inr (.switch c cs _)) =>
    match (h.read T tab c).2.2 with
    | .name j =>
      let l := tab.ints.getD j []
      if j < tab.size && !l.any (·.2) then (cs.find? fun c => !l.contains (c.1, false)).map fun c => (j, c.1) else none
    | _ => none
  | _ => none

def opening (s : Setup) (x : Cfg) : Option (List Nat × Cfg) :=
  if s.opts.expand then
    match callOf x.top with
    | some (_, q) => match (s.J.home[q]?).bind (·.body[0]?) with
      | some b => (s.opts.picks s.J.A.tab.types x b).bind fun ps => (oneEnter s.J x ps).map (ps, ·)
      | none => none
    | none => none
  else none

def next (s : Setup) (x : Cfg) (i o : Bool) : Next :=
  if isDead x then .done .dead else
  if ends s.J x then .done .ret else
  let topStop := i && stops s.shA x.top
  let outStop := o && stops s.shB x.out
  if topStop && outStop then .land .cut x else
  let cond := if outStop || topStop then none else condOf s x
  match cond.bind fun _ => oneTop s.J x with
  | some y => .one .top y true o
  | none =>
  match cond.bind fun _ => splitTop s.J x with
  | some [y, z] => .two .forkTop y z
  | _ =>
  match if outStop then none else oneOut s.J x with
  | some y => .one .out y i true
  | none =>
  match if topStop then none else oneTop s.J x with
  | some y => .one .top y true o
  | none =>
  match if topStop then none else twoBoth s.J x with
  | some y => .one .both y true true
  | none =>
  match if topStop then none else twoCall s.J x with
  | some y => .land .call y
  | none =>
  match if topStop then none else oneLeave s.J x with
  | some y => .one .leave y true o
  | none =>
  match if topStop then none else opening s x with
  | some (ps, y) => .one (.enter ps) y true o
  | none =>
  match if topStop then none else oneDrop x with
  | some y => .one .drop y true o
  | none =>
  match if topStop then none else caseIn x.top s.J.A.tab x.tab with
  | some (j, z) => .two (.case j z) { x with tab := x.tab.test j z true } { x with tab := x.tab.test j z false }
  | none =>
  match if outStop then none else caseIn x.out s.J.A.tab x.tab with
  | some (j, z) => .two (.case j z) { x with tab := x.tab.test j z true } { x with tab := x.tab.test j z false }
  | none =>
  match if o && !i then none else condOf s x with
  | some (j, x) => .two (.split j) { x with tab := x.tab.know j true } { x with tab := x.tab.know j false }
  | none =>
  match if topStop then none else splitTop s.J x with
  | some [y, z] => .two .forkTop y z
  | _ =>
  match if outStop then none else splitOut s.J x with
  | some [y, z] => .two .forkOut y z
  | _ =>
  match if topStop then oneTop s.J x else none with
  | some y => .past true .top y
  | none =>
  match if outStop then oneOut s.J x else none with
  | some y => .past false .out y
  | none => .stuck

structure Alone where
  top : List (List Nat) := []
  out : List (List Nat) := []

def standing (h : Half) (low : List Half) : List Nat := h.blk :: h.pos :: h.fn :: low.flatMap fun h => [h.fn, h.blk, h.pos]

def Alone.move (w : Alone) (x y : Cfg) : Alone where
  top := if standing x.out [] == standing y.out [] then w.top else []
  out := if standing x.top x.low == standing y.top y.low then w.out else []

def Op.said (o : Op) : String :=
  ((((reprStr o).replace "Ir.Op." "").replace " (Ir." ".").replace "(Ir." "").toList.filter (fun c => c != '(' && c != ')' && c != '\n')
    |> fun l => (((String.ofList l).replace "Arith." "").replace "Total." "").replace "Ir." ""

def spotAt (f : FnId) (b : Bid) (p : Nat) (c : Option (Inst ⊕ Term)) : String :=
  s!"f{f} b{b}.{p} " ++ match c with
    | some (.inl a) => Op.said a.op
    | some (.inr (.br _)) => "br"
    | some (.inr (.cbr _ _ _)) => "cbr"
    | some (.inr (.switch _ _ _)) => "switch"
    | some (.inr (.ret _)) => "ret"
    | some (.inr .unreachable) => "unreachable"
    | none => "no code"

def spot (h : Half) : String := spotAt h.fn h.blk h.pos h.code

def apart (x : Cfg) (what : String) : Why := .search x.out.blk s!"{what}: input {spot x.top}, output {spot x.out}"

def trail (s : Setup) : Nat → Memo → Alone → Cfg → Bool → Bool → Except Why (Memo × Script)
  | 0, _, _, _, _, _ => .error .limit
  | n + 1, m, w, x, i, o =>
    if m.used ≥ s.opts.steps then .error .limit else
    let m := { m with used := m.used + 1 }
    match next s x i o with
    | .one wrap y i o => (trail s n m (w.move x y) y i o).map fun r => (r.1, wrap r.2)
    | .past top wrap y =>
      let key := if top then standing x.top x.low else standing x.out []
      let laps := if top then w.top else w.out
      if laps.count key > s.opts.laps then .error (apart x s!"a loop of the {if top then "input" else "output"} that the other side does not walk")
      else
        let w := w.move x y
        let w := if top then { w with top := key :: laps } else { w with out := key :: laps }
        (trail s n m w y (i || top) (o || !top)).map fun r => (r.1, wrap r.2)
    | .two wrap y z => do
      let r ← trail s n m w y i o
      let q ← trail s n r.1 w z i o
      return (q.1, wrap r.2 q.2)
    | .done t => .ok (m, t)
    | .land wrap y => let r := land s m y; .ok (r.1, wrap r.2)
    | .stuck => .error (apart x "no step fits")

def settleAll (s : Setup) : Nat → Memo → Except Why Memo
  | 0, _ => .error .limit
  | n + 1, m => match m.todo with
    | [] => .ok m
    | k :: rest => match m.places[k]? with
      | some (d, none) => match d.open_ s.J.home s.homeB with
        | some x => do
          let r ← trail s s.opts.steps { m with todo := rest } {} x false false
          let places := match r.1.places[k]? with
            | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
            | none => r.1.places
          settleAll s n { r.1 with places := places }
        | none => .error (.search 0 "a place has no body")
      | _ => settleAll s n { m with todo := rest }

end Seek

def seek (kit : Kit) (opts : Seek.Options) (A B : Module) (a b : FnId) : Except Why Cert :=
  match A.body? a, B.body? b with
  | some x, some y => match x[0]?, y[0]? with
    | some x0, some y0 =>
      let hs := (opts.homes A B a).filter (A.opens a)
      let homeA := bodiesOf A (a :: hs)
      let homeB := bodiesOf B [b]
      let s : Seek.Setup := ⟨⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, homeA, kit.pairs⟩, homeB, Seek.shapes homeA, Seek.shapes homeB, opts⟩
      let pick := List.range (slotLays A.tab.types x0).length
      match homeA[a]?, homeB[b]? with
      | some hx, some hy =>
        let r := Seek.land s {} (entryCfg A.tab a b hx hy x0 y0 pick)
        (Seek.settleAll s opts.rounds r.1).bind fun m =>
          match m.places.toList.mapM fun p => p.2.map (p.1, ·) with
          | some l => .ok ⟨hs, pick, l.toArray⟩
          | none => .error (.search 0 "a place has no script")
      | _, _ => .error (.search 0 "no body")
    | _, _ => .error (.search 0 "no entry block")
  | _, _ => .error (.search 0 "no body")

def walkStage (name : String) (kit : Kit) (opts : Seek.Options) (hk : kit.pairs = (· == ·) := by rfl) : Stage :=
  Kit.stage name kit (fun A B f => seek kit opts A B f f) hk

end Ir
