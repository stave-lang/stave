import Std.Data.HashMap
import Std.Data.HashSet
import IrKit.Dom
import Ir.Shaped
import IrElide.Verify
set_option autoImplicit false

namespace Ir.Elide.Seek

open Checked

abbrev Spot := Nat × Nat × Nat
def spot (n : Node) : Spot := (n.k, n.a, n.b)

structure Fact where
  frm : Node
  to : Node
  w : W128
  z : Int
  kind : Nat
  src : Nat
  arg : Nat

def Fact.edge (f : Fact) : WEdge :=
  ⟨f.frm.k, f.frm.a, f.frm.b, f.to.k, f.to.a, f.to.b, f.w, f.kind, f.src, f.arg, 1⟩

def facts (kind src : Nat) (r : E (List Triple)) : List Fact :=
  match r with
  | .ok ts => ts.map fun t => ⟨t.1, t.2.1, t.2.2, t.2.2.toInt, kind, src, 0⟩
  | .error _ => []

def kindOf : Checked.Op → Option Nat
  | .checkBounds => some SRC_CHECK
  | .add | .sub => some SRC_ARITH
  | .sliceLen => some SRC_SLICE_LEN
  | .sliceMake => some SRC_SLICE_MAKE
  | .subSat => some SRC_SUB_SAT
  | .and | .rem | .shr => some SRC_BITS
  | .cast | .castWrap | .castSat => some SRC_CAST
  | _ => none

def readOf (n : Nat) (I : Checked.Inst) : Option Nat :=
  match I.op, I.args with
  | .call, .func m :: _ => if n < m then some m else none
  | _, _ => none

def fromCall (S : List Vow) (cx : Cx) (reads : List (Nat × Nat)) (b q : Nat) (I : Checked.Inst) : List Fact :=
  let at_ := fun kind arg => (facts kind q (vowEdge S cx ⟨0, 0, 0, 0, 0, 0, W128.zero, kind, q, arg, 1⟩ b END)).map fun f => { f with arg }
  match I.op, I.args with
  | .call, .func (j + 1) :: _ => match S[j]? with
    | some s => s.ks.flatMap (at_ SRC_ASSERT) ++ (List.range s.rows.length).flatMap (at_ SRC_ENSURES)
    | none => match reads.find? fun r => r.1 == j + 1 && r.2 != q && cx.before r.2 b q with
      | some r => at_ SRC_FIELD_LOAD r.2
      | none => []
  | _, _ => []

def fromInst (S : List Vow) (cx : Cx) (reads : List (Nat × Nat)) (b q : Nat) (I : Checked.Inst) : List Fact :=
  match kindOf I.op with
  | none => fromCall S cx reads b q I
  | some k => facts k q (cx.stated (witness [] []) ⟨0, 0, 0, 0, 0, 0, W128.zero, k, q, 0, 1⟩ b END)

def fromBlock (S : List Vow) (cx : Cx) (reads : List (Nat × Nat)) (b : Nat) (q : Nat) (B : Checked.Block) : List (Nat × List Fact) :=
  let l := B.insts.zipIdx.filterMap fun p => match fromInst S cx reads b (q + p.2) p.1 with
    | [] => none
    | fs => some (p.2, fs)
  match facts SRC_BRANCH b (cx.stBranch b b) with
  | [] => l
  | fs => (0, fs) :: l

abbrev Graph := Std.HashMap Spot (List Fact)

def Graph.put (G : Graph) (f : Fact) : Graph := G.insert (spot f.frm) (f :: G.getD (spot f.frm) [])

def rangeOf (cx : Cx) (v : Nat) : List Fact := facts SRC_RANGE v (
  let t := cx.intTyOf v
  if t.1 then .ok [(NZERO, nodeVal v, W128.negRaw (W128.intRange t.2.1 t.2.2).1), (nodeVal v, NZERO, (W128.intRange t.2.1 t.2.2).2)]
  else .error 0)

def withRanges (cx : Cx) (G : Graph) (vs : Std.HashSet Nat) : Graph :=
  vs.fold (fun G v => (rangeOf cx v).foldl Graph.put G) G

def valsOf (fs : List Fact) (s : Std.HashSet Nat) : Std.HashSet Nat :=
  fs.foldl (fun s f => (if f.to.k == ND_VAL then (if f.frm.k == ND_VAL then s.insert f.frm.a else s).insert f.to.a
    else if f.frm.k == ND_VAL then s.insert f.frm.a else s)) s

def chain (dom : Nat → Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, b => if b == 0 then [0] else b :: chain dom n (dom b)

abbrev Best := Std.HashMap Spot (Int × List Fact)

def relax (G : Graph) (st : Best × List Node) (n : Node) : Best × List Node :=
  match st.1[spot n]? with
  | none => st
  | some (d, p) => (G.getD (spot n) []).foldl (fun st f =>
      let e := d + f.z
      match st.1[spot f.to]? with
      | some (o, _) => if e < o then (st.1.insert (spot f.to) (e, f :: p), f.to :: st.2) else st
      | none => (st.1.insert (spot f.to) (e, f :: p), f.to :: st.2)) st

def walk (G : Graph) (goal : Node) (w : Int) : Nat → Best → List Node → Option (List Fact)
  | 0, _, _ => none
  | n + 1, D, front =>
    match D[spot goal]? with
    | some (d, p) => if d ≤ w then some p.reverse else go n D front
    | none => go n D front
where
  go (n : Nat) (D : Best) (front : List Node) : Option (List Fact) :=
    let r := front.foldl (relax G) (D, [])
    if r.2.isEmpty then none else walk G goal w n r.1 r.2

def path (G : Graph) (g : Goal) : Option (List WEdge) :=
  (walk G g.b g.w.toInt 32 (({} : Best).insert (spot g.a) (0, [])) [g.a]).map (·.map Fact.edge)

def gather (dom : Nat → Nat) (per : Array (List (Nat × List Fact))) (b k : Nat) : List Fact :=
  (chain dom per.size b).flatMap fun d =>
    (per.getD d []).flatMap fun p => if d != b || p.1 < k || (p.1 == 0 && k == 0 && p.2.any (·.kind == SRC_BRANCH)) then p.2 else []

def prove (cx : Cx) (dom : Nat → Nat) (per : Array (List (Nat × List Fact))) (more : List Fact) (b k : Nat) (g : Goal) : Option (List WEdge) :=
  if g.a == g.b && 0 ≤ g.w.toInt then some []
  else
    let fs := more ++ gather dom per b k
    let vs := valsOf (⟨g.a, g.b, W128.zero, 0, 0, 0, 0⟩ :: fs) {}
    path (withRanges cx (fs.foldl Graph.put {}) vs) g

def reason (cx : Cx) (dom : Nat → Nat) (per : Array (List (Nat × List Fact))) (more : List Fact) (q b k : Nat) : Option (List WEdge) :=
  match cx.readCheck q with
  | .ok (_, _, goals, _) => prove cx dom per more b k goals.g0
  | .error _ => none

def testOf (cx : Cx) (dom : Nat → Nat) (per : Array (List (Nat × List Fact))) (more : List Fact) (b : Nat) : Option Test :=
  match (blockAt cx.bs b).term with
  | .cbr c _ _ _ _ => match goalsOf cx c with
    | .ok gs => match prove cx dom per more b END gs.g0, if gs.n == 2 then prove cx dom per more b END gs.g1 else some [] with
      | some p, some q => some ⟨b, p, q⟩
      | _, _ => none
    | .error _ => none
  | _ => none

def ints (os : List Opnd) (s : Std.HashSet Int × List Int) : Std.HashSet Int × List Int :=
  os.foldl (fun s o => match o with
    | .int z _ => if s.1.contains z then s else (s.1.insert z, z :: s.2)
    | _ => s) s

def targets : Term → List Target
  | .br t => [t]
  | .cbr _ t f => [t, f]
  | .switch _ cs d => cs.map (·.2) ++ [d]
  | _ => []

def constants (bs : Array Block) : List Int :=
  (bs.foldl (fun s b => (targets b.term).foldl (fun s t => ints t.args s)
    (b.insts.foldl (fun s i => match i.op with
      | .arith _ | .total _ | .cast _ | .checkBounds | .sliceMake | .call _ => ints i.args s
      | _ => s) s)) ({}, [])).2

def classes (T : Types) (bs : Array Block) : Array Nat :=
  let ds := bs.toList.flatMap Block.defs
  let n := ds.foldl (fun n d => max n (d.1 + 1)) 0
  ds.foldl (fun a d => a.setIfInBounds d.1 (cls T d.2)) (Array.replicate n 10)

def sites (n : Nat) (bs : List Checked.Block) : Array (Option Checked.Site) :=
  bs.zipIdx.foldl (fun a p =>
    p.1.insts.zipIdx.foldl (fun a q => match q.1.res with | some v => a.setIfInBounds v (some (.inst p.2 q.2)) | none => a)
      (p.1.params.zipIdx.foldl (fun a q => a.setIfInBounds q.1 (some (.param p.2 q.2))) a)) (Array.replicate n none)

def swapOf (A B : Module) (a b : Inst) : Option FnId :=
  match b.op with
  | .call u => if swapped A B (some u) a b then some u else none
  | _ => none

def lost (A B : Module) (bs cs : List Inst) (k : Nat := 0) : List Nat × List (Nat × FnId) :=
  match bs, cs with
  | [], _ => ([], [])
  | b :: bs, [] => if b.op == .checkBounds then let r := lost A B bs [] (k + 1); (k :: r.1, r.2) else ([], [])
  | b :: bs, c :: cs => if b == c then lost A B bs cs (k + 1)
    else match swapOf A B b c with
    | some u => let r := lost A B bs cs (k + 1); (r.1, (k, u) :: r.2)
    | none => if b.op == .checkBounds then let r := lost A B bs (c :: cs) (k + 1); (k :: r.1, r.2) else ([], [])

def differ (A B : Module) (bs cs : List Inst) (k : Nat := 0) : Option Nat :=
  match bs, cs with
  | [], [] => none
  | [], _ :: _ => some k
  | b :: bs, [] => if b.op == .checkBounds then differ A B bs [] (k + 1) else some k
  | b :: bs, c :: cs => if b == c || (swapOf A B b c).isSome then differ A B bs cs (k + 1)
    else if b.op == .checkBounds then differ A B bs (c :: cs) (k + 1) else some k

def emptied (x y : Array Block) (f g : Bid) : Bool :=
  match x[f]?, y[g]? with
  | some p, some q => p.term == .unreachable && q.term == .unreachable && !p.insts.isEmpty && q.insts.isEmpty
  | _, _ => false

def follow (x y : Array Block) (b : Bid) : Term → Term → List (Bid × Bid) × List Bid
  | .br t, .br u => ([(t.blk, u.blk)], [])
  | .cbr v t _, .br u => ([(t.blk, u.blk)], if plainly v then [] else [b])
  | .cbr _ t f, .cbr _ u g => if emptied x y f.blk g.blk then ([(t.blk, u.blk)], [b]) else ([(t.blk, u.blk), (f.blk, g.blk)], [])
  | .switch _ cs d, .switch _ ds e => ((d.blk, e.blk) :: (cs.zip ds).map fun p => (p.1.2.blk, p.2.2.blk), [])
  | _, _ => ([], [])

def lead (x y : Array Block) : Nat → List (Bid × Bid) → Array Bid × List Bid → Array Bid × List Bid
  | 0, _, st => st
  | n + 1, front, st =>
    let r := front.foldl (fun (st : (Array Bid × List Bid) × List (Bid × Bid)) p =>
      match st.1.1[p.1]?, x[p.1]?, y[p.2]? with
      | some old, some b, some c => if old != y.size then st else
        let w := follow x y p.1 b.term c.term
        ((st.1.1.set! p.1 p.2, w.2 ++ st.1.2), w.1 ++ st.2)
      | _, _, _ => st) (st, [])
    if r.2.isEmpty then r.1 else lead x y n r.2 r.1

def pairing (x y : Array Block) : Array Bid × List Bid :=
  if x.size == y.size && (List.range x.size).all fun b => match x[b]?, y[b]? with
      | some p, some q => p.term == q.term && match p.term with | .cbr _ _ f => !emptied x y f.blk f.blk | _ => true
      | _, _ => false then (#[], [])
  else lead x y (x.size + 1) [(0, 0)] (Array.replicate x.size y.size, [])

def shape (A B : Module) (c : Cert) (x y : Array Block) : Option Why :=
  (List.range x.size).findSome? fun b => match x[b]?, y[c.at b]? with
    | some p, some q =>
      if p.params != q.params then some (.differs b 0 "block parameters")
      else match differ A B p.insts.toList q.insts.toList with
        | some k => some (.differs b k "an instruction that is no check")
        | none => if c.ends x.size y.size b p.term q.term then none else some (.differs b p.insts.size "the end of the block")
    | _, _ => none

def called (x : Array Block) : List FnId :=
  (x.foldl (fun s b => b.insts.foldl (fun s i => match i.op with
    | .call q => if s.contains q then s else q :: s
    | _ => s) s) []).reverse

def vowsOf (A : Module) (x : Array Block) (rows : FnId → List SumRow) : List Vow :=
  (called x).filterMap fun q =>
    let ks := match A.block? q 0 with
      | none => []
      | some b => (List.range b.params.length).filter fun k => ((b.params[k]?).any fun p => A.tab.types.key p.2 == .bool) && sure A q k
    if ks.isEmpty && (rows q).isEmpty then none else some { fn := q, ks, rows := rows q }

def owned (cx : Cx) (R : List SumRow) : List Fact :=
  (List.range R.length).flatMap fun k => facts SRC_REQUIRES k (cx.stRequires (witness R []) k)

def claimsOf (B : Module) (q : FnId) : List Claim := ((B.fn? q).map (·.claims)).getD []

abbrev Told := FnId × SumRow

def rowsFor (B : Module) (bad : List Told) (q : FnId) : List SumRow :=
  (((claimsOf B q).map rowOf).filter fun r => !bad.contains (q, r)).eraseDups

structure Laid where
  sight : Sight
  bs : List Checked.Block
  cx : Cx
  per : Array (List (Nat × List Fact))

def prepare (A : Module) (x : Array Block) (vows : List Vow := []) (places : List Place := []) (fields : List (Vid × Nat) := []) :
    Except Why (Sight × List Checked.Block) :=
  let D := Dom.find x
  let vt := classes A.tab.types x
  let roots := ((x[0]?).map fun b => b.params.map (·.1)).getD []
  let c : Sight := { vt, cs := constants x, hints := ⟨D.up, D.deep.map (· != 0), #[]⟩, roots, vows, places, fields }
  match (tabOf A c).body x with
  | none => .error (.unsupported "an argument or constant the checked fragment does not have")
  | some bs => .ok ({ c with hints := { c.hints with site := sites vt.size bs } }, bs)

def lay (A : Module) (x : Array Block) (vows : List Vow := []) (places : List Place := []) (fields : List (Vid × Nat) := []) : Except Why Laid :=
  match prepare A x vows places fields with
  | .error w => .error w
  | .ok (c, bs) => match Checked.Fast.context ((tabOf A c).mod bs) 0 c.hints with
    | none => .error (.unsupported "a body that is not well formed")
    | some cx =>
      let cx : Cx := { cx with assume := true }
      let lo := Checked.Fast.starts bs
      let reads := bs.zipIdx.flatMap fun p => if !cx.reach p.2 then [] else p.1.insts.zipIdx.filterMap fun i =>
        (readOf vows.length i.1).map (·, lo.getD p.2 0 + i.2)
      let per := (bs.zipIdx.map fun p => if cx.reach p.2 then fromBlock vows cx reads p.2 (lo.getD p.2 0) p.1 else []).toArray
      .ok ⟨c, bs, cx, per⟩

def Laid.prove (l : Laid) (more : List Fact) (b k : Nat) (g : Goal) : Option (List WEdge) :=
  Seek.prove l.cx l.sight.hints.par l.per more b k g

def Laid.used (l : Laid) (es : List WEdge) : List Told :=
  es.filterMap fun e => if e.sk != SRC_ENSURES then none else match l.cx.directCall e.sa with
    | some (j + 1, _, _) => (l.sight.vows[j]?).bind fun s => (s.rows[e.sb]?).map (s.fn, ·)
    | _ => none

def only (us : List Told) (q : FnId) : List SumRow := ((us.filter fun u => u.1 == q).map (·.2)).eraseDups

def getter (A : Module) (q : FnId) : Option Oath :=
  match A.body? q with
  | some #[b] => match b.insts.toList, b.term with
    | [a, l], .ret (some (.val r)) => match a.op, a.args, a.res, l.op, l.args, l.res, l.ty with
      | .addrField k, [.val p], some u, .load, [.val w], some v, some t =>
        if u != w || v != r then none else
        (b.params.findIdx? (·.1 == p)).bind fun i =>
          let g : Place := ⟨i, A.tab.types.offset ((a.tys.getD 0 none).getD 0) 0 k, t⟩
          match prepare A #[b] [] [g] [(u, 0)] with
          | .ok (c, _) =>
            let o : Oath := { fn := q, sight := c, gets := some g, from_ := [(0, 1)] }
            if sworn A [] o then some o else none
          | .error _ => none
      | _, _, _, _, _, _, _ => none
    | _, _ => none
  | _ => none

structure Reads where
  places : List Place := []
  fields : List (Vid × Nat) := []
  oaths : List Oath := []

def Reads.vows (r : Reads) : List Vow := r.oaths.map fun o => { fn := o.fn, gets := o.gets }

def readsOf (A : Module) (f : FnId) (x : Array Block) : Reads :=
  let roots := ((x[0]?).map fun b => b.params.map (·.1)).getD []
  let is := x.toList.flatMap (·.insts.toList)
  let fs : List (Vid × Place) := is.filterMap fun i => match i.res, i.op, i.args with
    | some a, .addrField k, [.val p] => (roots.findIdx? (· == p)).bind fun j =>
      let g : Place := ⟨j, A.tab.types.offset ((i.tys.getD 0 none).getD 0) 0 k, A.tab.types.pointee (i.ty.getD 0)⟩
      if shares A f g then some (a, g) else none
    | _, _, _ => none
  let os := (called x).filterMap (getter A)
  let cs : List Place := is.filterMap fun i => match i.op with
    | .call q => (os.find? (·.fn == q)).bind fun o => o.gets.bind fun g => match i.args[g.arg]? with
      | some (.val p) => (roots.findIdx? (· == p)).bind fun j => let g := { g with arg := j }; if shares A f g then some g else none
      | _ => none
    | _ => none
  let places := (fs.map (·.2) ++ cs).eraseDups
  ⟨places, fs.filterMap fun a => (places.findIdx? (· == a.2)).map (a.1, ·), if cs.isEmpty then [] else os⟩

def layWith (A : Module) (f : FnId) (x : Array Block) (fields : Bool) (rows : FnId → List SumRow) : Except Why (Laid × List Oath) :=
  let r := if fields then readsOf A f x else {}
  match lay A x (vowsOf A x rows ++ r.vows) r.places r.fields with
  | .ok l => .ok (l, r.oaths)
  | .error w => .error w

def swearIn (A : Module) (l : Laid) (x : Array Block) (r : SumRow) : Option (List (Bid × Nat × List WEdge)) :=
  (x.toList.zipIdx.filterMap fun p => match p.1.term with | .ret v => some (p.2, v) | _ => none).mapM fun p =>
    ((rowGoal A.tab.types l.cx (l.sight.roots.map .val) p.2 r).bind (l.prove [] p.1 END)).map (p.1, 0, ·)

def swear (A B : Module) (fields : Bool) (bad : List Told) (t : Told) : Option (Oath × List Oath × List Told) :=
  match A.body? t.1 with
  | none => none
  | some x => match layWith A t.1 x fields (rowsFor B bad) with
    | .error _ => none
    | .ok (l, _) => (swearIn A l x t.2).bind fun ws =>
      let used := l.used (ws.flatMap (·.2.2))
      match layWith A t.1 x fields (only used) with
      | .error _ => none
      | .ok (l, os) => (swearIn A l x t.2).map fun ws =>
        ({ fn := t.1, sight := l.sight, rows := [t.2], whys := ws }, os, used)

def keyOf (o : Oath) : FnId × List SumRow × Option Place := (o.fn, o.rows, o.gets)

def merge (os ps : List Oath) : List Oath := ps.foldl (fun os p => if os.any fun o => keyOf o == keyOf p then os else p :: os) os

def swearAll (A B : Module) (fields : Bool) (bad : List Told) : Nat → List Told → List Oath → Except (Option Told) (List Oath)
  | _, [], os => .ok os
  | 0, _ :: _, _ => .error none
  | n + 1, t :: ts, os =>
    if os.any fun o => o.fn == t.1 && o.rows == [t.2] then swearAll A B fields bad n ts os
    else match swear A B fields bad t with
      | none => .error (some t)
      | some (o, ps, us) => swearAll A B fields bad n (us ++ ts) (o :: merge os ps)

end Seek

open Seek

def reasons (A B : Module) (R : List Checked.SumRow) (x y : Array Block) (ren : Array Bid) (ts : List Bid) (l : Laid) : Except Why Cert :=
  let c : Cert := { l.sight with gaps := [], ren }
  let more := owned l.cx R
  let lo := Checked.Fast.starts l.bs
  let gone := (List.range x.size).flatMap fun b => match x[b]?, y[c.at b]? with
    | some p, some q => [(b, lost A B p.insts.toList q.insts.toList)]
    | _, _ => []
  match (gone.flatMap fun g => g.2.1.map (g.1, ·)).mapM (m := Except Why) fun g =>
    match reason l.cx c.hints.par l.per more (lo.getD g.1 0 + g.2) g.1 g.2 with
    | some es => .ok ⟨g.1, g.2, es⟩
    | none => .error (.noReason g.1 g.2) with
  | .error w => .error w
  | .ok gs => match ts.mapM (m := Except Why) fun b =>
      match testOf l.cx c.hints.par l.per more b with
      | some t => .ok t
      | none => .error (.noReason b (((x[b]?).map (·.insts.size)).getD 0)) with
    | .error w => .error w
    | .ok ts => match (gone.flatMap fun g => g.2.2.map (g.1, ·)).mapM (m := Except Why) fun g =>
        let args := (((x[g.1]?).bind (·.insts[g.2.1]?)).map (·.args)).getD []
        match (rowsOf B g.2.2).mapM fun r => (goalAt A.tab.types l.cx args r).bind (l.prove more g.1 g.2.1) with
        | some why => .ok (⟨g.1, g.2.1, g.2.2, why⟩ : Swap)
        | none => .error (.noReason g.1 g.2.1) with
      | .error w => .error w
      | .ok ss => .ok { c with gaps := gs, tests := ts, swaps := ss }

def Cert.edges (c : Cert) : List Checked.WEdge :=
  c.gaps.flatMap (·.why) ++ c.tests.flatMap (fun t => t.why ++ t.more) ++ c.swaps.flatMap fun s => s.why.flatten

def promised (A B : Module) (f : FnId) (R : List Checked.SumRow) (x y : Array Block) (ren : Array Bid) (ts : List Bid) (fields : Bool) :
    Nat → List Told → Except Why Cert
  | 0, _ => .error (.search 0 "too many conditions that called functions promise")
  | n + 1, bad => match layWith A f x fields (rowsFor B bad) with
    | .error w => .error w
    | .ok (l, _) => match reasons A B R x y ren ts l with
      | .error w => .error w
      | .ok c =>
        let used := l.used c.edges
        match layWith A f x fields (only used) with
        | .error w => .error w
        | .ok (l, os) => match reasons A B R x y ren ts l with
          | .error w => .error w
          | .ok c => match swearAll A B fields bad 256 used os with
            | .ok os => .ok { c with oaths := os }
            | .error (some t) => promised A B f R x y ren ts fields n (t :: bad)
            | .error none => .error (.search 0 "too many conditions that called functions promise")

def sitesOf (A : Module) (R : List Checked.SumRow) (u : FnId) (x : Array Block) (l : Laid) : Option (List Swap) :=
  (x.toList.zipIdx.flatMap fun p => (p.1.insts.toList.zipIdx.filter (·.1.op == .call u)).map fun q => (p.2, q.2, q.1.args)).mapM fun s =>
    (R.mapM fun r => (goalAt A.tab.types l.cx s.2.2 r).bind (l.prove [] s.1 s.2.1)).map (⟨s.1, s.2.1, u, ·⟩)

def guardOf (A B : Module) (R : List Checked.SumRow) (u f : FnId) (x : Array Block) : Nat → List Told → Option Guard
  | 0, _ => none
  | n + 1, bad => match layWith A f x true (rowsFor B bad) with
    | .error _ => none
    | .ok (l, _) => (sitesOf A R u x l).bind fun ss =>
      let used := l.used (ss.flatMap (·.why.flatten))
      match layWith A f x true (only used) with
      | .error _ => none
      | .ok (l, os) => (sitesOf A R u x l).bind fun ss => match swearAll A B true bad 256 used os with
        | .ok os => some { l.sight with fn := f, oaths := os, sites := ss }
        | .error (some t) => guardOf A B R u f x n (t :: bad)
        | .error none => none

def guardsOf (A B : Module) (u : FnId) : Option (List Guard) :=
  let R := rowsOf B u
  if !shut A u then none else
  ((List.range A.fns.size).filterMap fun f => match A.body? f with
    | some x => if names u x then some (f, x) else none
    | none => none).mapM fun p => guardOf A B R u p.1 p.2 64 []

def find (loose : Bool) (A B : Module) (f u : FnId) (wide : Bool) : Except Why Cert :=
  match A.body? f, B.body? u with
  | some x, some y =>
    if A.sig f != B.sig u || (f == u && A.head? f != B.head? u) then .error (.differs 0 0 "the head")
    else
    let (ren, ts) := pairing x y
    let c : Cert := { vt := #[], cs := [], hints := ⟨#[], #[], #[]⟩, gaps := [], tests := ts.map (⟨·, [], []⟩), ren }
    match shape A B c x y with
    | some w => .error w
    | none =>
      let R := if (A.fn? u).isSome && !loose then [] else rowsOf B u
      let from_ (vows : List Vow) : Except Why Cert := match lay A x vows with
        | .error w => .error w
        | .ok l => reasons A B R x y ren ts l
      match from_ [] with
      | .error (.noReason _ _) => match from_ (vowsOf A x fun _ => []) with
        | .error (.noReason b k) => match promised A B f R x y ren ts false 64 [] with
          | .ok c => .ok c
          | .error _ => if !wide then .error (.noReason b k) else match promised A B f R x y ren ts true 64 [] with
            | .ok c => .ok c
            | .error _ => .error (.noReason b k)
        | r => r
      | r => r
  | none, _ => .error (.unsupported "a function the first text lacks")
  | _, none => .error (.differs 0 0 "a body that is gone")

def judged (A B : Module) (u : FnId) (wide : Bool) : Except Why Unit :=
  match partner A B u with
  | none => .error (.unsupported "a function the first text lacks")
  | some f => match find false A B f u wide with
    | .error w => .error w
    | .ok c => if verify false A B f u c && (wide || c.bare) then .ok () else .error (.search 0 "the certificate that was found does not pass")

def loosely (A B : Module) (u : FnId) : Bool := match find true A B u u true with
  | .error _ => false
  | .ok c => verify true A B u u c && match guardsOf A B u with
    | none => false
    | some gs => tight A B u gs

def named (A B : Module) (u : FnId) (w : Why) : Why :=
  match w with
  | .noReason _ _ => if (judged A B u true).toBool then .unsupported "a field behind a shared reference that has to stay the same"
    else if loosely A B u then .unsupported "a function without its contract test that is entered under its own number"
    else w
  | _ => w

def check : Check := fun A B u => match judged A B u false with
  | .ok _ => .ok ()
  | .error w => .error (named A B u w)

def okay (A B : Module) (u : FnId) : Bool := (judged A B u false).toBool || (judged A B u true).toBool

def lax (A B : Module) (u : FnId) : Bool := (A.fn? u).isSome && decide (A.body? u ≠ B.body? u) && !okay A B u

def wider : Check := fun A B u => match judged A B u false with
  | .ok _ => .ok ()
  | .error w => if (judged A B u true).toBool || (A.fn? u).isSome && loosely A B u then .ok () else .error w

end Ir.Elide
