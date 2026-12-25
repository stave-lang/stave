import Ir.Report
import IrElide.Abs
import Checked.Fast
import IrElide.Sure
import IrElide.Rows
import IrElide.Watch
set_option autoImplicit false

namespace Ir.Elide

open Checked (WEdge FnWitness Cx)

structure Gap where
  blk : Bid
  pos : Nat
  why : List WEdge
deriving Repr

structure Test where
  blk : Bid
  why : List WEdge
  more : List WEdge
deriving Repr

structure Swap where
  blk : Bid
  pos : Nat
  to : FnId
  why : List (List WEdge)
deriving Repr

structure Oath where
  fn : FnId
  sight : Sight
  rows : List Checked.SumRow := []
  gets : Option Place := none
  whys : List (Bid × Nat × List WEdge) := []
  from_ : List (Bid × Nat) := []
deriving Repr

structure Cert extends Sight where
  gaps : List Gap
  oaths : List Oath := []
  tests : List Test := []
  ren : Array Bid := #[]
  swaps : List Swap := []
deriving Repr

def tabOf (A : Module) (c : Sight) : Tab := ⟨c, A.tab⟩

def witness (R : List Checked.SumRow) (es : List WEdge) : FnWitness := ⟨0, [], [], [], es, R, [], [], [], [], [], [], []⟩

def swapped (A B : Module) (to : Option FnId) (a b : Inst) : Bool :=
  match to, a.op with
  | some u, .call f => decide (origin A B u = some f) && (A.fn? u).isNone && decide (b = { a with op := .call u })
  | _, _ => false

def agree (A B : Module) (gone : Nat → Bool) (to : Nat → Option FnId) : Nat → Nat → List Inst → List Inst → Bool
  | _, _, [], [] => true
  | k, q, a :: as, bs =>
    if gone k then a.op == .checkBounds && a.res.isNone && agree A B gone to (k + 1) q as bs
    else match bs with
      | b :: bs => (a == b || swapped A B (to k) a b) && (a.op != .slot || k == q) && agree A B gone to (k + 1) (q + 1) as bs
      | [] => false
  | _, _, [], _ :: _ => false

def Cert.gone (c : Cert) (b k : Nat) : Bool := c.gaps.any fun g => g.blk == b && g.pos == k

def Cert.to (c : Cert) (b k : Nat) : Option FnId := (c.swaps.find? fun s => s.blk == b && s.pos == k).map (·.to)

def Cert.at (c : Cert) (b : Bid) : Bid := (c.ren[b]?).getD b

def Cert.tested (c : Cert) (b : Bid) : Bool := c.tests.any fun t => t.blk == b

def Cert.goes (c : Cert) (n m : Nat) (t u : Target) : Bool := u.blk == c.at t.blk && decide (t.args = u.args) && decide (t.blk < n) && decide (u.blk < m)

def plainly : Opnd → Bool
  | .int 1 _ => true
  | _ => false

def Cert.ends (c : Cert) (n m : Nat) (b : Bid) : Term → Term → Bool
  | .br t, .br u => c.goes n m t u
  | .cbr v t _, .br u => (plainly v || c.tested b) && c.goes n m t u
  | .cbr c0 t f, .cbr c1 u g => decide (c0 = c1) && c.goes n m t u && (c.tested b || c.goes n m f g)
  | .switch c0 cs d, .switch c1 ds e => decide (c0 = c1) && decide (cs.map (·.1) = ds.map (·.1)) &&
      (cs.zip ds).all (fun p => c.goes n m p.1.2 p.2.2) && c.goes n m d e
  | .ret a, .ret b => decide (a = b)
  | .unreachable, .unreachable => true
  | _, _ => false

def judgeTest (R : List Checked.SumRow) (S : List Vow) (cx : Cx) (t : Test) : Bool :=
  always cx (proverOf S cx (witness R (t.why ++ t.more))) t.blk t.why.length t.more.length

def judgeSwap (T : Types) (want R : List Checked.SumRow) (S : List Vow) (cx : Cx) (args : List Opnd) (s : Swap) : Bool :=
  (List.range want.length).all fun k => match (want[k]?).bind (goalAt T cx args) with
    | some g => let es := s.why.getD k []
      fine (proverOf S cx (witness R es) g 0 es.length s.blk (Checked.ilo cx.bs s.blk + s.pos))
    | none => false

def judge (R : List Checked.SumRow) (S : List Vow) (cx : Cx) (g : Gap) : Bool :=
  match Calls.checkWith cx (proverOf S cx (witness R g.why)) ⟨Checked.ilo cx.bs g.blk + g.pos, 0, 0, g.why.length, 0, 0⟩ none with
  | .ok _ => true
  | .error _ => false

def sameBlock (A B : Module) (c : Cert) (n m : Nat) (b : Nat) (x y : Block) : Bool :=
  decide (x.params = y.params) && c.ends n m b x.term y.term && agree A B (c.gone b) (c.to b) 0 0 x.insts.toList y.insts.toList

def fieldAt (T : Types) (roots : List Vid) (g : Place) (i : Inst) : Bool :=
  match i.op, i.args with
  | .addrField k, [.val p] => roots[g.arg]? == some p && T.offset ((i.tys.getD 0 none).getD 0) 0 k == g.off
  | _, _ => false

def rooted (A : Module) (f : FnId) (c : Sight) (x : Array Block) : Bool :=
  decide (some c.roots = (x[0]?).map fun b => b.params.map (·.1)) && c.places.all (shares A f) &&
    c.fields.all fun a => !c.roots.contains a.1 && match c.places[a.2]? with
      | some g => x.all fun b => b.params.all (fun p => p.1 != a.1) && b.insts.all fun i => i.res != some a.1 || fieldAt A.tab.types c.roots g i
      | none => false

def backed (A : Module) (L : List Oath) (s : Vow) : Bool :=
  s.ks.all (sure A s.fn) && (s.rows.all fun r => L.any fun o => o.fn == s.fn && o.rows.contains r) &&
    match s.gets with
    | some g => L.any fun o => o.fn == s.fn && o.gets == some g
    | none => true

def ready (A : Module) (L : List Oath) (f : FnId) (c : Sight) (x : Array Block) : Option Cx :=
  match (tabOf A c).body x with
  | none => none
  | some bs => match Checked.Fast.context ((tabOf A c).mod bs) 0 c.hints with
    | none => none
    | some cx => if (tabOf A c).typesOk x && x.all (fun b => b.insts.all Inst.plain) && rooted A f c x && c.vows.all (backed A L)
      then some { cx with assume := true } else none

def inside (n : Nat) (r : Checked.SumRow) : Bool :=
  let ok := fun k i => k == Checked.TM_ZERO || k == Checked.TM_RESULT || k == Checked.TM_LENRESULT || decide (i < n)
  ok r.ak r.ai && ok r.bk r.bi

def outOf (T : Types) (cx : Cx) (os : List Opnd) (v : Option Opnd) (k i : Nat) : Option Checked.ValOff :=
  if k = Checked.TM_RESULT then sideOf T cx v.toList Checked.TM_PARAM 0
  else if k = Checked.TM_LENRESULT then sideOf T cx v.toList Checked.TM_LENPARAM 0
  else sideOf T cx os k i

def rowGoal (T : Types) (cx : Cx) (os : List Opnd) (v : Option Opnd) (r : Checked.SumRow) : Option Checked.Goal :=
  joined (outOf T cx os v r.ak r.ai) (outOf T cx os v r.bk r.bi) r.w

def Oath.why (o : Oath) (b k : Nat) : List WEdge := ((o.whys.find? fun w => w.1 == b && w.2.1 == k).map (·.2.2)).getD []

def givesRow (A : Module) (cx : Cx) (o : Oath) (b : Bid) (v : Option Opnd) (k : Nat) (r : Checked.SumRow) : Bool :=
  match rowGoal A.tab.types cx (o.sight.roots.map .val) v r with
  | some g => let es := o.why b k
    fine (proverOf o.sight.vows cx (witness [] es) g 0 es.length b Checked.END)
  | none => false

def givesRead (cx : Cx) (o : Oath) (b : Bid) (v : Option Opnd) : Bool :=
  let q := ((o.from_.lookup b)).getD 0
  cx.before q b Checked.END && match cx.directCall q, v with
  | some (n, _, some r), some (.val w) => r == w && n == o.sight.vows.length + 1 && ((cx.M.fns[n]?).map fun f => f.known.contractFailed) == some false
  | _, _ => false

def sworn (A : Module) (L : List Oath) (o : Oath) : Bool :=
  match A.body? o.fn with
  | none => false
  | some x => match ready A L o.fn o.sight x with
    | none => false
    | some cx => o.rows.all (inside o.sight.roots.length) && (o.gets.all fun g => decide (o.sight.places = [g])) && (List.range x.size).all fun b => match x[b]? with
      | some p => match p.term with
        | .ret v => ((List.range o.rows.length).all fun k => match o.rows[k]? with | some r => givesRow A cx o b v k r | none => true) &&
            (o.gets.isNone || givesRead cx o b v)
        | _ => true
      | none => true

def verify (loose : Bool) (A B : Module) (f u : FnId) (c : Cert) : Bool :=
  match A.body? f, B.body? u with
  | some x, some y =>
    let R := if (A.fn? u).isSome && !loose then [] else rowsOf B u
    match ready A c.oaths f c.toSight x with
    | none => false
    | some cx =>
      (if f = u then decide (A.head? f = B.head? f) else unknown A u && decide (A.sig f = B.sig u)) && decide (c.at 0 = 0) &&
        (match x[0]?, y[0]? with
          | some x0, some y0 => decide (slotLays A.tab.types x0 = slotLays A.tab.types y0) && R.all (within x0.params.length)
          | _, _ => false) &&
        (List.range x.size).all (fun b => match x[b]?, y[c.at b]? with
          | some p, some q => sameBlock A B c x.size y.size b p q
          | _, _ => true) &&
        c.gaps.all (judge R c.vows cx) && c.tests.all (judgeTest R c.vows cx) &&
        c.oaths.all (sworn A c.oaths) &&
        c.swaps.all fun s => match x[s.blk]? with
          | some p => match p.insts[s.pos]? with
            | some i => judgeSwap A.tab.types (rowsOf B s.to) R c.vows cx i.args s
            | none => false
          | none => false
  | _, _ => false

structure Guard extends Sight where
  fn : FnId
  oaths : List Oath := []
  sites : List Swap := []
deriving Repr

def guards (A : Module) (R : List Checked.SumRow) (u : FnId) (x : Array Block) (g : Guard) : Bool :=
  match ready A g.oaths g.fn g.toSight x with
  | none => false
  | some cx => g.oaths.all (sworn A g.oaths) && (List.range x.size).all fun b => match x[b]? with
    | some p => (List.range p.insts.size).all fun k => match p.insts[k]? with
      | some i => i.op != .call u || g.sites.any fun s => s.blk == b && s.pos == k && judgeSwap A.tab.types R [] g.vows cx i.args s
      | none => true
    | none => true

def tight (A B : Module) (u : FnId) (gs : List Guard) : Bool :=
  shut A u && (List.range A.fns.size).all fun f => match A.body? f with
    | some x => !names u x || gs.any fun g => g.fn == f && guards A (rowsOf B u) u x g
    | none => true

def Cert.bare (c : Cert) : Bool := c.places.isEmpty && c.oaths.all fun o => o.sight.places.isEmpty

end Ir.Elide
