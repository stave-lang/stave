import Std.Data.TreeSet
import IrArms.Path
set_option autoImplicit false

namespace Ir.Arms

open Tab Seek

structure Manner where
  feed : Bool := true
  heads : Bool := true
  soon : Bool := true
  lone : Bool := false
  early : Bool := false
  far : Bool := false
  over : Bool := false
  thru : Bool := false
  keen : Bool := false
  reach : Nat := 64
  many : Nat := 1

structure Plan extends Setup where
  headA : Std.TreeMap Nat Unit
  headB : Std.TreeMap Nat Unit
  manner : Manner
  soft : Bool := false
  fn : FnId := 0

def Plan.leading (s : Plan) (h : Half) : Bool := h.fn == s.fn && s.headA.contains h.blk

def Plan.court (s : Plan) : Court := ⟨s.J, s.soft⟩

def headsOf (bs : Array Block) : Std.TreeMap Nat Unit :=
  let D := Dom.find bs
  bs.toList.zipIdx.foldl (fun s p => p.1.term.succs.foldl (fun s b => if D.le b p.2 then s.insert b () else s) s) ∅

def root (T : Types) (tab : Tab) (k : Nat) : Nat := match source T tab k with | some (j, _) => j | none => k

def openCond (tab : Tab) (h : Half) : Option Nat :=
  match h.code with
  | some (.inr (.cbr (.val v) _ _)) => match h.env[v]? with
    | some (.name k) => if (tab.truthOf (.name k)).isSome then none else some k
    | _ => none
  | some (.inl a) => match a.op, a.args with
    | .select, .val v :: _ => match h.env[v]? with
      | some (.name k) => if (tab.truthOf (.name k)).isSome then none else some k
      | _ => none
    | _, _ => none
  | _ => none

def uses (T : Tables) (tab : Tab) (h : Half) (k : Nat) : Bool :=
  (here h).any fun v => match h.env[v]? with | some (.name i) => root T.types tab i == root T.types tab k | _ => false

def teachAny (J : Court) (x : Cfg) (k : Nat) : Option (Nat × Cfg × Cfg) :=
  [root J.A.tab.types x.tab k, k].findSome? fun j => (teach J x j).map (j, ·)

def fixed (h : Half) (o : Opnd) : Bool :=
  match o with
  | .val v => match h.env[v]? with | some (.bool _) => true | _ => false
  | _ => false

def chosen (h : Half) (a : Inst) : Bool :=
  match a.op, a.args with
  | .select, c :: _ | .cast _, [c] | .total .not, [c] => fixed h c
  | _, _ => false

def adds (body : Array Block) (j : Bid) (op : Op) : Bool :=
  body.any fun b => match b.term with
    | .br t => t.blk == j && b.insts.any fun a => a.op == op && match a.res with | some r => t.args.contains (.val r) | none => false
    | _ => false

def held (x : Cfg) : List (Ty × Tm) :=
  match x.top.body[x.top.blk]? with
  | some b => b.params.filterMap fun p => (x.top.env[p.1]?).map (p.2, ·)
  | none => []

def result (y : Cfg) (a : Inst) (l : List (Ty × Tm)) : Bool :=
  match a.res, a.ty with
  | some r, some t => match y.out.env[r]? with | some u => l.any fun p => p.1 == t && p.2.same u | none => false
  | _, _ => false

def feeds (J : Court) (x : Cfg) (a : Inst) : Bool :=
  let l := held x
  match oneOut J x with
  | none => false
  | some y => result y a l || match y.out.code, a.res with
    | some (.inl b), some r => b.args.contains (.val r) && match oneOut J y with | some z => result z b l | none => false
    | _, _ => false

def armed (s : Plan) (x : Cfg) : Bool :=
  match x.out.body[x.out.blk]? with
  | some b => match b.insts[x.out.pos]? with
    | some a => chosen x.out a && (!s.manner.feed || feeds s.court x a) || x.out.pos > 0 && match b.insts[x.out.pos - 1]? with
        | some p => chosen x.out p && (match p.res with | some r => a.args.contains (.val r) | none => false) &&
            adds x.top.body x.top.blk a.op
        | none => false
    | none => false
  | none => false

def leads (s : Plan) : Nat → Cfg → Bool
  | 0, _ => false
  | n + 1, x => match oneOut s.court x with
    | some y => stops s.shB y.out || leads s n y
    | none => false

def branches (h : Half) : Bool := match h.code with | some (.inr (.cbr _ _ _)) | some (.inr (.switch _ _ _)) => true | _ => false

def tests (s : Plan) (x : Cfg) (h : Half) : Option Next :=
  match caseIn h s.J.A.tab x.tab with
  | some (j, z) => some (.two (.case j z) { x with tab := x.tab.test j z true } { x with tab := x.tab.test j z false })
  | none => match (openCond x.tab h).bind (teachAny s.court x) with
    | some (j, y, z) => some (.two (.split j) y z)
    | none => none

def forks (s : Plan) (x : Cfg) : Option Next :=
  match tests s x x.top with
  | some n => some n
  | none => match splitTop s.J x with
    | some [y, z] => some (.two .forkTop y z)
    | _ => none

def opens (s : Plan) (x : Cfg) : Option Next :=
  if branches x.top then forks s x else tests s x x.out

def meets (s : Plan) (x : Cfg) : Option Next :=
  match twoBoth s.J x with
  | some y => some (.one .both y true true)
  | none => (twoCall s.J x).map (.land .call)

def bare (h : Half) (sh : Std.TreeMap Nat Seek.Shape) : Bool :=
  match h.code, sh[h.fn]? with
  | some (.inr (.br t)), some s => s.joins.contains t.blk
  | _, _ => false

def news (x y : Cfg) : Bool := y.tab.size > x.tab.size

def picks (x : Cfg) : Bool := match x.out.code with | some (.inl a) => a.op == .select | _ => false

def knows (tab : Tab) (h : Half) : Bool :=
  match h.code with
  | some (.inr (.cbr c _ _)) => fixed h c || match c with
    | .val v => match h.env[v]? with | some t => (tab.truthOf t).isSome | none => false
    | _ => false
  | _ => false

def told (step : Cfg → Option Cfg) (side : Cfg → Half) : Nat → Cfg → Bool
  | 0, x => knows x.tab (side x)
  | n + 1, x => knows x.tab (side x) || match (side x).code with
    | some (.inl a) => a.op.pure && (step x).elim false (told step side n)
    | _ => false

def alone (s : Plan) (x : Cfg) : Bool :=
  s.manner.lone && !s.leading x.top && told (oneTop s.court) Cfg.top 3 x && !told (oneOut s.court) Cfg.out 3 x

def fed (s : Plan) (x : Cfg) : Bool :=
  s.manner.early && match x.out.code with | some (.inl a) => a.op != .select && feeds s.court x a | _ => false

def goesOn (s : Plan) (x : Cfg) : Option Next :=
  if !s.manner.heads then none else
  match s.leading x.top, s.headB.contains x.out.blk with
  | false, true => (oneTop s.court x).map (.past true .top ·)
  | true, false => (oneOut s.court x).map (.past false .out ·)
  | _, _ => none

def gates (h : Half) (head : Bool) : Bool :=
  !head && match h.body[h.blk]? with
    | some b => b.insts.size ≤ 2 && match b.term with
      | .cbr (.val v) _ _ => b.params.any (·.1 == v)
      | _ => false
    | none => false

def halts (s : Plan) (sh : Std.TreeMap Nat Seek.Shape) (head : Bool) (h : Half) : Bool :=
  stops sh h && !(s.manner.thru && gates h head)

def calledBy (h : Half) : Option FnId := match h.code with | some (.inl a) => a.op.callee | _ => none

def expands (s : Plan) (x : Cfg) (o : Bool) : Option Next :=
  match calledBy x.top with
  | some q => if calledBy x.out == some q then none else
    match (s.J.home[q]?).bind (·.body[0]?) with
    | some b => (firstFree s.J.A.tab.types x b).bind fun ps => (oneEnter s.J x ps).map (.one (.enter ps) · true o)
    | none => none
  | none => none

def next (s : Plan) (x : Cfg) (mid i o : Bool) : Next :=
  if isDead x then .done .dead else
  if ends s.J x then .done .ret else
  let topStop := i && halts s s.shA (s.leading x.top) x.top && (!s.manner.over || s.leading x.top || stops s.shB x.out || leads s s.manner.reach x)
  let outStop := o && halts s s.shB (s.headB.contains x.out.blk) x.out
  if topStop && outStop && alone s x then
    match oneTop s.court x with
    | some y => .past true .top y
    | none => .land .cut x
  else
  if topStop && outStop then (goesOn s x).getD (.land .cut x) else
  let ahead := if outStop then none else oneOut s.court x
  let goesOut := ahead.map fun y => Next.one .out y i true
  let pastTop := match if topStop then oneTop s.court x else none with
    | some y => Next.past true .top y
    | none => match if outStop then oneOut s.court x else none with
      | some y => .past false .out y
      | none => .stuck
  if topStop then
    match if fed s x || s.manner.thru && branches x.out then goesOut else if !o || (if mid then armed s x || bare x.out s.shB && !bare x.top s.shA || s.manner.far && leads s s.manner.reach x else leads s s.manner.reach x) then goesOut else none with
    | some n => n
    | none => if o then .land .cut x else match pastTop with
      | .stuck => ((meets s x).orElse fun _ => (opens s x).orElse fun _ => expands s x o).getD .stuck
      | n => n
  else match oneTop s.court x with
  | some y => .one .top y true o
  | none => match oneLeave s.J x with
  | some y => .one .leave y true o
  | none => match meets s x with
  | some n => n
  | none =>
    if branches x.top then
      let same := match openCond x.tab x.top with | some k => uses s.J.A.tab x.tab x.out k | none => false
      if same && (branches x.out || s.manner.soon && picks x || ahead.elim true (news x)) then ((forks s x).orElse fun _ => goesOut).getD pastTop
      else (goesOut.orElse fun _ => forks s x).getD pastTop
    else match goesOut with
    | some n => n
    | none => match if outStop then none else tests s x x.out with
      | some n => n
      | none => match if outStop then none else splitOut s.J x with
        | some [y, z] => .two .forkOut y z
        | _ => match pastTop with
          | .stuck => match expands s x o with
            | some n => n
            | none => (oneDrop x).elim .stuck fun y => .one .drop y true o
          | n => n

def turns (s : Plan) (x : Cfg) (mid o : Bool) : Bool := mid || !(branches x.out || o && stops s.shB x.out)

def trail (s : Plan) : Nat → Memo → Alone → Cfg → Bool → Bool → Bool → Except Why (Memo × Script)
  | 0, _, _, _, _, _, _ => .error .limit
  | n + 1, m, w, x, mid, i, o =>
    if m.used ≥ s.opts.steps then .error .limit else
    let m := { m with used := m.used + 1 }
    match next s x mid i o with
    | .one wrap y i o => (trail s n m (w.move x y) y mid i o).map fun r => (r.1, wrap r.2)
    | .past top wrap y =>
      let key := if top then standing x.top x.low else standing x.out []
      let laps := if top then w.top else w.out
      if laps.count key > s.opts.laps then .error (apart x s!"a loop of the {if top then "input" else "output"} that the other side does not walk")
      else
        let w := w.move x y
        let w := if top then { w with top := key :: laps } else { w with out := key :: laps }
        (trail s n m w y false (i || top) (o || !top)).map fun r => (r.1, wrap r.2)
    | .two wrap y z => do
      let mid := turns s x mid o
      let r ← trail s n m w y mid i o
      let q ← trail s n r.1 w z mid i o
      return (q.1, wrap r.2 q.2)
    | .done t => .ok (m, t)
    | .land wrap y => let r := arrive s.toSetup s.soft s.manner.keen m y s.manner.many; .ok (r.1, wrap r.2)
    | .stuck => .error (apart x "no step fits")

def settle (s : Plan) : Nat → Memo → Except Why Memo
  | 0, _ => .error .limit
  | n + 1, m => match m.todo with
    | [] => .ok m
    | k :: rest => match m.places[k]? with
      | some (d, none) => match d.open_ s.J.home s.homeB with
        | some x => do
          let r ← trail s s.opts.steps { m with todo := rest } {} x false false false
          let places := match r.1.places[k]? with
            | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
            | none => r.1.places
          settle s n { r.1 with places := places }
        | none => .error (.search 0 "a place has no body")
      | _ => settle s n { m with todo := rest }

def missing (A B : Module) (f : FnId) : List FnId :=
  let b := B.calls f
  let l := (A.calls f).eraseDups.filter fun q => (A.calls f).count q > b.count q
  if l.isEmpty then [] else ((l ++ l.flatMap fun q => A.below q 64).eraseDups).filter fun q => q != f && A.opens f q

def ready (kit : Kit) (opts : Options) (manner : Manner) (soft : Bool) (A B : Module) (f : FnId) : Except Why (Plan × Cfg) :=
  match A.body? f, B.body? f with
  | some x, some y => match x[0]?, y[0]? with
    | some x0, some y0 =>
      let homes := missing A B f
      let J := judge kit A B f homes soft
      let homeB := bodiesOf B [f]
      match J.home[f]?, homeB[f]? with
      | some hx, some hy =>
        .ok (⟨⟨J.toJudge, homeB, shapes J.home, shapes homeB, opts⟩, headsOf x, headsOf y, manner, soft, f⟩,
          entryCfg A.tab f f hx hy x0 y0 (List.range (slotLays A.tab.types x0).length))
      | _, _ => .error (.search 0 "no body")
    | _, _ => .error (.search 0 "no entry block")
  | _, _ => .error (.search 0 "no body")

def seekIn (kit : Kit) (opts : Options) (manner : Manner) (soft : Bool) (A B : Module) (f : FnId) : Except Why Cert :=
  (ready kit opts manner soft A B f).bind fun p =>
    (settle p.1 opts.rounds (arrive p.1.toSetup p.1.soft p.1.manner.keen {} p.2).1).bind fun m =>
      match m.places.toList.mapM fun p => p.2.map (p.1, ·) with
      | some l => .ok ⟨missing A B f, p.2.top.pick, l.toArray⟩
      | none => .error (.search 0 "a place has no script")

def Inst.floats (T : Types) (a : Inst) : Bool :=
  a.op.scalar && a.op != .select && T.param a.op (a.ty.getD 0) (a.tys.map fun u => match u with | some u => T.key u | none => .int true .w64) ||
    match a.op with | .flt _ => true | _ => false

def tally (bs : Array Block) (p : Inst → Bool) : Nat := bs.foldl (fun n b => b.insts.foldl (fun n a => if p a then n + 1 else n) n) 0

def settled (known : Std.TreeSet Vid) : Opnd → Bool | .val v => known.contains v | _ => true

def jumps : Term → List Target
  | .br t => [t]
  | .cbr _ t f => [t, f]
  | .switch _ cs t => t :: cs.map (·.2)
  | _ => []

def steady (T : Types) (bs : Array Block) : Std.TreeSet Vid :=
  let ts := bs.toList.flatMap fun b => jumps b.term
  let insts := fun (known : Std.TreeSet Vid) => bs.foldl (fun s b => b.insts.foldl (fun s a => match a.res with
    | some r => if (a.op.scalar || Inst.floats T a) && a.args.all (settled s) then s.insert r else s
    | none => s) s) known
  let params := fun (known : Std.TreeSet Vid) =>
    let left := ts.foldl (fun s t => match bs[t.blk]? with
      | some b => (b.params.zip t.args).foldl (fun s p => if settled known p.2 then s else s.insert p.1.1) s
      | none => s) (∅ : Std.TreeSet Vid)
    (bs.toList.drop 1).foldl (fun s b => b.params.foldl (fun s p => if left.contains p.1 then s else s.insert p.1) s) known
  (List.range 8).foldl (fun s _ => params (insts s)) ∅

def constantly (T : Types) (bs : Array Block) : Nat :=
  let known := steady T bs
  tally bs fun a => Inst.floats T a && a.args.all (settled known)

def lanes : Op → Bool | .lane .vecMulWrap | .lane .vecSubWrap | .lane .vecSubSat => true | _ => false

def rewritable (bs : Array Block) : Nat :=
  let splats := bs.foldl (fun s b => b.insts.foldl (fun s a => match a.op, a.res, a.args with
    | .lane .vecSplat, some r, [.int _ _] => s.insert r
    | _, _, _ => s) s) (∅ : Std.TreeSet Vid)
  tally bs fun a => match a.op, a.args with
    | .lane .vecMulWrap, as => as.any fun | .val v => splats.contains v | _ => false
    | .lane .vecSubWrap, [x, y] | .lane .vecSubSat, [x, y] => x == y
    | _, _ => false

def floaty (A : Module) (f : FnId) : Bool :=
  let has := fun (bs : Array Block) => 0 < tally bs (Inst.floats A.tab.types)
  (A.body? f).any fun x => has x || x.any fun b => b.insts.any fun a => match a.op with
    | .call g => (A.body? g).any has
    | _ => false

def excuse (soft : Bool) (A B : Module) (f : FnId) (w : Why) : Why :=
  match w, A.body? f, B.body? f with
  | .search b m, some x, some y =>
    let T := A.tab.types
    let gone := fun (p : Inst → Bool) => tally x p - tally y p
    let folds := gone (Inst.floats T)
    let lost := gone fun a => lanes a.op
    let other := fun bs => tally bs (Inst.floats T) - constantly T bs
    if !soft && 0 < folds && other x ≤ other y then .unsupported s!"the output has fewer float operations; b{b}: {m}"
    else if 0 < lost && lost ≤ rewritable x then .unsupported s!"a vector operation is rewritten; b{b}: {m}"
    else if 0 < folds then
      .search b s!"{m}; {folds} float operations are gone, {other x - other y} of them had operands that are not constant"
    else w
  | _, _, _ => w

def manners : List Manner :=
  [{}, { lone := true }, { keen := true }, { over := true }, { far := true, over := true }, { many := 4, soon := false }, { far := true }, { soon := false },
    { far := true, over := true, lone := true }, { keen := true, thru := true }, { early := true }, { lone := true, early := true }, { heads := false },
    { feed := false }, { feed := false, lone := true }, { heads := false, soon := false }, { far := true, soon := false },
    { far := true, over := true, soon := false }, { far := true, over := true, feed := false }, { far := true, over := true, heads := false },
    { far := true, over := true, early := true }, { keen := true, thru := true, far := true, over := true },
    { keen := true, thru := true, lone := true }, { reach := 1024 }, { keen := true, thru := true, reach := 1024 }]

def tries (kit : Kit) (opts : Options) (soft : Bool) (A B : Module) (f : FnId) (first : Why) : List Manner → Except Why Cert
  | [] => .error first
  | m :: ms => match seekIn kit opts m soft A B f with
    | .ok c => .ok c
    | .error _ => tries kit opts soft A B f first ms

def seek (kit : Kit) (opts : Options) (soft : Bool) (A B : Module) (f : FnId) : Except Why Cert :=
  match seekIn kit opts {} soft A B f with
  | .ok c => .ok c
  | .error w => (tries kit opts soft A B f w (manners.drop 1)).mapError (excuse soft A B f)

end Ir.Arms
