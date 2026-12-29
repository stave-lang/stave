import IrBase.Rules
import IrKit.Search
set_option autoImplicit false

namespace Ir.Base

open Tab Seek

def liveAt (sh : Std.TreeMap Nat Seek.Shape) (h : Half) : Vars := (sh[h.fn]?).elim ∅ fun s => s.at h.body h.blk h.pos

def liveEnv (keep : Vars) (h : Half) : List (Nat × Tm) := h.env.toList.filter fun p => keep.contains p.1

structure Keep where
  top : Vars := ∅
  low : List Vars := []
  out : Vars := ∅

def keepOf (shA shB : Std.TreeMap Nat Seek.Shape) (x : Cfg) : Keep := ⟨liveAt shA x.top, x.low.map (liveAt shA), liveAt shB x.out⟩

structure Seen where
  tab : Tab
  top : List (Nat × Tm)
  low : List (List (Nat × Tm))
  out : List (Nat × Tm)
  slots : List (Nat × Tm)

def paramsAt (h : Half) : List Nat := if h.pos = 0 then ((h.body[h.blk]?).map fun b => b.params.map (·.1)).getD [] else []

def refresh (n : Nat) (ps : List (Option Nat)) (l : List (Nat × Tm)) : List (Nat × Tm) :=
  let m : Std.TreeMap Nat Tm := ps.zipIdx.foldl (fun m p => match p.1 with | some v => m.insert v (.name (n + p.2)) | none => m) ∅
  l.map fun p => (p.1, m.getD p.1 p.2)

def paired (x : Cfg) : List (Nat × Nat) → List (Option (Nat × Nat)) :=
  List.map fun p => match x.top.env[p.1]?, x.out.env[p.2]? with | some a, some b => if a.same b then some p else none | _, _ => none

def lengths (tab : Tab) (l : List (Nat × Tm)) (s : Vars) : Vars :=
  l.foldl (fun s p => match tab.peel p.2 with | .app .sliceMake _ _ [_, .name j] => s.insert j () | _ => s) s

def vouch (T : Types) (h : Half) (keep need : Vars) : List (Nat × Tm) :=
  (h.env.foldl (fun (r : Vars × List (Nat × Tm)) v t => match t with
    | .name j => if r.1.contains j && !keep.contains v && ((h.tys[v]?).map T.wordy).getD false then (r.1.erase j, (v, t) :: r.2) else r
    | _ => r) (need, [])).2

def seenOf (T : Types) (k : Keep) (x : Cfg) : Seen :=
  let ps := paramsAt x.top
  let qs := paramsAt x.out
  let n := x.tab.size
  let ks := if ps.length = qs.length then paired x (ps.zip qs) else []
  let tab := (List.range ks.length).foldl (fun t _ => t.push (.name t.size)) x.tab
  let top := liveEnv k.top x.top
  let out := liveEnv k.out x.out
  let need := lengths x.tab out (lengths x.tab top ∅)
  ⟨tab, refresh n (ks.map (·.map (·.1))) (top ++ vouch T x.top k.top need), (k.low.zip x.low).map fun p => liveEnv p.1 p.2, refresh n (ks.map (·.map (·.2))) out, x.slots.toList⟩

def nameIndex : Tm → Nat | .name i => i + 1 | _ => 0

def zipEnv (a b : List (Nat × Tm)) : List (Tm × Tm) :=
  let m : Std.TreeMap Nat Tm := b.foldl (fun m p => m.insert p.1 p.2) ∅
  a.filterMap fun p => (m[p.1]?).map fun t => (p.2, t)

def facts (S T : Tab) (m : Mix) : Mix :=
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

def remap (S T : Tab) (depth : Nat) (m : Mix) (a b : List (Nat × Tm)) : Mix × List (Nat × Tm) :=
  let e : Std.TreeMap Nat Tm := b.foldl (fun m p => m.insert p.1 p.2) ∅
  mixEnv S T depth m (fun _ => true) a e

def join (depth : Nat) (d : Place) (a b : Seen) : Place :=
  let S := a.tab
  let T := b.tab
  let ps := zipEnv a.out b.out ++ zipEnv a.top b.top ++ ((a.low.zip b.low).flatMap fun p => zipEnv p.1 p.2) ++ zipEnv a.slots b.slots
  let ps := ps.mergeSort fun p q => nameIndex p.1 ≤ nameIndex q.1
  let m := ps.foldl (fun m p => (Mix.go S T depth m p.1 p.2).1) ({} : Mix)
  let o := remap S T depth m a.out b.out
  let t := remap S T depth o.1 a.top b.top
  let l := ((d.low.zip (a.low.zip b.low))).foldr (fun p r =>
    let q := remap S T depth r.1 p.2.1 p.2.2; (q.1, { p.1 with env := q.2 } :: r.2)) (t.1, [])
  let u := remap S T depth l.1 a.slots b.slots
  let m := facts S T u.1
  { nodes := m.nodes, passed := m.passed, truth := m.truth, top := { d.top with env := t.2 }, low := l.2,
    out := { d.out with env := o.2 }, slots := u.2, lays := d.lays }

def seenIn (d : Place) : Seen := ⟨d.tab, d.top.env, d.low.map (·.env), d.out.env, d.slots⟩

def joined (depth : Nat) (d : Place) : List Seen → Option Place
  | [] => none
  | s :: ss => some (ss.foldl (fun d t => join depth d (seenIn d) t) (join depth d s s))

def outside : Nat := 1000000000

structure Stop where
  place : Place
  script : Option (Except Why Script) := none
  keep : Keep := {}
  ins : List (Nat × Nat × Seen) := []
  outs : List Nat := []
  changes : Nat := 0

structure Book where
  index : Std.TreeMap Nat (List (List Nat × Nat)) := ∅
  stops : Array Stop := #[]
  lands : List (Nat × Cfg) := []
  used : Nat := 0

def Book.find (m : Book) (k : List Nat) : Option Nat := ((m.index.getD (listKey k) []).find? (·.1 == k)).map (·.2)

def land (s : Setup) (m : Book) (x : Cfg) : Book × Nat :=
  let key := keyOf x
  match m.find key with
  | some k => ({ m with lands := (k, x) :: m.lands }, k)
  | none =>
    let k := m.stops.size
    ({ m with
        stops := m.stops.push { place := raw x, keep := keepOf s.shA s.shB x }
        index := m.index.insert (listKey key) ((key, k) :: m.index.getD (listKey key) [])
        lands := (k, x) :: m.lands }, k)

def next (s : Setup) (x : Cfg) (i o : Bool) : Next :=
  if isDead x then .done .dead else
  if ends s.J x then .done .ret else
  let topStop := i && stops s.shA x.top
  let outStop := o && stops s.shB x.out
  if topStop && outStop then .land .cut x else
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
  match if topStop then none else oneDrop x with
  | some y => .one .drop y true o
  | none =>
  match if topStop then none else caseIn x.top s.J.A.tab x.tab with
  | some (j, z) => .two (.case j z) { x with tab := x.tab.test j z true } { x with tab := x.tab.test j z false }
  | none =>
  match if topStop then none else splitTop s.J x with
  | some [y, z] => .two .forkTop y z
  | _ =>
  match if topStop then oneTop s.J x else none with
  | some y => .past true .top y
  | none =>
  match if outStop then oneOut s.J x else none with
  | some y => .past false .out y
  | none => .stuck

def trail (s : Setup) : Nat → Book → Alone → Cfg → Bool → Bool → Book × Except Why Script
  | 0, m, _, _, _, _ => (m, .error .limit)
  | n + 1, m, w, x, i, o =>
    if m.used ≥ s.opts.steps then (m, .error .limit) else
    let m := { m with used := m.used + 1 }
    match next s x i o with
    | .one wrap y i o => let r := trail s n m (w.move x y) y i o; (r.1, r.2.map wrap)
    | .past top wrap y =>
      let key := if top then standing x.top x.low else standing x.out []
      let laps := if top then w.top else w.out
      if laps.count key > s.opts.laps then (m, .error (apart x s!"a loop of the {if top then "input" else "output"} that the other side does not walk"))
      else
        let w := w.move x y
        let w := if top then { w with top := key :: laps } else { w with out := key :: laps }
        let r := trail s n m w y (i || top) (o || !top); (r.1, r.2.map wrap)
    | .two wrap y z =>
      let r := trail s n m w y i o
      match r.2 with
      | .error e => (r.1, .error e)
      | .ok a => let q := trail s n r.1 w z i o; (q.1, q.2.map (wrap a))
    | .done t => (m, .ok t)
    | .land wrap y => let r := land s m y; (r.1, .ok (wrap r.2))
    | .stuck => (m, .error (apart x "no step fits"))

def Book.feed (s : Setup) (m : Book) (src : Nat) (lands : List (Nat × Cfg)) (t : Nat) (todo : Std.TreeMap Nat Unit) :
    Book × Std.TreeMap Nat Unit :=
  match m.stops[t]? with
  | none => (m, todo)
  | some p =>
    let mine := (lands.filter (·.1 == t)).map (·.2)
    let ins := (p.ins.filter (·.1 != src)) ++ mine.zipIdx.map fun q => (src, q.2, seenOf s.J.A.tab.types p.keep q.1)
    let q := { p with ins := ins }
    if p.changes > 6 then
      let d := mine.foldl (fun d x => if d.fits x then d else join s.opts.keep d (seenIn d) (seenOf s.J.A.tab.types p.keep x)) p.place
      if mine.all p.place.fits then ({ m with stops := m.stops.set! t q }, todo)
      else ({ m with stops := m.stops.set! t { q with place := d, script := none, changes := p.changes + 1 } }, todo.insert t ())
    else match joined s.opts.keep p.place (ins.map (·.2.2)) with
      | none => ({ m with stops := m.stops.set! t q }, todo)
      | some d =>
        if p.script.isSome && decide (d.nodes.toList = p.place.nodes.toList) && d.passed == p.place.passed && d.truth == p.place.truth && d.top.env == p.place.top.env &&
            d.low.map (·.env) == p.place.low.map (·.env) && d.out.env == p.place.out.env && d.slots == p.place.slots then
          ({ m with stops := m.stops.set! t q }, todo)
        else ({ m with stops := m.stops.set! t { q with place := d, script := none, changes := p.changes + 1 } }, todo.insert t ())

def settleAll (s : Setup) : Nat → Book → Std.TreeMap Nat Unit → Except Why Book
  | 0, _, _ => .error .limit
  | n + 1, m, todo => match todo.minKey? with
    | none => .ok m
    | some k =>
      let todo := todo.erase k
      match m.stops[k]? with
      | none => settleAll s n m todo
      | some p => match p.place.open_ s.J.home s.homeB with
        | none => .error (.search 0 "a place has no body")
        | some x =>
          let r := trail s s.opts.steps { m with lands := [] } {} x false false
          if r.1.used ≥ s.opts.steps then .error .limit else
          let lands := r.1.lands.reverse
          let hits := (lands.map (·.1)).eraseDups
          let m := match r.1.stops[k]? with
            | some p => { r.1 with stops := r.1.stops.set! k { p with script := some r.2, outs := hits } }
            | none => r.1
          let u := (hits ++ p.outs.filter fun t => !hits.contains t).foldl (fun u t => u.1.feed s k lands t u.2) (m, todo)
          settleAll s n u.1 u.2

def Stop.done (p : Stop) : Except Why (Place × Script) :=
  match p.script with
  | some (.ok t) => .ok (p.place, t)
  | some (.error e) => .error e
  | none => .error (.search 0 "a place has no script")

def seek (kit : Kit) (opts : Options) (A B : Module) (a b : FnId) : Except Why Cert :=
  match A.body? a, B.body? b with
  | some x, some y => match x[0]?, y[0]? with
    | some x0, some y0 =>
      let hs := (opts.homes A B a).filter (A.opens a)
      let homeA := bodiesOf A (a :: hs)
      let homeB := bodiesOf B [b]
      let s : Setup := ⟨⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, homeA, kit.pairs⟩, homeB, shapes homeA, shapes homeB, opts⟩
      let pick := List.range (slotLays A.tab.types x0).length
      match homeA[a]?, homeB[b]? with
      | some hx, some hy =>
        let x := entryCfg A.tab a b hx hy x0 y0 pick
        let r := land s {} x
        let u := r.1.feed s outside [(0, x)] 0 ∅
        (settleAll s opts.rounds u.1 u.2).bind fun m =>
          (m.stops.toList.mapM Stop.done).map fun l => ⟨hs, pick, l.toArray⟩
      | _, _ => .error (.search 0 "no body")
    | _, _ => .error (.search 0 "no entry block")
  | _, _ => .error (.search 0 "no body")

end Ir.Base
