import IrMem.LoadPath
set_option autoImplicit false

namespace Ir.Opt.Load

open Tab Seek

inductive Next
  | one (wrap : Script → Script) (x : Sit) (i o : Bool)
  | two (wrap : Script → Script → Script) (x y : Sit)
  | done (s : Script)
  | land (wrap : Nat → Script) (x : Sit)
  | past (top : Bool) (wrap : Script → Script) (x : Sit)
  | stuck

def lift (ks : List Know) : Seek.Next → Next
  | .one w x i o => .one w ⟨x, ks⟩ i o
  | .two w x y => .two w ⟨x, ks⟩ ⟨y, ks⟩
  | .done s => .done s
  | .land w x => .land w ⟨x, ks⟩
  | .past t w x => .past t w ⟨x, ks⟩
  | .stuck => .stuck

structure Memo where
  index : Std.TreeMap Nat (List (List Nat × Nat)) := ∅
  places : Array (Site × Option Script) := #[]
  todo : List Nat := []
  used : Nat := 0
  work : Nat := 0

def Memo.find (m : Memo) (k : List Nat) : Option Nat := ((m.index.getD (listKey k) []).find? (·.1 == k)).map (·.2)

mutual
def named : Tm → List Nat
  | .name i => [i]
  | .app _ _ _ as => nameds as
  | .elem b i _ => named b ++ named i
  | .off b _ => named b
  | _ => []
def nameds : List Tm → List Nat
  | [] => []
  | a :: as => named a ++ nameds as
end

def ground (d : Ir.Place) : Std.TreeSet Nat :=
  let add := fun (s : Std.TreeSet Nat) (t : Tm) => (named t).foldl (fun s i => s.insert i) s
  let env := fun (s : Std.TreeSet Nat) (l : List (Nat × Tm)) => l.foldl (fun s p => add s p.2) s
  let s := d.low.foldl (fun s p => env s p.env) (env (env (env ∅ d.out.env) d.top.env) (d.slots.filter (·.1 < 1048576)))
  (List.range d.nodes.size).foldr (fun i s => if s.contains i then match d.nodes[i]? with | some (.name _) | none => s | some t => add s t else s) s

def atoms : Tm → List Tm
  | .off (.elem b i _) _ => [b, i]
  | .elem b i _ => [b, i]
  | .off b _ => [b]
  | t => [t]

def rebuild : Tm → List Tm → Tm
  | .off (.elem _ _ s) n, [b, i] => .off (.elem b i s) n
  | .elem _ _ s, [b, i] => .elem b i s
  | .off _ n, [b] => .off b n
  | t, [u] => match t with | .off _ _ | .elem _ _ _ => t | _ => u
  | t, _ => t

def pseudo : Nat := 1048576

def parts (k : Know) : List Tm := k.val.toList ++ atoms k.place

def dress (l : List (Know × Know)) (side : Know × Know → Know) : List (Nat × Tm) :=
  l.zipIdx.flatMap fun p => (parts (side p.1)).zipIdx.map fun q => (pseudo + 4 * p.2 + q.2, q.1)

def undress (l : List (Know × Know)) (slots : List (Nat × Tm)) : List (Option Know) :=
  let m := mapOf (slots.filter (pseudo ≤ ·.1))
  l.zipIdx.map fun p =>
    let n := (parts p.1.1).length
    let ts := (List.range n).filterMap fun j => m[pseudo + 4 * p.2 + j]?
    if ts.length ≠ n then none else
    match p.1.1.val, ts with
    | some _, v :: bs => some ⟨rebuild p.1.1.place bs, p.1.1.ty, some v⟩
    | none, bs => some ⟨rebuild p.1.1.place bs, p.1.1.ty, none⟩
    | _, _ => none

def firm (s : Std.TreeSet Nat) (k : Know) : Bool := (named k.place ++ nameds k.val.toList).all s.contains

def together (mk : Ir.Place → Cfg → Ir.Place) (T : Types) (d : Ir.Place) (x : Cfg) : Nat → List (Know × Know) → Site
  | 0, _ => ⟨mk d x, []⟩
  | n + 1, l =>
    let e := mk { d with slots := d.slots ++ dress l (·.1) } { x with slots := (dress l (·.2)).foldl (fun s p => s.insert p.1 p.2) x.slots }
    let s := ground e
    let ks := undress l e.slots
    let good := ks.map fun k => match k with | some k => firm s k | none => false
    if good.all id then
      let e := { e with slots := e.slots.filter (·.1 < pseudo) }
      ⟨e, (ks.filterMap id).map fun k => { k with place := norm T e.tab 8 k.place }⟩
    else together mk T d x n ((l.zip good).filterMap fun p => if p.2 then some p.1 else none)

def sameForm (a b : Tm) : Bool := (atoms a).length == (atoms b).length && (rebuild a (atoms b)).same b

def thin (T : Types) : List Know → List Know → List Know
  | [], seen => seen.reverse
  | k :: ks, seen =>
    if seen.any fun q => q.place.same k.place && match k.val with | some _ => q.ty == k.ty && q.val.isSome | none => decide ((T.lay k.ty).size ≤ (T.lay q.ty).size)
    then thin T ks seen else thin T ks (k :: seen)

def pairUp (T : Types) (x : Sit) (σ : Nat → Tm) (k : Know) : Option (Know × Know) :=
  let p := norm T x.tab 8 (k.place.sub σ)
  let room := fun (_ : Unit) => (x.facts.find? fun q => q.place.same p && decide ((T.lay k.ty).size ≤ (T.lay q.ty).size)).bind fun q =>
    if sameForm k.place q.place then some ({ k with val := none }, ⟨q.place, k.ty, none⟩) else none
  if k.val.isNone then room () else
  match x.facts.find? fun q => q.ty == k.ty && q.val.isSome && q.place.same p with
  | some q => if sameForm k.place q.place then some (k, q) else none
  | none => room ()

structure Help where
  more : Cfg → List Know := fun _ => []
  pin : Half → List Note := fun _ => []

def pins : Nat := 1099511627776

def pinUp (ns : List Note) (mk : Ir.Place → Cfg → Ir.Place) (d : Ir.Place) (x : Cfg) : Ir.Place :=
  if ns.isEmpty then mk d x else
  let plain := mk d x
  let has := fun (v : Vid) => plain.top.env.any (·.1 == v)
  let vs := ns.filterMap fun n => match n.val with | some (.val v) => if has n.reg && !has v then some v else none | _ => none
  let vs := vs.eraseDups.filter fun v => (d.top.env.any (·.1 == v)) && x.top.env.contains v
  if vs.isEmpty then plain else
  let a := vs.filterMap fun v => (d.top.env.find? (·.1 == v)).map fun q => (pins + v, q.2)
  let b := vs.filterMap fun v => (x.top.env[v]?).map fun t => (pins + v, t)
  let e := mk { d with slots := d.slots ++ a } { x with slots := b.foldl (fun s p => s.insert p.1 p.2) x.slots }
  { e with slots := e.slots.filter (·.1 < pins), top := { e.top with env := e.top.env ++ (e.slots.filter (pins ≤ ·.1)).map fun p => (p.1 - pins, p.2) } }

def Memo.all (m : Memo) (k : List Nat) : List Nat := ((m.index.getD (listKey k) []).filter (·.1 == k)).map (·.2)

def settled (T : Types) (tab : Tab) (k : Know) : Know :=
  if T.key k.ty == .bool then match k.val.bind tab.truthOf with | some b => { k with val := some (.bool b) } | none => k else k

def arrive (help : Help) (s : Setup) (soft keen : Bool) (m : Memo) (x : Sit) (many : Nat := 1) : Memo × Nat :=
  let ns := help.pin x.top
  let known := if ns.isEmpty then [] else help.more x.toCfg
  let known := known.map fun k => { k with place := norm s.J.A.tab.types x.tab 8 k.place }
  let x := if known.isEmpty then x else { x with facts := x.facts.filter fun k => !(known.any fun q => q.ty == k.ty && q.place.same k.place) }
  let x := { x with facts := x.facts.map (settled s.J.A.tab.types x.tab) }
  let key := keyOf x.toCfg
  let rs : Arms.Aid := ⟨s.J.rules, soft⟩
  let T := s.J.A.tab
  let m := { m with work := m.work + x.facts.length * x.facts.length }
  let ks := m.all key
  let fresh := fun (_ : Unit) =>
    let k := m.places.size
    let d := together (pinUp ns fun d y => join s.opts.keep s.shA s.shB x.tab d y) T.types (raw x.toCfg) x.toCfg 6 ((thin T.types x.facts []).map fun k => (k, k))
    ({ m with
        places := m.places.push (d, none)
        index := m.index.insert (listKey key) ((key, k) :: m.index.getD (listKey key) [])
        todo := k :: m.todo }, k)
  match ks.find? fun k => match m.places[k]? with | some (d, _) => fits rs T d x | none => false with
  | some k => (m, k)
  | none => if ks.length < many then fresh () else match ks with
    | [] => fresh ()
    | k :: _ => match m.places[k]? with
      | some (d, _) =>
        let σ := Arms.image (Arms.guess rs T d.place x.toCfg)
        let pairs := d.facts.filterMap (pairUp T.types x σ)
        let mk := fun (d : Ir.Place) (x : Cfg) => if keen then
            Arms.merge ⟨d.tab, x.tab, rs, T, Arms.guess rs T d x, T.types.keys.findIdx? (· == .bool), ∅⟩ s.opts.keep s.shA s.shB d x
          else join s.opts.keep s.shA s.shB d.tab d x
        ({ m with places := m.places.set! k (together (pinUp ns mk) T.types d.place x.toCfg 6 pairs, none), todo := k :: m.todo }, k)
      | none => (m, k)

def tests (s : Arms.Plan) (x : Sit) (h : Half) : Option Next := (Arms.tests s x.toCfg h).map (lift x.facts)
def forks (s : Arms.Plan) (x : Sit) : Option Next := (Arms.forks s x.toCfg).map (lift x.facts)
def opens (s : Arms.Plan) (x : Sit) : Option Next := (Arms.opens s x.toCfg).map (lift x.facts)
def expands (s : Arms.Plan) (x : Sit) (o : Bool) : Option Next := (Arms.expands s x.toCfg o).map (lift [])

def meets (s : Arms.Plan) (x : Sit) : Option Next :=
  match twoBoth s.court x with
  | some y => some (.one .both y true true)
  | none => (twoCall s.J x.toCfg).map fun y => .land .call ⟨y, []⟩

def goesOn (s : Arms.Plan) (x : Sit) : Option Next :=
  if !s.manner.heads then none else
  match s.leading x.top, s.headB.contains x.out.blk with
  | false, true => (oneTop s.court x).map (.past true .top ·)
  | true, false => (oneOut s.court x).map (.past false .out ·)
  | _, _ => none

def loads (h : Half) : Bool := match h.code with | some (.inl a) => a.op == .load | _ => false

def quiet (h : Half) : Bool := match h.code with | some (.inl a) => a.op.pure && a.op.sure | some (.inr (.br _)) | some (.inr (.cbr _ _ _)) => true | _ => false

def composed (T : Types) (h : Half) : Bool := match h.code with | some (.inl a) => (fieldsOf T (a.ty.getD 0)).isSome | _ => false

def leads (s : Arms.Plan) : Nat → Sit → Bool
  | 0, _ => false
  | n + 1, x => match oneOut s.court x with
    | some y => stops s.shB y.out || leads s n y
    | none => false

def next (s : Arms.Plan) (x : Sit) (mid i o : Bool) : Next :=
  let c := x.toCfg
  if isDead c then .done .dead else
  if ends s.J c then .done .ret else
  let topStop := i && Arms.halts s s.shA (s.leading x.top) x.top && (!s.manner.over || s.leading x.top || stops s.shB x.out || leads s s.manner.reach x)
  let outStop := o && Arms.halts s s.shB (s.headB.contains x.out.blk) x.out
  if topStop && outStop && Arms.alone s c then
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
    match if Arms.fed s c || s.manner.thru && Arms.branches x.out then goesOut else if !o || (if mid then Arms.armed s c || Arms.bare x.out s.shB && !Arms.bare x.top s.shA || s.manner.far && leads s s.manner.reach x else leads s s.manner.reach x) then goesOut else none with
    | some n => n
    | none => if o then .land .cut x else match pastTop with
      | .stuck => ((meets s x).orElse fun _ => (opens s x).orElse fun _ => expands s x o).getD .stuck
      | n => n
  else match if loads x.top && loads x.out then twoBoth s.court x else none with
  | some y => .one .both y true true
  | none => match if loads x.top && (quiet x.out || loads x.out && composed s.J.A.tab.types x.top) then goesOut else none with
  | some n => n
  | none => match oneTop s.court x with
  | some y => .one .top y true o
  | none => match oneLeave s.J c with
  | some y => .one .leave ⟨y, []⟩ true o
  | none => match meets s x with
  | some n => n
  | none =>
    if Arms.branches x.top then
      let same := match Arms.openCond x.tab x.top with | some k => Arms.uses s.J.A.tab x.tab x.out k | none => false
      if same && (Arms.branches x.out || s.manner.soon && Arms.picks c || ahead.elim true (fun y => Arms.news c y.toCfg)) then ((forks s x).orElse fun _ => goesOut).getD pastTop
      else (goesOut.orElse fun _ => forks s x).getD pastTop
    else match goesOut with
    | some n => n
    | none => match if outStop then none else tests s x x.out with
      | some n => n
      | none => match if outStop then none else splitOut s.J c with
        | some [y, z] => .two .forkOut ⟨y, x.facts⟩ ⟨z, x.facts⟩
        | _ => match pastTop with
          | .stuck => match expands s x o with
            | some n => n
            | none => (oneDrop s.court x).elim .stuck fun y => .one .drop y true o
          | n => n

def helped (G : Gift) (A : Module) (f : FnId) : Help :=
  match A.body? f with
  | some bs => match bs[0]? with
    | some b =>
      let rows : Array (Array (List Note)) := if G.on then bs.mapIdx fun i k =>
          let ns := G.bk.getD i []
          (k.insts.toList.zipIdx.foldl (fun (r : Array (List Note) × List Note) p => let ns := over G.S A f p.1 p.2 r.2; (r.1.push ns, ns)) (#[ns], ns)).1
        else #[]
      let at_ := fun (h : Half) => if G.on && h.fn == f then ((rows[h.blk]?).bind (·[h.pos]?)).getD [] else []
      ⟨fun x => if G.ks.isEmpty && !G.on then [] else lent A.tab.types f b G.ks x.top ++ handed A.tab x.top (at_ x.top), at_⟩
    | none => {}
  | none => {}

def stirs (h : Half) : Bool := decide (0 < h.pos) && match h.body[h.blk]? with
  | some b => match b.insts[h.pos - 1]? with | some i => !(i.op == .slot || i.op == .load || i.op.pure) | none => false
  | none => false

def lost (T : Types) (help : Help) (x : Sit) : Bool :=
  stirs x.top && (help.more x.toCfg).any fun k => k.val.isSome && let p := norm T x.tab 8 k.place; !(x.facts.any fun q => q.val.isSome && q.ty == k.ty && q.place.same p)

def effort : Nat := 24000000

def trail (help : Help) (s : Arms.Plan) : Nat → Memo → Alone → Sit → Bool → Bool → Bool → Except Why (Memo × Script)
  | 0, _, _, _, _, _, _ => .error .limit
  | n + 1, m, w, x, mid, i, o =>
    if m.used ≥ s.opts.steps || m.work ≥ effort then .error .limit else
    let m := { m with used := m.used + 1, work := m.work + x.facts.length }
    match if i && o && lost s.J.A.tab.types help x then .land .cut x else next s x mid i o with
    | .one wrap y i o => (trail help s n m (w.move x.toCfg y.toCfg) y mid i o).map fun r => (r.1, wrap r.2)
    | .past top wrap y =>
      let key := if top then standing x.top x.low else standing x.out []
      let laps := if top then w.top else w.out
      if laps.count key > s.opts.laps then .error (apart x.toCfg s!"a loop of the {if top then "input" else "output"} that the other side does not walk")
      else
        let w := w.move x.toCfg y.toCfg
        let w := if top then { w with top := key :: laps } else { w with out := key :: laps }
        (trail help s n m w y false (i || top) (o || !top)).map fun r => (r.1, wrap r.2)
    | .two wrap y z => do
      let mid := Arms.turns s x.toCfg mid o
      let r ← trail help s n m w y mid i o
      let q ← trail help s n r.1 w z mid i o
      return (q.1, wrap r.2 q.2)
    | .done t => .ok (m, t)
    | .land wrap y => let r := arrive help s.toSetup s.soft s.manner.keen m y s.manner.many; .ok (r.1, wrap r.2)
    | .stuck => .error (apart x.toCfg "no step fits")

def settle (s : Arms.Plan) (help : Help) : Nat → Memo → Except Why Memo
  | 0, _ => .error .limit
  | n + 1, m => match m.todo with
    | [] => .ok m
    | k :: rest => match m.places[k]? with
      | some (d, none) => match d.place.open_ s.J.home s.homeB with
        | some x => do
          let r ← trail help s s.opts.steps { m with todo := rest } {} ⟨x, d.facts ++ help.more x⟩ false false false
          let places := match r.1.places[k]? with
            | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
            | none => r.1.places
          settle s help n { r.1 with places := places }
        | none => .error (.search 0 "a place has no body")
      | _ => settle s help n { m with todo := rest }

def seekIn (kit : Kit) (opts : Options) (help : Help) (manner : Arms.Manner) (A B : Module) (f : FnId) : Except Why Cert :=
  (Arms.ready kit opts manner false A B f).bind fun p =>
    (settle p.1 help opts.rounds (arrive help p.1.toSetup p.1.soft p.1.manner.keen {} ⟨p.2, []⟩).1).bind fun m =>
      match m.places.toList.mapM fun p => p.2.map (p.1, ·) with
      | some l => .ok ⟨Arms.missing A B f, p.2.top.pick, l.toArray⟩
      | none => .error (.search 0 "a place has no script")

def tries (kit : Kit) (opts : Options) (help : Help) (A B : Module) (f : FnId) (first : Why) : List Arms.Manner → Except Why Cert
  | [] => .error first
  | m :: ms => match seekIn kit opts help m A B f with
    | .ok c => .ok c
    | .error _ => tries kit opts help A B f first ms

def plain (A : Module) (f : FnId) : Bool := (A.body? f).any fun b => b.size == 1 && b.toList.all fun k => k.insts.toList.all fun i => !i.op.calls

def straight (kit : Kit) (opts : Options) (A B : Module) (f : FnId) : Option (Except Why Cert) :=
  match Arms.ready kit opts {} false A B f with
  | .ok p => match (raw p.2).open_ p.1.J.home p.1.homeB with
    | some x => match trail (helped (gift A B f) A f) p.1 400 {} {} ⟨x, (helped (gift A B f) A f).more x⟩ false false false with
      | .ok r => if r.1.places.isEmpty then some (.ok ⟨Arms.missing A B f, p.2.top.pick, #[(⟨raw p.2, []⟩, r.2)]⟩) else none
      | .error w => some (.error w)
    | none => some (.error (.search 0 "a place has no body"))
  | .error w => some (.error w)

def weight (M : Module) (f : FnId) : Nat := ((M.body? f).getD #[]).foldl (fun n b => n + b.insts.size + 1) 1

def frugal (opts : Options) (n : Nat) : Options := { opts with steps := min opts.steps (2000 + 40 * n) }

def orders (n : Nat) : List Arms.Manner :=
  if n ≤ 4000 then [{ keen := true, thru := true }, { many := 4 }, { keen := true, thru := true, many := 4 }, { far := true, over := true, many := 4 }] else []

def spentOn (n : Nat) : Why → Why
  | .search b m => .search b s!"{m}; ways to search tried: {2 * ((orders n).length + 1)}"
  | w => w

def crowd : Nat := 2000000

def slotsIn (M : Module) (f : FnId) : Nat := ((M.block? f 0).map fun b => b.insts.foldl (fun n i => if i.op == .slot then n + 1 else n) 0).getD 0

def crowded (A : Module) (f : FnId) (n : Nat) : Bool := decide (4 * crowd < slotsIn A f * n) || decide (crowd < (privates A f).length * n)

def seek (kit : Kit) (opts : Options) (A B : Module) (f : FnId) : Except Why Cert :=
  let n := weight A f + weight B f
  if crowded A f n then .error (.search 0 "too many private slots in a function of this size") else
  match if plain A f && plain B f then straight kit opts A B f else none with
  | some r => r
  | none =>
  let help := helped (gift A B f) A f
  let opts := frugal opts n
  let lean := { kit with sures := Arms.sures }
  match seekIn lean opts help {} A B f with
  | .ok c => .ok c
  | .error w => match tries lean opts help A B f w (orders n) with
    | .ok c => .ok c
    | .error w => (tries kit opts help A B f w ({} :: orders n)).mapError (spentOn n)

end Ir.Opt.Load
