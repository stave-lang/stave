import IrKit
set_option autoImplicit false

namespace Ir.Calls

structure Copy where
  fn : FnId
  rows : Std.TreeMap Nat Nat := ∅
  base : Nat := 0

structure Plan where
  copies : Array Copy
  seen : Std.TreeMap Nat Unit := ∅
  lost : Option (Bid × String) := none

structure Here where
  copy : Nat
  fn : FnId
  blk : Bid := 0
  pos : Nat := 0

structure Walker where
  top : Here
  low : List Here := []
  blk : Bid := 0
  pos : Nat := 0

def rowKey (b : Bid) (p : Nat) : Nat := b * 4294967296 + p

def codeOf (bs : Array Block) (b : Bid) (p : Nat) : Option (Inst ⊕ Term) :=
  (bs[b]?).map fun k => match k.insts[p]? with | some i => .inl i | none => .inr k.term

def Here.next (h : Here) : Here := { h with pos := h.pos + 1 }
def Here.to (h : Here) (b : Bid) : Here := { h with blk := b, pos := 0 }

def Plan.enter (p : Plan) (h : Here) (q : FnId) : Plan × Here :=
  let id := p.copies.size
  let k := rowKey h.blk h.pos
  ({ p with copies := (p.copies.modify h.copy fun c => { c with rows := c.rows.insert k id }).push { fn := q } }, { copy := id, fn := q })

def Plan.reach (p : Plan) (l : List Walker) : Plan × List Walker :=
  l.foldl (fun r w => if r.1.seen.contains w.blk then r else ({ r.1 with seen := r.1.seen.insert w.blk () }, w :: r.2)) (p, [])

def Plan.lose (A : Module) (out : Array Block) (p : Plan) (w : Walker) : Plan :=
  match p.lost with
  | some _ => p
  | none =>
    let top := Seek.spotAt w.top.fn w.top.blk w.top.pos ((A.body? w.top.fn).bind (codeOf · w.top.blk w.top.pos))
    { p with lost := some (w.blk, s!"input {top}, output {Seek.spotAt ((p.copies[0]?.map (·.fn)).getD 0) w.blk w.pos (codeOf out w.blk w.pos)}") }

def Plan.walk (A : Module) (out : Array Block) : Nat → Plan → List Walker → Plan
  | 0, p, _ => p
  | _ + 1, p, [] => p
  | n + 1, p, w :: todo =>
    let skip := fun _ : Unit => Plan.walk A out n (p.lose A out w) todo
    match (A.body? w.top.fn).bind (codeOf · w.top.blk w.top.pos), codeOf out w.blk w.pos with
    | some (.inl a), some c =>
      let open_ := fun _ : Unit => match a.op with
        | .call q => let r := p.enter w.top q; Plan.walk A out n r.1 ({ w with top := r.2, low := w.top.next :: w.low } :: todo)
        | _ => skip ()
      if a.op = .slot then Plan.walk A out n p ({ w with top := w.top.next } :: todo) else
      match c with
      | .inl b =>
        if b.op = .slot then Plan.walk A out n p ({ w with pos := w.pos + 1 } :: todo)
        else if a.op = b.op then Plan.walk A out n p ({ w with top := w.top.next, pos := w.pos + 1 } :: todo)
        else open_ ()
      | .inr _ => open_ ()
    | some (.inr (.ret _)), some (.inr e) =>
      match w.low, e with
      | l :: ls, .br t => let r := p.reach [⟨l, ls, t.blk, 0⟩]; Plan.walk A out n r.1 (r.2 ++ todo)
      | l :: ls, _ => Plan.walk A out n p ({ w with top := l, low := ls } :: todo)
      | [], .ret _ => Plan.walk A out n p todo
      | _, _ => skip ()
    | some (.inr .unreachable), _ => Plan.walk A out n p todo
    | some (.inr d), some (.inr e) =>
      let r := p.reach ((d.succs.zip e.succs).map fun s => ⟨w.top.to s.1, w.low, s.2, 0⟩)
      Plan.walk A out n r.1 (r.2 ++ todo)
    | some (.inr d), some (.inl b) =>
      if b.op = .slot then Plan.walk A out n p ({ w with pos := w.pos + 1 } :: todo) else
      match d, w.low with
      | .ret _, l :: ls => Plan.walk A out n p ({ w with top := l, low := ls } :: todo)
      | _, _ => skip ()
    | _, _ => skip ()

def ownSlots (A : Module) (f : FnId) : Nat := ((A.block? f 0).map fun b => (slotLays A.tab.types b).length).getD 0

def Plan.place (A : Module) : Nat → Plan → List Nat → Nat → Plan × Nat
  | 0, p, _, k => (p, k)
  | _ + 1, p, [], k => (p, k)
  | n + 1, p, i :: todo, k => match p.copies[i]? with
    | some c => Plan.place A n { p with copies := p.copies.set! i { c with base := k } } (c.rows.values ++ todo) (k + ownSlots A c.fn)
    | none => Plan.place A n p todo k

def Plan.missed (A : Module) (p : Plan) : Plan :=
  match p.copies[0]? with
  | none => p
  | some c => ((A.body? c.fn).getD #[]).toList.zipIdx.foldl (init := p) fun p (b, i) =>
      b.insts.toList.zipIdx.foldl (init := p) fun p (a, j) => match a.op with
        | .call q => if ownSlots A q = 0 || c.rows.contains (rowKey i j) then p else (p.enter ⟨0, c.fn, i, j⟩ q).1
        | _ => p

def plan (A : Module) (f : FnId) (out : Array Block) (slots : Nat) : Plan × Nat :=
  let size := out.foldl (fun n b => n + b.insts.size + 1) 0
  let p := Plan.walk A out (64 * size + 100000) { copies := #[{ fn := f }], seen := (∅ : Std.TreeMap Nat Unit).insert 0 () } [{ top := { copy := 0, fn := f } }]
  let r := Plan.place A (p.copies.size + 1) p [0] 0
  if r.2 < slots then
    let p := p.missed A
    Plan.place A (p.copies.size + 1) p [0] 0
  else r

def Plan.copyAt (p : Plan) (low : List Half) : Option Copy :=
  low.reverse.foldlM (init := p.copies[0]?.getD { fn := 0 }) fun c h => (c.rows[rowKey h.blk (h.pos - 1)]?).bind (p.copies[·]?)

def Plan.opened (p : Plan) (h : Half) (low : List Half) : Option Copy :=
  (p.copyAt low).bind fun c => (c.rows[rowKey h.blk h.pos]?).bind (p.copies[·]?)

def Plan.homes (p : Plan) : List FnId :=
  (p.copies.toList.drop 1 |>.foldl (fun (s : Std.TreeMap Nat Unit) c => s.insert c.fn ()) ∅).keys

end Ir.Calls
