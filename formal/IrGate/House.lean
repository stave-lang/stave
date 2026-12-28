import IrMem.Goals
import IrRun
set_option autoImplicit false

namespace Ir.Gate

structure Housing.Loan where
  depth : Nat
  base : Word
  size : Nat
  fn : FnId
  param : Nat

structure Housing.Shut where
  depth : Nat
  region : Region
  fn : FnId
  slot : Nat
  names : List Vid

inductive Housing.Turn | stay | call | ret (gone : List Region) | ask deriving DecidableEq

structure Housing where
  guard : Array (Option (List (Nat × Vid × Nat)))
  shuts : Array (Option (List (Nat × List Vid)))
  depth : Nat := 0
  turn : Housing.Turn := .call
  loans : List Housing.Loan := []
  closed : List Housing.Shut := []
  asked : List (Housing.Shut × Cells) := []
  asker : FnId := 0
  entries : Nat := 0
  slots : Nat := 0
  beside : Nat := 0
  asks : Nat := 0
  ranges : Nat := 0
  found : List String := []

def Housing.new (M : Module) : Housing := { guard := Array.replicate M.fns.size none, shuts := Array.replicate M.fns.size none }

def Housing.guardOf (M : Module) (q : FnId) : List (Nat × Vid × Nat) :=
  (((M.block? q 0).map (·.params)).getD []).zipIdx.filterMap fun (p, k) => match M.tab.types.key p.2 with
    | .ref _ u => if M.tab.types.wide u || !Opt.guarded M q k then none else some (k, p.1, (M.tab.types.lay u).size)
    | _ => none

def Housing.shutOf (M : Module) (q : FnId) : List (Nat × List Vid) :=
  match M.body? q with
  | some bs => (Opt.privates M q).filterMap fun k => (bs[0]?.bind (·.insts[k]?)).bind fun i => i.res.map fun r => (k, Opt.reach bs r)
  | none => []

def Housing.say (h : Housing) (l : String) : Housing :=
  if h.found.contains l || h.found.length ≥ 100 then h else { h with found := h.found ++ [l] }

def pathIn (M : Module) (f : FnId) : String := ((M.head? f).map (·.path)).getD "?"

def Housing.lost (M : Module) (h : Housing) (e : Housing.Loan) (why : String) : Housing :=
  h.say s!"a reference without its place: {pathIn M e.fn} parameter {e.param}, {why}"

def Housing.enter (M : Module) (h : Housing) (fr : Frame) (m : Mem) : Housing :=
  let gs := match h.guard.getD fr.fn none with | some g => g | none => guardOf M fr.fn
  let zs := match h.shuts.getD fr.fn none with | some z => z | none => shutOf M fr.fn
  let depth := h.depth + 1
  let ls : List Housing.Loan := gs.map fun (k, v, n) => ⟨depth, (fr.env.val v).word, n, fr.fn, k⟩
  let cs : List Housing.Shut := zs.filterMap fun (k, l) => (fr.slots[k]?).map fun r => ⟨depth, r, fr.fn, k, l⟩
  let h := { h with
    guard := h.guard.setIfInBounds fr.fn (some gs), shuts := h.shuts.setIfInBounds fr.fn (some zs)
    depth, loans := ls ++ h.loans, closed := cs ++ h.closed, entries := h.entries + ls.length, slots := h.slots + cs.length }
  ls.foldl (fun h e => if (m.reach e.base e.size false).isSome then h.lost M e "when it is entered" else h) h

def Housing.leave (M : Module) (h : Housing) (gone : List Region) : Housing :=
  let depth := h.depth - 1
  let h := { h with depth, loans := h.loans.dropWhile (·.depth > depth), closed := h.closed.dropWhile (·.depth > depth) }
  h.loans.foldl (fun h e => if e.size != 0 && gone.any (·.has e.base e.size) then h.lost M e "after a return" else h) h

mutual
def Val.places : Val → List Word
  | .addr a | .fat a _ | .code _ a => [a]
  | .agg vs | .enm _ vs => Val.placesAll vs
  | _ => []

def Val.placesAll : List Val → List Word
  | [] => []
  | v :: vs => Val.places v ++ Val.placesAll vs
end

def Housing.touch (F : Fixed) (M : Module) (h : Housing) (fr : Frame) (m : Mem) (i : Inst) : Housing :=
  if h.closed.isEmpty then h else
  let own := fun (z : Housing.Shut) => z.depth == h.depth && i.args.any fun a => Opt.names a z.names
  let as := i.args.map (opnd F M.tab fr.env)
  let outside := match i.op with
    | .sys _ => true
    | .call q => (M.body? q).isNone
    | .callInd => match act F M.tab m (fun _ => 0) i.op i.ty i.tys as with | .call q _ _ => (M.body? q).isNone | _ => false
    | _ => false
  let ws := as.flatMap fun a => match a with
    | .int z => if outside && z > 0 then [BitVec.ofInt 64 z] else []
    | a => Val.places a
  if ws.isEmpty && !outside then h else
  let hit := h.closed.filter fun z => ws.any (z.region.has · 1) && !own z
  let here := s!"in b{fr.blk}.{fr.pos} of {pathIn M fr.fn}"
  let named := fun (z : Housing.Shut) => s!"slot {z.slot} of {pathIn M z.fn}"
  let h := { h with beside := h.beside + 1 }
  if outside then
    let h := hit.foldl (fun h z => h.say s!"the outside gets a place in a private slot: {named z}, {here}") h
    { h with asks := h.asks + 1, asked := (h.closed.filter (!own ·)).map fun z => (z, m.cells z.region.base z.region.size) }
  else if hit.isEmpty then h else
    let fill : Raw := fun _ => 0
    match act F M.tab (m.close (hit.map (·.region))) fill i.op i.ty i.tys as, act F M.tab m fill i.op i.ty i.tys as with
    | .wrong _, .wrong _ => h
    | .wrong _, _ => hit.foldl (fun h z => h.say s!"a private slot is touched by another name: {named z}, {here}") h
    | _, _ => h

def Housing.next (F : Fixed) (M : Module) (h : Housing) (s : State) : Housing :=
  match s.frames with
  | [] => h
  | fr :: _ =>
    let h := h.asked.foldl (fun h (z, cs) =>
      if z.region ∈ s.mem.live && s.mem.cells z.region.base z.region.size == cs then h
      else h.say s!"the outside changed a private slot: slot {z.slot} of {pathIn M z.fn}") h
    let h := { h with asked := [] }
    let h := match h.turn with
      | .stay => h
      | .ret gone => h.leave M gone
      | .ask => h.loans.foldl (fun (h : Housing) (e : Housing.Loan) => if (s.mem.reach e.base e.size false).isSome then h.lost M e "after an answer of the outside" else h) h
      | .call => if fr.blk == 0 && fr.pos == 0 then h.enter M fr s.mem else h
    match M.block? fr.fn fr.blk with
    | none => { h with turn := .stay }
    | some b => match b.insts[fr.pos]? with
      | none => { h with turn := match b.term with | .ret _ => .ret fr.slots | _ => .stay }
      | some i =>
        let h := if i.op == .slot then h else h.touch F M fr s.mem i
        { h with asker := fr.fn, turn := match i.op with
          | .call _ | .callInd | .cpuInit | .callOnStack => .call
          | .sys _ => .ask
          | _ => .stay }

def spans (live : List Region) (paged : Bool) : List (Nat × Nat) := live.map fun r =>
  let hi := r.base.toNat + r.size
  if paged then (r.base.toNat / 4096 * 4096, (hi + 4095) / 4096 * 4096) else (r.base.toNat, hi)

def covered (l : List (Nat × Nat)) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, lo, hi => decide (hi ≤ lo) || match l.find? fun s => s.1 ≤ lo && lo < s.2 with
    | some s => covered l n s.2 hi
    | none => false

def Housing.reached (h : Housing) (m : Mem) (at_ : String) (paged : Bool) (a : Word) (n : Nat) (what : String) : Housing :=
  if n == 0 then h else
  let shut := h.asked.map (·.1.region)
  let free := m.live.filter (!shut.contains ·)
  let h := { h with ranges := h.ranges + 1 }
  if covered (spans free paged) (free.length + 1) a.toNat (a.toNat + n) && !(shut.any fun r => a.toNat < r.base.toNat + r.size && r.base.toNat < a.toNat + n) then h
  else h.say s!"the outside goes past the regions it may know: {what} {n} bytes, {at_}"

def Housing.answered (M : Module) (h : Housing) (o : Ask) (as : List Val) (m : Mem) (r : Reply) : Housing :=
  let at_ := s!"asked by {pathIn M h.asker}"
  let h := (Linux.claims o as r.ret r.seen).foldl (fun h c => h.reached m at_ false c.1 c.2.length "reads") h
  (r.does.foldl (fun (p : Housing × Mem) d => (match d with
    | .put a bs => p.1.reached p.2 at_ false a bs.length "writes"
    | .copy to src n => (p.1.reached p.2 at_ false src n "reads").reached p.2 at_ false to n "writes"
    | .unmap a n => p.1.reached p.2 at_ true a n "takes away"
    | .map _ _ | .thread _ => p.1, d.run p.2)) (h, m)).1

def Housing.told (h : Housing) : List String := h.found ++
  [s!"housed: {h.entries} references entered, {h.slots} private slots, {h.beside} steps beside one, {h.asks} questions beside one, {h.ranges} ranges of the outside, {h.found.length} found"]

end Ir.Gate
