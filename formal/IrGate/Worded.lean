import IrGate.House
import IrMem.SlotAct
import IrMem.WordPlan
set_option autoImplicit false

namespace Ir

def Fixed.only (F : Fixed) (P : Opt.Word.Plan) : Fixed := { F with fnAt := fun a => (F.fnAt a).filter P.isOpen }

namespace Linux

inductive Glance | text (a : Word) | range (a : Word) (n : Nat) deriving DecidableEq, Repr

def callMay (nr : Nat) (a : Nat → Word) : List Glance :=
  match nr with
  | 0 | 17 | 217 | 1 | 18 => [.range (a 2) (a 3).toNat]
  | 318 => [.range (a 1) (a 2).toNat]
  | 267 => [.text (a 2), .range (a 3) (a 4).toNat]
  | 257 | 263 | 258 | 280 => [.text (a 2)]
  | 80 | 319 | 59 => [.text (a 1)]
  | 316 => [.text (a 2), .text (a 4)]
  | 5 => [.range (a 2) 144]
  | 11 | 25 => [.range (a 1) (pages (a 2).toNat)]
  | 228 => [.range (a 2) 16]
  | 13 => [.range (a 3) 32]
  | 14 => [.range (a 3) 8]
  | 131 => [.range (a 2) 24]
  | 204 => [.range (a 3) (a 2).toNat]
  | 293 => [.range (a 1) 8]
  | 61 => [.range (a 2) 4]
  | 271 => [.range (a 1) (8 * (a 2).toNat)]
  | _ => []

def may (o : Ask) (as : List Val) : List Glance :=
  let a := fun k => (as.getD k (.int 0)).word
  match o with
  | .extern _ => []
  | .sys o => if isCall o then callMay (a 0).toNat a else match o with
    | .atomicLoadU32 | .atomicXchgU32 | .atomicAddU32 | .atomicCasU32 => [.range (a 0) 4]
    | .atomicLoadU64 | .atomicXchgU64 | .atomicAddU64 | .atomicCasU64 => [.range (a 0) 8]
    | _ => []

end Linux

namespace Gate.Worded

open Ir.Linux (Glance)

def hits (w a : Word) (n : Nat) : Bool := (List.range 4).any fun i => decide ((w + BitVec.ofNat 64 i - a).toNat < n)

def hits.quick (w a : Word) (n : Nat) : Bool :=
  if w.toNat < near ∧ a.toNat < near ∧ n < near then decide (0 < n) && decide (a.toNat < w.toNat + 4) && decide (w.toNat < a.toNat + n)
  else (List.range 4).any fun i => decide ((w + BitVec.ofNat 64 i - a).toNat < n)

@[csimp] theorem hits_quick : @hits = @hits.quick := by
  funext w a n
  unfold hits.quick
  split
  · rename_i h
    unfold near at h
    have e : ∀ i < 4, (w + BitVec.ofNat 64 i - a).toNat < n ↔ a.toNat ≤ w.toNat + i ∧ w.toNat + i < a.toNat + n := fun i hi => by
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [Bool.eq_iff_iff]
    simp only [hits, List.any_eq_true, List.mem_range, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · rintro ⟨i, hi, k⟩
      have := (e i hi).mp k
      omega
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨a.toNat - w.toNat, by omega, (e _ (by omega)).mpr (by omega)⟩
  · rfl

def textMiss (w : Word) (m : Mem) : Nat → Word → Bool
  | 0, _ => false
  | n + 1, a => !hits w a 1 && (m.byte a == some 0 || textMiss w m n (a + 1))

def glanceMiss (w : Word) (m : Mem) : Glance → Bool
  | .text a => textMiss w m 65536 a
  | .range a n => !hits w a n

def touches : Op → Bool
  | .load | .store | .storeStream | .threadBlock | .copyBytes | .fillBytes | .vecMem _ => true
  | _ => false

def touched (T : Tables) (thread : Word) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val) : List (Word × Nat) :=
  let a := (as.getD 0 (.int 0)).word
  let n := (as.getD 2 (.int 0)).toInt.toNat
  match op with
  | .load => [(a, (T.types.lay (ty.getD 0)).size)]
  | .store | .storeStream => [(a, (T.types.lay (T.types.pointee ((tys.getD 0 none).getD 0))).size)]
  | .threadBlock => if T.selfThread then [(thread, (T.types.lay (ty.getD 0)).size)] else []
  | .copyBytes => [(a, n), ((as.getD 1 (.int 0)).word, n)]
  | .fillBytes => [(a, n)]
  | .vecMem o => match vecPlan T.types o ty tys as with
    | some p => p.at_.filterMap (·.map (·, p.lane))
    | none => []
  | _ => []

theorem touched_none {T : Tables} {thread : Word} {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} (h : touches op = false) : touched T thread op ty tys as = [] := by
  cases op <;> first | rfl | cases h

def seat (T : Tables) (m : Mem) (t : Ty) : Val :=
  if T.selfThread then T.types.load t (m.raw m.thread fun _ => 0) else (T.types.key t).val m.thread.toNat

def seated (T : Tables) (w : Word) (m : Mem) (t : Ty) : Bool :=
  !T.selfThread || ((m.reach m.thread (T.types.lay t).size false).isNone && !hits w m.thread (T.types.lay t).size &&
    (List.range (T.types.lay t).size).all fun i => (m.byte (m.thread + BitVec.ofNat 64 i)).isSome)

def lone (sh : Opt.Word.Shape) : Bool := sh.ptr != sh.param.1 && sh.mids.all fun i => i.args.all (· != .val sh.param.1)

def standsAt (F : Fixed) (T : Tables) (sh : Opt.Word.Shape) (w : Word) (m : Mem) : Bool :=
  (m.reach w 4 true).isNone && seated T w m (sh.first.ty.getD 0) && sh.addr F T (seat T m (sh.first.ty.getD 0)) (.int 0) == w

def showsAt (F : Fixed) (T : Tables) (gt : Opt.Word.Getter) (w : Word) (m : Mem) : Bool :=
  (m.reach w 4 false).isNone && seated T w m (gt.first.ty.getD 0) && gt.addr F T (seat T m (gt.first.ty.getD 0)) == w

def isIndirect (op : Op) : Bool := match op with | .callInd | .callOnStack => true | _ => false

inductive Fault | place | touch | given | glance (g : Glance) | enter (q : FnId) deriving DecidableEq, Repr

structure Look where
  fixed : Fixed
  M : Module
  plan : Opt.Word.Plan
  num : Nat → Nat
  word : Word

def Look.stands (L : Look) (m : Mem) : List Fault :=
  let F := L.fixed.only L.plan
  if standsAt F L.M.tab L.plan.shape L.word m && (match L.plan.get with | some (_, gt) => showsAt F L.M.tab gt L.word m | none => true) then [] else [.place]

def Look.asks (L : Look) (m : Mem) (o : Sys) (as : List Val) : List Fault :=
  (if as.any fun a => (match a with | .int z => [BitVec.ofInt 64 z] | a => Val.places a).any (hits L.word · 1) then [.given] else []) ++
    (if decide (L.word.toNat + 4 ≤ 2 ^ 64) && (m.reach L.word 4 false).isNone then [] else [.place]) ++
    ((Linux.may (.sys o) (Linux.numbered L.num (.sys o) as)).filter (!glanceMiss L.word m ·)).map .glance

def Look.inst (L : Look) (m : Mem) (fr : Frame) (i : Inst) : List Fault :=
  let as := fun (_ : Unit) => i.args.map (opnd L.fixed L.M.tab fr.env)
  (if isIndirect i.op then match act L.fixed L.M.tab m (fun _ => 0) i.op i.ty i.tys (as ()) with
    | .call q _ _ => if L.plan.isOpen q then [] else [.enter q]
    | _ => []
  else []) ++
  if L.plan.strong fr.fn i || (L.plan.call? i).isSome then [] else
    (if !touches i.op || (touched L.M.tab m.thread i.op i.ty i.tys (as ())).all (fun p => !hits L.word p.1 p.2) then [] else [.touch]) ++
      match i.op with | .sys o => L.asks m o (as ()) | _ => []

def Look.term (L : Look) (fr : Frame) (e : Term) : List Fault :=
  match e with
  | .ret _ => if L.plan.isFree fr.fn || fr.slots.all (fun r => !hits L.word r.base r.size) then [] else [.touch]
  | _ => []

def Look.faults (L : Look) (stop : FnId → Bool) (s : State) : List Fault :=
  match s.frames with
  | [] => []
  | fr :: _ => (if stop fr.fn then L.stands s.mem else []) ++ match L.M.block? fr.fn fr.blk with
    | none => []
    | some b => match b.insts[fr.pos]? with
      | some i => L.inst s.mem fr i
      | none => L.term fr b.term

def find (F : Fixed) (M : Module) (P : Opt.Word.Plan) (stop : FnId → Bool) (s : State) : Option Word :=
  match s.frames with
  | [] => none
  | fr :: _ => if stop fr.fn then some (P.shape.addr F M.tab (seat M.tab s.mem (P.shape.first.ty.getD 0)) (.int 0)) else none

def able (M : Module) (P : Opt.Word.Plan) : Option String :=
  if !Opt.Slot.snug M.tab.types then some "a type reads past its size"
  else if !lone P.shape then some "the place of the store depends on what it stores"
  else none

end Gate.Worded

namespace Gate

open Worded (Look Fault)

structure Wording where
  look : Look
  stops : Array Bool
  states : Nat := 0
  steps : Nat := 0
  asks : Nat := 0
  indirect : Nat := 0
  found : List String := []

def Wording.stopsOf (M : Module) (P : Opt.Word.Plan) : Array Bool := (Array.range M.fns.size).map (Opt.Word.sited P M)

def Wording.new (F : Fixed) (M : Module) (P : Opt.Word.Plan) (num : Nat → Nat) (stops : Array Bool) (w : Word) : Wording := { look := ⟨F, M, P, num, w⟩, stops }

def Wording.say (M : Module) (here : String) (writes : Bool) : Fault → String
  | .place => s!"the word of the call-site store is not where the store puts it: {here}"
  | .touch => if writes then s!"the word of the call-site store is written under another name: {here}" else s!"the word of the call-site store is read under another name: {here}"
  | .given => s!"the outside gets the place of the word of the call-site store: {here}"
  | .glance (.text _) => s!"the outside may use the word of the call-site store: a text that goes on to it, {here}"
  | .glance (.range _ n) => s!"the outside may use the word of the call-site store: {n} bytes, {here}"
  | .enter q => s!"an indirect call enters a function whose address the text never takes: {pathIn M q}, {here}"

def Wording.writes (L : Look) (fr : Frame) (m : Mem) (i : Inst) : Bool :=
  match i.op with
  | .store | .storeStream | .fillBytes => true
  | .copyBytes => (Worded.touched L.M.tab m.thread i.op i.ty i.tys (i.args.map (opnd L.fixed L.M.tab fr.env))).head?.any fun p => Worded.hits L.word p.1 p.2
  | .vecMem o => !o.loads
  | _ => false

def Wording.next (h : Wording) (s : State) : Wording :=
  match s.frames with
  | [] => h
  | fr :: _ =>
    let L := h.look
    let stop := h.stops.getD fr.fn false
    let i := (L.M.block? fr.fn fr.blk).bind (·.insts[fr.pos]?)
    let free := match i with | some i => L.plan.strong fr.fn i || (L.plan.call? i).isSome | none => L.plan.isFree fr.fn
    let op := i.map (·.op)
    let h := { h with
      states := h.states + (if stop then 1 else 0), steps := h.steps + (if free then 0 else 1)
      asks := h.asks + (if !free && (match op with | some (.sys _) => true | _ => false) then 1 else 0)
      indirect := h.indirect + (if op.any Worded.isIndirect then 1 else 0) }
    match L.faults (h.stops.getD · false) s with
    | [] => h
    | l =>
      let here := s!"in b{fr.blk}.{fr.pos} of {pathIn L.M fr.fn}"
      let writes := match i with | some i => Wording.writes L fr s.mem i | none => true
      { h with found := l.foldl (fun out x => let t := Wording.say L.M here writes x; if out.contains t || out.length ≥ 100 then out else out ++ [t]) h.found }

def Wording.told (h : Wording) : List String := h.found ++
  [s!"worded: {h.states} states that need the word in its place, {h.steps} steps that may not touch it, {h.asks} of them questions, {h.indirect} indirect calls, {h.found.length} found"]

def Wording.idle (why : String) : String := s!"worded: 0 states that need the word in its place, 0 steps that may not touch it, 0 of them questions, 0 indirect calls, 0 found, {why}"

end Gate

end Ir
