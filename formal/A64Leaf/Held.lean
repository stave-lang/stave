import A64Leaf.Facts
import A64Leaf.Check

set_option autoImplicit false

namespace A64Leaf

abbrev Consts := List (Fin 31 × BitVec 64)

def withHeld (hs : Consts) (regs : Fin 31 → SymExpr) : Fin 31 → SymExpr := fun i =>
  match hs.find? (·.1 == i) with
  | some p => .const p.2
  | none => regs i

def RegsHold (hs : Consts) (a : A64.State) : Prop := ∀ p ∈ hs, a.gprs p.1 = p.2

theorem withHeld_ok {hs : Consts} {regs : Fin 31 → SymExpr} {ρ : SymEnv} {a : A64.State} (h : RegsHold hs a)
    (hr : ∀ i : Fin 31, a.gprs i = evalSymExpr ρ (regs i)) (i : Fin 31) :
    a.gprs i = evalSymExpr ρ (withHeld hs regs i) := by
  unfold withHeld
  split
  · rename_i p hp
    have h1 := h p (List.mem_of_find?_eq_some hp)
    have h2 : p.1 = i := by simpa using List.find?_some hp
    rw [← h2, h1]
    rfl
  · exact hr i

structure Known where
  facts : Facts.Table
  held : List (Ir.Bid × Consts)
  ret : A64.Reg := 0#5

def factsAt (k : Known) (b : Ir.Bid) : List SymCond := if b = 0 then [] else k.facts.at b

def heldAt (k : Known) (b : Ir.Bid) : Consts := if b = 0 then [] else (k.held.lookup b).getD []

def Known.Holds (k : Known) (b : Ir.Bid) (e : Ir.Env) (a : A64.State) : Prop :=
  FactsHold (factsAt k b) e ∧ RegsHold (heldAt k b) a

theorem Known.entry (k : Known) (e : Ir.Env) (a : A64.State) : k.Holds 0 e a :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

namespace Held

def free (cs : CutSpec) (i : Fin 31) : Bool :=
  (i.val < 19 || (slotOf cs.saved i.val).isSome) && cs.bindings.all fun b =>
    match b.place with
    | .reg r => r.toNat != i.val
    | _ => true

def constsAt (cs : CutSpec) (regs : Fin 31 → SymExpr) : Consts :=
  (List.finRange 31).filterMap fun i =>
    if free cs i then
      match regs i with
      | .const v => some (i, v)
      | _ => none
    else none

def start (fm : FrameMode) (cs : CutSpec) (hs : Consts) : SymState :=
  { regs := withHeld hs fun i =>
      match fm with
      | .frameless => .var (20000 + i.val)
      | .leafFrame _ _ => if i.val == 29 then .var 10001 else if i.val == 30 then .var 10002 else .var (20000 + i.val)
    sp := match fm with
      | .frameless => .var 10000
      | .leafFrame locals hls => symAddrOffset (.var 10000) (BitVec.ofInt 64 (-(16 + locals : Nat)))
    pc := cs.pc
    flags := { n := .cmp .ne .x (.var 30000) (.const 0#64)
               z := .cmp .ne .x (.var 30001) (.const 0#64)
               c := .cmp .ne .x (.var 30002) (.const 0#64)
               v := .cmp .ne .x (.var 30003) (.const 0#64) }
    memId := 0, writes := startWrites fm 10000 10001 cs, reads := [], path := .tt, steps := 0 }

def begin (c : Code) (fm : FrameMode) (after : BitVec 64) (cs : CutSpec) (hs : Consts) : SymState :=
  let s := start fm cs hs
  if cs.blk == 0 && fm != .frameless && after != cs.pc then
    match runPrologueSpills c fm 10000 10001 (entryReg cs.saved) cs.pc 16 { s with pc := after } with
    | .ok s' => { s' with steps := 0, reads := [] }
    | .error _ => s
  else s

def next (cfg : CheckConfig) (c : Code) (tenv : TrapEnv) (fm : FrameMode) (cuts : List CutSpec) (after : BitVec 64)
    (cs : CutSpec) (hs : Consts) : List (CutSpec × Consts) :=
  match runA64Paths cfg c tenv fm 10000 10001 (entryReg cs.saved) cuts cs.blk cfg.maxBlockSteps
      (begin c fm after cs hs) true with
  | .error _ => []
  | .ok outs => outs.filterMap fun o =>
    match o.end_ with
    | .atCut t => some (t, constsAt t o.state.regs)
    | _ => none

def merge (held : List (Ir.Bid × Consts)) (t : CutSpec) (new : Consts) : Option (List (Ir.Bid × Consts)) :=
  if t.blk == 0 then none
  else
    match held.lookup t.blk with
    | none => some ((t.blk, new) :: held)
    | some old =>
      let both := old.filter new.contains
      if both.length == old.length then none
      else some ((t.blk, both) :: held.filter (·.1 != t.blk))

def flow (step : CutSpec → Consts → List (CutSpec × Consts)) :
    Nat → List CutSpec → List (Ir.Bid × Consts) → List (Ir.Bid × Consts)
  | 0, _, _ => []
  | _, [], held => held
  | n + 1, cs :: todo, held =>
    let (held, todo) := (step cs ((held.lookup cs.blk).getD [])).foldl (fun (held, todo) (t, new) =>
      match merge held t new with
      | none => (held, todo)
      | some held => (held, t :: todo)) (held, todo)
    flow step n todo held

def infer (cfg : CheckConfig) (c : Code) (tenv : TrapEnv) (fm : FrameMode) (cuts : List CutSpec) (after : BitVec 64) :
    List (Ir.Bid × Consts) :=
  flow (next cfg c tenv fm cuts after) (8 * cuts.length) (cuts.take 1) []

end Held

end A64Leaf
