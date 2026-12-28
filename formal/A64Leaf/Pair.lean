import X64Leaf.Pair
import A64Leaf.Held

set_option autoImplicit false

namespace A64Leaf

open X64Leaf.Pairs (plainE plusE pickE apart implied)

abbrev Canons := List (Nat × Bool × Nat)

def eqArgs (wd : A64.Width) (a : SymExpr) : SymExpr → SymExpr × SymExpr
  | .const z =>
    match a with
    | .bin .add wd' x (.const c) =>
      if wd' = wd then (x, .const (A64.State.maskWidth wd (z - c))) else (a, .const (A64.State.maskWidth wd z))
    | a => (a, .const (A64.State.maskWidth wd z))
  | b => (a, b)

def eqC (op : SymCmp) (wd : A64.Width) (a b : SymExpr) : SymCond :=
  match op with
  | .eq | .ne => .cmp op wd (eqArgs wd a b).1 (eqArgs wd a b).2
  | _ => .cmp op wd a b

mutual

def timesX : SymExpr → SymExpr
  | .bin .lsl .x a (.const k) => .bin .mul .x (timesX a) (.const (1#64 <<< (k.toNat % 64)))
  | .bin op wd a b => .bin op wd (timesX a) (timesX b)
  | .un op wd a => .un op wd (timesX a)
  | .extr wd a b lsb => .extr wd (timesX a) (timesX b) lsb
  | .ite c t f => .ite (timesC c) (timesX t) (timesX f)
  | .load mid mw s wd a => .load mid mw s wd (timesX a)
  | .const v => .const v
  | .var id => .var id

def timesC : SymCond → SymCond
  | .cmp op wd a b => eqC op wd (timesX a) (timesX b)
  | .addOv wd a b => .addOv wd (timesX a) (timesX b)
  | .subOv wd a b => .subOv wd (timesX a) (timesX b)
  | .addCarry wd a b => .addCarry wd (timesX a) (timesX b)
  | .subNoBorrow wd a b => .subNoBorrow wd (timesX a) (timesX b)
  | .mulOv s bits a b => .mulOv s bits (timesX a) (timesX b)
  | .bit wd e idx => .bit wd (timesX e) idx
  | .not c => .not (timesC c)
  | .and a b => .and (timesC a) (timesC b)
  | .or a b => .or (timesC a) (timesC b)
  | .tt => .tt
  | .ff => .ff

end

def timesE (ci : Canons) (e : SymExpr) : SymExpr := plainE ci (timesX (plusE ci e))

def same (ci : Canons) (x y : SymExpr) : Bool :=
  x == y || plainE ci x == plainE ci y || plusE ci x == plusE ci y || timesE ci x == timesE ci y

def noPair (ci : Canons) (a b : SymCond) : Bool := apart ci a b || apart ci (timesC a) (timesC b)

def lowBitsOf (mw : A64.MemWidth) (e : SymExpr) : SymExpr :=
  match mw with
  | .x => e
  | .w => .un (.zext 32) .x e
  | .h => .un (.zext 16) .x e
  | .b => .un (.zext 8) .x e

def alignWrite (ci : Canons) (a w : SymWrite) : SymWrite :=
  if a.mw == w.mw && same ci a.addr w.addr && same ci (lowBitsOf w.mw a.val) (lowBitsOf w.mw w.val) then
    { w with addr := a.addr, val := a.val }
  else w

def alignWrites (ci : Canons) : List SymWrite → List SymWrite → List SymWrite
  | a :: as, w :: ws => alignWrite ci a w :: alignWrites ci as ws
  | _, ws => ws

def alignReads (ci : Canons) (as rs : List SymRead) : List SymRead :=
  rs ++ as.filter (fun a => rs.any (fun r => a.memId == r.memId && a.mw == r.mw && same ci a.addr r.addr))

def alignExpr (ci : Canons) (path : SymCond) (a : Option SymExpr) (e : SymExpr) : SymExpr :=
  match a with
  | some a => if same ci e a || same ci (pickE ci path e) (pickE ci path a) then a else e
  | none => e

def alignArg (ci : Canons) (path : SymCond) (fm : FrameMode) (ss : SymState) (cs : CutSpec) (p : Ir.Vid × Ir.Ty × SymExpr) :
    Ir.Vid × Ir.Ty × SymExpr :=
  let a := (cs.bindings.find? (fun b => p.1 == b.vid)).bind (fun b => readSymPlace fm 10000 10001 ss b.place)
  (p.1, p.2.1, alignExpr ci path a p.2.2)

def alignEnd (ci : Canons) (path : SymCond) (fm : FrameMode) (ao : A64Outcome) : IrSymEnd → IrSymEnd
  | .ret (some (t, e)) => .ret (some (t, alignExpr ci path (some (ao.state.readGpr 0#5 .x)) e))
  | .jump t args =>
    match ao.end_ with
    | .atCut cs => .jump t (args.map (alignArg ci path fm ao.state cs))
    | _ => .jump t args
  | e => e

def align (ci : Canons) (fm : FrameMode) (ao : A64Outcome) (io : IrSymOutcome) : IrSymOutcome :=
  { cond := io.cond
    writes := alignWrites ci (ao.state.writes.filter (fun w => w.space == .irMem)) io.writes
    reads := alignReads ci ao.state.reads io.reads
    end_ := alignEnd ci (simpAnd ao.cond io.cond) fm ao io.end_ }

def factsHere (tbl : Known) (ci : Canons) (blk : Ir.Bid) (ao : A64Outcome) (io : IrSymOutcome) :
    Except Refusal Unit :=
  match ao.end_, io.end_ with
  | .atCut cs, .jump _ args =>
    if (factsAt tbl cs.blk).all (fun φ => implied ci (simpAnd ao.cond io.cond) args φ || implied ci (timesC (simpAnd ao.cond io.cond)) args φ) then .ok ()
    else .error (.symMismatch blk s!"a fact at block {cs.blk} is not shown")
  | _, _ => .ok ()

def heldHere (tbl : Known) (blk : Ir.Bid) (ao : A64Outcome) : Except Refusal Unit :=
  match ao.end_ with
  | .atCut cs =>
    if (heldAt tbl cs.blk).all (fun p => ao.state.regs p.1 == .const p.2) then .ok ()
    else .error (.symMismatch blk s!"a register that block {cs.blk} takes as a constant is not that constant")
  | _ => .ok ()

def aim (r : A64.Reg) (ao : A64Outcome) : A64Outcome :=
  match ao.end_ with
  | .ret =>
    { ao with state := { ao.state with regs := fun i => if i.val = 0 then ao.state.readGpr r .x else ao.state.regs i } }
  | _ => ao

def checkPair (M : Ir.Module) (fm : FrameMode) (initRegs : Fin 31 → SymExpr) (tbl : Known)
    (ci : Canons) (blk : Ir.Bid) (setup : Bool) (ao : A64Outcome) (io : IrSymOutcome) : Except Refusal Unit :=
  if io.end_ = .unreachable then .ok ()
  else if noPair ci ao.cond io.cond then .ok ()
  else
    match checkMatchPair M fm 10000 10001 initRegs ci blk setup (aim tbl.ret ao) (align ci fm (aim tbl.ret ao) io) with
    | .error e => .error e
    | .ok () =>
      match factsHere tbl ci blk ao io with
      | .error e => .error e
      | .ok () => heldHere tbl blk ao

def follow (M : Ir.Module) (f : Ir.FnId) (blocks : Array Ir.Block) (nn : List Nat) (goals : List Ir.Bid) :
    Nat → IrSymOutcome → List IrSymOutcome
  | 0, io => [io]
  | k + 1, io =>
    match io.end_ with
    | .jump t args =>
      if goals.contains t then [io]
      else
        match blocks[t]? with
        | none => [io]
        | some b =>
          match runIrInsts M f t blocks nn b.insts.toList 0 args io.cond io.writes io.reads io.writes.length with
          | .error _ => [io]
          | .ok outs => (outs.filter (fun o => !unsat o.cond)).flatMap (follow M f blocks nn goals k)
    | _ => [io]

def runIrPaths (M : Ir.Module) (f : Ir.FnId) (cuts : List CutSpec) (blocks : Array Ir.Block) (nn : List Nat)
    (blk : Ir.Bid) (insts : List Ir.Inst) (env : List (Ir.Vid × Ir.Ty × SymExpr)) : Except Refusal (List IrSymOutcome) :=
  match runIrInsts M f blk blocks nn insts 0 env .tt [] [] 0 with
  | .error e => .error e
  | .ok outs => .ok (outs.flatMap (follow M f blocks nn (cuts.map (·.blk)) 16))

end A64Leaf
