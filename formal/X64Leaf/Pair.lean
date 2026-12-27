import X64Leaf.Cut
import X64Leaf.Sym.Cond
import X64Leaf.Sym.Mem
import X64Leaf.Sym.Narrow

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (IrSymOutcome SymUn SymBin SymExpr SymCond SymWrite SymRead simpConst simpNot simpAnd simpCanon normCond evalSymCmp condEq
  unsat writeListsEq readsCovered exprsMatch keyEq goJumpArgs trapKindCode)

namespace Pairs

open Cuts

def mix (a b : Nat) : Nat := (a * 1000003 + b + 1) % 2305843009213693951

mutual

def codeX : SymExpr → Nat
  | .const v => mix 1 v.toNat
  | .var id => mix 2 id
  | .bin op wd a b => mix (mix 3 (mix op.ctorIdx wd.ctorIdx)) (mix (codeX a) (codeX b))
  | .un op wd a => mix (mix 4 (mix op.ctorIdx wd.ctorIdx)) (codeX a)
  | .extr _ a b lsb => mix (mix 5 lsb) (mix (codeX a) (codeX b))
  | .ite c t f => mix (mix 6 (codeC c)) (mix (codeX t) (codeX f))
  | .load id mw _ _ a => mix (mix 7 (mix id mw.ctorIdx)) (codeX a)

def codeC : SymCond → Nat
  | .tt => 11
  | .ff => 12
  | .cmp op wd a b => mix (mix 13 (mix op.ctorIdx wd.ctorIdx)) (mix (codeX a) (codeX b))
  | .addOv _ a b => mix 14 (mix (codeX a) (codeX b))
  | .subOv _ a b => mix 15 (mix (codeX a) (codeX b))
  | .addCarry _ a b => mix 16 (mix (codeX a) (codeX b))
  | .subNoBorrow _ a b => mix 17 (mix (codeX a) (codeX b))
  | .mulOv _ _ a b => mix 18 (mix (codeX a) (codeX b))
  | .bit _ e idx => mix (mix 19 idx) (codeX e)
  | .not c => mix 20 (codeC c)
  | .and a b => mix 21 (mix (codeC a) (codeC b))
  | .or a b => mix 22 (mix (codeC a) (codeC b))

end

def inOrder : SymExpr → SymExpr → Bool
  | .const _, .const _ => true
  | .const _, _ => false
  | _, .const _ => true
  | a, b => decide (codeX a ≤ codeX b)

def commutes : SymBin → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

def low : SymExpr → SymExpr
  | .un (.zext k) wd e => if 32 ≤ k then low e else .un (.zext k) wd e
  | .un (.sext k) wd e => if 32 ≤ k then low e else .un (.sext k) wd e
  | .load id .w _ _ a => .load id .w false .w a
  | e => e

def lowOnly : SymBin → Bool
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def bitwise : SymBin → Bool
  | .and | .or | .xor => true
  | _ => false

def swapB (op : SymBin) (wd : A64.Width) (a b : SymExpr) : SymExpr :=
  if commutes op && !inOrder a b then .bin op wd b a else .bin op wd a b

def binX (ci : List (Nat × Bool × Nat)) (op : SymBin) (wd : A64.Width) (a b : SymExpr) : SymExpr :=
  if wd = .w ∧ lowOnly op then swapB op .w (low a) (low b)
  else if wd = .x ∧ bitwise op ∧ isZ32 ci a ∧ isZ32 ci b then swapB op .w (low a) (low b)
  else if wd = .x ∧ bitwise op ∧ isS32 ci a ∧ isS32 ci b then .un (.sext 32) .x (swapB op .w (low a) (low b))
  else swapB op wd a b

def keepBits (op : SymBin) (a b : SymExpr) : SymExpr :=
  match op, a, b with
  | .and, .un (.zext k) .x e, .const c => if c.toNat < 2 ^ k then e else .un (.zext k) .x e
  | _, a, _ => a

def cmpX : SymCond → SymCond
  | .cmp .eq .x (.bin .sub .w a b) (.const v) =>
    if v = 0#64 then .cmp .eq .w (.bin .sub .w a b) (.const v) else .cmp .eq .x (.bin .sub .w a b) (.const v)
  | .cmp .ne .x (.bin .sub .w a b) (.const v) =>
    if v = 0#64 then .cmp .ne .w (.bin .sub .w a b) (.const v) else .cmp .ne .x (.bin .sub .w a b) (.const v)
  | c => c

def lowC : SymCond → SymCond
  | .cmp op .w a b => .cmp op .w (low a) (low b)
  | .addOv .w a b => .addOv .w (low a) (low b)
  | .subOv .w a b => .subOv .w (low a) (low b)
  | .addCarry .w a b => .addCarry .w (low a) (low b)
  | .subNoBorrow .w a b => .subNoBorrow .w (low a) (low b)
  | .not c => .not (lowC c)
  | .and a b => .and (lowC a) (lowC b)
  | .or a b => .or (lowC a) (lowC b)
  | c => c

def orderC : SymCond → SymCond
  | .cmp .eq wd a b => if inOrder a b then .cmp .eq wd a b else .cmp .eq wd b a
  | .cmp .ne wd a b => if inOrder a b then .cmp .ne wd a b else .cmp .ne wd b a
  | .addOv wd a b => if inOrder a b then .addOv wd a b else .addOv wd b a
  | .addCarry wd a b => if inOrder a b then .addCarry wd a b else .addCarry wd b a
  | .mulOv s bits a b => if inOrder a b then .mulOv s bits a b else .mulOv s bits b a
  | c => c

def orderAll : SymCond → SymCond
  | .not c => .not (orderAll c)
  | .and a b => .and (orderAll a) (orderAll b)
  | .or a b => .or (orderAll a) (orderAll b)
  | c => orderC c

def settle (ci : List (Nat × Bool × Nat)) (c : SymCond) : SymCond := orderAll (lowC (tidy ci c))

def unX (ci : List (Nat × Bool × Nat)) (op : SymUn) (wd : A64.Width) (a : SymExpr) : SymExpr :=
  match a with
  | .ite c (.const x) (.const y) => .ite c (simpConst (.un op wd (.const x))) (simpConst (.un op wd (.const y)))
  | a => if op = .zext 32 ∧ isZ32 ci a then a else simpCanon ci (extNorm op wd a)

def normU (ci : List (Nat × Bool × Nat)) (op : SymUn) (wd : A64.Width) (a : SymExpr) : SymExpr :=
  match dropZ ci op wd a with
  | .un op wd a => unX ci op wd a
  | e => e

mutual

def canonX (ci : List (Nat × Bool × Nat)) : SymExpr → SymExpr
  | .const v => .const v
  | .var id => .var id
  | .bin op wd a b => flipX (binX ci op wd (keepBits op (canonX ci a) (canonX ci b)) (canonX ci b))
  | .un op wd a => normU ci op wd (canonX ci a)
  | .extr wd a b lsb => .extr wd (canonX ci a) (canonX ci b) lsb
  | .ite c t f => flipX (.ite (settle ci (canonC ci c)) (canonX ci t) (canonX ci f))
  | .load mid mw s wd a => loadNorm mid mw s wd (canonX ci a)

def canonC (ci : List (Nat × Bool × Nat)) : SymCond → SymCond
  | .tt => .tt
  | .ff => .ff
  | .cmp op wd a b => orderC (cmpX (.cmp op wd (canonX ci a) (canonX ci b)))
  | .addOv wd a b => orderC (.addOv wd (canonX ci a) (canonX ci b))
  | .subOv wd a b => .subOv wd (canonX ci a) (canonX ci b)
  | .addCarry wd a b => orderC (.addCarry wd (canonX ci a) (canonX ci b))
  | .subNoBorrow wd a b => .subNoBorrow wd (canonX ci a) (canonX ci b)
  | .mulOv s bits a b => orderC (.mulOv s bits (canonX ci a) (canonX ci b))
  | .bit wd e idx => .bit wd (canonX ci e) idx
  | .not c => .not (canonC ci c)
  | .and a b => .and (canonC ci a) (canonC ci b)
  | .or a b => .or (canonC ci a) (canonC ci b)

end

def plainE (ci : List (Nat × Bool × Nat)) (e : SymExpr) : SymExpr := simpConst (canonX ci (Narrow.narrowX ci (simpConst e)))

def plainWrite (ci : List (Nat × Bool × Nat)) (w : SymWrite) : SymWrite :=
  { w with addr := plainE ci w.addr, val := plainE ci w.val }

def plainRead (ci : List (Nat × Bool × Nat)) (r : SymRead) : SymRead := { r with addr := plainE ci r.addr }

def litsOf : Nat → SymCond → List SymCond
  | 0, c => [c]
  | n + 1, c =>
    match normCond c with
    | .and a b => litsOf n a ++ litsOf n b
    | .not (.or a b) => litsOf n (simpNot a) ++ litsOf n (simpNot b)
    | .not (.not a) => litsOf n a
    | .cmp .ne _ (.ite b (.const 1#64) (.const 0#64)) (.const 0#64) => litsOf n b
    | .cmp .eq _ (.ite b (.const 1#64) (.const 0#64)) (.const 0#64) => litsOf n (simpNot b)
    | c' => [c']

def kills : SymCond → SymCond → Bool
  | .cmp .eq .x e (.const v), .cmp op wd (.const w) e' => e == e' && !evalSymCmp op wd w v
  | .cmp .eq .x e (.const v), .cmp op wd e' (.const w) => e == e' && !evalSymCmp op wd v w
  | _, _ => false

def clash (ls : List SymCond) : Bool :=
  let ns := ls.map simpNot
  ls.any (fun a => a == .ff || ns.any (fun b => condEq a b) || ls.any (kills a))

def choice : List SymCond → Option (SymCond × SymCond × List SymCond)
  | [] => none
  | .or a b :: r => some (a, b, r)
  | .not (.and a b) :: r => some (simpNot a, simpNot b, r)
  | c :: r =>
    match choice r with
    | some (a, b, r') => some (a, b, c :: r')
    | none => none

def refute : Nat → List SymCond → Bool
  | 0, ls => clash ls
  | n + 1, ls =>
    clash ls ||
    match choice ls with
    | some (a, b, r) => refute n (litsOf 64 a ++ r) && refute n (litsOf 64 b ++ r)
    | none => false

def apart (ci : List (Nat × Bool × Nat)) (a b : SymCond) : Bool :=
  unsat (normCond (simpAnd a b)) || refute 5 (litsOf 64 (settle ci (canonC ci (Narrow.narrowC ci a))) ++ litsOf 64 (settle ci (canonC ci (Narrow.narrowC ci b))))

def writeInFrame (fr : Frame) (w : SymWrite) : Bool :=
  match w.space with
  | .irMem => true
  | .frame =>
    match frameOff w.addr with
    | some rel => decide (fr.low ≤ rel) && decide (rel + (w.mw.bytes : Int) ≤ Frame.high)
    | none => false

def isVar (e : SymExpr) (v : Nat) : Bool := simpConst e == .var v

def slotHolds (ss : SymState) (rel : Int) (v : Nat) : Bool :=
  match readFrame ss.writes rel .q with
  | some e => isVar e v
  | none => false

def savedOk (fr : Frame) (ss : SymState) : Bool :=
  slotHolds ss 0 retVar && slotHolds ss (-8) (origVar X64.Reg.rbp) &&
  frameOff (ss.regs X64.Reg.rbp) == some (-8) &&
  fr.saved.all (fun p => slotHolds ss (Frame.slot p.2) (origVar p.1)) &&
  savable.all (fun r => decide (r ∈ fr.saved.map Prod.fst) || isVar (ss.regs r) (origVar r))

def inBody (fr : Frame) (ss : SymState) : Bool := frameOff (ss.regs X64.Reg.rsp) == some fr.bodySp

def sameE (T : Ir.Types) (ci : List (Nat × Bool × Nat)) (ty : Ir.Ty) (mode : A64Leaf.RepMode)
    (irE a : SymExpr) : Bool :=
  exprsMatch T ci ty mode irE a || exprsMatch T ci ty mode (plainE ci irE) (plainE ci a)

def symPlace (ss : SymState) : CutPlace → Option SymExpr
  | .reg r => some (ss.regs r)
  | .slot below wd => readFrame ss.writes (Frame.slot below) wd
  | .const v => some (.const v)

def bindOk (T : Ir.Types) (ci : List (Nat × Bool × Nat)) (ss : SymState)
    (args : List (Ir.Vid × Ir.Ty × SymExpr)) (b : CutBinding) : Bool :=
  match args.find? (fun p => p.1 == b.vid), symPlace ss b.place with
  | some p, some a => keyEq T (T.key p.2.1) (T.key b.ty) && sameE T ci p.2.1 b.mode p.2.2 a
  | _, _ => false

inductive Landing where
  | block (args : List (Ir.Vid × Ir.Ty × SymExpr))
  | dead

def walk (M : Ir.Module) (f : Ir.FnId) (goal : Option Ir.Bid) :
    Nat → Ir.Bid → List (Ir.Vid × Ir.Ty × SymExpr) → Option Landing
  | 0, _, _ => none
  | n + 1, blk, args =>
    if goal = some blk then some (.block args)
    else
      match M.block? f blk with
      | none => none
      | some b =>
        if b.insts.size = 0 then
          match b.term with
          | .unreachable => some .dead
          | .br t =>
            match M.block? f t.blk with
            | none => none
            | some tb =>
              if tb.params.length = t.args.length ∧ (tb.params.map (·.1)).Nodup then
                match goJumpArgs M blk b.term args (tb.params.zip t.args) with
                | .ok xs => walk M f goal n t.blk xs
                | .error _ => none
              else none
          | _ => none
        else none

def goalOf : OutcomeEnd → Option Ir.Bid
  | .atCut cs => if cs.blk = 0 then none else some cs.blk
  | _ => none

def checkLogs (fr : Frame) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ao : Outcome)
    (io : IrSymOutcome) : Except Refusal Unit :=
  if ao.state.steps = 0 then .error (.block blk "steps" "no instruction")
  else if !writeListsEq (ao.state.writes.map (plainWrite ci)) (io.writes.map (plainWrite ci)) then
    .error (.block blk "writes" "memory writes differ")
  else if !readsCovered (ao.state.reads.map (plainRead ci)) (io.reads.map (plainRead ci)) then
    .error (.block blk "reads" "a machine load without an IR load")
  else if !ao.state.writes.all (writeInFrame fr) then .error (.block blk "frame" "write outside the frame")
  else .ok ()

def checkCut (T : Ir.Types) (fr : Frame) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ss : SymState)
    (cs : CutSpec) (args : List (Ir.Vid × Ir.Ty × SymExpr)) : Except Refusal Unit :=
  if !inBody fr ss then .error (.block blk "sp" "stack pointer at a cut")
  else if !savedOk fr ss then .error (.block blk "saved" "saved registers at a cut")
  else
    match cs.bindings.find? (fun b => !bindOk T ci ss args b) with
    | none => .ok ()
    | some b => .error (.block blk "binding" s!"value {b.vid} at block {cs.blk}")

def checkRet (M : Ir.Module) (f : Ir.FnId) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid) (ss : SymState)
    (val : Option (Ir.Ty × SymExpr)) : Except Refusal Unit :=
  if (M.head? f).isNone then .error (.ir (.missingFn f))
  else if frameOff (ss.regs X64.Reg.rsp) != some 8 then .error (.block blk "sp" "stack pointer at ret")
  else if !calleeSaved.all (fun r => isVar (ss.regs r) (origVar r)) then
    .error (.block blk "saved" "saved registers at ret")
  else
    match val with
    | none => .ok ()
    | some (t, e) =>
      if sameE M.tab.types ci t .canon e (ss.regs X64.Reg.rax) then .ok ()
      else .error (.block blk "result" "rax differs")

def checkTrap (fr : Frame) (blk : Ir.Bid) (ss : SymState) (stub : TrapStub) (k : Ir.TrapKind)
    (site : Option Nat) : Except Refusal Unit :=
  if !inBody fr ss then .error (.block blk "sp" "stack pointer at a trap")
  else
    match stub with
    | .ud2 info => if info = some (k, site) then .ok () else .error (.block blk "trap" "ud2 with another site")
    | .call _ k' n =>
      if k' = k ∧ site = some n ∧ n < 2 ^ 32 then
        if savedOk fr ss then .ok () else .error (.block blk "saved" "saved registers at a trap")
      else .error (.block blk "trap" "another kind or site")

def checkEnds (M : Ir.Module) (f : Ir.FnId) (fr : Frame) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid)
    (ao : Outcome) (io : IrSymOutcome) : Except Refusal Unit :=
  match io.end_ with
  | .unreachable => .ok ()
  | .ret val =>
    match ao.end_ with
    | .ret => checkRet M f ci blk ao.state val
    | _ => .error (.block blk "end" "IR returns, machine does not")
  | .trap k site =>
    match ao.end_ with
    | .atStub _ stub => checkTrap fr blk ao.state stub k site
    | _ => .error (.block blk "end" "IR traps, machine does not")
  | .jump tgt args =>
    match walk M f (goalOf ao.end_) 64 tgt args with
    | some .dead => .ok ()
    | some (.block args') =>
      match ao.end_ with
      | .atCut cs => checkCut M.tab.types fr ci blk ao.state cs args'
      | _ => .error (.block blk "end" "IR jumps, machine does not")
    | none => .error (.block blk "end" s!"IR jump to block {tgt} is not where the machine goes")

end Pairs

open Pairs in
def checkMatchPair (M : Ir.Module) (f : Ir.FnId) (fr : Frame) (ci : List (Nat × Bool × Nat)) (blk : Ir.Bid)
    (ao : Outcome) (io : IrSymOutcome) : Except Refusal Unit :=
  if apart ci ao.cond io.cond then .ok ()
  else if io.end_ = .unreachable then .ok ()
  else
    match checkLogs fr ci blk ao io with
    | .error e => .error e
    | .ok () => checkEnds M f fr ci blk ao io

end X64Leaf
