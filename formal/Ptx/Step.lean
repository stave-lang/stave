import Ptx.Typed

namespace Ptx

namespace State

def opnd (e : Env) (s : State) (t : Ty) : Opnd → Option (BitVec 64)
  | .reg r => s.reg r
  | .imm i => i.bits t
  | .sreg r => if r.volatile then none else s.sreg r
  | .sym n => s.symbol e n

def whyOpnd (t : Ty) : Opnd → Why
  | .reg r => .noReg r
  | .imm _ => .form (reprStr t)
  | .sreg r => .noSReg r
  | .sym n => .noSym n

def base (e : Env) (s : State) : Base → Option (BitVec 64)
  | .reg r => s.reg r
  | .sym n => s.symbol e n

def whyBase : Base → Why
  | .reg r => .noReg r
  | .sym n => .noSym n

def set (s : State) (r : Reg) (v : BitVec 64) : Out := .next (s.setReg r v).advance

def put (s : State) (r : Reg) (why : Why) : Option (BitVec 64) → Out
  | some v => s.set r v
  | none => .stuck why

end State

def loads (m : Mem) (t : Ty) (a : BitVec 64) : Nat → Option (List (BitVec 64))
  | 0 => some []
  | n + 1 => do
    let v ← m.load a t.bytes
    let vs ← loads m t (a + BitVec.ofNat 64 t.bytes) n
    pure (t.ext v :: vs)

def stores (m : Mem) (t : Ty) (a : BitVec 64) : List (BitVec 64) → Option Mem
  | [] => some m
  | v :: vs => do
    let m ← m.store a t.bytes v
    stores m t (a + BitVec.ofNat 64 t.bytes) vs

def setRegs (s : State) : List Reg → List (BitVec 64) → State
  | d :: ds, v :: vs => setRegs (s.setReg d v) ds vs
  | _, _ => s

def opnds (e : Env) (s : State) (t : Ty) : List Opnd → Option (List (BitVec 64))
  | [] => some []
  | a :: as => do
    let v ← s.opnd e t a
    let vs ← opnds e s t as
    pure (v :: vs)

def aligned (a : BitVec 64) (n : Nat) : Bool := a.toNat % n == 0

inductive Place where
  | space (sp : Space) (a : BitVec 64)
  | param (name : String) (a : BitVec 64)

def place (e : Env) (s : State) (sp : Space) (a : Addr) (n : Nat) : Except Why Place :=
  if 2 ^ 31 ≤ a.off then .error (.undefined "offset over 31 bits")
  else match sp, a.base with
    | .param, .sym name =>
      if a.off % n == 0 then .ok (.param name (BitVec.ofNat 64 a.off))
      else .error (.align .param (BitVec.ofNat 64 a.off) n)
    | .param, .reg _ => .error (.form "param by register")
    | _, b => match s.base e b with
      | none => .error (State.whyBase b)
      | some v =>
        let w := v + BitVec.ofNat 64 a.off
        if aligned w n then .ok (.space sp w) else .error (.align sp w n)

def Place.addr : Place → BitVec 64
  | .space _ a | .param _ a => a

def Place.mem (e : Env) (s : State) : Place → Option Mem
  | .space sp _ => s.space e sp
  | .param n _ => s.param n

def Place.write (s : State) (m : Mem) : Place → Option State
  | .space sp _ => s.setSpace sp m
  | .param n _ => some (s.setParam n m)

def Place.why (sp : Space) : Place → Why
  | .space _ a => .noByte sp a
  | .param _ a => .noByte .param a

def execLd (e : Env) (s : State) (sp : Space) (t : Ty) (ds : List Reg) (a : Addr) : Out :=
  match place e s sp a (t.bytes * ds.length) with
  | .error w => .stuck w
  | .ok p => match p.mem e s with
    | none => .stuck (p.why sp)
    | some m => match loads m t p.addr ds.length with
      | none => .stuck (p.why sp)
      | some vs => .next (setRegs s ds vs).advance

def execSt (e : Env) (s : State) (sp : Space) (t : Ty) (a : Addr) (vs : List Opnd) : Out :=
  match opnds e s t vs with
  | none => .stuck (.form "stored value without a number")
  | some vs => match place e s sp a (t.bytes * vs.length) with
    | .error w => .stuck w
    | .ok p => match p.mem e s with
      | none => .stuck (p.why sp)
      | some m => match stores m t p.addr vs with
        | none => .stuck (p.why sp)
        | some m => match p.write s m with
          | none => .stuck (p.why sp)
          | some s => .next s.advance

def withOpnd (e : Env) (s : State) (t : Ty) (a : Opnd) (k : BitVec 64 → Out) : Out :=
  match s.opnd e t a with
  | some v => k v
  | none => .stuck (State.whyOpnd t a)

def withPred (s : State) (p : Reg) (k : Bool → Out) : Out :=
  match s.pred p with
  | some b => k b
  | none => .stuck (.noReg p)

def low (v : BitVec 64) : BitVec 32 := v.setWidth 32

def run (e : Env) (s : State) : Instr → Out
  | .mov t d (.sreg r) => if r.volatile then .ask (.sreg r d) s else withOpnd e s t (.sreg r) (s.set d)
  | .mov t d a => withOpnd e s t a fun v => s.set d (t.ext v)
  | .pack d lo hi =>
    withOpnd e s .b32 (.reg lo) fun l => withOpnd e s .b32 (.reg hi) fun h => s.set d (pair32 l h)
  | .unpack lo hi a =>
    withOpnd e s .b64 (.reg a) fun v => .next ((s.setReg lo v).setReg hi (v >>> 32)).advance
  | .un op t d a => withOpnd e s t a fun x => s.put d (.undefined (reprStr op)) (evalUn op t x)
  | .bin op t d a b =>
    withOpnd e s t a fun x => withOpnd e s (op.right t) b fun y =>
      s.put d (.undefined (reprStr op)) (evalBin op t x y)
  | .tern op t d a b c =>
    withOpnd e s t a fun x => withOpnd e s t b fun y => withOpnd e s (op.third t) c fun z =>
      s.put d (.undefined (reprStr op)) (evalTern op t x y z)
  | .cvt r dt st d a => withOpnd e s st a fun x => s.put d (.undefined "cvt") (evalCvt r dt st x)
  | .setp c t p a b =>
    withOpnd e s t a fun x => withOpnd e s t b fun y =>
      match evalCmp c t x y with
      | some v => .next (s.setPred p v).advance
      | none => .stuck (.undefined "setp")
  | .selp t d a b p =>
    withPred s p fun v => withOpnd e s t (if v then a else b) fun x => s.set d (t.ext x)
  | .ld _ sp t ds a => execLd e s sp t ds a
  | .st _ sp t a vs => execSt e s sp t a vs
  | .cvta sp d a => withOpnd e s .u64 a fun v => s.put d (.undefined "cvta") (e.gen sp v)
  | .cvtaTo sp d a => withOpnd e s .u64 a fun v => s.put d (.undefined "cvta.to") (e.ungen sp v)
  | .isspacep sp p a =>
    withOpnd e s .u64 (.reg a) fun v => .next (s.setPred p (e.ungen sp v).isSome).advance
  | .bra l => match s.fn.target l with
    | some pc => .next (s.goto pc)
    | none => .stuck (.noLabel l)
  | .exit => .exit s
  | .ret => if s.callers.isEmpty then .ret s else .stuck (.unmodeled "ret")
  | .call r (.direct f) as => .ask (.call f as r) s
  | .call r (.indirect f _) as => withOpnd e s .u64 (.reg f) fun a => .ask (.callAt a as r) s
  | .barSync i none => withOpnd e s .u32 i fun i => .ask (.barSync (low i) none) s
  | .barSync i (some n) =>
    withOpnd e s .u32 i fun i => withOpnd e s .u32 n fun n => .ask (.barSync (low i) (some (low n))) s
  | .barWarpSync m => withOpnd e s .b32 m fun m => .ask (.barWarpSync (low m)) s
  | .fence o => .ask (.fence o) s
  | .atom o sp op t d a b c => match place e s sp a t.bytes with
    | .error w => .stuck w
    | .ok p => withOpnd e s t b fun b => match c with
      | none => .ask (.atom o sp op t p.addr b 0#64 d) s
      | some c => withOpnd e s t c fun c => .ask (.atom o sp op t p.addr b c d) s
  | .shflIdx d a l c m =>
    withOpnd e s .b32 (.reg a) fun a => withOpnd e s .u32 l fun l => withOpnd e s .u32 c fun c =>
      withOpnd e s .b32 m fun m => .ask (.shflIdx (low a) (low l) (low c) (low m) d) s
  | .voteBallot d p m => withPred s p fun p => withOpnd e s .b32 m fun m => .ask (.voteBallot p (low m) d) s
  | .matchAny d a m =>
    withOpnd e s .b32 (.reg a) fun a => withOpnd e s .b32 m fun m => .ask (.matchAny (low a) (low m) d) s
  | .activemask d => .ask (.activemask d) s
  | .nanosleep a => withOpnd e s .u32 a fun a => .ask (.nanosleep (low a)) s
  | .stacksave d => .ask (.stacksave d) s
  | .other t => .stuck (.unmodeled t)

def exec (e : Env) (s : State) (i : Instr) : Out :=
  if i.typed then run e s i else .stuck (.form "operand types")

def step (e : Env) (s : State) : Out :=
  match s.fetch with
  | none => .stuck (.noStmt s.pc)
  | some (.instr none i) => exec e s i
  | some (.instr (some g) i) =>
    if g.typed then withPred s g.p fun b => if b != g.neg then exec e s i else .next s.advance
    else .stuck (.form "guard")
  | some (.param p) => .next (s.setParam p.name (Mem.fresh p.bytes)).advance
  | some _ => .next s.advance

end Ptx
