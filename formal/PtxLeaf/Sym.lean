import PtxLeaf.Expr
import Ptx.Step
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def find {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: l, x => if a = x then some b else find l x

theorem find_mem {α β : Type} [DecidableEq α] : ∀ {l : List (α × β)} {x : α} {b : β}, find l x = some b → (x, b) ∈ l
  | (a, c) :: l, x, b, h => by
    unfold find at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (find_mem h)

structure Sy where
  pc : Nat
  regs : List (Reg × E)
  eqs : List (E × E)
  slots : List ((String × Nat) × E) := []

namespace Sy

def canon (y : Sy) (e : E) : E := (find y.eqs e).getD e

def set (y : Sy) (d : Reg) (e : E) : Sy :=
  { y with pc := y.pc + 1, regs := (d, y.canon e) :: y.regs.filter (·.1 != d) }

def opnd (y : Sy) (t : Ptx.Ty) : Opnd → Option E
  | .reg r => find y.regs r
  | .imm i => (i.bits t).map .k
  | _ => none

end Sy

def binE (op : Ptx.Bin) (t : Ptx.Ty) (a b : E) : Option E :=
  let n := t.bits
  match op with
  | .add => some (.bin .add n a b)
  | .sub => some (.bin .sub n a b)
  | .mulLo => some (.bin .mul n a b)
  | .mulHi => some (.bin (if t.signed then .hiS else .hiU) n a b)
  | .and => some (.bin .and n a b)
  | .or => some (.bin .or n a b)
  | .xor => some (.bin .xor n a b)
  | .shl => some (.bin .shl n a b)
  | .shr => some (.bin (if t.signed then .shrS else .shrU) n a b)
  | _ => none

def Sy.nonzero (y : Sy) (n : Nat) : E → Bool
  | .k c => keep n c != 0#64
  | b => y.canon (.cmp .eq n b (.k 0#64)) == .k 0#64

def Sy.divE (y : Sy) (op : Ptx.Bin) (t : Ptx.Ty) (a b : E) : Option E :=
  if t.signed = false ∧ t.int = true ∧ y.nonzero t.bits b = true then
    match op with
    | .div => some (.bin .divU t.bits a b)
    | .rem => some (.bin .remU t.bits a b)
    | _ => none
  else none

def Sy.binary (y : Sy) (op : Ptx.Bin) (t : Ptx.Ty) (a b : E) : Option E :=
  match binE op t a b with
  | some e => some e
  | none => y.divE op t a b

def ones (n : Nat) : E := .k (keep n (BitVec.allOnes 64))

def unE (op : Ptx.Un) (t : Ptx.Ty) (a : E) : Option E :=
  match op with
  | .not => some (.bin .xor t.bits a (ones t.bits))
  | .neg => if t.float then none else some (.bin .sub t.bits (.k 0#64) a)
  | .popc => some (.bin .popc t.bits a (.k 0#64))
  | .clz => some (.bin .clz t.bits a (.k 0#64))
  | .brev => some (.bin .brev t.bits a (.k 0#64))
  | _ => none

def cvtE (st : Ptx.Ty) (n : Nat) (a : E) : E :=
  if st.signed && decide (st.bits < n) then .sx st.bits n a
  else if st.signed then mkZx n a
  else mkZx (min st.bits n) a

def cmpE (c : Ptx.Cmp) (t : Ptx.Ty) (a b : E) : Option E :=
  let n := t.bits
  match c with
  | .eq => some (mkCmp .eq n a b)
  | .ne => some (mkCmp .ne n a b)
  | .lt => some (mkCmp (if t.signed then .ltS else .ltU) n a b)
  | .le => some (mkCmp (if t.signed then .leS else .leU) n a b)
  | .gt => some (mkCmp (if t.signed then .ltS else .ltU) n b a)
  | .ge => some (mkCmp (if t.signed then .leS else .leU) n b a)
  | _ => none

def Sy.pure (y : Sy) (i : Instr) : Option (Reg × E) :=
  match i with
  | .mov _ d (.sreg r) => if !r.volatile && d.cls.bits == 32 then some (d, .sr r) else none
  | .mov t d a => do return (d, mkZx t.bits (← y.opnd t a))
  | .pack d lo hi => do
    return (d, .bin .or 64 (mkZx 32 (← y.opnd .b32 (.reg lo))) (.bin .shl 64 (← y.opnd .b32 (.reg hi)) (.k 32#64)))
  | .un op t d a => do return (d, ← unE op t (← y.opnd t a))
  | .bin op t d a b => do return (d, ← y.binary op t (← y.opnd t a) (← y.opnd (op.right t) b))
  | .tern .madLo t d a b c =>
    do return (d, .bin .add t.bits (.bin .mul t.bits (← y.opnd t a) (← y.opnd t b)) (← y.opnd t c))
  | .tern .shfL .b32 d a b c => do
    let x ← y.opnd .b32 a
    if y.opnd .b32 b = some x then return (d, .bin .rotl 32 x (← y.opnd .u32 c)) else none
  | .tern .shfR .b32 d a b c => do
    let x ← y.opnd .b32 a
    if y.opnd .b32 b = some x then return (d, .bin .rotr 32 x (← y.opnd .u32 c)) else none
  | .tern .prmt .b32 d a b c => do
    let x ← y.opnd .b32 a
    if y.opnd .b32 b = some x then return (d, .bin .prmt 32 x (← y.opnd .b32 c)) else none
  | .ld none .loc .u64 [d] ⟨.sym n, o⟩ =>
    if d.cls = .b64 ∧ o < 2 ^ 31 then (y.slots.find? (·.1 == (n, o))).map fun q => (d, q.2) else none
  | .cvt none dt st d a =>
    if dt.bits = d.cls.bits ∧ dt.conv = true ∧ st.conv = true then do return (d, cvtE st dt.bits (← y.opnd st a)) else none
  | .setp c t p a b => if t.float then none else do return (p, ← cmpE c t (← y.opnd t a) (← y.opnd t b))
  | .selp t d a b p => do return (d, .sel (← find y.regs p) (mkZx t.bits (← y.opnd t a)) (mkZx t.bits (← y.opnd t b)))
  | _ => none

def Sy.two (y : Sy) (i : Instr) : Option (Reg × E × Reg × E) :=
  match i with
  | .unpack lo hi a => do
    let x ← y.opnd .b64 (.reg a)
    return (lo, mkZx 32 x, hi, .zx 32 (.bin .shrU 64 x (.k 32#64)))
  | _ => none

def Sy.set2 (y : Sy) (d : Reg) (e : E) (d' : Reg) (e' : E) : Sy := { (y.set d e).set d' e' with pc := y.pc + 1 }

def advance (fn : Func) (stop : Nat → Bool) : Nat → Sy → Option Sy
  | 0, _ => none
  | f + 1, y =>
    if stop y.pc then some y else match fn.body[y.pc]? with
    | some (.label _) => advance fn stop f { y with pc := y.pc + 1 }
    | some (.instr none (.bra l)) => match fn.target l with
      | some pc => advance fn stop f { y with pc := pc }
      | none => none
    | some (.instr (some g) (.bra l)) => match find y.regs g.p with
      | some (.k c) => if g.typed then
          (if (c != 0#64) != g.neg then match fn.target l with
            | some pc => advance fn stop f { y with pc := pc }
            | none => none
          else advance fn stop f { y with pc := y.pc + 1 })
        else none
      | _ => some y
    | some (.instr none i) => if i.typed then match y.pure i with
        | some (d, e) => advance fn stop f (y.set d e)
        | none => match y.two i with
          | some (d, e, d', e') => advance fn stop f (y.set2 d e d' e')
          | none => some y
      else none
    | _ => some y

def SlotIs (s : Ptx.State) (n : String) (o : Nat) (v : BitVec 64) : Prop :=
  ∃ a, s.locals n = some a ∧ Ptx.aligned (a + BitVec.ofNat 64 o) 8 = true ∧ s.loc.load (a + BitVec.ofNat 64 o) 8 = some v

structure Holds (ρ : Rho) (s : Ptx.State) (y : Sy) : Prop where
  pc : s.pc = y.pc
  regs : ∀ r x, (r, x) ∈ y.regs → s.reg r = some (x.eval ρ)
  eqs : ∀ a b, (a, b) ∈ y.eqs → a.eval ρ = b.eval ρ
  slots : ∀ q x, (q, x) ∈ y.slots → SlotIs s q.1 q.2 (x.eval ρ)

def Fixed (ρ : Rho) (s : Ptx.State) : Prop := ∀ r, r.volatile = false → s.sreg r = some (ρ.sr r)

structure Same (s t : Ptx.State) : Prop where
  fn : t.fn = s.fn
  glob : t.glob = s.glob
  shr : t.shr = s.shr
  param : t.param = s.param
  locals : t.locals = s.locals
  loc : t.loc.mapped = s.loc.mapped
  sreg : t.sreg = s.sreg
  callers : t.callers = s.callers

theorem Same.refl (s : Ptx.State) : Same s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {a b c : Ptx.State} (h : Same a b) (k : Same b c) : Same a c :=
  ⟨k.fn.trans h.fn, k.glob.trans h.glob, k.shr.trans h.shr, k.param.trans h.param, k.locals.trans h.locals,
    k.loc.trans h.loc, k.sreg.trans h.sreg, k.callers.trans h.callers⟩

theorem Same.set (s : Ptx.State) (d : Reg) (v : BitVec 64) (pc : Nat) : Same s ((s.setReg d v).goto pc) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.go (s : Ptx.State) (pc : Nat) : Same s (s.goto pc) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Fixed.same {ρ : Rho} {s t : Ptx.State} (h : Fixed ρ s) (k : Same s t) : Fixed ρ t :=
  fun r hr => by rw [k.sreg]; exact h r hr

def alone (q : Ptx.Ask) (s : Ptx.State) : Option Ptx.State :=
  match q with
  | .barSync _ _ => s.answer q .ok
  | .atom _ .glob op t a b c _ => do
    let old ← s.glob.load a t.bytes
    let m ← s.glob.store a t.bytes (← op.eval t old b c)
    { s with glob := m }.answer q (.val old)
  | .atom _ .shared op t a b c _ => do
    let old ← s.shr.load a t.bytes
    let m ← s.shr.store a t.bytes (← op.eval t old b c)
    { s with shr := m }.answer q (.val old)
  | _ => none

inductive Solo (e : Ptx.Env) : Ptx.State → Ptx.State → Prop
  | here (s) : Solo e s s
  | next {s s' s''} : Ptx.step e s = .next s' → Solo e s' s'' → Solo e s s''
  | ask {s s' s'' q} : Ptx.step e s = .ask q s → alone q s = some s' → Solo e s' s'' → Solo e s s''

theorem Solo.trans {e : Ptx.Env} {a b c : Ptx.State} (h : Solo e a b) (k : Solo e b c) : Solo e a c := by
  induction h with
  | here => exact k
  | next h _ ih => exact .next h (ih k)
  | ask h h' _ ih => exact .ask h h' (ih k)

theorem Solo.one {e : Ptx.Env} {a b : Ptx.State} (h : Ptx.step e a = .next b) : Solo e a b := .next h (.here b)

end PtxLeaf
