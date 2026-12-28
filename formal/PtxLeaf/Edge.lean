import PtxLeaf.Check
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def relaxed : Option Ptx.Order := some ⟨.relaxed, .gpu⟩
def flagName : String := "__stave_blk_fail"
def flagE : E := .zx 32 (.par 2)
def curE : E := .par 3

def blockE : E :=
  .bin .add 32 (.bin .mul 32 (.sr .ctaidZ) (.sr .nctaidY)) (.sr .ctaidY)

def threadsE : E := .bin .mul 32 (.bin .mul 32 (.sr .ntidX) (.sr .ntidY)) (.sr .ntidZ)

def laneE : E :=
  .bin .add 32 (.bin .mul 32 (.sr .tidZ) (.bin .mul 32 (.sr .ntidX) (.sr .ntidY)))
    (.bin .add 32 (.bin .mul 32 (.sr .tidY) (.sr .ntidX)) (.sr .tidX))

def threadE : E :=
  .bin .add 64 (.bin .mul 64 (.bin .add 64 (.bin .mul 64 blockE (.sr .nctaidX)) (.sr .ctaidX)) threadsE) laneE

def keyE (code : Nat) : E := .bin .or 64 (.bin .shl 64 threadE (.k 24#64)) (.k (BitVec.ofNat 64 code))

def firstE : E := mkCmp .eq 32 (.bin .or 32 (.bin .or 32 (.sr .tidX) (.sr .tidY)) (.sr .tidZ)) (.k 0#64)

def Sized (T : Ir.Types) (t : Ir.Ty) (p : Ptx.ParamDecl) : Prop :=
  p.bytes = max 1 (T.lay t).size ∧ p.align.getD p.ty.bytes = max 1 (T.lay t).align

instance (T : Ir.Types) (t : Ir.Ty) (p : Ptx.ParamDecl) : Decidable (Sized T t p) := inferInstanceAs (Decidable (_ ∧ _))

def Long (p : Ptx.ParamDecl) : Prop := p.bytes = 8 ∧ p.align.getD p.ty.bytes = 8

instance (p : Ptx.ParamDecl) : Decidable (Long p) := inferInstanceAs (Decidable (_ ∧ _))

def flagged (fn : Func) : Bool := decide (fn.vars.filter (·.name = flagName) = [⟨.shared, some 4, .u32, flagName, none, []⟩])

namespace Cx

def ldg (c : Cx) (y : Sy) (mt : Ptx.Ty) (off : Nat) (x : E) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr none (.ld o .glob mt' [d] ⟨.reg r, off'⟩)) =>
    if o = relaxed ∧ mt' = mt ∧ off' = off ∧ off < 2 ^ 31 ∧ d.cls.bits = mt.bits ∧
      (Instr.ld o .glob mt' [d] ⟨.reg r, off'⟩).typed = true ∧ z.holds r (.par 0) = true then some (z.set d x) else none
  | _ => none

def stg (c : Cx) (y : Sy) (mt : Ptx.Ty) (off : Nat) (x : E) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr none (.st o .glob mt' ⟨.reg r, off'⟩ [.reg q])) =>
    if o = relaxed ∧ mt' = mt ∧ off' = off ∧ off < 2 ^ 31 ∧
      (Instr.st o .glob mt' ⟨.reg r, off'⟩ [.reg q]).typed = true ∧ z.holds r (.par 0) = true ∧ z.holds q x = true then
      some { z with pc := z.pc + 1 } else none
  | _ => none

def least (c : Cx) (y : Sy) (x : E) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr none (.atom o .glob .min .u64 d ⟨.reg r, 0⟩ (.reg q) none)) =>
    if o = none ∧ (Instr.atom o .glob .min .u64 d ⟨.reg r, 0⟩ (.reg q) none).typed = true ∧ z.holds r (.par 0) = true ∧
      z.holds q x = true then some { z with pc := z.pc + 1, regs := z.regs.filter (·.1 != d) } else none
  | _ => none

def leave (c : Cx) (y : Sy) : Bool :=
  match c.go y with
  | some z => match c.fn.body[z.pc]? with
    | some (.instr none (.atom o .shared .exch .b32 d ⟨.sym n, 0⟩ (.reg q) none)) =>
      decide (o = none) && n == flagName && (Instr.atom o .shared .exch .b32 d ⟨.sym n, 0⟩ (.reg q) none).typed && z.holds q (.k 1#64) &&
        c.fn.body[z.pc + 1]? == some (.instr none .exit)
    | _ => false
  | none => false

def free (c : Cx) : Cx := { c with stop := fun _ => false }

def cold (c : Cx) (pc code : Nat) : Bool :=
  decide (code < 2 ^ 24) &&
  ((do
    let d := c.free
    let y0 : Sy := ⟨pc, [(c.err, .par 0), (c.seq, seqE)], [], []⟩
    let (a1, y1) ← d.branch y0 (.cmp .eq 64 (.par 0) (.k 0#64))
    let y2 ← d.ldg y1 .u64 0 curE
    let (a2, y3) ← d.branch y2 (.cmp .ltU 64 curE (keyE code))
    let y4 ← d.stg y3 .u32 8 seqE
    let y5 ← d.least y4 (keyE code)
    return d.leave a1 && d.leave a2 && d.leave y5) == some true)

def tell (c : Cx) (trap : String) (pc code : Nat) : Bool :=
  match c.free.go ⟨pc, [], [], []⟩ with
  | none => false
  | some z =>
    match c.fn.body[z.pc]?, c.fn.body[z.pc + 1]?, c.fn.body[z.pc + 2]?, c.fn.body[z.pc + 3]?, c.fn.body[z.pc + 4]?, c.fn.body[z.pc + 5]? with
    | some .openScope, some (.param p), some (.param q), some (.instr none (.st none .param .u32 ⟨.sym a, 0⟩ [.reg k])),
      some (.instr none (.st none .param .u32 ⟨.sym b, 0⟩ [.reg r])), some (.instr none (.call none (.direct f) [a', b'])) =>
      decide (p.name = a ∧ q.name = b ∧ a ≠ b ∧ p.bytes = 4 ∧ q.bytes = 4 ∧ f = trap ∧ a' = a ∧ b' = b ∧
        (Instr.st none .param .u32 ⟨.sym a, 0⟩ [.reg k]).typed = true ∧ (Instr.st none .param .u32 ⟨.sym b, 0⟩ [.reg r]).typed = true ∧
        z.holds k (.k (BitVec.ofNat 64 (code % 16))) = true ∧ z.holds r (.k (BitVec.ofNat 64 (code / 16))) = true ∧ code / 16 < 2 ^ 32)
    | _, _, _, _, _, _ => false

def par (c : Cx) (y : Sy) (name : String) (x : E) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr none (.ld o .param .u64 [d] ⟨.sym n, 0⟩)) =>
    if o = none ∧ n = name ∧ d.cls = .b64 ∧ (Instr.ld o .param .u64 [d] ⟨.sym n, 0⟩).typed = true then some (z.set d x) else none
  | _ => none

def out (c : Cx) (y : Sy) (x : E) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr (some g) .exit) =>
    if g.typed = true ∧ g.neg = false ∧ z.holds g.p (z.norm x) = true then some { z with pc := z.pc + 1 } else none
  | _ => none

def names (c : Cx) (n : Nat) : Option (String × String) := do
  let a ← c.fn.head.params[n]?
  let b ← c.fn.head.params[n + 1]?
  if c.fn.head.params.length = n + 2 ∧ a.ty = .u64 ∧ b.ty = .u64 ∧ Long a ∧ Long b then some (a.name, b.name) else none

def gate (c : Cx) (n : Nat) : Option Nat := do
  let (a, b) ← c.names n
  let y1 ← c.par ⟨0, [], [], []⟩ a (.par 0)
  let y2 ← c.par y1 b (.par 1)
  let (t1, y3) ← c.branch y2 (.cmp .eq 64 (.par 0) (.k 0#64))
  let y4 ← c.out y3 (.cmp .eq 32 seqE (.k 0xffffffff#64))
  let y5 ← c.ldg y4 .u32 8 flagE
  let (t2, y6) ← c.branch y5 (.cmp .eq 32 flagE (.k 0xffffffff#64))
  let (t3, _) ← c.branch y6 (.cmp .eq 32 flagE seqE)
  if t2.pc = t1.pc ∧ t3.pc = t1.pc ∧ c.record t1 = true ∧ c.record t2 = true ∧ c.record t3 = true then some t1.pc else none

def clear (c : Cx) (y : Sy) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr (some g) (.st o .shared .u32 ⟨.sym n, 0⟩ [.reg q])) =>
    if o = none ∧ g.typed = true ∧ g.neg = false ∧ z.holds g.p firstE = true ∧ n = flagName ∧ z.holds q (.k 0#64) = true ∧
      (Instr.st o .shared .u32 ⟨.sym n, 0⟩ [.reg q]).typed = true then do
      let w ← c.go { z with pc := z.pc + 1 }
      if c.fn.body[w.pc]? = some (.instr none (.barSync (.imm (.dec 0)) none)) then some { w with pc := w.pc + 1 } else none
    else none
  | _ => none

def spot (c : Cx) (n : String) (o : Nat) : Bool :=
  decide (o < 2 ^ 31 ∧ o % 8 = 0) && c.fn.vars.any fun d => decide (d.space = .loc ∧ d.name = n ∧ o + 8 ≤ d.bytes ∧ (d.align.getD d.ty.bytes) % 8 = 0)

def clearOf (c : Cx) (l : String) (o : Nat) (q : (String × Nat) × E) : Bool :=
  c.spot q.1.1 q.1.2 && decide (q.1.1 ≠ l ∨ q.1.2 + 8 ≤ o ∨ o + 8 ≤ q.1.2)

def spill (c : Cx) (y : Sy) (name : String) (off : Nat) (x : E) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]?, c.fn.body[z.pc + 1]? with
  | some (.instr none (.ld none .param .u64 [d] ⟨.sym n, k⟩)), some (.instr none (.st none .loc .u64 ⟨.sym l, o⟩ [.reg q])) =>
    if n = name ∧ k = off ∧ d.cls = .b64 ∧ q = d ∧ (Instr.ld none .param .u64 [d] ⟨.sym n, k⟩).typed = true ∧
      (Instr.st none .loc .u64 ⟨.sym l, o⟩ [.reg q]).typed = true ∧ c.spot l o = true ∧ z.slots.all (c.clearOf l o) = true then
      some { z.set d x with pc := z.pc + 2, slots := ((l, o), x) :: z.slots } else none
  | _, _ => none

def wide (c : Cx) (y : Sy) (x : Nat) (p : Ptx.ParamDecl) : Option Sy := do
  c.spill (← c.spill y p.name 0 (.v x 64)) p.name 8 (.hi x)

def held (c : Cx) (n : String) (o w : Nat) : Bool :=
  decide (o < 2 ^ 31 ∧ o % w = 0) && c.fn.vars.any fun d => decide (d.space = .loc ∧ d.name = n ∧ o + w ≤ d.bytes ∧ (d.align.getD d.ty.bytes) % w = 0)

def apartOf (c : Cx) (l : String) (o w : Nat) (q : (String × Nat) × E) : Bool :=
  c.spot q.1.1 q.1.2 && decide (q.1.1 ≠ l ∨ q.1.2 + 8 ≤ o ∨ o + w ≤ q.1.2)

def skip (c : Cx) (name : String) (size off : Nat) (y : Sy) : Option (Nat × Sy) := do
  let z ← c.go y
  match c.fn.body[z.pc]?, c.fn.body[z.pc + 1]? with
  | some (.instr none (.ld none .param mt [d] ⟨.sym n, k⟩)), some (.instr none (.st none .loc mt' ⟨.sym l, o⟩ [.reg q])) =>
    if n = name ∧ k = off ∧ mt' = mt ∧ q = d ∧ (Instr.ld none .param mt [d] ⟨.sym n, k⟩).typed = true ∧
      (Instr.st none .loc mt' ⟨.sym l, o⟩ [.reg q]).typed = true ∧ off + mt.bytes ≤ size ∧ off % mt.bytes = 0 ∧ off < 2 ^ 31 ∧
      c.held l o mt.bytes = true ∧ z.slots.all (c.apartOf l o mt.bytes) = true then
      some (mt.bytes, { z with regs := z.regs.filter (·.1 != d), pc := z.pc + 2 }) else none
  | _, _ => none

def skips (c : Cx) (name : String) (size : Nat) : Nat → Nat → Sy → Option Sy
  | 0, _, _ => none
  | n + 1, off, y => if off = size then some y else do
    let (w, z) ← c.skip name size off y
    c.skips name size n (off + w) z

def heavy (c : Cx) (t : Ir.Ty) : Bool :=
  match c.K.T.key t with
  | .tuple _ | .array _ _ | .adt _ _ | .vec _ _ => true
  | _ => false

def arg (c : Cx) (y : Sy) (x : Nat) (t : Ir.Ty) (p : Ptx.ParamDecl) : Option Sy :=
  if c.K.broad t then if (c.K.T.lay t).size = 16 then c.wide y x p else none
  else if c.heavy t then c.skips p.name (c.K.T.lay t).size ((c.K.T.lay t).size + 1) 0 y else do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr none (.ld o .param mt [d] ⟨.sym n, 0⟩)) =>
    if o = none ∧ n = p.name ∧ p.bytes = mt.bytes ∧ (Instr.ld o .param mt [d] ⟨.sym n, 0⟩).typed = true then
      match c.memKind t mt with
      | some (.num n) => if d.cls.bits = n then some (z.set d (.v x n)) else none
      | some .flag => match c.fn.body[z.pc + 1]? with
        | some (.instr none (.setp .ne .u16 q (.reg d') (.imm (.dec 0)))) =>
          if d' = d ∧ d.cls = .b16 ∧ q.cls = .pred ∧ (Instr.setp .ne .u16 q (.reg d') (.imm (.dec 0))).typed = true then
            some (({ z with regs := z.regs.filter (·.1 != d), pc := z.pc + 1 }).set q (.v x 1)) else none
        | _ => none
      | none => none
    else none
  | _ => none

def args (c : Cx) : List (Ir.Vid × Ir.Ty) → List Ptx.ParamDecl → Sy → Option Sy
  | [], _, y => some y
  | (x, t) :: xs, p :: ps, y => if Sized c.K.T t p then do c.args xs ps (← c.arg y x t p) else none
  | _ :: _, [], _ => none

def enter (c : Cx) (b : Ir.Block) : Bool :=
  (do
    let y1 ← c.args b.params c.fn.head.params ⟨0, [], [], []⟩
    let y2 ← c.go y1
    return decide (c.fn.head.params.length = b.params.length) && c.start 0 == some y2.pc && decide (y2.slots = c.slots) && (c.inv 0).all fun p => y2.holds p.1 p.2) == some true

def mayClear (c : Cx) (shared : Bool) (y : Sy) : Option Sy := if shared then c.clear y else some y

def open_ (c : Cx) (b : Ir.Block) (shared : Bool) : Bool :=
  (do
    let pc ← c.gate b.params.length
    let y0 : Sy := ⟨pc, [(c.err, .par 0), (c.seq, seqE)], [], []⟩
    let y1 ← c.mayClear shared y0
    let y2 ← c.args b.params c.fn.head.params y1
    let y3 ← c.go y2
    return c.start 0 == some y3.pc && decide (y3.slots = c.slots) && (c.inv 0).all fun p => y3.holds p.1 p.2) == some true

end Cx

end PtxLeaf
