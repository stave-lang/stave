import PtxLeaf.Lower
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

def E.leaf : E → Bool
  | .v _ _ | .hi _ | .par _ | .sr _ | .k _ => true
  | _ => false

namespace Sy

def norm (y : Sy) : E → E
  | .bin o n a b => y.canon (.bin o n (y.norm a) (y.norm b))
  | .cmp o n a b => y.canon (mkCmp o n (y.norm a) (y.norm b))
  | .sx m n a => y.canon (.sx m n (y.norm a))
  | .zx m a => y.canon (mkZx m (y.norm a))
  | .sel p a b => y.canon (.sel (y.norm p) (y.norm a) (y.norm b))
  | e => y.canon e

def forget (y : Sy) (x : Nat) : Sy :=
  { y with regs := y.regs.filter (fun p => !p.2.uses x), eqs := y.eqs.filter (fun p => !p.1.uses x && !p.2.uses x),
           slots := y.slots.filter fun p => !p.2.uses x }

def learn (y : Sy) (x n : Nat) (e : E) : Option Sy :=
  if e.uses x then none
  else
    let z := y.forget x
    if e.leaf then some { z with eqs := (.v x n, e) :: z.eqs }
    else
      let w := { z with eqs := (e, .v x n) :: z.eqs }
      some { w with regs := w.regs.map fun p => (p.1, w.norm p.2) }

def give (y : Sy) (d : Reg) (x n : Nat) : Sy :=
  let z := y.forget x
  { z with pc := z.pc + 1, regs := (d, .v x n) :: z.regs.filter (·.1 != d) }

def holds (y : Sy) (r : Reg) (e : E) : Bool := find y.regs r == some e

end Sy

structure Cx where
  K : Kit
  fn : Func
  blocks : Array Ir.Block
  start : Nat → Option Nat
  fail : Nat → Option Nat
  stop : Nat → Bool
  inv : Nat → List (Reg × E)
  live : Nat → Bool
  err : Reg
  seq : Reg
  prog : Bool := false
  ret : Option (Ir.Ty × String) := none
  slots : List ((String × Nat) × E) := []

def seqE : E := .zx 32 (.par 1)

namespace Cx

def go (c : Cx) (y : Sy) : Option Sy := advance c.fn c.stop (c.fn.body.size + 1) y

def record (c : Cx) (y : Sy) : Bool := y.holds c.err (.par 0) && y.holds c.seq seqE

def known (c : Cx) (y : Sy) : Bool := c.prog || c.record y

def mark (c : Cx) (site : Option Nat) (k : Nat) : Option Nat :=
  if c.prog then some (callOf site (kindOf k)) else if k < 4 then some (codeOf site k) else none

def traps (c : Cx) (site : Option Nat) (y : Sy) : List (E × Nat) → Option (Option Sy)
  | [] => some (some y)
  | (e, k) :: l =>
    let e := y.norm e
    if e = .k 0#64 then c.traps site y l
    else match c.go y with
    | none => none
    | some z =>
      if c.known z && (c.mark site k).isSome then
        if e = .k 1#64 then if c.fail z.pc = c.mark site k then some none else none
        else match c.fn.body[z.pc]? with
        | some (.instr (some g) (.bra l')) => match c.fn.target l' with
          | some t =>
            if g.typed && !g.neg && z.holds g.p e && c.fail t == c.mark site k then
              c.traps site { z with pc := z.pc + 1, eqs := if k = 2 then (e, .k 0#64) :: z.eqs else z.eqs } l
            else none
          | none => none
        | _ => none
      else none

def anyArg (c : Cx) (n : Nat) : Ir.Opnd → Option E
  | .val x => some (.v x n)
  | .int z t =>
    if c.K.litInt t then some (.k (keep n (BitVec.ofInt 64 z)))
    else if c.K.litBool t && (z == 0 || z == 1) then some (.k (keep n (bit (z != 0))))
    else none
  | .float w b => some (.k (keep n (wordOf (Ir.bytesF w b))))
  | _ => none

def aim (c : Cx) (a : E) : Nat → Sy → Option Sy
  | 0, _ => none
  | n + 1, y => do
    let z ← c.go y
    if c.prog then
      match c.fn.body[z.pc]? with
      | some (.instr none (.isspacep sp p r)) =>
        if (Instr.isspacep sp p r).typed = true ∧ (sp = .loc ∨ sp = .shared ∨ sp = .const) ∧ z.holds r (z.norm a) = true then
          c.aim a n (z.set p (.k 0#64)) else none
      | some (.instr none (.cvtaTo .glob d (.reg r))) =>
        if (Instr.cvtaTo .glob d (.reg r)).typed = true ∧ d.cls = .b64 ∧ z.holds r (z.norm a) = true then some (z.set d (z.norm a)) else none
      | _ => some z
    else some z

def near (c : Cx) (y : Sy) (t : Ir.Ty) (a : E) : Option Sy := if 0 < (c.K.T.lay t).size then c.aim a 5 y else none

inductive MemKind | num (n : Nat) | flag

def memKind (c : Cx) (t : Ir.Ty) (mt : Ptx.Ty) : Option MemKind :=
  if (c.K.T.lay t).size ≠ mt.bytes then none
  else match c.K.T.key t with
  | .int s w => if mt.bits = w.bits ∧ mt.float = false ∧ (mt.signed = s ∨ 16 ≤ w.bits) then some (.num (regW w.bits)) else none
  | .bool => if mt = .u8 then some .flag else none
  | .float .f32 => if mt = .f32 then some (.num 32) else none
  | .float .f64 => if mt = .f64 then some (.num 64) else none
  | .ref _ u | .ptr _ u => if mt.bits = 64 ∧ mt.float = false ∧ c.K.T.wide u = false then some (.num 64) else none
  | _ => none

def load (c : Cx) (y : Sy) (x : Nat) (t : Ir.Ty) (p : Ir.Opnd) : Option Sy := do
  let a ← c.K.ptrArg p
  let z ← c.near y t a
  match c.fn.body[z.pc]? with
  | some (.instr none (.ld none .glob mt [d] ⟨.reg r, 0⟩)) =>
    if (Instr.ld none .glob mt [d] ⟨.reg r, 0⟩).typed && z.holds r (z.norm a) then
      match c.memKind t mt with
      | some (.num n) => if d.cls.bits = n then some (z.give d x n) else none
      | some .flag => match c.fn.body[z.pc + 1]? with
        | some (.instr none (.setp .ne .u16 q (.reg d') (.imm (.dec 0)))) =>
          if d' = d ∧ d.cls = .b16 ∧ q.cls = .pred ∧ (Instr.setp .ne .u16 q (.reg d') (.imm (.dec 0))).typed = true then
            some (({ z with regs := z.regs.filter (·.1 != d), pc := z.pc + 1 }).give q x 1) else none
        | _ => none
      | none => none
    else none
  | _ => none

def storeArg (c : Cx) (t : Ir.Ty) (v : Ir.Opnd) : Option E :=
  match c.K.T.key t with
  | .int s w => c.K.intArg s w.bits v
  | .ref _ _ | .ptr _ _ => c.K.ptrArg v
  | .float w => match v with
    | .val x => if c.K.keyOf x = some (.float w) then some (.v x (8 * w.bytes)) else none
    | .float w' b => if w' = w then some (.k (keep (8 * w.bytes) (wordOf (Ir.bytesF w' b)))) else none
    | _ => none
  | _ => none

def store (c : Cx) (y : Sy) (pt : Ir.Ty) (p v : Ir.Opnd) : Option Sy := do
  let a ← c.K.ptrArg p
  let z ← c.near y (c.K.T.pointee pt) a
  match c.fn.body[z.pc]? with
  | some (.instr none (.st none .glob mt ⟨.reg r, 0⟩ [.reg q])) =>
    if (Instr.st none .glob mt ⟨.reg r, 0⟩ [.reg q]).typed && z.holds r (z.norm a) then
      match c.memKind (c.K.T.pointee pt) mt with
      | some (.num _) => do
        let e ← c.storeArg (c.K.T.pointee pt) v
        if z.holds q (z.norm e) then some { z with pc := z.pc + 1 } else none
      | some .flag => do
        let e ← c.K.boolArg v
        if z.holds q (z.norm (.sel e (.k 1#64) (.k 0#64))) then some { z with pc := z.pc + 1 } else none
      | none => none
    else none
  | _ => none

def answer (c : Cx) (y : Sy) (t : Ir.Ty) (name : String) (v : Ir.Opnd) : Option Sy := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr none (.st none .param mt ⟨.sym n, 0⟩ [.reg q])) =>
    if (Instr.st none .param mt ⟨.sym n, 0⟩ [.reg q]).typed && n == name then
      match c.memKind t mt with
      | some (.num _) => do
        let e ← c.storeArg t v
        if z.holds q (z.norm e) then some { z with pc := z.pc + 1 } else none
      | some .flag => do
        let e ← c.K.boolArg v
        if z.holds q (z.norm (.sel e (.k 1#64) (.k 0#64))) then some { z with pc := z.pc + 1 } else none
      | none => none
    else none
  | _ => none

def back (c : Cx) (y : Sy) : Bool :=
  match c.go y with
  | some z => c.fn.body[z.pc]? == some (.instr none .ret)
  | none => false

def plain (c : Cx) (y : Sy) (i : Ir.Inst) : Option (Option Sy) := do
  let l ← low c.K i
  match ← c.traps i.site y l.1 with
  | none => some none
  | some z => match l.2, i.res with
    | some (n, e), some x => (z.learn x n (z.norm e)).map some
    | none, none => some (some z)
    | _, _ => none

def realBin : Ir.Arith → Option Ptx.Bin
  | .add => some .addRn
  | .sub => some .subRn
  | .mul => some .mulRn
  | .div => some .divRn
  | _ => none

def realTy : Ir.FltW → Option Ptx.Ty
  | .f32 => some .f32
  | .f64 => some .f64
  | _ => none

def realArg (c : Cx) (w : Ir.FltW) : Ir.Opnd → Option E
  | .val x => if c.K.keyOf x = some (.float w) then some (.v x (8 * w.bytes)) else none
  | .float w' b => if w' = w then some (.k (keep (8 * w.bytes) (wordOf (Ir.bytesF w' b)))) else none
  | _ => none

def keyAt (T : Ir.Types) (u : Option Ir.Ty) : Ir.Key := match u with | some u => T.key u | none => .int true .w64

def intTy : Bool → Ir.IntW → Option Ptx.Ty
  | true, .w8 | true, .w16 => some .s16
  | false, .w8 | false, .w16 => some .u16
  | true, .w32 => some .s32
  | false, .w32 => some .u32
  | true, .w64 | true, .size => some .s64
  | false, .w64 | false, .size => some .u64

def realCmp : Ir.Total → Option Ptx.Cmp
  | .eq => some .eq
  | .ne => some .neu
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

def staticName (k : Nat) : String := s!"__stave_static_{k}"

inductive Direct
  | two (op : Ptx.Bin) (ty : Ptx.Ty) (p q : E) (n : Nat)
  | conv (r : Option Ptx.Rnd) (dt st : Ptx.Ty) (p : E) (n : Nat)
  | test (o : Ptx.Cmp) (ty : Ptx.Ty) (p q : E)
  | whole (dt st : Ptx.Ty) (p : E) (n : Nat)
  | one (op : Ptx.Un) (ty : Ptx.Ty) (p : E) (n : Nat)
  | three (op : Ptx.Tern) (ty : Ptx.Ty) (p q r : E) (n : Nat)
  | calc (p : E) (n : Nat)

def realFn (ty : Ptx.Ty) (p : E) : Ir.FltOp → Option Direct
  | .sqrt => some (.one .sqrtRn ty p ty.bits)
  | .floor => some (.conv (some .rmi) ty ty p ty.bits)
  | .ceil => some (.conv (some .rpi) ty ty p ty.bits)
  | .round => some (.conv (some .rni) ty ty p ty.bits)
  | .trunc => some (.conv (some .rzi) ty ty p ty.bits)
  | .abs => some (.calc (.bin .and ty.bits p (.k (BitVec.ofNat 64 (2 ^ (ty.bits - 1) - 1)))) ty.bits)
  | _ => none

def direct (c : Cx) (t : Ir.Ty) (op : Ir.Op) (as : List Ir.Opnd) (ks : List Ir.Key) : Option Direct :=
  match op, as, ks, c.K.T.key t with
  | .arith .neg, [a], [.float u], .float w => do
    let ty ← realTy w
    let p ← c.realArg w a
    if u = w then some (.calc (.bin .xor ty.bits p (.k (BitVec.ofNat 64 (2 ^ (ty.bits - 1))))) ty.bits) else none
  | .arith o, [a, b], [.float u, .float v], .float w => do
    let ty ← realTy w
    let op ← realBin o
    let p ← c.realArg w a
    let q ← c.realArg w b
    if u = w ∧ v = w then some (.two op ty p q ty.bits) else none
  | .flt o, [a], [.float u], .float w => do
    let ty ← realTy w
    let p ← c.realArg w a
    if u = w then realFn ty p o else none
  | .flt .fma, [a, b, d], [.float u, .float v, .float x], .float w => do
    let ty ← realTy w
    let p ← c.realArg w a
    let q ← c.realArg w b
    let r ← c.realArg w d
    if u = w ∧ v = w ∧ x = w then some (.three .fmaRn ty p q r ty.bits) else none
  | .total o, [a, b], [.float w, .float v], .bool => do
    let ty ← realTy w
    let op ← realCmp o
    let p ← c.realArg w a
    let q ← c.realArg w b
    if v = w then some (.test op ty p q) else none
  | .cast k, [a], [.float u], .float w => do
    let dt ← realTy w
    let st ← realTy u
    let p ← c.realArg u a
    if u ≠ w ∧ k ≠ .try then some (.conv (if dt = .f32 then some .rn else none) dt st p dt.bits) else none
  | .cast .sat, [a], [.float u], .int s iw => do
    let dt ← intTy s iw
    let st ← realTy u
    let p ← c.realArg u a
    if iw ≠ .w8 then some (.whole dt st p dt.bits) else none
  | .cast k, [a], [.int s iw], .float w => do
    let dt ← realTy w
    let st ← intTy s iw
    let p ← c.K.intArg s iw.bits a
    if k ≠ .try then some (.conv (some .rn) dt st p dt.bits) else none
  | _, _, _, _ => none

def meets (z : Sy) (ty : Ptx.Ty) (u : Opnd) (p : E) : Bool :=
  match z.opnd ty u with
  | some u => z.norm u == z.norm p
  | none => false

def lose (z : Sy) (d : Reg) : Sy := { z with regs := z.regs.filter (·.1 != d), pc := z.pc + 1 }

def mend (c : Cx) (z : Sy) (x : Nat) (d : Reg) (st : Ptx.Ty) (p : E) (n : Nat) : Option Sy :=
  match c.fn.body[z.pc]?, c.fn.body[z.pc + 1]? with
  | some (.instr none (.setp .nan ty q u v)), some (.instr none (.selp t d' (.imm (.dec 0)) (.reg d2) q')) =>
    if ty = st ∧ (Instr.setp .nan ty q u v).typed = true ∧ meets z ty u p = true ∧ meets z ty v p = true ∧
        d' = d ∧ d2 = d ∧ q' = q ∧ d ≠ q ∧ (Instr.selp t d' (.imm (.dec 0)) (.reg d2) q').typed = true ∧
        Ptx.Imm.bits t (.dec 0) = some 0#64 ∧ t.signed = false ∧ t.bits = n ∧ q.cls.bits = 1 then
      some ((lose z q).give d x n) else none
  | _, _ => none

def runs (c : Cx) (y : Sy) (x : Nat) (d : Direct) : Option Sy := do
  let z ← c.go y
  match d, c.fn.body[z.pc]? with
  | .two op ty p q n, some (.instr none (.bin op' ty' d u v)) =>
    if op' = op ∧ ty' = ty ∧ (Instr.bin op' ty' d u v).typed = true ∧ d.cls.bits = n ∧ meets z ty u p = true ∧ meets z (op.right ty) v q = true then
      some (z.give d x n) else none
  | .conv r dt st p n, some (.instr none (.cvt r' dt' st' d u)) =>
    if r' = r ∧ dt' = dt ∧ st' = st ∧ (Instr.cvt r' dt' st' d u).typed = true ∧ d.cls.bits = n ∧ meets z st u p = true then
      some (z.give d x n) else none
  | .whole dt st p n, some (.instr none (.cvt (some .rzi) dt' st' d u)) =>
    if dt' = dt ∧ st' = st ∧ (Instr.cvt (some .rzi) dt' st' d u).typed = true ∧ d.cls.bits = n ∧ meets z st u p = true then
      (if Ptx.nanInt dt st = 0 then some (z.give d x n) else c.mend (lose z d) x d st p n) else none
  | .one op ty p n, some (.instr none (.un op' ty' d u)) =>
    if op' = op ∧ ty' = ty ∧ (Instr.un op' ty' d u).typed = true ∧ d.cls.bits = n ∧ meets z ty u p = true then some (z.give d x n) else none
  | .three op ty p q r n, some (.instr none (.tern op' ty' d u v w)) =>
    if op' = op ∧ ty' = ty ∧ (Instr.tern op' ty' d u v w).typed = true ∧ d.cls.bits = n ∧ meets z ty u p = true ∧ meets z ty v q = true ∧
        meets z (op.third ty) w r = true then some (z.give d x n) else none
  | .test o ty p q, some (.instr none (.setp o' ty' d u v)) =>
    if o' = o ∧ ty' = ty ∧ (Instr.setp o' ty' d u v).typed = true ∧ d.cls.bits = 1 ∧ meets z ty u p = true ∧ meets z ty v q = true then
      some (z.give d x 1) else none
  | .calc p n, _ => z.learn x n (z.norm p)
  | _, _ => none

def real (c : Cx) (y : Sy) (i : Ir.Inst) : Option Sy :=
  match i.res, i.ty with
  | some x, some t => (c.direct t i.op i.args (i.tys.map (keyAt c.K.T))).bind (c.runs y x)
  | _, _ => none

def mkBoth (p q : E) : E :=
  match q with
  | .k v => if v = 1#64 then p else if v = 0#64 then .k 0#64 else .bin .and 1 p (.k v)
  | q => .bin .and 1 p q

def signTraps (m n : Nat) (p q : E) : List (E × Nat) :=
  [(mkCmp .eq m q (.k 0#64), 2), (mkBoth (mkCmp .eq m p (.k (W m (-(2 ^ (n - 1)))))) (mkCmp .eq m q (.k (W m (-1)))), 1)]

def split (c : Cx) (y : Sy) (i : Ir.Inst) : Option (Option Sy) :=
  match i.op, i.res, i.ty, i.args with
  | .arith o, some x, some t, [a, b] =>
    match c.K.T.key t, (match o with | .div => some Ptx.Bin.div | .rem => some Ptx.Bin.rem | _ => none) with
    | .int true w, some op => do
      let ty ← intTy true w
      let p ← c.K.intArg true w.bits a
      let q ← c.K.intArg true w.bits b
      if c.K.T.param i.op t (i.tys.map (keyAt c.K.T)) then none
      else match ← c.traps i.site y (signTraps (regW w.bits) w.bits p q) with
        | none => some none
        | some z => (c.runs z x (.two op ty p q (regW w.bits))).map some
    | _, _ => none
  | _, _, _, _ => none

def global (c : Cx) (y : Sy) (i : Ir.Inst) : Option Sy :=
  match i.op, i.res with
  | .staticAddr k, some x => do
    let z ← c.go y
    match c.fn.body[z.pc]? with
    | some (.instr none (.cvta .glob d (.sym n))) =>
      if n = staticName k ∧ d.cls.bits = 64 ∧ (Instr.cvta .glob d (.sym n)).typed = true then some (z.give d x 64) else none
    | _ => none
  | _, _ => none

def inst (c : Cx) (y : Sy) (i : Ir.Inst) : Option (Option Sy) :=
  match i.op, i.res, i.ty, i.args, i.tys with
  | .load, some x, some t, [p], _ => (c.load y x t p).map some
  | .store, none, _, [p, v], some pt :: _ => (c.store y pt p v).map some
  | _, _, _, _, _ => match c.real y i with
    | some z => some (some z)
    | none => match c.split y i with
      | some r => some r
      | none => match c.global y i with
        | some z => some (some z)
        | none => c.plain y i

def argOf : List (Ir.Vid × Ir.Ty) → List Ir.Opnd → Nat → Option Ir.Opnd
  | (p, _) :: ps, a :: as, x => match argOf ps as x with
    | some o => some o
    | none => if p = x then some a else none
  | _, _, _ => none

def edge (c : Cx) (y : Sy) (t : Ir.Target) : Bool :=
  match c.go y, c.blocks[t.blk]? with
  | some z, some b =>
    c.live t.blk && c.start t.blk == some z.pc && t.args.length == b.params.length &&
    decide (z.slots = c.slots) && (b.params.all fun p => c.slots.all fun q => !q.2.uses p.1) &&
    (c.inv t.blk).all fun p =>
      match p.2.subst (fun x n => match argOf b.params t.args x with
        | some o => c.anyArg n o
        | none => some (.v x n)) with
      | some e => z.holds p.1 (z.norm e)
      | none => false
  | _, _ => false

def branch (c : Cx) (y : Sy) (e : E) : Option (Sy × Sy) := do
  let z ← c.go y
  match c.fn.body[z.pc]? with
  | some (.instr (some g) (.bra l)) => do
    let t ← c.fn.target l
    if g.typed && z.holds g.p (z.norm e) then
      let a := { z with pc := t }
      let b := { z with pc := z.pc + 1 }
      some (if g.neg then (b, a) else (a, b))
    else none
  | _ => none

def scrut (c : Cx) : Ir.Opnd → Option (Bool × Ir.IntW × E)
  | .val x => match c.K.keyOf x with
    | some (.int s w) => some (s, w, .v x (regW w.bits))
    | _ => none
  | .int z t => if c.K.litInt t && (Ir.IT.mk true 64).fits z then some (true, .w64, .k (W 64 z)) else none
  | _ => none

def cases (c : Cx) (s : Bool) (w : Ir.IntW) (x : E) (d : Ir.Target) : List (Int × Ir.Target) → Sy → Bool
  | [], y => c.edge y d
  | (z, t) :: cs, y =>
    (Ir.IT.mk s w.bits).fits z &&
    (let e := mkCmp .eq (regW w.bits) x (.k (W (regW w.bits) z))
    if e = .k 0#64 then c.cases s w x d cs y
    else if e = .k 1#64 then c.edge y t
    else match c.branch y e with
      | some (a, b) => c.edge a t && c.cases s w x d cs b
      | none => false)

def term (c : Cx) (y : Sy) : Ir.Term → Bool
  | .br t => c.edge y t
  | .cbr o t f => match c.K.boolArg o with
    | some e => match c.branch y e with
      | some (a, b) => c.edge a t && c.edge b f
      | none => false
    | none => false
  | .ret none => c.back y
  | .ret (some o) => match c.ret with
    | some (t, n) => match c.answer y t n o with
      | some z => c.back z
      | none => false
    | none => false
  | .unreachable => true
  | .switch o cs d => match c.scrut o with
    | some (s, w, x) => c.cases s w x d cs y
    | none => false

def run (c : Cx) (t : Ir.Term) : List Ir.Inst → Sy → Bool
  | [], y => c.term y t
  | i :: is, y => match c.inst y i with
    | none => false
    | some none => true
    | some (some z) => c.run t is z

def block (c : Cx) (b : Nat) : Bool :=
  match c.start b, c.blocks[b]? with
  | some pc, some k =>
    (match c.fn.body[pc]? with | some (.label _) => true | _ => false) && c.run k.term k.insts.toList ⟨pc + 1, c.inv b, [], c.slots⟩
  | _, _ => false

def body (c : Cx) : Bool := (List.range c.blocks.size).all fun b => !c.live b || c.block b

end Cx
end PtxLeaf
