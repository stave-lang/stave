import Ir.Act
import Wasm.Float

set_option autoImplicit false

namespace Wasm

def bool (b : Bool) : Value := .i32 (if b then 1 else 0)

section Int

variable {w : Nat}

def IntRel.eval (op : IntRel) (a b : BitVec w) : Bool :=
  match op with
  | .eq => a == b | .ne => a != b
  | .ltS => a.slt b | .ltU => a.ult b | .gtS => b.slt a | .gtU => b.ult a
  | .leS => a.sle b | .leU => a.ule b | .geS => b.sle a | .geU => b.ule a

def IntUn.eval (op : IntUn) (a : BitVec w) : BitVec w :=
  match op with
  | .clz => BitVec.ofNat w ((Ir.bitsOf w a.toNat).reverse.takeWhile (!·)).length
  | .ctz => BitVec.ofNat w ((Ir.bitsOf w a.toNat).takeWhile (!·)).length
  | .popcnt => BitVec.ofNat w ((Ir.bitsOf w a.toNat).filter id).length

def IntBin.eval (op : IntBin) (a b : BitVec w) : Except Trap (BitVec w) :=
  match op with
  | .add => .ok (a + b)
  | .sub => .ok (a - b)
  | .mul => .ok (a * b)
  | .divS => if b = 0 then .error .divZero else if a = BitVec.intMin w ∧ b = BitVec.allOnes w then .error .divOverflow else .ok (a.sdiv b)
  | .divU => if b = 0 then .error .divZero else .ok (a.udiv b)
  | .remS => if b = 0 then .error .divZero else .ok (a.srem b)
  | .remU => if b = 0 then .error .divZero else .ok (a.umod b)
  | .and => .ok (a &&& b)
  | .or => .ok (a ||| b)
  | .xor => .ok (a ^^^ b)
  | .shl => .ok (a <<< (b.toNat % w))
  | .shrS => .ok (a.sshiftRight (b.toNat % w))
  | .shrU => .ok (a >>> (b.toNat % w))
  | .rotl => .ok (a.rotateLeft (b.toNat % w))
  | .rotr => .ok (a.rotateRight (b.toNat % w))

end Int

def LoadOp.value (op : LoadOp) (n : Nat) : Value :=
  match op with
  | .i32 => .i32 (BitVec.ofNat 32 n)
  | .i64 => .i64 (BitVec.ofNat 64 n)
  | .f32 => .f32 (BitVec.ofNat 32 n)
  | .f64 => .f64 (BitVec.ofNat 64 n)
  | .s8 => .i32 ((BitVec.ofNat 8 n).signExtend 32)
  | .u8 => .i32 ((BitVec.ofNat 8 n).setWidth 32)
  | .s16 => .i32 ((BitVec.ofNat 16 n).signExtend 32)
  | .u16 => .i32 ((BitVec.ofNat 16 n).setWidth 32)

def StoreOp.number (op : StoreOp) (v : Value) : Option Nat :=
  match op, v with
  | .i32, .i32 x | .b8, .i32 x | .b16, .i32 x | .f32, .f32 x => some x.toNat
  | .i64, .i64 x | .f64, .f64 x => some x.toNat
  | _, _ => none

def Cvt.eval (op : Cvt) (v : Value) : Option Value :=
  match op, v with
  | .wrap, .i64 x => some (.i32 (x.setWidth 32))
  | .extendS, .i32 x => some (.i64 (x.signExtend 64))
  | .extendU, .i32 x => some (.i64 (x.setWidth 64))
  | .ext8, .i32 x => some (.i32 ((x.setWidth 8).signExtend 32))
  | .ext16, .i32 x => some (.i32 ((x.setWidth 16).signExtend 32))
  | .convert t .i32 signed, .i32 x => some (t.ofInt (if signed then x.toInt else x.toNat))
  | .convert t .i64 signed, .i64 x => some (t.ofInt (if signed then x.toInt else x.toNat))
  | .truncSat .i32 t signed, v => (t.number? v).map fun x => .i32 (t.sat signed x)
  | .truncSat .i64 t signed, v => (t.number? v).map fun x => .i64 (t.sat signed x)
  | .bitsOfF32, .f32 x => some (.i32 x)
  | .bitsOfF64, .f64 x => some (.i64 x)
  | .f32OfBits, .i32 x => some (.f32 x)
  | .f64OfBits, .i64 x => some (.f64 x)
  | _, _ => none

def growTo (m : Memory) (most n : Nat) (st : List Value) : Value → Option (List Value × Memory)
  | .i32 r =>
    if r = BitVec.allOnes 32 then some (.i32 r :: st, m)
    else if r = BitVec.ofNat 32 m.pages ∧ m.pages + n ≤ most then some (.i32 r :: st, m.grown n)
    else none
  | _ => none

def plain (most : Nat) (i : Instr) (st : List Value) (m : Memory) : Eff :=
  match i, st with
  | .nop, st => .ok st m
  | .drop, _ :: st => .ok st m
  | .select, .i32 c :: b :: a :: st => .ok ((if c = 0 then b else a) :: st) m
  | .i32Const v, st => .ok (.i32 v :: st) m
  | .i64Const v, st => .ok (.i64 v :: st) m
  | .f32Const v, st => .ok (.f32 v :: st) m
  | .f64Const v, st => .ok (.f64 v :: st) m
  | .eqz .i32, .i32 a :: st => .ok (bool (a == 0) :: st) m
  | .eqz .i64, .i64 a :: st => .ok (bool (a == 0) :: st) m
  | .intRel .i32 op, .i32 b :: .i32 a :: st => .ok (bool (op.eval a b) :: st) m
  | .intRel .i64 op, .i64 b :: .i64 a :: st => .ok (bool (op.eval a b) :: st) m
  | .intUn .i32 op, .i32 a :: st => .ok (.i32 (op.eval a) :: st) m
  | .intUn .i64 op, .i64 a :: st => .ok (.i64 (op.eval a) :: st) m
  | .intBin .i32 op, .i32 b :: .i32 a :: st => match op.eval a b with
    | .ok v => .ok (.i32 v :: st) m
    | .error k => .trap k
  | .intBin .i64 op, .i64 b :: .i64 a :: st => match op.eval a b with
    | .ok v => .ok (.i64 v :: st) m
    | .error k => .trap k
  | .fltRel t op, b :: a :: st => match t.number? a, t.number? b with
    | some x, some y => .ok (bool (op.eval t.fmt x y) :: st) m
    | _, _ => .stuck .badStack
  | .fltUn t op, a :: st => match t.number? a with
    | some x => t.result (op.keeps) (t.fmt.loose [x]) (op.eval t.fmt x) st m
    | none => .stuck .badStack
  | .fltBin t op, b :: a :: st => match t.number? a, t.number? b with
    | some x, some y => t.result (op.keeps) (t.fmt.loose [x, y]) (op.eval t.fmt x y) st m
    | _, _ => .stuck .badStack
  | .cvt .demote, .f64 a :: st => FltTy.f32.result false (FltTy.f64.fmt.loose [a.toNat]) (FltTy.f64.fmt.convert FltTy.f32.fmt a.toNat) st m
  | .cvt .promote, .f32 a :: st => FltTy.f64.result false (FltTy.f32.fmt.loose [a.toNat]) (FltTy.f32.fmt.convert FltTy.f64.fmt a.toNat) st m
  | .cvt op, a :: st => match op.eval a with
    | some v => .ok (v :: st) m
    | none => .stuck (.unmodeled (.cvt op))
  | .load op x, .i32 a :: st => match m.load (a.toNat + x.offset) op.bytes with
    | some n => .ok (op.value n :: st) m
    | none => .trap .memory
  | .store op x, v :: .i32 a :: st => match op.number v with
    | none => .stuck .badStack
    | some n => match m.store (a.toNat + x.offset) op.bytes n with
      | some m => .ok st m
      | none => .trap .memory
  | .memorySize, st => .ok (.i32 (BitVec.ofNat 32 m.pages) :: st) m
  | .memoryGrow, .i32 n :: st => .ask (.grow n.toNat) (growTo m most n.toNat st)
  | .memoryCopy, .i32 n :: .i32 s :: .i32 d :: st =>
    if s.toNat + n.toNat ≤ m.size ∧ d.toNat + n.toNat ≤ m.size then .ok st (m.put d.toNat (m.slice s.toNat n.toNat))
    else .trap .memory
  | .memoryFill, .i32 n :: .i32 v :: .i32 d :: st =>
    if d.toNat + n.toNat ≤ m.size then .ok st (m.put d.toNat (List.replicate n.toNat (UInt8.ofNat v.toNat)))
    else .trap .memory
  | .vec v, st => v.exec st m
  | i, _ => .stuck (.unmodeled i)

def leave (s : State) (fr : Frame) (rest : List Frame) : Out :=
  if fr.stack.length < fr.arity then .stuck .badStack
  else match rest with
    | [] => .done (fr.stack.take fr.arity) s
    | g :: tl => .next { s with frames := { g with stack := fr.stack.take fr.arity ++ g.stack } :: tl, left := s.left + 1 }

def branch (s : State) (fr : Frame) (rest : List Frame) (l : Nat) : Out :=
  if l = fr.labels.length then leave s fr rest
  else match fr.labels[l]? with
    | none => .stuck .badLabel
    | some b =>
      if fr.stack.length < b.arity + b.height then .stuck .badStack
      else .next { s with frames := { fr with
        pc := b.cont
        stack := fr.stack.take b.arity ++ fr.stack.drop (fr.stack.length - b.height)
        labels := fr.labels.drop (l + 1) } :: rest }

def invoke (M : Module) (s : State) (fr : Frame) (rest : List Frame) (f : Nat) : Out :=
  match M.sig? f with
  | none => .stuck .badIndex
  | some t =>
    if fr.stack.length < t.params.length then .stuck .badStack
    else match M.activation f (fr.stack.take t.params.length).reverse with
      | none => .stuck (.host f)
      | some g =>
        if s.left = 0 then .full
        else .next { s with
          frames := g :: { fr with pc := fr.pc + 1, stack := fr.stack.drop t.params.length } :: rest
          left := s.left - 1 }

def Frame.go (fr : Frame) (st : List Value) : Frame := { fr with pc := fr.pc + 1, stack := st }

def Module.mostPages (M : Module) : Nat := min maxPages ((M.memory.bind (·.max)).getD maxPages)

def exec (M : Module) (b : Body) (s : State) (fr : Frame) (rest : List Frame) (i : Instr) : Out :=
  match i, fr.stack with
  | .unreachable, _ => .trap .unreachable
  | .block t, st => match b.span fr.pc with
    | none => .stuck .badLabel
    | some e => .next { s with frames := { fr with pc := fr.pc + 1, labels := ⟨e.stop + 1, t.arity, st.length⟩ :: fr.labels } :: rest }
  | .loop _, st => .next { s with frames := { fr with pc := fr.pc + 1, labels := ⟨fr.pc, 0, st.length⟩ :: fr.labels } :: rest }
  | .if_ t, .i32 c :: st => match b.span fr.pc with
    | none => .stuck .badLabel
    | some e =>
      let l : Label := ⟨e.stop + 1, t.arity, st.length⟩
      if c ≠ 0 then .next { s with frames := { fr with pc := fr.pc + 1, stack := st, labels := l :: fr.labels } :: rest }
      else match e.other with
        | some p => .next { s with frames := { fr with pc := p + 1, stack := st, labels := l :: fr.labels } :: rest }
        | none => .next { s with frames := { fr with pc := e.stop + 1, stack := st } :: rest }
  | .else_, _ => match fr.labels with
    | [] => .stuck .badLabel
    | l :: ls => .next { s with frames := { fr with pc := l.cont, labels := ls } :: rest }
  | .end_, _ => match fr.labels with
    | [] => leave s fr rest
    | _ :: ls => .next { s with frames := { fr with pc := fr.pc + 1, labels := ls } :: rest }
  | .br l, _ => branch s fr rest l
  | .brIf l, .i32 c :: st =>
    if c = 0 then .next { s with frames := fr.go st :: rest } else branch s { fr with stack := st } rest l
  | .brTable ls d, .i32 c :: st => branch s { fr with stack := st } rest ((ls[c.toNat]?).getD d)
  | .return_, _ => leave s fr rest
  | .call f, _ => invoke M s fr rest f
  | .callIndirect ty, .i32 c :: st =>
    if M.tableSize ≤ c.toNat then .trap .table
    else match M.slot c.toNat with
      | none => .trap .null
      | some f => match M.types[ty]? with
        | none => .stuck .badIndex
        | some t => if M.sig? f = some t then invoke M s { fr with stack := st } rest f else .trap .signature
  | .localGet x, st => match fr.locals[x]? with
    | none => .stuck .badIndex
    | some v => .next { s with frames := fr.go (v :: st) :: rest }
  | .localSet x, v :: st =>
    if x < fr.locals.length then .next { s with frames := { fr.go st with locals := fr.locals.set x v } :: rest }
    else .stuck .badIndex
  | .localTee x, v :: st =>
    if x < fr.locals.length then .next { s with frames := { fr.go (v :: st) with locals := fr.locals.set x v } :: rest }
    else .stuck .badIndex
  | .globalGet x, st => match s.globals[x]? with
    | none => .stuck .badIndex
    | some v => .next { s with frames := fr.go (v :: st) :: rest }
  | .globalSet x, v :: st =>
    if x < s.globals.length then .next { s with frames := fr.go st :: rest, globals := s.globals.set x v }
    else .stuck .badIndex
  | i, st => match plain M.mostPages i st s.mem with
    | .ok st m => .next { s with frames := fr.go st :: rest, mem := m }
    | .trap k => .trap k
    | .stuck w => .stuck w
    | .ask q k => .ask q fun v => (k v).map fun p => { s with frames := fr.go p.1 :: rest, mem := p.2 }

def step (M : Module) (s : State) : Out :=
  match s.frames with
  | [] => .stuck .noFrame
  | fr :: rest =>
    match M.body? fr.fn with
    | none => .stuck .badIndex
    | some b => match b.code[fr.pc]? with
      | none => .stuck .noCode
      | some i => exec M b s fr rest i

inductive Steps (M : Module) : State → State → Prop
  | here (s : State) : Steps M s s
  | more {s t u : State} : step M s = .next t → Steps M t u → Steps M s u

theorem Steps.trans {M : Module} {s t u : State} (h : Steps M s t) (k : Steps M t u) : Steps M s u := by
  induction h with
  | here => exact k
  | more e _ ih => exact .more e (ih k)

inductive Goes (M : Module) : State → State → Prop
  | here (s : State) : Goes M s s
  | next {s t u : State} : step M s = .next t → Goes M t u → Goes M s u
  | reply {s t u : State} {q : Ask} {k : Value → Option State} (v : Value) : step M s = .ask q k → k v = some t → Goes M t u → Goes M s u

theorem Steps.goes {M : Module} {s t : State} (h : Steps M s t) : Goes M s t := by
  induction h with
  | here => exact .here _
  | more e _ ih => exact .next e ih

theorem Goes.trans {M : Module} {s t u : State} (h : Goes M s t) (k : Goes M t u) : Goes M s u := by
  induction h with
  | here => exact k
  | next e _ ih => exact .next e (ih k)
  | reply v e r _ ih => exact .reply v e r (ih k)

theorem Steps.linear {M : Module} {s t u : State} (h : Steps M s t) (k : Steps M s u) : Steps M t u ∨ Steps M u t := by
  induction h with
  | here => exact .inl k
  | more e h ih =>
    cases k with
    | here => exact .inr (.more e h)
    | more e' k =>
      rw [e] at e'
      cases e'
      exact ih k

theorem Steps.stop {M : Module} {s t u : State} (h : Steps M s t) (k : Steps M s u) (ht : ∀ v, step M t ≠ .next v)
    (hu : ∀ v, step M u ≠ .next v) : t = u := by
  rcases h.linear k with h | h <;> cases h with
  | here => rfl
  | more e _ => first | exact absurd e (ht _) | exact absurd e (hu _)

theorem step_eq {M : Module} {s : State} {fr : Frame} {rest : List Frame} {b : Body} {i : Instr}
    (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) (hi : b.code[fr.pc]? = some i) :
    step M s = exec M b s fr rest i := by
  unfold step
  rw [h]
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]

end Wasm
