import Wasm.Code
import Wasm.VecType

set_option autoImplicit false

namespace Wasm

def IntTy.val : IntTy → ValTy | .i32 => .i32 | .i64 => .i64
def FltTy.val : FltTy → ValTy | .f32 => .f32 | .f64 => .f64

def LoadOp.type : LoadOp → ValTy | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | _ => .i32
def StoreOp.type : StoreOp → ValTy | .i64 => .i64 | .f32 => .f32 | .f64 => .f64 | _ => .i32

def Cvt.source : Cvt → ValTy
  | .wrap => .i64 | .extendS | .extendU | .ext8 | .ext16 => .i32
  | .convert _ s _ => s.val | .truncSat _ s _ => s.val
  | .demote => .f64 | .promote => .f32
  | .bitsOfF32 => .f32 | .bitsOfF64 => .f64 | .f32OfBits => .i32 | .f64OfBits => .i64

def Cvt.target : Cvt → ValTy
  | .wrap | .ext8 | .ext16 => .i32 | .extendS | .extendU => .i64
  | .convert t _ _ => t.val | .truncSat t _ _ => t.val
  | .demote => .f32 | .promote => .f64
  | .bitsOfF32 => .i32 | .bitsOfF64 => .i64 | .f32OfBits => .f32 | .f64OfBits => .f64

structure Sig where
  takes : List ValTy
  gives : Option ValTy
deriving DecidableEq, Repr

def MemArg.sound (m : MemArg) (n : Nat) : Bool := 2 ^ m.align ≤ n && m.offset < 2 ^ 32

def Instr.sig : Instr → Option Sig
  | .nop => some ⟨[], none⟩
  | .load op m => if m.sound op.bytes then some ⟨[.i32], some op.type⟩ else none
  | .store op m => if m.sound op.bytes then some ⟨[op.type, .i32], none⟩ else none
  | .memorySize => some ⟨[], some .i32⟩
  | .memoryGrow => some ⟨[.i32], some .i32⟩
  | .memoryCopy | .memoryFill => some ⟨[.i32, .i32, .i32], none⟩
  | .i32Const _ => some ⟨[], some .i32⟩ | .i64Const _ => some ⟨[], some .i64⟩
  | .f32Const _ => some ⟨[], some .f32⟩ | .f64Const _ => some ⟨[], some .f64⟩
  | .eqz t => some ⟨[t.val], some .i32⟩
  | .intRel t _ => some ⟨[t.val, t.val], some .i32⟩
  | .intUn t _ => some ⟨[t.val], some t.val⟩
  | .intBin t _ => some ⟨[t.val, t.val], some t.val⟩
  | .fltRel t _ => some ⟨[t.val, t.val], some .i32⟩
  | .fltUn t _ => some ⟨[t.val], some t.val⟩
  | .fltBin t _ => some ⟨[t.val, t.val], some t.val⟩
  | .cvt c => some ⟨[c.source], some c.target⟩
  | .vec v => v.sig.map fun s => ⟨s.pops, s.push⟩
  | _ => none

def Instr.usesMemory : Instr → Bool
  | .load _ _ | .store _ _ | .memorySize | .memoryGrow | .memoryCopy | .memoryFill | .vec (.mem _ _) | .vec (.memLane _ _ _) => true
  | _ => false

inductive Kind | block | loop | cond | other deriving DecidableEq, Repr

structure Ctrl where
  kind : Kind
  pos : Nat
  type : BlockTy
  base : List (Option ValTy)
  out : Bool
deriving DecidableEq, Repr

def BlockTy.list : BlockTy → List ValTy | .empty => [] | .val t => [t]

def Ctrl.label (c : Ctrl) : List ValTy := if c.kind = .loop then [] else c.type.list

structure Typing where
  vals : List (Option ValTy)
  dead : Bool
  ctrls : List Ctrl
deriving DecidableEq, Repr

namespace Typing

def pop (s : Typing) (t : ValTy) : Option Typing :=
  match s.vals with
  | [] => if s.dead then some s else none
  | v :: vs => if v = none ∨ v = some t then some { s with vals := vs } else none

def pops (s : Typing) : List ValTy → Option Typing
  | [] => some s
  | t :: ts => (s.pop t).bind (·.pops ts)

def popAny (s : Typing) : Option (Option ValTy × Typing) :=
  match s.vals with
  | [] => if s.dead then some (none, s) else none
  | v :: vs => some (v, { s with vals := vs })

def push (s : Typing) (t : ValTy) : Typing := { s with vals := some t :: s.vals }

def pushes (s : Typing) (ts : List ValTy) : Typing := { s with vals := ts.map some ++ s.vals }

def stop (s : Typing) : Typing := { s with vals := [], dead := true }

def ends (s : Typing) (ts : List ValTy) : Bool :=
  match s.pops ts with
  | some r => r.vals.isEmpty
  | none => false

def enter (s : Typing) (k : Kind) (pc : Nat) (t : BlockTy) : Typing := ⟨[], false, ⟨k, pc, t, s.vals, s.dead⟩ :: s.ctrls⟩

end Typing

structure Ctx where
  mod : Module
  locals : Array ValTy
  results : List ValTy

def Ctx.target (C : Ctx) (s : Typing) (l : Nat) : Option (List ValTy) :=
  if l = s.ctrls.length then some C.results.reverse else s.ctrls[l]?.map Ctrl.label

def check (C : Ctx) (pc : Nat) (i : Instr) (s : Typing) : Option Typing :=
  match i with
  | .unreachable => some s.stop
  | .block t => some (s.enter .block pc t)
  | .loop t => some (s.enter .loop pc t)
  | .if_ t => (s.pop .i32).map fun s => s.enter .cond pc t
  | .else_ => match s.ctrls with
    | [] => none
    | c :: cs => if c.kind = .cond ∧ s.ends c.type.list = true then some ⟨[], false, { c with kind := .other } :: cs⟩ else none
  | .end_ => match s.ctrls with
    | [] => none
    | c :: cs =>
      if s.ends c.type.list = true ∧ (c.kind = .cond → c.type = .empty) then some ⟨c.type.list.map some ++ c.base, c.out, cs⟩ else none
  | .br l => (C.target s l).bind fun ts => (s.pops ts).map Typing.stop
  | .brIf l => (s.pop .i32).bind fun s => (C.target s l).bind fun ts => (s.pops ts).map (·.pushes ts)
  | .brTable ls d => (s.pop .i32).bind fun s => (C.target s d).bind fun ts =>
      if (ls.all fun l => (C.target s l).any fun us => us.length == ts.length && (s.pops us).isSome) = true then (s.pops ts).map Typing.stop
      else none
  | .return_ => (s.pops C.results.reverse).map Typing.stop
  | .call f => (C.mod.sig? f).bind fun t => (s.pops t.params.reverse).map (·.pushes t.results.reverse)
  | .callIndirect ty =>
    if C.mod.table.isSome then
      (s.pop .i32).bind fun s => (C.mod.types[ty]?).bind fun t => (s.pops t.params.reverse).map (·.pushes t.results.reverse)
    else none
  | .drop => s.popAny.map (·.2)
  | .select => (s.pop .i32).bind fun s => s.popAny.bind fun (a, s) => s.popAny.bind fun (b, s) =>
      if a = b ∨ a = none ∨ b = none then some { s with vals := (if a = none then b else a) :: s.vals } else none
  | .localGet x => (C.locals[x]?).map s.push
  | .localSet x => (C.locals[x]?).bind s.pop
  | .localTee x => (C.locals[x]?).bind fun t => (s.pop t).map (·.push t)
  | .globalGet x => (C.mod.globals[x]?).map fun g => s.push g.type
  | .globalSet x => (C.mod.globals[x]?).bind fun g => if g.mutable then s.pop g.type else none
  | i =>
    if i.usesMemory = true ∧ C.mod.memory = none then none
    else i.sig.bind fun g => (s.pops g.takes).map (·.pushes g.gives.toList)

def walk (C : Ctx) (code : Array Instr) : Nat → Nat → Typing → Except Nat Unit
  | 0, pc, _ => .error pc
  | n + 1, pc, s =>
    match code[pc]? with
    | none => .error pc
    | some i =>
      if pc + 1 = code.size then
        if i = .end_ ∧ s.ctrls = [] ∧ s.ends C.results.reverse = true then .ok () else .error pc
      else match check C pc i s with
        | none => .error pc
        | some s => walk C code n (pc + 1) s

def Typing.first : Typing := ⟨[], false, []⟩

def Body.expand (b : Body) : List ValTy := b.locals.flatMap fun p => List.replicate p.1 p.2

def Module.ctx (M : Module) (t : FuncTy) (b : Body) : Ctx := ⟨M, (t.params ++ b.expand).toArray, t.results⟩

def mostLocals : Nat := 50000

def Module.checkBody (M : Module) (f : Nat) (b : Body) : Except Nat Unit :=
  if mostLocals < (b.locals.map (·.1)).sum then .error 0
  else match M.sig? f with
    | none => .error 0
    | some t => walk (M.ctx t b) b.code b.code.size 0 .first

def constTy : Instr → Option ValTy
  | .i32Const _ => some .i32 | .i64Const _ => some .i64 | .f32Const _ => some .f32 | .f64Const _ => some .f64
  | .vec (.const _) => some .v128
  | _ => none

def Module.functions (M : Module) : Nat := M.imports.size + M.funcs.size

def Module.exportOk (M : Module) (e : Export) : Bool :=
  match e.kind with
  | .func => e.index < M.functions
  | .table => e.index = 0 && M.table.isSome
  | .memory => e.index = 0 && M.memory.isSome
  | .global => e.index < M.globals.length

def distinct (l : List (List UInt8)) : Bool := decide l.Nodup

def Limits.within (l : Limits) (most : Nat) : Bool := l.min ≤ most && l.max.all fun m => l.min ≤ m && m ≤ most

def Module.shape (M : Module) : List (String × Bool) :=
  [("a function without a body, or a body without a function", M.funcs.size = M.code.size),
   ("a function with a type that does not exist", M.funcs.all fun t => (M.types[t]?).isSome),
   ("an import with a type that does not exist", M.imports.all fun i => (M.types[i.type]?).isSome),
   ("the limits of the table", M.table.all fun l => l.within (2 ^ 32 - 1)),
   ("the limits of the memory", M.memory.all fun l => l.within maxPages),
   ("a global whose value has another type", M.globals.all fun g => constTy g.init = some g.type),
   ("an export of something that does not exist", M.exports.all M.exportOk),
   ("two exports with one name", distinct (M.exports.map (·.name))),
   ("elements without a table", M.elems.isEmpty || M.table.isSome),
   ("an element that is no function", M.elems.all fun e => e.funcs.all fun f => f < M.functions),
   ("data without a memory", M.data.isEmpty || M.memory.isSome),
   ("a count of data that is wrong", M.dataCount.all fun n => n = M.data.length)]

def Module.badBody (M : Module) : Option (Nat × Nat) :=
  (List.range M.code.size).findSome? fun k =>
    match M.code[k]? with
    | none => none
    | some b => match M.checkBody (M.imports.size + k) b with
      | .ok _ => none
      | .error pc => some (M.imports.size + k, pc)

def Module.invalid? (M : Module) : Option String :=
  match M.shape.find? fun p => !p.2 with
  | some p => some p.1
  | none => match M.badBody with
    | some (f, pc) => some s!"function {f}, instruction {pc}: the types do not fit"
    | none => none

def Module.valid (M : Module) : Bool := M.invalid?.isNone

end Wasm
