set_option autoImplicit false

namespace Wasm

inductive ValTy
  | i32 | i64 | f32 | f64 | v128
deriving DecidableEq, Repr, Inhabited

inductive IntTy | i32 | i64 deriving DecidableEq, Repr
inductive FltTy | f32 | f64 deriving DecidableEq, Repr

def IntTy.bits : IntTy → Nat | .i32 => 32 | .i64 => 64
def FltTy.bits : FltTy → Nat | .f32 => 32 | .f64 => 64

inductive BlockTy | empty | val (t : ValTy) deriving DecidableEq, Repr

def BlockTy.arity : BlockTy → Nat | .empty => 0 | .val _ => 1

structure MemArg where
  align : Nat
  offset : Nat
deriving DecidableEq, Repr

inductive LoadOp
  | i32 | i64 | f32 | f64 | s8 | u8 | s16 | u16
deriving DecidableEq, Repr

inductive StoreOp
  | i32 | i64 | f32 | f64 | b8 | b16
deriving DecidableEq, Repr

def LoadOp.bytes : LoadOp → Nat
  | .i32 | .f32 => 4 | .i64 | .f64 => 8 | .s8 | .u8 => 1 | .s16 | .u16 => 2

def StoreOp.bytes : StoreOp → Nat
  | .i32 | .f32 => 4 | .i64 | .f64 => 8 | .b8 => 1 | .b16 => 2

inductive IntRel | eq | ne | ltS | ltU | gtS | gtU | leS | leU | geS | geU deriving DecidableEq, Repr
inductive IntUn | clz | ctz | popcnt deriving DecidableEq, Repr
inductive IntBin
  | add | sub | mul | divS | divU | remS | remU | and | or | xor | shl | shrS | shrU | rotl | rotr
deriving DecidableEq, Repr

inductive FltRel | eq | ne | lt | gt | le | ge deriving DecidableEq, Repr
inductive FltUn | abs | neg | ceil | floor | trunc | nearest | sqrt deriving DecidableEq, Repr
inductive FltBin | add | sub | mul | div | min | max | copysign deriving DecidableEq, Repr

inductive Cvt
  | wrap | extendS | extendU | ext8 | ext16
  | convert (to : FltTy) (src : IntTy) (signed : Bool)
  | truncSat (to : IntTy) (src : FltTy) (signed : Bool)
  | demote | promote
  | bitsOfF32 | bitsOfF64 | f32OfBits | f64OfBits
deriving DecidableEq, Repr

inductive Vec
  | mem (op : Nat) (m : MemArg)
  | memLane (op : Nat) (m : MemArg) (lane : Nat)
  | const (v : BitVec 128)
  | shuffle (lanes : List Nat)
  | lane (op : Nat) (lane : Nat)
  | plain (op : Nat)
deriving DecidableEq, Repr

inductive Instr
  | unreachable | nop
  | block (t : BlockTy) | loop (t : BlockTy) | if_ (t : BlockTy) | else_ | end_
  | br (l : Nat) | brIf (l : Nat) | brTable (ls : List Nat) (d : Nat) | return_
  | call (f : Nat) | callIndirect (ty : Nat)
  | drop | select
  | localGet (x : Nat) | localSet (x : Nat) | localTee (x : Nat) | globalGet (x : Nat) | globalSet (x : Nat)
  | load (op : LoadOp) (m : MemArg) | store (op : StoreOp) (m : MemArg)
  | memorySize | memoryGrow | memoryCopy | memoryFill
  | i32Const (v : BitVec 32) | i64Const (v : BitVec 64) | f32Const (bits : BitVec 32) | f64Const (bits : BitVec 64)
  | eqz (t : IntTy) | intRel (t : IntTy) (op : IntRel) | intUn (t : IntTy) (op : IntUn) | intBin (t : IntTy) (op : IntBin)
  | fltRel (t : FltTy) (op : FltRel) | fltUn (t : FltTy) (op : FltUn) | fltBin (t : FltTy) (op : FltBin)
  | cvt (op : Cvt)
  | vec (v : Vec)
deriving DecidableEq, Repr

structure FuncTy where
  params : List ValTy
  results : List ValTy
deriving DecidableEq, Repr

structure Limits where
  min : Nat
  max : Option Nat
deriving DecidableEq, Repr

structure Global where
  type : ValTy
  mutable : Bool
  init : Instr
deriving DecidableEq, Repr

inductive ExportKind | func | table | memory | global deriving DecidableEq, Repr

structure Export where
  name : List UInt8
  kind : ExportKind
  index : Nat
deriving DecidableEq, Repr

structure Import where
  module : List UInt8
  name : List UInt8
  type : Nat
deriving DecidableEq, Repr

structure Elem where
  offset : BitVec 32
  funcs : List Nat
deriving DecidableEq, Repr

structure Data where
  offset : BitVec 32
  bytes : ByteArray
deriving DecidableEq

structure Body where
  locals : List (Nat × ValTy)
  code : Array Instr
deriving DecidableEq, Repr

structure FnName where
  index : Nat
  name : List UInt8
deriving DecidableEq, Repr

structure Module where
  types : Array FuncTy := #[]
  imports : Array Import := #[]
  funcs : Array Nat := #[]
  table : Option Limits := none
  memory : Option Limits := none
  globals : List Global := []
  exports : List Export := []
  elems : List Elem := []
  dataCount : Option Nat := none
  code : Array Body := #[]
  data : List Data := []
  names : Option (List FnName) := none
deriving DecidableEq

def Module.typeAt (M : Module) (f : Nat) : Option Nat :=
  if f < M.imports.size then (M.imports[f]?).map (·.type) else M.funcs[f - M.imports.size]?

def Module.sig? (M : Module) (f : Nat) : Option FuncTy := (M.typeAt f).bind (M.types[·]?)

def Module.body? (M : Module) (f : Nat) : Option Body :=
  if f < M.imports.size then none else M.code[f - M.imports.size]?

def Module.slot (M : Module) (i : Nat) : Option Nat :=
  M.elems.foldl (fun r e => if e.offset.toNat ≤ i ∧ i < e.offset.toNat + e.funcs.length then e.funcs[i - e.offset.toNat]? else r) none

def Module.tableSize (M : Module) : Nat := (M.table.map (·.min)).getD 0

structure Span where
  other : Option Nat
  stop : Nat
deriving DecidableEq, Repr

def seek (c : Array Instr) : Nat → Nat → Nat → Option Nat → Option Span
  | 0, _, _, _ => none
  | n + 1, pc, d, e =>
    match c[pc]? with
    | none => none
    | some (.block _) | some (.loop _) | some (.if_ _) => seek c n (pc + 1) (d + 1) e
    | some .else_ => seek c n (pc + 1) d (if d = 0 then some pc else e)
    | some .end_ => if d = 0 then some ⟨e, pc⟩ else seek c n (pc + 1) (d - 1) e
    | some _ => seek c n (pc + 1) d e

def Body.span (b : Body) (pc : Nat) : Option Span := seek b.code b.code.size (pc + 1) 0 none

end Wasm
