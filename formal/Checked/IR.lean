import Checked.W128

/-!
# The checked-IR fragment wcheck reads

A function body is a list of blocks; each block has params, instructions and a terminator.
Values are fn-local numbers; types are indices into the module's type table, as in
`model.Module`. The fragment keeps every field wcheck reads and nothing else: an op outside the
ones wcheck tests is `other`, and the semantics answers it with any value of its type.
`nop` exists only to model a deleted check (it is not an IR op).
-/

namespace Checked

/-- A type table row: `types.{tag_of, a_of, b_of}`. -/
structure TyRow where
  tag : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr

-- types.TK_*
def TK_INT : Nat := 0
def TK_BOOL : Nat := 2
def TK_STR : Nat := 4
def TK_REF : Nat := 5
def TK_SLICE : Nat := 8
def TK_ADT : Nat := 10

/-- An operand: model.O_VALUE, O_CONST (an index into the fn's constant table), O_STR (the
`&str` of a string constant, here its byte length), O_FUNC, O_TYPE. -/
inductive Opnd where
  | val (v : Nat)
  | const (c : Nat)
  | str (len : Nat)
  | func (f : Nat)
  | type
deriving DecidableEq, Repr

/-- A constant: an int with its `wide` row, or a float (C_F*). -/
inductive Const where
  | int (w : W128)
  | float
deriving DecidableEq, Repr

inductive Op where
  | add | sub | subSat | and | rem | shr
  | cast | castWrap | castSat
  | lt | ge | le | gt | eq | ne | not
  | sliceLen | sliceMake | addrField | load
  | checkBounds | call
  | nop
  | other (tag : Nat)
deriving DecidableEq, Repr

structure Inst where
  op : Op
  args : List Opnd
  res : Option Nat
  /-- `ins_ty`: the type operand of the instruction, if any. -/
  ty : Option Nat
deriving DecidableEq, Repr

inductive Term where
  | br (t : Nat) (a : List Opnd)
  | cbr (c : Opnd) (t : Nat) (ta : List Opnd) (f : Nat) (fa : List Opnd)
  | switch (s : Opnd) (ts : List (Nat × List Opnd))
  | ret (o : Option Opnd)
  | unreachable
deriving DecidableEq, Repr

structure Block where
  params : List Nat
  insts : List Inst
  term : Term
deriving DecidableEq, Repr

/-- `known.*`: the runtime contract-failure fns, and every other known fn. -/
inductive Known where
  | none | requiresFailed | ensuresFailed | other
deriving DecidableEq, Repr

def Known.contractFailed : Known → Bool
  | .requiresFailed | .ensuresFailed => true
  | _ => false

structure Fn where
  /-- `fn_params`: param types. -/
  params : List Nat
  /-- `fn_ret`. -/
  ret : Option Nat
  /-- `val_ty`, fn-local. -/
  valTy : List Nat
  consts : List Const
  body : Option (List Block)
  known : Known
deriving DecidableEq, Repr

structure Module where
  fns : List Fn
  types : List TyRow
  /-- `m.cell`: the ADT id of `std.cell.UnsafeCell`, if the module declares it. -/
  cell : Option Nat
deriving DecidableEq, Repr

/-! ## Accessors -/

/-- `term_tgt_end`: the CFG successors of a terminator, in target order. -/
def Term.succs : Term → List Nat
  | .br t _ => [t]
  | .cbr _ t _ f _ => [t, f]
  | .switch _ ts => ts.map (·.1)
  | _ => []

/-- Successors paired with "this is the `then` target of a `cbr`". -/
def Term.succsThen : Term → List (Nat × Bool)
  | .br t _ => [(t, false)]
  | .cbr _ t _ f _ => [(t, true), (f, false)]
  | .switch _ ts => ts.map (fun p => (p.1, false))
  | _ => []

/-- `blk_topnd`: the terminator operand (cbr condition, switch scrutinee, ret value). -/
def Term.opnd : Term → Option Opnd
  | .cbr c _ _ _ _ => some c
  | .switch s _ => some s
  | .ret o => o
  | _ => none

def blockAt (bs : List Block) (b : Nat) : Block := (bs[b]?).getD ⟨[], [], .unreachable⟩

/-- Body-local instruction numbering: every instruction with its block and its index in the block. -/
def flatFrom (b : Nat) : List Block → List (Nat × Nat × Inst)
  | [] => []
  | B :: bs => (B.insts.zipIdx.map (fun p => (b, p.2, p.1))) ++ flatFrom (b + 1) bs

def flat (bs : List Block) : List (Nat × Nat × Inst) := flatFrom 0 bs

/-- `blk_ilo`: the body-local number of the first instruction of block `b`. -/
def ilo (bs : List Block) (b : Nat) : Nat := ((bs.take b).map (·.insts.length)).sum

end Checked
