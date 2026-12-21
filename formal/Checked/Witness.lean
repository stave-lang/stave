import Checked.W128

/-!
# Witness tables

`witness.FnWitness` with each group of parallel columns as one list of row records, so the
column-length test `witness_tables_ok` holds by construction. Fields keep wcheck's names; the
`NONE` / `NO_BLOCK` sentinel is `0xffff_ffff`, as in wcheck.
-/

namespace Checked

def NONE : Nat := 0xffffffff
def END : Nat := 0xffffffff

-- witness.ND_*
def ND_ZERO : Nat := 0
def ND_VAL : Nat := 1
def ND_LEN : Nat := 2
def ND_FIELD : Nat := 3

-- witness.TM_* (summary row terms)
def TM_ZERO : Nat := 0
def TM_PARAM : Nat := 1
def TM_LENPARAM : Nat := 2
def TM_RESULT : Nat := 3
def TM_LENRESULT : Nat := 4

-- witness.SRC_*
def SRC_BRANCH : Nat := 0
def SRC_ASSERT : Nat := 1
def SRC_CHECK : Nat := 2
def SRC_ARITH : Nat := 3
def SRC_SLICE_LEN : Nat := 4
def SRC_SLICE_MAKE : Nat := 5
def SRC_SUB_SAT : Nat := 6
def SRC_RANGE : Nat := 7
def SRC_BITS : Nat := 8
def SRC_CAST : Nat := 9
def SRC_FIELD_LOAD : Nat := 10
def SRC_GETTER : Nat := 11
def SRC_REQUIRES : Nat := 12
def SRC_ENSURES : Nat := 13
def SRC_ARG : Nat := 14

-- witness.RJ_*
def RJ_CFG : Nat := 0
def RJ_NOT_A_CHECK : Nat := 1
def RJ_OPERAND : Nat := 2
def RJ_GOAL : Nat := 3
def RJ_SOURCE : Nat := 4
def RJ_EDGE : Nat := 5
def RJ_REGION : Nat := 6
def RJ_CHAIN : Nat := 7
def RJ_WEAK : Nat := 8
def RJ_OVERFLOW : Nat := 9
def RJ_SUMMARY : Nat := 10
def RJ_CALL : Nat := 11
def RJ_REPEATED : Nat := 12
def RJ_ENTRY : Nat := 13

def NOT_DEPTH : Nat := 8
def MAX_MUL : Nat := 65536
def SUMMARY_RETURNS : Nat := 16

/-- A node of an inequality: `ZERO`, `VAL v`, `LEN v`, `FIELD p k`. -/
structure Node where
  k : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr

def NZERO : Node := ⟨ND_ZERO, 0, 0⟩
def nodeVal (v : Nat) : Node := ⟨ND_VAL, v, 0⟩
def nodeLen (v : Nat) : Node := ⟨ND_LEN, v, 0⟩

/-- One witness edge `from <= to + w`, its source `(sk, sa, sb)` and multiplier. -/
structure WEdge where
  fk : Nat
  fa : Nat
  fb : Nat
  tk : Nat
  ta : Nat
  tb : Nat
  w : W128
  sk : Nat
  sa : Nat
  sb : Nat
  mul : Nat
deriving DecidableEq, Repr

def WEdge.frm (e : WEdge) : Node := ⟨e.fk, e.fa, e.fb⟩
def WEdge.to (e : WEdge) : Node := ⟨e.tk, e.ta, e.tb⟩

/-- `rm_*` and `ent_*` rows: a check and the edge spans of its goals. -/
structure CheckRow where
  inst : Nat
  site : Nat
  elo : Nat
  en : Nat
  alo : Nat
  an : Nat
deriving DecidableEq, Repr

structure RfRow where
  inst : Nat
  site : Nat
  elo : Nat
  en : Nat
  half : Nat
deriving DecidableEq, Repr

/-- A summary row `a <= b + w` over row terms; `entry`/`half` only on pre rows. -/
structure SumRow where
  ak : Nat
  ai : Nat
  bk : Nat
  bi : Nat
  w : W128
  entry : Nat
  half : Nat
deriving DecidableEq, Repr

structure SfRow where
  inst : Nat
  lolo : Nat
  lon : Nat
  hilo : Nat
  hin : Nat
deriving DecidableEq, Repr

structure PaRow where
  row : Nat
  blk : Nat
  elo : Nat
  en : Nat
deriving DecidableEq, Repr

structure CpRow where
  inst : Nat
  site : Nat
  rlo : Nat
  rn : Nat
deriving DecidableEq, Repr

structure CgRow where
  lo : Nat
  n : Nat
deriving DecidableEq, Repr

structure CrRow where
  inst : Nat
  site : Nat
  row : Nat
  elo : Nat
  en : Nat
deriving DecidableEq, Repr

structure FnWitness where
  func : Nat
  dom : List Nat
  rm : List CheckRow
  rf : List RfRow
  e : List WEdge
  pre : List SumRow
  ent : List CheckRow
  sf : List SfRow
  post : List SumRow
  pa : List PaRow
  cp : List CpRow
  cg : List CgRow
  cr : List CrRow
deriving DecidableEq, Repr

/-- `witness.Checked`: what an accepted witness lets the compiler do. -/
structure Checked where
  func : Nat
  insts : List Nat
  jumps : List Nat
  refuted : List Nat
  entry : List Nat
  safe : List Nat
  calls : List Nat
  callRefuted : List Nat
  hasSum : Bool
  pre : List SumRow
  post : List SumRow
deriving DecidableEq, Repr

end Checked
