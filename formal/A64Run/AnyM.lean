import A64Run.WideM
import Arm64.Effect

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64
open Arm64 (Dst)

def isHint (w : BitVec 32) : Bool :=
  w &&& 0xfffff01f#32 == 0xd503201f#32 &&
    [6, 7, 8, 10, 12, 14, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 31].contains (w.extractLsb' 5 7).toNat

def sameV (q u : Bool) (sz op : Nat) : Bool :=
  if sz == 3 && !q then false
  else if [1, 5, 6, 7, 8, 9, 10, 11, 16, 17].contains op then true
  else if [0, 2, 4, 12, 13, 14, 15, 18, 20, 21].contains op then sz != 3
  else if op == 22 then sz == 1 || sz == 2
  else if op == 19 then (if u then sz == 0 else sz != 3)
  else if op == 23 then !u
  else if sz % 2 == 1 && !q then false
  else if u then (if sz < 2 then [24, 26, 27, 28, 29, 30, 31] else [24, 26, 28, 29, 30]).contains op
  else (if sz < 2 then [24, 25, 26, 27, 28, 30, 31] else [24, 25, 26, 30, 31]).contains op

def miscV (q u : Bool) (sz op : Nat) : Bool :=
  if [3, 7, 8, 9, 11].contains op then sz != 3 || q
  else if op == 10 then !u && (sz != 3 || q)
  else if [2, 4, 6, 18, 20].contains op then sz != 3
  else if op == 0 then (if u then sz < 2 else sz != 3)
  else if op == 1 then !u && sz == 0
  else if op == 5 then sz == 0 || (u && sz == 1)
  else if op == 19 then u && sz != 3
  else if op == 22 then (if u then sz == 1 else sz < 2)
  else if op == 23 then !u && sz < 2
  else if sz % 2 == 1 && !q then false
  else if [12, 13, 15].contains op then sz ≥ 2
  else if op == 14 then !u && sz ≥ 2
  else if op == 24 then !u || sz < 2
  else if [25, 26, 27, 29].contains op then true
  else if op == 28 then sz < 3
  else op == 31 && u && sz ≥ 2

def acrossV (q u : Bool) (sz op : Nat) : Bool :=
  if [3, 10, 26].contains op || (op == 27 && !u) then sz != 3 && (sz != 2 || q)
  else [12, 15].contains op && u && q && sz % 2 == 0

def diffV (u : Bool) (sz op : Nat) : Bool :=
  if [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12].contains op then sz != 3
  else if [9, 11, 13].contains op then !u && (sz == 1 || sz == 2)
  else op == 14 && !u && sz == 0

def shiftV (q u : Bool) (h op : Nat) : Bool :=
  if h ≥ 8 && !q then false
  else if [0, 2, 4, 6, 10, 14].contains op then h != 0
  else if op == 8 || op == 12 then u && h != 0
  else if [16, 17, 18, 19, 20].contains op then h != 0 && h < 8
  else [28, 31].contains op && h ≥ 4

def elemV (q u l : Bool) (sz op : Nat) : Bool :=
  if (if u then [0, 2, 4, 6, 10] else [2, 3, 6, 7, 8, 10, 11, 12, 13]).contains op then sz == 1 || sz == 2
  else if op == 9 || (!u && (op == 1 || op == 5)) then sz == 2 || (sz == 3 && !l && q)
  else false

def sameS (u : Bool) (sz op : Nat) : Bool :=
  if [1, 5, 9, 11].contains op then true
  else if [6, 7, 8, 10, 16, 17].contains op then sz == 3
  else if op == 22 then sz == 1 || sz == 2
  else if u then op == 28 || op == 29 || (op == 26 && sz ≥ 2)
  else op == 31 || ((op == 27 || op == 28) && sz < 2)

def miscS (u : Bool) (sz op : Nat) : Bool :=
  if [3, 7].contains op then true
  else if [8, 9, 11].contains op then sz == 3
  else if op == 10 then !u && sz == 3
  else if op == 18 then u && sz != 3
  else if op == 20 then sz != 3
  else if op == 22 then u && sz == 1
  else if [26, 27, 29].contains op then true
  else if op == 28 then sz < 2
  else if op == 12 || op == 13 then sz ≥ 2
  else (op == 14 || op == 31) && !u && sz ≥ 2

def pairS (u : Bool) (sz op : Nat) : Bool :=
  if u then op == 12 || op == 15 || (op == 13 && sz < 2) else op == 27 && sz == 3

def shiftS (u : Bool) (h op : Nat) : Bool :=
  if [0, 2, 4, 6, 10].contains op || (op == 8 && u) then h ≥ 8
  else if op == 14 || (op == 12 && u) then h != 0
  else if op == 18 || op == 19 || (u && (op == 16 || op == 17)) then h != 0 && h < 8
  else [28, 31].contains op && h ≥ 4

def elemS (u l : Bool) (sz op : Nat) : Bool :=
  if !u && [3, 7, 11, 12, 13].contains op then sz == 1 || sz == 2
  else (op == 9 || (!u && (op == 1 || op == 5))) && (sz == 2 || (sz == 3 && !l))

def tabVec (w : BitVec 32) : Bool :=
  let q := w.getLsbD 30
  let u := w.getLsbD 29
  let sz := (w.extractLsb' 22 2).toNat
  let mid := (w.extractLsb' 17 4).toNat
  let low := (w.extractLsb' 10 2).toNat
  let h := (w.extractLsb' 19 4).toNat
  let op5 := (w.extractLsb' 11 5).toNat
  let op4 := (w.extractLsb' 12 4).toNat
  let opm := (w.extractLsb' 12 5).toNat
  if w.getLsbD 31 then false
  else match (w.extractLsb' 24 5).toNat with
  | 0x0e =>
    if w.getLsbD 21 then
      if low % 2 == 1 then sameV q u sz op5
      else if low == 0 then diffV u sz op4
      else if mid == 0 then miscV q u sz opm
      else mid == 8 && acrossV q u sz opm
    else if low == 0 then !u && sz == 0 && op4 < 8
    else low % 2 == 1 && sz == 2 && op5 == 18
  | 0x0f =>
    if low % 2 == 0 then elemV q u (w.getLsbD 21) sz op4
    else if w.getLsbD 23 then false
    else if h == 0 then low == 1 && (!u || op4 != 15 || q)
    else shiftV q u h op5
  | 0x1e =>
    if q then
      if w.getLsbD 21 then
        if low % 2 == 1 then sameS u sz op5
        else if low == 0 then !u && (sz == 1 || sz == 2) && (op4 == 9 || op4 == 11 || op4 == 13)
        else if mid == 0 then miscS u sz opm
        else if mid == 8 then pairS u sz opm
        else mid == 4 && !u && sz == 0 && opm < 3
      else if low == 0 then !u && sz == 0 && op4 < 7
      else !u && sz == 0 && low == 1 && op4 == 0 && w.extractLsb' 16 4 != 0#4
    else
      let op1 := (w.extractLsb' 15 6).toNat
      if u then false
      else if w.getLsbD 21 && (w.extractLsb' 10 5).toNat == 16 then
        match sz with
        | 0 => [3, 5, 7, 8, 9, 10, 11, 12, 14, 15].contains op1
        | 1 => [3, 4, 7, 8, 9, 10, 11, 12, 14, 15].contains op1
        | 3 => op1 == 4 || op1 == 5
        | _ => false
      else if w.getLsbD 21 && low == 2 then sz < 2 && op4 ≤ 8
      else if !w.getLsbD 21 then sz < 2 && w.getLsbD 15 && (w.extractLsb' 16 5 == 2#5 || w.extractLsb' 16 5 == 3#5)
      else false
  | 0x1f =>
    if q then
      if low % 2 == 0 then elemS u (w.getLsbD 21) sz op4
      else !w.getLsbD 23 && shiftS u h op5
    else !u && sz < 2
  | _ => false

def tabDst (w : BitVec 32) : Option Dst :=
  if tabVec w then some (.vec (w.extractLsb' 0 5))
  else if w &&& 0x7f000000#32 == 0x1e000000#32 && !w.getLsbD 23 then
    let sf := w.getLsbD 31
    let k := (w.extractLsb' 16 5).toNat
    if w.getLsbD 21 then
      if (w.extractLsb' 10 6).toNat == 0 && [0, 1, 4, 5, 8, 9, 16, 17, 24, 25].contains k then some (.gpr (w.extractLsb' 0 5) sf) else none
    else if sf || w.getLsbD 15 then
      if k == 24 || k == 25 then some (.gpr (w.extractLsb' 0 5) sf)
      else if k == 2 || k == 3 then some (.vec (w.extractLsb' 0 5))
      else none
    else none
  else none

inductive Any where
  | hint
  | simd (i : Arm64.SimdFpInst)
  | reg (i : Arm64.DataProcRegInst) (d : Dst)
  | tab (d : Dst)
  deriving DecidableEq, Repr

def Any.dst : Any → Dst
  | .hint => .none
  | .simd i => Arm64.simdDst i
  | .reg _ d => d
  | .tab d => d

def decodeAny (w : BitVec 32) : Option Any :=
  if isHint w then some .hint
  else match Arm64.decodeInst w with
  | some (.simdFp i) => if Arm64.isSveInst i then none else some (.simd i)
  | some (.dataProcReg i) => (Arm64.regDst i).map (.reg i)
  | some _ => none
  | none => (tabDst w).map .tab

@[irreducible] def anyVal (s : State) (w : BitVec 32) : BitVec 128 := s.unsaid.word w s.gprs s.vregs s.nzcv

def bitWd (b : Bool) : Width := if b then .x else .w

def putDst (s : State) (x : BitVec 128) : Dst → State
  | .none => s
  | .vec r => putQ s r x
  | .gpr r b => s.writeGpr r (bitWd b) (x.setWidth 64)
  | .flags => s.setNzcv (Nzcv.ofBitVec (x.setWidth 4))
  | .both r b => (s.writeGpr r (bitWd b) (x.setWidth 64)).setNzcv (Nzcv.ofBitVec (x.extractLsb' 64 4))

def execAny (s : State) (w : BitVec 32) : Any → Option State
  | .hint => some (advance s)
  | .simd i => execFp s i
  | .reg i _ =>
    match Arm64.execDataProcReg i (toArch s) with
    | .ok a => some (advance (ofArch s a))
    | .error _ => none
  | .tab d => match Wide.wide w with
    | some f => some (advance (putDst s (f fun r => s.vregs (Fin.ofNat 32 r)) d))
    | none => some (advance (putDst s (anyVal s w) d))

def execX (w : BitVec 32) (s : State) : Option State :=
  match decodeDM w with
  | some d => execDM s d
  | none =>
    match decodeV w with
    | some v => execV s v
    | none =>
      match decodeFp w with
      | some i => execFp s i
      | none => (decodeAny w).bind (execAny s w)

def pacHint (w : BitVec 32) : Bool :=
  w &&& 0xffffff3f#32 == 0xd503211f#32 || w &&& 0xffffff1f#32 == 0xd503231f#32 || w == 0xd50320ff#32 || w == 0xd50324ff#32

def vecShift (w : BitVec 32) : Bool := w &&& 0x9f20fc00#32 == 0x0e204400#32 || w &&& 0xdf20fc00#32 == 0x5e204400#32

def tabled (w : BitVec 32) : Bool :=
  (decode w).isNone && (decodeDM w).isNone && (decodeV w).isNone && (decodeFp w).isNone &&
    match decodeAny w with
    | some (.tab _) => (Wide.wide w).isNone
    | _ => false

def widened (w : BitVec 32) : Bool :=
  (decode w).isNone && (decodeDM w).isNone && (decodeV w).isNone && (decodeFp w).isNone &&
    match decodeAny w with
    | some (.tab _) => (Wide.wide w).isSome
    | _ => false

def wideNote (words : List (BitVec 32)) : String := if words.any widened then "; [assume isa:wide]" else ""

def tableNote (words : List (BitVec 32)) : String := if words.any tabled then "; [assume effects:table]" else ""

def vecShiftText : String := "shift of a vector by a register: nothing says that each amount is below the width"

end A64Run
