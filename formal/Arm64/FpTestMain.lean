import Arm64.Decode
import Std.Data.HashMap

open Arm64

namespace Arm64.FpTest

def size : Nat := 136

def u32At (b : ByteArray) (o : Nat) : UInt32 :=
  (b.get! o).toUInt32 ||| ((b.get! (o + 1)).toUInt32 <<< 8) |||
    ((b.get! (o + 2)).toUInt32 <<< 16) ||| ((b.get! (o + 3)).toUInt32 <<< 24)

def u64At (b : ByteArray) (o : Nat) : UInt64 :=
  (u32At b o).toUInt64 ||| ((u32At b (o + 4)).toUInt64 <<< 32)

def bv64 (b : ByteArray) (o : Nat) : BitVec 64 := (u64At b o).toBitVec

def bv128 (b : ByteArray) (o : Nat) : BitVec 128 :=
  BitVec.ofNat 128 ((u64At b o).toNat ||| ((u64At b (o + 8)).toNat <<< 64))

structure Rec where
  word : BitVec 32
  fpcr : BitVec 32
  nzcv : BitVec 32
  fpsr : BitVec 32
  xn : BitVec 64
  xd : BitVec 64
  vd : BitVec 128
  vn : BitVec 128
  vm : BitVec 128
  va : BitVec 128
  oxd : BitVec 64
  ovd : BitVec 128
  onzcv : BitVec 32
  ofpsr : BitVec 32
  status : Nat

def recAt (b : ByteArray) (o : Nat) : Rec where
  word := (u32At b o).toBitVec
  fpcr := (u32At b (o + 4)).toBitVec
  nzcv := (u32At b (o + 8)).toBitVec
  fpsr := (u32At b (o + 12)).toBitVec
  xn := bv64 b (o + 16)
  xd := bv64 b (o + 24)
  vd := bv128 b (o + 32)
  vn := bv128 b (o + 48)
  vm := bv128 b (o + 64)
  va := bv128 b (o + 80)
  oxd := bv64 b (o + 96)
  ovd := bv128 b (o + 104)
  onzcv := (u32At b (o + 120)).toBitVec
  ofpsr := (u32At b (o + 124)).toBitVec
  status := (u32At b (o + 128)).toNat

def field (w : BitVec 32) (lo : Nat) : Nat := (w.toNat >>> lo) &&& 31

def start (r : Rec) : ArchState :=
  let rd := field r.word 0
  let rn := field r.word 5
  let rm := field r.word 16
  let ra := field r.word 10
  let s := ArchState.init
  let s := { s with
    pstate := { s.pstate with el := .el2 }
    gprs := fun i => if i.val == rn then r.xn else if i.val == rd then r.xd else 0#64
    vregs := fun i =>
      if i.val == rn then r.vn else if i.val == rm then r.vm
      else if i.val == ra then r.va else if i.val == rd then r.vd else 0#128
    fpcr := r.fpcr
    fpsr := r.fpsr }
  setNzcv s (Nzcv.fromBitVec4 (BitVec.extractLsb' 28 4 r.nzcv))

def flagBits (f : Nzcv) : Nat :=
  (if f.n then 8 else 0) + (if f.z then 4 else 0) + (if f.c then 2 else 0) + (if f.v then 1 else 0)

inductive Verdict where
  | same
  | sameUndefined
  | modelMissing
  | modelTooMuch
  | differ (what : String)
  deriving Inhabited

structure Answer where
  key : String
  verdict : Verdict
  shown : String

def ftypeName (w : BitVec 32) : String :=
  match (w.toNat >>> 22) &&& 3 with
  | 0 => "s"
  | 1 => "d"
  | 3 => "h"
  | _ => "?"

def hex (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 n)

def show128 (v : BitVec 128) : String :=
  hex (v.toNat >>> 64) ++ ":" ++ hex (v.toNat % 2 ^ 64)

def missingKey (w : BitVec 32) : String :=
  "word " ++ hex ((w &&& 0xff20fc00#32).toNat) ++ " op " ++ hex ((w.toNat >>> 16) &&& 31)

def plantIn (plant : String) (r : Rec) : Rec :=
  match plant with
  | "mode" => { r with fpcr := r.fpcr &&& ~~~0xc00000#32 }
  | "fz" => { r with fpcr := r.fpcr &&& ~~~0x1000000#32 }
  | "fz16" => { r with fpcr := r.fpcr &&& ~~~0x80000#32 }
  | "dn" => { r with fpcr := r.fpcr &&& ~~~0x2000000#32 }
  | "swap" => { r with vn := r.vm, vm := r.vn }
  | _ => r

def plantOut (plant : String) (w : BitVec 32) (t : ArchState) : ArchState :=
  match plant with
  | "after" =>
    let v := (if h : field w 0 < 32 then t.vregs ⟨field w 0, h⟩ else 0#128).toNat
    let least := match ftypeName w with
      | "h" => v &&& 0x7fff == 0x400
      | "s" => v &&& 0x7fffffff == 0x800000
      | _ => v &&& 0x7fffffffffffffff == 0x10000000000000
    if least then { t with fpsr := t.fpsr &&& ~~~8#32 } else t
  | "idc" => { t with fpsr := t.fpsr &&& ~~~0x80#32 }
  | _ => t

def judge (plant : String) (r : Rec) : Answer :=
  match decodeInst r.word with
  | none =>
    if r.status &&& 1 == 1 then ⟨"undefined", .sameUndefined, ""⟩
    else ⟨missingKey r.word, .modelMissing, ""⟩
  | some (.simdFp i) =>
    let key := instName (.simdFp i) ++ "." ++ ftypeName r.word ++ (if r.word.getLsbD 31 then ".x" else "")
    if r.status &&& 1 == 1 then ⟨key, .modelTooMuch, ""⟩
    else
      match execSimdFp i (start (plantIn plant r)) with
      | .error _ => ⟨key, .differ "fault", ""⟩
      | .ok t =>
        let t := plantOut plant r.word t
        let rd := field r.word 0
        let gotV := if h : rd < 32 then t.vregs ⟨rd, h⟩ else 0#128
        let gotX := if h : rd < 31 then t.gprs ⟨rd, h⟩ else 0#64
        let gotF := flagBits (getNzcv t)
        let wantF := r.onzcv.toNat >>> 28
        let what :=
          (if gotV != r.ovd then "V" else "") ++
          (if gotX != r.oxd then "X" else "") ++
          (if gotF != wantF then "F" else "") ++
          (if t.fpsr != r.ofpsr then "S" else "") ++
          (if r.status != 0 then "R" else "")
        if what == "" then ⟨key, .same, ""⟩
        else ⟨key, .differ what,
          s!"{hex r.word.toNat} fpcr={hex r.fpcr.toNat} nzcv={hex (r.nzcv.toNat >>> 28)} fpsr={hex r.fpsr.toNat} xn={hex r.xn.toNat} n={show128 r.vn} m={show128 r.vm} a={show128 r.va} | model v={show128 gotV} x={hex gotX.toNat} f={hex gotF} s={hex t.fpsr.toNat} | cpu v={show128 r.ovd} x={hex r.oxd.toNat} f={hex wantF} s={hex r.ofpsr.toNat} other={r.status}"⟩
  | some i => ⟨"other " ++ instName i, .modelMissing, ""⟩

structure Row where
  same : Nat := 0
  bad : Nat := 0
  shown : Array String := #[]

abbrev Table := Std.HashMap String Row

def add (keep : Nat) (t : Table) (a : Answer) : Table :=
  let (key, ok, line) :=
    match a.verdict with
    | .same => (a.key, true, "")
    | .sameUndefined => ("undefined on both sides", true, "")
    | .modelMissing => ("not in the model: " ++ a.key, true, "")
    | .modelTooMuch => ("undefined on the cpu: " ++ a.key, false, "")
    | .differ what => (a.key, false, what ++ " " ++ a.shown)
  t.alter key fun old =>
    let row := old.getD {}
    if ok then some { row with same := row.same + 1 }
    else some { row with
      bad := row.bad + 1
      shown := if row.shown.size < keep && line != "" then row.shown.push line else row.shown }

def fillBuf (h : IO.FS.Stream) (want : Nat) : IO ByteArray := do
  let mut acc := ByteArray.emptyWithCapacity want
  while acc.size < want do
    let more ← h.read (USize.ofNat (want - acc.size))
    if more.isEmpty then return acc
    acc := acc ++ more
  return acc

def loop (h : IO.FS.Stream) (keep : Nat) (plant : String) : IO Table := do
  let mut t : Table := {}
  repeat
    let b ← fillBuf h (size * 4096)
    let n := b.size / size
    for i in [0:n] do
      t := add keep t (judge plant (recAt b (i * size)))
    if n < 4096 then break
  return t

def report (t : Table) : IO UInt32 := do
  let rows := t.toArray.qsort (fun a b => a.1 < b.1)
  let mut bad := 0
  let mut all := 0
  for (k, r) in rows do
    IO.println s!"{k}\t{r.same}\t{r.bad}"
    for l in r.shown do IO.println s!"  {l}"
    bad := bad + r.bad
    all := all + r.same + r.bad
  IO.println s!"total {all} different {bad}"
  return if bad == 0 then 0 else 1

end Arm64.FpTest

def main (args : List String) : IO UInt32 := do
  let keep := (args.head?.bind String.toNat?).getD 3
  let t ← Arm64.FpTest.loop (← IO.getStdin) keep ((args[1]?).getD "")
  Arm64.FpTest.report t
