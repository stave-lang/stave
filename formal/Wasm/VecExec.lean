import IrRun.Soft
import Wasm.VecLane

set_option autoImplicit false

namespace Wasm

inductive VecUn | abs | neg | popcnt deriving DecidableEq, Repr
inductive VecBin
  | add | sub | mul | minS | minU | maxS | maxU | addSatS | addSatU | subSatS | subSatU
deriving DecidableEq, Repr
inductive VecShift | shl | shrS | shrU deriving DecidableEq, Repr
inductive VecFlt | add | sub | mul | div | min | max | pmin | pmax deriving DecidableEq, Repr

inductive VecOp
  | swizzle
  | splat (s : Shape) | splatF (t : FltTy)
  | rel (s : Shape) (op : IntRel) | relF (t : FltTy) (op : FltRel)
  | not | and | andnot | or | xor | bitselect | anyTrue
  | un (s : Shape) (op : VecUn) | bin (s : Shape) (op : VecBin) | shift (s : Shape) (op : VecShift)
  | allTrue (s : Shape) | bitmask (s : Shape)
  | narrow (s : Shape) (signed : Bool)
  | pairs (s : Shape) (signed : Bool)
  | extend (s : Shape) (high signed : Bool)
  | extmul (s : Shape) (high signed : Bool)
  | dot
  | unF (t : FltTy) (op : FltUn) | binF (t : FltTy) (op : VecFlt)
  | truncSat (signed : Bool) | convert (signed : Bool) | demote | promote
deriving DecidableEq, Repr

inductive VecMemOp
  | load | store | loadExt (s : Shape) (signed : Bool) | loadSplat (s : Shape) | loadZero (s : Shape)
deriving DecidableEq, Repr

inductive VecLaneMem | load (s : Shape) | store (s : Shape) deriving DecidableEq, Repr

inductive VecLaneOp
  | extract (s : Shape) (signed : Bool) | replace (s : Shape) | extractF (t : FltTy) | replaceF (t : FltTy)
deriving DecidableEq, Repr

namespace Vec

def memOp : Nat → Option VecMemOp
  | 0x00 => some .load
  | 0x01 => some (.loadExt .b8 true) | 0x02 => some (.loadExt .b8 false)
  | 0x03 => some (.loadExt .b16 true) | 0x04 => some (.loadExt .b16 false)
  | 0x05 => some (.loadExt .b32 true) | 0x06 => some (.loadExt .b32 false)
  | 0x07 => some (.loadSplat .b8) | 0x08 => some (.loadSplat .b16)
  | 0x09 => some (.loadSplat .b32) | 0x0a => some (.loadSplat .b64)
  | 0x0b => some .store
  | 0x5c => some (.loadZero .b32) | 0x5d => some (.loadZero .b64)
  | _ => none

def laneMem : Nat → Option VecLaneMem
  | 0x54 => some (.load .b8) | 0x55 => some (.load .b16) | 0x56 => some (.load .b32) | 0x57 => some (.load .b64)
  | 0x58 => some (.store .b8) | 0x59 => some (.store .b16) | 0x5a => some (.store .b32) | 0x5b => some (.store .b64)
  | _ => none

def laneOp : Nat → Option VecLaneOp
  | 0x15 => some (.extract .b8 true) | 0x16 => some (.extract .b8 false) | 0x17 => some (.replace .b8)
  | 0x18 => some (.extract .b16 true) | 0x19 => some (.extract .b16 false) | 0x1a => some (.replace .b16)
  | 0x1b => some (.extract .b32 false) | 0x1c => some (.replace .b32)
  | 0x1d => some (.extract .b64 false) | 0x1e => some (.replace .b64)
  | 0x1f => some (.extractF .f32) | 0x20 => some (.replaceF .f32)
  | 0x21 => some (.extractF .f64) | 0x22 => some (.replaceF .f64)
  | _ => none

def relOp : Nat → Option IntRel
  | 0 => some .eq | 1 => some .ne | 2 => some .ltS | 3 => some .ltU | 4 => some .gtS
  | 5 => some .gtU | 6 => some .leS | 7 => some .leU | 8 => some .geS | 9 => some .geU
  | _ => none

def relFOp : Nat → Option FltRel
  | 0 => some .eq | 1 => some .ne | 2 => some .lt | 3 => some .gt | 4 => some .le | 5 => some .ge
  | _ => none

def plainOp (n : Nat) : Option VecOp :=
  if 0x23 ≤ n ∧ n ≤ 0x2c then (relOp (n - 0x23)).map (.rel .b8)
  else if 0x2d ≤ n ∧ n ≤ 0x36 then (relOp (n - 0x2d)).map (.rel .b16)
  else if 0x37 ≤ n ∧ n ≤ 0x40 then (relOp (n - 0x37)).map (.rel .b32)
  else if 0x41 ≤ n ∧ n ≤ 0x46 then (relFOp (n - 0x41)).map (.relF .f32)
  else if 0x47 ≤ n ∧ n ≤ 0x4c then (relFOp (n - 0x47)).map (.relF .f64)
  else match n with
  | 0x0e => some .swizzle
  | 0x0f => some (.splat .b8) | 0x10 => some (.splat .b16) | 0x11 => some (.splat .b32) | 0x12 => some (.splat .b64)
  | 0x13 => some (.splatF .f32) | 0x14 => some (.splatF .f64)
  | 0x4d => some .not | 0x4e => some .and | 0x4f => some .andnot | 0x50 => some .or | 0x51 => some .xor
  | 0x52 => some .bitselect | 0x53 => some .anyTrue
  | 0x5e => some .demote | 0x5f => some .promote
  | 0x60 => some (.un .b8 .abs) | 0x61 => some (.un .b8 .neg) | 0x62 => some (.un .b8 .popcnt)
  | 0x63 => some (.allTrue .b8) | 0x64 => some (.bitmask .b8)
  | 0x65 => some (.narrow .b16 true) | 0x66 => some (.narrow .b16 false)
  | 0x67 => some (.unF .f32 .ceil) | 0x68 => some (.unF .f32 .floor)
  | 0x69 => some (.unF .f32 .trunc) | 0x6a => some (.unF .f32 .nearest)
  | 0x6b => some (.shift .b8 .shl) | 0x6c => some (.shift .b8 .shrS) | 0x6d => some (.shift .b8 .shrU)
  | 0x6e => some (.bin .b8 .add) | 0x6f => some (.bin .b8 .addSatS) | 0x70 => some (.bin .b8 .addSatU)
  | 0x71 => some (.bin .b8 .sub) | 0x72 => some (.bin .b8 .subSatS) | 0x73 => some (.bin .b8 .subSatU)
  | 0x74 => some (.unF .f64 .ceil) | 0x75 => some (.unF .f64 .floor)
  | 0x76 => some (.bin .b8 .minS) | 0x77 => some (.bin .b8 .minU)
  | 0x78 => some (.bin .b8 .maxS) | 0x79 => some (.bin .b8 .maxU)
  | 0x7a => some (.unF .f64 .trunc)
  | 0x7c => some (.pairs .b8 true) | 0x7d => some (.pairs .b8 false)
  | 0x7e => some (.pairs .b16 true) | 0x7f => some (.pairs .b16 false)
  | 0x80 => some (.un .b16 .abs) | 0x81 => some (.un .b16 .neg)
  | 0x83 => some (.allTrue .b16) | 0x84 => some (.bitmask .b16)
  | 0x85 => some (.narrow .b32 true) | 0x86 => some (.narrow .b32 false)
  | 0x87 => some (.extend .b8 false true) | 0x88 => some (.extend .b8 true true)
  | 0x89 => some (.extend .b8 false false) | 0x8a => some (.extend .b8 true false)
  | 0x8b => some (.shift .b16 .shl) | 0x8c => some (.shift .b16 .shrS) | 0x8d => some (.shift .b16 .shrU)
  | 0x8e => some (.bin .b16 .add) | 0x8f => some (.bin .b16 .addSatS) | 0x90 => some (.bin .b16 .addSatU)
  | 0x91 => some (.bin .b16 .sub) | 0x92 => some (.bin .b16 .subSatS) | 0x93 => some (.bin .b16 .subSatU)
  | 0x94 => some (.unF .f64 .nearest)
  | 0x95 => some (.bin .b16 .mul)
  | 0x96 => some (.bin .b16 .minS) | 0x97 => some (.bin .b16 .minU)
  | 0x98 => some (.bin .b16 .maxS) | 0x99 => some (.bin .b16 .maxU)
  | 0x9c => some (.extmul .b8 false true) | 0x9d => some (.extmul .b8 true true)
  | 0x9e => some (.extmul .b8 false false) | 0x9f => some (.extmul .b8 true false)
  | 0xa0 => some (.un .b32 .abs) | 0xa1 => some (.un .b32 .neg)
  | 0xa3 => some (.allTrue .b32) | 0xa4 => some (.bitmask .b32)
  | 0xa7 => some (.extend .b16 false true) | 0xa8 => some (.extend .b16 true true)
  | 0xa9 => some (.extend .b16 false false) | 0xaa => some (.extend .b16 true false)
  | 0xab => some (.shift .b32 .shl) | 0xac => some (.shift .b32 .shrS) | 0xad => some (.shift .b32 .shrU)
  | 0xae => some (.bin .b32 .add) | 0xb1 => some (.bin .b32 .sub) | 0xb5 => some (.bin .b32 .mul)
  | 0xb6 => some (.bin .b32 .minS) | 0xb7 => some (.bin .b32 .minU)
  | 0xb8 => some (.bin .b32 .maxS) | 0xb9 => some (.bin .b32 .maxU)
  | 0xba => some .dot
  | 0xbc => some (.extmul .b16 false true) | 0xbd => some (.extmul .b16 true true)
  | 0xbe => some (.extmul .b16 false false) | 0xbf => some (.extmul .b16 true false)
  | 0xc0 => some (.un .b64 .abs) | 0xc1 => some (.un .b64 .neg)
  | 0xc3 => some (.allTrue .b64) | 0xc4 => some (.bitmask .b64)
  | 0xc7 => some (.extend .b32 false true) | 0xc8 => some (.extend .b32 true true)
  | 0xc9 => some (.extend .b32 false false) | 0xca => some (.extend .b32 true false)
  | 0xcb => some (.shift .b64 .shl) | 0xcc => some (.shift .b64 .shrS) | 0xcd => some (.shift .b64 .shrU)
  | 0xce => some (.bin .b64 .add) | 0xd1 => some (.bin .b64 .sub) | 0xd5 => some (.bin .b64 .mul)
  | 0xd6 => some (.rel .b64 .eq) | 0xd7 => some (.rel .b64 .ne)
  | 0xd8 => some (.rel .b64 .ltS) | 0xd9 => some (.rel .b64 .gtS)
  | 0xda => some (.rel .b64 .leS) | 0xdb => some (.rel .b64 .geS)
  | 0xdc => some (.extmul .b32 false true) | 0xdd => some (.extmul .b32 true true)
  | 0xde => some (.extmul .b32 false false) | 0xdf => some (.extmul .b32 true false)
  | 0xe0 => some (.unF .f32 .abs) | 0xe1 => some (.unF .f32 .neg) | 0xe3 => some (.unF .f32 .sqrt)
  | 0xe4 => some (.binF .f32 .add) | 0xe5 => some (.binF .f32 .sub)
  | 0xe6 => some (.binF .f32 .mul) | 0xe7 => some (.binF .f32 .div)
  | 0xe8 => some (.binF .f32 .min) | 0xe9 => some (.binF .f32 .max)
  | 0xea => some (.binF .f32 .pmin) | 0xeb => some (.binF .f32 .pmax)
  | 0xec => some (.unF .f64 .abs) | 0xed => some (.unF .f64 .neg) | 0xef => some (.unF .f64 .sqrt)
  | 0xf0 => some (.binF .f64 .add) | 0xf1 => some (.binF .f64 .sub)
  | 0xf2 => some (.binF .f64 .mul) | 0xf3 => some (.binF .f64 .div)
  | 0xf4 => some (.binF .f64 .min) | 0xf5 => some (.binF .f64 .max)
  | 0xf6 => some (.binF .f64 .pmin) | 0xf7 => some (.binF .f64 .pmax)
  | 0xf8 => some (.truncSat true) | 0xf9 => some (.truncSat false)
  | 0xfa => some (.convert true) | 0xfb => some (.convert false)
  | _ => none

section Int

variable {w : Nat}

def satS (w : Nat) (z : Int) : BitVec w := BitVec.ofInt w (max (-(2 ^ (w - 1))) (min (2 ^ (w - 1) - 1) z))
def satU (w : Nat) (z : Int) : BitVec w := BitVec.ofInt w (max 0 (min (2 ^ w - 1) z))

def rel (op : IntRel) (a b : BitVec w) : Bool :=
  match op with
  | .eq => a == b | .ne => a != b
  | .ltS => a.slt b | .ltU => a.ult b | .gtS => b.slt a | .gtU => b.ult a
  | .leS => a.sle b | .leU => a.ule b | .geS => b.sle a | .geU => b.ule a

def mask (w : Nat) (b : Bool) : BitVec w := if b then BitVec.allOnes w else 0

def ext (signed : Bool) (u : Nat) (a : BitVec w) : BitVec u := if signed then a.signExtend u else a.setWidth u

end Int

end Vec

def VecUn.eval {w : Nat} (op : VecUn) (a : BitVec w) : BitVec w :=
  match op with
  | .abs => if 0 ≤ a.toInt then a else -a
  | .neg => -a
  | .popcnt => BitVec.ofNat w ((Ir.bitsOf w a.toNat).filter id).length

def VecBin.eval {w : Nat} (op : VecBin) (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .minS => if a.slt b then a else b
  | .minU => if a.ult b then a else b
  | .maxS => if b.slt a then a else b
  | .maxU => if b.ult a then a else b
  | .addSatS => Vec.satS w (a.toInt + b.toInt)
  | .addSatU => Vec.satU w ((a.toNat : Int) + b.toNat)
  | .subSatS => Vec.satS w (a.toInt - b.toInt)
  | .subSatU => Vec.satU w ((a.toNat : Int) - b.toNat)

def VecShift.eval {w : Nat} (op : VecShift) (a : BitVec w) (n : Nat) : BitVec w :=
  match op with
  | .shl => a <<< (n % w)
  | .shrS => a.sshiftRight (n % w)
  | .shrU => a >>> (n % w)

def FltTy.width : FltTy → Ir.FltW | .f32 => .f32 | .f64 => .f64
def FltTy.fmt (t : FltTy) : Ir.Soft.Fmt := Ir.Soft.fmt t.width
def FltTy.shape : FltTy → Shape | .f32 => .b32 | .f64 => .b64

inductive Pick
  | exact (bits : Nat)
  | canon
  | quiet
deriving DecidableEq, Repr

def canonNan (f : Ir.Soft.Fmt) (b : Nat) : Bool := f.isNan b && b % 2 ^ f.mant == 2 ^ (f.mant - 1)

def quietNan (f : Ir.Soft.Fmt) (b : Nat) : Bool := f.isNan b && b.testBit (f.mant - 1)

def Pick.of (f : Ir.Soft.Fmt) (ins : List Nat) (r : Nat) : Pick :=
  if f.isNan r then if ins.all (fun b => !f.isNan b || canonNan f b) then .canon else .quiet else .exact r

def Pick.allows (f : Ir.Soft.Fmt) (p : Pick) (b : Nat) : Bool :=
  match p with
  | .exact r => b == r % 2 ^ (f.mant + f.ebits + 1)
  | .canon => canonNan f b
  | .quiet => quietNan f b

def Pick.bits (p : Pick) : Option Nat := match p with | .exact r => some r | _ => none

def FltUn.pick (f : Ir.Soft.Fmt) (op : FltUn) (a : Nat) : Pick :=
  match op with
  | .abs => .exact (a % f.sign true)
  | .neg => .exact (f.flip a)
  | .sqrt => .of f [a] (f.sqrt a)
  | .ceil => .of f [a] (f.whole .ceil a)
  | .floor => .of f [a] (f.whole .floor a)
  | .trunc => .of f [a] (f.whole .trunc a)
  | .nearest => .of f [a] (f.whole .round a)

def VecFlt.pick (f : Ir.Soft.Fmt) (op : VecFlt) (a b : Nat) : Pick :=
  match op with
  | .add => .of f [a, b] (f.add a b)
  | .sub => .of f [a, b] (f.sub a b)
  | .mul => .of f [a, b] (f.mul a b)
  | .div => .of f [a, b] (f.div a b)
  | .min => .of f [a, b] (f.bin .min a b)
  | .max => .of f [a, b] (f.bin .max a b)
  | .pmin => .exact (if f.order b a = some .lt then b else a)
  | .pmax => .exact (if f.order a b = some .lt then b else a)

def FltRel.holds (f : Ir.Soft.Fmt) (op : FltRel) (a b : Nat) : Bool :=
  let r := f.order a b
  match op with
  | .eq => r == some .eq
  | .ne => r != some .eq
  | .lt => r == some .lt
  | .gt => r == some .gt
  | .le => r == some .lt || r == some .eq
  | .ge => r == some .gt || r == some .eq

def truncTo (signed : Bool) (a : Nat) : BitVec 32 :=
  let f := Ir.Soft.fmt .f32
  let sat := fun z => if signed then Vec.satS 32 z else Vec.satU 32 z
  match f.read a with
  | .nan => 0
  | .inf neg => sat (if neg then -(2 ^ 64) else 2 ^ 64)
  | .fin _ _ _ => match f.trunc? a with
    | some (z, _) => sat z
    | none => 0

def fromInt (z : Int) : Nat := (Ir.Soft.fmt .f32).round (decide (z < 0)) z.natAbs 0

def Lanes.picked (s : Shape) (f : Ir.Soft.Fmt) (g : Nat → Pick) (st : List Value) (m : Memory) : Eff :=
  if (List.range s.count).all fun i => (g i).bits.isSome then
    .ok (.v128 (Lanes.of s fun i => BitVec.ofNat s.bits ((g i).bits.getD 0)) :: st) m
  else .ask .number fun
    | .v128 r => if (List.range s.count).all fun i => (g i).allows f (Lanes.at_ s r i).toNat then some (.v128 r :: st, m) else none
    | _ => none

def Shape.scalar (s : Shape) : Value → Option (BitVec s.bits)
  | .i32 v => match s with | .b64 => none | _ => some (v.setWidth _)
  | .i64 v => match s with | .b64 => some v | _ => none
  | _ => none

def FltTy.scalar (t : FltTy) : Value → Option (BitVec t.shape.bits)
  | .f32 v => match t with | .f32 => some v | _ => none
  | .f64 v => match t with | .f64 => some v | _ => none
  | _ => none

namespace VecOp

open Lanes

def ints1 : VecOp → BitVec 128 → Option (BitVec 128)
  | .not, a => some (~~~a)
  | .un s op, a => some (of s fun i => op.eval (at_ s a i))
  | .pairs s g, a => some (of s.wide fun i => Vec.ext g _ (at_ s a (2 * i)) + Vec.ext g _ (at_ s a (2 * i + 1)))
  | .extend s h g, a => some (of s.wide fun i => Vec.ext g _ (at_ s a (i + if h then s.wide.count else 0)))
  | .truncSat g, a => some (of .b32 fun i => truncTo g (at_ .b32 a i).toNat)
  | .convert g, a => some (of .b32 fun i =>
      BitVec.ofNat 32 (fromInt (if g then (at_ .b32 a i).toInt else ((at_ .b32 a i).toNat : Int))))
  | _, _ => none

def ints2 : VecOp → BitVec 128 → BitVec 128 → Option (BitVec 128)
  | .and, a, b => some (a &&& b)
  | .andnot, a, b => some (a &&& ~~~b)
  | .or, a, b => some (a ||| b)
  | .xor, a, b => some (a ^^^ b)
  | .swizzle, a, b => some (of .b8 fun i => if (at_ .b8 b i).toNat < 16 then at_ .b8 a (at_ .b8 b i).toNat else 0)
  | .rel s op, a, b => some (of s fun i => Vec.mask _ (Vec.rel op (at_ s a i) (at_ s b i)))
  | .relF t op, a, b => some (of t.shape fun i => Vec.mask _ (op.holds t.fmt (at_ t.shape a i).toNat (at_ t.shape b i).toNat))
  | .bin s op, a, b => some (of s fun i => op.eval (at_ s a i) (at_ s b i))
  | .narrow s g, a, b => some (of s.half fun i =>
      let x := if i < s.count then at_ s a i else at_ s b (i - s.count)
      if g then Vec.satS _ x.toInt else Vec.satU _ x.toInt)
  | .extmul s h g, a, b => some (of s.wide fun i =>
      let j := i + if h then s.wide.count else 0
      Vec.ext g _ (at_ s a j) * Vec.ext g _ (at_ s b j))
  | .dot, a, b => some (of .b32 fun i =>
      (at_ .b16 a (2 * i)).signExtend 32 * (at_ .b16 b (2 * i)).signExtend 32 +
        (at_ .b16 a (2 * i + 1)).signExtend 32 * (at_ .b16 b (2 * i + 1)).signExtend 32)
  | _, _, _ => none

def test : VecOp → BitVec 128 → Option (BitVec 32)
  | .anyTrue, a => some (if a = 0 then 0 else 1)
  | .allTrue s, a => some (if (List.range s.count).all fun i => at_ s a i != 0 then 1 else 0)
  | .bitmask s, a => some (BitVec.ofNat 32 (Ir.ofBits ((List.range s.count).map fun i => (at_ s a i).msb)))
  | _, _ => none

def exec (op : VecOp) (st : List Value) (m : Memory) : Eff :=
  match op, st with
  | .splat s, v :: st => match s.scalar v with
    | some x => .ok (.v128 (of s fun _ => x) :: st) m
    | none => .stuck .badStack
  | .splatF t, v :: st => match t.scalar v with
    | some x => .ok (.v128 (of t.shape fun _ => x) :: st) m
    | none => .stuck .badStack
  | .shift s o, .i32 n :: .v128 a :: st => .ok (.v128 (of s fun i => o.eval (at_ s a i) n.toNat) :: st) m
  | .bitselect, .v128 c :: .v128 b :: .v128 a :: st => .ok (.v128 ((a &&& c) ||| (b &&& ~~~c)) :: st) m
  | .unF t o, .v128 a :: st => picked t.shape t.fmt (fun i => o.pick t.fmt (at_ t.shape a i).toNat) st m
  | .binF t o, .v128 b :: .v128 a :: st =>
    picked t.shape t.fmt (fun i => o.pick t.fmt (at_ t.shape a i).toNat (at_ t.shape b i).toNat) st m
  | .demote, .v128 a :: st => picked .b32 (Ir.Soft.fmt .f32) (fun i =>
      if i < 2 then demoted (at_ .b64 a i).toNat else .exact 0) st m
  | .promote, .v128 a :: st => picked .b64 (Ir.Soft.fmt .f64) (fun i => promoted (at_ .b32 a i).toNat) st m
  | op, .v128 b :: st => match op.test b with
    | some r => .ok (.i32 r :: st) m
    | none => match op.ints1 b with
      | some r => .ok (.v128 r :: st) m
      | none => match st with
        | .v128 a :: st => match op.ints2 a b with
          | some r => .ok (.v128 r :: st) m
          | none => .stuck .badStack
        | _ => .stuck .badStack
  | _, _ => .stuck .badStack
where
  turn (f g : Ir.Soft.Fmt) (a : Nat) : Pick :=
    if f.isNan a then if canonNan f a then .canon else .quiet else .exact (f.convert g a)
  demoted (a : Nat) : Pick := turn (Ir.Soft.fmt .f64) (Ir.Soft.fmt .f32) a
  promoted (a : Nat) : Pick := turn (Ir.Soft.fmt .f32) (Ir.Soft.fmt .f64) a

end VecOp

namespace Vec

open Lanes

def VecMemOp.bytes : VecMemOp → Nat
  | .load | .store => 16
  | .loadExt _ _ => 8
  | .loadSplat s | .loadZero s => s.bytes

def VecMemOp.value : VecMemOp → Nat → BitVec 128
  | .load, n | .store, n | .loadZero _, n => BitVec.ofNat 128 n
  | .loadExt s g, n => of s.wide fun i => ext g _ (at_ s (BitVec.ofNat 128 n) i)
  | .loadSplat s, n => of s fun _ => BitVec.ofNat s.bits n

def put (s : Shape) (v : BitVec 128) (l : Nat) (x : BitVec s.bits) : BitVec 128 := of s fun i => if i = l then x else at_ s v i

def pack (s : Shape) (signed : Bool) (x : BitVec s.bits) : Value :=
  match s with
  | .b64 => .i64 x
  | _ => .i32 (ext signed 32 x)

def packF (t : FltTy) (x : BitVec t.shape.bits) : Value :=
  match t with
  | .f32 => .f32 x
  | .f64 => .f64 x

def VecLaneMem.shape : VecLaneMem → Shape | .load s | .store s => s
def VecLaneOp.shape : VecLaneOp → Shape | .extract s _ | .replace s => s | .extractF t | .replaceF t => t.shape

def execMem (op : VecMemOp) (x : MemArg) (st : List Value) (m : Memory) : Eff :=
  match op, st with
  | .store, .v128 v :: .i32 a :: st => match m.store (a.toNat + x.offset) 16 v.toNat with
    | some m => .ok st m
    | none => .trap .memory
  | .store, _ => .stuck .badStack
  | op, .i32 a :: st => match m.load (a.toNat + x.offset) (VecMemOp.bytes op) with
    | some n => .ok (.v128 (VecMemOp.value op n) :: st) m
    | none => .trap .memory
  | _, _ => .stuck .badStack

def execLaneMem (op : VecLaneMem) (x : MemArg) (l : Nat) (st : List Value) (m : Memory) : Eff :=
  if l < (VecLaneMem.shape op).count then match op, st with
    | .load s, .v128 v :: .i32 a :: st => match m.load (a.toNat + x.offset) s.bytes with
      | some n => .ok (.v128 (put s v l (BitVec.ofNat s.bits n)) :: st) m
      | none => .trap .memory
    | .store s, .v128 v :: .i32 a :: st => match m.store (a.toNat + x.offset) s.bytes (at_ s v l).toNat with
      | some m => .ok st m
      | none => .trap .memory
    | _, _ => .stuck .badStack
  else .stuck .badIndex

def execLane (op : VecLaneOp) (l : Nat) (st : List Value) (m : Memory) : Eff :=
  if l < (VecLaneOp.shape op).count then match op, st with
    | .extract s g, .v128 v :: st => .ok (pack s g (at_ s v l) :: st) m
    | .extractF t, .v128 v :: st => .ok (packF t (at_ t.shape v l) :: st) m
    | .replace s, x :: .v128 v :: st => match s.scalar x with
      | some x => .ok (.v128 (put s v l x) :: st) m
      | none => .stuck .badStack
    | .replaceF t, x :: .v128 v :: st => match t.scalar x with
      | some x => .ok (.v128 (put t.shape v l x) :: st) m
      | none => .stuck .badStack
    | _, _ => .stuck .badStack
  else .stuck .badIndex

def shuffled (ls : List Nat) (a b : BitVec 128) : BitVec 128 :=
  of .b8 fun i => if ls.getD i 0 < 16 then at_ .b8 a (ls.getD i 0) else at_ .b8 b (ls.getD i 0 - 16)

def lanesOk (ls : List Nat) : Bool := ls.length == 16 && ls.all (· < 32)

def exec (v : Vec) (st : List Value) (m : Memory) : Eff :=
  match v, st with
  | .const c, st => .ok (.v128 c :: st) m
  | .mem n x, st => match memOp n with
    | some op => execMem op x st m
    | none => .stuck (.unmodeled (.vec v))
  | .memLane n x l, st => match laneMem n with
    | some op => execLaneMem op x l st m
    | none => .stuck (.unmodeled (.vec v))
  | .lane n l, st => match laneOp n with
    | some op => execLane op l st m
    | none => .stuck (.unmodeled (.vec v))
  | .shuffle ls, .v128 b :: .v128 a :: st =>
    if lanesOk ls then .ok (.v128 (shuffled ls a b) :: st) m else .stuck .badIndex
  | .shuffle _, _ => .stuck .badStack
  | .plain n, st => match plainOp n with
    | some op => op.exec st m
    | none => .stuck (.unmodeled (.vec v))

end Vec

end Wasm
