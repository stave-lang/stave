import Wasm.Form
import Wasm.VecExec

set_option autoImplicit false

namespace Wasm

namespace Vec

def shapeName : Shape → String | .b8 => "i8x16" | .b16 => "i16x8" | .b32 => "i32x4" | .b64 => "i64x2"
def floatName : FltTy → String | .f32 => "f32x4" | .f64 => "f64x2"
def side : Bool → String | true => "_s" | false => "_u"
def part : Bool → String | true => "high" | false => "low"

def relName : IntRel → String
  | .eq => "eq" | .ne => "ne" | .ltS => "lt_s" | .ltU => "lt_u" | .gtS => "gt_s" | .gtU => "gt_u"
  | .leS => "le_s" | .leU => "le_u" | .geS => "ge_s" | .geU => "ge_u"

def relFName : FltRel → String | .eq => "eq" | .ne => "ne" | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge"
def unName : VecUn → String | .abs => "abs" | .neg => "neg" | .popcnt => "popcnt"

def binName : VecBin → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .minS => "min_s" | .minU => "min_u" | .maxS => "max_s" | .maxU => "max_u"
  | .addSatS => "add_sat_s" | .addSatU => "add_sat_u" | .subSatS => "sub_sat_s" | .subSatU => "sub_sat_u"

def shiftName : VecShift → String | .shl => "shl" | .shrS => "shr_s" | .shrU => "shr_u"

def unFName : FltUn → String
  | .abs => "abs" | .neg => "neg" | .ceil => "ceil" | .floor => "floor" | .trunc => "trunc" | .nearest => "nearest"
  | .sqrt => "sqrt"

def binFName : VecFlt → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .min => "min" | .max => "max" | .pmin => "pmin"
  | .pmax => "pmax"

def opName : VecOp → String
  | .swizzle => "i8x16.swizzle"
  | .splat s => shapeName s ++ ".splat"
  | .splatF t => floatName t ++ ".splat"
  | .rel s op => shapeName s ++ "." ++ relName op
  | .relF t op => floatName t ++ "." ++ relFName op
  | .not => "v128.not" | .and => "v128.and" | .andnot => "v128.andnot" | .or => "v128.or" | .xor => "v128.xor"
  | .bitselect => "v128.bitselect" | .anyTrue => "v128.any_true"
  | .un s op => shapeName s ++ "." ++ unName op
  | .bin s op => shapeName s ++ "." ++ binName op
  | .shift s op => shapeName s ++ "." ++ shiftName op
  | .allTrue s => shapeName s ++ ".all_true"
  | .bitmask s => shapeName s ++ ".bitmask"
  | .narrow s g => shapeName s.half ++ ".narrow_" ++ shapeName s ++ side g
  | .pairs s g => shapeName s.wide ++ ".extadd_pairwise_" ++ shapeName s ++ side g
  | .extend s h g => shapeName s.wide ++ ".extend_" ++ part h ++ "_" ++ shapeName s ++ side g
  | .extmul s h g => shapeName s.wide ++ ".extmul_" ++ part h ++ "_" ++ shapeName s ++ side g
  | .dot => "i32x4.dot_i16x8_s"
  | .unF t op => floatName t ++ "." ++ unFName op
  | .binF t op => floatName t ++ "." ++ binFName op
  | .truncSat g => "i32x4.trunc_sat_f32x4" ++ side g
  | .convert g => "f32x4.convert_i32x4" ++ side g
  | .demote => "f32x4.demote_f64x2_zero"
  | .promote => "f64x2.promote_low_f32x4"

def memName : VecMemOp → String
  | .load => "v128.load" | .store => "v128.store"
  | .loadExt s g => s!"v128.load{s.bits}x{s.count / 2}{side g}"
  | .loadSplat s => s!"v128.load{s.bits}_splat"
  | .loadZero s => s!"v128.load{s.bits}_zero"

def laneMemName : VecLaneMem → String
  | .load s => s!"v128.load{s.bits}_lane" | .store s => s!"v128.store{s.bits}_lane"

def laneName : VecLaneOp → String
  | .extract s g => shapeName s ++ ".extract_lane" ++ (match s with | .b8 | .b16 => side g | _ => "")
  | .replace s => shapeName s ++ ".replace_lane"
  | .extractF t => floatName t ++ ".extract_lane"
  | .replaceF t => floatName t ++ ".replace_lane"

def names : List (Nat × String) :=
  (List.range 256).filterMap fun n =>
    if n = 0x0c then some (n, "v128.const") else if n = 0x0d then some (n, "i8x16.shuffle")
    else match memOp n with
    | some op => some (n, memName op)
    | none => match laneMem n with
      | some op => some (n, laneMemName op)
      | none => match laneOp n with
        | some op => some (n, laneName op)
        | none => (plainOp n).map fun op => (n, opName op)

def bits8 : List Nat := [0, 1, 0x7f, 0x80, 0xff, 0x55, 0xaa, 0xfe, 2, 0x81, 0x40, 0xc0, 15, 16, 7, 0x3c]
def bits16 : List Nat := [0, 1, 0x7fff, 0x8000, 0xffff, 0x00ff, 0xff00, 0x8001]
def bits32 : List Nat := [0, 1, 0x7fffffff, 0x80000000, 0xffffffff, 0x0000ffff, 0xffff0000, 0x80000001]
def bits64 : List Nat := [0, 1, 0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff, 0x00000000ffffffff]

def floats32 : List Nat :=
  [0, 0x80000000, 0x3f800000, 0xbf800000, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7fa00000, 0x7fc00001, 0xffd12345,
   1, 0x807fffff, 0x00800000, 0x7f7fffff, 0xff7fffff, 0x3f000000, 0xbf000000, 0x3fc00000, 0x40200000, 0xc0200000, 0x3effffff,
   0x4f000000, 0xcf000000, 0x4f800000, 0x4effffff, 0xcf000001, 0x5f000000, 0x4b000001, 0x3dcccccd, 0x40490fdb]

def floats64 : List Nat :=
  [0, 0x8000000000000000, 0x3ff0000000000000, 0xbff0000000000000, 0x7ff0000000000000, 0xfff0000000000000, 0x7ff8000000000000,
   0xfff8000000000000, 0x7ff4000000000000, 0x7ff8000000000001, 1, 0x800fffffffffffff, 0x7fefffffffffffff, 0x3fe0000000000000,
   0xbfe0000000000000, 0x3ff8000000000000, 0x4004000000000000, 0xc004000000000000, 0x3fdfffffffffffff, 0x4330000000000001,
   0x47efffffe0000000, 0x47effffff0000000, 0x36a0000000000000, 0x3690000000000000, 0x3fb999999999999a, 0x400921fb54442d18]

def spread (s : Shape) (l : List Nat) (k : Nat) : BitVec 128 :=
  Lanes.of s fun i => BitVec.ofNat _ (l.getD ((k + i) % l.length) 0)

def turns (s : Shape) (l : List Nat) : List (BitVec 128) := (List.range ((l.length + s.count - 1) / s.count)).map fun k => spread s l (k * s.count)

def noise (k : Nat) : BitVec 128 :=
  BitVec.ofNat 128 ((List.range 8).foldl (fun n i => (n * 6364136223846793005 + 1442695040888963407 * (k + i + 1)) % 2 ^ 128) (k * 0x9e3779b97f4a7c15 + 0xb5))

def noises : List (BitVec 128) := (List.range 6).map noise

def plainInputs : List (BitVec 128) :=
  [0, BitVec.allOnes 128] ++ turns .b8 bits8 ++ turns .b16 bits16 ++ turns .b32 bits32 ++ turns .b64 bits64 ++ noises

def intPairs (s : Shape) : List (BitVec 128 × BitVec 128) :=
  let l := match s with | .b8 => bits8 | .b16 => bits16 | .b32 => bits32 | .b64 => bits64
  ((List.range l.length).map fun k => (spread s l 0, spread s l k)) ++
    ((List.range l.length).map fun k => (spread s l 5, spread s l k)) ++ (List.range 6).map fun k => (noise k, noise (k + 7))

def floatList (t : FltTy) : List Nat := match t with | .f32 => floats32 | .f64 => floats64

def floatOnes (t : FltTy) : List (BitVec 128) := turns t.shape (floatList t) ++ noises

def floatPairs (t : FltTy) : List (BitVec 128 × BitVec 128) :=
  let l := floatList t
  (List.range l.length).flatMap fun k => (turns t.shape l).map fun a => (a, Lanes.of t.shape fun i =>
    BitVec.ofNat _ (l.getD ((((List.range l.length).find? fun j => l.getD j 0 == (Lanes.at_ t.shape a i).toNat).getD 0 + k) % l.length) 0))

def lo (v : BitVec 128) : Value := .i64 (v.extractLsb' 0 64)
def hi (v : BitVec 128) : Value := .i64 (v.extractLsb' 64 64)
def halves (v : BitVec 128) : List Value := [lo v, hi v]

def fetch (x : Nat) : List Instr :=
  [.localGet x, .vec (.plain 0x12), .localGet (x + 1), .vec (.lane 0x1e 1)]

def keep (code : List Instr) : List Instr :=
  .i32Const (BitVec.ofNat 32 Form.slot) :: code ++ [.vec (.mem 0x0b ⟨4, 0⟩)]

def named (n : Nat) : String := ((names.find? (·.1 == n)).map (·.2)).getD s!"0xfd {n}"

def one (n : Nat) (v : Vec) (ins : List (BitVec 128)) : Form :=
  ⟨named n, [.i64, .i64], none, keep (fetch 0 ++ [.vec v]), ins.map halves⟩

def two (n : Nat) (v : Vec) (ins : List (BitVec 128 × BitVec 128)) : Form :=
  ⟨named n, [.i64, .i64, .i64, .i64], none, keep (fetch 0 ++ fetch 2 ++ [.vec v]), ins.map fun p => halves p.1 ++ halves p.2⟩

def scalars (t : ValTy) : List Value :=
  match t with
  | .i32 => (bits32 ++ [0x80, 0x7f, 0x8000, 0x12345678]).map fun n => .i32 (BitVec.ofNat 32 n)
  | .i64 => (bits64 ++ [0x123456789abcdef0]).map fun n => .i64 (BitVec.ofNat 64 n)
  | .f32 => floats32.map fun n => .f32 (BitVec.ofNat 32 n)
  | .f64 => floats64.map fun n => .f64 (BitVec.ofNat 64 n)
  | .v128 => []

def Shape.unpacked : Shape → ValTy | .b64 => .i64 | _ => .i32
def FltTy.val : FltTy → ValTy | .f32 => .f32 | .f64 => .f64

def plainForm (n : Nat) (op : VecOp) : Form :=
  let v := Vec.plain n
  match op with
  | .splat s => ⟨named n, [Shape.unpacked s], none, keep [.localGet 0, .vec v], (scalars (Shape.unpacked s)).map fun x => [x]⟩
  | .splatF t => ⟨named n, [FltTy.val t], none, keep [.localGet 0, .vec v], (scalars (FltTy.val t)).map fun x => [x]⟩
  | .shift s _ => ⟨named n, [.i64, .i64, .i32], none, keep (fetch 0 ++ [.localGet 2, .vec v]),
      [spread s bits8 0, noise 1, noise 2].flatMap fun a =>
        [0, 1, s.bits - 1, s.bits, s.bits + 3, 0xffffffff, 0x80000000].map fun k => halves a ++ [.i32 (BitVec.ofNat 32 k)]⟩
  | .bitselect => ⟨named n, [.i64, .i64, .i64, .i64, .i64, .i64], none, keep (fetch 0 ++ fetch 2 ++ fetch 4 ++ [.vec v]),
      (List.range 8).map fun k => halves (noise k) ++ halves (noise (k + 11)) ++ halves (if k = 0 then 0 else if k = 1 then BitVec.allOnes 128 else noise (k + 23))⟩
  | .anyTrue | .allTrue _ | .bitmask _ =>
    ⟨named n, [.i64, .i64], some .i32, fetch 0 ++ [.vec v], (plainInputs ++ (List.range 16).map fun k => BitVec.allOnes 128 ^^^ (0xff#128 <<< (8 * k))).map halves⟩
  | .not | .un _ _ | .pairs _ _ | .extend _ _ _ | .convert _ => one n v plainInputs
  | .unF t _ => one n v (floatOnes t)
  | .truncSat _ | .promote => one n v (floatOnes .f32)
  | .demote => one n v (floatOnes .f64)
  | .binF t _ | .relF t _ => two n v (floatPairs t)
  | .bin s _ | .rel s _ | .narrow s _ | .extmul s _ _ => two n v (intPairs s)
  | .dot => two n v (intPairs .b16)
  | .and | .or | .xor | .andnot | .swizzle => two n v (intPairs .b8)

def edges (k : Nat) : List Nat := [0, 1, 17, Form.high, pageSize - k, pageSize - k + 1, pageSize, 0xffffffff]

def alignOf (k : Nat) : Nat := k.log2

def memForms (n : Nat) (op : VecMemOp) : List Form :=
  let b := VecMemOp.bytes op
  let addrs := edges b
  match op with
  | .store => [⟨named n, [.i32, .i64, .i64], none, [.localGet 0] ++ fetch 1 ++ [.vec (.mem n ⟨0, 0⟩)],
      ((Form.slot + 3) :: addrs).map fun a => .i32 (BitVec.ofNat 32 a) :: halves (noise a)⟩]
  | _ => [0, 5, 0xffffffff].map fun o => ⟨s!"{named n} offset={o}", [.i32], none,
      keep [.localGet 0, .vec (.mem n ⟨alignOf b, o⟩)], addrs.map fun a => [.i32 (BitVec.ofNat 32 a)]⟩

def laneForms (n : Nat) (op : VecLaneMem) : List Form :=
  let s := VecLaneMem.shape op
  [0, 1, s.count - 1].map fun l =>
    let v := Vec.memLane n ⟨alignOf s.bytes, 2⟩ l
    let ins := ((Form.slot + 3) :: edges s.bytes ++ [pageSize - s.bytes - 2, pageSize - s.bytes - 1]).map fun a => .i32 (BitVec.ofNat 32 a) :: halves (noise a)
    match op with
    | .load _ => ⟨s!"{named n} {l}", [.i32, .i64, .i64], none, keep ([.localGet 0] ++ fetch 1 ++ [.vec v]), ins⟩
    | .store _ => ⟨s!"{named n} {l}", [.i32, .i64, .i64], none, [.localGet 0] ++ fetch 1 ++ [.vec v], ins⟩

def pickForms (n : Nat) (op : VecLaneOp) : List Form :=
  (List.range (VecLaneOp.shape op).count).map fun l =>
    let v := Vec.lane n l
    match op with
    | .extract s _ => ⟨s!"{named n} {l}", [.i64, .i64], some (Shape.unpacked s), fetch 0 ++ [.vec v],
        ([spread .b8 bits8 0] ++ noises.take 2).map halves⟩
    | .extractF t => ⟨s!"{named n} {l}", [.i64, .i64], some (FltTy.val t), fetch 0 ++ [.vec v],
        ([spread t.shape (floatList t) 2, noise 0]).map halves⟩
    | .replace s => ⟨s!"{named n} {l}", [.i64, .i64, Shape.unpacked s], none, keep (fetch 0 ++ [.localGet 2, .vec v]),
        ((scalars (Shape.unpacked s)).take 5).map fun x => halves (noise l) ++ [x]⟩
    | .replaceF t => ⟨s!"{named n} {l}", [.i64, .i64, FltTy.val t], none, keep (fetch 0 ++ [.localGet 2, .vec v]),
        ((scalars (FltTy.val t)).take 5).map fun x => halves (noise l) ++ [x]⟩

def shuffleForms : List Form :=
  [List.range 16, (List.range 16).map (· + 16), (List.range 16).map (31 - ·), (List.range 16).map (· * 2), List.replicate 16 21,
   [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7]].map fun ls =>
    { two 0x0d (.shuffle ls) [(noise 1, noise 2), (spread .b8 (List.range 16) 0, spread .b8 ((List.range 16).map (· + 16)) 0)] with
      name := s!"i8x16.shuffle {ls}" }

def constForms : List Form :=
  [⟨"v128.const", [], none, keep [.vec (.const (noise 3))], [[]]⟩]

def forms : List Form :=
  constForms ++ shuffleForms ++ (List.range 256).flatMap fun n =>
    match memOp n with
    | some op => memForms n op
    | none => match laneMem n with
      | some op => laneForms n op
      | none => match laneOp n with
        | some op => pickForms n op
        | none => match plainOp n with
          | some op => [plainForm n op]
          | none => []

end Vec

end Wasm
