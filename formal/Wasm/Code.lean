import Wasm.Reader
import Wasm.Syntax

set_option autoImplicit false

namespace Wasm

def intRels (t : IntTy) : List (Option Instr) :=
  some (.eqz t) :: [IntRel.eq, .ne, .ltS, .ltU, .gtS, .gtU, .leS, .leU, .geS, .geU].map fun o => some (.intRel t o)

def fltRels (t : FltTy) : List (Option Instr) := [FltRel.eq, .ne, .lt, .gt, .le, .ge].map fun o => some (.fltRel t o)

def intOps (t : IntTy) : List (Option Instr) :=
  ([IntUn.clz, .ctz, .popcnt].map fun o => some (.intUn t o)) ++
  ([IntBin.add, .sub, .mul, .divS, .divU, .remS, .remU, .and, .or, .xor, .shl, .shrS, .shrU, .rotl, .rotr].map fun o => some (.intBin t o))

def fltOps (t : FltTy) : List (Option Instr) :=
  ([FltUn.abs, .neg, .ceil, .floor, .trunc, .nearest, .sqrt].map fun o => some (.fltUn t o)) ++
  ([FltBin.add, .sub, .mul, .div, .min, .max, .copysign].map fun o => some (.fltBin t o))

def converts (t : FltTy) : List (Option Instr) :=
  [some (.cvt (.convert t .i32 true)), some (.cvt (.convert t .i32 false)), some (.cvt (.convert t .i64 true)), some (.cvt (.convert t .i64 false))]

def casts (l : List Cvt) : List (Option Instr) := l.map fun c => some (.cvt c)

def numeric : Array (Option Instr) :=
  (intRels .i32 ++ intRels .i64 ++ fltRels .f32 ++ fltRels .f64 ++
    intOps .i32 ++ intOps .i64 ++ fltOps .f32 ++ fltOps .f64 ++
    casts [.wrap] ++ List.replicate 4 none ++ casts [.extendS, .extendU] ++ List.replicate 4 none ++
    converts .f32 ++ casts [.demote] ++ converts .f64 ++ casts [.promote, .bitsOfF32, .bitsOfF64, .f32OfBits, .f64OfBits, .ext8, .ext16]).toArray

def IntRel.at : IntRel → Nat
  | .eq => 0 | .ne => 1 | .ltS => 2 | .ltU => 3 | .gtS => 4 | .gtU => 5 | .leS => 6 | .leU => 7 | .geS => 8 | .geU => 9
def IntUn.at : IntUn → Nat | .clz => 0 | .ctz => 1 | .popcnt => 2
def IntBin.at : IntBin → Nat
  | .add => 3 | .sub => 4 | .mul => 5 | .divS => 6 | .divU => 7 | .remS => 8 | .remU => 9 | .and => 10 | .or => 11 | .xor => 12
  | .shl => 13 | .shrS => 14 | .shrU => 15 | .rotl => 16 | .rotr => 17
def FltRel.at : FltRel → Nat | .eq => 0 | .ne => 1 | .lt => 2 | .gt => 3 | .le => 4 | .ge => 5
def FltUn.at : FltUn → Nat | .abs => 0 | .neg => 1 | .ceil => 2 | .floor => 3 | .trunc => 4 | .nearest => 5 | .sqrt => 6
def FltBin.at : FltBin → Nat | .add => 7 | .sub => 8 | .mul => 9 | .div => 10 | .min => 11 | .max => 12 | .copysign => 13

def convertAt (src : IntTy) (signed : Bool) : Nat := (match src with | .i32 => 0 | .i64 => 2) + (if signed then 0 else 1)

def Instr.number : Instr → Option Nat
  | .eqz .i32 => some 0x45 | .eqz .i64 => some 0x50
  | .intRel .i32 o => some (0x46 + o.at) | .intRel .i64 o => some (0x51 + o.at)
  | .fltRel .f32 o => some (0x5b + o.at) | .fltRel .f64 o => some (0x61 + o.at)
  | .intUn .i32 o => some (0x67 + o.at) | .intUn .i64 o => some (0x79 + o.at)
  | .intBin .i32 o => some (0x67 + o.at) | .intBin .i64 o => some (0x79 + o.at)
  | .fltUn .f32 o => some (0x8b + o.at) | .fltUn .f64 o => some (0x99 + o.at)
  | .fltBin .f32 o => some (0x8b + o.at) | .fltBin .f64 o => some (0x99 + o.at)
  | .cvt .wrap => some 0xa7 | .cvt .extendS => some 0xac | .cvt .extendU => some 0xad
  | .cvt (.convert .f32 s u) => some (0xb2 + convertAt s u) | .cvt .demote => some 0xb6
  | .cvt (.convert .f64 s u) => some (0xb7 + convertAt s u) | .cvt .promote => some 0xbb
  | .cvt .bitsOfF32 => some 0xbc | .cvt .bitsOfF64 => some 0xbd | .cvt .f32OfBits => some 0xbe | .cvt .f64OfBits => some 0xbf
  | .cvt .ext8 => some 0xc0 | .cvt .ext16 => some 0xc1
  | _ => none

set_option maxRecDepth 8192 in
theorem numeric_number {i : Instr} {n : Nat} (h : i.number = some n) :
    0x45 ≤ n ∧ n < 0xc2 ∧ numeric[n - 0x45]? = some (some i) := by
  cases i with
  | eqz t => cases t <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | intRel t o => cases t <;> cases o <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | intUn t o => cases t <;> cases o <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | intBin t o => cases t <;> cases o <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | fltRel t o => cases t <;> cases o <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | fltUn t o => cases t <;> cases o <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | fltBin t o => cases t <;> cases o <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
  | cvt o =>
    cases o with
    | convert t s u => cases t <;> cases s <;> cases u <;> (cases h; exact ⟨by decide, by decide, rfl⟩)
    | truncSat => cases h
    | _ => cases h; exact ⟨by decide, by decide, rfl⟩
  | _ => cases h

inductive Vec.Shape | mem | memLane | const | shuffle | lane | plain deriving DecidableEq, Repr

def Vec.shapeOf (op : Nat) : Option Vec.Shape :=
  if op ≤ 11 then some .mem
  else if op = 12 then some .const
  else if op = 13 then some .shuffle
  else if op ≤ 20 then some .plain
  else if op ≤ 34 then some .lane
  else if op ≤ 83 then some .plain
  else if op ≤ 91 then some .memLane
  else if op ≤ 93 then some .mem
  else if op ∈ [154, 162, 165, 166, 175, 176, 178, 179, 180, 187, 194, 197, 198, 207, 208, 210, 211, 212, 226, 238] then none
  else if op ≤ 255 then some .plain
  else none

namespace Reader

def valTy : Reader ValTy := do
  let p ← place
  let c ← byte
  match c.toNat with
  | 0x7f => pure .i32
  | 0x7e => pure .i64
  | 0x7d => pure .f32
  | 0x7c => pure .f64
  | 0x7b => pure .v128
  | _ => failAt p s!"byte {c} is no value type of this model"

def blockTy : Reader BlockTy := do
  let p ← place
  let c ← byte
  match c.toNat with
  | 0x40 => pure .empty
  | 0x7f => pure (.val .i32)
  | 0x7e => pure (.val .i64)
  | 0x7d => pure (.val .f32)
  | 0x7c => pure (.val .f64)
  | 0x7b => pure (.val .v128)
  | _ => failAt p s!"byte {c} is no block type of this model"

def memArg : Reader MemArg := do
  let p ← place
  let a ← u32
  if a < 64 then do
    let o ← u32
    pure ⟨a, o⟩
  else failAt p "a memory index or an alignment that is too large"

def zero (what : String) (i : Instr) : Reader Instr := do
  exactly 0 what
  pure i

def saturate (n : Nat) : Cvt := .truncSat (if n < 4 then .i32 else .i64) (if n % 4 < 2 then .f32 else .f64) (n % 2 == 0)

def bulk : Reader Instr := do
  let p ← place
  let n ← u32
  if n < 8 then pure (.cvt (saturate n))
  else if n = 10 then do
    exactly 0 "memory 0"
    zero "memory 0" .memoryCopy
  else if n = 11 then zero "memory 0" .memoryFill
  else failAt p s!"instruction 0xfc {n} is not in this model"

def simd : Reader Vec := do
  let p ← place
  let n ← u32
  match Vec.shapeOf n with
  | some .mem => do
    let m ← memArg
    pure (.mem n m)
  | some .memLane => do
    let m ← memArg
    let l ← byte
    pure (.memLane n m l.toNat)
  | some .const => do
    let v ← little 16
    pure (.const (BitVec.ofNat 128 v))
  | some .shuffle => do
    let ls ← many byte 16 #[]
    pure (.shuffle (ls.toList.map UInt8.toNat))
  | some .lane => do
    let l ← byte
    pure (.lane n l.toNat)
  | some .plain => pure (.plain n)
  | none => failAt p s!"instruction 0xfd {n} is not in this model"

def withU32 (f : Nat → Instr) : Reader Instr := do
  let n ← u32
  pure (f n)

def withMem (f : MemArg → Instr) : Reader Instr := do
  let m ← memArg
  pure (f m)

def withBlock (f : BlockTy → Instr) : Reader Instr := do
  let t ← blockTy
  pure (f t)

def rest (p : Nat) (c : Nat) : Reader Instr :=
  match c with
  | 0x20 => withU32 .localGet
  | 0x21 => withU32 .localSet
  | 0x22 => withU32 .localTee
  | 0x23 => withU32 .globalGet
  | 0x24 => withU32 .globalSet
  | 0x41 => do
    let z ← signed 5 32
    pure (.i32Const (BitVec.ofInt 32 z))
  | 0x42 => do
    let z ← signed 10 64
    pure (.i64Const (BitVec.ofInt 64 z))
  | 0x28 => withMem (.load .i32)
  | 0x29 => withMem (.load .i64)
  | 0x2a => withMem (.load .f32)
  | 0x2b => withMem (.load .f64)
  | 0x2c => withMem (.load .s8)
  | 0x2d => withMem (.load .u8)
  | 0x2e => withMem (.load .s16)
  | 0x2f => withMem (.load .u16)
  | 0x36 => withMem (.store .i32)
  | 0x37 => withMem (.store .i64)
  | 0x38 => withMem (.store .f32)
  | 0x39 => withMem (.store .f64)
  | 0x3a => withMem (.store .b8)
  | 0x3b => withMem (.store .b16)
  | 0x0b => pure .end_
  | 0x0c => withU32 .br
  | 0x0d => withU32 .brIf
  | 0x02 => withBlock .block
  | 0x03 => withBlock .loop
  | 0x04 => withBlock .if_
  | 0x05 => pure .else_
  | 0x10 => withU32 .call
  | 0x11 => do
    let t ← u32
    zero "table 0" (.callIndirect t)
  | 0x00 => pure .unreachable
  | 0x01 => pure .nop
  | 0x0e => do
    let ls ← vec u32
    let d ← u32
    pure (.brTable ls.toList d)
  | 0x0f => pure .return_
  | 0x1a => pure .drop
  | 0x1b => pure .select
  | 0x3f => zero "memory 0" .memorySize
  | 0x40 => zero "memory 0" .memoryGrow
  | 0x43 => do
    let v ← little 4
    pure (.f32Const (BitVec.ofNat 32 v))
  | 0x44 => do
    let v ← little 8
    pure (.f64Const (BitVec.ofNat 64 v))
  | 0xfc => bulk
  | 0xfd => do
    let v ← simd
    pure (.vec v)
  | c => failAt p s!"instruction {c} is not in this model"

def instr : Reader Instr := do
  let p ← place
  let c ← byte
  if 0x45 ≤ c.toNat ∧ c.toNat < 0xc2 then
    match numeric[c.toNat - 0x45]? with
    | some (some i) => pure i
    | _ => failAt p s!"instruction {c} is not in this model"
  else rest p c.toNat

end Reader

namespace Writer

def valTy : ValTy → UInt8 | .i32 => 0x7f | .i64 => 0x7e | .f32 => 0x7d | .f64 => 0x7c | .v128 => 0x7b

def blockTy : BlockTy → List UInt8 | .empty => [0x40] | .val t => [valTy t]

def memArg (m : MemArg) : List UInt8 := u32 m.align ++ u32 m.offset

def saturateAt (to : IntTy) (src : FltTy) (s : Bool) : Nat :=
  (match to with | .i32 => 0 | .i64 => 4) + (match src with | .f32 => 0 | .f64 => 2) + (if s then 0 else 1)

def simd : Vec → List UInt8
  | .mem op m => u32 op ++ memArg m
  | .memLane op m l => u32 op ++ (memArg m ++ [UInt8.ofNat l])
  | .const v => u32 12 ++ little 16 v.toNat
  | .shuffle ls => u32 13 ++ ls.map UInt8.ofNat
  | .lane op l => u32 op ++ [UInt8.ofNat l]
  | .plain op => u32 op

def loadAt : LoadOp → UInt8
  | .i32 => 0x28 | .i64 => 0x29 | .f32 => 0x2a | .f64 => 0x2b | .s8 => 0x2c | .u8 => 0x2d | .s16 => 0x2e | .u16 => 0x2f

def storeAt : StoreOp → UInt8 | .i32 => 0x36 | .i64 => 0x37 | .f32 => 0x38 | .f64 => 0x39 | .b8 => 0x3a | .b16 => 0x3b

def other : Instr → List UInt8
  | .unreachable => [0x00] | .nop => [0x01]
  | .block t => 0x02 :: blockTy t | .loop t => 0x03 :: blockTy t | .if_ t => 0x04 :: blockTy t
  | .else_ => [0x05] | .end_ => [0x0b]
  | .br l => 0x0c :: u32 l | .brIf l => 0x0d :: u32 l
  | .brTable ls d => 0x0e :: (vec u32 ls ++ u32 d)
  | .return_ => [0x0f]
  | .call f => 0x10 :: u32 f
  | .callIndirect t => 0x11 :: (u32 t ++ [0])
  | .drop => [0x1a] | .select => [0x1b]
  | .localGet x => 0x20 :: u32 x | .localSet x => 0x21 :: u32 x | .localTee x => 0x22 :: u32 x
  | .globalGet x => 0x23 :: u32 x | .globalSet x => 0x24 :: u32 x
  | .load op m => loadAt op :: memArg m
  | .store op m => storeAt op :: memArg m
  | .memorySize => [0x3f, 0] | .memoryGrow => [0x40, 0]
  | .memoryCopy => 0xfc :: (u32 10 ++ [0, 0]) | .memoryFill => 0xfc :: (u32 11 ++ [0])
  | .i32Const v => 0x41 :: signed 5 v.toInt
  | .i64Const v => 0x42 :: signed 10 v.toInt
  | .f32Const v => 0x43 :: little 4 v.toNat
  | .f64Const v => 0x44 :: little 8 v.toNat
  | .cvt (.truncSat to src s) => 0xfc :: u32 (saturateAt to src s)
  | .vec v => 0xfd :: simd v
  | _ => []

def instr (i : Instr) : List UInt8 :=
  match i.number with
  | some n => [UInt8.ofNat n]
  | none => other i

end Writer

def MemArg.fits (m : MemArg) : Bool := m.align < 64 && m.offset < 2 ^ 32

def Vec.fits : Vec → Bool
  | .mem op m => op < 2 ^ 32 && shapeOf op == some .mem && m.fits
  | .memLane op m l => op < 2 ^ 32 && shapeOf op == some .memLane && m.fits && l < 256
  | .const _ => true
  | .shuffle ls => ls.length == 16 && ls.all (· < 256)
  | .lane op l => op < 2 ^ 32 && shapeOf op == some .lane && l < 256
  | .plain op => op < 2 ^ 32 && shapeOf op == some .plain

def Instr.fits : Instr → Bool
  | .br x | .brIf x | .call x | .callIndirect x | .localGet x | .localSet x | .localTee x | .globalGet x | .globalSet x => x < 2 ^ 32
  | .brTable ls d => ls.length < 2 ^ 32 && ls.all (· < 2 ^ 32) && d < 2 ^ 32
  | .load _ m | .store _ m => m.fits
  | .vec v => v.fits
  | _ => true

namespace Reads

open Reader (rest)

theorem valTy (t : ValTy) : Reads Reader.valTy [Writer.valTy t] t := by
  refine .place fun p => .last (.byte _) ?_
  cases t <;> exact .pure _

theorem blockTy (t : BlockTy) : Reads Reader.blockTy (Writer.blockTy t) t := by
  refine .place fun p => ?_
  cases t with
  | empty => exact .head (.pure _)
  | val t => cases t <;> exact .head (.pure _)

theorem memArg {m : MemArg} (h : m.fits = true) : Reads Reader.memArg (Writer.memArg m) m := by
  simp only [MemArg.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  refine .place fun p => (Reads.u32 (by omega)).bind ?_
  rw [ite_eq_left h.1]
  exact .last (.u32 h.2) (.pure _)

theorem withU32 {f : Nat → Instr} {n : Nat} (h : n < 2 ^ 32) : Reads (Reader.withU32 f) (Writer.u32 n) (f n) := .last (.u32 h) (.pure _)

theorem withMem {f : MemArg → Instr} {m : MemArg} (h : m.fits = true) : Reads (Reader.withMem f) (Writer.memArg m) (f m) :=
  .last (.memArg h) (.pure _)

theorem withBlock {f : BlockTy → Instr} (t : BlockTy) : Reads (Reader.withBlock f) (Writer.blockTy t) (f t) := .last (.blockTy t) (.pure _)

theorem zero (what : String) (i : Instr) : Reads (Reader.zero what i) [0] i := .last (.exactly 0 what) (.pure _)

theorem simd {v : Vec} (h : v.fits = true) : Reads Reader.simd (Writer.simd v) v := by
  refine .place fun p => ?_
  cases v with
  | mem op m =>
    simp only [Vec.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine (Reads.u32 h.1.1).bind ?_
    rw [h.1.2]
    exact .last (.memArg h.2) (.pure _)
  | memLane op m l =>
    simp only [Vec.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine (Reads.u32 h.1.1.1).bind ?_
    rw [h.1.1.2]
    refine (Reads.memArg h.1.2).bind (.last (.byte _) ?_)
    rw [show (UInt8.ofNat l).toNat = l by rw [UInt8.toNat_ofNat']; omega]
    exact .pure _
  | const v =>
    refine (Reads.u32 (n := 12) (by omega)).bind ?_
    refine .last (.little 16 v.toNat (by have := v.isLt; omega)) ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact .pure _
  | shuffle ls =>
    simp only [Vec.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine (Reads.u32 (n := 13) (by omega)).bind ?_
    have := Reads.many (f := fun x => [x]) (ls.map UInt8.ofNat) (fun x _ => .byte x) #[]
    rw [List.length_map, h.1] at this
    have e : (ls.map UInt8.ofNat).flatMap (fun x => [x]) = ls.map UInt8.ofNat := by simp [List.flatMap_singleton']
    rw [e] at this
    refine .last this ?_
    have e : ((#[] ++ (ls.map UInt8.ofNat).toArray).toList.map UInt8.toNat) = ls := by
      simp only [List.nil_append, Array.toList_append, List.map_map]
      conv => rhs; rw [← List.map_id ls]
      refine List.map_congr_left fun x hx => ?_
      have := h.2 x hx
      simp only [Function.comp, id, UInt8.toNat_ofNat']
      omega
    rw [e]
    exact .pure _
  | lane op l =>
    simp only [Vec.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine (Reads.u32 h.1.1).bind ?_
    rw [h.1.2]
    refine .last (.byte _) ?_
    rw [show (UInt8.ofNat l).toNat = l by rw [UInt8.toNat_ofNat']; omega]
    exact .pure _
  | plain op =>
    simp only [Vec.fits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine .last (.u32 h.1) ?_
    rw [h.2]
    exact .pure _

theorem bulk (n : Nat) (h : n < 8) : Reads Reader.bulk (Writer.u32 n) (.cvt (Reader.saturate n)) := by
  refine .place fun p => .last (.u32 (by omega)) ?_
  rw [ite_eq_left h]
  exact .pure _

theorem other {i : Instr} (hn : i.number = none) (h : i.fits = true) :
    ∃ c bs, Writer.other i = c :: bs ∧ ¬ (0x45 ≤ c.toNat ∧ c.toNat < 0xc2) ∧ ∀ p, Reads (rest p c.toNat) bs i := by
  cases i with
  | unreachable | nop | else_ | end_ | return_ | drop | select => exact ⟨_, _, rfl, by decide, fun p => .pure _⟩
  | block t | loop t | if_ t => exact ⟨_, _, rfl, by decide, fun p => .withBlock t⟩
  | br x | brIf x | call x | localGet x | localSet x | localTee x | globalGet x | globalSet x =>
    simp only [Instr.fits, decide_eq_true_eq] at h
    exact ⟨_, _, rfl, by decide, fun p => .withU32 h⟩
  | callIndirect x =>
    simp only [Instr.fits, decide_eq_true_eq] at h
    exact ⟨_, _, rfl, by decide, fun p => (Reads.u32 h).bind (.zero _ _)⟩
  | brTable ls d =>
    simp only [Instr.fits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨_, _, rfl, by decide, fun p => (Reads.vec ls h.1.1 fun x hx => .u32 (h.1.2 x hx)).bind (.last (.u32 h.2) (.pure _))⟩
  | load op m => cases op <;> exact ⟨_, _, rfl, by decide, fun p => .withMem h⟩
  | store op m => cases op <;> exact ⟨_, _, rfl, by decide, fun p => .withMem h⟩
  | memorySize | memoryGrow => exact ⟨_, _, rfl, by decide, fun p => .zero _ _⟩
  | memoryCopy =>
    exact ⟨_, _, rfl, by decide, fun p => .place fun p => (Reads.u32 (n := 10) (by omega)).bind (.bind (.exactly 0 _) (.zero _ _))⟩
  | memoryFill => exact ⟨_, _, rfl, by decide, fun p => .place fun p => (Reads.u32 (n := 11) (by omega)).bind (.zero _ _)⟩
  | i32Const v =>
    refine ⟨_, _, rfl, by decide, fun p => .last (.signed 5 32 v.toInt ?_ ?_ (by omega) (by omega) (by omega)) ?_⟩
    · have := v.le_toInt; simpa using this
    · have := v.toInt_lt; simpa using this
    · rw [BitVec.ofInt_toInt]; exact .pure _
  | i64Const v =>
    refine ⟨_, _, rfl, by decide, fun p => .last (.signed 10 64 v.toInt ?_ ?_ (by omega) (by omega) (by omega)) ?_⟩
    · have := v.le_toInt; simpa using this
    · have := v.toInt_lt; simpa using this
    · rw [BitVec.ofInt_toInt]; exact .pure _
  | f32Const v =>
    refine ⟨_, _, rfl, by decide, fun p => .last (.little 4 v.toNat (by have := v.isLt; omega)) ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact .pure _
  | f64Const v =>
    refine ⟨_, _, rfl, by decide, fun p => .last (.little 8 v.toNat (by have := v.isLt; omega)) ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact .pure _
  | cvt op =>
    cases op with
    | truncSat to src s => cases to <;> cases src <;> cases s <;> exact ⟨_, _, rfl, by decide, fun p => Reads.bulk _ (by decide)⟩
    | convert t s u => cases t <;> cases hn
    | _ => cases hn
  | vec v => exact ⟨_, _, rfl, by decide, fun p => .last (.simd h) (.pure _)⟩
  | eqz t => cases t <;> cases hn
  | intRel t o => cases t <;> cases hn
  | intUn t o => cases t <;> cases hn
  | intBin t o => cases t <;> cases hn
  | fltRel t o => cases t <;> cases hn
  | fltUn t o => cases t <;> cases hn
  | fltBin t o => cases t <;> cases hn

theorem instr {i : Instr} (h : i.fits = true) : Reads Reader.instr (Writer.instr i) i := by
  unfold Writer.instr
  refine .place fun p => ?_
  cases hn : i.number with
  | some n =>
    have hn := numeric_number hn
    refine .last (.byte _) ?_
    have e : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; omega
    simp only [e]
    rw [ite_eq_left ⟨hn.1, hn.2.1⟩, hn.2.2]
    exact .pure _
  | none =>
    obtain ⟨c, bs, e, hc, hr⟩ := other hn h
    dsimp only
    rw [e]
    refine .head ?_
    rw [ite_eq_right hc]
    exact hr p

theorem instr_some {i : Instr} (h : i.fits = true) : Writer.instr i ≠ [] := by
  unfold Writer.instr
  cases hn : i.number with
  | some n => simp
  | none =>
    obtain ⟨c, bs, e, _⟩ := other hn h
    simp [e]

end Reads

end Wasm
