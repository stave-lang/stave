import Wasm.Form

set_option autoImplicit false

namespace Wasm.Forms

def ints : List Nat :=
  [0, 1, 2, 7, 10, 31, 32, 33, 63, 64, 127, 128, 255, 0x7fff, 0x8000, 0xffff, 0x12345678, 0x7fffffff, 0x80000000, 0x80000001, 0xdeadbeef,
   0xfffffff9, 0xfffffffe, 0xffffffff]

def wides : List Nat :=
  ints ++ [0x100000000, 0x123456789abcdef0, 0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, 0xfffffffffffffff9, 0xffffffff00000000,
   0xffffffff80000000, 0xffffffffffffffff]

def singles : List Nat :=
  [0, 0x80000000, 1, 0x80000001, 0x007fffff, 0x00800000, 0x3f800000, 0xbf800000, 0x3f000000, 0xbf000000, 0x3fc00000, 0x40200000, 0xc0200000,
   0x3effffff, 0x3f7fffff, 0x3f800001, 0x4b000001, 0x4b7fffff, 0x4effffff, 0x4f000000, 0xcf000000, 0x4f800000, 0x5f000000, 0xdf000000, 0x5f800000,
   0x7f7fffff, 0xff7fffff, 0x7f800000, 0xff800000, 0x7fc00000, 0xffc00000, 0x7fc12345, 0x7f800001, 0xffa00000]

def doubles : List Nat :=
  [0, 0x8000000000000000, 1, 0x8000000000000001, 0x000fffffffffffff, 0x0010000000000000, 0x3ff0000000000000, 0xbff0000000000000,
   0x3fe0000000000000, 0xbfe0000000000000, 0x3ff8000000000000, 0x4004000000000000, 0xc004000000000000, 0x3fdfffffffffffff, 0x3fefffffffffffff,
   0x3ff0000000000001, 0x3ff0000010000000, 0x3ff0000030000000, 0x36a0000000000000, 0x3690000000000000, 0x47efffffe0000000, 0x47efffffefffffff,
   0x47effffff0000000, 0x4330000000000001, 0x41dfffffffc00000, 0x41e0000000000000, 0xc1e0000000200000, 0x41efffffffe00000, 0x41f0000000000000,
   0x43e0000000000000, 0xc3e0000000000000, 0x43f0000000000000, 0x7fefffffffffffff, 0xffefffffffffffff, 0x7ff0000000000000, 0xfff0000000000000,
   0x7ff8000000000000, 0xfff8000000000000, 0x7ff8000012345678, 0x7ff0000000000001, 0xfff4000000000000]

def values : ValTy → List Value
  | .i32 => ints.map fun n => .i32 (BitVec.ofNat 32 n)
  | .i64 => wides.map fun n => .i64 (BitVec.ofNat 64 n)
  | .f32 => singles.map fun n => .f32 (BitVec.ofNat 32 n)
  | .f64 => doubles.map fun n => .f64 (BitVec.ofNat 64 n)
  | .v128 => []

def product : List ValTy → List (List Value)
  | [] => [[]]
  | t :: ts => (values t).flatMap fun v => (product ts).map (v :: ·)

def whole (name : String) (params : List ValTy) (result : Option ValTy) (i : Instr) : Form := ⟨name, params, result, [i], product params⟩

def int (t : IntTy) : ValTy × String := match t with | .i32 => (.i32, "i32") | .i64 => (.i64, "i64")
def flt (t : FltTy) : ValTy × String := match t with | .f32 => (.f32, "f32") | .f64 => (.f64, "f64")

def text {α : Type} [Repr α] (a : α) : String := ((reprStr a).splitOn ".").getLast!

def ofInt (t : IntTy) : List Form :=
  let (v, n) := int t
  [whole (n ++ ".eqz") [v] (some .i32) (.eqz t)] ++
  ([IntRel.eq, .ne, .ltS, .ltU, .gtS, .gtU, .leS, .leU, .geS, .geU].map fun o => whole (n ++ "." ++ text o) [v, v] (some .i32) (.intRel t o)) ++
  ([IntUn.clz, .ctz, .popcnt].map fun o => whole (n ++ "." ++ text o) [v] (some v) (.intUn t o)) ++
  ([IntBin.add, .sub, .mul, .divS, .divU, .remS, .remU, .and, .or, .xor, .shl, .shrS, .shrU, .rotl, .rotr].map fun o =>
    whole (n ++ "." ++ text o) [v, v] (some v) (.intBin t o))

def ofFlt (t : FltTy) : List Form :=
  let (v, n) := flt t
  ([FltRel.eq, .ne, .lt, .gt, .le, .ge].map fun o => whole (n ++ "." ++ text o) [v, v] (some .i32) (.fltRel t o)) ++
  ([FltUn.abs, .neg, .ceil, .floor, .trunc, .nearest, .sqrt].map fun o => whole (n ++ "." ++ text o) [v] (some v) (.fltUn t o)) ++
  ([FltBin.add, .sub, .mul, .div, .min, .max, .copysign].map fun o => whole (n ++ "." ++ text o) [v, v] (some v) (.fltBin t o))

def casts : List Form :=
  [whole "wrap" [.i64] (some .i32) (.cvt .wrap), whole "extendS" [.i32] (some .i64) (.cvt .extendS), whole "extendU" [.i32] (some .i64) (.cvt .extendU),
   whole "ext8" [.i32] (some .i32) (.cvt .ext8), whole "ext16" [.i32] (some .i32) (.cvt .ext16),
   whole "demote" [.f64] (some .f32) (.cvt .demote), whole "promote" [.f32] (some .f64) (.cvt .promote),
   whole "bitsOfF32" [.f32] (some .i32) (.cvt .bitsOfF32), whole "bitsOfF64" [.f64] (some .i64) (.cvt .bitsOfF64),
   whole "f32OfBits" [.i32] (some .f32) (.cvt .f32OfBits), whole "f64OfBits" [.i64] (some .f64) (.cvt .f64OfBits)] ++
  [FltTy.f32, .f64].flatMap fun f => [IntTy.i32, .i64].flatMap fun i => [true, false].flatMap fun s =>
    let sign := if s then "S" else "U"
    [whole s!"{(flt f).2}.convert.{(int i).2}{sign}" [(int i).1] (some (flt f).1) (.cvt (.convert f i s)),
     whole s!"{(int i).2}.truncSat.{(flt f).2}{sign}" [(flt f).1] (some (int i).1) (.cvt (.truncSat i f s))]

def places : List Value :=
  [0, 1, 3, 100, 248, 249, 252, 253, 254, 255, 65280, 65520, 65527, 65528, 65529, 65532, 65533, 65534, 65535, 65536, 65537, 0x7fffffff, 0xfffffff8,
   0xffffffff].map fun n => .i32 (BitVec.ofNat 32 n)

def offsets : List Nat := [0, 1, 65532, 0xffffffff]

def loads : List Form :=
  ([(LoadOp.i32, ValTy.i32, 2), (.i64, .i64, 3), (.f32, .f32, 2), (.f64, .f64, 3), (.s8, .i32, 0), (.u8, .i32, 0), (.s16, .i32, 1), (.u16, .i32, 1)]).flatMap
    fun (o, t, a) => offsets.map fun d => ⟨s!"load.{text o}+{d}", [.i32], some t, [.load o ⟨if d = 0 then a else 0, d⟩], places.map ([·])⟩

def stores : List Form :=
  ([(StoreOp.i32, Value.i32 0x89abcdef, 2), (.i64, .i64 0x8123456789abcdef, 3), (.f32, .f32 0x7fa12345, 2), (.f64, .f64 0xfff123456789abcd, 3),
    (.b8, .i32 0x89abcdef, 0), (.b16, .i32 0x89abcdef, 1)]).flatMap
    fun (o, v, a) => offsets.map fun d => ⟨s!"store.{text o}+{d}", [.i32, v.type], none, [.store o ⟨if d = 0 then a else 0, d⟩], places.map ([·, v])⟩

def i32s (l : List Nat) : List Value := l.map fun n => .i32 (BitVec.ofNat 32 n)

def bulk : List Form :=
  let three := [[0, 8, 16], [8, 0, 16], [4, 0, 200], [0, 4, 200], [65500, 0, 36], [65500, 0, 37], [0, 65500, 36], [0, 65500, 37], [65536, 0, 0],
    [65537, 0, 0], [0, 65536, 0], [0, 65537, 0], [0, 0, 0], [0xffffffff, 0, 1], [0, 0xffffffff, 1], [0, 0, 0xffffffff], [20, 20, 9], [65535, 300, 1]].map i32s
  [⟨"memory.copy", [.i32, .i32, .i32], none, [.memoryCopy], three⟩, ⟨"memory.fill", [.i32, .i32, .i32], none, [.memoryFill], three⟩,
   ⟨"memory.size", [], some .i32, [.memorySize], [[]]⟩,
   ⟨"memory.grow", [.i32], some .i32, [.memoryGrow], [0, 1, 2, 3, 65535, 65536, 0x7fffffff, 0xffffffff].map fun n => i32s [n]⟩,
   ⟨"memory.size after grow", [.i32], some .i32, [.memoryGrow, .drop, .memorySize], [0, 3, 0xffffffff].map fun n => i32s [n]⟩]

def few : List Value := i32s [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0xffffffff]

def control : List Form :=
  [⟨"unreachable", [], none, [.unreachable], [[]]⟩,
   ⟨"nop", [.i32], some .i32, [.nop], [i32s [5]]⟩,
   ⟨"drop", [.i32, .i64], some .i32, [.drop], [[.i32 7, .i64 9]]⟩,
   ⟨"select i64", [.i64, .i64, .i32], some .i64, [.select], few.map fun c => [.i64 7, .i64 9, c]⟩,
   ⟨"select f32", [.f32, .f32, .i32], some .f32, [.select], few.map fun c => [.f32 0x7fa00000, .f32 9, c]⟩,
   ⟨"locals", [.i64], some .i64, [.localTee 2, .localGet 2, .localGet 3, .intBin .i64 .sub, .localSet 3, .localGet 3, .intBin .i64 .add], [[.i64 12345]]⟩,
   ⟨"fresh locals", [], some .f64, [.localGet 5], [[]]⟩,
   ⟨"globals", [.i32], some .i32, [.globalGet 0, .intBin .i32 .add, .globalSet 0, .globalGet 0], few.map ([·])⟩,
   ⟨"global i64", [], some .i64, [.globalGet 1, .globalGet 2, .intBin .i64 .mul, .globalSet 1, .globalGet 1], [[]]⟩,
   ⟨"block", [.i32], some .i32, [.localSet 0, .block (.val .i32), .i64Const 9, .i32Const 11, .localGet 0, .brIf 0, .drop, .drop, .i32Const 12, .end_], few.map ([·])⟩,
   ⟨"if with else", [.i32], some .i64, [.if_ (.val .i64), .i64Const 1, .else_, .i64Const 2, .end_], few.map ([·])⟩,
   ⟨"if without else", [.i32], some .i32, [.if_ .empty, .i32Const 3, .localSet 1, .end_, .localGet 1], few.map ([·])⟩,
   ⟨"if in a block", [.i32], some .i32,
     [.localSet 0, .block .empty, .localGet 0, .if_ .empty, .localGet 0, .i32Const 1, .intBin .i32 .and, .brIf 1, .i32Const 5, .localSet 1, .else_, .i32Const 6,
      .localSet 1, .end_, .localGet 1, .i32Const 10, .intBin .i32 .mul, .localSet 1, .end_, .localGet 1], few.map ([·])⟩,
   ⟨"loop", [.i32], some .i32,
     [.localSet 0, .loop .empty, .localGet 1, .localGet 0, .intBin .i32 .add, .localSet 1, .localGet 0, .i32Const 1, .intBin .i32 .sub, .localTee 0,
      .i32Const 0, .intRel .i32 .gtS, .brIf 0, .end_, .localGet 1], (few.take 10).map ([·])⟩,
   ⟨"br_table", [.i32], some .i32,
     [.localSet 0, .block .empty, .block .empty, .block .empty, .block .empty, .localGet 0, .brTable [2, 0, 1, 1] 3, .end_, .i32Const 1, .localSet 1, .end_,
      .localGet 1, .i32Const 2, .intBin .i32 .or, .localSet 1, .end_, .localGet 1, .i32Const 4, .intBin .i32 .or, .localSet 1, .end_, .localGet 1], few.map ([·])⟩,
   ⟨"br_table with a value", [.i32], some .i32,
     [.localSet 0, .block (.val .i32), .block (.val .i32), .i32Const 40, .localGet 0, .brTable [1] 0, .end_, .i32Const 2, .intBin .i32 .add, .end_], few.map ([·])⟩,
   ⟨"br out of the function", [.i32], none, [.localSet 0, .block .empty, .i64Const 1, .localGet 0, .brIf 1, .drop, .end_, .i32Const 64, .i32Const 1, .store .i32 ⟨2, 0⟩], few.map ([·])⟩,
   ⟨"return in a loop", [], none, [.loop .empty, .i32Const 64, .i32Const 1, .store .i32 ⟨2, 0⟩, .return_, .end_, .unreachable], [[]]⟩,
   ⟨"call", [.i32, .i32], some .i32, [.call 0], few.flatMap fun a => few.map fun b => [a, b]⟩,
   ⟨"call with other types", [.i64, .f64], some .f64, [.call 1], [[.i64 5, .f64 0x3ff8000000000000]]⟩,
   ⟨"call that traps", [], none, [.i32Const 64, .i32Const 1, .store .i32 ⟨2, 0⟩, .call 2], [[]]⟩,
   ⟨"call without end", [], none, [.call 3], [[]]⟩,
   ⟨"recursion", [.i32], some .i32, [.call 4], (few.take 10).map ([·])⟩,
   ⟨"call_indirect", [.i32, .i32, .i32], some .i32, [.callIndirect 1], few.map fun i => [.i32 50, .i32 8, i]⟩,
   ⟨"call_indirect with one value", [.i32, .i32], some .i32, [.callIndirect 3], few.map fun i => [.i32 5, i]⟩]

def all : List Form := ofInt .i32 ++ ofInt .i64 ++ ofFlt .f32 ++ ofFlt .f64 ++ casts ++ loads ++ stores ++ bulk ++ control

end Wasm.Forms
