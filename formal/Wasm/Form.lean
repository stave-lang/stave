import Wasm.State

set_option autoImplicit false

namespace Wasm

structure Form where
  name : String
  params : List ValTy
  result : Option ValTy
  code : List Instr
  inputs : List (List Value)

namespace Form

def pattern (i : Nat) : UInt8 := UInt8.ofNat (i * 0x9d + 0x35)

def high : Nat := pageSize - 256
def slot : Nat := 0x8000

def image : List Data :=
  [⟨0, ⟨(Array.range 256).map pattern⟩⟩, ⟨BitVec.ofNat 32 high, ⟨(Array.range 256).map fun i => pattern (high + i)⟩⟩]

def const : Value → Instr
  | .i32 v => .i32Const v | .i64 v => .i64Const v | .f32 v => .f32Const v | .f64 v => .f64Const v | .v128 v => .vec (.const v)

def keep : ValTy → Instr
  | .i32 => .store .i32 ⟨0, 0⟩ | .i64 => .store .i64 ⟨0, 0⟩ | .f32 => .store .f32 ⟨0, 0⟩ | .f64 => .store .f64 ⟨0, 0⟩
  | .v128 => .vec (.mem 11 ⟨0, 0⟩)

def wrapped (F : Form) (args : List Value) : List Instr :=
  let core := args.map const ++ F.code
  match F.result with
  | some t => .i32Const (BitVec.ofNat 32 slot) :: core ++ [keep t, .end_]
  | none => core ++ [.end_]

def body (F : Form) (args : List Value) : Body := ⟨[(2, .i32), (2, .i64), (1, .f32), (1, .f64)], (F.wrapped args).toArray⟩

def digits (n : Nat) : List UInt8 := (toString n).toUTF8.data.toList

def named (F : Form) (args : List Value) : Body :=
  ⟨F.params.map fun t => (1, t),
   ((args.zipIdx.flatMap fun (v, i) => [const v, .localSet i]) ++
    (match F.result with
      | some t => .i32Const (BitVec.ofNat 32 slot) :: F.code ++ [keep t, .end_]
      | none => F.code ++ [.end_])).toArray⟩

def types : Array FuncTy :=
  #[⟨[], []⟩, ⟨[.i32, .i32], [.i32]⟩, ⟨[.i64, .f64], [.f64]⟩, ⟨[.i32], [.i32]⟩]

def helpers : List (Nat × Body) :=
  [(1, ⟨[], #[.localGet 0, .localGet 1, .intBin .i32 .sub, .end_]⟩),
   (2, ⟨[(1, .f64)], #[.localGet 1, .localGet 2, .fltBin .f64 .sub, .localTee 2, .return_, .end_]⟩),
   (0, ⟨[], #[.unreachable, .end_]⟩),
   (0, ⟨[], #[.call 3, .end_]⟩),
   (3, ⟨[], #[.localGet 0, .eqz .i32, .if_ .empty, .i32Const 1, .return_, .end_, .localGet 0, .localGet 0, .i32Const 1, .intBin .i32 .sub,
     .call 4, .intBin .i32 .mul, .end_]⟩)]

def module (F : Form) (locals : Bool) : Module where
  types := types
  funcs := (helpers.map Prod.fst ++ F.inputs.map fun _ => 0).toArray
  table := some ⟨8, some 8⟩
  memory := some ⟨1, some 3⟩
  globals := [⟨.i32, true, .i32Const 0x101000⟩, ⟨.i64, true, .i64Const (-5)⟩, ⟨.i64, false, .i64Const 77⟩]
  exports := ⟨[109], .memory, 0⟩ :: (List.range F.inputs.length).map fun i => ⟨116 :: digits i, .func, helpers.length + i⟩
  elems := [⟨1, [0, 1, 2, 3, 4]⟩]
  dataCount := some 2
  code := (helpers.map Prod.snd ++ F.inputs.map (if locals then F.named else F.body)).toArray
  data := image

end Form

end Wasm
