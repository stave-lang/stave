import Ir
import IrText.Layout
import IrRun.Soft
set_option autoImplicit false

namespace Ir.Examples

def keys : Array Key := #[
  .int false .w8, .int true .w8, .int false .w32, .int true .w32, .int false .w64, .int true .w64,
  .bool, .char, .float .f32, .adt 0 [.ty 1], .adt 0 [.ty 7], .tuple [4, 4],
  .array 3 4, .ref true 12, .slice 3 none, .ref true 14, .vec 3 4, .mask 32 4,
  .vec 2 4, .tuple [0, 2], .ptr true 2, .ptr true 19, .adt 0 [.ty 8], .ptr true 9, .fn [2] 2 [], .tuple [5, 5]]

def shapes : Array (Option Shape) := keys.map fun k => match k with
  | .adt _ [.ty t] => some (.enum [[], [t]])
  | _ => none

def T : Types := ⟨keys, shapes, Read.layouts keys shapes⟩

def B : Tables := ⟨"x86_64-linux", false, T, [], #[], #[], #[], none, none, none⟩

def F : Fixed where
  fnAddr f := BitVec.ofNat 64 (16 * f + 4096)
  fnAt w := if w.toNat % 16 = 0 && 4096 ≤ w.toNat then some ((w.toNat - 4096) / 16) else none
  strAddr _ := 0
  staticAddr _ := 0
  table _ := 0
  pure := Soft.pure 0 T
  trap := Soft.trap T
  other _ _ _ _ := 0xee

def base : Word := 0x1000

def mem : Mem :=
  (⟨∅, [⟨base, 32, .heap⟩, ⟨0x2000, 16, .text⟩], 0⟩ : Mem).write base ((List.range 16).map fun i => some (UInt8.ofNat (i + 1)))

inductive Out
  | int (z : Int) | cells (c : Cells) | mem (c : Cells) | trap (k : TrapKind) | wrong (w : Wrong)
  | call (f : FnId) (as : List Int) | ask
deriving DecidableEq

def out (t : Ty) : Act → Out
  | .val (some (.int z)) _ => .int z
  | .val (some (.bool b)) _ => .int (if b then 1 else 0)
  | .val (some (.addr a)) _ => .int a.toNat
  | .val (some v) _ => .cells (T.store t v)
  | .val none m => .mem (m.cells base 32)
  | .trap k => .trap k
  | .wrong w => .wrong w
  | .call f as _ => .call f (as.map Val.toInt)
  | .ask _ _ => .ask

def go (op : Op) (t : Ty) (ts : List Ty) (as : List Val) : Out :=
  out t (act F B mem (fun _ => 0xaa) op (some t) (ts.map some) as)

def ints (l : List Int) : Val := .bits (l.flatMap fun z => bytes 4 (z % 2 ^ 32).toNat)
def is (l : List Int) : Out := .cells (cells (l.flatMap fun z => bytes 4 (z % 2 ^ 32).toNat))
def lanesOn (l : List Bool) : Val := .bits (l.flatMap fun b => List.replicate 4 (if b then 0xff else 0))
def full (n k : Nat) : Cells := (List.range k).map fun i => some (UInt8.ofNat (n + i))
def none' (n : Nat) : Cells := List.replicate n none

example : T.lay 11 = ⟨16, 8, [[0, 8]]⟩ ∧ T.lay 19 = ⟨8, 4, [[0, 4]]⟩ ∧ T.lay 9 = ⟨8, 4, [[], [4]]⟩ ∧ T.lay 16 = ⟨16, 16, []⟩ := by
  decide +kernel

example : go (.arith .add) 1 [1, 1] [.int 100, .int 27] = .int 127 := by decide +kernel
example : go (.arith .add) 1 [1, 1] [.int 100, .int 28] = .trap .overflow := by decide +kernel
example : go (.arith .sub) 0 [0, 0] [.int 3, .int 4] = .trap .overflow := by decide +kernel
example : go (.arith .mul) 3 [3, 3] [.int 65536, .int 32768] = .trap .overflow := by decide +kernel
example : go (.arith .neg) 1 [1] [.int (-128)] = .trap .overflow := by decide +kernel
example : go (.arith .div) 3 [3, 3] [.int (-7), .int 2] = .int (-3) := by decide +kernel
example : go (.arith .rem) 3 [3, 3] [.int (-7), .int 2] = .int (-1) := by decide +kernel
example : go (.arith .rem) 3 [3, 3] [.int 7, .int (-2)] = .int 1 := by decide +kernel
example : go (.arith .div) 3 [3, 3] [.int 1, .int 0] = .trap .divByZero := by decide +kernel
example : go (.arith .div) 3 [3, 3] [.int (-2 ^ 31), .int (-1)] = .trap .overflow := by decide +kernel
example : go (.arith .rem) 3 [3, 3] [.int (-2 ^ 31), .int (-1)] = .trap .overflow := by decide +kernel
example : go (.arith .shl) 1 [1, 1] [.int 3, .int 6] = .int (-64) := by decide +kernel
example : go (.arith .shr) 1 [1, 1] [.int (-5), .int 1] = .int (-3) := by decide +kernel
example : go (.arith .shr) 0 [0, 0] [.int 251, .int 1] = .int 125 := by decide +kernel
example : go (.arith .shl) 0 [0, 0] [.int 1, .int 8] = .trap .overflow := by decide +kernel

example : go (.total .subWrap) 0 [0, 0] [.int 3, .int 4] = .int 255 := by decide +kernel
example : go (.total .mulWrap) 1 [1, 1] [.int 127, .int 2] = .int (-2) := by decide +kernel
example : go (.total .shlWrap) 0 [0, 0] [.int 1, .int 9] = .int 2 := by decide +kernel
example : go (.total .shrWrap) 1 [1, 1] [.int (-128), .int 9] = .int (-64) := by decide +kernel
example : go (.total .addSat) 1 [1, 1] [.int 100, .int 100] = .int 127 := by decide +kernel
example : go (.total .subSat) 0 [0, 0] [.int 3, .int 4] = .int 0 := by decide +kernel
example : go (.total .subSat) 0 [0, 0] [.int 4, .int 3] = .int 1 := by decide +kernel
example : go (.total .xor) 1 [1, 1] [.int (-1), .int 1] = .int (-2) := by decide +kernel
example : go (.total .not) 0 [0] [.int 1] = .int 254 := by decide +kernel
example : go (.total .rotl) 0 [0, 0] [.int 0x81, .int 1] = .int 3 := by decide +kernel
example : go (.total .rotr) 0 [0, 0] [.int 0x81, .int 1] = .int 0xc0 := by decide +kernel
example : go (.total .clz) 2 [2] [.int 1] = .int 31 := by decide +kernel
example : go (.total .ctz) 2 [2] [.int 0] = .int 32 := by decide +kernel
example : go (.total .popcount) 1 [1] [.int (-1)] = .int 8 := by decide +kernel
example : go (.total .bswap) 2 [2] [.int 0x01020304] = .int 0x04030201 := by decide +kernel
example : go (.total .reverseBits) 0 [0] [.int 1] = .int 128 := by decide +kernel
example : go (.total .lt) 6 [1, 1] [.int (-1), .int 0] = .int 1 := by decide +kernel
example : go (.total .mulWide) 11 [4, 4] [.int (2 ^ 63), .int 6] = .cells (cells (bytes 8 3 ++ bytes 8 0)) := by decide +kernel
example : go (.total .mulWide) 25 [5, 5] [.int (-1), .int 1] =
    .cells (cells (bytes 8 (2 ^ 64 - 1) ++ bytes 8 (2 ^ 64 - 1))) := by decide +kernel
example : go (.total .checkedAdd) 9 [1, 1] [.int 100, .int 27] = .cells (full 1 1 ++ cells [0, 0, 0, 127] ++ none' 3) := by
  decide +kernel
example : go (.total .checkedAdd) 9 [1, 1] [.int 100, .int 28] = .cells (cells [0, 0, 0, 0] ++ none' 4) := by decide +kernel

example : go (.cast .wrap) 1 [2] [.int 200] = .int (-56) := by decide +kernel
example : go (.cast .wrap) 4 [1] [.int (-1)] = .int (2 ^ 64 - 1) := by decide +kernel
example : go (.cast .sat) 0 [3] [.int (-5)] = .int 0 := by decide +kernel
example : go (.cast .sat) 1 [3] [.int 300] = .int 127 := by decide +kernel
example : go (.cast .try) 10 [2] [.int 0xd800] = .cells (cells [0, 0, 0, 0] ++ none' 4) := by decide +kernel
example : go (.cast .try) 10 [2] [.int 0x41] = .cells (cells [1, 0, 0, 0, 0x41, 0, 0, 0]) := by decide +kernel
example : go (.cast .try) 22 [3] [.int 3] = .cells (cells ([1, 0, 0, 0] ++ bytes 4 0x40400000)) := by decide +kernel
example : go (.cast .try) 22 [3] [.int 16777217] = .cells (cells [0, 0, 0, 0] ++ none' 4) := by decide +kernel
example : go (.cast .round) 8 [3] [.int 16777217] = .cells (cells (bytes 4 0x4b800000)) := by decide +kernel
example : go (.cast .round) 8 [4] [.int (2 ^ 64 - 1)] = .cells (cells (bytes 4 0x5f800000)) := by decide +kernel
example : go (.cast .round) 8 [2] [.int 4294967295] = go (.cast .round) 8 [4] [.int 4294967295] := by decide +kernel
example : go (.cast .sat) 0 [8] [.bits (bytes 4 0x7fc00000)] = .int 0 := by decide +kernel

example : go .make 19 [0, 2] [.int 7, .int 9] = .cells (cells [7] ++ none' 3 ++ cells [9, 0, 0, 0]) := by decide +kernel
example : go .get 3 [12, 4] [.agg [.int 5, .int 6, .int 7, .int 8], .int 2] = .int 7 := by decide +kernel
example : go .get 3 [12, 4] [.agg [.int 5, .int 6, .int 7, .int 8], .int 4] = .trap .bounds := by decide +kernel
example : go .set 12 [12, 4, 3] [.agg [.int 5, .int 6, .int 7, .int 8], .int 1, .int (-1)] = is [5, -1, 7, 8] := by decide +kernel
example : go (.enumMake 1) 9 [1] [.int (-1)] = .cells (cells [1, 0, 0, 0, 255] ++ none' 3) := by decide +kernel
example : go .enumTag 2 [9] [.enm 1 [.int 5]] = .int 1 := by decide +kernel
example : go (.enumGet 1 0) 1 [9] [.enm 1 [.int 5]] = .int 5 := by decide +kernel
example : go (.enumGet 1 0) 0 [9] [.enm 0 []] = .int 0xee := by decide +kernel
example : go .select 3 [6, 3, 3] [.bool false, .int 1, .int 2] = .int 2 := by decide +kernel

example : go .load 2 [20] [.addr base] = .int 0x04030201 := by decide +kernel
example : go .load 1 [20] [.addr (base + 31)] = .int (-86) := by decide +kernel
example : go .load 2 [20] [.addr (base + 30)] = .wrong .dead := by decide +kernel
example : go .store 3 [21, 19] [.addr base, .agg [.int 0x77, .int 0x88]] =
    .mem (cells [0x77] ++ none' 3 ++ cells [0x88, 0, 0, 0] ++ full 9 8 ++ none' 16) := by decide +kernel
example : go .store 3 [23, 9] [.addr base, .enm 0 []] =
    .mem (cells [0, 0, 0, 0] ++ none' 4 ++ full 9 8 ++ none' 16) := by decide +kernel
example : go .store 3 [20, 2] [.addr 0x2000, .int 0] = .wrong .readOnly := by decide +kernel
example : go (.addrField 1) 20 [21] [.addr base] = .int 0x1004 := by decide +kernel
example : go (.addrEnumField 1 0) 20 [23] [.addr base] = .int 0x1004 := by decide +kernel
example : go .addrElem 20 [13, 4] [.addr base, .int 3] = .int 0x100c := by decide +kernel
example : go .addrElem 20 [20, 5] [.addr base, .int (-1)] = .int 0xffc := by decide +kernel
example : go .sliceLen 4 [15] [.fat base 5] = .int 5 := by decide +kernel
example : go .checkBounds 4 [4, 4] [.int 5, .int 5] = .trap .bounds := by decide +kernel
example : go .copyBytes 3 [20, 20, 4] [.addr (base + 16), .addr base, .int 16] = .mem (full 1 16 ++ full 1 16) := by
  decide +kernel
example : go .copyBytes 3 [20, 20, 4] [.addr (base + 8), .addr base, .int 9] = .wrong .overlap := by decide +kernel
example : go .copyBytes 3 [20, 20, 4] [.addr 0, .addr 1, .int 0] = .mem (full 1 16 ++ none' 16) := by decide +kernel
example : go .copyBytes 3 [20, 20, 4] [.addr base, .addr (base + 16), .int 8] =
    .mem (none' 8 ++ full 9 8 ++ none' 16) := by decide +kernel
example : go .fillBytes 3 [20, 0, 4] [.addr base, .int 9, .int 2] = .mem (cells [9, 9] ++ full 3 14 ++ none' 16) := by
  decide +kernel

example : go .callInd 2 [24, 2] [.code 4144 0x55, .int 7] = .call 3 [7, 0x55] := by decide +kernel
example : go .callInd 2 [24, 2] [.code 4145 0x55, .int 7] = .wrong .badFn := by decide +kernel

def head (n : Nat) (ps : List Ty) (r : Option Ty) : Head :=
  ⟨⟨[n], false⟩, "f", [], ps, r, [], none, none, false, false, false, false, none, true⟩

def calling (t : Ty) : Module := ⟨B, .opt, #[
  some ⟨head 0 [24] none, [], some #[⟨[(0, 24)], #[⟨some 1, .callInd, some t, [.val 0, .int 5 (some 2)], [some 24, some 2], none⟩], .ret none⟩]⟩,
  some ⟨head 1 [6] (some 2), [], some #[⟨[(0, 6)], #[], .ret (some (.int 1 (some 2)))⟩]⟩,
  some ⟨head 2 [2, 20] (some 2), [], some #[⟨[(0, 2), (1, 20)], #[], .ret (some (.val 0))⟩]⟩]⟩

def lands (t : Ty) (f : FnId) (env : Word) : Option (FnId × List Int) :=
  match step F (calling t) ⟨false, [], fun _ => 0⟩ ⟨[⟨0, 0, 0, bind [(0, 24)] [.code (F.fnAddr f) env] ∅, [], .none⟩], mem⟩ with
  | .next ⟨fr :: _, _⟩ => some (fr.fn, fr.env.toList.map (·.2.toInt))
  | .fin (.wrong .badFn) => none
  | _ => some (99, [])

example : lands 2 2 0x55 = some (2, [5, 0x55]) := by decide +kernel
example : lands 2 1 0x55 = none := by decide +kernel
example : lands 3 2 0x55 = none := by decide +kernel
example : lands 2 3 0x55 = none := by decide +kernel

example : go (.vecMem .load) 16 [15, 4] [.fat base 4, .int 0] = .cells (full 1 16) := by decide +kernel
example : go (.vecMem .loadAligned) 16 [15, 4] [.fat base 8, .int 2] = .trap .bounds := by decide +kernel
example : go (.vecMem .loadMasked) 16 [15, 4, 17] [.fat base 2, .int 0, lanesOn [true, true, false, false]] =
    .cells (full 1 8 ++ cells (List.replicate 8 0)) := by decide +kernel
example : go (.vecMem .loadMasked) 16 [15, 4, 17] [.fat base 2, .int 0, lanesOn [true, false, true, false]] =
    .trap .bounds := by decide +kernel
example : go (.vecMem .gather) 16 [15, 18] [.fat base 4, ints [3, 0, 0, 1]] =
    .cells (full 13 4 ++ full 1 4 ++ full 1 4 ++ full 5 4) := by decide +kernel
example : go (.vecMem .gather) 16 [15, 18] [.fat base 4, ints [3, 0, 4, 1]] = .trap .bounds := by decide +kernel
example : out 3 (act F B mem (fun _ => 0) (.vecMem .scatter) none [some 15, some 18, some 16]
    [.fat base 4, ints [1, 0, 1, 2], ints [0x11, 0x22, 0x33, 0x44]]) =
    .mem (cells (bytes 4 0x22 ++ bytes 4 0x33 ++ bytes 4 0x44) ++ full 13 4 ++ none' 16) := by decide +kernel
example : out 3 (act F B mem (fun _ => 0) (.vecMem .storeMasked) none [some 15, some 4, some 16, some 17]
    [.fat base 4, .int 0, ints [1, 2, 3, 4], lanesOn [false, true, false, false]]) =
    .mem (full 1 4 ++ cells (bytes 4 2) ++ full 9 8 ++ none' 16) := by decide +kernel

example : go (.lane .vecAddWrap) 16 [16, 16] [ints [1, 2, 3, 2 ^ 31 - 1], ints [10, 20, 30, 1]] =
    is [11, 22, 33, -2 ^ 31] := by decide +kernel
example : go (.lane .vecCompress) 16 [16, 17] [ints [1, 2, 3, 4], lanesOn [false, true, false, true]] = is [2, 4, 0, 0] := by
  decide +kernel
example : go .select 16 [17, 16, 16] [lanesOn [true, false, false, true], ints [1, 2, 3, 4], ints [5, 6, 7, 8]] = is [1, 6, 7, 4] := by
  decide +kernel
example : go (.lane .vecDivLanes) 16 [16, 16] [ints [1, 2, 3, 4], ints [1, 2, 0, 1]] = .trap .divByZero := by decide +kernel

def self (target : String) (a : Word) : Out :=
  out 4 (act F { B with target := target } { mem with thread := a } (fun _ => 0xaa) .threadBlock (some 4) [] [])

example : self "x86_64-linux-v2" base = .int 0x0807060504030201 := by decide +kernel
example : self "x86_64-linux-v2" (base + 12) = .int 0xaaaaaaaa100f0e0d := by decide +kernel
example : self "x86_64-linux-v2" 0 = .wrong .dead := by decide +kernel
example : self "aarch64-linux" base = .int 0x1000 := by decide +kernel

end Ir.Examples
