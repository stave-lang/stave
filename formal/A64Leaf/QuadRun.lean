import A64Leaf.Quad
import A64Leaf.Held

set_option autoImplicit false

namespace A64Leaf.QuadRun

theorem word_ldr : A64.decodeQuad 0x3dc0013f#32 = some ⟨false, [31#5], 9#5, 0#64, false⟩ := by decide +kernel
theorem word_str : A64.decodeQuad 0x3d8007ff#32 = some ⟨true, [31#5], 31#5, 16#64, false⟩ := by decide +kernel
theorem word_ldp : A64.decodeQuad 0xad427ffe#32 = some ⟨false, [30#5, 31#5], 31#5, 64#64, false⟩ := by decide +kernel
theorem word_stp : A64.decodeQuad 0xad007d5e#32 = some ⟨true, [30#5, 31#5], 10#5, 0#64, false⟩ := by decide +kernel
theorem word_ldur : A64.decodeQuad 0x3cdf83bf#32 = some ⟨false, [31#5], 29#5, 0xfffffffffffffff8#64, false⟩ := by decide +kernel
theorem word_same : A64.decodeQuad 0xad407d3f#32 = none := by decide +kernel
theorem word_d : A64.decodeQuad 0xfd40013f#32 = none := by decide +kernel
theorem word_post : A64.decodeQuad 0x3cc1053f#32 = none := by decide +kernel
theorem word_ldp_post : A64.decodeQuad 0xacc17e1e#32 = some ⟨false, [30#5, 31#5], 16#5, 32#64, true⟩ := by decide +kernel
theorem word_stp_post : A64.decodeQuad 0xac817e3e#32 = some ⟨true, [30#5, 31#5], 17#5, 32#64, true⟩ := by decide +kernel
theorem word_same_post : A64.decodeQuad 0xacc17a1e#32 = none := by decide +kernel
theorem word_pre : A64.decodeQuad 0xadc17e1e#32 = none := by decide +kernel

def bytes (w : BitVec 32) : List UInt8 := [0, 8, 16, 24].map fun k => UInt8.ofNat (w.toNat / 2 ^ k % 256)

def code (ws : List (BitVec 32)) : Code := { base := 0x4238f0#64, bytes := ⟨(ws.flatMap bytes).toArray⟩ }

def copy16 : List (BitVec 32) := [
  0xa9bf7bfd#32, 0x910003fd#32, 0xd10083ff#32, 0xf90003e0#32, 0xf90007e1#32, 0xf94007e9#32, 0x3dc0013f#32, 0x3d8007ff#32,
  0xf94003e9#32, 0x3dc007ff#32, 0x3d80013f#32, 0x910003bf#32, 0xa8c17bfd#32, 0xd65f03c0#32]

def copy32 : List (BitVec 32) := [
  0xa9bf7bfd#32, 0x910003fd#32, 0xd100c3ff#32, 0xf90003e0#32, 0xf90007e1#32, 0xf94007e9#32, 0xad407d3e#32, 0xad00fffe#32,
  0xf94003e9#32, 0xad40fffe#32, 0xad007d3e#32, 0x910003bf#32, 0xa8c17bfd#32, 0xd65f03c0#32]

def loop64 : List (BitVec 32) := [
  0xa9bf7bfd#32, 0x910003fd#32, 0xd100c3ff#32, 0x91000030#32, 0x91000011#32, 0xd280004f#32, 0xacc17e1e#32, 0xac817e3e#32,
  0xf10005ef#32, 0x54ffffa1#32, 0x910003bf#32, 0xa8c17bfd#32, 0xd65f03c0#32]

def loopFrame : List (BitVec 32) := [
  0xa9bf7bfd#32, 0x910003fd#32, 0xd10103ff#32, 0xa9000be1#32, 0xa90113e3#32, 0xa9021be5#32, 0xa90307e7#32, 0x910003f0#32,
  0x91000011#32, 0xd280004f#32, 0xacc17e1e#32, 0xac817e3e#32, 0xf10005ef#32, 0x54ffffa1#32, 0x910003bf#32, 0xa8c17bfd#32, 0xd65f03c0#32]

def reg (i : Nat) : SymExpr := .var (20000 + i)

def arg (i k : Nat) : SymExpr := simpConst (symAddrOffset (reg i) (BitVec.ofNat 64 k))

def outer (locals : Nat) (ws : List (BitVec 32)) : Except Refusal (List (List (SymExpr × SymExpr))) :=
  let fm := FrameMode.leafFrame locals []
  match runA64Paths {} (code ws) TrapEnv.bytesOnly fm 10000 10001 (fun i => .var (20000 + i.val)) [] 0 100
      (Held.start fm { blk := 0, pc := 0x4238fc#64, spDelta := 0, bindings := [] } []) true with
  | .error e => .error e
  | .ok outs => .ok (outs.map fun o => (o.state.writes.filter (·.space == .irMem)).map fun w => (simpConst w.addr, simpConst w.val))

def moved (n : Nat) : List (SymExpr × SymExpr) :=
  ((List.range n).map fun k => (arg 0 (8 * k), SymExpr.load 0 .x false .x (arg 1 (8 * k)))).reverse

def stepped (n : Nat) : List (SymExpr × SymExpr) :=
  ((List.range n).map fun k => (arg 0 (8 * k), SymExpr.load (4 * (k / 4)) .x false .x (arg 1 (8 * k)))).reverse

def filled : List (SymExpr × SymExpr) := (([1, 2, 3, 4, 5, 6, 7, 1].zipIdx).map fun p => (arg 0 (8 * p.2), reg p.1)).reverse

def same (r : Except Refusal (List (List (SymExpr × SymExpr)))) (x : List (SymExpr × SymExpr)) : Bool :=
  match r with
  | .ok [ws] => ws == x
  | _ => false

def good (r : Except Refusal (List (List (SymExpr × SymExpr)))) (n : Nat) : Bool :=
  match r with
  | .ok [ws] => ws == moved n
  | _ => false

def plant (ws : List (BitVec 32)) (i : Nat) (w : BitVec 32) : List (BitVec 32) := ws.set i w

theorem copy16_moves : good (outer 32 copy16) 2 = true := by decide +kernel
theorem copy32_moves : good (outer 48 copy32) 4 = true := by decide +kernel

theorem loop64_moves : same (outer 48 loop64) (stepped 8) = true := by decide +kernel
theorem loop64_not_at_once : good (outer 48 loop64) 8 = false := by decide +kernel
theorem loopFrame_moves : same (outer 64 loopFrame) filled = true := by decide +kernel

theorem loop_short : same (outer 64 (plant loopFrame 9 0xd280002f#32)) filled = false := by decide +kernel
theorem loop_long : same (outer 64 (plant loopFrame 9 0xd280006f#32)) filled = false := by decide +kernel
theorem loop_step : same (outer 64 (plant loopFrame 10 0xacc0fe1e#32)) filled = false := by decide +kernel
theorem loop_still : same (outer 64 (plant loopFrame 11 0xad007e3e#32)) filled = false := by decide +kernel
theorem loop_target : same (outer 64 (plant loopFrame 11 0xac817e1e#32)) filled = false := by decide +kernel
theorem loop_swapped : same (outer 64 (plant loopFrame 11 0xac817a3f#32)) filled = false := by decide +kernel

theorem other_register : good (outer 32 (plant copy16 10 0x3d80013e#32)) 2 = false := by decide +kernel
theorem other_target : good (outer 32 (plant copy16 10 0x3d80053f#32)) 2 = false := by decide +kernel
theorem other_source : good (outer 32 (plant copy16 9 0x3dc003ff#32)) 2 = false := by decide +kernel
theorem unread_source : good (outer 48 (plant copy32 9 0xad417ffe#32)) 4 = false := by decide +kernel
theorem swapped_pair : good (outer 48 (plant copy32 10 0xad00793f#32)) 4 = false := by decide +kernel
theorem half_store : good (outer 48 (plant copy32 10 0x3d80013e#32)) 4 = false := by decide +kernel
theorem over_saved : good (outer 32 (plant copy16 7 0x3d800bff#32)) 2 = false := by decide +kernel

end A64Leaf.QuadRun
