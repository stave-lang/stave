import A64Safe
import A64Safe.RoTest
import A64Safe.ConstTest

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Safe

namespace A64Safe.TableTest

def code (test : BitVec 32) (es : List Nat) : List Slot :=
  [.word test, .word 0x54000168#32, .page 2 0, .tabLo 2 2 0 .b false es,
    .word 0x38604842#32, .word 0x10000063#32, .word 0x8b228862#32, .word 0xd61f0040#32, .word 0x11001420#32,
    .word 0xd65f03c0#32, .word 0x1ac00820#32, .word 0xd65f03c0#32, .word 0x2a0103e0#32, .word 0xd65f03c0#32]

def unit (test : BitVec 32) (es : List Nat) : Fn where
  code := code test es
  sig := ⟨[.w, .w], .w, 0, [1, 4, 5, 6, 7, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30], false, [], false⟩
  lo := 0
  size := 0
  heads := [⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1)), (129, .init 1)], .junk, 0, []⟩⟩]
  callees := []

def progs (u : Fn) : List Prog := match u.block 0 with
  | .ok p => [p]
  | .error _ => []

def upTo3 : BitVec 32 := 0x71000c1f#32
def upTo4 : BitVec 32 := 0x7100101f#32

def right : Fn := unit upTo3 [0, 2, 4, 2]

def care : A64Safe.Cfg :=
  ⟨[], [], true, [[.w, .w]], [⟨[(0, 4294967295), (0, 4294967295)], [], 0, [(.x, ⟨0, []⟩)], []⟩], [], 0, [], []⟩

theorem right_checked : right.check (progs right) = true := by kernel_rfl
theorem right_certified : certified right (progs right) care = true := by kernel_rfl

theorem entry_no : (unit upTo3 [0, 2, 0, 2]).check (progs right) = false := by kernel_rfl
theorem short_no : (unit upTo3 [0, 2, 4]).check (progs right) = false := by kernel_rfl
theorem outside_no : (unit upTo3 [0, 2, 40, 2]).check (progs right) = false := by kernel_rfl

def wide : Fn := unit upTo4 [0, 2, 4, 2]
def short : Fn := unit upTo3 [0, 2, 4]

theorem wide_checked : wide.check (progs wide) = true := by kernel_rfl
theorem wide_no : certified wide (progs wide) care = false := by kernel_rfl
theorem short_checked : short.check (progs short) = true := by kernel_rfl
theorem short_lost_no : certified short (progs short) care = false := by kernel_rfl

def words : List (BitVec 32) :=
  [upTo3, 0x54000168#32, 0x90000082#32, 0x91000042#32, 0x38604842#32, 0x10000063#32, 0x8b228862#32, 0xd61f0040#32,
    0x11001420#32, 0xd65f03c0#32, 0x1ac00820#32, 0xd65f03c0#32, 0x2a0103e0#32, 0xd65f03c0#32]

def base : BitVec 64 := 0x10000#64
def table : BitVec 64 := 0x20000#64

def img : Mem := fun a =>
  if (a - base).toNat < 56 then some ((words.getD ((a - base).toNat / 4) 0 >>> (8 * ((a - base).toNat % 4))).setWidth 8)
  else ([0, 2, 4, 2] : List (BitVec 8))[(a - table).toNat]?

theorem right_placed : Placed img base right.code (fun _ => 0) (fun _ => table) := by
  intro i sl h
  match i, h with
  | 0, h | 1, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h | 11, h | 12, h | 13, h => cases h; show wordAt img _ = some _; kernel_rfl
  | 2, h => cases h; exact ⟨0x90000082#32, 16#21, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩
  | 3, h =>
    cases h
    refine ⟨⟨0x91000042#32, 0#12, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩, ?_⟩
    intro i e h
    match i, h with
    | 0, h | 1, h | 2, h | 3, h => cases h; exact ⟨by kernel_rfl, by decide⟩
    | _ + 4, h => cases h
  | _ + 14, h => cases h

theorem wrong_not_placed : ¬ Placed img base (code upTo3 [0, 2, 0, 2]) (fun _ => 0) (fun _ => table) := by
  intro h
  exact absurd ((h 3 _ rfl).2 2 0 rfl).1 (by decide)

def start (k v : BitVec 32) : State :=
  { State.empty with
    gprs := fun r => if r = 0 then k.setWidth 64 else if r = 1 then v.setWidth 64 else if r = 30 then 0x30000#64 else 0#64
    sp := 0x40000#64
    pc := base
    mem := img }

def ends (k v : BitVec 32) (n : Nat) : Option (BitVec 32) := (runN n (start k v)).bind fun t => if t.pc = 0x30000#64 then some ((gpr t 0).setWidth 32) else none

#guard ends 0 100 10 = some 105 && ends 1 100 10 = some 100 && ends 2 100 10 = some 100 && ends 3 100 10 = some 33 && ends 4 100 4 = some 100

#print axioms right_placed
#print axioms wrong_not_placed

end A64Safe.TableTest
