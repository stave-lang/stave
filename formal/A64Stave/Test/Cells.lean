import A64Run.Plan
import A64Stave.Print
import A64Stave.Test.CellsCode

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run.TestCells

open A64 A64Run

def refused (u : Fn) (ps : List Prog) : Bool := !u.check ps

def stop (u : Fn) (h : Nat) : Option Stop :=
  match u.block h with
  | .error e => some e
  | .ok _ => none

def slot (u : Fn) (i : Nat) (w : BitVec 32) : Fn := { u with code := u.code.set i (.word w) }

def lits (f : Nat → Nat) : E → E
  | .lit n => .lit (f n)
  | .bin o a b => .bin o (lits f a) (lits f b)
  | .shi o a k => .shi o (lits f a) k
  | e => e

def edit (f : E → E) : Prog → Prog
  | .bind w (.val e) k => .bind w (.val (f e)) (edit f k)
  | .store w n o v k => .store w n o v (edit f k)
  | .load w o k => .load w o (edit f k)
  | p => p

theorem right : refused c_word.unit c_word.progs = false ∧ refused c_part.unit c_part.progs = false ∧
    refused c_below.unit c_below.progs = false ∧ refused c_unread.unit c_unread.progs = false := by
  decide +kernel

theorem high_half : refused (slot c_word.unit 3 0xb9400fe1#32) c_word.progs = true := by
  decide +kernel

theorem high_half_in_model :
    refused c_word.unit (c_word.progs.map (edit fun e => if e = .var .x 0 then .shi .lsr (.var .x 0) 32 else e)) = true := by
  decide +kernel

theorem half_overwritten : stop (slot c_word.unit 2 0xb9000fe1#32) 0 = some (.badFrame 3) := by
  decide +kernel

theorem low_half_overwritten : refused (slot c_word.unit 2 0xb9000be1#32) c_word.progs = true := by
  decide +kernel

theorem never_written : stop (slot c_word.unit 1 0xd503201f#32) 0 = some (.badFrame 3) := by
  decide +kernel

theorem second_byte : refused (slot c_part.unit 3 0x394027e2#32) c_part.progs = true := by
  decide +kernel

theorem signed_byte : refused (slot c_part.unit 3 0x398023e2#32) c_part.progs = true := by
  decide +kernel

theorem half_for_byte : refused (slot c_part.unit 3 0x794013e2#32) c_part.progs = true := by
  decide +kernel

theorem byte_for_half : refused (slot c_part.unit 4 0x394023e3#32) c_part.progs = true := by
  decide +kernel

theorem other_mask : refused c_part.unit (c_part.progs.map (edit (lits fun n => if n = 0xff then 0x1ff else n))) = true := by
  decide +kernel

theorem part_value : c_part 0x1122334455667788#64 0xaabbccdd#32 = 0x778888#32 + 0xcc00#32 := by
  decide +kernel

theorem below_value : c_below 4#64 7#64 = some 7#64 ∧ c_below 5#64 7#64 = some 0#64 := by
  decide +kernel

def area (lo size : Nat) : Fn := { c_below.unit with lo, size }

theorem address_in_area : stop (area 0 48) 0 = some (.badFrame 2) := by
  decide +kernel

def modelOf (u : Fn) (x y : BitVec 64) : Option (Option (BitVec 64)) :=
  match u.block 0 with
  | .ok p => some (p.run (rw := .x) noCalls (fun _ _ _ => none) 2 (envOf [.x x, .x y]) noMem)
  | .error _ => none

theorem area_starts_late : refused (area 24 24) c_below.progs = true ∧ modelOf (area 24 24) 4 7 = some none := by
  decide +kernel

theorem area_starts_early : modelOf (area 16 32) 4 7 = some (some 7) ∧ modelOf (area 16 32) 5 7 = some (some 0) := by
  decide +kernel

theorem area_ends_early : refused (area 16 16) c_below.progs = true := by
  decide +kernel

def without (u : Fn) (h i : Nat) : Fn :=
  { u with heads := u.heads.modify h fun t => { t with st := { t.st with regs := t.st.regs.modify i fun p => (p.1, .junk), cells := if i < t.st.regs.length then t.st.cells else [] } } }

theorem read_cell_dropped : stop (without c_unread.unit 1 9) 1 = some (.badFrame 3) := by
  decide +kernel

theorem read_register_dropped : (stop (without c_unread.unit 2 4) 2).map Stop.pc = some 10 := by
  decide +kernel

def planned (code : List Slot) (args : List Width) (ret : Width) : Option (List Nat × Nat × Nat) :=
  (Plan.plan code args ret []).toOption.map fun l => (l.u.heads.map (·.params.length), l.u.lo, l.u.size)

#guard planned c_unread.code [.x, .w] .x == some ([2, 3, 2], 0, 0)
#guard planned c_below.code [.x, .x] .x == some ([2], 16, 32)
#guard planned c_word.code [.x, .x] .x == some ([2], 0, 0)

#print axioms c_word.correct
#print axioms c_part.correct
#print axioms c_below.correct
#print axioms c_unread.correct
#print axioms c_step.correct
#print axioms cutCell_ok
#print axioms getCell_ok

end A64Run.TestCells

namespace A64Stave.Test.Cells

open A64 (Width)
open A64Run (E Rhs Prog Fn)
open A64Stave.Print (function headZeros)

def text (u : Fn) (ps : List Prog) : Except String String := function ⟨"f", [], u, ps, []⟩

def has (r : Except String String) (l : String) : Bool :=
  match r with
  | .ok t => (t.splitOn "\n").any fun x => x.trimAscii.toString == l
  | .error _ => false

def why (r : Except String String) : String :=
  match r with
  | .ok _ => ""
  | .error e => e

def four : String := "a computed stack offset is not shown to be a multiple of 4"

def loopAt (start step : Nat) : List Prog :=
  [.jump 1 [(.w, .var .w 0), (.x, .var .x 1), (.x, .lit start)],
    .store .w 16 (.var .x 2) (.var .w 0)
      (.bind .x (.val (.bin .add (.var .x 2) (.lit step)))
        (.ite (.cmp .ne .x (.var .x 3) (.lit 16)) (.jump 1 [(.w, .var .w 0), (.x, .var .x 1), (.x, .var .x 3)])
          (.load .w (.lit 0) (.ret (.var .w 4)))))]

def turns : List Prog :=
  [.jump 1 [(.x, .lit 0), (.x, .lit 8)], .jump 1 [(.x, .var .x 1), (.x, .bin .add (.var .x 0) (.lit 2))]]

def heads : List (List Width) := c_step.unit.heads.map (·.params)

#guard has (text c_step.unit (loopAt 0 4)) "let i0: u64 = (h1v2 >>% 2u64);"
#guard why (text c_step.unit (loopAt 2 4)) == four
#guard why (text c_step.unit (loopAt 0 2)) == four
#guard why (text c_step.unit (loopAt 0 1)) == four
example : headZeros heads c_step.progs = [[0, 0], [0, 0, 2]] := by decide +kernel
example : headZeros heads (loopAt 0 8) = [[0, 0], [0, 0, 3]] := by decide +kernel
example : headZeros heads (loopAt 6 8) = [[0, 0], [0, 0, 1]] := by decide +kernel
example : headZeros [[.x], [.x, .x]] turns = [[0], [1, 1]] := by decide +kernel

end A64Stave.Test.Cells
