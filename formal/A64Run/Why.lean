import A64Run.Slots

set_option autoImplicit false

namespace A64Run

open A64

def place (pc : Nat) : String := s!"at +{4 * pc}"

def hexW (w : BitVec 32) : String := "0x" ++ String.ofList (Nat.toDigits 16 w.toNat)

def kindOf (w : BitVec 32) : String :=
  let top := w.extractLsb' 25 4
  if top = 0b0111#4 ∨ top = 0b1111#4 then
    if w &&& 0x5f200000#32 = 0x1e200000#32 ∨ w &&& 0x5f000000#32 = 0x1f000000#32 then "a float instruction" else "a vector instruction"
  else if w.getLsbD 27 ∧ ¬ w.getLsbD 25 ∧ w.getLsbD 26 then "a load or store of a float or vector register"
  else "not in the ARM model"

def readsReg (i : Instr) : String :=
  match i with
  | .ldr .. | .ldrs .. | .str .. | .ldp .. | .stp .. => "it goes through an address that is not a known place in the function's own stack frame"
  | _ => "it reads a register or flags without a known value here (never set, only the low 32 bits known, a stack address, or changed by a call)"

def allKnown : St :=
  { n := 1, regs := (List.range 31).map fun r => (r, .full (.var .x 0)), fl := .sub .x (.lit 0) (.lit 0), sp := 0, cells := [] }

def hasRule (i : Instr) : Bool := (valX allKnown i).isSome

def noValue (pc : Nat) (i : Instr) : String := s!"no known value for {(repr i).pretty 1000} {place pc}: {readsReg i}"

def regName (r : Nat) : String := if r < 64 then s!"x{r}" else s!"the low half of v{r - 64}"

def Stop.text : Stop → String
  | .unmodeled pc w => s!"word {hexW w} {place pc} is {kindOf w}"
  | .unsupported pc (.adrp ..) => s!"the address of data outside the function (adrp) {place pc}"
  | .unsupported pc i => if hasRule i then noValue pc i else s!"no rule for {(repr i).pretty 1000} {place pc}"
  | .unknownValue pc i => noValue pc i
  | .badFlags pc => s!"unknown flags {place pc}"
  | .badFrame pc => s!"stack access {place pc}: outside the known frame, not aligned, or a cell that was never written or holds no known value"
  | .badReturn pc r =>
    if r = 0 then s!"return {place pc}: x0 or d0 holds no known value of the result type"
    else if r = 30 then s!"return {place pc}: the return address is not restored"
    else s!"return {place pc}: {regName r} is not restored"
  | .badTarget pc to => s!"the jump {place pc} leaves the function, to {if to < 0 then "" else "+"}{to}: a tail call, or a part that the compiler put elsewhere"
  | .dmem pc w => s!"word {hexW w} {place pc} loads or stores a d register through an address that is not a known place in the function's own stack frame"
  | .float pc w =>
    if (decodeFp w).isSome then s!"float word {hexW w} {place pc}: no rule for this form or precision, or it reads a register or flags without a known value here"
    else s!"word {hexW w} {place pc} is {kindOf w}"
  | .vector pc w => s!"word {hexW w} {place pc} works on a vector register: only constants are lifted, and stores of them into the function's own stack frame"
  | .badHead pc h => s!"the values at the jump {place pc} do not fit block {h}"
  | .stuck pc => s!"the word {place pc} has no rule in front of a block: it goes to the function's own stack frame, or needs a value that is not known here"
  | .badCall pc => s!"call {place pc}: an argument without a known value, or a callee that does not fit the frame"
  | .badData pc => s!"load of a constant {place pc}: its address does not come from one adrp of the same constant on every way to this place"
  | .badRo pc => s!"read-only data access {place pc}: out of bounds, unsupported form, or bad pointer"
  | .outside pc => s!"the code runs past its end {place pc}"
  | .fuel => "too many blocks"

def Stop.pc : Stop → Nat
  | .unmodeled pc _ | .unsupported pc _ | .unknownValue pc _ | .badFlags pc | .badFrame pc | .badReturn pc _ | .badTarget pc _
  | .vector pc _ | .dmem pc _ | .float pc _ | .badHead pc _ | .stuck pc | .badCall pc | .badData pc | .badRo pc | .outside pc => pc
  | .fuel => 0

def oddText (t : String) : String :=
  match t.splitOn ":" with
  | ["!tail", n] => s!"a jump to {n}: a tail call, or a part that the compiler put elsewhere"
  | ["!data", n] => s!"the address of {n}: data outside the function"
  | ["!table", n] => s!"the address of {n} is computed (add): a table, a string or an array; only single constants of 8 or 16 bytes that go into a d or q register are read"
  | ["!wide", n] => s!"{n} is not one constant of 8 or 16 bytes that lies on a multiple of its size inside its section and is loaded into a d or q register: no other data outside the function is read"
  | ["!write", n] => s!"{n} is in a writable section: its bytes can change"
  | ["!moved", n] => s!"the bytes of {n} hold an address that the linker fills in"
  | ["!other", n] => s!"{n} is defined in another file, or can be replaced by one"
  | ["!both", _] => "one address would stand for a constant of the image and for lent memory"
  | ["!call"] => "a call to a place without a function symbol"
  | _ => s!"relocation {(t.drop 1).toString}"

def oddsText (l : List String) : String :=
  "; ".intercalate ((l.filter (·.startsWith "!")).eraseDups.map oddText)

end A64Run
