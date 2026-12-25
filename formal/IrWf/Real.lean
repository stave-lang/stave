import IrKit.Real
import IrWf.Sound
set_option autoImplicit false

namespace Ir.Wf

def good (M : Module) : Bool := match check M with | .ok _ => true | .error _ => false

theorem good_ok {M : Module} (h : good M = true) : check M = .ok () := by
  unfold good at h
  split at h
  · rename_i u hu; exact hu
  · cases h

theorem row_clean_good : good (modRow rowClean) = true := by decide +kernel
theorem row_opt_good : good (modRow rowOpt) = true := by decide +kernel

theorem row_clean_fine (W : World) : Fine W (modRow rowClean) := fine (good_ok row_clean_good) W
theorem row_opt_fine (W : World) : Fine W (modRow rowOpt) := fine (good_ok row_opt_good) W

def tyLoop : Types := ⟨#[.int false .size, .bool, .ref true 0, .int true .w64, .int false .w64], #[none, none, none, none, none],
  #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def tabLoop : Tables := ⟨"x86_64-linux", true, tyLoop, [], #[], #[], #[], some 1, none, none⟩

def headLoop (n : Nat) (path : String) (ps : List Ty) (ret : Option Ty) : Head :=
  ⟨⟨[n], false⟩, path, [], ps, ret, [], none, none, false, false, false, false, none, true⟩

def sum : Array Block := #[
  ⟨[(0, 0)], #[
    ⟨some 1, .slot, some 2, [], [], none⟩,
    ⟨none, .store, none, [.val 1, .int 0 (some 0)], [some 2, some 0], none⟩], .br ⟨1, [.int 0 (some 0)]⟩⟩,
  ⟨[(2, 0)], #[⟨some 3, .total .lt, some 1, [.val 2, .val 0], [some 0, some 0], none⟩], .cbr (.val 3) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[
    ⟨none, .checkBounds, none, [.val 2, .val 0], [some 0, some 0], some 0⟩,
    ⟨some 4, .load, some 0, [.val 1], [some 2], none⟩,
    ⟨some 5, .arith .add, some 0, [.val 4, .val 2], [some 0, some 0], some 1⟩,
    ⟨none, .store, none, [.val 1, .val 5], [some 2, some 0], none⟩,
    ⟨some 6, .arith .add, some 0, [.val 2, .int 1 (some 0)], [some 0, some 0], some 2⟩], .br ⟨1, [.val 6]⟩⟩,
  ⟨[], #[⟨some 7, .load, some 0, [.val 1], [some 2], none⟩], .ret (some (.val 7))⟩]

def ten : Array Block := #[⟨[], #[⟨some 0, .call 0, some 0, [.int 10 (some 0)], [some 0], some 3⟩], .ret (some (.val 0))⟩]

def modLoop (a b : Array Block) : Module :=
  ⟨tabLoop, .checked, #[some ⟨headLoop 0 "sum" [0] (some 0), [], some a⟩, some ⟨headLoop 1 "ten" [] (some 0), [], some b⟩]⟩

theorem loop_good : good (modLoop sum ten) = true := by decide +kernel
theorem loop_fine (W : World) : Fine W (modLoop sum ten) := fine (good_ok loop_good) W

def said (M : Module) : String :=
  match check M with
  | .ok _ => "well formed"
  | .error (.differs b p m) => s!"b{b}.{p}: {m}"
  | .error _ => "other"

def at_ (b p : Nat) (g : Inst → Inst) : Array Block := sum.modify b fun k => { k with insts := k.insts.modify p g }
def ends (b : Nat) (t : Term) : Array Block := sum.modify b fun k => { k with term := t }
def with_ (a : Array Block) : String := said (modLoop a ten)

#guard with_ sum == "well formed"
#guard with_ (at_ 2 2 fun i => { i with args := [.val 5, .val 2] }) == "b2.2: sum: a name that is read before it has a value"
#guard with_ (at_ 2 2 fun i => { i with args := [.val 6, .val 2] }) == "b2.2: sum: a name that is read before it has a value"
#guard with_ (ends 3 (.ret (some (.val 5)))) == "b3.1: sum: a name that is read before it has a value"
#guard with_ (ends 3 (.ret (some (.val 9)))) == "b3.1: sum: a name that is read before it has a value"
#guard with_ (ends 3 (.ret (some (.val 3)))) == "b3.1: sum: a result of another type"
#guard with_ (ends 3 (.ret none)) == "b3.1: sum: a result of another type"
#guard with_ (ends 2 (.br ⟨0, [.val 6]⟩)) == "b2.5: sum: a jump that does not fit the block"
#guard with_ (ends 2 (.br ⟨1, []⟩)) == "b2.5: sum: a jump that does not fit the block"
#guard with_ (ends 2 (.br ⟨1, [.val 3]⟩)) == "b2.5: sum: a jump that does not fit the block"
#guard with_ (ends 2 (.br ⟨4, [.val 6]⟩)) == "b0.0: sum: a jump to a block that is not there, or no tree of dominators"
#guard with_ (ends 1 (.cbr (.val 2) ⟨2, []⟩ ⟨3, []⟩)) == "b1.1: sum: a branch on something other than a bool"
#guard with_ (ends 1 (.switch (.val 2) [(1, ⟨2, []⟩), (1, ⟨3, []⟩)] ⟨3, []⟩)) == "b1.1: sum: a switch value that stands twice"
#guard with_ (at_ 2 2 fun i => { i with args := [.val 4, .val 3] }) == "b2.2: sum: an operand of another type"
#guard with_ (at_ 2 2 fun i => { i with args := [.val 4, .val 3], tys := [some 0, some 1] }) == "b2.2: sum: numbers of one type"
#guard with_ (at_ 2 2 fun i => { i with args := [.val 4], tys := [some 0] }) == "b2.2: sum: a missing or additional operand"
#guard with_ (at_ 2 2 fun i => { i with args := [.val 4] }) == "b2.2: sum: an operand of another type"
#guard with_ (at_ 2 2 fun i => { i with res := some 4 }) == "b2.0: sum: a name that is defined twice, or without a type"
#guard with_ (at_ 2 2 fun i => { i with res := some 0 }) == "b0.0: sum: a name that is defined twice, or without a type"
#guard with_ (at_ 2 2 fun i => { i with ty := none }) == "b2.0: sum: a name that is defined twice, or without a type"
#guard with_ (at_ 2 0 fun i => { i with args := [.int 1 (some 3), .int 2 (some 3)], tys := [some 3, some 3] }) ==
  "b2.0: sum: an operation on a type or field that does not take it"
#guard with_ (at_ 2 1 fun i => { i with op := .slot, args := [], tys := [], ty := some 2 }) == "b2.1: sum: a slot after another instruction"
#guard with_ (at_ 2 1 fun i => { i with op := .get }) == "b2.1: sum: a missing or additional operand"
#guard with_ (at_ 2 1 fun i => { i with op := .sliceLen }) == "b2.1: sum: a length"
#guard said (modLoop sum (ten.modify 0 fun k => { k with insts := k.insts.modify 0 fun i => { i with args := [], tys := [] } })) ==
  "b0.0: ten: a call that does not fit the function"
#guard said (modLoop sum (ten.modify 0 fun k => { k with insts := k.insts.modify 0 fun i =>
  { i with args := [.int 1 (some 3)], tys := [some 3] } })) == "b0.0: ten: a call that does not fit the function"

def pair (l : Lay) : Types := ⟨#[.int false .w64, .tuple [0, 0]], #[none, none], #[⟨8, 8, []⟩, l]⟩
def odd (l : Lay) : Option String := (typesBad (pair l) (ranks (pair l))).map (·.2)

#guard odd ⟨16, 8, [[0, 8]]⟩ == none
#guard odd ⟨16, 8, [[8, 0]]⟩ == none
#guard odd ⟨16, 8, [[0, 4]]⟩ == some "a layout whose size, alignment or fields can not be"
#guard odd ⟨16, 8, [[0, 0]]⟩ == some "a layout whose size, alignment or fields can not be"
#guard odd ⟨16, 8, [[0, 16]]⟩ == some "a layout whose size, alignment or fields can not be"
#guard odd ⟨12, 8, [[0, 8]]⟩ == some "a layout whose size, alignment or fields can not be"
#guard odd ⟨18, 6, [[0, 8]]⟩ == some "a layout whose size, alignment or fields can not be"
#guard odd ⟨16, 8, [[0]]⟩ == some "a layout that does not fit the type"

def tyFlt : Types := ⟨#[.float .f64, .bool, .int false .w64], #[none, none, none], #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩]⟩

def modFlt (i : Inst) : Module :=
  ⟨{ tabLoop with types := tyFlt, main := none }, .checked,
    #[some ⟨headLoop 0 "flt" [0, 2, 1] none, [], some #[⟨[(0, 0), (1, 2), (2, 1)], #[i], .ret none⟩]⟩]⟩

#guard said (modFlt ⟨some 3, .arith .add, some 0, [.val 0, .val 0], [some 0, some 0], none⟩) == "well formed"
#guard said (modFlt ⟨some 3, .arith .add, some 0, [.val 0, .val 1], [some 0, some 2], none⟩) ==
  "b0.0: flt: an operand that the operation does not take"
#guard said (modFlt ⟨some 3, .total .lt, some 1, [.val 0, .val 1], [some 0, some 2], none⟩) ==
  "b0.0: flt: an operand that the operation does not take"
#guard said (modFlt ⟨some 3, .total .lt, some 2, [.val 0, .val 0], [some 0, some 0], none⟩) ==
  "b0.0: flt: an operand that the operation does not take"
#guard said (modFlt ⟨some 3, .select, some 0, [.val 2, .val 0, .val 0], [some 1, some 0, some 0], none⟩) == "well formed"
#guard said (modFlt ⟨some 3, .select, some 0, [.val 1, .val 0, .val 0], [some 2, some 0, some 0], none⟩) ==
  "b0.0: flt: an operand that the operation does not take"
#guard said (modFlt ⟨some 3, .sys .xgetbv, some 2, [.val 1], [some 2], none⟩) ==
  "b0.0: flt: an operand that the operation does not take"

def itself : Types := ⟨#[.adt 0 []], #[some (.struct [0])], #[⟨8, 8, [[0]]⟩]⟩
#guard solid (ranks itself) 0 == false
#guard ((ranks itself).size, (typesBad itself (ranks itself)).isNone) == (1, true)

end Ir.Wf
