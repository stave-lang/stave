import IrLate.Planted
set_option autoImplicit false

namespace Ir.Late.Planted

open Elide Elide.Planted

def goes (is : List Inst) (a : Opnd) (js : List Inst) : Array Block :=
  #[⟨[(0, 1), (1, 1)], is.toArray, .br ⟨1, [a]⟩⟩, ⟨[(4, 1)], js.toArray, .ret none⟩]
def upTo (i : Vid) (n : Int) : Inst := ⟨none, .checkBounds, none, [.val i, num n], [some 1, some 1], some 7⟩
def next : Inst := make (.total .addWrap) 3 (.val 0) (num 1)
def gone (is : List Inst) (a : Opnd) (n : Int) : String := asked (goes is a [upTo 4 n]) (goes is a [])

#guard gone [upTo 0 20, next] (.val 3) 21 == "accepted"
#guard gone [upTo 0 20, next] (.val 3) 20 == "no reason 1.0"
#guard gone [next, upTo 0 20] (.val 3) 21 == "accepted"
#guard gone [next, upTo 0 20] (.val 3) 20 == "no reason 1.0"
#guard gone [upTo 1 20, next] (.val 3) 21 == "no reason 1.0"
#guard gone [next] (.val 3) 21 == "no reason 1.0"

def climb (start : Int) (is : List Inst) (step : Int) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [num start]⟩⟩,
    ⟨[(4, 1)], #[⟨some 5, .total .lt, some 2, [.val 4, num 64], [some 1, some 1], none⟩], .cbr (.val 5) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], (is ++ [make (.total .addWrap) 7 (.val 4) (num step)]).toArray, .br ⟨1, [.val 7]⟩⟩,
    ⟨[], #[], .ret none⟩]
def climbs (start less : Int) (step : Int := 1) : String :=
  let is := [make (.arith .sub) 6 (.val 4) (num less)]
  asked (climb start is step) (climb start (turned is) step)

#guard climbs 16 16 == "accepted"
#guard climbs 16 15 5 == "accepted"
#guard climbs 16 17 == "no reason 2.0"
#guard climbs 15 16 == "no reason 2.0"
#guard climbs 16 16 (2 ^ 64 - 63) == "no reason 2.0"

def halves (c : Total) (a b : Vid) (js : List Inst) : Array Block :=
  #[⟨[(0, 1), (1, 1), (8, 1)], #[⟨some 2, .total c, some 2, [.val 0, .val 1], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .br ⟨3, [.val a]⟩⟩, ⟨[], #[], .br ⟨3, [.val b]⟩⟩,
    ⟨[(4, 1)], #[⟨some 5, .total .lt, some 2, [.val 8, .val 4], [some 1, some 1], none⟩], .cbr (.val 5) ⟨4, []⟩ ⟨5, []⟩⟩,
    ⟨[], js.toArray, .ret none⟩, ⟨[], #[], .ret none⟩]
def shorter (c : Total) (a b n : Vid) : String := asked (halves c a b [checkIn 8 n 7]) (halves c a b [])

#guard shorter .lt 0 1 0 == "accepted"
#guard shorter .lt 0 1 1 == "accepted"
#guard shorter .lt 1 0 0 == "no reason 4.0"
#guard shorter .lt 1 0 1 == "no reason 4.0"
#guard shorter .gt 0 1 0 == "no reason 4.0"
#guard shorter .ne 0 1 0 == "accepted"
#guard shorter .eq 1 0 0 == "accepted"
#guard shorter .ne 1 0 0 == "no reason 4.0"
#guard shorter .eq 0 1 0 == "no reason 4.0"

def shares (less : Int) : String :=
  lines [make (.total .and) 2 (.val 1) (num 63), make (.arith .add) 3 (.val 2) (num 64), make (.arith .div) 4 (.val 3) (num 16), make (.arith .sub) 5 (.val 4) (num less)]

#guard shares 4 == "accepted"
#guard shares 5 == "no reason 0.3"

end Ir.Late.Planted
