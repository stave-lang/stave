import IrLate.Closed
import IrElide.Planted
set_option autoImplicit false

namespace Ir.Late.Planted

open Elide Elide.Planted

def tab : Tables := { tabFind with types := tySigned }
def modOf (b : Array Block) : Module := { modFind .opt b with tab := tab }
def num (z : Int) (t : Ty := 1) : Opnd := .int z (some t)
def marked : Op → Option Nat | .arith _ => some 5 | _ => none
def make (o : Op) (r : Vid) (a b : Opnd) (t : Ty := 1) : Inst := ⟨some r, o, some t, [a, b], [some t, some t], marked o⟩

def turned (is : List Inst) : List Inst := is.filterMap fun i => match i.op with
  | .checkBounds => none
  | .arith o => match loosen o with
    | some t => some { i with op := .total t, site := none }
    | none => some i
  | _ => some i

def line (is : List Inst) (t : Ty := 1) : Array Block := #[⟨[(0, t), (1, t)], is.toArray, .ret none⟩]
def under (c : Total) (is : List Inst) (t : Ty := 1) : Array Block :=
  #[⟨[(0, t), (1, t)], #[⟨some 2, .total c, some 2, [.val 0, .val 1], [some t, some t], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], is.toArray, .ret none⟩, ⟨[], #[], .ret none⟩]
def asked (A B : Array Block) : String := said (check (modOf A) (modOf B) 0)
def lines (is : List Inst) (t : Ty := 1) : String := asked (line is t) (line (turned is) t)
def unders (c : Total) (is : List Inst) (t : Ty := 1) : String := asked (under c is t) (under c (turned is) t)

#guard unders .lt [checkIn 0 1 7] == "accepted"
#guard unders .le [checkIn 0 1 7] == "no reason 1.0"
#guard unders .lt [checkIn 1 0 7] == "no reason 1.0"

#guard unders .lt [make (.arith .add) 3 (.val 0) (num 1)] == "accepted"
#guard unders .le [make (.arith .add) 3 (.val 0) (num 1)] == "no reason 1.0"
#guard unders .lt [make (.arith .add) 3 (.val 0) (num 2)] == "no reason 1.0"
#guard unders .lt [make (.arith .add) 3 (.val 1) (num 1)] == "no reason 1.0"
#guard lines [make (.arith .add) 3 (.val 0) (.val 1)] == "no reason 0.0"
#guard lines [make (.total .and) 2 (.val 0) (num 15), make (.arith .add) 3 (.val 2) (num (2 ^ 64 - 16))] == "accepted"
#guard lines [make (.total .and) 2 (.val 0) (num 15), make (.arith .add) 3 (.val 2) (num (2 ^ 64 - 15))] == "no reason 0.1"

#guard unders .le [make (.arith .sub) 3 (.val 1) (.val 0)] == "accepted"
#guard unders .le [make (.arith .sub) 3 (.val 0) (.val 1)] == "no reason 1.0"
#guard unders .lt [make (.arith .sub) 3 (.val 1) (num 1)] == "accepted"
#guard unders .lt [make (.arith .sub) 3 (.val 1) (num 2)] == "no reason 1.0"
#guard lines [make (.arith .sub) 3 (.val 0) (num 1)] == "no reason 0.0"

#guard lines [make (.total .and) 2 (.val 1) (num 63), make (.arith .shl) 3 (.val 0) (.val 2)] == "accepted"
#guard lines [make (.total .and) 2 (.val 1) (num 64), make (.arith .shl) 3 (.val 0) (.val 2)] == "no reason 0.1"
#guard lines [make (.arith .shl) 3 (.val 0) (num 63)] == "accepted"
#guard lines [make (.arith .shl) 3 (.val 0) (num 64)] == "no reason 0.0"
#guard lines [make (.arith .shl) 3 (.val 0) (num 31 0) 0] 0 == "accepted"
#guard lines [make (.arith .shl) 3 (.val 0) (num 32 0) 0] 0 == "no reason 0.0"
#guard lines [make (.arith .shl) 3 (.val 0) (.val 1)] == "no reason 0.0"
#guard lines [make (.arith .shl) 3 (.val 0) (num (-1) 6) 6] 6 == "no reason 0.0"

#guard lines [make (.total .and) 2 (.val 0) (num (2 ^ 61 - 1)), make (.arith .mul) 3 (.val 2) (num 8)] == "accepted"
#guard lines [make (.total .and) 2 (.val 0) (num (2 ^ 61)), make (.arith .mul) 3 (.val 2) (num 8)] == "no reason 0.1"
#guard lines [make (.arith .mul) 3 (.val 0) (num 8)] == "no reason 0.0"

#guard lines [make (.total .and) 2 (.val 0) (num 15 6) 6, make (.arith .add) 3 (.val 2) (num 3 6) 6] 6 == "accepted"
#guard lines [make (.total .and) 2 (.val 0) (num (-16) 6) 6, make (.arith .add) 3 (.val 2) (num 16 6) 6] 6 == "no reason 0.1"
#guard lines [make (.arith .sub) 3 (num 0 6) (.val 0) 6] 6 == "no reason 0.0"

#guard asked (line [make (.arith .add) 3 (num 1) (num 2)]) (line [make (.total .addWrap) 3 (num 1) (num 2)]) == "accepted"
#guard asked (line [make (.arith .add) 3 (num 1) (num 2)]) (line [make (.total .subWrap) 3 (num 1) (num 2)]) == "differs 0.0: an instruction that is no check"
#guard asked (line [make (.arith .add) 3 (num 1) (num 2)]) (line [make (.total .addWrap) 3 (num 1) (num 3)]) == "differs 0.0: an instruction that is no check"
#guard asked (line [make (.arith .add) 3 (num 1) (num 2)]) (line [make (.total .addSat) 3 (num 1) (num 2)]) == "differs 0.0: an instruction that is no check"
#guard asked (line [make (.arith .add) 3 (num 1) (num 2)]) (line [make (.total .addWrap) 3 (num 1 0) (num 2 0) 0]) == "differs 0.0: an instruction that is no check"
#guard asked (line [make (.total .addWrap) 3 (num 1) (num 2)]) (line [make (.arith .add) 3 (num 1) (num 2)]) == "differs 0.0: an instruction that is no check"
#guard asked (line [make (.arith .add) 3 (num 1) (num 2)]) (line []) == "differs 0.0: an instruction that is no check"

def looped (step : Int) (o : Op) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [num 0]⟩⟩,
    ⟨[(4, 1)], #[⟨some 5, .total .lt, some 2, [.val 4, .val 1], [some 1, some 1], none⟩], .cbr (.val 5) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], #[make o 6 (.val 4) (num step)], .br ⟨1, [.val 6]⟩⟩, ⟨[], #[], .ret none⟩]
#guard asked (looped 1 (.arith .add)) (looped 1 (.total .addWrap)) == "accepted"
#guard asked (looped 2 (.arith .add)) (looped 2 (.total .addWrap)) == "no reason 2.0"

def bound (left : Bool) (i n : Opnd) : List Inst := if left then [⟨none, .checkBounds, none, [i, n], [some 1, some 1], some 7⟩] else []
def digits (start : Int) (left : Bool) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [num start]⟩⟩,
    ⟨[(4, 1)], ([make (.arith .sub) 5 (.val 4) (num 1)] ++ bound left (.val 5) (num 10)).toArray, .br ⟨1, [.val 5]⟩⟩]
#guard asked (digits 10 true) (digits 10 false) == "accepted"
#guard asked (digits 11 true) (digits 11 false) == "no reason 1.1"

def down (step : Int) (first n : Opnd) (left : Bool) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [first]⟩⟩,
    ⟨[(4, 1)], ([make (.arith .sub) 5 (.val 4) (num step)] ++ bound left (.val 5) n).toArray, .br ⟨1, [.val 5]⟩⟩]
#guard asked (down 1 (.val 0) (.val 0) true) (down 1 (.val 0) (.val 0) false) == "accepted"
#guard asked (down 2 (.val 0) (.val 0) true) (down 2 (.val 0) (.val 0) false) == "accepted"
#guard asked (down 0 (.val 0) (.val 0) true) (down 0 (.val 0) (.val 0) false) == "no reason 1.1"
#guard asked (down 1 (.val 1) (.val 0) true) (down 1 (.val 1) (.val 0) false) == "no reason 1.1"
#guard asked (down 1 (.val 0) (.val 1) true) (down 1 (.val 0) (.val 1) false) == "no reason 1.1"

def later (n : Opnd) (left : Bool) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [.val 0]⟩⟩, ⟨[(4, 1)], #[], .br ⟨3, []⟩⟩, ⟨[], #[], .br ⟨1, [.val 5]⟩⟩,
    ⟨[], ([make (.arith .sub) 5 (.val 4) (num 1)] ++ bound left (.val 5) n).toArray, .br ⟨2, []⟩⟩]
#guard asked (later (.val 0) true) (later (.val 0) false) == "accepted"
#guard asked (later (.val 1) true) (later (.val 1) false) == "no reason 3.1"

def rounds (less : Int) (mask n : Opnd) (o : Total) (left : Bool) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[make (.arith .sub) 2 (.val 1) (num less), make (.total .and) 3 (.val 0) (.val 2)], .br ⟨1, [.val 3]⟩⟩,
    ⟨[(4, 1)], (bound left (.val 4) n ++ [make (.total .addWrap) 5 (.val 4) (num 1), make (.total o) 6 (.val 5) mask]).toArray, .br ⟨1, [.val 6]⟩⟩]
def round (less : Int) (mask n : Opnd) (o : Total := .and) : String := asked (rounds less mask n o true) (rounds less mask n o false)
#guard round 1 (.val 2) (.val 1) == "accepted"
#guard round 0 (.val 2) (.val 1) == "no reason 1.0"
#guard round 1 (.val 1) (.val 1) == "no reason 1.0"
#guard round 1 (.val 2) (.val 0) == "no reason 1.0"
#guard round 1 (.val 2) (.val 1) .or == "no reason 1.0"

def walked (c : Total) (first i n : Opnd) (left : Bool) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[], .br ⟨1, [first]⟩⟩,
    ⟨[(4, 1)], #[⟨some 5, .total c, some 2, [.val 4, .val 1], [some 1, some 1], none⟩], .cbr (.val 5) ⟨2, [.val 4]⟩ ⟨3, []⟩⟩,
    ⟨[(6, 1)], (bound left i n).toArray, .br ⟨4, []⟩⟩, ⟨[], #[], .ret none⟩,
    ⟨[], #[make (.total .addWrap) 7 (.val 6) (num 1)], .br ⟨1, [.val 7]⟩⟩]
def walks (c : Total) (first i n : Opnd) : String := asked (walked c first i n true) (walked c first i n false)
#guard walks .lt (num 0) (.val 6) (.val 1) == "accepted"
#guard walks .lt (.val 0) (.val 6) (.val 1) == "accepted"
#guard walks .le (.val 0) (.val 6) (.val 1) == "no reason 2.0"
#guard walks .gt (.val 0) (.val 6) (.val 1) == "no reason 2.0"
#guard walks .ge (.val 0) (.val 6) (.val 1) == "no reason 2.0"
#guard walks .ne (.val 0) (.val 6) (.val 1) == "no reason 2.0"
#guard walks .lt (.val 0) (.val 1) (.val 6) == "no reason 2.0"
#guard walks .gt (.val 0) (.val 1) (.val 6) == "accepted"
#guard walks .ge (.val 0) (.val 1) (.val 6) == "no reason 2.0"
#guard walks .lt (.val 0) (.val 6) (.val 0) == "no reason 2.0"

def piece (n mask less : Int) (o : Total) (left : Bool) : Array Block :=
  #[⟨[(0, 5), (1, 1)], ([⟨some 9, .sliceMake, some 4, [.val 0, num n], [some 5, some 1], none⟩, lenIn 8 9, make (.total .and) 2 (.val 1) (num mask),
    make (.total .shlWrap) 3 (.val 2) (num 2), make (.total o) 4 (.val 8) (num less)] ++ bound left (.val 3) (.val 4)).toArray, .ret none⟩]
def pieces (n mask less : Int) (o : Total := .subSat) : String := asked (piece n mask less o true) (piece n mask less o false)
#guard pieces 16 3 3 == "accepted"
#guard pieces 16 3 4 == "no reason 0.5"
#guard pieces 15 3 3 == "no reason 0.5"
#guard pieces 16 7 3 == "no reason 0.5"
#guard pieces 3 0 3 == "no reason 0.5"
#guard pieces 10 3 3 .addSat == "accepted"
#guard pieces 9 3 3 .addSat == "no reason 0.5"

def again (left : Bool) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[⟨some 2, .total .lt, some 2, [.val 0, .val 1], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], (bound left (.val 0) (.val 1)).toArray, .br ⟨2, []⟩⟩, ⟨[], #[], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], (bound left (.val 0) (.val 1)).toArray, .ret none⟩, ⟨[], #[], .ret none⟩]
#guard asked (again true) (again false) == "accepted"

def shifted (a : Int) (t : Ty) : List Inst := [make (.arith .shl) 3 (num a t) (.val 0) t, make (.arith .sub) 4 (.val 3) (num 1 t) t]
def kept (a : Int) (t : Ty := 1) : String := asked (line (shifted a t) t) (line [make (.arith .shl) 3 (num a t) (.val 0) t, make (.total .subWrap) 4 (.val 3) (num 1 t) t] t)
#guard kept 1 == "accepted"
#guard kept 0 == "no reason 0.1"
#guard kept 2 == "no reason 0.1"
#guard kept 1 6 == "no reason 0.1"
#guard kept 1 0 == "accepted"

def capped (c : Total) (is : List Inst) : Array Block :=
  #[⟨[(0, 1), (1, 1)], #[⟨some 2, .total c, some 2, [.val 0, num 100], [some 1, some 1], none⟩], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], is.toArray, .ret none⟩, ⟨[], #[], .ret none⟩]
def twice (n : Int) : List Inst := [make (.total .shlWrap) 3 (.val 0) (num 1), ⟨none, .checkBounds, none, [.val 3, num n], [some 1, some 1], some 7⟩,
  make (.arith .add) 4 (.val 3) (num 1)]
def caps (c : Total) (is : List Inst) : String := asked (capped c is) (capped c (turned is))
#guard caps .lt (twice 199) == "accepted"
#guard caps .lt (twice 198) == "no reason 1.1"
#guard caps .le (twice 201) == "accepted"
#guard caps .le (twice 200) == "no reason 1.1"
#guard caps .gt (twice 199) == "no reason 1.1"
#guard caps .ge (twice 199) == "no reason 1.1"
#guard lines (twice 199) == "no reason 0.1"
#guard caps .lt (twice 199 ++ [make (.arith .sub) 5 (.val 4) (num 1)]) == "accepted"
#guard caps .lt (twice 199 ++ [make (.arith .sub) 5 (.val 4) (num 2)]) == "no reason 1.3"

def capIn : Module := modOf (capped .lt (twice 199))
def capOut : Module := modOf (capped .lt (turned (twice 199)))
def capPast : Past := changes capIn capOut 0
def capCert : Option Eases := (search capIn (one capOut 0 capPast) 0 capPast [] false false).toOption.map (·.eases)
def cap (c : Eases → Eases) (p : Past → Past := id) : Bool := match capCert with | some e => easily capIn [] 0 (p capPast) (c e) | none => false
def only (l : Rows) (c : Eases) : Eases := { c with flows := (∅ : Flows).insert 1 l }

#guard capPast.back.map (fun q => (q.1, q.2.1)) == [(1, 1)]
#guard ((one capOut 0 capPast).body? 0).map (·.map (·.insts.size)) == some #[1, 3, 0]
#guard cap id
#guard cap (only [(0, (0, 99))])
#guard !cap (only [(0, (0, 98))])
#guard !cap (only [(0, (1, 99))])
#guard !cap (only [(0, (0, 100))])
#guard !cap (only [])
#guard !cap (only [(0, (0, 99)), (3, (0, 5))])
#guard !cap (only [(0, (0, 99)), (1, (0, 5))])
#guard !cap fun c => { c with flows := c.flows.insert 2 [(0, (0, 99))] }
#guard cap fun c => { c with flows := c.flows.insert 2 [(0, (100, 2 ^ 64 - 1))] }
#guard ((one capOut 0 { capPast with back := capPast.back.map fun q => (q.1, 0, q.2.2) }).body? 0) != capIn.body? 0
#guard ((one capOut 0 { capPast with back := capPast.back.map fun q => (q.1, q.2.1, { q.2.2 with op := .panic .bounds }) }).body? 0).map (·.map (·.insts.size)) ==
  some #[1, 2, 0]

def sumIn : Module := modOf (line [make (.total .and) 2 (.val 0) (num 15), make (.arith .add) 3 (.val 2) (num 3)])
def sumOut : Module := modOf (line [make (.total .and) 2 (.val 0) (num 15), make (.total .addWrap) 3 (.val 2) (num 3)])
def sumOld : Past := changes sumIn sumOut 0
def sumCert : Option Eases := (search sumIn (one sumOut 0 sumOld) 0 sumOld [] false false).toOption.map (·.eases)
def easy (c : Eases → Eases) : Bool := match sumCert with | some e => easily sumIn [] 0 sumOld (c e) | none => false

#guard sumOld.old.size == 1 && sumOld.back.isEmpty
#guard sumCert.isSome && easy id
#guard !easy fun c => { c with list := [] }
#guard !easy fun c => { c with list := c.list.map fun e => { e with pos := 0 } }
#guard !easy fun c => { c with list := c.list.map fun e => { e with blk := 1 } }
#guard easy fun c => { c with hulls := ∅ }
#guard !easy fun c => { c with flows := c.flows.insert 0 [(2, (0, 15))] }
#guard !easy fun c => { c with hulls := c.hulls.insert 2 (0, 14) }
#guard !easy fun c => { c with hulls := c.hulls.insert 0 (0, 14) }
#guard !easy fun c => { c with hulls := c.hulls.insert 3 (0, 17) }
#guard easy fun c => { c with hulls := (c.hulls.erase 3).insert 2 (0, 16) }
#guard !easy fun c => { c with hulls := c.hulls.insert 2 (0, 16) }
#guard !easy fun c => { c with list := c.list.map fun e => { e with span := { xhi := some (Elide.words 15) } } }
#guard !easy fun c => { c with vt := #[] }

#guard (given sumIn sumOut 0).isEmpty && !inner sumIn sumOut 0
#guard ((check (modOf (line [make (.arith .add) 3 (.val 0) (num 0)])) sumOut 0).toBool) == false

def downIn : Module := modOf (down 1 (.val 0) (.val 0) true)
def downOut : Module := modOf (down 1 (.val 0) (.val 0) false)
def downPast : Past := changes downIn downOut 0
def downCert : Option Eases := (search downIn (one downOut 0 downPast) 0 downPast [] false false).toOption.map (·.eases)
def falls (c : Eases → Eases) : Bool := match downCert with | some e => easily downIn [] 0 downPast (c e) | none => false
def claim (t : List Tie) (b : Bid := 1) (c : Eases) : Eases := { c with binds := (∅ : Binds).insert b t }
#guard falls id
#guard !falls fun c => { c with binds := ∅ }
#guard !falls fun c => { c with mind := {} }
#guard falls (claim [⟨(false, 4), (false, 0), 0⟩])
#guard !falls (claim [⟨(false, 4), (false, 0), 1⟩])
#guard !falls (claim [⟨(false, 4), (false, 1), 0⟩, ⟨(false, 1), (false, 0), 0⟩])
#guard !falls (claim [⟨(false, 4), (false, 0), 0⟩, ⟨(false, 0), (false, 4), 0⟩])
#guard !falls (claim [⟨(false, 4), (false, 0), 0⟩] 0)

end Ir.Late.Planted
