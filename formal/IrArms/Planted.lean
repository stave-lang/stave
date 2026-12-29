import IrArms.Real
import IrKit.Spoil
set_option autoImplicit false

namespace Ir.Arms.Planted

open Real

def takes (A B : Module) : Bool := (check A B 0).toOption.isSome

def swapAt (p : Nat) (bs : Array Block) : Array Block := Spoil.setI bs 0 p fun i =>
  match i.args with | [c, a, b] => { i with args := [c, b, a] } | [a, b] => { i with args := [b, a] } | _ => i

def opAt (p : Nat) (o : Op) (bs : Array Block) : Array Block := Spoil.setI bs 0 p fun i => { i with op := o }

def cut (p : Nat) (bs : Array Block) : Array Block := bs.modify 0 fun b => { b with insts := b.insts.eraseIdx! p }

#guard takes (modUp inline) (modUp clean)
#guard !takes (modUp inline) (modUp (swapAt 1 clean))
#guard !takes (modUp inline) (modUp (opAt 2 (.total .subWrap) clean))
#guard !takes (modUp inline) (modUp (opAt 6 (.total .mulWrap) clean))
#guard !verify kit (modUp inline) (modUp (swapAt 1 clean)) 0 cert

def through : List (String × String) :=
  ((Spoil.muts tyUp clean).filter fun m => takes (modUp inline) (modUp m.bs)).map fun m => (m.kind, m.place)

#guard (Spoil.muts tyUp clean).length == 66
#guard through == [("site", "0.5"), ("swap next", "0.4"), ("site", "0.2")]

def headOf (ps : List Ty) (r : Option Ty) : Head := ⟨⟨[0], false⟩, "f", [], ps, r, [], none, none, false, false, false, false, none, true⟩

def modOf (T : Types) (ps : List Ty) (r : Option Ty) (b : Array Block) : Module :=
  ⟨{ tabUp with types := T }, .checked, #[some ⟨headOf ps r, [], some b⟩]⟩

def five : List (Vid × Ty) := [(0, 1), (1, 0), (2, 0), (3, 0), (4, 0)]
def modArms (b : Array Block) : Module := modOf tyUp [1, 0, 0, 0, 0] (some 0) b

def armThen : Array Block := #[
  ⟨five, #[], .cbr (.val 0) ⟨1, []⟩ ⟨2, [.val 1, .val 2]⟩⟩,
  ⟨[], #[arith 5 (.arith .add) (.val 2) (.val 4) (some 1), arith 6 (.arith .add) (.val 1) (.val 3) (some 2)], .br ⟨2, [.val 6, .val 5]⟩⟩,
  ⟨[(7, 0), (8, 0)], #[arith 9 (.total .subWrap) (.val 7) (.val 8)], .ret (some (.val 9))⟩]

def armElse : Array Block := #[
  ⟨five, #[], .cbr (.val 0) ⟨2, [.val 1, .val 2]⟩ ⟨1, []⟩⟩,
  ⟨[], #[arith 5 (.arith .mul) (.val 2) (.val 4) (some 1), arith 6 (.arith .sub) (.val 1) (.val 3) (some 2)], .br ⟨2, [.val 6, .val 5]⟩⟩,
  ⟨[(7, 0), (8, 0)], #[arith 9 (.total .xor) (.val 7) (.val 8)], .ret (some (.val 9))⟩]

def straight (is : Array Inst) (r : Vid) : Array Block := #[⟨five, is, .ret (some (.val r))⟩]

def thenRight : Array Block := straight #[choose 5 0 (.val 4) (lit 0), arith 6 (.arith .add) (.val 2) (.val 5) (some 1),
  choose 7 0 (.val 3) (lit 0), arith 8 (.arith .add) (.val 1) (.val 7) (some 2), arith 9 (.total .subWrap) (.val 8) (.val 6)] 9

def thenWrong : Array Block := straight #[choose 7 0 (.val 3) (lit 0), arith 8 (.arith .add) (.val 1) (.val 7) (some 2),
  choose 5 0 (.val 4) (lit 0), arith 6 (.arith .add) (.val 2) (.val 5) (some 1), arith 9 (.total .subWrap) (.val 8) (.val 6)] 9

def elseRight : Array Block := straight #[choose 5 0 (lit 1) (.val 4), arith 6 (.arith .mul) (.val 2) (.val 5) (some 1),
  choose 7 0 (lit 0) (.val 3), arith 8 (.arith .sub) (.val 1) (.val 7) (some 2), arith 9 (.total .xor) (.val 8) (.val 6)] 9

def elseWrong : Array Block := straight #[choose 7 0 (lit 0) (.val 3), arith 8 (.arith .sub) (.val 1) (.val 7) (some 2),
  choose 5 0 (lit 1) (.val 4), arith 6 (.arith .mul) (.val 2) (.val 5) (some 1), arith 9 (.total .xor) (.val 8) (.val 6)] 9

#guard takes (modArms armThen) (modArms thenRight)
#guard takes (modArms armElse) (modArms elseRight)
#guard !takes (modArms armThen) (modArms thenWrong)
#guard !takes (modArms armElse) (modArms elseWrong)

def tyByte : Types := ⟨#[.int false .w8, .int true .w8, .int false .w32, .array 0 4, .int false .size], #[none, none, none, none, none],
  #[⟨1, 1, []⟩, ⟨1, 1, []⟩, ⟨4, 4, []⟩, ⟨4, 1, []⟩, ⟨8, 8, []⟩]⟩

def folded (o : Op) (t : Ty) (a b : Int) : Array Block :=
  #[⟨[], #[⟨some 0, o, some t, [.int a (some t), .int b (some t)], [some t, some t], some 1⟩], .ret (some (.val 0))⟩]

def constant (t : Ty) (n : Int) : Array Block := #[⟨[], #[], .ret (some (.int n (some t)))⟩]

def folds (o : Op) (t : Ty) (a b n : Int) : Bool :=
  takes (modOf tyByte [] (some t) (folded o t a b)) (modOf tyByte [] (some t) (constant t n))

#guard folds (.total .addWrap) 0 200 100 44
#guard !folds (.total .addWrap) 0 200 100 43
#guard folds (.total .addWrap) 2 200 100 300
#guard !folds (.total .addWrap) 2 200 100 44
#guard folds (.total .subWrap) 0 0 1 255
#guard !folds (.total .subWrap) 0 0 1 (-1)
#guard folds (.total .subWrap) 1 0 1 (-1)
#guard !folds (.total .subWrap) 2 0 1 255
#guard folds (.arith .add) 0 100 100 200
#guard !folds (.arith .add) 0 200 100 44
#guard !folds (.arith .div) 0 1 0 0

def units (o : Op) (t : Ty) (k : Int) (reads : Opnd) (swap : Bool := false) : Bool :=
  let as := if swap then [.int k (some t), .val 0] else [.val 0, .int k (some t)]
  takes (modOf tyByte [t] (some t) #[⟨[(0, t)], #[⟨some 1, o, some t, as, [some t, some t], some 1⟩], .ret (some (.val 1))⟩])
    (modOf tyByte [t] (some t) #[⟨[(0, t)], #[], .ret (some reads)⟩])

#guard units (.total .rotl) 0 0 (.val 0)
#guard units (.total .rotr) 1 0 (.val 0)
#guard !units (.total .rotl) 0 8 (.val 0)
#guard !units (.total .rotl) 0 1 (.val 0)
#guard !units (.total .rotr) 0 0 (.val 0) true
#guard units (.total .or) 0 255 (.int 255 (some 0))
#guard units (.total .or) 0 255 (.int 255 (some 0)) true
#guard units (.total .or) 1 (-1) (.int (-1) (some 1))
#guard !units (.total .or) 1 (-1) (.val 0)
#guard !units (.total .or) 0 127 (.int 127 (some 0))
#guard !units (.total .or) 2 255 (.int 255 (some 2))
#guard !units (.total .xor) 0 255 (.int 255 (some 0))

def unused (is : Array Inst) : Array Block := #[⟨[(0, 3), (1, 0)], is, .ret (some (.val 1))⟩]
def drops (is : Array Inst) : Bool := takes (modOf tyByte [3, 0] (some 0) (unused is)) (modOf tyByte [3, 0] (some 0) (unused #[]))
def itemAt (i : Opnd) : Inst := ⟨some 2, .get, some 0, [.val 0, i], [some 3, some 4], some 1⟩
def byte (o : Op) : Inst := ⟨some 2, o, some 0, [.val 1, .int 1 (some 0)], [some 0, some 0], some 1⟩

#guard drops #[byte (.total .addWrap)]
#guard !drops #[byte (.arith .add)]
#guard drops #[itemAt (.int 3 (some 4))]
#guard !drops #[itemAt (.int 4 (some 4))]
#guard !drops #[itemAt (.int (-1) (some 4))]
#guard !drops #[⟨none, .checkBounds, none, [.int 4 (some 4), .int 4 (some 4)], [some 4, some 4], some 1⟩]

def tyCall : Types := ⟨#[.int false .w64, .fn [0] 0 [], .adt 0 [], .slice 0 none, .ref false 3, .int false .size, .ref false 0],
  #[none, none, some (.struct [1, 1]), none, none, none, none],
  #[⟨8, 8, []⟩, ⟨16, 8, []⟩, ⟨32, 8, [[0, 16]]⟩, ⟨0, 8, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def modCall (ps : List Ty) (is : List Inst) (r : Opnd) : Module :=
  let one := fun n => some ⟨{ headOf [0] (some 0) with name := ⟨[n], false⟩ }, [], some #[⟨[(0, 0)], #[], .ret (some (.val 0))⟩]⟩
  ⟨{ tabUp with types := tyCall }, .checked,
    #[some ⟨headOf ps (some 0), [], some #[⟨ps.zipIdx.map fun p => (p.2, p.1), is.toArray, .ret (some r)⟩]⟩, one 1, one 2]⟩

def picked (n : Int) : Module := modCall [0] [⟨some 1, .make, some 2, [.fn 1, .fn 2], [none, none], none⟩,
  ⟨some 2, .get, some 1, [.val 1, .int n (some 5)], [some 2, some 5], none⟩, ⟨some 3, .callInd, some 0, [.val 2, .val 0], [some 1, some 0], some 1⟩] (.val 3)
def named_ (f : FnId) (site : Nat) : Module := modCall [0] [⟨some 1, .callInd, some 0, [.fn f, .val 0], [none, some 0], some site⟩] (.val 1)

#guard takes (picked 0) (named_ 1 1)
#guard takes (picked 1) (named_ 2 1)
#guard !takes (picked 0) (named_ 2 1)
#guard !takes (picked 1) (named_ 1 1)
#guard !takes (picked 0) (named_ 1 2)

def hinted (is : List Inst) (a : Opnd) (t : Ty) (near : Nat) : Module := modCall [4, 0] (is ++ [⟨none, .prefetch near, none, [a], [some t], none⟩]) (.val 1)
def spotOf (r : Vid) (a : Vid) (t : Ty) (i : Int) : Inst := ⟨some r, .addrElem, some 6, [.val a, .int i (some 5)], [some t, some 5], none⟩

#guard takes (hinted [spotOf 2 0 4 0] (.val 2) 6 3) (hinted [⟨some 2, .slicePtr, some 6, [.val 0], [some 4], none⟩] (.val 2) 6 3)
#guard takes (hinted [⟨some 2, .cast .exact, some 4, [.val 0], [some 4], none⟩] (.val 2) 4 3) (hinted [] (.val 0) 4 3)
#guard !takes (hinted [spotOf 2 0 4 0] (.val 2) 6 3) (hinted [spotOf 2 0 4 1] (.val 2) 6 3)
#guard !takes (hinted [spotOf 2 0 4 0] (.val 2) 6 3) (hinted [spotOf 2 0 4 0] (.val 2) 6 2)
#guard !takes (hinted [spotOf 2 0 4 0] (.val 2) 6 3) (hinted [] (.val 1) 0 3)

def entered (needs : List Nat) (alt : Bool) (body : Array Block) (caller : List Inst) (r : Opnd) : Module :=
  ⟨{ tabUp with types := tyCall }, .checked, #[some ⟨headOf [0] (some 0), [], some #[⟨[(0, 0)], caller.toArray, .ret (some r)⟩]⟩,
    some ⟨{ headOf [0] (some 0) with name := ⟨[1], false⟩, needs := needs, altstack := alt }, [], some body⟩]⟩
def adds7 : Array Block := #[⟨[(0, 0)], #[arith 1 (.total .addWrap) (.val 0) (lit 7)], .br ⟨1, [.val 1]⟩⟩, ⟨[(2, 0)], #[], .ret (some (.val 2))⟩]
def callOne (r : Vid) : Inst := ⟨some r, .call 1, some 0, [.val 0], [some 0], none⟩
def inPlace (k : Int) (needs : List Nat := []) (alt : Bool := false) : Bool :=
  takes (entered needs alt adds7 [callOne 1, arith 2 (.total .xor) (.val 1) (.val 0)] (.val 2))
    (entered needs alt adds7 [arith 1 (.total .addWrap) (.val 0) (lit k), arith 2 (.total .xor) (.val 1) (.val 0)] (.val 2))

#guard inPlace 7
#guard !inPlace 8
#guard !inPlace 7 [22]
#guard !inPlace 7 [] true

def spins (b : Bid) : Array Block := #[⟨[(0, 3), (1, 0)], #[], .br ⟨b, []⟩⟩, ⟨[], #[], .br ⟨1, []⟩⟩, ⟨[], #[], .ret (some (.val 1))⟩]
def modSpins (b : Bid) : Module := modOf tyByte [3, 0] (some 0) (spins b)

#guard takes (modSpins 1) (modSpins 1)
#guard !takes (modSpins 1) (modSpins 2)
#guard !takes (modSpins 2) (modSpins 1)

def tyFloat : Types := ⟨#[.float .f32], #[none], #[⟨4, 4, []⟩]⟩

def modFloat (is : List Inst) (r : Opnd) : Module := modOf tyFloat [0] (some 0) #[⟨[(0, 0)], is.toArray, .ret (some r)⟩]

def namedBy (chk : Check) (A B : Module) : String :=
  match chk A B 0 with
  | .ok _ => "accepted"
  | .error (.unsupported m) => "unsupported: " ++ ((m.splitOn ";").headD "")
  | .error (.search _ _) => "search"
  | .error _ => "other"

def named : Module → Module → String := namedBy check
def softly : Module → Module → String := namedBy wideCheck

def plus (r : Vid) (a b : Opnd) : Inst := ⟨some r, .arith .add, some 0, [a, b], [some 0, some 0], none⟩
def one : Opnd := .float .f32 0x3f800000
def two_ : Opnd := .float .f32 0x40000000

#guard named (modFloat [plus 1 (.val 0) one] (.val 1)) (modFloat [plus 1 (.val 0) one] (.val 1)) == "accepted"
#guard named (modFloat [plus 1 one one, plus 2 (.val 0) (.val 1)] (.val 2)) (modFloat [plus 1 (.val 0) two_] (.val 1)) ==
  "unsupported: the output has fewer float operations"
#guard named (modFloat [plus 1 one one, plus 2 (.val 1) (.val 1)] (.val 2)) (modFloat [] two_) ==
  "unsupported: the output has fewer float operations"
def carried (a : Opnd) (r : Inst) : Module := modOf tyFloat [0] (some 0) #[⟨[(0, 0)], #[], .br ⟨1, [a]⟩⟩, ⟨[(1, 0)], #[r], .ret (some (.val 2))⟩]
#guard named (carried one (plus 2 (.val 1) one)) (modFloat [] two_) == "unsupported: the output has fewer float operations"
#guard named (carried (.val 0) (plus 2 (.val 1) one)) (modFloat [] two_) == "search"
#guard named (modFloat [plus 1 (.val 0) one] (.val 1)) (modFloat [] (.val 0)) == "search"
#guard named (modFloat [plus 1 one one, plus 2 (.val 0) (.val 1)] (.val 2)) (modFloat [] (.val 0)) == "search"
#guard named (modFloat [plus 1 one one, plus 2 one one, plus 3 (.val 0) one] (.val 3)) (modFloat [plus 1 one one] (.val 0)) == "search"

def tyNum : Types := ⟨#[.float .f32, .float .f64, .bool, .int true .w32, .int true .w64, .float .f16], #[none, none, none, none, none, none],
  #[⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨2, 2, []⟩]⟩

#guard softly (modFloat [plus 1 one one, plus 2 (.val 0) (.val 1)] (.val 2)) (modFloat [plus 1 (.val 0) two_] (.val 1)) == "accepted"
#guard softly (modFloat [plus 1 one one, plus 2 (.val 0) (.val 1)] (.val 2)) (modFloat [plus 1 (.val 0) one] (.val 1)) == "search"
#guard softly (modFloat [plus 1 one one, plus 2 (.val 0) (.val 1)] (.val 2)) (modFloat [plus 1 two_ (.val 0)] (.val 1)) == "search"
#guard softly (modFloat [plus 1 one one, plus 2 (.val 1) (.val 1)] (.val 2)) (modFloat [] two_) == "search"
#guard softly (carried one (plus 2 (.val 1) one)) (modFloat [] two_) == "accepted"
#guard softly (carried one (plus 2 (.val 1) one)) (modFloat [] one) == "search"

def widely (A B : Module) : Bool := (wideCheck A B 0).toOption.isSome
def both (A B : Module) : Bool := widely A B && !takes A B

def isF : Opnd → Option Ty
  | .float .f32 _ => some 0
  | .float .f64 _ => some 1
  | .float .f16 _ => some 5
  | .int _ t => t
  | _ => none

def alone_ (o : Op) (t : Ty) (as : List Opnd) : Module :=
  modOf tyNum [] (some t) #[⟨[], #[⟨some 0, o, some t, as, as.map isF, none⟩], .ret (some (.val 0))⟩]
def gives (t : Ty) (c : Opnd) : Module := modOf tyNum [] (some t) #[⟨[], #[], .ret (some c)⟩]

def f32 (n : Nat) : Opnd := .float .f32 n
def f64 (n : Nat) : Opnd := .float .f64 n
def yes (b : Bool) : Opnd := .int (if b then 1 else 0) (some 2)

#guard both (alone_ (.arith .add) 1 [f64 0x3fb999999999999a, f64 0x3fc999999999999a]) (gives 1 (f64 0x3fd3333333333334))
#guard !widely (alone_ (.arith .add) 1 [f64 0x3fb999999999999a, f64 0x3fc999999999999a]) (gives 1 (f64 0x3fd3333333333333))
#guard !widely (alone_ (.arith .add) 1 [f64 0x3fb999999999999a, f64 0x3fc999999999999a]) (gives 1 (f64 0x3fd3333333333335))
#guard both (alone_ (.arith .div) 0 [f32 0x3f800000, f32 0]) (gives 0 (f32 0x7f800000))
#guard !widely (alone_ (.arith .div) 0 [f32 0, f32 0]) (gives 0 (f32 0x7fc00000))
#guard !widely (alone_ (.arith .div) 0 [f32 0, f32 0]) (gives 0 (f32 0xffc00000))
#guard !widely (alone_ (.arith .add) 0 [f32 0x7fc00000, f32 0]) (gives 0 (f32 0x7fc00000))
#guard !widely (alone_ (.arith .rem) 0 [f32 0x40a00000, f32 0x40000000]) (gives 0 (f32 0x3f800000))
#guard !widely (alone_ (.arith .add) 5 [.float .f16 0x3c00, .float .f16 0x3c00]) (gives 5 (.float .f16 0x4000))

#guard both (alone_ (.arith .add) 0 [f32 0x80000000, f32 0x80000000]) (gives 0 (f32 0x80000000))
#guard !widely (alone_ (.arith .add) 0 [f32 0x80000000, f32 0x80000000]) (gives 0 (f32 0))
#guard both (alone_ (.arith .neg) 0 [f32 0]) (gives 0 (f32 0x80000000))
#guard !widely (alone_ (.arith .neg) 0 [f32 0]) (gives 0 (f32 0))
#guard both (alone_ (.flt .abs) 0 [f32 0x80000000]) (gives 0 (f32 0))
#guard !widely (alone_ (.flt .abs) 0 [f32 0x80000000]) (gives 0 (f32 0x80000000))
#guard both (alone_ (.flt .min) 0 [f32 0, f32 0x80000000]) (gives 0 (f32 0x80000000))
#guard !widely (alone_ (.flt .min) 0 [f32 0, f32 0x80000000]) (gives 0 (f32 0))
#guard !widely (alone_ (.flt .min) 0 [f32 0x80000000, f32 0]) (gives 0 (f32 0))
#guard both (alone_ (.flt .max) 0 [f32 0x80000000, f32 0]) (gives 0 (f32 0))
#guard !widely (alone_ (.flt .max) 0 [f32 0x80000000, f32 0]) (gives 0 (f32 0x80000000))

#guard both (alone_ (.cast .sat) 3 [f32 0x7fc00000]) (gives 3 (.int 0 (some 3)))
#guard !widely (alone_ (.cast .sat) 3 [f32 0x7fc00000]) (gives 3 (.int (-2147483648) (some 3)))
#guard both (alone_ (.cast .sat) 3 [f64 0xc202a05f20000000]) (gives 3 (.int (-2147483648) (some 3)))
#guard both (alone_ (.cast .sat) 3 [f32 0xbfc00000]) (gives 3 (.int (-1) (some 3)))
#guard !widely (alone_ (.cast .sat) 3 [f32 0xbfc00000]) (gives 3 (.int (-2) (some 3)))

#guard both (alone_ (.cast .round) 0 [.int 1152921573326323713 (some 4)]) (gives 0 (f32 0x5d800001))
#guard !widely (alone_ (.cast .round) 0 [.int 1152921573326323713 (some 4)]) (gives 0 (f32 0x5d800000))
#guard both (alone_ (.cast .round) 1 [.int 9007199254740993 (some 4)]) (gives 1 (f64 0x4340000000000000))
#guard both (alone_ (.cast .round) 0 [f64 0x3fb999999999999a]) (gives 0 (f32 0x3dcccccd))
#guard !widely (alone_ (.cast .round) 0 [f64 0x3fb999999999999a]) (gives 0 (f32 0x3dcccccc))
#guard both (alone_ (.cast .exact) 1 [f32 0x3dcccccd]) (gives 1 (f64 0x3fb99999a0000000))

def summed (c : Nat) : Bool :=
  widely (modOf tyNum [] (some 0) #[⟨[], #[plus 0 (f32 0x4b800000) (f32 0x3f800000), plus 1 (.val 0) (f32 0x3f800000)], .ret (some (.val 1))⟩]) (gives 0 (f32 c))
#guard summed 0x4b800000
#guard !summed 0x4b800001

def asks (o : Total) (a b : Nat) (r : Bool) : Bool := widely (alone_ (.total o) 2 [f64 a, f64 b]) (gives 2 (yes r))
#guard asks .eq 0 0x8000000000000000 true && !asks .eq 0 0x8000000000000000 false
#guard asks .lt 0x8000000000000000 0 false && !asks .lt 0x8000000000000000 0 true
#guard [Total.eq, .lt, .le, .gt, .ge].all fun o => asks o 0x7ff8000000000000 0x7ff8000000000000 false && !asks o 0x7ff8000000000000 0x7ff8000000000000 true
#guard asks .ne 0x7ff8000000000000 0x7ff8000000000000 true && !asks .ne 0x7ff8000000000000 0x7ff8000000000000 false

def tests (o : Total) (r : Vid) : Inst := ⟨some r, .total o, some 2, [.val 0, .val 1], [some 1, some 1], none⟩
def notOf (r a : Vid) : Inst := ⟨some r, .total .not, some 2, [.val a], [some 2], none⟩
def turned (o p : Total) : Bool :=
  let m := fun (is : Array Inst) (r : Vid) => modOf tyNum [1, 1] (some 2) #[⟨[(0, 1), (1, 1)], is, .ret (some (.val r))⟩]
  widely (m #[tests o 2, notOf 3 2] 3) (m #[tests p 2] 2)
#guard turned .eq .ne && turned .ne .eq
#guard !turned .eq .eq && !turned .ne .ne
#guard !turned .lt .ge && !turned .le .gt && !turned .gt .le && !turned .ge .lt
#guard !takes (modOf tyNum [1, 1] (some 2) #[⟨[(0, 1), (1, 1)], #[tests .eq 2, notOf 3 2], .ret (some (.val 3))⟩])
  (modOf tyNum [1, 1] (some 2) #[⟨[(0, 1), (1, 1)], #[tests .ne 2], .ret (some (.val 2))⟩])

def plainAdd (c : Nat) : Bool :=
  widely (modOf tyNum [1] (some 1) #[⟨[(0, 1)], #[⟨some 1, .arith .add, some 1, [.val 0, f64 c], [some 1, some 1], none⟩], .ret (some (.val 1))⟩])
    (modOf tyNum [1] (some 1) #[⟨[(0, 1)], #[], .ret (some (.val 0))⟩])
#guard !plainAdd 0 && !plainAdd 0x8000000000000000

end Ir.Arms.Planted
