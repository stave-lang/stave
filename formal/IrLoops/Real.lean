import IrLoops.Goal
import IrKit.Spoil
set_option autoImplicit false

namespace Ir.Loops.Real

def ty : Types := ⟨#[.int false .size, .bool, .int false .w32, .slice 2 none, .ref false 3, .ref false 2, .int true .w8, .ref true 2],
  #[none, none, none, none, none, none, none, none],
  #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨4, 4, []⟩, ⟨0, 4, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩]⟩

def head (path : String) (ps : List Ty) (r : Ty) : Head :=
  ⟨⟨[0], false⟩, path, [], ps, some r, [], none, none, false, false, false, false, none, true⟩

def mod (path : String) (ps : List Ty) (r : Ty) (b : Array Block) : Module :=
  ⟨⟨"x86_64-linux-v2", true, ty, [], #[], #[], #[], none, none, none⟩, .opt, #[some ⟨head path ps r, [], some b⟩]⟩

def op (r : Vid) (o : Op) (t : Ty) (as : List Opnd) (ts : List Ty) (site : Option Nat := none) : Inst := ⟨some r, o, some t, as, ts.map some, site⟩
def num (z : Int) (t : Ty) : Opnd := .int z (some t)
def count (r a : Vid) : Inst := op r .sliceLen 0 [.val a] [4]
def bound (i n : Vid) (s : Nat) : Inst := ⟨none, .checkBounds, none, [.val i, .val n], [some 0, some 0], some s⟩
def place (r a i : Vid) : Inst := op r .addrElem 5 [.val a, .val i] [4, 0]
def fetch (r a : Vid) : Inst := op r .load 2 [.val a] [5]
def less (r : Vid) (a b : Opnd) : Inst := op r (.total .lt) 1 [a, b] [0, 0]
def next (r a : Vid) : Inst := op r (.total .addWrap) 0 [.val a, num 1 0] [0, 0]

def scale : Array Block → Module := mod "main.scale" [4, 2, 0] 2

def scaleIn : Array Block := #[
  ⟨[(0, 4), (1, 2), (2, 0)], #[], .br ⟨1, [num 0 0, num 0 2]⟩⟩,
  ⟨[(3, 0), (4, 2)], #[less 5 (.val 3) (.val 2)], .cbr (.val 5) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[count 6 0], .br ⟨4, [num 0 0, .val 4]⟩⟩,
  ⟨[], #[], .ret (some (.val 4))⟩,
  ⟨[(7, 0), (8, 2)], #[less 9 (.val 7) (.val 6)], .cbr (.val 9) ⟨5, []⟩ ⟨6, []⟩⟩,
  ⟨[], #[count 10 0, bound 3 10 1092, place 11 0 3, fetch 12 11, op 13 (.arith .mul) 2 [.val 12, .val 1] [2, 2] (some 1093),
    op 14 (.total .addWrap) 2 [.val 8, .val 13] [2, 2], place 15 0 7, fetch 16 15, op 17 (.total .addWrap) 2 [.val 14, .val 16] [2, 2],
    next 18 7], .br ⟨4, [.val 18, .val 17]⟩⟩,
  ⟨[], #[next 19 3], .br ⟨1, [.val 19, .val 8]⟩⟩]

def scaleOut : Array Block := #[
  ⟨[(0, 4), (1, 2), (2, 0)], #[], .br ⟨1, [num 0 0, num 0 2]⟩⟩,
  ⟨[(3, 0), (4, 2)], #[less 5 (.val 3) (.val 2)], .cbr (.val 5) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[count 6 0, less 7 (num 0 0) (.val 6)], .cbr (.val 7) ⟨7, []⟩ ⟨6, [.val 4]⟩⟩,
  ⟨[], #[], .ret (some (.val 4))⟩,
  ⟨[(8, 0), (9, 2)], #[less 10 (.val 8) (.val 6)], .cbr (.val 10) ⟨5, []⟩ ⟨6, [.val 9]⟩⟩,
  ⟨[], #[place 11 0 3, fetch 12 11, op 13 (.arith .mul) 2 [.val 12, .val 1] [2, 2] (some 1093),
    op 14 (.total .addWrap) 2 [.val 9, .val 13] [2, 2], place 15 0 8, fetch 16 15, op 17 (.total .addWrap) 2 [.val 14, .val 16] [2, 2],
    next 18 8], .br ⟨4, [.val 18, .val 17]⟩⟩,
  ⟨[(19, 2)], #[next 20 3], .br ⟨1, [.val 20, .val 19]⟩⟩,
  ⟨[], #[count 21 0, bound 3 21 1092], .br ⟨4, [num 0 0, .val 4]⟩⟩]

def total : Array Block → Module := mod "main.total" [4, 1, 2] 2

def totalIn : Array Block := #[
  ⟨[(0, 4), (1, 1), (2, 2)], #[count 3 0], .br ⟨1, [num 0 0, .val 2]⟩⟩,
  ⟨[(4, 0), (5, 2)], #[less 6 (.val 4) (.val 3)], .cbr (.val 6) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[], .cbr (.val 1) ⟨4, []⟩ ⟨5, []⟩⟩,
  ⟨[], #[], .ret (some (.val 5))⟩,
  ⟨[], #[place 7 0 4, fetch 8 7, op 10 (.total .shlWrap) 2 [.val 8, num 1 2] [2, 2] (some 1085),
    op 11 (.total .addWrap) 2 [.val 5, .val 10] [2, 2]], .br ⟨6, [.val 11]⟩⟩,
  ⟨[], #[place 12 0 4, fetch 13 12, op 15 (.total .xor) 2 [.val 5, .val 13] [2, 2]], .br ⟨6, [.val 15]⟩⟩,
  ⟨[(16, 2)], #[next 17 4], .br ⟨1, [.val 17, .val 16]⟩⟩]

def totalOut : Array Block := #[
  ⟨[(0, 4), (1, 1), (2, 2)], #[count 3 0], .cbr (.val 1) ⟨6, []⟩ ⟨7, []⟩⟩,
  ⟨[(4, 0), (5, 2)], #[less 6 (.val 4) (.val 3)], .cbr (.val 6) ⟨2, []⟩ ⟨3, [.val 5]⟩⟩,
  ⟨[], #[place 7 0 4, fetch 8 7, op 10 (.total .shlWrap) 2 [.val 8, num 1 2] [2, 2] (some 1085),
    op 11 (.total .addWrap) 2 [.val 5, .val 10] [2, 2], next 12 4], .br ⟨1, [.val 12, .val 11]⟩⟩,
  ⟨[(13, 2)], #[], .ret (some (.val 13))⟩,
  ⟨[(14, 0), (15, 2)], #[less 16 (.val 14) (.val 3)], .cbr (.val 16) ⟨5, []⟩ ⟨3, [.val 15]⟩⟩,
  ⟨[], #[place 17 0 14, fetch 18 17, op 20 (.total .xor) 2 [.val 15, .val 18] [2, 2], next 21 14], .br ⟨4, [.val 21, .val 20]⟩⟩,
  ⟨[], #[], .br ⟨1, [num 0 0, .val 2]⟩⟩, ⟨[], #[], .br ⟨4, [num 0 0, .val 2]⟩⟩]

def five : Array Block → Module := mod "main.f37" [2, 2] 2

def fiveHead : Array Inst := #[op 2 (.total .xor) 2 [.val 0, .val 0] [2, 2], op 3 (.cast .sat) 6 [.val 0] [2], op 4 (.cast .sat) 2 [.val 3] [6],
  op 5 (.total .mulSat) 2 [.val 2, .val 4] [2, 2]]

def fiveIn : Array Block := #[
  ⟨[(0, 2), (1, 2)], fiveHead ++ #[op 6 (.total .or) 2 [.val 0, .val 0] [2, 2], op 7 (.total .subSat) 2 [num 0 2, .val 6] [2, 2]],
    .br ⟨1, [num 0 2, .val 7]⟩⟩,
  ⟨[(8, 2), (9, 2)], #[op 10 (.total .lt) 1 [.val 8, num 5 2] [2, 2]], .cbr (.val 10) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[op 11 (.cast .wrap) 2 [.val 8] [2], op 12 (.total .addWrap) 2 [.val 8, num 1 2] [2, 2]], .br ⟨1, [.val 12, .val 11]⟩⟩,
  ⟨[], #[op 13 (.total .xor) 2 [.val 5, .val 9] [2, 2]], .ret (some (.val 13))⟩]

def fiveOut (z : Int) : Array Block := #[⟨[(0, 2), (1, 2)], fiveHead ++ #[op 6 (.total .xor) 2 [.val 5, num z 2] [2, 2]], .ret (some (.val 6))⟩]

def takes (A B : Module) : Bool := (check A B 0).toBool

def write : Inst := ⟨none, .store, none, [.val 0, num 7 2], [some 7, some 2], none⟩
def fill : Array Block → Module := mod "main.fill" [7, 4, 0] 2

def fillIn (is : Array Inst) : Array Block := #[
  ⟨[(0, 7), (1, 4), (2, 0)], #[], .br ⟨1, [num 0 0]⟩⟩,
  ⟨[(3, 0)], #[less 4 (.val 3) (.val 2)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], is ++ #[next 6 3], .br ⟨1, [.val 6]⟩⟩, ⟨[], #[], .ret (some (num 0 2))⟩]

def fillOut : Array Block := #[
  ⟨[(0, 7), (1, 4), (2, 0)], #[less 3 (num 0 0) (.val 2)], .cbr (.val 3) ⟨4, []⟩ ⟨3, []⟩⟩,
  ⟨[(4, 0)], #[less 5 (.val 4) (.val 2)], .cbr (.val 5) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[write, next 6 4], .br ⟨1, [.val 6]⟩⟩, ⟨[], #[], .ret (some (num 0 2))⟩,
  ⟨[], #[count 7 1, bound 2 7 9], .br ⟨1, [num 0 0]⟩⟩]

def bare : Array Block := scaleOut.modify 2 fun b => { b with term := .br ⟨7, []⟩ }
def after (i : Inst) : Array Block := scaleOut.modify 7 fun b => { b with insts := b.insts.set! 1 i }

def through (m : Array Block → Module) (a b : Array Block) : Nat × List (String × String) :=
  let l := Spoil.muts ty b
  (l.length, (l.filter fun x => takes (m a) (m x.bs)).map fun x => (x.kind, x.place))

end Ir.Loops.Real
