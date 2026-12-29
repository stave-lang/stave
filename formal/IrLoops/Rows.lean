import IrLoops.Blocks
set_option autoImplicit false

namespace Ir.Loops.Rows

open Real (op num less)

def copy (b : Array Block) : Module := let m := Real.mod "main.copy" [8, 4, 0] 2 b; { m with tab := { m.tab with types := Blocks.lanes } }

def len (r a : Vid) (t : Ty) : Inst := op r .sliceLen 0 [.val a] [t]
def ptr (r a : Vid) (t u : Ty) : Inst := op r .slicePtr u [.val a] [t]
def fits (r a b : Vid) : Inst := op r (.total .le) 1 [.val a, .val b] [0, 0]
def add (r a : Vid) (z : Int) : Inst := op r (.total .addWrap) 0 [.val a, num z 0] [0, 0]
def back (r a : Vid) (z : Int) : Inst := op r (.total .subSat) 0 [.val a, num z 0] [0, 0]
def loadRow (r a i : Vid) (t : Ty) : Inst := op r (.vecMem .load) 10 [.val a, .val i] [t, 0]
def storeRow (a i v : Vid) (t : Ty) : Inst := ⟨none, .vecMem .store, none, [.val a, .val i, .val v], [some t, some 0, some 10], none⟩

def copyOld : Array Block := #[
  ⟨[(3, 0)], #[less 4 (.val 3) (.val 2)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[len 24 1 4, Real.bound 3 24 700, op 5 .addrElem 5 [.val 1, .val 3] [4, 0], op 6 .load 2 [.val 5] [5], len 25 0 8,
    Real.bound 3 25 701, op 7 .addrElem 7 [.val 0, .val 3] [8, 0], ⟨none, .store, none, [.val 7, .val 6], [some 7, some 2], none⟩, Real.next 8 3], .br ⟨1, [.val 8]⟩⟩,
  ⟨[], #[], .ret (some (num 0 2))⟩]

def copyIn : Array Block := #[⟨[(0, 8), (1, 4), (2, 0)], #[], .br ⟨1, [num 0 0]⟩⟩] ++ copyOld

def sort (v : Vid) : Ty := if v = 0 then 8 else 4

structure Row where
  src : Vid := 1
  dst : Vid := 0
  far : Int := 16
  less : Int := 3
  step : Int := 4
  shift : Int := 0

def copyOut (q : Row) : Array Block := #[
  ⟨[(0, 8), (1, 4), (2, 0)], #[len 10 q.src (sort q.src), fits 11 2 10], .cbr (.val 11) ⟨4, []⟩ ⟨1, [num 0 0]⟩⟩] ++ copyOld ++ #[
  ⟨[], #[len 12 q.dst (sort q.dst), fits 13 2 12], .cbr (.val 13) ⟨5, []⟩ ⟨1, [num 0 0]⟩⟩,
  ⟨[], #[ptr 14 1 4 5, op 15 (.cast .exact) 0 [.val 14] [5], ptr 16 0 8 7, op 17 (.cast .exact) 0 [.val 16] [7],
    op 18 (.total .subWrap) 0 [.val 17, .val 15] [0, 0], op 19 (.total .ge) 1 [.val 18, num q.far 0] [0, 0]], .cbr (.val 19) ⟨6, []⟩ ⟨1, [num 0 0]⟩⟩,
  ⟨[], #[back 20 2 q.less], .br ⟨7, [num 0 0]⟩⟩,
  ⟨[(21, 0)], #[less 22 (.val 21) (.val 20)], .cbr (.val 22) ⟨8, []⟩ ⟨9, []⟩⟩,
  ⟨[], #[add 27 21 q.shift, loadRow 23 1 27 4, storeRow 0 21 23 8, add 26 21 q.step], .br ⟨7, [.val 26]⟩⟩,
  ⟨[], #[], .br ⟨1, [.val 21]⟩⟩]

def wrong : List Row := [{ src := 0 }, { dst := 1 }, { far := 15 }, { far := 0 }, { less := 2 }, { less := 0 }, { step := 3 }, { step := 5 }, { step := 8 }, { shift := 1 }]

#guard ([copyIn, copyOut {}] ++ wrong.map copyOut).all fun b => Wf.good (copy b)
#guard Real.takes (copy copyIn) (copy (copyOut {}))
#guard Real.takes (copy copyIn) (copy (copyOut { less := 4, far := 32 }))
#guard wrong.all fun q => !Real.takes (copy copyIn) (copy (copyOut q))

end Ir.Loops.Rows
