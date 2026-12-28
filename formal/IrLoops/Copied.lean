import IrLoops.Real
set_option autoImplicit false

namespace Ir.Loops.Real

def table : Array Block → Module := mod "main.table" [4, 0, 0] 2

def nest (b v e : Nat) : Array Block := #[
  ⟨[(v, 0), (v + 1, 2)], #[less (v + 2) (.val v) (.val 1)], .cbr (.val (v + 2)) ⟨b + 1, []⟩ ⟨e, [.val (v + 1)]⟩⟩,
  ⟨[], #[op (v + 3) (.arith .mul) 0 [.val v, .val 2] [0, 0] (some 20)], .br ⟨b + 2, [num 0 0, .val (v + 1)]⟩⟩,
  ⟨[(v + 4, 0), (v + 5, 2)], #[less (v + 6) (.val (v + 4)) (.val 2)], .cbr (.val (v + 6)) ⟨b + 3, []⟩ ⟨b + 4, []⟩⟩,
  ⟨[], #[op (v + 7) (.arith .add) 0 [.val (v + 3), .val (v + 4)] [0, 0] (some 21), bound (v + 7) 3 22, place (v + 8) 0 (v + 7), fetch (v + 9) (v + 8),
    op (v + 10) (.total .addWrap) 2 [.val (v + 5), .val (v + 9)] [2, 2], next (v + 11) (v + 4)], .br ⟨b + 2, [.val (v + 11), .val (v + 10)]⟩⟩,
  ⟨[], #[next (v + 12) v], .br ⟨b, [.val (v + 12), .val (v + 5)]⟩⟩]

def tableIn : Array Block :=
  #[⟨[(0, 4), (1, 0), (2, 0)], #[count 3 0], .br ⟨1, [num 0 0, num 0 2]⟩⟩] ++ nest 1 4 6 ++ #[⟨[(17, 2)], #[], .ret (some (.val 17))⟩]

def tableOut (fast slow : Array Block) (start : Int := 0) : Array Block :=
  #[⟨[(0, 4), (1, 0), (2, 0)], #[count 3 0, op 4 (.total .mulSat) 0 [.val 1, .val 2] [0, 0], less 5 (.val 4) (num 4611686018427387904 0)], .cbr (.val 5) ⟨7, []⟩ ⟨9, []⟩⟩] ++
  fast ++ #[⟨[(19, 2)], #[], .ret (some (.val 19))⟩, ⟨[], #[op 20 (.total .le) 1 [.val 4, .val 3] [0, 0]], .cbr (.val 20) ⟨8, []⟩ ⟨9, []⟩⟩,
    ⟨[], #[], .br ⟨1, [num 0 0, num 0 2]⟩⟩, ⟨[], #[], .br ⟨10, [num start 0, num 0 2]⟩⟩] ++ slow

def lost (a : Array Block) : Array Block := a.modify 3 fun b => { b with insts := b.insts.eraseIdx! 1 }
def skips (a : Array Block) : Array Block := a.modify 4 fun b => { b with insts := b.insts.map fun i => { i with args := i.args.take 1 ++ [num 2 0] } }

def fast : Array Block := nest 1 6 6
def slow : Array Block := nest 10 21 6

#guard [table tableIn, table (tableOut fast slow), table (tableOut fast (lost slow)), table (tableOut (lost fast) slow), table (tableOut fast (skips slow))].all Wf.good
#guard takes (table tableIn) (table (tableOut fast slow))
#guard !takes (table tableIn) (table (tableOut fast (lost slow)))
#guard !takes (table tableIn) (table (tableOut (lost fast) slow))
#guard !takes (table tableIn) (table (tableOut fast (skips slow)))
#guard !takes (table tableIn) (table (tableOut fast slow 1))

end Ir.Loops.Real
