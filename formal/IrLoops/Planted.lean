import IrLoops.Real
set_option autoImplicit false

namespace Ir.Loops.Real

def held (A B C : Module) : Bool := match seek false A B 0 with | .ok c => verify Arms.kit A B 0 c && verify Arms.kit A C 0 c | .error _ => true

#guard [scale scaleIn, scale scaleOut, total totalIn, total totalOut, five fiveIn, five (fiveOut 4)].all Wf.good
#guard takes (scale scaleIn) (scale scaleOut)
#guard takes (total totalIn) (total totalOut)
#guard takes (five fiveIn) (five (fiveOut 4))
#guard [fill (fillIn #[count 5 1, bound 2 5 9, write]), fill (fillIn #[write, count 5 1, bound 2 5 9]), fill fillOut].all Wf.good
#guard takes (fill (fillIn #[count 5 1, bound 2 5 9, write])) (fill fillOut)
#guard !takes (fill (fillIn #[write, count 5 1, bound 2 5 9])) (fill fillOut)
#guard !takes (fill (fillIn #[write])) (fill fillOut)
#guard !takes (scale scaleIn) (scale bare)
#guard !takes (scale scaleIn) (scale (after (bound 2 21 1092)))
#guard !takes (scale scaleIn) (scale (after (bound 3 6 1093)))
#guard !takes (scale scaleIn) (scale (after (bound 3 2 1092)))
#guard !held (total totalIn) (total totalOut) (total (totalOut.modify 0 fun b => { b with term := .cbr (.val 1) ⟨7, []⟩ ⟨6, []⟩ }))
#guard !held (total totalIn) (total totalOut) (total (totalOut.modify 7 fun b => { b with term := .br ⟨4, [num 1 0, .val 2]⟩ }))
#guard !takes (five fiveIn) (five (fiveOut 5))
#guard !takes (five fiveIn) (five (fiveOut 3))

end Ir.Loops.Real
