import IrElide.Real
import IrWf.Real
set_option autoImplicit false

namespace Ir.Elide

theorem find_closed (W : World) : Refines W findClean findOpt ∧ Refines W findOpt findClean :=
  find_refines (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W)

end Ir.Elide
