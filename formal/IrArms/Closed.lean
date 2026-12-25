import IrArms.Real
import IrWf.Real
set_option autoImplicit false

namespace Ir.Arms.Real

theorem closed (W : World) : Refines W (modUp inline) (modUp clean) :=
  refined (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W)

end Ir.Arms.Real
