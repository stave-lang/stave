import IrCalls.Real
import IrWf.Real
set_option autoImplicit false

namespace Ir.Calls

theorem list_closed (W : World) : Refines W listIn listOut :=
  list_refines (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W)

end Ir.Calls
