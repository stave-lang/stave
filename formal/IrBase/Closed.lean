import IrBase.Real
import IrWf.Real
set_option autoImplicit false

namespace Ir.Base

theorem set_proved (W : World) : Refines W (modSet setClean) (modSet setOpt) :=
  set_refines (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W)

theorem pair_proved (W : World) : Refines W (modPair pairClean) (modPair pairOpt) :=
  pair_refines (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W)

end Ir.Base
