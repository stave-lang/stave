import IrBase.Search
set_option autoImplicit false

namespace Ir.Base

def check : Check := kit.check fun A B f => seek kit opts A B f f

theorem sound {W : World} {A B : Module} : Fine W A → Fine W B → Pairwise check A B → Refines W A B :=
  Kit.sound kit pairs _

def stage : Stage := .of "base" check sound

end Ir.Base
