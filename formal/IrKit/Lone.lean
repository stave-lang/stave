import IrKit.Sound
set_option autoImplicit false

namespace Ir

def Module.alone (A B : Module) (f : FnId) : Module := { A with tab := B.tab, fns := A.fns.setIfInBounds f (B.fn? f) }

theorem Module.alone_near {A B C : Module} {f : FnId} (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) : A.alone B f = A.alone C f := by
  unfold Module.alone
  rw [t, h]

def lone {α : Type} (s : Module → Module → FnId → α) (A B : Module) (f : FnId) : α := s A (A.alone B f) f

theorem lone_near {α : Type} (s : Module → Module → FnId → α) (A B C : Module) (f : FnId) (t : B.tab = C.tab) (h : B.fn? f = C.fn? f) :
    lone s A B f = lone s A C f := by unfold lone; rw [Module.alone_near t h]

end Ir
