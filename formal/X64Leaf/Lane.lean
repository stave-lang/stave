import X64Leaf.Cut
import X64Leaf.Pair

set_option autoImplicit false

namespace X64Leaf.Lane

abbrev Hook := A64Leaf.CheckConfig → Ir.Module → A64Leaf.Code → A64Leaf.FnHint → A64Leaf.TrapEnv → Ir.FnId → Bool

def agg : Hook := fun _ _ _ _ _ _ => false

def sys : Hook := fun _ _ _ _ _ _ => false

def slot : Hook := fun _ _ _ _ _ _ => false

def call : Hook := fun _ _ _ _ _ _ => false

def any : Hook := fun cfg M c hint tenv f =>
  agg cfg M c hint tenv f || sys cfg M c hint tenv f || slot cfg M c hint tenv f || call cfg M c hint tenv f

theorem any_off (cfg : A64Leaf.CheckConfig) (M : Ir.Module) (c : A64Leaf.Code) (hint : A64Leaf.FnHint)
    (tenv : A64Leaf.TrapEnv) (f : Ir.FnId) : any cfg M c hint tenv f = false := rfl

end X64Leaf.Lane
