import IrRun.Hello
set_option autoImplicit false

namespace Ir.Hello

def params : Params := ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ => none, fun _ _ _ _ => 0⟩

def home : Setting := (Setting.make tables 89 params [t "program"] []).1

set_option maxRecDepth 100000 in
theorem home_light : home.light tables = true := by decide +kernel

theorem hello_init : tables.Init home.fixed (home.mem tables) := Setting.init ((Setting.light_eq _ _).symm.trans home_light)

end Ir.Hello
