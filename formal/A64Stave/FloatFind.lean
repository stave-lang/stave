import A64Stave.Find
import A64Stave.FloatMark

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64Run (Prog)
open Ir (Module FnId)

def findF (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (gs : List FnId) (ls : List (List Bool)) : Except Why (Cert × Marks) := do
  let c ← Cert.find true M f u ps gs
  let _ ← runK true M f u ps c
  match marksOf u ps ls with
  | .ok k => .ok (c, k)
  | .error s => .error (.nan s)

end A64Stave
