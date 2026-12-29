import IrGate.WordedSound
import IrMem.WordTried
set_option autoImplicit false

namespace Ir.Gate.Worded.Tried

open Ir.Opt.Word (planOf worded)
open Ir.Opt.Word.Tried

def same (a b : List String) : Bool :=
  match program a, program b with
  | .ok A, .ok B => match planOf A A, worded A B with
    | .ok P, .ok w => wider P w.plan
    | _, _ => false
  | _, _ => false

#guard same twice Opt.Word.Tried.first
#guard same twice sunk
#guard same between (again ["  %2 = call t0 @3 %1"])
#guard same field (field.eraseIdx 1)
#guard same Opt.Word.Tried.got ["b0(%0: t0):", "  call () @0 7", line "7"]
#guard same indirect (indirect.eraseIdx 1)
#guard same (before "6" (last (fork ["  call () @0 5"] []))) (before "6" (fork [] []))

end Ir.Gate.Worded.Tried
