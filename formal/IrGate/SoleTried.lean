import IrGate.SoleGate
import IrText.Sample
set_option autoImplicit false

namespace Ir.Gate.Sole.Tried

open Read.Sample (top f g)

def told (on : List Nat) (a b : List String) (G : List FnId) : String :=
  match hr : Read.texts [Read.Sample.text a, Read.Sample.text b] with
  | .ok [A, B] =>
    have tabs : ∀ M ∈ [B], M.tab = A.tab := fun _ hM => (Read.texts_same hr (by simp [List.mem_singleton.mp hM]) (by simp)).1
    match h : settle wellCheck 3 4 (mixed on 0 ([arms].map (·.plain)) ([arms].map (·.wide))) A [B] with
    | .ok x =>
      let s := spanOf (fun _ hr => List.mem_singleton.mp hr ▸ fit_arms) (settle_holds tabs h) tabs
      s!"{s.test G.contains} {x.report.checked} {x.report.refused.map (·.fn)}"
    | .error _ => "no report"
  | _ => "no text"

def other (last : String) : List String :=
  ["fn @2 app.h(t0, t1) -> t0 {", "b0(%0: t0, %1: t1):", "  %2 = get t0 %1 1", "  %3 = xor t0 %2 " ++ last, "  ret %3", "}"]
def before : List String := top "checked" ++ f.insertIdx 5 "  %5 = xor t0 %4 %2" ++ g "@0" ++ other "%0"
def after : List String := top "opt" ++ f ++ g "@0" ++ other "%2"

#guard [[], [0]].all fun on => told on before after [0, 1] == "true 1 [2]"
#guard [[], [0]].all fun on => told on before after [0] == "true 1 [2]"
#guard [[], [0]].all fun on => told on before after [1] == "false 1 [2]"
#guard [[], [0]].all fun on => told on before after [2] == "false 1 [2]"
#guard [[], [0]].all fun on => told on before after [0, 1, 2] == "false 1 [2]"

end Ir.Gate.Sole.Tried
