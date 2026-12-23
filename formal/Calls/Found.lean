import Calls.Whole
import Calls.Recursion

open Checked Model

namespace Calls.Examples

theorem walk_run : ∃ f₀, Enter walkModule 2 [.slice 4] f₀ ∧ NamedConf 3 (.run f₀ []) ∧
    MReach 3 walkModule silent (.run f₀ []) [] (.ret none []) ∧
    MReach 3 (dropChecks walkModule 2) silent (.run f₀ []) [] (.ret none []) := by
  obtain ⟨f₀, h, hn, hr⟩ := finish_sound (F := silent) (isAnswer_spec
    (show isAnswer (finish 3 walkModule 2 [.slice 4] 68) = true by decide +kernel))
  exact ⟨f₀, h, hn, hr, ((dropChecks_same_results walkModule 2 silent h hn []).1 none).mp hr⟩

theorem last_plan_found : planOf lastModule (infer lastModule 3) 0 = lastPlan 0 := by decide +kernel

theorem last_whole : moduleOk lastModule = true := by decide +kernel

def brokenModule : Module :=
  { deepModule with fns := deepModule.fns.map (fun f => { f with body := f.body.map (fun bs => bs.map (fun B =>
    { B with insts := B.insts.map (fun I => if I.op == .call then { I with args := [.func 9] } else I) })) }) }

theorem a_module_with_a_call_out_of_range_is_left_alone : dropChecks brokenModule 2 = brokenModule := by
  unfold dropChecks
  rw [ite_eq_right (by decide +kernel)]

end Calls.Examples
