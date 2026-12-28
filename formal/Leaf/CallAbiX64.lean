import Leaf.CallAggX64
import Leaf.CallSimX64

set_option autoImplicit false

namespace Leaf.CallX

open Ir (Module FnId Head)
open A64Leaf (CheckConfig FnHint)
open X64Leaf (argRegs)
open Leaf.X

theorem abi_same {M : Module} {f : FnId} {h : Head} (hh : M.head? f = some h)
    (hp : ∀ t ∈ h.params, A64Leaf.isScalarTy M.tab.types t = true)
    (hr : ∀ t, h.ret = some t → A64Leaf.isScalarTy M.tab.types t = true) (hl : h.params.length ≤ argRegs.length) :
    X64Leaf.Agg.abiOf M f = callAbi h :=
  (X64Leaf.Agg.abiOf_leaf hh hp hr hl).trans (callAbi_leaf hl).symm

structure Checked (cfg : CheckConfig) (P : Prog X64.Reg) (M : Module) (who : FnId → Option Callee) (hint : FnHint) (f : FnId)
    (info : Info) : Prop where
  check : checkCallsBoth cfg M (P.body f) hint P.tenv who f = .ok info
  inside : Inside (P.body f) P.code
  guard : 4120 + info.out ≤ P.guard
  size : P.size f = info.size
  own : P.own f = info.own
  loops : f ∈ info.calls → P.loops f = true

theorem set_meets {cfg : CheckConfig} {W : Ir.World} {P : Prog X64.Reg} {M : Module} {who : FnId → Option Callee}
    {hint : FnId → FnHint} {info : FnId → Info} {fs gs : List FnId} (hP : P.Ok) (h16 : P.lo % 16 = 0)
    (hwho : ∀ g d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size)
    (each : ∀ f ∈ fs, Checked cfg P M who (hint f) f (info f))
    (abis : ∀ f ∈ fs ++ gs, ∀ h, M.head? f = some h → P.abi f = callAbi h)
    (closed : ∀ f ∈ fs, ∀ g ∈ (info f).calls, g ∈ fs ++ gs)
    (given : ∀ g ∈ gs, Meets (contract P M) W M g) : ∀ f ∈ fs ++ gs, Meets (contract P M) W M f := by
  classical
  refine close (calls := fun f => if f ∈ fs then (info f).calls else []) (fun f hf => ?_) fun f _ g hg => ?_
  · by_cases h : f ∈ fs
    · have H := each f h
      obtain ⟨_, h1⟩ := calls_both H.check
      exact calls_goal hP h1 H.inside h16 H.guard (abis f hf) (fun g hg => ⟨abis g (closed f h g hg), hwho g⟩) H.loops H.size H.own
        fun g hg => by rw [ite_eq_left h]; exact hg
    · exact .of_meets (given f ((List.mem_append.mp hf).resolve_left h))
  · by_cases h : f ∈ fs
    · rw [ite_eq_left h] at hg
      exact closed f h g hg
    · rw [ite_eq_right h] at hg
      cases hg

end Leaf.CallX
