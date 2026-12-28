import Leaf.AggWords
import Leaf.CallLeaf
import A64Leaf.AggWays
import X64Leaf.AggWays

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy)
open Leaf (Loc Abi)

theorem flat_scalar {T : Ir.Types} {t : Ir.Ty} (h : isScalarTy T t = true) : flatOf T t = some 1 := by
  unfold flatOf shapeOf
  rw [ite_eq_left h]

theorem plain_scalar {T : Ir.Types} {h : Ir.Head} (hp : ∀ t ∈ h.params, isScalarTy T t = true)
    (hr : ∀ t, h.ret = some t → isScalarTy T t = true) : plain T h = true := by
  unfold plain
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun t ht => by rw [flat_scalar (hp t ht)]; rfl, fun t ht => ?_⟩
  rw [flat_scalar (hr t (by simpa using ht))]; rfl

theorem args_scalar {Reg : Type} {T : Ir.Types} : ∀ {ts : List Ir.Ty} {rs : List Reg}, (∀ t ∈ ts, isScalarTy T t = true) →
    ts.length ≤ rs.length → argLocs T rs ts = (rs.take ts.length).map fun r => [.reg r]
  | [], rs, _, _ => by simp [argLocs]
  | t :: ts, [], _, h => by cases h
  | t :: ts, r :: rs, hs, h => by
    simp only [argLocs, lenOf, flat_scalar (hs t List.mem_cons_self), Option.getD_some, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.drop_succ_cons, List.drop_zero, List.length_cons]
    rw [args_scalar (fun t ht => hs t (List.mem_cons_of_mem _ ht)) (Nat.le_of_succ_le_succ h)]

theorem abi_scalar {Reg : Type} {M : Ir.Module} {f : Ir.FnId} {h : Ir.Head} {args rets : List Reg} (hh : M.head? f = some h)
    (hp : ∀ t ∈ h.params, isScalarTy M.tab.types t = true) (hr : ∀ t, h.ret = some t → isScalarTy M.tab.types t = true)
    (hl : h.params.length ≤ args.length) :
    abiFrom args rets M f =
      ⟨(args.take h.params.length).map fun r => [.reg r], if h.ret.isSome then rets.take 1 else [], 0, none⟩ := by
  unfold abiFrom
  rw [hh]
  dsimp only
  rw [args_scalar hp hl]
  congr 1
  unfold retLen
  cases e : h.ret with
  | none => simp
  | some t => simp [lenOf, flat_scalar (hr t e)]

end Leaf.Agg

namespace X64Leaf.Agg

theorem abiOf_leaf {M : Ir.Module} {f : Ir.FnId} {h : Ir.Head} (hh : M.head? f = some h)
    (hp : ∀ t ∈ h.params, A64Leaf.isScalarTy M.tab.types t = true)
    (hr : ∀ t, h.ret = some t → A64Leaf.isScalarTy M.tab.types t = true) (hl : h.params.length ≤ argRegs.length) :
    abiOf M f = Leaf.X.leafAbi h := by
  rw [abi_plain hh]
  · exact Leaf.Agg.abi_scalar hh hp hr hl
  · exact Leaf.Agg.plain_scalar hp hr

end X64Leaf.Agg

namespace A64Leaf.Agg

def leafAbi (h : Ir.Head) : Leaf.Abi A64.Reg :=
  ⟨(argRegs.take h.params.length).map fun r => [.reg r], if h.ret.isSome then [0#5] else [], 0, none⟩

theorem abiOf_leaf {M : Ir.Module} {f : Ir.FnId} {h : Ir.Head} (hh : M.head? f = some h)
    (hp : ∀ t ∈ h.params, isScalarTy M.tab.types t = true) (hr : ∀ t, h.ret = some t → isScalarTy M.tab.types t = true)
    (hl : h.params.length ≤ 8) : abiOf M f = leafAbi h := by
  rw [abi_plain hh]
  · exact Leaf.Agg.abi_scalar hh hp hr hl
  · exact Leaf.Agg.plain_scalar hp hr

end A64Leaf.Agg
