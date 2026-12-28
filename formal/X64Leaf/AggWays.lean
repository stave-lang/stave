import X64Leaf.AggFoot
import Leaf.AggWays

set_option autoImplicit false

namespace X64Leaf.Agg

open A64Leaf (Code TrapEnv CheckConfig IrEndsInit IrForeverInit IrRunsInit AllLoadedBytesInit initLeafIrState)

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem checkAgg_run (hck : checkAgg cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : AggEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ AggReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ ForeverStop (leafStop c tenv (retAddr L a0)) a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, _, _, T, _⟩ := accepted_words hck
  obtain ⟨_, _, _, h2, _⟩ := hE.head
  rcases Leaf.Agg.tame_ways (W := W) T h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, checkAgg_sound hck hL hE h⟩
  · exact .inr (.inl ⟨h, checkAgg_forever hck hL hE h⟩)
  · exact .inr (.inr h)

theorem checkOut_run (hck : checkOut cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : OutEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ OutReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ ForeverStop (leafStop c tenv (retAddr L a0)) a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, _, _, _, T, _⟩ := accepted_out hck
  obtain ⟨_, _, _, h2, _⟩ := hE.entry.head
  rcases Leaf.Agg.tame_ways (W := W) T h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, checkOut_sound hck hL hE h⟩
  · exact .inr (.inl ⟨h, checkOut_forever hck hL hE h⟩)
  · exact .inr (.inr h)

end X64Leaf.Agg
