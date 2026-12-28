import A64Leaf.AggFoot
import Leaf.AggWays

set_option autoImplicit false

namespace A64Leaf.Agg

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem checkAgg_run (hck : checkAgg cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : AggEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ AggReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, _, _, T, _⟩ := accepted_words hck
  obtain ⟨_, _, _, h2, _⟩ := id hE
  rcases Leaf.Agg.tame_ways (W := W) T h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, checkAgg_sound hck hfm hE h⟩
  · exact .inr (.inl ⟨h, checkAgg_forever hck hfm hE h⟩)
  · exact .inr (.inr h)

theorem checkOut_run (hck : checkOut cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : OutEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ OutReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, _, _, _, T, _⟩ := accepted_out hck
  obtain ⟨_, _, _, h2, _⟩ := id hE.1
  rcases Leaf.Agg.tame_ways (W := W) T h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, checkOut_sound hck hfm hE h⟩
  · exact .inr (.inl ⟨h, checkOut_forever hck hfm hE h⟩)
  · exact .inr (.inr h)

end A64Leaf.Agg
