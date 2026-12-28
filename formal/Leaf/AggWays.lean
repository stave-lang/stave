import Leaf.AggRoom

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (IrEndsInit IrForeverInit IrRunsInit IrRunsInitN IrStepInit AllLoadedBytesInit initLeafIrState)

theorem runs_more {W : Ir.World} {M : Ir.Module} {a b c : Ir.State} (h : IrRunsInit W M a b) (hs : IrStepInit W M b c) :
    IrRunsInit W M a c := by
  induction h with
  | here s => exact .more hs (.here _)
  | more h1 _ ih => exact .more h1 (ih hs)

theorem tame_step {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} (T : allTame M f) (c : Ir.Choice) (k pos : Nat) (e : Ir.Env)
    (m : Ir.Mem) : (∃ x, Ir.step W.toFixed M c (one f k pos e m) = .fin x) ∨
      ∃ k' pos' e' m', Ir.step W.toFixed M c (one f k pos e m) = .next (one f k' pos' e' m') := by
  cases hb : M.block? f k with
  | none =>
    refine .inl ?_
    unfold Ir.step
    dsimp only
    rw [hb]
    exact ⟨_, rfl⟩
  | some b =>
    cases hi : b.insts[pos]? with
    | none =>
      rw [step_end hb hi]
      rcases term_grow (F := W.toFixed) (M := M) (f := f) (k := k) (pos := pos) (e := e) (n := m) (m := m) b.term with
        ⟨w, h⟩ | ⟨k', e', h, _⟩ | ⟨v, h, _⟩
      · exact .inl ⟨_, h⟩
      · exact .inr ⟨_, _, _, _, h⟩
      · exact .inl ⟨_, h⟩
    | some i =>
      have ht := T k b hb i (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hi))
      have H := calm_acts (F := W.toFixed) (B := M.tab) (m := m) (fill := c.fill) (ty := i.ty) (tys := i.tys)
        (as := i.args.map (Ir.opnd W.toFixed M.tab e)) ht.1
      rw [step_at hb hi H.2.2]
      cases h : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
      | val v m1 => exact .inr ⟨_, _, _, _, rfl⟩
      | trap q => exact .inl ⟨_, rfl⟩
      | wrong w => exact .inl ⟨_, rfl⟩
      | call g as st => exact absurd h (H.1 g as st)
      | ask o as => exact absurd h (H.2.1 o as)

theorem all_ways {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {b : Ir.Block} (T : allTame M f)
    (hb : M.block? f 0 = some b) (args : List Ir.Val) (m : Ir.Mem) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m) x) ∨ IrForeverInit W M (initLeafIrState M f args m) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m) t ∧ ¬ AllLoadedBytesInit M t := by
  by_cases h1 : ∃ t, IrRunsInit W M (initLeafIrState M f args m) t ∧ ¬ AllLoadedBytesInit M t
  · exact .inr (.inr h1)
  · by_cases h2 : ∃ x, IrEndsInit W M (initLeafIrState M f args m) x
    · exact .inl h2
    · refine .inr (.inl (forever_n (P := fun u => IrRunsInit W M (initLeafIrState M f args m) u ∧
        ∃ k pos e n, u = one f k pos e n) ?_ ⟨.here _, 0, 0, _, m, init_one hb args m⟩))
      rintro u ⟨hr, k, pos, e, n, rfl⟩
      have hl : AllLoadedBytesInit M (one f k pos e n) := Classical.byContradiction fun h => h1 ⟨_, hr, h⟩
      rcases tame_step (W := W) T ⟨false, [], fun _ => 0⟩ k pos e n with ⟨x, h⟩ | ⟨k', pos', e', n', h⟩
      · exact absurd ⟨x, _, _, hr, hl, h⟩ h2
      · have hs : IrStepInit W M (one f k pos e n) (one f k' pos' e' n') := ⟨hl, _, h⟩
        exact ⟨1, _, Nat.one_pos, .succ hs (.zero _), runs_more hr hs, _, _, _, _, rfl⟩

theorem tame_ways {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {b : Ir.Block} (T : tameFn M f = true)
    (hb : M.block? f 0 = some b) (args : List Ir.Val) (m : Ir.Mem) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m) x) ∨ IrForeverInit W M (initLeafIrState M f args m) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m) t ∧ ¬ AllLoadedBytesInit M t := all_ways (tame_fn T) hb args m

end Leaf.Agg
