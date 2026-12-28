import A64Leaf.LowRefSound
import X64Leaf.LowSound

set_option autoImplicit false

namespace A64Leaf.Low

open Leaf.Agg (hidden)
open Leaf.Lower (mild_fn mildFn)
open A64Leaf.Agg (AggReached OutReached AggEntry OutEntry)

section

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {L : Layout}
  {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem mild_of (h : checkLow cfg M r c hint tenv f = .ok ()) : mildFn M f = true := by
  unfold checkLow at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hm; simpa using hm

theorem mild_of_ref (h : checkRef cfg M r c hint tenv f = .ok ()) : mildFn M f = true := by
  unfold checkRef at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hm; simpa using hm

theorem lowWords_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : AggEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ AggReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, h2, _⟩ := id hE
  rcases Leaf.Agg.all_ways (W := W) (mild_fn (mild_of hCheck)) h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, lowWords_sound hr hCheck hp hL (reg_entry hE hH hp) h⟩
  · exact .inr (.inl ⟨h, lowWords_forever hr hCheck hp hL (reg_entry hE hH hp) h⟩)
  · exact .inr (.inr h)

theorem lowOut_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : OutEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ OutReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, h2, _⟩ := id hE.1
  rcases Leaf.Agg.all_ways (W := W) (mild_fn (mild_of hCheck)) h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, lowOut_sound hr hCheck hp hL hH hE h⟩
  · exact .inr (.inl ⟨h, lowOut_forever hr hCheck hp hL hH hE h⟩)
  · exact .inr (.inr h)

theorem refWords_run {as : List (BitVec 64 × Nat)} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : RefEntry M f L c args m0 a0 as) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ AggReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, h2, _⟩ := id hE
  rcases Leaf.Agg.all_ways (W := W) (mild_fn (mild_of_ref hCheck)) h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, refWords_sound hr hCheck hp hL hH hE h⟩
  · exact .inr (.inl ⟨h, refWords_forever hr hCheck hp hL hH hE h⟩)
  · exact .inr (.inr h)

theorem refOut_run {as : List (BitVec 64 × Nat)} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : RefOutEntry M f L c args m0 a0 as) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ OutReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ RunsForever c tenv a0 a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, h2, _⟩ := id hE.1
  rcases Leaf.Agg.all_ways (W := W) (mild_fn (mild_of_ref hCheck)) h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, refOut_sound hr hCheck hp hL hH hE h⟩
  · exact .inr (.inl ⟨h, refOut_forever hr hCheck hp hL hH hE h⟩)
  · exact .inr (.inr h)

end

end A64Leaf.Low

namespace X64Leaf.Low

open A64Leaf (CheckConfig Code TrapEnv initLeafIrState IrEndsInit IrForeverInit IrRunsInit AllLoadedBytesInit)
open Leaf.Agg (hidden)
open Leaf.Lower (mild_fn mildFn)
open X64Leaf.Agg (AggReached OutReached AggEntry OutEntry)

section

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId} {L : Layout}
  {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem mild_of (h : checkLow cfg M r c hint tenv f = .ok ()) : mildFn M f = true := by
  unfold checkLow at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hm; simpa using hm

theorem lowWords_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = false) (hL : L.frame = frameOfHint hint) (hH : L.frame.holes = [])
    (hE : AggEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ AggReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ ForeverStop (leafStop c tenv (retAddr L a0)) a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, h2, _⟩ := hE.head
  rcases Leaf.Agg.all_ways (W := W) (mild_fn (mild_of hCheck)) h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, lowWords_sound hr hCheck hp hL (reg_entry hE hH hp) h⟩
  · exact .inr (.inl ⟨h, lowWords_forever hr hCheck hp hL (reg_entry hE hH hp) h⟩)
  · exact .inr (.inr h)

theorem lowOut_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = true) (hL : L.frame = frameOfHint hint) (hH : L.frame.holes = [])
    (hE : OutEntry M f L c args m0 a0) :
    (∃ x, IrEndsInit W M (initLeafIrState M f args m0) x ∧ OutReached M f L c tenv a0 x) ∨
      (IrForeverInit W M (initLeafIrState M f args m0) ∧ ForeverStop (leafStop c tenv (retAddr L a0)) a0) ∨
      ∃ t, IrRunsInit W M (initLeafIrState M f args m0) t ∧ ¬ AllLoadedBytesInit M t := by
  obtain ⟨_, _, _, h2, _⟩ := hE.1.head
  rcases Leaf.Agg.all_ways (W := W) (mild_fn (mild_of hCheck)) h2 args m0 with ⟨x, h⟩ | h | h
  · exact .inl ⟨x, h, lowOut_sound hr hCheck hp hL hH hE h⟩
  · exact .inr (.inl ⟨h, lowOut_forever hr hCheck hp hL hH hE h⟩)
  · exact .inr (.inr h)

end

end X64Leaf.Low
