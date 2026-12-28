import X64Leaf.SlotLow
import X64Leaf.SlotSound
import X64Leaf.LowSound

set_option autoImplicit false

namespace X64Leaf.Slot

open A64Leaf (Code TrapEnv CheckConfig IrEndsInit IrForeverInit initLeafIrState closeFn Span)
open Leaf (spotsOk spots ArgsHeld)
open Leaf.SlotFn (slotFn slot_goal lead seat seats openHead Slotted shut start_of thin)
open Leaf.Seat (seatAll holesOf movedAll Room Placed placed holeOf)
open Leaf.Agg (tame_fn allTame plain flatArgs hidden)
open Agg (AggEntry AggExit AggReached SpotEntry abiOf)

theorem low_core {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {h : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hk : lowCore cfg r c tenv f M h = .ok ()) : CoreOk W M c h tenv f := by
  unfold lowCore at hk
  split at hk
  · rename_i hs
    have hs' : ∀ hd, M.head? f = some hd → flatArgs M.tab.types hd = true ∧ hidden M.tab.types 17 hd = false := by
      intro hd e
      unfold slotHead at hs
      rw [e] at hs
      simpa using hs
    obtain ⟨_, _, _, _, hmi, _⟩ := Low.low_parts hk
    exact ⟨hs', Leaf.Lower.mild_fn hmi, fun hm hE hI => Low.lowWords_sound hr hk (fun hd e => (hs' hd e).2) hm (Low.spot_entry hE) hI,
      fun hm hE hI => Low.lowWords_forever hr hk (fun hd e => (hs' hd e).2) hm (Low.spot_entry hE) hI⟩
  · cases hk

theorem checkSlotsLow_sound {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State} (hr : Leaf.Lower.ranksOf M.tab.types = some r)
    (hCheck : checkSlotsLow cfg M r c hint tenv f = .ok ()) (hm : L.frame = frameOfHint hint) (E : AggEntry M f L c args m0 a0) (B : SlotRoom L m0) :
    ∃ (b : Ir.Block) (os : List Nat) (rs : List Ir.Region),
      M.block? f 0 = some b ∧ rs = spotsOf L (Ir.slotLays M.tab.types b) os ∧
      spotsOk hint.frame.locals (savedAt hint) (Ir.slotLays M.tab.types b) os = true ∧
      (∀ ch : Ir.Choice, ch.slots = Leaf.seats (seatTop L) os →
        Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩) ∧
      (∀ x, IrEndsInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ x →
        SlotReached M f L (holedLayout L (Ir.slotLays M.tab.types b) os) c tenv a0 x) ∧
      (IrForeverInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ →
        ForeverStop (leafStop c tenv (retAddr L a0)) a0) := by
  refine slots_sound (core := lowCore cfg r c tenv f) (fun M1 b h e hk => ?_) hCheck hm E B
  exact low_core (by rw [(slot_goal W e).tab]; exact hr) hk

end X64Leaf.Slot
