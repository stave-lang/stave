import A64Stave.Refine
import IrCode.Eval

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Ir (Val Inst Term Module Block Vid Bid FnId World Frame Dest State Ty Mem Fixed Tables)
open Ir.Code (Names Must Back Spec Post Calls Callee wpAct wpInsts wpTerm wpOpen blockAt At)

section
variable {F : Fixed} {B : Tables} {call call' : Calls}

theorem wpAct_mono (hc : ∀ ty g as m (K K' : Post), (∀ v n, K v n → K' v n) → call ty g as m K → call' ty g as m K') {ty : Option Ty} {m : Mem}
    {K K' : Names → Mem → Prop} (hK : ∀ e m, K e m → K' e m) {e : Names} {r : Option Vid} : ∀ {a : Ir.Act},
    wpAct (call ty) m K e r a → wpAct (call' ty) m K' e r a
  | .val _ _, h => hK _ _ h
  | .call _ _ false, h => hc _ _ _ _ _ _ (fun _ _ => hK _ _) h
  | .call _ _ true, h => h.elim
  | .trap _, h => h.elim
  | .wrong _, h => h.elim
  | .ask _ _, h => h.elim

theorem wpInsts_mono (hc : ∀ ty g as m (K K' : Post), (∀ v n, K v n → K' v n) → call ty g as m K → call' ty g as m K')
    {K K' : Names → Mem → Prop} (hK : ∀ e m, K e m → K' e m) : ∀ (is : List Inst) {e : Names} {m : Mem},
    wpInsts F B call K is e m → wpInsts F B call' K' is e m
  | [], _, _, h => hK _ _ h
  | _ :: is, _, _, h => ⟨h.1, fun fill => wpAct_mono hc (fun _ _ => wpInsts_mono hc hK is) (h.2 fill)⟩

theorem wpTerm_mono {go go' : Bid → List Val → Names → Mem → Prop} (hg : ∀ b as e m, go b as e m → go' b as e m) {Q Q' : Post}
    (hQ : ∀ v m, Q v m → Q' v m) : ∀ (t : Term) {e : Names} {m : Mem}, wpTerm F B go Q t e m → wpTerm F B go' Q' t e m
  | .br _, _, _, h => hg _ _ _ _ h
  | .cbr _ _ _, _, _, h => ⟨fun c => hg _ _ _ _ (h.1 c), fun c => hg _ _ _ _ (h.2 c)⟩
  | .ret _, _, _, h => hQ _ _ h
  | .switch _ _ _, _, _, h => h.elim
  | .unreachable, _, _, h => h.elim

def wpTo (F : Fixed) (B : Tables) (call : Calls) (Q : Post) (bs : List Block) (stop : List Nat) (J : Bid → List Val → Names → Mem → Prop) :
    Nat → Bid → List Val → Names → Mem → Prop
  | 0, b, as, e, m => J b as e m
  | n + 1, b, as, e, m => wpOpen F B call (fun b as e m => bif stop.elem b then J b as e m else wpTo F B call Q bs stop J n b as e m) Q e m as (blockAt bs b)

end

section
variable {W : World} {M : Module} {f : FnId}

def From (W : World) (M : Module) (f : FnId) (Q : Post) (b : Bid) (as : List Val) (e : Names) (m : Mem) : Prop :=
  ∀ d rest, (Aim.must W M d rest Q).Go f b as e m

abbrev Gives (W : World) (M : Module) (f : FnId) (r : Val) (b : Bid) (as : List Val) (e : Names) (m : Mem) : Prop :=
  From W M f (fun v k => v = some r ∧ k = m) b as e m

theorem From.cast {Q : Post} {b : Bid} {as as' : List Val} {e : Names} {m : Mem} (h : From W M f Q b as e m) (ha : as = as') : From W M f Q b as' e m := ha ▸ h

def CalleeE (W : World) (M : Module) (ty : Option Ty) (g : FnId) (as : List Val) (m : Mem) (K : Post) : Prop :=
  (∃ x bs, M.fn? g = some x ∧ x.body = some bs ∧ x.head.fits M.tab.types as ty = true) ∧ (Spec W M g as m K ∨ Endless W M g as m)

def Goes (W : World) (M : Module) (f : FnId) (k : Nat) (b : Bid) (as : List Val) (e : Names) (m : Mem) : Prop :=
  ∀ d rest, (Aim.keeps W M d rest k).Go f b as e m

theorem block_of {bs : Array Block} (hf : M.body? f = some bs) (b : Bid) : M.block? f b = blockAt bs.toList b := by
  unfold Ir.Module.block? blockAt
  rw [hf]
  simp

theorem From.open {Q : Post} {b : Bid} {as : List Val} {e : Names} {m : Mem} {x : Block} (hx : M.block? f b = some x)
    (h : wpInsts W.toFixed M.tab (Callee W M) (wpTerm W.toFixed M.tab (From W M f Q) Q x.term) x.insts.toList (Names.bind x.params as e) m) :
    From W M f Q b as e m := fun d rest =>
  Aim.go_of (Aim.must W M d rest Q) hx (wpInsts_mono (fun _ _ _ _ _ _ hK h => ⟨h.1, .inl (h.2.mono hK)⟩)
    (fun _ _ => wpTerm_mono (fun _ _ _ _ h => h d rest) (fun _ _ h => h) _) _ h)

theorem Goes.open {k : Nat} {b : Bid} {as : List Val} {e : Names} {m : Mem} {x : Block} (hx : M.block? f b = some x)
    (h : wpInsts W.toFixed M.tab (CalleeE W M) (wpTerm W.toFixed M.tab (Goes W M f k) (fun _ _ => False) x.term) x.insts.toList (Names.bind x.params as e) m) :
    Goes W M f (k + 1) b as e m := fun d rest =>
  ⟨x, hx, fun _ ha => (Aim.keeps W M d rest k).block hx ha (wpInsts_mono (fun _ _ _ _ _ _ hK h => ⟨h.1, h.2.imp (·.mono hK) id⟩)
    (fun _ _ => wpTerm_mono (fun _ _ _ _ h => h d rest) (fun _ _ h => h) _) _ h)⟩

theorem Goes.cast {k : Nat} {b : Bid} {as as' : List Val} {e : Names} {m : Mem} (h : Goes W M f k b as e m) (ha : as = as') : Goes W M f k b as' e m := ha ▸ h

theorem Goes.pred {k : Nat} {b : Bid} {as : List Val} {e : Names} {m : Mem} (h : Goes W M f (k + 1) b as e m) : Goes W M f k b as e m := fun d rest =>
  have ⟨x, hx, h⟩ := h d rest
  ⟨x, hx, fun fr ha => (h fr ha).pred⟩

theorem wpOpen_some {F : Fixed} {B : Tables} {call : Calls} {go : Bid → List Val → Names → Mem → Prop} {Q : Post} {e : Names} {m : Mem} {as : List Val}
    {o : Option Block} (h : wpOpen F B call go Q e m as o) : ∃ x, o = some x ∧ wpInsts F B call (wpTerm F B go Q x.term) x.insts.toList (Names.bind x.params as e) m := by
  cases o with
  | none => exact h.elim
  | some x => exact ⟨x, rfl, h⟩

theorem From.run {bs : Array Block} {Q : Post} (hf : M.body? f = some bs) (stop : List Nat) : ∀ (n : Nat) {b : Bid} {as : List Val} {e : Names} {m : Mem},
    wpTo W.toFixed M.tab (Callee W M) Q bs.toList stop (From W M f Q) n b as e m → From W M f Q b as e m
  | 0, _, _, _, _, h => h
  | n + 1, b, _, _, _, h => by
    obtain ⟨x, hx, h⟩ := wpOpen_some h
    refine .open ((block_of hf b).trans hx) (wpInsts_mono (fun _ _ _ _ _ _ hK h => ⟨h.1, h.2.mono hK⟩) (fun _ _ => wpTerm_mono ?_ (fun _ _ h => h) _) _ h)
    intro b as e m h
    cases hs : stop.elem b <;> rw [hs] at h
    · exact From.run hf stop n h
    · exact h

theorem From.steps {bs : Array Block} {Q : Post} {b : Bid} {as : List Val} {e : Names} {m : Mem} (hf : M.body? f = some bs) (stop : List Nat) (n : Nat)
    (h : wpTo W.toFixed M.tab (Callee W M) Q bs.toList stop (From W M f Q) n b as e m) : From W M f Q b as e m := From.run hf stop n h

theorem calleeE_mono (ty : Option Ty) (g : FnId) (as : List Val) (m : Mem) (K K' : Post) (hK : ∀ v n, K v n → K' v n) (h : CalleeE W M ty g as m K) :
    CalleeE W M ty g as m K' := ⟨h.1, h.2.imp (·.mono hK) id⟩

theorem Goes.weak {bs : Array Block} {k : Nat} (hf : M.body? f = some bs) (stop : List Nat) : ∀ (n : Nat) {b : Bid} {as : List Val} {e : Names} {m : Mem},
    wpTo W.toFixed M.tab (CalleeE W M) (fun _ _ => False) bs.toList stop (Goes W M f k) n b as e m → Goes W M f k b as e m
  | 0, _, _, _, _, h => h
  | n + 1, b, _, _, _, h => by
    obtain ⟨x, hx, h⟩ := wpOpen_some h
    refine .pred (.open ((block_of hf b).trans hx) (wpInsts_mono calleeE_mono (fun _ _ => wpTerm_mono ?_ (fun _ _ h => h) _) _ h))
    intro b as e m h
    cases hs : stop.elem b <;> rw [hs] at h
    · exact Goes.weak hf stop n h
    · exact h

theorem Goes.run {bs : Array Block} {k : Nat} (hf : M.body? f = some bs) (stop : List Nat) (n : Nat) {b : Bid} {as : List Val} {e : Names} {m : Mem}
    (h : wpTo W.toFixed M.tab (CalleeE W M) (fun _ _ => False) bs.toList stop (Goes W M f k) (n + 1) b as e m) : Goes W M f (k + 1) b as e m := by
  obtain ⟨x, hx, h⟩ := wpOpen_some h
  refine .open ((block_of hf b).trans hx) (wpInsts_mono calleeE_mono (fun _ _ => wpTerm_mono ?_ (fun _ _ h => h) _) _ h)
  intro b as e m h
  cases hs : stop.elem b <;> rw [hs] at h
  · exact Goes.weak hf stop n h
  · exact h

theorem Goes.steps {bs : Array Block} {k : Nat} {b : Bid} {as : List Val} {e : Names} {m : Mem} (hf : M.body? f = some bs) (stop : List Nat) (n : Nat)
    (h : wpTo W.toFixed M.tab (CalleeE W M) (fun _ _ => False) bs.toList stop (Goes W M f k) n b as e m) : Goes W M f k b as e m := Goes.weak hf stop n h

theorem Goes.zero {b : Bid} {as : List Val} {e : Names} {m : Mem} {x : Block} (hx : M.block? f b = some x) : Goes W M f 0 b as e m :=
  fun _ _ => ⟨x, hx, fun _ _ => trivial⟩

theorem spec_of_from {as : List Val} {m : Mem} {Q : Post} {x : Block} (hx : M.block? f 0 = some x) (hs : Ir.slotLays M.tab.types x = [])
    (hl : x.params.length ≤ as.length) (h : From W M f Q 0 as [] m) : Spec W M f as m Q := by
  have he := enter_of (as := as) (m := m) hx hs hl
  refine ⟨he.1, he.2.1, fun c d fr n rest e => ?_⟩
  obtain ⟨rfl, ha⟩ := he.2.2 c d fr n e
  obtain ⟨y, hy, h⟩ := h d rest
  cases hx.symm.trans hy
  exact h fr ha

theorem endless_of_goes {as : List Val} {m : Mem} {x : Block} (hx : M.block? f 0 = some x) (hs : Ir.slotLays M.tab.types x = [])
    (hl : x.params.length ≤ as.length) (h : ∀ k, Goes W M f k 0 as [] m) : Endless W M f as m := by
  have hn := enter_of (as := as) (m := m) hx hs hl
  refine ⟨hn.1, hn.2.1, fun c d fr n rest e tr t r => ?_⟩
  obtain ⟨rfl, ha⟩ := hn.2.2 c d fr n e
  have hk : ∀ k, Keeps W M k ⟨fr :: rest, n⟩ := fun k => by
    obtain ⟨y, hy, h⟩ := h k d rest
    cases hx.symm.trans hy
    exact h fr ha
  have h1 := runs_of_keeps r hk
  exact ⟨h1.1, (h1.2 1).1, (h1.2 1).2.1⟩

def givesAt (M : Module) (g : FnId) (ty : Option Ty) : Bool := match M.fn? g with
  | some x => Ir.Code.Fn.gives x ty && x.body.isSome
  | none => false

theorem givesAt_fits {g : FnId} {ty : Option Ty} {as : List Val} (h : givesAt M g ty = true)
    (ha : (match M.fn? g with | some x => Ir.takes M.tab.types x.head.params as | none => false) = true) :
    ∃ x bs, M.fn? g = some x ∧ x.body = some bs ∧ x.head.fits M.tab.types as ty = true := by
  unfold givesAt at h
  cases hx : M.fn? g with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h ha
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨h1, bs, h2⟩ := h
    refine ⟨x, bs, rfl, h2, ?_⟩
    unfold Ir.Head.fits
    rw [show Ir.takes M.tab.types x.head.params as = true from ha]
    exact h1

theorem call_of {g : FnId} {ty : Option Ty} {as : List Val} {v : Val} {m : Mem} {K : Post} (h : ∀ m, Spec W M g as m fun v' n => v' = some v ∧ n = m)
    (ha : (match M.fn? g with | some x => Ir.takes M.tab.types x.head.params as | none => false) = true) (hr : givesAt M g ty = true) :
    Callee W M ty g as m K ↔ K (some v) m := by
  unfold Callee
  rw [(h m).iff]
  exact and_iff_right (givesAt_fits hr ha)

theorem callE_of {g : FnId} {ty : Option Ty} {as : List Val} {v : Val} {m : Mem} {K : Post} (h : ∀ m, Spec W M g as m fun v' n => v' = some v ∧ n = m)
    (ha : (match M.fn? g with | some x => Ir.takes M.tab.types x.head.params as | none => false) = true) (hr : givesAt M g ty = true) :
    CalleeE W M ty g as m K ↔ K (some v) m := by
  unfold CalleeE
  rw [(h m).iff]
  exact ⟨fun k => k.2.elim id fun e => (e.not_spec (h m)).elim, fun k => ⟨givesAt_fits hr ha, .inl k⟩⟩

end

end A64Stave
