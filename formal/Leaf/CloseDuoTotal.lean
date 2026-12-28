import Leaf.CloseDuoStart
import Leaf.Sure
import Leaf.CloseOutside

set_option autoImplicit false

namespace Leaf.Duo

open Ir (World Mem Val FnId Choice)
open X64Leaf (calleeSaved)
open Leaf.X

def out : Nat → FnId → Int
  | 0, fn => if fn = 0 then 0 else 1
  | k + 1, fn => if fn = 0 then wrap ((k + 1 : Nat) + out k 1) else out k 0

def Good (z : Int) (m : Mem) (e : Ir.End) : Prop := e = .ret (some (.int z)) m ∨ ∃ m', e = .trap .stackOverflow none m'

theorem wrap_small {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ 64) : wrap z = z := by
  show ((z % ((2 ^ 64 : Nat) : Int)).toNat : Int) = z
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.emod_eq_of_lt h0 h1

theorem one_next {F : Ir.Fixed} {b : Nat} {P : Ir.End → Prop} {s t : Ir.State} (hb : s.frames.length ≤ b)
    (h : ∀ c, Ir.step F duo c s = .next t) (k : Sure F duo b P t) : Sure F duo b P s :=
  .mk hb (fun c s' e => by rw [h c] at e; cases e; exact k) (fun c e' e => by rw [h c] at e; cases e)
    fun c q as r e => by rw [h c] at e; cases e

theorem one_fin {F : Ir.Fixed} {b : Nat} {P : Ir.End → Prop} {s : Ir.State} {e : Ir.End} (hb : s.frames.length ≤ b)
    (h : ∀ c, Ir.step F duo c s = .fin e) (k : P e) : Sure F duo b P s :=
  .mk hb (fun c s' e => by rw [h c] at e; cases e) (fun c e' e => by rw [h c] at e; cases e; exact k)
    fun c q as r e => by rw [h c] at e; cases e

theorem start_slots {g : FnId} (hg : g = 0 ∨ g = 1) {c : Choice} {n : Int} {m : Mem} {s : Ir.State}
    (h : Ir.start duo c g [.int n] m = some s) : s = ⟨[one g 0 0 (env0 n)], m⟩ := by
  have hs : c.slots = [] := by
    cases hc : c.slots with
    | nil => rfl
    | cons x xs =>
      unfold Ir.start Ir.enter at h
      rcases hg with rfl | rfl
      · rw [show duo.block? 0 0 = some isZero from rfl] at h
        dsimp only at h
        rw [show Ir.slotLays duo.tab.types isZero = [] from rfl, hc] at h
        cases h
      · rw [show duo.block? 1 0 = some isZero from rfl] at h
        dsimp only at h
        rw [show Ir.slotLays duo.tab.types isZero = [] from rfl, hc] at h
        cases h
  rcases hg with rfl | rfl
  · rw [start_f n hs] at h; cases h; rfl
  · rw [start_g n hs] at h; cases h; rfl

theorem call_step {F : Ir.Fixed} {fn : FnId} (hf : fn = 0 ∨ fn = 1) {n : Int} {m : Mem} (c : Choice) (hc : c.overflow = false)
    (hn : Ir.start duo c (1 - fn) [.int (wrap (n - 1))] m = none) :
    Ir.step F duo c ⟨[one fn 2 1 (env2 n)], m⟩ = .noChoice := by
  have ht : (Ir.IT.mk false 64).fits (wrap (n - 1)) = true := fits_wrap _
  have hs : ∃ x xs, c.slots = x :: xs := by
    cases hc : c.slots with
    | nil =>
      rcases hf with rfl | rfl
      · rw [show (1 - 0 : FnId) = 1 from rfl, start_g _ hc] at hn; cases hn
      · rw [show (1 - 1 : FnId) = 0 from rfl, start_f _ hc] at hn; cases hn
    | cons x xs => exact ⟨x, xs, rfl⟩
  obtain ⟨x, xs, hs⟩ := hs
  obtain ⟨ov, sl, fi⟩ := c
  cases hc
  cases hs
  have key : ∀ e : Ir.Env, (Ir.IT.mk false 64).fits (e.val 2).toInt = true → e.val 2 = .int (e.val 2).toInt →
      Ir.step F duo ⟨false, x :: xs, fi⟩ ⟨[one fn 2 1 e], m⟩ = .noChoice := by
    intro e h1 h2
    have h3 : ∀ h : Ir.Head, h.params = [0] → h.ret = some 0 → h.fits duo.tab.types [e.val 2] (some 0) = true := by
      intro h h4 h5
      unfold Ir.Head.fits
      rw [h4, h5, h2]
      show ((Ir.IT.mk false 64).fits (e.val 2).toInt && true) && true = true
      rw [h1]; rfl
    rcases hf with rfl | rfl
    · show (if Ir.Head.fits g.head duo.tab.types [e.val 2] (some 0) = true then _ else _) = _
      rw [ite_eq_left (h3 _ rfl rfl)]
      rfl
    · show (if Ir.Head.fits f.head duo.tab.types [e.val 2] (some 0) = true then _ else _) = _
      rw [ite_eq_left (h3 _ rfl rfl)]
      rfl
  refine key _ ?_ ?_ <;> rw [val2]
  · exact ht
  · rfl

theorem sure {F : Ir.Fixed} : ∀ (k : Nat) (fn : FnId) (m : Mem), fn = 0 ∨ fn = 1 → k < 2 ^ 64 →
    Sure F duo (k + 1) (Good (out k fn) m) ⟨[one fn 0 0 (env0 k)], m⟩ := by
  intro k
  induction k with
  | zero =>
    intro fn m hf _
    refine one_next (Nat.le_refl _) (fun c => step_eq fn hf _) (one_next (Nat.le_refl _) (fun c => step_cbr fn hf _) ?_)
    rw [ite_eq_left (show ((0 : Nat) : Int) = 0 from rfl)]
    rcases hf with rfl | rfl
    · exact one_fin (Nat.le_refl _) (fun c => step_ret0 _) (.inl rfl)
    · exact one_fin (Nat.le_refl _) (fun c => step_ret1 _) (.inl rfl)
  | succ k ih =>
    intro fn m hf hk
    have h1 : 1 ≤ k + 1 + 1 := by omega
    refine one_next h1 (fun c => step_eq fn hf _) (one_next h1 (fun c => step_cbr fn hf _) ?_)
    rw [ite_eq_right (by omega)]
    refine one_next h1 (fun c => step_sub fn hf _) ?_
    have hw : wrap (((k + 1 : Nat) : Int) - 1) = k := by
      rw [show ((k + 1 : Nat) : Int) - 1 = k by omega]
      exact wrap_small (by omega) (by omega)
    have hg : 1 - fn = 0 ∨ 1 - fn = 1 := by rcases hf with rfl | rfl <;> decide
    have hcall := fun c : Choice => at_call (F := F) (m := m) fn hf ((k + 1 : Nat) : Int)
    have hrest : ∀ v m', Good (out k (1 - fn)) m (.ret v m') → Sure F duo (k + 1 + 1) (Good (out (k + 1) fn) m)
        ⟨[{ one fn 2 2 (env2 ((k + 1 : Nat) : Int)) with env := Ir.give (env2 ((k + 1 : Nat) : Int)) (.reg 3) v }], m'⟩ := by
      intro v m' h
      rcases h with h | ⟨_, h⟩
      · cases h
        rcases hf with rfl | rfl
        · exact one_next h1 (fun c => step_add _ _) (one_fin h1 (fun c => step_retf _ _) (.inl rfl))
        · exact one_fin h1 (fun c => step_retg _ _) (.inl rfl)
      · cases h
    have hstep : ∀ c, (∃ m', Ir.step F duo c ⟨[one fn 2 1 (env2 ((k + 1 : Nat) : Int))], m⟩ = .fin (.trap .stackOverflow none m')) ∨
        Ir.step F duo c ⟨[one fn 2 1 (env2 ((k + 1 : Nat) : Int))], m⟩ = .noChoice ∨
        Ir.step F duo c ⟨[one fn 2 1 (env2 ((k + 1 : Nat) : Int))], m⟩ =
          .next (lift (.reg 3) [one fn 2 2 (env2 ((k + 1 : Nat) : Int))] ⟨[one (1 - fn) 0 0 (env0 k)], m⟩) := by
      intro c
      cases ho : c.overflow with
      | true => exact .inl ⟨_, (hcall c).over c ho⟩
      | false =>
        cases hs : Ir.start duo c (1 - fn) [.int (wrap (((k + 1 : Nat) : Int) - 1))] m with
        | none => exact .inr (.inl (call_step hf c ho hs))
        | some s0 =>
          have h2 := start_slots hg hs
          rw [hw] at h2
          rw [← h2]
          exact .inr (.inr ((hcall c).go c s0 ho hs))
    have hlift := (ih (1 - fn) m hg (by omega)).lift (P := Good (out (k + 1) fn) m) (d := .reg 3)
      (g := one fn 2 2 (env2 ((k + 1 : Nat) : Int))) (tl := []) (by simp) hrest
      (fun q st m' h => by
        rcases h with h | ⟨m2, h⟩
        · cases h
        · cases h; exact .inr ⟨_, rfl⟩) (fun w h => by rcases h with h | ⟨_, h⟩ <;> cases h)
    refine .mk h1 (fun c s' e => ?_) (fun c e' e => ?_) (fun c q as r e => ?_) <;>
      rcases hstep c with ⟨m', h⟩ | h | h <;> rw [h] at e <;> cases e
    · exact hlift
    · exact .inr ⟨_, rfl⟩

theorem load_le {l : List FnId} : (l.map fun f : FnId => if f = 0 then 32 else 16).sum ≤ 32 * l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    split <;> omega

theorem duo_total {lo hi guard : Nat} {fn : FnId} (hf : fn = 0 ∨ fn = 1) (h1 : 4096 ≤ guard) (h2 : guard ≤ lo)
    (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo) {k : Nat} (hk : k < 2 ^ 64) {s : BitVec 64} (hs : s.toNat % 16 = 8)
    (hl : lo + 32 * (k + 1) + 16 ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) (W : World) :
    ∃ b, Reach (contract (prog lo hi guard) duo) (begin lo hi fn s (BitVec.ofNat 64 k)) b ∧ b.rip = 0#64 ∧
      b.gprs X64.Reg.rax = BitVec.ofInt 64 (out k fn) ∧ sp b = s + 8#64 ∧ ∀ r ∈ calleeSaved, b.gprs r = 0#64 := by
  have hn : (Ir.IT.mk false 64).fits (k : Int) = true := by
    unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi
    simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have e0 : BitVec.ofInt 64 (k : Int) = BitVec.ofNat 64 k := BitVec.ofInt_natCast 64 k
  obtain ⟨c, s0, hst, H⟩ := duo_runs (W := W) (guard := guard) hf h1 h2 h3 h4 hn hs (by omega) hu
  have hs0 := start_slots hf hst
  subst hs0
  have S := sure (F := W.toFixed) k fn Mem.empty hf hk
  rw [e0] at H
  rcases H with ⟨tr, w, _, h, _⟩ | ⟨tr, v, m, b, h5, h6, h7⟩ | ⟨tr, q, st, m, b, h5, h6, h7, _⟩ | ⟨tr, m, b, h5, h6, h7, h8⟩ | ⟨_, _, _, _, _, _, _, h⟩ | ⟨f, _, t, h, _, h1⟩
  · rcases S.ends h with h | ⟨_, h⟩ <;> cases h
  · rcases S.ends h5 with h | ⟨_, h⟩
    · cases h
      cases h6.quiet (fun _ _ _ h => h)
      refine ⟨b, h6, ?_, ?_, h7.sp, fun r hr => ?_⟩
      · have h8 : X64.load64 (stackMem lo hi) s = some b.rip := h7.pc
        rw [stack_ret (by omega) hu h3 fun x hx => Bool.eq_false_iff.mpr fun h => by have := (in_code x).mp h; omega] at h8
        exact (Option.some.inj h8).symm
      · obtain ⟨h, h8, h9⟩ := h7.value
        obtain ⟨h', h10, _, h11⟩ := head_eq hf
        rw [h8] at h10
        cases h10
        rw [h11] at h9
        obtain ⟨w, h12, h13⟩ := (held_scalar (T := types) (t := 0) (read := fun r => some (b.gprs r)) rfl).mp h9
        cases h12
        exact h13.2
      · rw [h7.regs r hr]
        have h9 : r ≠ X64.Reg.rsp ∧ r ≠ X64.Reg.rdi := by revert r; decide
        show (if r = X64.Reg.rsp then s else if r = X64.Reg.rdi then _ else 0#64) = 0#64
        rw [ite_eq_right h9.1, ite_eq_right h9.2]
    · cases h
  · rcases h7.2.2 with ⟨_, h8⟩ | ⟨h8, _⟩ <;> cases h8
  · exfalso
    obtain ⟨t, g, as, d, below, h9, h10, h11⟩ := h5
    have h12 := (S.runs h9).fits
    have h13 : (contract (prog lo hi guard) duo).load (t.frames.map (·.fn)) ≤ 32 * t.frames.length := by
      have := load_le (l := t.frames.map (·.fn))
      rw [List.length_map] at this
      exact this
    have h14 : (contract (prog lo hi guard) duo).own g ≤ 16 := by
      show (if g = 0 then 16 else 8) ≤ 16
      split <;> omega
    omega
  · exact h.elim
  · exact absurd ⟨f, t, h, fun i => (h1 i).1⟩ S.stops

theorem duo_heard {W : World} {lo hi guard : Nat} {H : Type} {Q : Ir.Ask → List Val → X64.State → Prop}
    {K : H → X64.State → Option (Ir.Event × X64.State × H)} (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64)
    (h4 : 0x402000 + guard ≤ lo ∨ hi ≤ 0x401000) :
    ∀ f ∈ [0, 1], Meets ((contract (prog lo hi guard) duo).heard H Q K) W duo f :=
  fun f hf => heard_meets (fun _ _ _ h => h) (duo_meets h1 h2 h3 h4 f hf)

end Leaf.Duo
