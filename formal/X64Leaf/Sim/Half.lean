import X64Leaf.Sym.Half
import X64Leaf.Sim.Narrow
import A64Leaf.BlockSound

set_option autoImplicit false

namespace X64Leaf.Half

open A64Leaf (SymExpr SymCond SymCmp SymEnv evalSymExpr evalSymCond evalSymCmp CanonIntsOk ValRep ValRepAt)
open Narrow (Ints Same)

theorem cmp_same (op : SymCmp) {x x' y y' : BitVec 64} (hx : Same x x') (hy : Same y y') :
    evalSymCmp op .w x y = evalSymCmp op .w x' y' := by
  unfold Same at hx hy
  simp only [evalSymCmp, hx, hy]

theorem load_low (o : Option (BitVec 32)) (s : Bool) (wd : A64.Width) :
    Same ((o.map (fun v => if false = true then A64.State.maskWidth .w (v.signExtend 64) else v.setWidth 64)).getD 0#64)
      ((o.map (fun v => if s = true then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64)).getD 0#64) := by
  unfold Same
  cases o with
  | none => rfl
  | some v =>
    cases s <;> cases wd <;> simp only [Option.map_some, Option.getD_some, A64.State.maskWidth, ite_true,
      Bool.false_eq_true, ite_false] <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      simp [BitVec.getLsbD_setWidth, BitVec.getElem_signExtend, hi, show i < 64 by omega]

theorem low1_ok (ρ : SymEnv) (e : SymExpr) : Same (evalSymExpr ρ (low1 e)) (evalSymExpr ρ e) := by
  refine Eq.trans ?_ (Narrow.lowE_ok ρ e)
  unfold low1
  split
  · rename_i id s wd a h
    rw [h]
    simp only [evalSymExpr, A64Leaf.readMemFromFn]
    exact load_low _ s wd
  · rfl

theorem eval_halfC {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) :
    ∀ c : SymCond, evalSymCond ρ (halfC ci c) = evalSymCond ρ c
  | .cmp op .x a b => by
    unfold halfC
    split
    · rename_i h
      have hw := eval_widen hci op .w a b
      rw [h] at hw
      exact (cmp_same op (low1_ok ρ a) (low1_ok ρ b)).trans hw.symm
    · rfl
  | .cmp op .w a b => cmp_same op (low1_ok ρ a) (low1_ok ρ b)
  | .not c => by simp only [halfC, evalSymCond, eval_halfC hci c]
  | .and a b => by simp only [halfC, eval_andE, evalSymCond, eval_halfC hci a, eval_halfC hci b]
  | .or a b => by simp only [halfC, eval_orE, evalSymCond, eval_halfC hci a, eval_halfC hci b]
  | .tt | .ff | .addOv .. | .subOv .. | .addCarry .. | .subNoBorrow .. | .mulOv .. | .bit .. => rfl

theorem eval_halfX {ρ : SymEnv} {ci : Ints} (hci : CanonIntsOk ρ ci) :
    ∀ e : SymExpr, evalSymExpr ρ (halfX ci e) = evalSymExpr ρ e
  | .bin op wd a b => by simp only [halfX, evalSymExpr, eval_halfX hci a, eval_halfX hci b]
  | .un op wd a => by simp only [halfX, evalSymExpr, eval_halfX hci a]
  | .ite c t f => by simp only [halfX, evalSymExpr, eval_halfC hci c, eval_halfX hci t, eval_halfX hci f]
  | .const _ | .var _ | .extr .. | .load .. => rfl

theorem lowI_ok (ρ : SymEnv) (e : SymExpr) : Same (evalSymExpr ρ (lowI e)) (evalSymExpr ρ e) := by
  refine Eq.trans ?_ (low1_ok ρ e)
  unfold lowI
  split
  · rename_i c t f h
    rw [h]
    simp only [evalSymExpr]
    split
    · exact low1_ok ρ t
    · exact low1_ok ρ f
  · rfl

theorem write_low (ρ : SymEnv) (m : BitVec 64 → Option (BitVec 8)) (mw : A64.MemWidth) (a : BitVec 64) (e : SymExpr) :
    A64Leaf.applyMemWrite m mw a (evalSymExpr ρ (lowW mw e)) = A64Leaf.applyMemWrite m mw a (evalSymExpr ρ e) := by
  cases mw with
  | w =>
    simp only [A64Leaf.applyMemWrite, lowW]
    rw [show (evalSymExpr ρ (lowI e)).setWidth 32 = (evalSymExpr ρ e).setWidth 32 from lowI_ok ρ e]
  | b | h | x => rfl

theorem joined_ok {ρ : SymEnv} {ls : List SymCond} (h : ∀ l ∈ ls, evalSymCond ρ l = true) :
    ∀ l ∈ joined ls, evalSymCond ρ l = true := by
  intro l hl
  unfold joined at hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h l hl
  · obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨b, hb, hl⟩ := List.mem_filterMap.mp hl
    split at hl
    · cases hl
      rw [eval_andE, Bool.and_eq_true]
      exact ⟨h _ ha, h _ hb⟩
    · cases hl

theorem low_mod {k : Nat} (hk : k ≤ 32) {x y : BitVec 64} (h : Same x y) : x.toNat % 2 ^ k = y.toNat % 2 ^ k := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth] at this
  have hd : (2 : Nat) ^ k ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hk
  rw [← Nat.mod_mod_of_dvd x.toNat hd, this, Nat.mod_mod_of_dvd y.toNat hd]

theorem sameLow_sound {T : Ir.Types} {ci : Ints} {ty : Ir.Ty} {a b : SymExpr} {v : Ir.Val} {ρ : SymEnv}
    (hci : CanonIntsOk ρ ci) (h : sameLow T ty a b = true) (hv : ValRep T ty v (evalSymExpr ρ a)) :
    ValRepAt .lowBits T ty v (evalSymExpr ρ b) := by
  have ha : ValRepAt .lowBits T ty v (evalSymExpr ρ a) :=
    A64Leaf.exprsMatch_sound (canonInts := ci) hci (by simp [A64Leaf.exprsMatch]) hv
  unfold sameLow at h
  split at h
  · rename_i s bw hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hs : Same (evalSymExpr ρ a) (evalSymExpr ρ b) :=
      (lowI_ok ρ a).symm.trans ((congrArg (fun e => (evalSymExpr ρ e).setWidth 32) h.2).trans (lowI_ok ρ b))
    unfold ValRepAt at ha ⊢
    rw [hk] at ha ⊢
    cases v <;> try exact False.elim ha
    exact ⟨ha.1, (low_mod h.1 hs).symm.trans ha.2⟩
  · cases h

end X64Leaf.Half
