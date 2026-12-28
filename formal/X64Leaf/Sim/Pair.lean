import X64Leaf.Sim.Cut
import X64Leaf.Sim.MemBase
import X64Leaf.Sim.Narrow
import X64Leaf.Sim.Half

set_option autoImplicit false

namespace X64Leaf.Sim.Pair

open X64 (MemFn)
open A64Leaf (Code TrapEnv SymExpr SymCond SymEnv SymWrite SymRead SymWriteIr IrSymOutcome evalSymExpr evalSymCond
  applyMemWrite applyByteAt ValRep ValRepAt IrEnvFindRel CanonIntsOk simpConst simpNot simpAnd simpCanon normCond
  condEq unsat writeListsEq readsCovered exprsMatch keyEq goJumpArgs trapKindCode)
open X64Leaf.Pairs
open X64Leaf.Cuts
open X64Leaf.Sim.Cut (at_toNat at_in_frame at_zero resolved)

theorem eval_comm (ρ : SymEnv) {op : A64Leaf.SymBin} (h : commutes op = true) (wd : A64.Width) (a b : SymExpr) :
    evalSymExpr ρ (.bin op wd b a) = evalSymExpr ρ (.bin op wd a b) := by
  cases op with
  | add => simp only [evalSymExpr, A64Leaf.evalSymBin]; exact congrArg _ (BitVec.add_comm _ _)
  | mul => simp only [evalSymExpr, A64Leaf.evalSymBin]; exact congrArg _ (BitVec.mul_comm _ _)
  | and => simp only [evalSymExpr, A64Leaf.evalSymBin]; exact congrArg _ (BitVec.and_comm _ _)
  | or => simp only [evalSymExpr, A64Leaf.evalSymBin]; exact congrArg _ (BitVec.or_comm _ _)
  | xor => simp only [evalSymExpr, A64Leaf.evalSymBin]; exact congrArg _ (BitVec.xor_comm _ _)
  | _ => cases h

theorem eval_swapB (ρ : SymEnv) (op : A64Leaf.SymBin) (wd : A64.Width) (a b : SymExpr) :
    evalSymExpr ρ (swapB op wd a b) = evalSymExpr ρ (.bin op wd a b) := by
  unfold swapB
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact eval_comm ρ h.1 _ _ _
  · rfl

theorem eval_lowBin (ρ : SymEnv) {op : A64Leaf.SymBin} (hop : lowOnly op = true) (a b : SymExpr) :
    evalSymExpr ρ (.bin op .w (low a) (low b)) = evalSymExpr ρ (.bin op .w a b) := by
  have ha := low_ok ρ a
  have hb := low_ok ρ b
  cases op <;> first
    | exact absurd hop (by decide)
    | simp only [evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, ha, hb]

theorem bitwise_low {op : A64Leaf.SymBin} (h : bitwise op = true) : lowOnly op = true := by
  cases op <;> first | rfl | exact absurd h (by decide)

theorem bits_Z32 {op : A64Leaf.SymBin} (hop : bitwise op = true) {a b : BitVec 64} (ha : a.toNat < 2 ^ 32)
    (hb : b.toNat < 2 ^ 32) : A64Leaf.evalSymBin op .w a b = A64Leaf.evalSymBin op .x a b := by
  have h : ∀ v : BitVec 64, v.toNat < 2 ^ 32 → ∀ i, 32 ≤ i → v.getLsbD i = false := fun v hv i hi =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hi))
  cases op <;> first
    | exact absurd hop (by decide)
    | (simp only [A64Leaf.evalSymBin, A64.State.maskWidth]
       apply BitVec.eq_of_getLsbD_eq
       intro i hi
       by_cases hi32 : i < 32
       · simp [BitVec.getLsbD_setWidth, hi, hi32]
       · have h1 := h a ha i (by omega)
         have h2 := h b hb i (by omega)
         rw [BitVec.getLsbD_eq_getElem hi] at h1 h2
         simp [BitVec.getLsbD_setWidth, hi, hi32, h1, h2])

theorem bits_S32 {op : A64Leaf.SymBin} (hop : bitwise op = true) {a b : BitVec 64} (ha : S32 a) (hb : S32 b) :
    A64Leaf.evalSymUn (.sext 32) .x (A64Leaf.evalSymBin op .w a b) = A64Leaf.evalSymBin op .x a b := by
  unfold S32 at ha hb
  generalize a.setWidth 32 = x at ha
  generalize b.setWidth 32 = y at hb
  subst ha hb
  cases op <;> first
    | exact absurd hop (by decide)
    | (simp only [A64Leaf.evalSymBin, A64Leaf.evalSymUn, A64Leaf.sextBv, A64.State.maskWidth]
       apply BitVec.eq_of_getLsbD_eq
       intro i hi
       by_cases hi32 : i < 32
       · simp [BitVec.getElem_signExtend, BitVec.getLsbD_setWidth, hi, hi32]
       · simp [BitVec.getElem_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last, hi, hi32])

theorem eval_binX {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (op : A64Leaf.SymBin)
    (wd : A64.Width) (a b : SymExpr) : evalSymExpr ρ (binX ci op wd a b) = evalSymExpr ρ (.bin op wd a b) := by
  unfold binX
  split
  · rename_i h
    rw [eval_swapB, eval_lowBin ρ h.2, h.1]
  split
  · rename_i h
    obtain ⟨rfl, hop, ha, hb⟩ := h
    rw [eval_swapB, eval_lowBin ρ (bitwise_low hop)]
    simp only [evalSymExpr]
    exact bits_Z32 hop (isZ32_sound hci a ha) (isZ32_sound hci b hb)
  split
  · rename_i h
    obtain ⟨rfl, hop, ha, hb⟩ := h
    have h := bits_S32 hop (isS32_sound hci a ha) (isS32_sound hci b hb)
    simp only [evalSymExpr]
    rw [eval_swapB, eval_lowBin ρ (bitwise_low hop)]
    simp only [evalSymExpr]
    exact h
  · exact eval_swapB ρ op wd a b

theorem and_keep {x y c : BitVec 64} (h : ∀ i, i < 64 → c.getLsbD i = true → x.getLsbD i = y.getLsbD i)
    (wd : A64.Width) : A64Leaf.evalSymBin .and wd x c = A64Leaf.evalSymBin .and wd y c := by
  have e : x &&& c = y &&& c := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    cases hc : c.getLsbD i with
    | false => rw [Bool.and_false, Bool.and_false]
    | true => rw [h i hi hc]
  cases wd with
  | x => exact e
  | w =>
    simp only [A64Leaf.evalSymBin, A64.State.maskWidth]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have ei := congrArg (fun v => v.getLsbD i) e
    simp only [BitVec.getLsbD_and] at ei
    by_cases h32 : i < 32
    · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, h32, decide_true, Bool.true_and, ei]
    · simp only [BitVec.getLsbD_setWidth, h32, decide_false, Bool.false_and, Bool.and_false]

theorem eval_keepBits (ρ : SymEnv) (op : A64Leaf.SymBin) (wd : A64.Width) (a b : SymExpr) :
    evalSymExpr ρ (.bin op wd (keepBits op a b) b) = evalSymExpr ρ (.bin op wd a b) := by
  unfold keepBits
  split
  · rename_i k e c
    split
    · rename_i hc
      simp only [evalSymExpr]
      refine and_keep (fun i hi hci => ?_) wd
      have hik : i < k := by
        refine Nat.lt_of_not_le (fun hle => ?_)
        have : c.getLsbD i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) hle))
        rw [this] at hci; cases hci
      simp only [A64Leaf.evalSymUn, A64Leaf.zextBv, A64.State.maskWidth]
      split
      · rfl
      · simp only [BitVec.getLsbD_setWidth, hi, hik, decide_true, Bool.true_and]
    · rfl
  · rfl

theorem zero_low {v : BitVec 64} (h : v.toNat < 2 ^ 32) : (v == 0#64) = (v.setWidth 32 == (0#64).setWidth 32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e; rw [e]
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

theorem eval_cmpX (ρ : SymEnv) (c : SymCond) : evalSymCond ρ (cmpX c) = evalSymCond ρ c := by
  have hlt : ∀ a b, (evalSymExpr ρ (.bin .sub .w a b)).toNat < 2 ^ 32 := fun a b => by
    simp only [evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth]
    omega
  unfold cmpX
  split
  · rename_i a b v
    split
    · rename_i hv
      subst hv
      exact (zero_low (hlt a b)).symm
    · rfl
  · rename_i a b v
    split
    · rename_i hv
      subst hv
      exact congrArg (!·) (zero_low (hlt a b)).symm
    · rfl
  · rfl

theorem eval_lowC (ρ : SymEnv) : ∀ c : SymCond, evalSymCond ρ (lowC c) = evalSymCond ρ c
  | .cmp op .w a b => by
    simp only [lowC, evalSymCond, A64Leaf.evalSymCmp, low_ok ρ a, low_ok ρ b]
  | .addOv .w a b => by simp only [lowC, evalSymCond, A64Leaf.evalAddOv, low_ok ρ a, low_ok ρ b]
  | .subOv .w a b => by simp only [lowC, evalSymCond, A64Leaf.evalSubOv, low_ok ρ a, low_ok ρ b]
  | .addCarry .w a b => by simp only [lowC, evalSymCond, A64Leaf.evalAddCarry, low_ok ρ a, low_ok ρ b]
  | .subNoBorrow .w a b => by simp only [lowC, evalSymCond, A64Leaf.evalSubNoBorrow, low_ok ρ a, low_ok ρ b]
  | .not c => by simp only [lowC, evalSymCond, eval_lowC ρ c]
  | .and a b => by simp only [lowC, evalSymCond, eval_lowC ρ a, eval_lowC ρ b]
  | .or a b => by simp only [lowC, evalSymCond, eval_lowC ρ a, eval_lowC ρ b]
  | .tt | .ff | .cmp _ .x _ _ | .addOv .x _ _ | .subOv .x _ _ | .addCarry .x _ _ | .subNoBorrow .x _ _ => rfl
  | .mulOv .. | .bit .. => rfl

theorem eval_orderC (ρ : SymEnv) (c : SymCond) : evalSymCond ρ (orderC c) = evalSymCond ρ c := by
  unfold orderC
  split
  · split
    · rfl
    · rename_i wd a b _
      cases wd <;> exact BEq.comm
  · split
    · rfl
    · rename_i wd a b _
      cases wd <;> exact congrArg (!·) BEq.comm
  · split
    · rfl
    · rename_i wd a b _
      cases wd <;> simp only [evalSymCond, A64Leaf.evalAddOv]
      · rw [BitVec.add_comm, Int.add_comm]
      · rw [BitVec.add_comm, Int.add_comm]
  · split
    · rfl
    · rename_i wd a b _
      cases wd <;> simp only [evalSymCond, A64Leaf.evalAddCarry]
      · rw [Nat.add_comm]
      · rw [Nat.add_comm]
  · split
    · rfl
    · rename_i s bits a b _
      simp only [evalSymCond, A64Leaf.evalMulOv]
      rw [Int.mul_comm]
  · rfl

theorem eval_orderAll (ρ : SymEnv) : ∀ c : SymCond, evalSymCond ρ (orderAll c) = evalSymCond ρ c
  | .not c => by simp only [orderAll, evalSymCond, eval_orderAll ρ c]
  | .and a b => by simp only [orderAll, evalSymCond, eval_orderAll ρ a, eval_orderAll ρ b]
  | .or a b => by simp only [orderAll, evalSymCond, eval_orderAll ρ a, eval_orderAll ρ b]
  | .tt | .ff | .cmp .. | .addOv .. | .subOv .. | .addCarry .. | .subNoBorrow .. | .mulOv .. | .bit .. =>
    eval_orderC ρ _

theorem eval_settle {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (c : SymCond) :
    evalSymCond ρ (settle ci c) = evalSymCond ρ c := by
  unfold settle
  rw [eval_orderAll, eval_lowC, eval_tidy hci]

theorem eval_unX {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (op : A64Leaf.SymUn)
    (wd : A64.Width) (a : SymExpr) : evalSymExpr ρ (unX ci op wd a) = evalSymExpr ρ (.un op wd a) := by
  unfold unX
  split
  · rename_i c x y
    cases h : evalSymCond ρ c <;> simp [evalSymExpr, h, A64Leaf.eval_simpConst]
  · split
    · rename_i h
      obtain ⟨rfl, hz⟩ := h
      have hlt := isZ32_sound hci a hz
      have hv : ((evalSymExpr ρ a).setWidth 32).setWidth 64 = evalSymExpr ρ a := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth]
        omega
      cases wd <;> simp [evalSymExpr, A64Leaf.evalSymUn, A64Leaf.zextBv, A64.State.maskWidth, hv]
    · rw [A64Leaf.eval_simpCanon ρ ci hci, eval_extNorm]
      simp only [evalSymExpr]

theorem eval_normU {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (op : A64Leaf.SymUn)
    (wd : A64.Width) (a : SymExpr) : evalSymExpr ρ (normU ci op wd a) = evalSymExpr ρ (.un op wd a) := by
  rw [← eval_dropZ hci op wd a]
  unfold normU
  split
  · rename_i h; rw [h]; exact eval_unX hci _ _ _
  · rfl

def sumVal (ρ : SymEnv) (ts : List SymExpr) : BitVec 64 := ts.foldr (fun e v => evalSymExpr ρ e + v) 0#64

theorem sum_append (ρ : SymEnv) : ∀ a b : List SymExpr, sumVal ρ (a ++ b) = sumVal ρ a + sumVal ρ b
  | [], b => (BitVec.zero_add _).symm
  | x :: a, b => by
    show evalSymExpr ρ x + sumVal ρ (a ++ b) = evalSymExpr ρ x + sumVal ρ a + sumVal ρ b
    rw [sum_append ρ a b, BitVec.add_assoc]

theorem terms_ok (ρ : SymEnv) (e : SymExpr) : evalSymExpr ρ e = sumVal ρ (termsOf e).1 + (termsOf e).2 := by
  fun_induction termsOf e with
  | case1 a b iha ihb =>
    show evalSymExpr ρ a + evalSymExpr ρ b = _
    rw [sum_append, iha, ihb]
    ac_rfl
  | case2 v => exact (BitVec.zero_add v).symm
  | case3 e _ _ =>
    show _ = evalSymExpr ρ e + 0#64 + 0#64
    rw [BitVec.add_zero, BitVec.add_zero]

theorem place_ok (ρ : SymEnv) (e : SymExpr) : ∀ r : List SymExpr, sumVal ρ (place e r) = evalSymExpr ρ e + sumVal ρ r
  | [] => rfl
  | x :: r => by
    unfold place
    split
    · rfl
    · show evalSymExpr ρ x + sumVal ρ (place e r) = evalSymExpr ρ e + (evalSymExpr ρ x + sumVal ρ r)
      rw [place_ok ρ e r]
      ac_rfl

theorem sort_ok (ρ : SymEnv) : ∀ r : List SymExpr, sumVal ρ (r.foldr place []) = sumVal ρ r
  | [] => rfl
  | x :: r => by
    show sumVal ρ (place x (r.foldr place [])) = evalSymExpr ρ x + sumVal ρ r
    rw [place_ok, sort_ok ρ r]

theorem join_ok (ρ : SymEnv) (c : BitVec 64) : ∀ r : List SymExpr, evalSymExpr ρ (joinSum c r) = sumVal ρ r + c
  | [] => (BitVec.zero_add c).symm
  | [e] => by
    unfold joinSum
    split
    · rename_i h
      rw [h]
      show evalSymExpr ρ e = evalSymExpr ρ e + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]
    · show evalSymExpr ρ e + c = evalSymExpr ρ e + 0#64 + c
      rw [BitVec.add_zero]
  | e :: x :: r => by
    show evalSymExpr ρ e + evalSymExpr ρ (joinSum c (x :: r)) = evalSymExpr ρ e + sumVal ρ (x :: r) + c
    rw [join_ok ρ c (x :: r), BitVec.add_assoc]

theorem eval_sumX (ρ : SymEnv) (e : SymExpr) : evalSymExpr ρ (sumX e) = evalSymExpr ρ e := by
  unfold sumX
  rw [join_ok, sort_ok, ← terms_ok]

mutual

theorem eval_canonX {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) :
    ∀ e : SymExpr, evalSymExpr ρ (canonX ci e) = evalSymExpr ρ e
  | .const _ => rfl
  | .var _ => rfl
  | .bin op wd a b => by
    simp only [canonX]
    rw [eval_flipX, eval_binX hci, eval_keepBits]
    simp only [evalSymExpr, eval_canonX hci a, eval_canonX hci b]
  | .un op wd a => by
    simp only [canonX]
    rw [eval_normU hci]
    simp only [evalSymExpr, eval_canonX hci a]
  | .extr wd a b lsb => by simp only [canonX, evalSymExpr, eval_canonX hci a, eval_canonX hci b]
  | .ite c t f => by
    simp only [canonX, eval_flipX, evalSymExpr, eval_settle hci, eval_canonC hci c, eval_canonX hci t, eval_canonX hci f]
  | .load mid mw s wd a => by simp only [canonX, eval_loadNorm, evalSymExpr, eval_sumX, eval_canonX hci a]

theorem eval_canonC {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) :
    ∀ c : SymCond, evalSymCond ρ (canonC ci c) = evalSymCond ρ c
  | .tt => rfl
  | .ff => rfl
  | .cmp op wd a b => by simp only [canonC, eval_orderC, eval_cmpX, evalSymCond, eval_canonX hci a, eval_canonX hci b]
  | .addOv wd a b => by simp only [canonC, eval_orderC, evalSymCond, eval_canonX hci a, eval_canonX hci b]
  | .subOv wd a b => by simp only [canonC, evalSymCond, eval_canonX hci a, eval_canonX hci b]
  | .addCarry wd a b => by simp only [canonC, eval_orderC, evalSymCond, eval_canonX hci a, eval_canonX hci b]
  | .subNoBorrow wd a b => by simp only [canonC, evalSymCond, eval_canonX hci a, eval_canonX hci b]
  | .mulOv s bits a b => by simp only [canonC, eval_orderC, evalSymCond, eval_canonX hci a, eval_canonX hci b]
  | .bit wd e idx => by simp only [canonC, evalSymCond, eval_canonX hci e]
  | .not c => by simp only [canonC, evalSymCond, eval_canonC hci c]
  | .and a b => by simp only [canonC, evalSymCond, eval_canonC hci a, eval_canonC hci b]
  | .or a b => by simp only [canonC, evalSymCond, eval_canonC hci a, eval_canonC hci b]

end

theorem eval_plain {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (plainE ci e) = evalSymExpr ρ e := by
  unfold plainE
  rw [Half.eval_halfX hci, A64Leaf.eval_simpConst, eval_canonX hci, Narrow.eval_narrowX hci, A64Leaf.eval_simpConst]

theorem sub_neg (wd : A64.Width) (a c : BitVec 64) :
    A64Leaf.evalSymBin .sub wd a c = A64Leaf.evalSymBin .add wd a (negC wd c) := by
  cases wd
  · apply BitVec.eq_of_toNat_eq
    simp only [A64Leaf.evalSymBin, negC, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_neg]
    omega
  · simp only [A64Leaf.evalSymBin, negC, A64.State.maskWidth]
    rw [BitVec.sub_eq_add_neg]

theorem eval_addC (ρ : SymEnv) (wd : A64.Width) (a : SymExpr) (c : BitVec 64) :
    evalSymExpr ρ (addC wd a c) = evalSymExpr ρ (.bin .add wd a (.const c)) := by
  unfold addC
  split
  · rename_i a d
    show evalSymExpr ρ a + (d + c) = evalSymExpr ρ a + d + c
    rw [BitVec.add_assoc]
  · rename_i d a _
    show evalSymExpr ρ a + (d + c) = d + evalSymExpr ρ a + c
    ac_rfl
  · rfl

mutual

theorem eval_plusX (ρ : SymEnv) : ∀ e : SymExpr, evalSymExpr ρ (plusX e) = evalSymExpr ρ e
  | .const _ | .var _ => rfl
  | .bin op wd a b => by
    unfold plusX
    split
    · rename_i heq; cases heq
      rw [eval_addC]
      simp only [evalSymExpr, eval_plusX ρ a, sub_neg]
    · rename_i heq; cases heq
      simp only [evalSymExpr, eval_plusX ρ a, eval_plusX ρ b]
    all_goals (rename_i heq; cases heq)
  | .un op wd a => by simp only [plusX, evalSymExpr, eval_plusX ρ a]
  | .extr wd a b lsb => by simp only [plusX, evalSymExpr, eval_plusX ρ a, eval_plusX ρ b]
  | .ite c t f => by simp only [plusX, evalSymExpr, eval_plusC ρ c, eval_plusX ρ t, eval_plusX ρ f]
  | .load mid mw s wd a => by simp only [plusX, evalSymExpr, eval_plusX ρ a]

theorem eval_plusC (ρ : SymEnv) : ∀ c : SymCond, evalSymCond ρ (plusC c) = evalSymCond ρ c
  | .tt | .ff => rfl
  | .cmp op wd a b => by simp only [plusC, evalSymCond, eval_plusX ρ a, eval_plusX ρ b]
  | .addOv wd a b => by simp only [plusC, evalSymCond, eval_plusX ρ a, eval_plusX ρ b]
  | .subOv wd a b => by simp only [plusC, evalSymCond, eval_plusX ρ a, eval_plusX ρ b]
  | .addCarry wd a b => by simp only [plusC, evalSymCond, eval_plusX ρ a, eval_plusX ρ b]
  | .subNoBorrow wd a b => by simp only [plusC, evalSymCond, eval_plusX ρ a, eval_plusX ρ b]
  | .mulOv s bits a b => by simp only [plusC, evalSymCond, eval_plusX ρ a, eval_plusX ρ b]
  | .bit wd e idx => by cases wd <;> simp only [plusC, evalSymCond, eval_plusX ρ e]
  | .not c => by simp only [plusC, evalSymCond, eval_plusC ρ c]
  | .and a b => by simp only [plusC, evalSymCond, eval_plusC ρ a, eval_plusC ρ b]
  | .or a b => by simp only [plusC, evalSymCond, eval_plusC ρ a, eval_plusC ρ b]

end

theorem eval_plus {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (plusE ci e) = evalSymExpr ρ e := by
  unfold plusE
  rw [A64Leaf.eval_simpConst, eval_canonX hci, eval_plusX, eval_plain hci]

theorem ne_one_zero {ρ : SymEnv} {wd : A64.Width} {b : SymCond} :
    evalSymCond ρ (.cmp .ne wd (.ite b (.const 1#64) (.const 0#64)) (.const 0#64)) = evalSymCond ρ b := by
  cases wd <;> cases h : evalSymCond ρ b <;> simp [evalSymCond, A64Leaf.evalSymCmp, evalSymExpr, h]

theorem eq_one_zero {ρ : SymEnv} {wd : A64.Width} {b : SymCond} :
    evalSymCond ρ (.cmp .eq wd (.ite b (.const 1#64) (.const 0#64)) (.const 0#64)) = !evalSymCond ρ b := by
  cases wd <;> cases h : evalSymCond ρ b <;> simp [evalSymCond, A64Leaf.evalSymCmp, evalSymExpr, h]

theorem lits_ok {ρ : SymEnv} : ∀ (n : Nat) (c : SymCond), evalSymCond ρ c = true →
    ∀ l ∈ litsOf n c, evalSymCond ρ l = true
  | 0, c, h, l, hl => by
    simp only [litsOf, List.mem_singleton] at hl
    rw [hl]; exact h
  | n + 1, c, h, l, hl => by
    rw [← A64Leaf.eval_normCond] at h
    unfold litsOf at hl
    split at hl
    · rename_i a b hc
      rw [hc] at h
      simp only [evalSymCond, Bool.and_eq_true] at h
      rcases List.mem_append.mp hl with hl | hl
      · exact lits_ok n a h.1 l hl
      · exact lits_ok n b h.2 l hl
    · rename_i a b hc
      rw [hc] at h
      simp only [evalSymCond, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      rcases List.mem_append.mp hl with hl | hl
      · exact lits_ok n _ (by rw [A64Leaf.eval_simpNot, h.1]; rfl) l hl
      · exact lits_ok n _ (by rw [A64Leaf.eval_simpNot, h.2]; rfl) l hl
    · rename_i a hc
      rw [hc] at h
      simp only [evalSymCond, Bool.not_not] at h
      exact lits_ok n a h l hl
    · rename_i wd b hc
      rw [hc, ne_one_zero] at h
      exact lits_ok n b h l hl
    · rename_i wd b hc
      rw [hc, eq_one_zero] at h
      exact lits_ok n _ (by rw [A64Leaf.eval_simpNot]; exact h) l hl
    · simp only [List.mem_singleton] at hl
      rw [hl]; exact h

theorem kills_ok {ρ : SymEnv} {a b : SymCond} (h : kills a b = true) (ha : evalSymCond ρ a = true) :
    evalSymCond ρ b = false := by
  unfold kills at h
  split at h
  · rename_i e v op wd w e'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    have hv : evalSymExpr ρ e = v := by simpa [evalSymCond, A64Leaf.evalSymCmp, evalSymExpr] using ha
    simp only [evalSymCond, evalSymExpr, hv, h]
  · rename_i e v op wd e' w _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    have hv : evalSymExpr ρ e = v := by simpa [evalSymCond, A64Leaf.evalSymCmp, evalSymExpr] using ha
    simp only [evalSymCond, evalSymExpr, hv, h]
  · rename_i e v op w e'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    have hv : Narrow.Same (evalSymExpr ρ e) v := beq_iff_eq.mp ha
    simp only [evalSymCond, evalSymExpr]
    exact (Half.cmp_same op rfl hv).trans h
  · rename_i e v op e' w _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    have hv : Narrow.Same (evalSymExpr ρ e) v := beq_iff_eq.mp ha
    simp only [evalSymCond, evalSymExpr]
    exact (Half.cmp_same op hv rfl).trans h
  · cases h

theorem clash_ok {ρ : SymEnv} {ls : List SymCond} (h : ∀ l ∈ ls, evalSymCond ρ l = true) : clash ls = false := by
  cases hc : clash ls with
  | false => rfl
  | true =>
    exfalso
    unfold clash at hc
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨a, ha, (hf | ⟨b, hb, he⟩) | ⟨b, hb, hk⟩⟩ := hc
    · have := h a ha; rw [hf] at this; cases this
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      have := A64Leaf.condEq_sound _ _ he ρ
      rw [A64Leaf.eval_simpNot, h a ha, h b' hb'] at this
      cases this
    · have := kills_ok hk (h a ha)
      rw [h b hb] at this
      cases this

theorem choice_ok {ρ : SymEnv} : ∀ {ls : List SymCond} {a b : SymCond} {r : List SymCond},
    choice ls = some (a, b, r) → (∀ l ∈ ls, evalSymCond ρ l = true) →
      (∀ l ∈ r, evalSymCond ρ l = true) ∧ (evalSymCond ρ a = true ∨ evalSymCond ρ b = true)
  | [], _, _, _, h, _ => by cases h
  | c :: ls, a, b, r, h, hall => by
    have hc := hall c (List.mem_cons_self ..)
    have hr := fun l hl => hall l (List.mem_cons_of_mem _ hl)
    unfold choice at h
    split at h
    · cases h
    · rename_i heq
      cases heq; cases h
      simp only [evalSymCond, Bool.or_eq_true] at hc
      exact ⟨hr, hc⟩
    · rename_i heq
      cases heq; cases h
      simp only [evalSymCond, Bool.not_eq_true', Bool.and_eq_false_iff] at hc
      refine ⟨hr, ?_⟩
      rw [A64Leaf.eval_simpNot, A64Leaf.eval_simpNot]
      rcases hc with hc | hc
      · exact .inl (by rw [hc]; rfl)
      · exact .inr (by rw [hc]; rfl)
    · rename_i heq
      cases heq
      split at h
      · rename_i hs
        cases h
        obtain ⟨h1, h2⟩ := choice_ok hs hr
        refine ⟨fun l hl => ?_, h2⟩
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hc
        · exact h1 l hl
      · cases h

theorem refute_ok {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) : ∀ (n : Nat)
    {ls : List SymCond}, (∀ l ∈ ls, evalSymCond ρ l = true) → refute ci n ls = false
  | 0, _, h => by
    unfold refute
    rw [clash_ok h, Range.clash_ok hci h]; rfl
  | n + 1, ls, h => by
    unfold refute
    rw [clash_ok h, Bool.false_or]
    split
    · rename_i a b r hs
      obtain ⟨hr, hab⟩ := choice_ok hs h
      have side : ∀ c, evalSymCond ρ c = true → refute ci n (litsOf 64 c ++ r) = false := fun c hc =>
        refute_ok hci n (fun l hl => (List.mem_append.mp hl).elim (lits_ok 64 c hc l) (hr l))
      rcases hab with ha | hb
      · rw [side a ha]; rfl
      · rw [side b hb, Bool.and_false]
    · exact Range.clash_ok hci h

theorem lits_both {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) {a b : SymCond}
    (ha : evalSymCond ρ a = true) (hb : evalSymCond ρ b = true) : ∀ l ∈ litsBoth ci a b, evalSymCond ρ l = true := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact lits_ok _ _ (by rw [eval_settle hci, eval_canonC hci, Narrow.eval_narrowC hci]; exact ha) l hl
  · exact lits_ok _ _ (by rw [eval_settle hci, eval_canonC hci, Narrow.eval_narrowC hci]; exact hb) l hl

theorem apart_ok {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) {a b : SymCond}
    (ha : evalSymCond ρ a = true) (hb : evalSymCond ρ b = true) : apart ci a b = false := by
  unfold apart
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
  refine ⟨⟨⟨?_, refute_ok hci 5 (lits_both hci ha hb)⟩, refute_ok (ρ := ρ) hci 5 (fun l hl => ?_)⟩,
    refute_ok (ρ := ρ) hci 5 (Half.joined_ok (fun l hl => ?_))⟩
  · cases hu : unsat (normCond (simpAnd a b)) with
    | false => rfl
    | true =>
      have := A64Leaf.unsat_sound _ hu ρ
      rw [A64Leaf.eval_normCond, A64Leaf.eval_simpAnd, ha, hb] at this
      cases this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    unfold plusL
    rw [eval_settle hci, eval_canonC hci, eval_plusC]
    exact lits_both hci ha hb x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    rw [Half.eval_halfC hci]
    exact lits_both hci ha hb x hx

structure LogFacts (fr : Frame) (ci : List (Nat × Bool × Nat)) (ao : Outcome) (io : IrSymOutcome) : Prop where
  writes : writeListsEq (ao.state.writes.map (plainWrite ci)) (io.writes.map (plainWrite ci)) = true
  reads : readsCovered (ao.state.reads.map (plainRead ci)) (io.reads.map (plainRead ci)) = true
  frame : ∀ w ∈ ao.state.writes, writeInFrame fr w = true

theorem logs_facts {fr : Frame} {ci : List (Nat × Bool × Nat)} {blk : Ir.Bid} {ao : Outcome} {io : IrSymOutcome}
    (h : checkLogs fr ci blk ao io = .ok ()) : LogFacts fr ci ao io := by
  unfold checkLogs at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  refine ⟨by simpa using h1, by simpa using h2, ?_⟩
  have : ao.state.writes.all (writeInFrame fr) = true := by simpa using h3
  exact List.all_eq_true.mp this

theorem pair_facts {M : Ir.Module} {f : Ir.FnId} {fr : Frame} {cuts : List CutSpec} {ci : List (Nat × Bool × Nat)}
    {blk : Ir.Bid} {ao : Outcome} {io : IrSymOutcome} {ρ : SymEnv} {rr : X64.Reg} (h : checkMatchPair rr M f fr cuts ci blk ao io = .ok ())
    (hci : CanonIntsOk ρ ci) (ha : evalSymCond ρ ao.cond = true) (hi : evalSymCond ρ io.cond = true)
    (hne : io.end_ ≠ .unreachable) : LogFacts fr ci ao io ∧ checkEnds rr M f fr cuts ci blk ao io = .ok () := by
  unfold checkMatchPair at h
  rw [apart_ok hci ha hi] at h
  simp only [Bool.false_eq_true, ite_false, hne] at h
  split at h
  · cases h
  · rename_i hl
    exact ⟨logs_facts hl, h⟩

theorem ir_length_map (ci : List (Nat × Bool × Nat)) (ws : List SymWrite) :
    SymWriteIr (ws.map (plainWrite ci)) = (SymWriteIr ws).map (plainWrite ci) := by
  unfold SymWriteIr
  rw [List.filter_map]
  rfl

theorem ir_all {ws : List SymWrite} (h : ∀ w ∈ ws, w.space = .irMem) : SymWriteIr ws = ws :=
  List.filter_eq_self.mpr (fun x hx => beq_iff_eq.mpr (h x hx))

theorem count_eq {ρ : SymEnv} {fr : Frame} {ci : List (Nat × Bool × Nat)} {ao : Outcome} {io : IrSymOutcome}
    (F : LogFacts fr ci ao io) (hall : ∀ w ∈ io.writes, w.space = .irMem) :
    irCount ao.state.writes = io.writes.length := by
  have h := (A64Leaf.writeListsEq_spec (ρ := ρ) F.writes).1
  rw [ir_length_map, ir_length_map, List.length_map, List.length_map, ir_all hall] at h
  exact h

theorem write_same {ρ : SymEnv} {m : MemFn} {mw1 mw2 : A64.MemWidth} {a1 a2 : BitVec 64} {v1 v2 : SymExpr}
    (ha : a1 = a2) (hm : mw1 = mw2) (hv : A64Leaf.writeValEq mw1 v1 v2 = true) :
    applyMemWrite m mw1 a1 (evalSymExpr ρ v1) = applyMemWrite m mw2 a2 (evalSymExpr ρ v2) := by
  subst hm; subst ha
  have hveq := A64Leaf.writeValEq_eval_eq ρ mw1 v1 v2 hv
  cases mw1 <;> simp only [applyMemWrite] <;> rw [hveq]

theorem ir_write_ok {X : Ctx} {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} {ao : Outcome} {io : IrSymOutcome}
    {m' : Ir.Mem} (F : LogFacts X.fr ci ao io) (hci : CanonIntsOk ρ ci) (hF : IrFacts X.L X.c ρ io m')
    {w : SymWrite} {ws pre : List SymWrite} (hs : ao.state.writes = pre ++ w :: ws) (hw : w.space = .irMem) :
    IrWriteOk X ρ w (irCount ws) := by
  have hsfx : ∃ pfx, SymWriteIr (ao.state.writes.map (plainWrite ci)) =
      pfx ++ (plainWrite ci w :: SymWriteIr (ws.map (plainWrite ci))) := by
    refine ⟨SymWriteIr (pre.map (plainWrite ci)), ?_⟩
    rw [hs, List.map_append, List.map_cons]
    simp only [SymWriteIr, List.filter_append]
    rw [List.filter_cons_of_pos (by simp [plainWrite, hw])]
  obtain ⟨hm, ha, hmw, hv⟩ := A64Leaf.symWriteIr_next_eq (ρ := ρ) F.writes (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hF.all y hy) hsfx
  have hk : (SymWriteIr (ws.map (plainWrite ci))).length = irCount ws := by
    rw [ir_length_map, List.length_map]; rfl
  simp only [hk, List.length_map, List.getElem_map] at hm ha hmw hv
  have hlt : irCount ws < io.writes.length := hm
  have ha' : evalSymExpr ρ w.addr = evalSymExpr ρ (io.writes[io.writes.length - 1 - irCount ws]).addr := by
    simp only [plainWrite, eval_sumX, eval_plain hci] at ha; exact ha
  have hmw' : w.mw = (io.writes[io.writes.length - 1 - irCount ws]).mw := hmw
  obtain ⟨hstep, hfr, hmap, _⟩ := hF.step
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have h1 := hstep _ hlt
    simp only at h1
    rw [h1]
    have h2 := write_same (ρ := ρ) (m := ρ.memAt (irCount ws)) ha' hmw' hv
    simp only [plainWrite, Half.write_low, eval_sumX, eval_plain hci] at h2
    exact h2.symm
  · intro j hj
    rw [ha']; exact hmap _ hlt j (by rw [← hmw']; exact hj)
  · intro j hj
    rw [ha']; exact hfr _ hlt j (by rw [← hmw']; exact hj)
  · intro j hj i hi
    rw [ha']; exact hF.code _ (List.getElem_mem _) j (by rw [← hmw']; exact hj) i hi

theorem frame_off_eval {ρ : SymEnv} {L : Layout} {e : SymExpr} {rel : Int} (he : ρ.vars entryVar = L.entrySp)
    (h : frameOff e = some rel) : evalSymExpr ρ e = L.at rel := by
  have := A64Leaf.isConstSpDelta_eval_eq (ρ := ρ) h
  rw [this, he]; rfl

theorem frame_write_ok {X : Ctx} {ρ : SymEnv} (hL : X.L.Ok X.c) (he : ρ.vars entryVar = X.L.entrySp)
    {w : SymWrite} (hw : w.space = .frame) (h : writeInFrame X.fr w = true) :
    X.L.frameSpan.contains (evalSymExpr ρ w.addr) w.mw.bytes = true := by
  unfold writeInFrame at h
  rw [hw] at h
  simp only at h
  split at h
  · rename_i rel hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [frame_off_eval he hr]
    exact at_in_frame hL h.1.1 h.1.2 h.2
  · cases h

theorem pair_logs : PairLogs := by
  intro X cuts ci blk ao io ρ m' hX hck ha hi hne hci he hF
  obtain ⟨F, _⟩ := pair_facts hck hci ha hi hne
  refine ⟨?_, ?_⟩
  · have key : ∀ (ws pre : List SymWrite), ao.state.writes = pre ++ ws → WritesOk X ρ ws := by
      intro ws
      induction ws with
      | nil => intro _ _; trivial
      | cons w ws ih =>
        intro pre hs
        refine ⟨ih (pre ++ [w]) (by simp [hs]), ?_⟩
        have hin : w ∈ ao.state.writes := by rw [hs]; simp
        cases hsp : w.space with
        | irMem => exact ir_write_ok F hci hF hs hsp
        | frame => exact frame_write_ok hX.layout he hsp (F.frame w hin)
    exact key ao.state.writes [] rfl
  · intro r hr
    obtain ⟨ir, hir, hid, ha', hmw⟩ := A64Leaf.readsCovered_mem (ρ := ρ) F.reads (List.mem_map_of_mem hr)
    obtain ⟨ir', hir', rfl⟩ := List.mem_map.mp hir
    simp only [plainRead, eval_sumX, eval_plain hci] at hid ha' hmw
    constructor
    · intro j hj
      rw [ha', hid]; exact hF.step.2.2.2.1 ir' hir' j (by rw [← hmw]; exact hj)
    · intro j hj
      rw [ha']; exact hF.reads ir' hir' j (by rw [← hmw]; exact hj)

theorem region_out {L : Layout} {m : Ir.Mem} (hok : m.Ok) (hd : DisjointMem L m) {r : Ir.Region} (hr : r ∈ m.live)
    {i : Nat} (hi : i < r.size) : L.frameSpan.contains (r.base + BitVec.ofNat 64 i) 1 = false := by
  cases h : L.frameSpan.contains (r.base + BitVec.ofNat 64 i) 1 with
  | false => rfl
  | true =>
    have hf := hok.fits r hr
    have h1 := A64Leaf.region_contains hf hi
    exact absurd rfl (A64Leaf.span_disjoint_ne (hd r hr).1 h1 h)

theorem mem_rel_of {L : Layout} {c : Code} {m : Ir.Mem} {g g' : MemFn} (hok : m.Ok) (hd : DisjointMem L m)
    (ht : A64Leaf.CodeMatchesText c m) (hag : MemAgree m g)
    (hcode : CodeLoaded c g') (hfm : FrameMapped L g')
    (hoff : ∀ x, L.frameSpan.contains x 1 = false → g' x = g x) (hth : m.thread = L.thread) : MemRel L c m g' := by
  refine ⟨hok, hd, hcode, ht, hfm, ?_, hth⟩
  intro r hr i hi
  have := hag r hr i hi
  simp only at this ⊢
  rw [hoff _ (region_out hok hd hr hi)]
  exact this

theorem code_out {L : Layout} {c : Code} (hL : L.Ok c) {i : Nat} (hi : i < c.size) :
    L.frameSpan.contains (c.base + BitVec.ofNat 64 i) 1 = false := by
  cases h : L.frameSpan.contains (c.base + BitVec.ofNat 64 i) 1 with
  | false => rfl
  | true =>
    have hf := hL.codeFits
    rw [hL.code] at hf
    unfold A64Leaf.Span.fits64 at hf
    simp only [decide_eq_true_eq] at hf
    have h1 : L.codeSpan.contains (c.base + BitVec.ofNat 64 i) 1 = true := by
      rw [hL.code]
      refine A64Leaf.Span.contains_byte (n := c.size) ?_ hi
      unfold A64Leaf.Span.contains
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hf, rfl⟩
    exact absurd rfl (A64Leaf.span_disjoint_ne hL.codeFrame h1 h)

theorem store_eq (m : MemFn) (wd : X64.Width) (a v : BitVec 64) : X64.storeRaw m wd a v = applyMemWrite m (mwOf wd) a v := by
  cases wd <;> rfl

theorem apply_some {m : MemFn} {mw : A64.MemWidth} {a v x : BitVec 64} (h : ∃ b, m x = some b) :
    ∃ b, applyMemWrite m mw a v x = some b := by
  by_cases hx : ∃ j : Nat, j < mw.bytes ∧ x = a + BitVec.ofNat 64 j
  · obtain ⟨j, hj, rfl⟩ := hx
    exact ⟨_, A64Leaf.applyMemWrite_byte_at m mw a v j hj⟩
  · rw [A64Leaf.writeMem_mem_other m mw a v x (fun j hj he => hx ⟨j, hj, he⟩)]
    exact h

theorem load32_congr {m1 m2 : MemFn} {a : BitVec 64} (h : ∀ j : Nat, j < 4 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    X64.load32 m1 a = X64.load32 m2 a := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0 h1 h2 h3
  unfold X64.load32
  rw [h0, h1, h2, h3]

theorem load64_congr {m1 m2 : MemFn} {a : BitVec 64} (h : ∀ j : Nat, j < 8 → m1 (a + BitVec.ofNat 64 j) = m2 (a + BitVec.ofNat 64 j)) :
    X64.load64 m1 a = X64.load64 m2 a := by
  have h1 : X64.load32 m1 a = X64.load32 m2 a := load32_congr (fun j hj => h j (by omega))
  have h2 : X64.load32 m1 (a + 4#64) = X64.load32 m2 (a + 4#64) := load32_congr (fun j hj => by
    have e : a + 4#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (4 + j) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [e]
    exact h (4 + j) (by omega))
  unfold X64.load64
  rw [h1, h2]

theorem is_var {ρ : SymEnv} {e : SymExpr} {v : Nat} (h : isVar e v = true) : evalSymExpr ρ e = ρ.vars v := by
  have h := beq_iff_eq.mp h
  rw [← A64Leaf.eval_simpConst ρ e, h]; rfl

structure Here (X : Ctx) (ρ : SymEnv) (base : MemFn) (ss : SymState) (m' : Ir.Mem) (a : X64.State) : Prop where
  env : BlockEnv X ρ base
  mach : MachRel ρ base ss a
  log : LogOk X ρ ss
  mem : MemRel X.L X.c m' a.mem

theorem frame_ok_parts {fr : Frame} (h : fr.ok = true) :
    fr.locals ≤ 2 ^ 30 ∧ ∀ p ∈ fr.saved, p.1 ∈ savable ∧ 8 ≤ p.2 ∧ p.2 ≤ fr.locals := by
  simp only [Frame.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, fun p hp => ⟨by simpa using (h.1.1.2 p hp).1.1.1, (h.1.1.2 p hp).1.1.2, (h.1.1.2 p hp).1.2⟩⟩

theorem slot_holds {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hM : MemGoal) (H : Here X ρ base ss m' a) {rel : Int} {v : Nat} (h : slotHolds ss rel v = true) :
    X64.load64 a.mem (X.L.at rel) = some (ρ.vars v) := by
  unfold slotHolds at h
  split at h
  · rename_i e he
    have := hM.known X ρ base ss a rel .q e H.env H.log H.mach he
    rw [is_var h] at this
    exact this
  · cases h

theorem saved_here {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hM : MemGoal) (H : Here X ρ base ss m' a) (h : savedOk X.fr ss = true) : SavedOk X.L X.a0 a := by
  unfold savedOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hs : ∀ r ∈ savable, r ∈ calleeSaved := fun r hr => List.mem_cons_of_mem _ hr
  have hfp := (frame_ok_parts H.env.layout.frame).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := slot_holds hM H h1
    rw [at_zero, H.env.ret] at this
    exact this
  · have := slot_holds hM H h2
    rw [H.env.orig _ List.mem_cons_self] at this
    exact this
  · rw [H.mach.regs, frame_off_eval H.env.entry (beq_iff_eq.mp h3)]
  · intro p hp
    have := slot_holds hM H (h4 p hp)
    rw [H.env.orig _ (hs _ (hfp p hp).1)] at this
    exact this
  · intro r hr hn
    rcases h5 r hr with h | h
    · exact absurd h hn
    · rw [H.mach.regs, is_var h, H.env.orig r (hs r hr)]

theorem in_body {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (H : Here X ρ base ss m' a) (h : inBody X.fr ss = true) : a.gprs X64.Reg.rsp = X.L.at X.L.frame.bodySp := by
  rw [H.mach.regs, frame_off_eval H.env.entry (beq_iff_eq.mp h)]

theorem same_e {T : Ir.Types} {ci : List (Nat × Bool × Nat)} {ty : Ir.Ty} {mode : A64Leaf.RepMode} {irE e : SymExpr}
    {v : Ir.Val} {ρ : SymEnv} (hci : CanonIntsOk ρ ci) (h : sameE T ci ty mode irE e = true)
    (hv : ValRep T ty v (evalSymExpr ρ irE)) : ValRepAt mode T ty v (evalSymExpr ρ e) := by
  unfold sameE at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨rfl, h⟩
  · exact A64Leaf.exprsMatch_sound hci h hv
  · have := A64Leaf.exprsMatch_sound hci h (v := v) (by rw [eval_plain hci]; exact hv)
    rw [eval_plain hci] at this
    exact this
  · have := A64Leaf.exprsMatch_sound hci h (v := v) (by rw [eval_plus hci]; exact hv)
    rw [eval_plus hci] at this
    exact this
  · have := Half.sameLow_sound hci h (v := v) (by rw [eval_plain hci]; exact hv)
    rw [eval_plain hci] at this
    exact this

theorem eval_pick {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} {path : SymCond} (hci : CanonIntsOk ρ ci)
    (hp : evalSymCond ρ path = true) : ∀ e : SymExpr, evalSymExpr ρ (pickE ci path e) = evalSymExpr ρ e
  | .const _ | .var _ => rfl
  | .bin op wd a b => by simp only [pickE, evalSymExpr, eval_pick hci hp a, eval_pick hci hp b]
  | .un op wd a => by simp only [pickE, evalSymExpr, eval_pick hci hp a]
  | .extr wd a b lsb => by simp only [pickE, evalSymExpr, eval_pick hci hp a, eval_pick hci hp b]
  | .load mid mw s wd a => by simp only [pickE, evalSymExpr, eval_pick hci hp a]
  | .ite c t f => by
    unfold pickE
    split
    · rename_i h
      have hc : evalSymCond ρ c = false := by
        cases hv : evalSymCond ρ c with
        | false => rfl
        | true => rw [apart_ok hci hp hv] at h; cases h
      rw [eval_pick hci hp f]
      simp only [evalSymExpr, hc, Bool.false_eq_true, ite_false]
    · split
      · rename_i h
        have hc : evalSymCond ρ c = true := by
          cases hv : evalSymCond ρ c with
          | true => rfl
          | false => rw [apart_ok hci hp (by rw [A64Leaf.eval_simpNot, hv]; rfl)] at h; cases h
        rw [eval_pick hci hp t]
        simp only [evalSymExpr, hc, ite_true]
      · simp only [evalSymExpr, eval_pick hci hp t, eval_pick hci hp f]

theorem roofE_ok {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    ((evalSymExpr ρ e).toNat : Int) ≤ roofE ci e := by
  have h := Range.hi_ok hci (os := []) (fun _ h => by cases h) 3 (Range.keyOf ci false .x e)
  rw [Range.keyOf_val hci] at h
  exact h

theorem eval_slim {ρ : SymEnv} {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) :
    ∀ e : SymExpr, evalSymExpr ρ (slimE ci e) = evalSymExpr ρ e := by
  intro e
  fun_induction slimE ci e with
  | case1 a b h iha ihb =>
    have h1 := roofE_ok hci (slimE ci a)
    have h2 := roofE_ok hci (slimE ci b)
    rw [iha] at h1
    rw [ihb] at h2
    show A64Leaf.evalSymBin .add .w (evalSymExpr ρ (slimE ci a)) (evalSymExpr ρ (slimE ci b)) =
      A64Leaf.evalSymBin .add .x (evalSymExpr ρ a) (evalSymExpr ρ b)
    rw [iha, ihb]
    generalize evalSymExpr ρ a = x at h1 ⊢
    generalize evalSymExpr ρ b = y at h2 ⊢
    apply BitVec.eq_of_toNat_eq
    simp only [A64Leaf.evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  | case2 a b h iha ihb => simp only [evalSymExpr, iha, ihb]
  | case3 op wd a b h iha ihb => simp only [evalSymExpr, iha, ihb]
  | case4 k a h iha =>
    have h1 := roofE_ok hci (slimE ci a)
    rw [iha] at h1
    rw [iha]
    show evalSymExpr ρ a = A64Leaf.zextBv k (evalSymExpr ρ a)
    generalize evalSymExpr ρ a = x at h1 ⊢
    unfold A64Leaf.zextBv
    split
    · rfl
    · have h2 : x.toNat < 2 ^ k := by omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt x.isLt]
  | case5 k a h iha => simp only [evalSymExpr, iha]
  | case6 op wd a h iha => simp only [evalSymExpr, iha]
  | case7 wd a b lsb iha ihb => simp only [evalSymExpr, iha, ihb]
  | case8 c t f iha ihb => simp only [evalSymExpr, iha, ihb]
  | case9 mid mw s wd a iha => simp only [evalSymExpr, iha]
  | case10 v => rfl
  | case11 id => rfl

theorem same_p {T : Ir.Types} {ci : List (Nat × Bool × Nat)} {path : SymCond} {ty : Ir.Ty} {mode : A64Leaf.RepMode} {irE e : SymExpr}
    {v : Ir.Val} {ρ : SymEnv} (hci : CanonIntsOk ρ ci) (hp : evalSymCond ρ path = true) (h : sameP T ci path ty mode irE e = true)
    (hv : ValRep T ty v (evalSymExpr ρ irE)) : ValRepAt mode T ty v (evalSymExpr ρ e) := by
  unfold sameP at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact same_e hci h hv
    · have := same_e hci h (v := v) (by rw [eval_pick hci hp]; exact hv)
      rw [eval_pick hci hp] at this
      exact this
  · have := same_e hci h (v := v) (by rw [eval_slim hci, eval_pick hci hp]; exact hv)
    rw [eval_slim hci, eval_pick hci hp] at this
    exact this

theorem place_here {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hM : MemGoal) (H : Here X ρ base ss m' a) {p : CutPlace} {e : SymExpr} (h : symPlace ss p = some e) :
    readPlace X.L a p = some (evalSymExpr ρ e) := by
  cases p with
  | reg r => cases h; simp only [readPlace, H.mach.regs]
  | const v => cases h; rfl
  | addr rel =>
    cases h
    unfold readPlace slotE
    rw [A64Leaf.eval_simpConst]
    simp only [evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, H.env.entry, Layout.at]
  | slot below wd => exact hM.known X ρ base ss a _ wd e H.env H.log H.mach h
  | arg off wd => exact hM.known X ρ base ss a _ wd e H.env H.log H.mach h

theorem bind_here {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hM : MemGoal) (H : Here X ρ base ss m' a) {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci)
    {path : SymCond} (hp : evalSymCond ρ path = true)
    {args : List (Ir.Vid × Ir.Ty × SymExpr)} {e : Ir.Env} (he : IrEnvFindRel X.T ρ e args) {b : CutBinding}
    (h : bindOk X.T ci path ss args b = true) : BindingHolds X.T X.L a e b := by
  unfold bindOk at h
  split at h
  · rename_i p x hf hx
    simp only [Bool.and_eq_true] at h
    obtain ⟨v, hv, hr⟩ := he b.vid p hf
    exact ⟨v, _, hv, place_here hM H hx, A64Leaf.keyEq_valRepAt h.1 (same_p hci hp h.2 hr)⟩
  · cases h

theorem find_of_args {T : Ir.Types} {ρ : SymEnv} {e : Ir.Env} {args : List (Ir.Vid × Ir.Ty × SymExpr)}
    (h : ∀ p ∈ args, ∃ v, e[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2)) : IrEnvFindRel T ρ e args := by
  intro vid p hf
  obtain ⟨v, hv, hr⟩ := h p (List.mem_of_find?_eq_some hf)
  have : p.1 = vid := by simpa using List.find?_some hf
  exact ⟨v, by rw [← this]; exact hv, hr⟩

def Landed (W : Ir.World) (M : Ir.Module) (f : Ir.FnId) (goals : List CutSpec) (ρ : SymEnv) (s : Ir.State) (m : Ir.Mem) :
    Landing → Prop
  | .dead => Dead W M s
  | .ret val => ∃ v, RetVal M f ρ val v ∧ StopsWith W M s (.ret v m)
  | .trap k site => StopsWith W M s (.trap k site m)
  | .block cs args => cs ∈ goals ∧ ∃ e, Through W M s (initState f cs.blk e m) ∧ IrEnvFindRel M.tab.types ρ e args

theorem landed_through {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {goals : List CutSpec} {ρ : SymEnv} {m : Ir.Mem}
    {s s' : Ir.State} (h : ∀ t, Through W M s' t → Through W M s t) {l : Landing}
    (hl : Landed W M f goals ρ s' m l) : Landed W M f goals ρ s m l := by
  cases l with
  | dead => obtain ⟨t, w, ht, hs⟩ := hl; exact ⟨t, w, h t ht, hs⟩
  | ret val => obtain ⟨v, hv, t, ht, hs⟩ := hl; exact ⟨v, hv, t, h t ht, hs⟩
  | trap k site => obtain ⟨t, ht, hs⟩ := hl; exact ⟨t, h t ht, hs⟩
  | block cs args => obtain ⟨hg, e, ht, he⟩ := hl; exact ⟨hg, e, h _ ht, he⟩

theorem step_empty {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid} {e : Ir.Env} {m : Ir.Mem} {b : Ir.Block}
    (hb : M.block? f blk = some b) (hi : b.insts.toList = []) (ch : Ir.Choice) :
    Ir.step W.toFixed M ch (initState f blk e m) = Ir.stepTerm W.toFixed M ⟨f, blk, 0, e, [], .none⟩ [] m b.term :=
  A64Leaf.step_term_eq hb (by rw [hi]; rfl)

theorem end_val {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid} {e : Ir.Env} {m : Ir.Mem} {b : Ir.Block}
    {goals : List CutSpec} {ρ : SymEnv} {args : List (Ir.Vid × Ir.Ty × SymExpr)} {o : Option Ir.Opnd} {l : Landing}
    (hb : M.block? f blk = some b) (hi : b.insts.toList = []) (ht : b.term = .ret o)
    (he : IrEnvFindRel M.tab.types ρ e args) (h : endVal M f args o = some l) :
    Landed W M f goals ρ (initState f blk e m) m l := by
  have hst : ∀ ch, Ir.step W.toFixed M ch (initState f blk e m) =
      .fin (.ret (o.map (Ir.opnd W.toFixed M.tab e)) m) := fun ch => by
    rw [step_empty hb hi, ht]
    simp only [Ir.stepTerm, A64Leaf.mem_close_nil]
  unfold endVal at h
  split at h
  · rename_i hr
    cases h
    exact ⟨none, ⟨hr.symm, trivial⟩, _, .here _, hst⟩
  · rename_i o rty hr
    split at h
    · rename_i arg ha
      split at h
      · rename_i hm
        cases h
        refine ⟨some _, ⟨hr.symm, ?_⟩, _, .here _, hst⟩
        have := A64Leaf.argMatchesTy_sound (A64Leaf.irOpndSym_sound_find (F := W.toFixed) he ha) hm
        simp only [A64Leaf.eval_simpConst]
        exact this
      · cases h
    · cases h
  · cases h

theorem step_panic {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {blk : Ir.Bid} {e : Ir.Env} {m : Ir.Mem} {b : Ir.Block}
    {i : Ir.Inst} {rest : List Ir.Inst} {k : Ir.TrapKind}
    (hb : M.block? f blk = some b) (hi : b.insts.toList = i :: rest) (hk : i.op = .panic k) (ch : Ir.Choice) :
    Ir.step W.toFixed M ch (initState f blk e m) = .fin (.trap k i.site m) := by
  have hp : M.tab.types.param (.panic k) (i.ty.getD 0)
      (i.tys.map (fun u => match u with | some u => M.tab.types.key u | none => .int true .w64)) = false := by
    simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar]
  unfold initState
  rw [A64Leaf.step_inst_eq hb (by rw [hi]; rfl) (by rw [hk]; exact nofun), hk]
  dsimp only [Ir.stepAct, Ir.act]
  rw [ite_eq_right (by intro h; exact absurd (hp.symm.trans h) Bool.false_ne_true)]

theorem walk_ok {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {goals : List CutSpec} {ρ : SymEnv} {m : Ir.Mem} :
    ∀ (n : Nat) (blk : Ir.Bid) (args : List (Ir.Vid × Ir.Ty × SymExpr)) (e : Ir.Env) (l : Landing),
      walk M f goals n blk args = some l → IrEnvFindRel M.tab.types ρ e args →
      Landed W M f goals ρ (initState f blk e m) m l := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h _; cases h
  | succ n ih =>
    intro blk args e l h he
    unfold walk at h
    split at h
    · rename_i cs hg
      cases h
      have hb : cs.blk = blk := by simpa using List.find?_some hg
      exact ⟨List.mem_of_find?_eq_some hg, e, by rw [hb]; exact .here _, he⟩
    split at h
    · cases h
    rename_i b hb
    split at h
    · rename_i i rest hi
      split at h
      · rename_i k hk
        cases h
        exact ⟨_, .here _, step_panic hb hi hk⟩
      · cases h
    rename_i hi
    split at h
    · rename_i ht
      cases h
      exact ⟨_, .unreachable, .here _, fun ch => by rw [step_empty hb hi, ht]; rfl⟩
    · rename_i o ht
      exact end_val hb hi ht he h
    · rename_i t ht
      split at h
      · cases h
      rename_i tb htb
      split at h
      case isFalse => cases h
      rename_i hc
      split at h
      case h_2 => cases h
      rename_i xs hgo
      have hargs := (A64Leaf.goJumpArgs_sound_find (F := W.toFixed) he hc.1 hc.2 hgo).2
      have hstep : ∀ ch, Ir.step W.toFixed M ch (initState f blk e m) =
          .next (initState f t.blk (Ir.bind tb.params (t.args.map (Ir.opnd W.toFixed M.tab e)) e) m) := by
        intro ch
        rw [step_empty hb hi, ht]
        simp only [Ir.stepTerm, Ir.jump, htb, initState]
      exact landed_through (fun _ hs => .more hstep hs) (ih t.blk xs _ l h (find_of_args hargs))
    · cases h

theorem implied_ok {T : Ir.Types} {ρ : SymEnv} {e : Ir.Env} {ci : List (Nat × Bool × Nat)} {path φ : SymCond}
    {args : List (Ir.Vid × Ir.Ty × SymExpr)} (hci : CanonIntsOk ρ ci) (hp : evalSymCond ρ path = true)
    (he : IrEnvFindRel T ρ e args) (h : implied ci path args φ = true) : evalSymCond (A64Leaf.factEnv e) φ = true := by
  unfold implied at h
  split at h
  · rename_i ψ hψ
    cases hv : evalSymCond ρ ψ with
    | true => rw [← A64Leaf.Facts.overC_ok he φ ψ hψ]; exact hv
    | false => rw [apart_ok hci hp (by rw [A64Leaf.eval_simpNot, hv]; rfl)] at h; cases h
  · cases h

theorem cut_facts {T : Ir.Types} {fr : Frame} {ci : List (Nat × Bool × Nat)} {blk : Ir.Bid} {ss : SymState}
    {path : SymCond} {cs : CutSpec} {args : List (Ir.Vid × Ir.Ty × SymExpr)}
    (h : checkCut T fr ci blk ss path cs args = .ok ()) :
    inBody fr ss = true ∧ savedOk fr ss = true ∧ (∀ b ∈ cs.bindings, bindOk T ci path ss args b = true) ∧
      ∀ φ ∈ cs.facts, implied ci path args φ = true := by
  unfold checkCut at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · rename_i h3
    split at h
    case isFalse => cases h
    rename_i h4
    refine ⟨by simpa using h1, by simpa using h2, fun b hb => ?_, fun φ hφ => List.all_eq_true.mp h4 φ hφ⟩
    simpa using List.find?_eq_none.mp h3 b hb
  · cases h

theorem cut_here {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hM : MemGoal) (H : Here X ρ base ss m' a) {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci) {blk : Ir.Bid}
    {args : List (Ir.Vid × Ir.Ty × SymExpr)} {e : Ir.Env} (he : IrEnvFindRel X.T ρ e args) {cs : CutSpec}
    {path : SymCond} (hp : evalSymCond ρ path = true)
    (h : checkCut X.T X.fr ci blk ss path cs args = .ok ()) (hpc : a.rip = cs.pc) (h0 : cs.blk ≠ 0) :
    CutRelX64 X.T X.L X.c X.f cs X.a0 (initState X.f cs.blk e m') a := by
  obtain ⟨h1, h2, h3, h4⟩ := cut_facts h
  refine ⟨H.env.layout, ⟨e, rfl, fun b hb => bind_here hM H hci hp he (h3 b hb)⟩, fun fr hfr φ hφ => ?_, hpc, H.mem,
    fun h => absurd h h0, fun _ => ⟨in_body H h1, saved_here hM H h2⟩, H.mach.fs.trans H.env.thread⟩
  rw [List.mem_singleton.mp hfr]
  exact implied_ok hci hp he (h4 φ hφ)

theorem goals_mem {cuts : List CutSpec} {ae : OutcomeEnd} {cs : CutSpec} (h : cs ∈ goalsOf cuts ae) :
    ∃ cs0, ae = .atCut cs0 ∧ cs ∈ cuts ∧ cs.pc = cs0.pc ∧ cs.blk ≠ 0 := by
  unfold goalsOf at h
  split at h
  · rename_i cs0
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
    exact ⟨cs0, rfl, h1, h2.1, h2.2⟩
  · cases h

theorem ret_here {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hX : LeafOk X) (H : Here X ρ base ss m' a) {ci : List (Nat × Bool × Nat)} (hci : CanonIntsOk ρ ci)
    {blk : Ir.Bid} {path : SymCond} (hp : evalSymCond ρ path = true) {val : Option (Ir.Ty × SymExpr)} {v : Option Ir.Val}
    (h : checkRet X.rr X.M X.f ci blk ss path val = .ok ()) (hpc : a.rip = X.ret) (hv : RetVal X.M X.f ρ val v) :
    ExitAtX64 X.rr X.M X.f X.L X.c X.a0 v m' a := by
  unfold checkRet at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  have h2 : frameOff (ss.regs X64.Reg.rsp) = some 8 := by simpa using h2
  have h3 : ∀ r ∈ calleeSaved, isVar (ss.regs r) (origVar r) = true := by
    intro r hr
    have : calleeSaved.all (fun r => isVar (ss.regs r) (origVar r)) = true := by simpa using h3
    exact List.all_eq_true.mp this r hr
  obtain ⟨hd, hhd⟩ : ∃ hd, X.M.head? X.f = some hd := by
    cases hh : X.M.head? X.f with
    | none => rw [hh] at h1; simp at h1
    | some hd => exact ⟨hd, rfl⟩
  refine ⟨hpc, ?_, ?_, H.mem, ⟨hd, hhd, ?_⟩, H.mach.fs.trans H.env.thread⟩
  · rw [H.mach.regs, frame_off_eval H.env.entry h2, hX.sp]; rfl
  · intro r hr
    rw [H.mach.regs, is_var (h3 r hr), H.env.orig r hr]
  · obtain ⟨hty, hval⟩ := hv
    rw [hhd] at hty
    simp only [Option.bind_some] at hty
    rw [← hty]
    cases val with
    | none =>
      cases v with
      | none => trivial
      | some _ => exact hval
    | some p =>
      cases v with
      | none => exact hval
      | some y =>
        simp only at h hval ⊢
        split at h
        · rename_i hs
          rw [H.mach.regs]
          exact same_p hci hp hs hval
        · cases h

theorem low_mapped {L : Layout} {c : Code} {g : MemFn} (hL : L.Ok c) (hf : FrameMapped L g) {a : BitVec 64}
    (ha : a = L.at L.frame.bodySp) : X64.mapped g (a - 8#64) 8 = true := by
  unfold X64.mapped
  rw [List.all_eq_true]
  intro i hi
  have hi := List.mem_range.mp hi
  have hs := hL.size
  have hb := hL.base
  have ht := hL.top
  have h1 := at_toNat hL (rel := L.frame.bodySp) (by simp only [Frame.low, Frame.bodySp]; omega)
    (by simp only [Frame.bodySp, Frame.high]; omega)
  rw [← ha] at h1
  simp only [Frame.bytes, Frame.bodySp] at hs h1
  obtain ⟨b, h⟩ := hf (8 + i) (by omega)
  rw [show a - 8#64 + BitVec.ofNat 64 i = L.frameSpan.base + BitVec.ofNat 64 (8 + i) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega, h]
  rfl

theorem call_mem {L : Layout} {c : Code} {m : Ir.Mem} {g : MemFn} (hL : L.Ok c) (H : MemRel L c m g)
    {a v : BitVec 64} (ha : a = L.at L.frame.bodySp) :
    MemRel L c m (X64.storeRaw g .q (a - 8#64) v) ∧
    ∀ rel : Int, L.frame.bodySp ≤ rel → rel ≤ 0 →
      X64.load64 (X64.storeRaw g .q (a - 8#64) v) (L.at rel) = X64.load64 g (L.at rel) := by
  have hs := hL.size
  have hb := hL.base
  have ht := hL.top
  have hal := hL.frameFits
  have h1 := at_toNat hL (rel := L.frame.bodySp) (by simp only [Frame.low, Frame.bodySp]; omega)
    (by simp only [Frame.bodySp, Frame.high]; omega)
  rw [← ha] at h1
  simp only [Frame.bytes, Frame.bodySp] at hs h1
  rw [store_eq]
  constructor
  · have hoff : ∀ x, L.frameSpan.contains x 1 = false → applyMemWrite g (mwOf .q) (a - 8#64) v x = g x := by
      intro x hx
      refine A64Leaf.writeMem_mem_other g _ _ v x (fun j hj he => ?_)
      change j < 8 at hj
      have : L.frameSpan.contains x 1 = true := by
        rw [he]
        have e : (a - 8#64 + BitVec.ofNat 64 j).toNat = L.frameSpan.base.toNat + (8 + j) := by
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          omega
        unfold A64Leaf.Span.contains
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [e]
        refine ⟨by omega, by omega, ?_⟩
        rw [hL.holes]
        refine List.all_eq_true.mpr fun p hp => ?_
        have := frame_ok_holes hL.frame hp
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      rw [this] at hx; cases hx
    refine mem_rel_of H.ok H.disjoint H.text H.agree ?_ (fun i hi => apply_some (H.frame i hi)) hoff H.thread
    intro i hi
    rw [hoff _ (code_out hL hi)]
    exact H.code i hi
  · intro rel hr1 hr2
    refine load64_congr (fun j hj => A64Leaf.writeMem_mem_other g _ _ v _ (fun i hi he => ?_))
    change i < 8 at hi
    have h2 := at_toNat hL (rel := rel) (by simp only [Frame.low, Frame.bodySp] at *; omega) (by simp only [Frame.high]; omega)
    have := congrArg BitVec.toNat he
    simp only [Frame.bodySp] at hr1
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    omega

theorem trap_here {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {m' : Ir.Mem} {a : X64.State}
    (hM : MemGoal) (H : Here X ρ base ss m' a) {blk : Ir.Bid} {stub : TrapStub} {k : Ir.TrapKind} {site : Option Nat}
    (h : checkTrap X.fr blk ss stub k site = .ok ()) :
    X64.mapped a.mem (a.gprs X64.Reg.rsp - 8#64) 8 = true ∧
      ∀ t, StubEnd X a stub t → TrapRelX64 X.tenv X.L X.c X.a0 k site m' t := by
  unfold checkTrap at h
  split at h
  · cases h
  rename_i h1
  have hsp := in_body H (by simpa using h1)
  refine ⟨low_mapped H.env.layout H.mem.frame hsp, ?_⟩
  intro t ht
  cases stub with
  | ud2 info =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hinfo
    cases t with
    | ud2 a' =>
      obtain ⟨rfl, hs⟩ := ht
      exact ⟨hs.trans hinfo, H.mem, H.mach.fs.trans H.env.thread⟩
    | call _ => exact ht.elim
  | call hd k' n =>
    simp only at h
    split at h
    case isFalse => cases h
    rename_i hk
    obtain ⟨rfl, rfl, hn⟩ := hk
    split at h
    case isFalse => cases h
    rename_i hsv
    have S := saved_here hM H hsv
    cases t with
    | ud2 _ => exact ht.elim
    | call a' =>
      have C : CallMade X a a' hd k' n := ht
      obtain ⟨back, hmem⟩ := C.mem
      obtain ⟨hm1, hm2⟩ := call_mem H.env.layout H.mem (v := back) hsp
      rw [← hmem] at hm1 hm2
      have hfp := (frame_ok_parts H.env.layout.frame).2
      refine ⟨⟨by rw [C.pc]; exact C.handler, C.rdi, ⟨n, rfl, hn, C.rsi⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm1, C.fs.trans (H.mach.fs.trans H.env.thread)⟩
      · rw [C.rsp, hsp]
        unfold Layout.at
        rw [Int.sub_eq_add_neg, BitVec.ofInt_add, ← BitVec.add_assoc, BitVec.sub_eq_add_neg]
        exact congrArg _ (by decide)
      · have := hm2 0 (by simp only [Frame.bodySp]; omega) (by omega)
        rw [at_zero] at this
        rw [this]; exact S.ret
      · rw [hm2 (-8) (by simp only [Frame.bodySp]; omega) (by omega)]; exact S.rbpSlot
      · rw [C.regs _ List.mem_cons_self]; exact S.rbp
      · intro p hp
        rw [hm2 _ (by have := (hfp p hp).2.2; simp only [Frame.bodySp, Frame.slot]; omega)
          (by simp only [Frame.slot]; omega)]
        exact S.saved p hp
      · intro r hr hn'
        rw [C.regs r (List.mem_cons_of_mem _ hr)]
        exact S.kept r hr hn'

theorem last_same (X : Ctx) (ao : Outcome) : (Outcome.last X ao).regs = ao.state.regs ∧
    (Outcome.last X ao).writes = ao.state.writes ∧ (Outcome.last X ao).reads = ao.state.reads ∧
    (Outcome.last X ao).xmm = ao.state.xmm ∧ (Outcome.last X ao).flags = ao.state.flags ∧
    (Outcome.last X ao).memId = ao.state.memId ∧ (Outcome.last X ao).draws = ao.state.draws := by
  unfold Outcome.last
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem here_end (hM : MemGoal) {X : Ctx} {fr : Frame} {ci : List (Nat × Bool × Nat)} {ao : Outcome} {io : IrSymOutcome}
    {ρ : SymEnv} {base : MemFn} {m' : Ir.Mem} {a' : X64.State} (F : LogFacts fr ci ao io) (hB : BlockEnv X ρ base)
    (hF : IrFacts X.L X.c ρ io m') (hlog : LogOk X ρ ao.state) (hmach : MachRel ρ base (Outcome.last X ao) a') :
    Here X ρ base { ao.state with pc := a'.rip } m' a' := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := last_same X ao
  have hkept := hM.keep X ρ base ao.state.writes hB hlog.writes
  have hcount := count_eq (ρ := ρ) F hF.all
  have hmemeq : a'.mem = applySymWrites ρ base ao.state.writes := by rw [hmach.mem, l2]
  have hmem : MemRel X.L X.c m' a'.mem := by
    rw [hmemeq]
    exact mem_rel_of hF.ok hF.disjoint hF.text hF.agree hkept.code hkept.frame
      (fun x hx => by rw [← hcount]; exact hkept.off x hx) hF.thread
  refine ⟨hB, ⟨rfl, ?_, ?_, ?_, hmemeq, ?_, ?_, hmach.fs⟩, ⟨hlog.writes, hlog.reads⟩, hmem⟩
  · intro r; have := hmach.regs r; rw [l1] at this; exact this
  · intro r; have := hmach.xmm r; rw [l4] at this; exact this
  · have := hmach.flags; rw [l5] at this; exact this
  · have := hmach.memId; rw [l6, l2] at this; exact this
  · have := hmach.junk; rw [l7] at this; exact this

theorem pair_ends (hM : MemGoal) : PairEnds := by
  intro X cuts ci blk ao io ρ base m' a' hX hck ha hi hci hB hF hlog hmach hend
  by_cases hne : io.end_ = .unreachable
  · rw [hne]; trivial
  obtain ⟨F, hE⟩ := pair_facts hck hci ha hi hne
  have H := here_end hM F hB hF hlog hmach
  unfold checkEnds at hE
  split at hE
  · rename_i he; exact absurd he hne
  · rename_i val he
    rw [he]
    split at hE
    · rename_i hae
      rw [hae] at hend
      exact fun v hv => ret_here hX H hci (by rw [A64Leaf.eval_simpAnd, ha, hi]; rfl) hE hend hv
    · cases hE
  · rename_i k site he
    rw [he]
    split at hE
    · rename_i pc stub hae
      obtain ⟨h1, h2⟩ := trap_here hM H hE
      exact ⟨pc, stub, hae, h1, h2⟩
    · cases hE
  · rename_i tgt args he
    rw [he]; trivial

end X64Leaf.Sim.Pair

namespace X64Leaf.Sim

theorem pair_goal (hM : MemGoal) : PairGoal := ⟨Pair.pair_logs, Pair.pair_ends hM⟩

end X64Leaf.Sim
