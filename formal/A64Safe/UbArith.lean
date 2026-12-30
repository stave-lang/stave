import A64Safe.UbFloat

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace A64Safe.Ub

open Arm64 (FpPrec FpClass fpSign fpPackFinite natBitLen)

def pw (p : FpPrec) (k : Int) : Nat := (k + p.bias).toNat * 2 ^ p.fracBits

theorem len_ok {n : Nat} (h : 0 < n) : 2 ^ (natBitLen n - 1) ≤ n ∧ n < 2 ^ natBitLen n ∧ 0 < natBitLen n := by
  unfold natBitLen
  rw [ite_eq_right (by simp; omega)]
  exact ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self, by omega⟩

theorem len_is {n k : Nat} (h1 : 2 ^ k ≤ n) (h2 : n < 2 ^ (k + 1)) : natBitLen n = k + 1 := by
  have h0 : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h1
  obtain ⟨a, b, c⟩ := len_ok h0
  have x := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (Nat.lt_of_le_of_lt h1 b)
  have y := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (Nat.lt_of_le_of_lt a h2)
  omega

theorem and_pow (n k : Nat) : n &&& 2 ^ k = (n.testBit k).toNat * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h
    cases n.testBit k <;> simp
  · cases n.testBit k <;> simp [h]

theorem sign_bit (p : FpPrec) (x : BitVec 64) : fpSign p x = x.toNat.testBit (p.widthBits - 1) := by
  have h : p.signBitMask.toNat = 2 ^ (p.widthBits - 1) := by cases p <;> rfl
  unfold fpSign
  have e : (x &&& p.signBitMask).toNat = (x.toNat.testBit (p.widthBits - 1)).toNat * 2 ^ (p.widthBits - 1) := by
    rw [BitVec.toNat_and, h, and_pow]
  cases hb : x.toNat.testBit (p.widthBits - 1) with
  | false =>
    rw [hb] at e
    have : x &&& p.signBitMask = 0#64 := BitVec.eq_of_toNat_eq (by rw [e]; simp)
    rw [this]
    rfl
  | true =>
    rw [hb] at e
    have : x &&& p.signBitMask ≠ 0#64 := fun c => by
      rw [c] at e
      have := Nat.two_pow_pos (p.widthBits - 1)
      simp at e
      omega
    simpa using this

theorem made_ok (p : FpPrec) (sign : Bool) {v : Nat} (hv : v < halfF p) :
    fpSign p ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 v) = sign ∧ magF p ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 v) = v := by
  have h : p.signBitMask.toNat = 2 ^ (p.widthBits - 1) := by cases p <;> rfl
  have hw : halfF p ≤ 9223372036854775808 := by cases p <;> decide
  have e : ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 v).toNat = (if sign then halfF p else 0) + v := by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    cases sign with
    | false => simp
    | true =>
      simp only [ite_true]
      rw [h, show halfF p = 2 ^ (p.widthBits - 1) from rfl]
      have := Nat.shiftLeft_add_eq_or_of_lt (i := p.widthBits - 1) (b := v) hv 1
      rw [Nat.shiftLeft_eq, Nat.one_mul] at this
      exact this.symm
  constructor
  · rw [sign_bit, e]
    cases sign with
    | false => simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact Nat.testBit_lt_two_pow hv
    | true =>
      simp only [ite_true]
      show (2 ^ (p.widthBits - 1) + v).testBit _ = true
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hv]
      rfl
  · unfold magF
    rw [e]
    cases sign with
    | false => simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact Nat.mod_eq_of_lt hv
    | true => simp only [ite_true, Nat.add_mod_left]; exact Nat.mod_eq_of_lt hv

theorem field_ok (p : FpPrec) {E m : Nat} (hE : E < p.maxExpField) (hm : m < 2 ^ p.fracBits) : ((E &&& p.expFieldMaskNat) <<< p.fracBits ||| m) = E * 2 ^ p.fracBits + m ∧ E * 2 ^ p.fracBits + m < halfF p := by
  have a : E &&& p.expFieldMaskNat = E := by
    cases p
    · exact (Nat.and_two_pow_sub_one_eq_mod E 5).trans (Nat.mod_eq_of_lt (Nat.lt_trans hE (by decide)))
    · exact (Nat.and_two_pow_sub_one_eq_mod E 8).trans (Nat.mod_eq_of_lt (Nat.lt_trans hE (by decide)))
    · exact (Nat.and_two_pow_sub_one_eq_mod E 11).trans (Nat.mod_eq_of_lt (Nat.lt_trans hE (by decide)))
  refine ⟨?_, ?_⟩
  · rw [a, ← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
  · cases p <;> simp only [FpPrec.maxExpField, FpPrec.fracBits, halfF, FpPrec.widthBits] at * <;> omega

def midP (p : FpPrec) (e : Int) (sig : Nat) (st : Bool) : Nat × Bool × Bool × Bool × Int :=
  let bl := natBitLen sig
  let s : Int := (bl : Int) - ((p.fracBits + 1 : Nat) : Int)
  if s <= 0 then
    let sl := (-s).toNat
    (sig <<< sl, false, false, st, e - (sl : Int))
  else
    let sr := s.toNat
    if sr > bl then (0, false, false, true, e + (sr : Int))
    else if sr == 1 then (sig >>> 1, (sig &&& 1) != 0, false, st, e + 1)
    else (sig >>> sr, ((sig >>> (sr - 1)) &&& 1) != 0, false, ((sig &&& ((1 <<< (sr - 1)) - 1)) != 0) || st, e + (sr : Int))

def finP (p : FpPrec) (sign : Bool) (r : Nat) (fe : Int) (ix : Bool) : BitVec 64 × Arm64.FpExceptions :=
  let q := if r >= ((1 <<< p.fracBits) <<< 1) then (r >>> 1, fe + 1) else (r, fe)
  if q.2 + (p.fracBits : Int) > p.maxNormalExp then (p.inf sign, { ofc := true, ixc := true })
  else if q.1 < 1 <<< p.fracBits then ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 (q.1 &&& p.fracMaskNat), { ufc := false && ix, ixc := ix })
  else ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 ((((q.2 + (p.fracBits : Int) + p.bias).toNat &&& p.expFieldMaskNat) <<< p.fracBits) ||| (q.1 &&& p.fracMaskNat)), { ufc := false && ix, ixc := ix })

theorem pack_eq (p : FpPrec) (sign : Bool) (e : Int) (sig : Nat) (st : Bool) (h : 0 < sig) (h1 : p.minNormalExp ≤ e + natBitLen sig - 1) :
    fpPackFinite p sign e sig st 0#2 false = (let Q := midP p e sig st
      finP p sign (if Q.2.1 && (Q.2.2.1 || Q.2.2.2.1 || ((Q.1 &&& 1) != 0)) then Q.1 + 1 else Q.1) Q.2.2.2.2 (Q.2.1 || Q.2.2.1 || Q.2.2.2.1)) := by
  have hs : (sig == 0) = false := by simpa using (by omega : sig ≠ 0)
  have ht : ¬ e + (natBitLen sig : Int) - 1 < p.minNormalExp := by omega
  unfold fpPackFinite
  simp only [hs, Bool.false_and, Bool.false_eq_true, ite_false, ht, decide_false]
  rfl

theorem mid_ok (p : FpPrec) (e : Int) (sig : Nat) (st : Bool) (h : 0 < sig) :
    2 ^ p.fracBits ≤ (midP p e sig st).1 ∧ (midP p e sig st).1 < 2 ^ (p.fracBits + 1) ∧ (midP p e sig st).2.2.2.2 = e + natBitLen sig - 1 - p.fracBits := by
  obtain ⟨l1, l2, l3⟩ := len_ok h
  unfold midP
  generalize natBitLen sig = bl at *
  simp only []
  split
  · next c =>
    refine ⟨?_, ?_, by simp only []; omega⟩
    · show _ ≤ sig <<< _
      rw [Nat.shiftLeft_eq]
      calc 2 ^ p.fracBits = 2 ^ (bl - 1) * 2 ^ (-((bl : Int) - ((p.fracBits + 1 : Nat) : Int))).toNat := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ l1
    · show sig <<< _ < _
      rw [Nat.shiftLeft_eq]
      calc _ < 2 ^ bl * 2 ^ (-((bl : Int) - ((p.fracBits + 1 : Nat) : Int))).toNat := Nat.mul_lt_mul_of_pos_right l2 (Nat.two_pow_pos _)
        _ = _ := by rw [← Nat.pow_add]; congr 1; omega
  · next c =>
    have go : ∀ sr : Nat, sr + (p.fracBits + 1) = bl → 2 ^ p.fracBits ≤ sig >>> sr ∧ sig >>> sr < 2 ^ (p.fracBits + 1) := by
      intro sr hsr
      rw [Nat.shiftRight_eq_div_pow]
      constructor
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, show p.fracBits + sr = bl - 1 by omega]
        exact l1
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show p.fracBits + 1 + sr = bl by omega]
        exact l2
    split
    · omega
    · split
      · next c1 =>
        have c1 := beq_iff_eq.mp c1
        obtain ⟨g1, g2⟩ := go 1 (by omega)
        exact ⟨g1, g2, by simp only []; omega⟩
      · obtain ⟨g1, g2⟩ := go ((bl : Int) - ((p.fracBits + 1 : Nat) : Int)).toNat (by omega)
        exact ⟨g1, g2, by simp only []; omega⟩

theorem fin_ok (p : FpPrec) (sign : Bool) {r : Nat} {T : Int} (ix : Bool) (h1 : 2 ^ p.fracBits ≤ r) (h2 : r ≤ 2 ^ (p.fracBits + 1)) (h3 : p.minNormalExp ≤ T) (h4 : T < p.maxNormalExp) :
    fpSign p (finP p sign r (T - p.fracBits) ix).1 = sign ∧ pw p T ≤ magF p (finP p sign r (T - p.fracBits) ix).1 ∧ magF p (finP p sign r (T - p.fracBits) ix).1 ≤ pw p (T + 1) := by
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hc : p.minNormalExp = 1 - p.bias ∧ p.maxNormalExp = p.bias ∧ (p.maxExpField : Int) = 2 * p.bias + 1 ∧ 0 < p.bias := by cases p <;> decide
  have hm (n : Nat) : n &&& p.fracMaskNat = n % 2 ^ p.fracBits := by
    cases p
    · exact Nat.and_two_pow_sub_one_eq_mod n 10
    · exact Nat.and_two_pow_sub_one_eq_mod n 23
    · exact Nat.and_two_pow_sub_one_eq_mod n 52
  have hp : 2 ^ (p.fracBits + 1) = 2 * 2 ^ p.fracBits := Nat.pow_succ'
  have go : ∀ (E m : Nat), E < p.maxExpField → m < 2 ^ p.fracBits → ∀ x, x = (if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 (((E &&& p.expFieldMaskNat) <<< p.fracBits) ||| m) →
      fpSign p x = sign ∧ magF p x = E * 2 ^ p.fracBits + m := by
    intro E m hE hm x hx
    obtain ⟨f1, f2⟩ := field_ok p hE hm
    rw [hx, f1]
    exact made_ok p sign f2
  have e1 : 1 <<< p.fracBits = 2 ^ p.fracBits := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have e2 : (2 ^ p.fracBits) <<< 1 = 2 * 2 ^ p.fracBits := by rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]
  unfold finP
  simp only [e1, e2, hm]
  by_cases hr : r = 2 * 2 ^ p.fracBits
  · subst hr
    have e3 : (2 * 2 ^ p.fracBits) >>> 1 = 2 ^ p.fracBits := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [ite_eq_left (Nat.le_refl _)]
    simp only [e3]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_self]
    obtain ⟨g1, g2⟩ := go (T - p.fracBits + 1 + p.fracBits + p.bias).toNat 0 (by omega) hu _ rfl
    refine ⟨g1, ?_, ?_⟩ <;> rw [g2] <;> unfold pw
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
    · exact Nat.le_of_eq (by rw [Nat.add_zero]; congr 1; omega)
  · have e4 : (if r ≥ 2 * 2 ^ p.fracBits then (r >>> 1, T - p.fracBits + 1) else (r, T - p.fracBits) : Nat × Int) = (r, T - p.fracBits) := ite_eq_right (by omega)
    simp only [e4]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hl : r % 2 ^ p.fracBits < 2 ^ p.fracBits := Nat.mod_lt _ hu
    obtain ⟨g1, g2⟩ := go (T - p.fracBits + p.fracBits + p.bias).toNat _ (by omega) hl _ rfl
    refine ⟨g1, ?_, ?_⟩ <;> rw [g2] <;> unfold pw
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
    · have : (T + 1 + p.bias).toNat = (T - p.fracBits + p.fracBits + p.bias).toNat + 1 := by omega
      rw [this, Nat.add_mul]
      omega

theorem pack_range (p : FpPrec) (sign : Bool) (e : Int) (sig : Nat) (st : Bool) (h : 0 < sig) {T : Int} (hT : T = e + natBitLen sig - 1) (h1 : p.minNormalExp ≤ T) (h2 : T < p.maxNormalExp) :
    fpSign p (fpPackFinite p sign e sig st 0#2 false).1 = sign ∧ pw p T ≤ magF p (fpPackFinite p sign e sig st 0#2 false).1 ∧ magF p (fpPackFinite p sign e sig st 0#2 false).1 ≤ pw p (T + 1) := by
  obtain ⟨m1, m2, m3⟩ := mid_ok p e sig st h
  rw [pack_eq p sign e sig st h (by omega)]
  simp only [m3, ← hT]
  refine fin_ok p sign _ ?_ ?_ h1 h2
  · split <;> omega
  · split <;> omega

structure Abs (p : FpPrec) (x : BitVec 64) (z : Bool) (lo hi : Int) : Prop where
  low : p.minNormalExp ≤ lo
  high : hi ≤ p.maxNormalExp
  mem : (z = true ∧ magF p x = 0) ∨ (pw p lo ≤ magF p x ∧ magF p x ≤ pw p hi)

theorem pw_inf (p : FpPrec) {k : Int} (h : k ≤ p.maxNormalExp) : pw p k < infF p := by
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hc : p.maxNormalExp = p.bias ∧ (p.maxExpField : Int) = 2 * p.bias + 1 := by cases p <;> decide
  unfold pw infF
  exact Nat.mul_lt_mul_of_pos_right (by omega) hu

theorem Abs.nan {p : FpPrec} {x : BitVec 64} {z : Bool} {lo hi : Int} (h : Abs p x z lo hi) : nanF p x = false := by
  have := pw_inf p h.high
  have := inf_pos p
  refine decide_eq_false ?_
  rcases h.mem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem Abs.ord {p : FpPrec} {x : BitVec 64} {z : Bool} {lo hi : Int} (h : Abs p x z lo hi) : -(pw p hi : Int) ≤ ordF p x ∧ ordF p x ≤ pw p hi := by
  unfold ordF
  rcases h.mem with ⟨_, h⟩ | ⟨_, h⟩ <;> split <;> omega

theorem pack_abs (p : FpPrec) (sign : Bool) (e : Int) (sig : Nat) (st : Bool) (h : 0 < sig) {z : Bool} {lo hi : Int} (h1 : lo ≤ e + natBitLen sig - 1) (h2 : e + natBitLen sig ≤ hi) (h3 : p.minNormalExp ≤ lo) (h4 : hi ≤ p.maxNormalExp) :
    Abs p (fpPackFinite p sign e sig st 0#2 false).1 z lo hi := by
  obtain ⟨_, a, b⟩ := pack_range p sign e sig st h rfl (by omega) (by omega)
  have m {j k : Int} (hjk : j ≤ k) : pw p j ≤ pw p k := Nat.mul_le_mul_right _ (by omega)
  exact ⟨h3, h4, Or.inr ⟨Nat.le_trans (m h1) a, Nat.le_trans b (m (by omega))⟩⟩

theorem len_le {n k : Nat} (h0 : 0 < n) (h : n < 2 ^ k) : natBitLen n ≤ k := by
  obtain ⟨a, _, _⟩ := len_ok h0
  have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (Nat.lt_of_le_of_lt a h)
  omega

theorem zero_mag (p : FpPrec) (s : Bool) : magF p (p.zero s) = 0 := by cases p <;> cases s <;> decide

theorem int_abs (p : FpPrec) {v : Int} {k : Nat} {z : Bool} (hk : v.natAbs < 2 ^ k) (hz : v = 0 → z = true) (h : (k : Int) ≤ p.maxNormalExp) : Abs p (Arm64.fpFromSigned p v 0#2 false).1 z 0 k := by
  have hc : p.minNormalExp ≤ 0 := by cases p <;> decide
  unfold Arm64.fpFromSigned
  by_cases h0 : v = 0
  · rw [ite_eq_left (by simpa using h0)]
    exact ⟨hc, h, Or.inl ⟨hz h0, zero_mag p false⟩⟩
  · rw [ite_eq_right (by simpa using h0)]
    split
    · have h0 : 0 < v.toNat := by omega
      have := len_le (k := k) h0 (by omega)
      have := (len_ok h0).2.2
      exact pack_abs p _ _ _ _ h0 (by omega) (by omega) hc h
    · have h0 : 0 < (-v).toNat := by omega
      have := len_le (k := k) h0 (by omega)
      have := (len_ok h0).2.2
      exact pack_abs p _ _ _ _ h0 (by omega) (by omega) hc h

theorem unpack {p : FpPrec} {x : BitVec 64} {lo hi : Int} (h1 : p.minNormalExp ≤ lo) (h2 : hi ≤ p.maxNormalExp) (h3 : pw p lo ≤ magF p x) (h4 : magF p x ≤ pw p hi) :
    ∃ (E : Int) (m : Nat), Arm64.fpUnpackFinite p x = (fpSign p x, E - p.fracBits, m) ∧ lo ≤ E ∧ E ≤ hi ∧ 2 ^ p.fracBits ≤ m ∧ m < 2 ^ (p.fracBits + 1) ∧ magF p x ≠ 0 ∧ magF p x < infF p := by
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hi' := pw_inf p h2
  have hc : p.minNormalExp = 1 - p.bias ∧ p.maxNormalExp = p.bias ∧ 0 < p.bias := by cases p <;> decide
  obtain ⟨a1, a2, _⟩ := parts p x
  have hp : 2 ^ (p.fracBits + 1) = 2 * 2 ^ p.fracBits := Nat.pow_succ'
  have b1 : (lo + p.bias).toNat ≤ magF p x / 2 ^ p.fracBits := (Nat.le_div_iff_mul_le hu).mpr h3
  have b2 : magF p x / 2 ^ p.fracBits ≤ (hi + p.bias).toNat := by
    have := Nat.div_le_div_right (c := 2 ^ p.fracBits) h4
    unfold pw at this
    rwa [Nat.mul_div_cancel _ hu] at this
  have hl := Nat.mod_lt (magF p x) hu
  refine ⟨((magF p x / 2 ^ p.fracBits : Nat) : Int) - p.bias, 2 ^ p.fracBits + magF p x % 2 ^ p.fracBits, ?_, by omega, by omega, by omega, by omega, fun c => ?_, by omega⟩
  · unfold Arm64.fpUnpackFinite
    simp only [a1, a2]
    rw [ite_eq_right (by simp only [beq_iff_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq, Nat.one_mul]
  · rw [c, Nat.zero_div] at b1
    omega

theorem abs_cls {p : FpPrec} {x : BitVec 64} {z : Bool} {lo hi : Int} (h : Abs p x z lo hi) :
    Arm64.fpClassify p x ≠ .qnan ∧ Arm64.fpClassify p x ≠ .snan ∧ Arm64.fpIsInf p x = false ∧ (Arm64.fpIsZero p x = true ↔ magF p x = 0) := by
  have hn : ¬ infF p < magF p x := of_decide_eq_false h.nan
  have hi := pw_inf p h.high
  have h0 := inf_pos p
  have hm : magF p x < infF p := by rcases h.mem with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have c := cls p x
  unfold Arm64.fpIsInf Arm64.fpIsZero
  generalize fpSign p x = s at c
  cases hc : Arm64.fpClassify p x <;> rw [hc] at c <;> cases c <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (exfalso; omega) | (intro c; cases c; done) | rfl | (simp only []; simp; omega) | (simp only []; simp [*])

theorem Abs.zero {p : FpPrec} {x : BitVec 64} {z : Bool} {lo hi : Int} (h : Abs p x z lo hi) (h0 : magF p x = 0) : z = true := by
  rcases h.mem with ⟨h, _⟩ | ⟨h1, _⟩
  · exact h
  · have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
    have hc : p.minNormalExp = 1 - p.bias := by cases p <;> decide
    have := h.low
    have : 0 < pw p lo := Nat.mul_pos (by omega) hu
    omega

theorem mul_abs {p : FpPrec} {x y : BitVec 64} {z1 z2 : Bool} {l1 h1 l2 h2 : Int} (hx : Abs p x z1 l1 h1) (hy : Abs p y z2 l2 h2) (a : p.minNormalExp ≤ l1 + l2) (b : h1 + h2 + 2 ≤ p.maxNormalExp) :
    Abs p (Arm64.fpMul p false x y 0#2 false).1 (z1 || z2) (l1 + l2) (h1 + h2 + 2) := by
  obtain ⟨x1, x2, x3, x4⟩ := abs_cls hx
  obtain ⟨y1, y2, y3, y4⟩ := abs_cls hy
  have n : (Arm64.fpClassify p x == .qnan || Arm64.fpClassify p x == .snan || Arm64.fpClassify p y == .qnan || Arm64.fpClassify p y == .snan) = false := by simp [x1, x2, y1, y2]
  unfold Arm64.fpMul Arm64.fpFlushInput
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, n, x3, y3, Bool.and_false, Bool.or_false]
  split
  · next h =>
    refine ⟨a, b, Or.inl ⟨?_, zero_mag _ _⟩⟩
    rw [Bool.or_eq_true] at h ⊢
    exact h.imp (fun h => hx.zero (x4.mp h)) (fun h => hy.zero (y4.mp h))
  · next h =>
    simp only [Bool.or_eq_true, x4, y4, not_or] at h
    obtain ⟨m1, m2⟩ := hx.mem.resolve_left fun c => h.1 c.2
    obtain ⟨m3, m4⟩ := hy.mem.resolve_left fun c => h.2 c.2
    obtain ⟨E, m, e1, e2, e3, e4, e5, _⟩ := unpack hx.low hx.high m1 m2
    obtain ⟨F, k, f1, f2, f3, f4, f5, _⟩ := unpack hy.low hy.high m3 m4
    rw [e1, f1]
    simp only []
    have g1 : 2 ^ (2 * p.fracBits) ≤ m * k := by rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul e4 f4
    have g2 : m * k < 2 ^ (2 * p.fracBits + 2) := by
      rw [show 2 * p.fracBits + 2 = (p.fracBits + 1) + (p.fracBits + 1) by omega, Nat.pow_add]
      exact Nat.mul_lt_mul'' e5 f5
    have g0 : 0 < m * k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g1
    have t1 := len_le g0 g2
    have t2 : 2 * p.fracBits < natBitLen (m * k) := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (Nat.lt_of_le_of_lt g1 (len_ok g0).2.1)
    exact pack_abs p _ _ _ _ g0 (by omega) (by omega) a b

theorem div_abs {p : FpPrec} {x y : BitVec 64} {z1 : Bool} {l1 h1 l2 h2 : Int} (hx : Abs p x z1 l1 h1) (hy : Abs p y false l2 h2) (a : p.minNormalExp ≤ l1 - h2 - 1) (b : h1 - l2 + 1 ≤ p.maxNormalExp) :
    Abs p (Arm64.fpDiv p false x y 0#2 false).1 z1 (l1 - h2 - 1) (h1 - l2 + 1) := by
  obtain ⟨x1, x2, x3, x4⟩ := abs_cls hx
  obtain ⟨y1, y2, y3, y4⟩ := abs_cls hy
  have n : (Arm64.fpClassify p x == .qnan || Arm64.fpClassify p x == .snan || Arm64.fpClassify p y == .qnan || Arm64.fpClassify p y == .snan) = false := by simp [x1, x2, y1, y2]
  have y0 : magF p y ≠ 0 := fun c => by cases hy.zero c
  have yz : Arm64.fpIsZero p y = false := Bool.eq_false_iff.mpr fun c => y0 (y4.mp c)
  unfold Arm64.fpDiv Arm64.fpFlushInput
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, n, x3, y3, yz, Bool.and_false, Bool.or_false, Bool.false_or]
  split
  · next h => exact ⟨a, b, Or.inl ⟨hx.zero (x4.mp h), zero_mag _ _⟩⟩
  · next h =>
    obtain ⟨m1, m2⟩ := hx.mem.resolve_left fun c => h (x4.mpr c.2)
    obtain ⟨m3, m4⟩ := hy.mem.resolve_left fun c => y0 c.2
    obtain ⟨E, m, e1, e2, e3, e4, e5, _⟩ := unpack hx.low hx.high m1 m2
    obtain ⟨F, k, f1, f2, f3, f4, f5, _⟩ := unpack hy.low hy.high m3 m4
    rw [e1, f1]
    simp only [len_is e4 e5, len_is f4 f5, gt_iff_lt, Nat.lt_irrefl, ite_false, Nat.add_zero]
    have hp : 2 ^ (p.fracBits + 1) = 2 * 2 ^ p.fracBits := Nat.pow_succ'
    have k0 : 0 < k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) f4
    have g1 : 2 ^ (p.fracBits + 3) ≤ (m <<< (p.fracBits + 4)) / k := by
      rw [Nat.le_div_iff_mul_le k0, Nat.shiftLeft_eq]
      calc 2 ^ (p.fracBits + 3) * k ≤ 2 ^ (p.fracBits + 3) * 2 ^ (p.fracBits + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt f5)
        _ = 2 ^ p.fracBits * 2 ^ (p.fracBits + 4) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_right _ e4
    have g2 : (m <<< (p.fracBits + 4)) / k < 2 ^ (p.fracBits + 5) := by
      rw [Nat.div_lt_iff_lt_mul k0, Nat.shiftLeft_eq]
      calc m * 2 ^ (p.fracBits + 4) < 2 ^ (p.fracBits + 1) * 2 ^ (p.fracBits + 4) := Nat.mul_lt_mul_of_pos_right e5 (Nat.two_pow_pos _)
        _ = 2 ^ (p.fracBits + 5) * 2 ^ p.fracBits := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ ≤ _ := Nat.mul_le_mul_left _ f4
    have g0 : 0 < (m <<< (p.fracBits + 4)) / k := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g1
    have t1 := len_le g0 g2
    have t2 : p.fracBits + 3 < natBitLen ((m <<< (p.fracBits + 4)) / k) := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp (Nat.lt_of_le_of_lt g1 (len_ok g0).2.1)
    exact pack_abs p _ _ _ _ g0 (by omega) (by omega) a b

def sizeF (p : FpPrec) (k : BitVec 64) : Bool × Int × Int :=
  let e : Int := (magF p k / 2 ^ p.fracBits : Nat) - p.bias
  (false, e, e + 1)

theorem const_abs {p : FpPrec} {k : BitVec 64} (h1 : p.minNormalExp ≤ (sizeF p k).2.1) (h2 : (sizeF p k).2.2 ≤ p.maxNormalExp) : Abs p k (sizeF p k).1 (sizeF p k).2.1 (sizeF p k).2.2 := by
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hd := Nat.div_add_mod (magF p k) (2 ^ p.fracBits)
  have hl := Nat.mod_lt (magF p k) hu
  have q1 : ((magF p k / 2 ^ p.fracBits : Nat) - (p.bias : Int) + p.bias).toNat = magF p k / 2 ^ p.fracBits := by generalize magF p k / 2 ^ p.fracBits = q; omega
  have q2 : ((magF p k / 2 ^ p.fracBits : Nat) - (p.bias : Int) + 1 + p.bias).toNat = magF p k / 2 ^ p.fracBits + 1 := by generalize magF p k / 2 ^ p.fracBits = q; omega
  refine ⟨h1, h2, Or.inr ⟨?_, ?_⟩⟩
  · show ((magF p k / 2 ^ p.fracBits : Nat) - (p.bias : Int) + p.bias).toNat * 2 ^ p.fracBits ≤ _
    rw [q1]
    exact Nat.div_mul_le_self _ _
  · show _ ≤ ((magF p k / 2 ^ p.fracBits : Nat) - (p.bias : Int) + 1 + p.bias).toNat * 2 ^ p.fracBits
    rw [q2, Nat.add_mul, Nat.mul_comm (magF p k / 2 ^ p.fracBits)]
    omega

end A64Safe.Ub
