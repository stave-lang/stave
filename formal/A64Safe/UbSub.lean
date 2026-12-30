import A64Safe.UbArith

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace A64Safe.Ub

open Arm64 (FpPrec FpClass fpSign fpPackFinite natBitLen fpClassify)

theorem made_fin (p : FpPrec) (sign : Bool) {E m : Nat} (hE : E < p.maxExpField) (hm : m < 2 ^ p.fracBits) {x : BitVec 64}
    (hx : x = (if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 (((E &&& p.expFieldMaskNat) <<< p.fracBits) ||| m)) : fpSign p x = sign ∧ nanF p x = false := by
  obtain ⟨f1, f2⟩ := field_ok p hE hm
  rw [f1] at hx
  obtain ⟨g1, g2⟩ := made_ok p sign f2
  rw [hx]
  refine ⟨g1, decide_eq_false ?_⟩
  rw [g2]
  unfold infF
  have : (E + 1) * 2 ^ p.fracBits ≤ p.maxExpField * 2 ^ p.fracBits := Nat.mul_le_mul_right _ hE
  rw [Nat.add_mul] at this
  omega

theorem zero_ok' (p : FpPrec) (s : Bool) : fpSign p (p.zero s) = s ∧ nanF p (p.zero s) = false := by cases p <;> cases s <;> decide

theorem inf_ok' (p : FpPrec) (s : Bool) : fpSign p (p.inf s) = s ∧ nanF p (p.inf s) = false := by cases p <;> cases s <;> decide

theorem fin_sign (p : FpPrec) (sign : Bool) {q : Nat × Int} (hq : p.minNormalExp - p.fracBits ≤ q.2) (ex1 ex2 ex3 : Arm64.FpExceptions) {z : BitVec 64 × Arm64.FpExceptions}
    (hz : z = if q.2 + (p.fracBits : Int) > p.maxNormalExp then (p.inf sign, ex1)
      else if q.1 < 1 <<< p.fracBits then ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 (q.1 &&& p.fracMaskNat), ex2)
      else ((if sign then p.signBitMask else 0#64) ||| BitVec.ofNat 64 ((((q.2 + (p.fracBits : Int) + p.bias).toNat &&& p.expFieldMaskNat) <<< p.fracBits) ||| (q.1 &&& p.fracMaskNat)), ex3)) :
    fpSign p z.1 = sign ∧ nanF p z.1 = false := by
  have hm (n : Nat) : n &&& p.fracMaskNat = n % 2 ^ p.fracBits := by
    cases p
    · exact Nat.and_two_pow_sub_one_eq_mod n 10
    · exact Nat.and_two_pow_sub_one_eq_mod n 23
    · exact Nat.and_two_pow_sub_one_eq_mod n 52
  have hc : p.minNormalExp = 1 - p.bias ∧ p.maxNormalExp = p.bias ∧ (p.maxExpField : Int) = 2 * p.bias + 1 ∧ 0 < p.bias := by cases p <;> decide
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  subst hz
  split
  · exact inf_ok' p sign
  · next h1 =>
    split
    · refine made_fin p sign (E := 0) (m := q.1 % 2 ^ p.fracBits) (by omega) (Nat.mod_lt _ hu) ?_
      rw [← hm, Nat.zero_and, Nat.zero_shiftLeft, Nat.zero_or]
    · refine made_fin p sign (E := (q.2 + (p.fracBits : Int) + p.bias).toNat) (m := q.1 % 2 ^ p.fracBits) (by omega) (Nat.mod_lt _ hu) ?_
      rw [← hm]

theorem pack_sign (p : FpPrec) (sign : Bool) (e : Int) (sig : Nat) (st : Bool) :
    fpSign p (fpPackFinite p sign e sig st 0#2 false).1 = sign ∧ nanF p (fpPackFinite p sign e sig st 0#2 false).1 = false := by
  unfold fpPackFinite
  split
  · exact zero_ok' p sign
  · split
    · exact zero_ok' p sign
    · by_cases ht : e + (natBitLen sig : Int) - 1 < p.minNormalExp
      · simp only [ht, Bool.false_and, Bool.false_eq_true, ite_false, decide_true, ite_true]
        refine fin_sign p sign ?_ _ _ _ rfl
        repeat' split
        all_goals simp only [beq_iff_eq] at *
        all_goals omega
      · simp only [ht, Bool.false_and, Bool.false_eq_true, ite_false, decide_false]
        refine fin_sign p sign ?_ _ _ _ rfl
        repeat' split
        all_goals simp only [beq_iff_eq] at *
        all_goals omega

theorem flip_ok (p : FpPrec) (x : BitVec 64) : magF p (Arm64.fpNeg p x) = magF p x ∧ fpSign p (Arm64.fpNeg p x) = !fpSign p x := by
  have hw : p.widthMask.toNat = 2 ^ p.widthBits - 1 := by cases p <;> rfl
  have hs : p.signBitMask.toNat = 2 ^ (p.widthBits - 1) := by cases p <;> rfl
  have h1 : 0 < p.widthBits := by cases p <;> decide
  have e : (Arm64.fpNeg p x).toNat = (x.toNat % 2 ^ p.widthBits) ^^^ 2 ^ (p.widthBits - 1) := by
    unfold Arm64.fpNeg
    rw [BitVec.toNat_xor, BitVec.toNat_and, hw, hs, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · unfold magF halfF
    rw [e]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases hj : j < p.widthBits - 1
    · have a : j < p.widthBits := by omega
      have b : ¬ p.widthBits - 1 = j := by omega
      simp [hj, a, b]
    · simp [hj]
  · rw [sign_bit, sign_bit, e, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_self]
    have a : p.widthBits - 1 < p.widthBits := by omega
    simp [a]

theorem mask_ok (p : FpPrec) (x : BitVec 64) : magF p (Arm64.fpMask p x) = magF p x ∧ fpSign p (Arm64.fpMask p x) = fpSign p x := by
  have hw : p.widthMask.toNat = 2 ^ p.widthBits - 1 := by cases p <;> rfl
  have h1 : 0 < p.widthBits := by cases p <;> decide
  have e : (Arm64.fpMask p x).toNat = x.toNat % 2 ^ p.widthBits := by
    unfold Arm64.fpMask
    rw [BitVec.toNat_and, hw, Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · unfold magF halfF
    rw [e, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  · rw [sign_bit, sign_bit, e, Nat.testBit_mod_two_pow]
    have a : p.widthBits - 1 < p.widthBits := by omega
    simp [a]

def Plus (p : FpPrec) (x : BitVec 64) : Prop := nanF p x = false ∧ 0 ≤ ordF p x

theorem plus_of {p : FpPrec} {x : BitVec 64} (h1 : nanF p x = false) (h2 : fpSign p x = false ∨ magF p x = 0) : Plus p x := by
  refine ⟨h1, ?_⟩
  unfold ordF
  rcases h2 with h | h
  · rw [h]; simp only [Bool.false_eq_true, ite_false]; omega
  · split <;> omega

theorem raw_sig (p : FpPrec) (x : BitVec 64) (h0 : magF p x ≠ 0) : ∃ (E : Nat) (m : Nat), Arm64.fpUnpackFinite p x = (fpSign p x, (E : Int) - p.bias - p.fracBits, m) ∧ 1 ≤ E ∧ m < 2 * 2 ^ p.fracBits ∧ 0 < m ∧
    (1 < E → 2 ^ p.fracBits ≤ m) ∧ magF p x = (E - 1) * 2 ^ p.fracBits + m := by
  obtain ⟨a1, a2, _⟩ := parts p x
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hl := Nat.mod_lt (magF p x) hu
  have hd := Nat.div_add_mod (magF p x) (2 ^ p.fracBits)
  have hc : p.minNormalExp = 1 - p.bias := by cases p <;> decide
  unfold Arm64.fpUnpackFinite
  simp only [a1, a2]
  generalize magF p x % 2 ^ p.fracBits = f at *
  by_cases he : magF p x / 2 ^ p.fracBits = 0
  · rw [he] at hd ⊢
    refine ⟨1, f, ?_, Nat.le_refl _, by omega, by omega, by omega, by omega⟩
    rw [ite_eq_left (by rfl), hc]
    rfl
  · rw [ite_eq_right (by simpa using he), ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq, Nat.one_mul]
    generalize magF p x / 2 ^ p.fracBits = q at *
    refine ⟨q, 2 ^ p.fracBits + f, rfl, by omega, by omega, by omega, by omega, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← hd, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
    omega

def lineUp (ea : Int) (ma : Nat) (eb : Int) (mb : Nat) : Int × Nat × Int × Nat × Bool × Bool :=
  if ea >= eb then
    let diff := (ea - eb).toNat
    if diff > 128 then (ea - 128, ma <<< 128, ea - 128, 0, false, mb != 0) else (eb, ma <<< diff, eb, mb, false, false)
  else
    let diff := (eb - ea).toNat
    if diff > 128 then (eb - 128, 0, eb - 128, mb <<< 128, ma != 0, false) else (ea, ma, ea, mb <<< diff, false, false)

def sigL (q : Int × Nat × Int × Nat × Bool × Bool) : Nat := (q.2.1 <<< 3) ||| (if q.2.2.2.2.1 then 1 else 0)

def sigR (q : Int × Nat × Int × Nat × Bool × Bool) : Nat := (q.2.2.2.1 <<< 3) ||| (if q.2.2.2.2.2 then 1 else 0)

theorem or_bit (n : Nat) (b : Bool) : n <<< 3 ||| (if b then 1 else 0) = n * 8 + (if b then 1 else 0) := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by cases b <;> decide), Nat.shiftLeft_eq]

theorem grown {u m k d : Nat} (h1 : u ≤ m) (h2 : k < 2 * u) (h : 0 < d) : k ≤ m * 2 ^ d := by
  have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) h
  calc k ≤ m * 2 ^ 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ this

theorem line_first {u : Nat} {ea eb : Int} {ma mb : Nat} (h2 : mb < 2 * u) (h3 : 0 < ma) (h4 : eb < ea → u ≤ ma) (h5 : eb ≤ ea) (h6 : ea = eb → mb < ma) :
    sigR (lineUp ea ma eb mb) ≤ sigL (lineUp ea ma eb mb) := by
  unfold sigL sigR lineUp
  simp only [or_bit]
  rw [ite_eq_left h5]
  split
  · have : 2 ^ 0 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
    have : 1 ≤ ma * 2 ^ 128 := Nat.mul_le_mul h3 this
    simp only [Nat.shiftLeft_eq, Bool.false_eq_true, ite_false]
    split <;> omega
  · simp only [Nat.shiftLeft_eq, Bool.false_eq_true, ite_false]
    by_cases he : ea = eb
    · have := h6 he
      rw [he, Int.sub_self]
      simp only [Int.toNat_zero, Nat.pow_zero]
      omega
    · have := grown (h4 (by omega)) h2 (d := (ea - eb).toNat) (by omega)
      omega

theorem line_last {u : Nat} {ea eb : Int} {ma mb : Nat} (h2 : ma < 2 * u) (h3 : 0 < mb) (h4 : ea < eb → u ≤ mb) (h5 : ea ≤ eb) (h6 : ea = eb → ma < mb) :
    sigL (lineUp ea ma eb mb) ≤ sigR (lineUp ea ma eb mb) := by
  unfold sigL sigR lineUp
  simp only [or_bit]
  by_cases he : ea = eb
  · have := h6 he
    subst he
    rw [ite_eq_left (Int.le_refl _), Int.sub_self]
    simp only [Int.toNat_zero, Nat.shiftLeft_eq, Nat.pow_zero, Bool.false_eq_true, ite_false, gt_iff_lt, Nat.not_lt_zero]
    omega
  · rw [ite_eq_right (by omega)]
    split
    · have : 2 ^ 0 ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 ≤ mb * 2 ^ 128 := Nat.mul_le_mul h3 this
      simp only [Nat.shiftLeft_eq, Bool.false_eq_true, ite_false]
      split <;> omega
    · simp only [Nat.shiftLeft_eq, Bool.false_eq_true, ite_false]
      have := grown (h4 (by omega)) h2 (d := (eb - ea).toNat) (by omega)
      omega

theorem mag_first {u E F m k : Nat} (h1 : 1 ≤ E) (h2 : 1 ≤ F) (h3 : m < 2 * u) (h4 : 1 < F → u ≤ k) (h : (F - 1) * u + k < (E - 1) * u + m) : F ≤ E ∧ (E = F → k < m) := by
  constructor
  · rcases Nat.lt_or_ge E F with c | c
    · exfalso
      have a := h4 (by omega)
      have b : (E - 1 + 1) * u ≤ (F - 1) * u := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at b
      omega
    · exact c
  · intro e
    subst e
    omega

theorem both_fin (p : FpPrec) {a b : BitVec 64} (ha : magF p a ≠ 0) (hb : magF p b ≠ 0) (h : 0 < ordF p a + ordF p b) :
    let q := lineUp (Arm64.fpUnpackFinite p a).2.1 (Arm64.fpUnpackFinite p a).2.2 (Arm64.fpUnpackFinite p b).2.1 (Arm64.fpUnpackFinite p b).2.2
    Plus p (if fpSign p a == fpSign p b then fpPackFinite p (fpSign p a) (q.1 - 3) (sigL q + sigR q) false 0#2 false
      else if sigL q == sigR q then (if (0#2 : BitVec 2) == 2#2 then p.negZero else p.posZero, {})
      else if sigL q > sigR q then fpPackFinite p (fpSign p a) (q.1 - 3) (sigL q - sigR q) false 0#2 false
      else fpPackFinite p (fpSign p b) (q.1 - 3) (sigR q - sigL q) false 0#2 false).1 := by
  obtain ⟨E, m, e1, e2, e3, e4, e5, e6⟩ := raw_sig p a ha
  obtain ⟨F, k, f1, f2, f3, f4, f5, f6⟩ := raw_sig p b hb
  simp only [e1, f1]
  have pk (e : Int) (s : Nat) : Plus p (fpPackFinite p false e s false 0#2 false).1 := plus_of (pack_sign p false e s false).2 (Or.inl (pack_sign p false e s false).1)
  have zz : Plus p p.posZero := by cases p <;> exact ⟨by decide, by decide⟩
  unfold ordF at h
  cases hs : fpSign p a <;> cases ht : fpSign p b <;> rw [hs, ht] at h <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h ⊢
  · exact pk _ _
  · obtain ⟨g1, g2⟩ := mag_first (E := E) (F := F) (m := m) (k := k) e2 f2 e3 f5 (by omega)
    have := line_first (u := 2 ^ p.fracBits) (ea := (E : Int) - p.bias - p.fracBits) (eb := (F : Int) - p.bias - p.fracBits) f3 e4 (fun c => e5 (by omega)) (by omega) (fun c => g2 (by omega))
    simp only [show (false == true) = false from rfl, Bool.false_eq_true, ite_false]
    split
    · exact zz
    · next hne =>
      simp only [beq_iff_eq] at hne
      split
      · exact pk _ _
      · exfalso; omega
  · obtain ⟨g1, g2⟩ := mag_first (E := F) (F := E) (m := k) (k := m) f2 e2 f3 e5 (by omega)
    have := line_last (u := 2 ^ p.fracBits) (ea := (E : Int) - p.bias - p.fracBits) (eb := (F : Int) - p.bias - p.fracBits) e3 f4 (fun c => f5 (by omega)) (by omega) (fun c => g2 (by omega))
    simp only [show (true == false) = false from rfl, Bool.false_eq_true, ite_false]
    split
    · exact zz
    · next hne =>
      simp only [beq_iff_eq] at hne
      split
      · exfalso; omega
      · exact pk _ _
  · omega

set_option maxHeartbeats 2000000 in
theorem add_plus {p : FpPrec} {a b : BitVec 64} (ha : nanF p a = false) (hb : nanF p b = false) (h : 0 < ordF p a + ordF p b) : Plus p (Arm64.fpAdd p false a b 0#2 false).1 := by
  have ha : ¬ infF p < magF p a := of_decide_eq_false ha
  have hb : ¬ infF p < magF p b := of_decide_eq_false hb
  have hi := inf_pos p
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have ca := cls p a
  have cb := cls p b
  have pi : Plus p p.posInf := by cases p <;> exact ⟨by decide, by decide⟩
  have mk {x : BitVec 64} (h1 : ¬ infF p < magF p x) (h2 : 0 < ordF p x) : Plus p (Arm64.fpMask p x) := by
    obtain ⟨m1, m2⟩ := mask_ok p x
    refine plus_of (decide_eq_false (by rw [m1]; exact h1)) (Or.inl ?_)
    rw [m2]
    cases hs : fpSign p x with
    | false => rfl
    | true => unfold ordF at h2; rw [hs] at h2; simp only [ite_true] at h2; omega
  have fin := fun h1 h2 => both_fin p (a := a) (b := b) h1 h2 h
  unfold Arm64.fpAdd Arm64.fpFlushInput
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  have oa : ordF p a = if fpSign p a then -(magF p a : Int) else magF p a := rfl
  have ob : ordF p b = if fpSign p b then -(magF p b : Int) else magF p b := rfl
  have mka := mk (x := a) ha
  have mkb := mk (x := b) hb
  clear mk
  generalize ordF p a = xa at *
  generalize ordF p b = xb at *
  generalize fpClassify p a = c1 at *
  generalize fpClassify p b = c2 at *
  generalize fpSign p a = s1 at *
  generalize fpSign p b = s2 at *
  cases ca <;> cases cb
  all_goals first | (exfalso; omega) | skip
  all_goals (try cases s1) <;> (try cases s2)
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true] at oa ob
  all_goals first | (exfalso; omega) | exact pi | (refine mka ?_; omega) | (refine mkb ?_; omega) | (refine fin ?_ ?_ <;> omega)

theorem sub_plus {p : FpPrec} {a b : BitVec 64} (ha : nanF p a = false) (hb : nanF p b = false) (h : ordF p b < ordF p a) : Plus p (Arm64.fpSub p false a b 0#2 false).1 := by
  obtain ⟨n1, n2⟩ := flip_ok p b
  have nn {x : BitVec 64} (h : nanF p x = false) : fpClassify p x ≠ .qnan ∧ fpClassify p x ≠ .snan := by
    have h : ¬ infF p < magF p x := of_decide_eq_false h
    have c := cls p x
    generalize fpSign p x = s at c
    constructor <;> intro e <;> rw [e] at c <;> cases c <;> omega
  obtain ⟨x1, x2⟩ := nn ha
  obtain ⟨y1, y2⟩ := nn hb
  have hn : nanF p (Arm64.fpNeg p b) = false := by unfold nanF; rw [n1]; exact hb
  have ho : ordF p (Arm64.fpNeg p b) = -ordF p b := by
    unfold ordF
    rw [n1, n2]
    cases fpSign p b <;> simp
  unfold Arm64.fpSub Arm64.fpFlushInput
  have c : (fpClassify p a == .qnan || fpClassify p a == .snan || fpClassify p b == .qnan || fpClassify p b == .snan) = false := by simp [x1, x2, y1, y2]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, c]
  exact add_plus ha hn (by omega)

end A64Safe.Ub
