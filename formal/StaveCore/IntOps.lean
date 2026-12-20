import StaveCore.Semantics

/-!
# Stave Core: integer operation lemmas

Wrapping operations are the exact result reduced modulo `2 ^ bits`; checked ones are the same
machine result plus an overflow test on the exact result; saturating ones clamp the exact
result. Each trap kind arises only at its own operations.
-/

namespace StaveCore

/-! ## Ranges -/

private theorem bits_pos (t : IntTy) : 0 < bits t := by cases t <;> decide

private theorem inRange_iff (t : IntTy) (z : Int) :
    inRange t z = true ↔ minZ t ≤ z ∧ z ≤ maxZ t := by
  simp [inRange]

private theorem range_sign (t : IntTy) : minZ t ≤ 0 ∧ 0 ≤ maxZ t := by
  cases t <;> decide

private theorem signed_min {t : IntTy} (hs : signed t = true) :
    minZ t = -(2 : Int) ^ (bits t - 1) := by
  simp [minZ, hs]

private theorem signed_max {t : IntTy} (hs : signed t = true) :
    maxZ t = (2 : Int) ^ (bits t - 1) - 1 := by
  simp [maxZ, hs]

private theorem unsigned_min {t : IntTy} (hs : signed t = false) : minZ t = 0 := by
  simp [minZ, hs]

private theorem unsigned_max {t : IntTy} (hs : signed t = false) :
    maxZ t = ((2 ^ bits t : Nat) : Int) - 1 := by
  simp [maxZ, hs]

private theorem toZ_signed {t : IntTy} (hs : signed t = true) (a : BitVec (bits t)) :
    toZ t a = a.toInt := by
  simp [toZ, hs]

private theorem toZ_unsigned {t : IntTy} (hs : signed t = false) (a : BitVec (bits t)) :
    toZ t a = (a.toNat : Int) := by
  simp [toZ, hs]

private theorem two_pow_ne (t : IntTy) : ((2 ^ bits t : Nat) : Int) ≠ 0 := by
  have := Nat.two_pow_pos (bits t)
  omega

private theorem clamp_inRange (t : IntTy) (z : Int) : inRange t (clamp t z) = true := by
  have := range_sign t
  rw [inRange_iff]
  unfold clamp
  split
  · omega
  · split <;> omega

/-! ## Reading and writing machine integers -/

theorem toZ_inRange (t : IntTy) (a : BitVec (bits t)) : inRange t (toZ t a) = true := by
  rw [inRange_iff]
  cases hs : signed t
  · rw [toZ_unsigned hs, unsigned_min hs, unsigned_max hs]
    have := a.isLt
    omega
  · rw [toZ_signed hs, signed_min hs, signed_max hs]
    have h1 := BitVec.le_toInt a
    have h2 := BitVec.toInt_lt (x := a)
    omega

theorem toZ_ofZ (t : IntTy) (z : Int) (h : inRange t z = true) : toZ t (ofZ t z) = z := by
  rw [inRange_iff] at h
  unfold ofZ
  cases hs : signed t
  · rw [unsigned_min hs, unsigned_max hs] at h
    rw [toZ_unsigned hs, BitVec.toNat_ofInt, Int.emod_eq_of_lt h.1 (by omega),
      Int.toNat_of_nonneg h.1]
  · rw [signed_min hs, signed_max hs] at h
    rw [toZ_signed hs]
    exact BitVec.toInt_ofInt_eq_self (bits_pos t) h.1 (by omega)

private theorem ofZ_toNat (t : IntTy) (a : BitVec (bits t)) : ofZ t (a.toNat : Int) = a := by
  unfold ofZ
  rw [BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]

private theorem ofZ_toInt (t : IntTy) (a : BitVec (bits t)) : ofZ t a.toInt = a :=
  BitVec.ofInt_toInt

theorem ofZ_toZ (t : IntTy) (a : BitVec (bits t)) : ofZ t (toZ t a) = a := by
  cases hs : signed t
  · rw [toZ_unsigned hs]
    exact ofZ_toNat t a
  · rw [toZ_signed hs]
    exact ofZ_toInt t a

theorem toZ_ofZ_emod (t : IntTy) (z : Int) :
    toZ t (ofZ t z) % (modulus t : Int) = z % (modulus t : Int) := by
  unfold ofZ modulus
  cases hs : signed t
  · rw [toZ_unsigned hs, BitVec.toNat_ofInt,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (two_pow_ne t)), Int.emod_emod]
  · rw [toZ_signed hs, BitVec.toInt_ofInt, Int.bmod_emod]

/-! ## Wrapping, checked and saturating arithmetic -/

/-- `BitVec.ofInt` is a ring map, so wrapping arithmetic commutes with `ofZ`. -/
private theorem ofZ_arith (o : ArOp) (t : IntTy) (x y : Int) :
    arithW o (ofZ t x) (ofZ t y) = ofZ t (arithZ o x y) := by
  cases o
  · exact (BitVec.ofInt_add x y).symm
  · show ofZ t x - ofZ t y = ofZ t (x - y)
    simp only [ofZ]
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  · exact (BitVec.ofInt_mul x y).symm

theorem arithW_eq_ofZ (o : ArOp) (t : IntTy) (a b : BitVec (bits t)) :
    arithW o a b = ofZ t (arithZ o (toZ t a) (toZ t b)) := by
  rw [← ofZ_arith, ofZ_toZ, ofZ_toZ]

theorem arithW_toNat (o : ArOp) (t : IntTy) (a b : BitVec (bits t)) :
    ((arithW o a b).toNat : Int) =
      arithZ o (a.toNat : Int) (b.toNat : Int) % (modulus t : Int) := by
  have e : arithW o a b = ofZ t (arithZ o (a.toNat : Int) (b.toNat : Int)) := by
    rw [← ofZ_arith, ofZ_toNat, ofZ_toNat]
  rw [e]
  unfold ofZ modulus
  rw [BitVec.toNat_ofInt, Int.toNat_of_nonneg (Int.emod_nonneg _ (two_pow_ne t))]

theorem arithW_toInt (o : ArOp) (t : IntTy) (a b : BitVec (bits t)) :
    (arithW o a b).toInt = Int.bmod (arithZ o a.toInt b.toInt) (modulus t) := by
  have e : arithW o a b = ofZ t (arithZ o a.toInt b.toInt) := by
    rw [← ofZ_arith, ofZ_toInt, ofZ_toInt]
  rw [e]
  unfold ofZ modulus
  rw [BitVec.toInt_ofInt]

theorem chk_overflow_iff (o : ArOp) (t : IntTy) (a b : BitVec (bits t)) :
    arithOp o .chk t a b = .error .overflow ↔
      inRange t (arithZ o (toZ t a) (toZ t b)) = false := by
  simp only [arithOp, checkRange]
  cases inRange t (arithZ o (toZ t a) (toZ t b)) <;> simp

/-- Checked = the wrapping machine result, taken only when it is exact. -/
theorem chk_ok (o : ArOp) (t : IntTy) (a b r : BitVec (bits t))
    (h : arithOp o .chk t a b = .ok r) :
    toZ t r = arithZ o (toZ t a) (toZ t b) ∧ r = arithW o a b := by
  simp only [arithOp, checkRange] at h
  split at h
  · rename_i hr
    cases h
    exact ⟨toZ_ofZ t _ hr, (arithW_eq_ofZ o t a b).symm⟩
  · exact nomatch h

theorem sat_toZ (o : ArOp) (t : IntTy) (a b r : BitVec (bits t))
    (h : arithOp o .sat t a b = .ok r) :
    toZ t r = clamp t (arithZ o (toZ t a) (toZ t b)) := by
  simp only [arithOp] at h
  cases h
  exact toZ_ofZ t _ (clamp_inRange t _)

/-! ## Division and remainder -/

theorem div_divByZero_iff (t : IntTy) (a b : BitVec (bits t)) :
    divOp t a b = .error .divByZero ↔ toZ t b = 0 := by
  unfold divOp
  by_cases h0 : toZ t b = 0
  · rw [ite_eq_left h0]
    exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [ite_eq_right h0]
    by_cases h1 : signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1
    · rw [ite_eq_left h1]
      exact ⟨(fun e => nomatch e), fun e => absurd e h0⟩
    · rw [ite_eq_right h1]
      exact ⟨(fun e => nomatch e), fun e => absurd e h0⟩

theorem div_overflow_iff (t : IntTy) (a b : BitVec (bits t)) :
    divOp t a b = .error .overflow ↔
      toZ t b ≠ 0 ∧ signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1 := by
  unfold divOp
  by_cases h0 : toZ t b = 0
  · rw [ite_eq_left h0]
    exact ⟨(fun e => nomatch e), fun e => absurd h0 e.1⟩
  · rw [ite_eq_right h0]
    by_cases h1 : signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1
    · rw [ite_eq_left h1]
      exact ⟨fun _ => ⟨h0, h1⟩, fun _ => rfl⟩
    · rw [ite_eq_right h1]
      exact ⟨(fun e => nomatch e), fun e => absurd e.2 h1⟩

theorem rem_divByZero_iff (t : IntTy) (a b : BitVec (bits t)) :
    remOp t a b = .error .divByZero ↔ toZ t b = 0 := by
  unfold remOp
  by_cases h0 : toZ t b = 0
  · rw [ite_eq_left h0]
    exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [ite_eq_right h0]
    by_cases h1 : signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1
    · rw [ite_eq_left h1]
      exact ⟨(fun e => nomatch e), fun e => absurd e h0⟩
    · rw [ite_eq_right h1]
      exact ⟨(fun e => nomatch e), fun e => absurd e h0⟩

theorem rem_overflow_iff (t : IntTy) (a b : BitVec (bits t)) :
    remOp t a b = .error .overflow ↔
      toZ t b ≠ 0 ∧ signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1 := by
  unfold remOp
  by_cases h0 : toZ t b = 0
  · rw [ite_eq_left h0]
    exact ⟨(fun e => nomatch e), fun e => absurd h0 e.1⟩
  · rw [ite_eq_right h0]
    by_cases h1 : signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1
    · rw [ite_eq_left h1]
      exact ⟨fun _ => ⟨h0, h1⟩, fun _ => rfl⟩
    · rw [ite_eq_right h1]
      exact ⟨(fun e => nomatch e), fun e => absurd e.2 h1⟩

/-- `|x / y| ≤ |x|`, and the only quotient above `maxZ` is `MIN / -1`. -/
private theorem tdivZ_inRange (t : IntTy) (x y : Int) (hx : inRange t x = true)
    (hy : inRange t y = true) (hov : ¬(signed t = true ∧ x = minZ t ∧ y = -1)) :
    inRange t (tdivZ x y) = true := by
  rw [inRange_iff] at hx hy ⊢
  have hr := range_sign t
  have hs' : minZ t = 0 ∨ (maxZ t = -minZ t - 1 ∧ ¬(x = minZ t ∧ y = -1)) := by
    cases hs : signed t
    · exact Or.inl (unsigned_min hs)
    · refine Or.inr ⟨?_, fun h => hov ⟨hs, h⟩⟩
      rw [signed_min hs, signed_max hs]
      omega
  clear hov
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      simp only [tdivZ]
      have hq := Nat.div_le_self m n
      simp only [Int.ofNat_eq_natCast] at *
      generalize m / n = q at *
      omega
    | negSucc n =>
      simp only [tdivZ]
      have hq := Nat.div_le_self m (n + 1)
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *
      generalize m / (n + 1) = q at *
      omega
  | negSucc m =>
    cases y with
    | ofNat n =>
      simp only [tdivZ]
      have hq := Nat.div_le_self (m + 1) n
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *
      generalize (m + 1) / n = q at *
      omega
    | negSucc n =>
      simp only [tdivZ]
      have hq := Nat.div_le_self (m + 1) (n + 1)
      have hq2 : n ≠ 0 → (m + 1) / (n + 1) < m + 1 := fun hn =>
        Nat.div_lt_self (Nat.succ_pos m) (by omega)
      have hq3 : n = 0 → (m + 1) / (n + 1) = m + 1 := by
        intro hn
        subst hn
        simp
      simp only [Int.ofNat_eq_natCast, Int.negSucc_eq] at *
      generalize (m + 1) / (n + 1) = q at *
      omega

/-- The remainder lies between zero and the dividend. -/
private theorem tmodZ_inRange (t : IntTy) (x y : Int) (hx : inRange t x = true) :
    inRange t (tmodZ x y) = true := by
  rw [inRange_iff] at hx ⊢
  have hr := range_sign t
  cases x with
  | ofNat m =>
    have e : tmodZ (Int.ofNat m) y = ((m % y.natAbs : Nat) : Int) := by cases y <;> rfl
    rw [e]
    have hq := Nat.mod_le m y.natAbs
    simp only [Int.ofNat_eq_natCast] at hx
    generalize m % y.natAbs = q at *
    omega
  | negSucc m =>
    have e : tmodZ (Int.negSucc m) y = -(((m + 1) % y.natAbs : Nat) : Int) := by
      cases y <;> rfl
    rw [e]
    have hq := Nat.mod_le (m + 1) y.natAbs
    simp only [Int.negSucc_eq] at hx
    generalize (m + 1) % y.natAbs = q at *
    omega

theorem div_ok (t : IntTy) (a b q : BitVec (bits t)) (h : divOp t a b = .ok q) :
    toZ t q = tdivZ (toZ t a) (toZ t b) := by
  unfold divOp at h
  by_cases h0 : toZ t b = 0
  · rw [ite_eq_left h0] at h
    exact nomatch h
  · rw [ite_eq_right h0] at h
    by_cases h1 : signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1
    · rw [ite_eq_left h1] at h
      exact nomatch h
    · rw [ite_eq_right h1] at h
      cases h
      exact toZ_ofZ t _ (tdivZ_inRange t _ _ (toZ_inRange t a) (toZ_inRange t b) h1)

theorem rem_ok (t : IntTy) (a b r : BitVec (bits t)) (h : remOp t a b = .ok r) :
    toZ t r = tmodZ (toZ t a) (toZ t b) := by
  unfold remOp at h
  by_cases h0 : toZ t b = 0
  · rw [ite_eq_left h0] at h
    exact nomatch h
  · rw [ite_eq_right h0] at h
    by_cases h1 : signed t = true ∧ toZ t a = minZ t ∧ toZ t b = -1
    · rw [ite_eq_left h1] at h
      exact nomatch h
    · rw [ite_eq_right h1] at h
      cases h
      exact toZ_ofZ t _ (tmodZ_inRange t _ _ (toZ_inRange t a))

private theorem tdivZ_eq (x y : Int) : tdivZ x y = x.tdiv y := by
  cases x <;> cases y <;> rfl

private theorem tmodZ_eq (x y : Int) : tmodZ x y = x.tmod y := by
  cases x <;> cases y <;> rfl

private theorem tmodZ_nonneg (x y : Int) (hx : 0 ≤ x) : 0 ≤ tmodZ x y := by
  rw [tmodZ_eq]
  exact Int.tmod_nonneg y hx

private theorem tmodZ_nonpos (x y : Int) (hx : x < 0) : tmodZ x y ≤ 0 := by
  cases x with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast] at hx
    omega
  | negSucc m =>
    have e : tmodZ (Int.negSucc m) y = -(((m + 1) % y.natAbs : Nat) : Int) := by
      cases y <;> rfl
    rw [e]
    have := Int.natCast_nonneg ((m + 1) % y.natAbs)
    omega

theorem tdivZ_tmodZ (x y : Int) (hy : y ≠ 0) :
    x = y * tdivZ x y + tmodZ x y ∧ (tmodZ x y).natAbs < y.natAbs ∧
      (tmodZ x y = 0 ∨ (tmodZ x y < 0 ↔ x < 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [tdivZ_eq, tmodZ_eq]
    exact (Int.mul_tdiv_add_tmod x y).symm
  · rw [tmodZ_eq, Int.natAbs_tmod]
    exact Nat.mod_lt _ (Int.natAbs_pos.mpr hy)
  · by_cases hx : x < 0
    · have := tmodZ_nonpos x y hx
      by_cases h0 : tmodZ x y = 0
      · exact Or.inl h0
      · exact Or.inr ⟨fun _ => hx, fun _ => by omega⟩
    · have := tmodZ_nonneg x y (by omega)
      exact Or.inr ⟨fun h => by omega, fun h => absurd h hx⟩

/-! ## Negation and shifts -/

theorem neg_overflow_iff (t : IntTy) (a : BitVec (bits t)) (hs : signed t = true) :
    negOp t a = .error .overflow ↔ toZ t a = minZ t := by
  have hx := (inRange_iff t _).mp (toZ_inRange t a)
  have hm : maxZ t = -minZ t - 1 := by
    rw [signed_min hs, signed_max hs]
    omega
  unfold negOp checkRange
  by_cases hr : inRange t (-(toZ t a)) = true
  · rw [ite_eq_left hr]
    rw [inRange_iff] at hr
    exact ⟨(fun e => nomatch e), fun e => (by omega : False).elim⟩
  · rw [ite_eq_right hr]
    rw [inRange_iff] at hr
    exact ⟨fun _ => by omega, fun _ => rfl⟩

theorem neg_ok (t : IntTy) (a r : BitVec (bits t)) (h : negOp t a = .ok r) :
    toZ t r = -(toZ t a) := by
  unfold negOp checkRange at h
  split at h
  · rename_i hr
    cases h
    exact toZ_ofZ t _ hr
  · exact nomatch h

private theorem shiftAmt_none_iff (t : IntTy) (b : BitVec (bits t)) :
    shiftAmt t b = none ↔ ¬(0 ≤ toZ t b ∧ toZ t b < (bits t : Int)) := by
  unfold shiftAmt
  by_cases h : 0 ≤ toZ t b ∧ toZ t b < (bits t : Int)
  · rw [ite_eq_left h]
    exact ⟨(fun e => nomatch e), fun hn => absurd h hn⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => rfl⟩

private theorem shiftAmt_some {t : IntTy} {b : BitVec (bits t)} {k : Nat}
    (h : shiftAmt t b = some k) : k = (toZ t b).toNat := by
  unfold shiftAmt at h
  split at h
  · cases h
    rfl
  · exact nomatch h

theorem shl_overflow_iff (t : IntTy) (a b : BitVec (bits t)) :
    shlOp t a b = .error .overflow ↔ ¬(0 ≤ toZ t b ∧ toZ t b < (bits t : Int)) := by
  rw [← shiftAmt_none_iff]
  unfold shlOp
  cases shiftAmt t b <;> simp

theorem shr_overflow_iff (t : IntTy) (a b : BitVec (bits t)) :
    shrOp t a b = .error .overflow ↔ ¬(0 ≤ toZ t b ∧ toZ t b < (bits t : Int)) := by
  rw [← shiftAmt_none_iff]
  unfold shrOp
  cases shiftAmt t b <;> simp

/-- `<<` drops the bits shifted out instead of trapping, on both signednesses. -/
theorem shl_ok_toNat (t : IntTy) (a b r : BitVec (bits t)) (h : shlOp t a b = .ok r) :
    r.toNat = (a.toNat * 2 ^ (toZ t b).toNat) % modulus t := by
  unfold shlOp at h
  cases hk : shiftAmt t b with
  | none =>
    rw [hk] at h
    simp at h
  | some k =>
    rw [hk] at h
    simp only [Except.ok.injEq] at h
    subst h
    rw [← shiftAmt_some hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rfl

/-- `>>` rounds toward negative infinity on both signednesses. -/
theorem shr_ok (t : IntTy) (a b r : BitVec (bits t)) (h : shrOp t a b = .ok r) :
    toZ t r = toZ t a / (2 ^ (toZ t b).toNat : Int) := by
  unfold shrOp at h
  cases hk : shiftAmt t b with
  | none =>
    rw [hk] at h
    simp at h
  | some k =>
    rw [hk] at h
    simp only [Except.ok.injEq] at h
    subst h
    rw [← shiftAmt_some hk]
    cases hs : signed t
    · simp only [Bool.false_eq_true, ↓reduceIte, toZ_unsigned hs, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      push_cast
      rfl
    · simp only [↓reduceIte, toZ_signed hs, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      push_cast
      rfl

/-! ## Casts -/

/-- The source range lies inside the target range wherever `as` is accepted. -/
private theorem castOk_range (s t : IntTy) (h : castOk .exact s t = true) :
    minZ t ≤ minZ s ∧ maxZ s ≤ maxZ t := by
  revert h
  cases s <;> cases t <;> decide

theorem cast_exact_lossless (s t : IntTy) (a : BitVec (bits s)) (h : castOk .exact s t = true) :
    toZ t (castInt .exact s t a) = toZ s a := by
  have hr := (inRange_iff s _).mp (toZ_inRange s a)
  have hst := castOk_range s t h
  show toZ t (ofZ t (toZ s a)) = toZ s a
  exact toZ_ofZ t _ ((inRange_iff t _).mpr ⟨by omega, by omega⟩)

theorem cast_wrap_emod (s t : IntTy) (a : BitVec (bits s)) :
    toZ t (castInt .wrap s t a) % (modulus t : Int) = toZ s a % (modulus t : Int) :=
  toZ_ofZ_emod t (toZ s a)

theorem cast_sat_clamp (s t : IntTy) (a : BitVec (bits s)) :
    toZ t (castInt .sat s t a) = clamp t (toZ s a) :=
  toZ_ofZ t _ (clamp_inRange t _)

/-! ## Which operation raises which trap -/

private theorem checkRange_error {t : IntTy} {z : Int} {k : Trap}
    (h : checkRange t z = .error k) : k = .overflow := by
  unfold checkRange at h
  split at h
  · exact nomatch h
  · cases h
    rfl

private theorem divOp_error {t : IntTy} {a b : BitVec (bits t)} {k : Trap}
    (h : divOp t a b = .error k) : k = .divByZero ∨ k = .overflow := by
  unfold divOp at h
  split at h
  · cases h
    exact Or.inl rfl
  · split at h
    · cases h
      exact Or.inr rfl
    · exact nomatch h

private theorem remOp_error {t : IntTy} {a b : BitVec (bits t)} {k : Trap}
    (h : remOp t a b = .error k) : k = .divByZero ∨ k = .overflow := by
  unfold remOp at h
  split at h
  · cases h
    exact Or.inl rfl
  · split at h
    · cases h
      exact Or.inr rfl
    · exact nomatch h

private theorem shlOp_error {t : IntTy} {a b : BitVec (bits t)} {k : Trap}
    (h : shlOp t a b = .error k) : k = .overflow := by
  unfold shlOp at h
  split at h
  · exact nomatch h
  · cases h
    rfl

private theorem shrOp_error {t : IntTy} {a b : BitVec (bits t)} {k : Trap}
    (h : shrOp t a b = .error k) : k = .overflow := by
  unfold shrOp at h
  split at h
  · exact nomatch h
  · cases h
    rfl

theorem binOp_error (op : BinOp) (t : IntTy) (a b : BitVec (bits t)) (k : Trap)
    (h : binOp op t a b = .error k) :
    (k = .overflow ∧
        ((∃ o : ArOp, op = .arith o .chk) ∨ op = .div ∨ op = .rem ∨ op = .shl ∨ op = .shr)) ∨
      (k = .divByZero ∧ (op = .div ∨ op = .rem)) := by
  cases op with
  | arith o m =>
    cases m with
    | chk =>
      simp only [binOp, arithOp] at h
      exact Or.inl ⟨checkRange_error h, Or.inl ⟨o, rfl⟩⟩
    | wrap => simp [binOp, arithOp] at h
    | sat => simp [binOp, arithOp] at h
  | div =>
    simp only [binOp] at h
    rcases divOp_error h with rfl | rfl
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
  | rem =>
    simp only [binOp] at h
    rcases remOp_error h with rfl | rfl
    · exact Or.inr ⟨rfl, Or.inr rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  | band => simp [binOp] at h
  | bor => simp [binOp] at h
  | bxor => simp [binOp] at h
  | shl =>
    simp only [binOp] at h
    exact Or.inl ⟨shlOp_error h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  | shr =>
    simp only [binOp] at h
    exact Or.inl ⟨shrOp_error h, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  | shlw => simp [binOp] at h

theorem negOp_error (t : IntTy) (a : BitVec (bits t)) (k : Trap) (h : negOp t a = .error k) :
    k = .overflow :=
  checkRange_error h

private theorem intRes_trap {t : IntTy} {x : Except Trap (BitVec (bits t))} {k : Trap}
    (h : intRes t x = .trap k) : x = .error k := by
  cases x with
  | ok r => exact nomatch h
  | error k' =>
    cases h
    rfl

theorem evalUn_trap (op : UnOp) (v : Val) (k : Trap) (h : evalUn op v = .trap k) :
    op = .neg ∧ k = .overflow := by
  cases op <;> cases v <;> simp [evalUn] at h
  exact ⟨rfl, negOp_error _ _ _ (intRes_trap h)⟩

theorem evalBin_trap (op : BinOp) (v1 v2 : Val) (k : Trap) (h : evalBin op v1 v2 = .trap k) :
    (k = .overflow ∧
        ((∃ o : ArOp, op = .arith o .chk) ∨ op = .div ∨ op = .rem ∨ op = .shl ∨ op = .shr)) ∨
      (k = .divByZero ∧ (op = .div ∨ op = .rem)) := by
  cases v1 with
  | int t a =>
    simp only [evalBin] at h
    split at h
    · exact binOp_error op t a _ k (intRes_trap h)
    · exact nomatch h
  | bool _ => simp [evalBin] at h
  | unit => simp [evalBin] at h
  | arr _ => simp [evalBin] at h

theorem evalCmp_no_trap (op : CmpOp) (v1 v2 : Val) (k : Trap) : evalCmp op v1 v2 ≠ .trap k := by
  intro h
  cases v1 with
  | int t a =>
    simp only [evalCmp] at h
    split at h <;> exact nomatch h
  | bool a =>
    simp only [evalCmp] at h
    cases op <;> cases v2 <;> simp [boolCmp] at h
  | unit => simp [evalCmp] at h
  | arr _ => simp [evalCmp] at h

theorem evalCast_no_trap (c : CastK) (t : IntTy) (v : Val) (k : Trap) :
    evalCast c t v ≠ .trap k := by
  intro h
  cases v <;> simp [evalCast] at h

theorem lenVal_no_trap (v : Val) (k : Trap) : lenVal v ≠ .trap k := by
  intro h
  cases v <;> simp [lenVal] at h

theorem indexVal_trap (va vi : Val) (k : Trap) (h : indexVal va vi = .trap k) : k = .bounds := by
  cases va with
  | arr vs =>
    simp only [indexVal] at h
    split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · cases h
        rfl
  | int _ _ => simp [indexVal] at h
  | bool _ => simp [indexVal] at h
  | unit => simp [indexVal] at h

theorem readAt_trap (v : Val) (ks : List Val) (k : Trap) (h : readAt v ks = .trap k) :
    k = .bounds := by
  induction ks generalizing v with
  | nil => simp [readAt] at h
  | cons i ks ih =>
    simp only [readAt] at h
    cases hv : indexVal v i with
    | ok w =>
      rw [hv, Res.bind_ok] at h
      exact ih w h
    | trap k' =>
      rw [hv, Res.bind_trap] at h
      cases h
      exact indexVal_trap v i _ hv
    | stuck =>
      rw [hv, Res.bind_stuck] at h
      exact nomatch h
    | timeout =>
      rw [hv, Res.bind_timeout] at h
      exact nomatch h

theorem writeAt_trap (old : Val) (ks : List Val) (w : Val) (k : Trap)
    (h : writeAt old ks w = .trap k) : k = .bounds := by
  induction ks generalizing old with
  | nil => simp [writeAt] at h
  | cons i ks ih =>
    cases old with
    | arr vs =>
      simp only [writeAt] at h
      split at h
      · exact nomatch h
      · split at h
        · cases h
          rfl
        · rename_i o _
          cases hw : writeAt o ks w with
          | ok nw =>
            rw [hw] at h
            exact nomatch h
          | trap k' =>
            rw [hw] at h
            cases h
            exact ih o hw
          | stuck =>
            rw [hw] at h
            exact nomatch h
          | timeout =>
            rw [hw] at h
            exact nomatch h
    | int _ _ => simp [writeAt] at h
    | bool _ => simp [writeAt] at h
    | unit => simp [writeAt] at h

end StaveCore
