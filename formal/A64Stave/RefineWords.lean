import A64Stave.RefineTac

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64Run (umulh)

section
variable {n : Nat} (x y z : BitVec n)

theorem rem_of_div : x - x / y * y = x % y := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.div_add_mod x.toNat y.toNat
  have h2 : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
  have h3 := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2 h3)]
  rw [Nat.mul_comm] at h1
  rw [show 2 ^ n - x.toNat / y.toNat * y.toNat + x.toNat = x.toNat % y.toNat + 2 ^ n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem rem_of_div' : x - y * (x / y) = x % y := by rw [BitVec.mul_comm, rem_of_div]

theorem shl_mul (k : Nat) : x <<< k = x * BitVec.ofNat n (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod_mod]

theorem shl_lit (k : Nat) (_ : Nat.ble k 64 = true) : x <<< k = x * BitVec.ofNat n (2 ^ k) := shl_mul x k

theorem shr_div (k : Nat) (h : k < n) : x >>> k = x / BitVec.ofNat n (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

theorem and_rem (k : Nat) (h : k < n) : x &&& BitVec.ofNat n (2 ^ k - 1) = x % BitVec.ofNat n (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 ^ k < 2 ^ n := Nat.pow_lt_pow_right (by decide) h
  have h2 := Nat.two_pow_pos k
  rw [BitVec.toNat_and, BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem mul_mul (a b : Nat) : x * BitVec.ofNat n a * BitVec.ofNat n b = x * BitVec.ofNat n (a * b) := by
  rw [BitVec.mul_assoc, ← BitVec.ofNat_mul]

theorem mul_add (a b : Nat) : x * BitVec.ofNat n a + x * BitVec.ofNat n b = x * BitVec.ofNat n (a + b) := by
  rw [← BitVec.mul_add, ← BitVec.ofNat_add]

theorem mul_succ (a : Nat) : x * BitVec.ofNat n a + x = x * BitVec.ofNat n (a + 1) := by
  rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one]

theorem mul_succ' (a : Nat) : x + x * BitVec.ofNat n a = x * BitVec.ofNat n (a + 1) := by rw [BitVec.add_comm, mul_succ]

theorem mul_sub (a b : Nat) (h : Nat.ble b a = true) : x * BitVec.ofNat n a - x * BitVec.ofNat n b = x * BitVec.ofNat n (a - b) := by
  have e : a = (a - b) + b := (Nat.sub_add_cancel (Nat.le_of_ble_eq_true h)).symm
  conv => lhs; rw [e]
  rw [← mul_add, BitVec.add_sub_cancel]

theorem mul_pred (a : Nat) (h : Nat.ble 1 a = true) : x * BitVec.ofNat n a - x = x * BitVec.ofNat n (a - 1) := by
  rw [← mul_sub x a 1 h, BitVec.mul_one]

theorem bit_zero (h : (decide (0 < n)) = true) : x.getLsbD 0 = (x &&& 1#n == 1#n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_one]
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [e]
    · simp [Nat.ne_of_gt h]
  · have := congrArg (fun v : BitVec n => v.getLsbD 0) e
    simpa [of_decide_eq_true h] using this

theorem bit_nat (h : (decide (1 < n)) = true) : (x &&& 1#n = 1#n) = (x.toNat % 2 = 1) := by
  have h := of_decide_eq_true h
  have := and_rem x 1 h
  rw [show 2 ^ 1 - 1 = 1 from rfl] at this
  rw [this, ← BitVec.toNat_inj, BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h),
    Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]

theorem bit_low (x : BitVec 64) : (x.setWidth 32 &&& 1#32 = 1#32) = (x &&& 1#64 = 1#64) := by
  rw [bit_nat _ rfl, bit_nat _ rfl, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]

theorem low_mask (x : BitVec 64) (k : Nat) (h : Nat.ble k 4294967295 = true) : ((x &&& BitVec.ofNat 64 k).setWidth 32).setWidth 64 = x &&& BitVec.ofNat 64 k := by
  have h := Nat.le_of_ble_eq_true h
  apply BitVec.eq_of_toNat_eq
  have h1 : (x &&& BitVec.ofNat 64 k).toNat ≤ k := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.le_trans Nat.and_le_right (Nat.mod_le _ _)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show (x &&& BitVec.ofNat 64 k).toNat < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]

theorem ne_or_one (h : 0 < n) : x ||| 1#n ≠ 0#n := fun e => by simpa using (or_one_ne x (decide_eq_true h)).mp e

end

theorem magic_nat {a M d P t : Nat} (h1 : P ≤ M * d) (h2 : M * d ≤ P + t) (h3 : a * t < P) : a * M / P = a / d := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · omega
    · exact h
  have e : a * M * d = a * (M * d) := Nat.mul_assoc _ _ _
  apply Nat.div_eq_of_lt_le
  · have h4 : a / d * d ≤ a := Nat.div_mul_le_self _ _
    refine Nat.le_of_mul_le_mul_right (c := d) ?_ hd
    calc a / d * P * d = a / d * d * P := by rw [Nat.mul_right_comm]
      _ ≤ a * P := Nat.mul_le_mul_right _ h4
      _ ≤ a * (M * d) := Nat.mul_le_mul_left _ h1
      _ = a * M * d := e.symm
  · have h4 : a < (a / d + 1) * d := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ a hd
    refine Nat.lt_of_mul_lt_mul_right (a := d) ?_
    calc a * M * d = a * (M * d) := e
      _ ≤ a * (P + t) := Nat.mul_le_mul_left _ h2
      _ = a * P + a * t := Nat.mul_add _ _ _
      _ < a * P + P := by omega
      _ = (a + 1) * P := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (a / d + 1) * d * P := Nat.mul_le_mul_right _ h4
      _ = (a / d + 1) * P * d := by rw [Nat.mul_right_comm]

def magicD (M s : Nat) : Nat := (2 ^ s + M - 1) / M

def magicOk (w M s : Nat) : Bool := Nat.ble (2 ^ s) (M * magicD M s) && Nat.ble (M * magicD M s) (2 ^ s + 2 ^ (s - w)) && Nat.ble w s && Nat.blt (magicD M s) (2 ^ w)

theorem magicOk_ok {w M s a : Nat} (h : magicOk w M s = true) (ha : a < 2 ^ w) : a * M / 2 ^ s = a / magicD M s ∧ magicD M s < 2 ^ w := by
  unfold magicOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨magic_nat h.1.1.1 h.1.1.2 ?_, h.2⟩
  calc a * 2 ^ (s - w) < 2 ^ w * 2 ^ (s - w) := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
    _ = 2 ^ s := by rw [← Nat.pow_add]; congr 1; have := h.1.2; omega

simproc_decl magicOf (magicOk _ _ _) := Ir.Code.closedValue
simproc_decl magicDOf (magicD _ _) := Ir.Code.closedValue

def magicOk32 (M s : Nat) : Bool := magicOk 32 M s && Nat.blt M (2 ^ 32)

simproc_decl magic32Of (magicOk32 _ _) := Ir.Code.closedValue

theorem umulh_nat (a b : BitVec 64) : (umulh a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  unfold umulh
  have h : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' a.isLt b.isLt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h)]

theorem umulh_shr (a : BitVec 64) (M s : Nat) (h : magicOk 64 (M % 2 ^ 64) (64 + s) = true) :
    umulh a (BitVec.ofNat 64 M) >>> s = a / BitVec.ofNat 64 (magicD (M % 2 ^ 64) (64 + s)) := by
  obtain ⟨h1, h2⟩ := magicOk_ok h a.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, umulh_nat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, BitVec.toNat_ofNat, h1, BitVec.toNat_udiv,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]

theorem umulh_all (a : BitVec 64) (M : Nat) (h : magicOk 64 (M % 2 ^ 64) 64 = true) :
    umulh a (BitVec.ofNat 64 M) = a / BitVec.ofNat 64 (magicD (M % 2 ^ 64) 64) := by
  have := umulh_shr a M 0 h
  rwa [BitVec.ushiftRight_zero] at this

theorem mul_shr (a : BitVec 32) (M s : Nat) (h : magicOk32 M s = true) :
    (a.setWidth 64 * BitVec.ofNat 64 M) >>> s = (a / BitVec.ofNat 32 (magicD M s)).setWidth 64 := by
  unfold magicOk32 at h
  rw [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h1, h2⟩ := magicOk_ok h.1 a.isLt
  have h3 : a.toNat * M < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' a.isLt h.2
  have h4 := a.isLt
  have h5 := h.2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show a.toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show M < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a.toNat * M < 2 ^ 64 by omega),
    Nat.shiftRight_eq_div_pow, h1, Nat.mod_eq_of_lt h2]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).symm

theorem umulh_add (a : BitVec 64) (M s : Nat) (h : magicOk 64 (2 ^ 64 + M % 2 ^ 64) (65 + s) = true) :
    (umulh a (BitVec.ofNat 64 M) + (a - umulh a (BitVec.ofNat 64 M)) >>> 1) >>> s = a / BitVec.ofNat 64 (magicD (2 ^ 64 + M % 2 ^ 64) (65 + s)) := by
  obtain ⟨h1, h2⟩ := magicOk_ok h a.isLt
  have h3 := a.isLt
  have h4 : (umulh a (BitVec.ofNat 64 M)).toNat ≤ a.toNat := by
    rw [umulh_nat]
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm (2 ^ 64)]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (BitVec.isLt _))
  have h5 : (umulh a (BitVec.ofNat 64 M)).toNat = a.toNat * (M % 2 ^ 64) / 2 ^ 64 := by rw [umulh_nat, BitVec.toNat_ofNat]
  have h6 : a.toNat * (2 ^ 64 + M % 2 ^ 64) / 2 ^ 64 = a.toNat + a.toNat * (M % 2 ^ 64) / 2 ^ 64 := by
    rw [Nat.mul_add, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, ← h1,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show 65 + s = 64 + (1 + s) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, h6, Nat.pow_add,
    ← Nat.div_div_eq_div_mul, ← h5]
  congr 1
  generalize (umulh a (BitVec.ofNat 64 M)).toNat = q at h4
  omega

theorem umulh_add' (a : BitVec 64) (M s : Nat) (h : magicOk 64 (2 ^ 64 + M % 2 ^ 64) (65 + s) = true) :
    ((a - umulh a (BitVec.ofNat 64 M)) >>> 1 + umulh a (BitVec.ofNat 64 M)) >>> s = a / BitVec.ofNat 64 (magicD (2 ^ 64 + M % 2 ^ 64) (65 + s)) := by
  rw [BitVec.add_comm]; exact umulh_add a M s h

theorem sdiv_same {n : Nat} (x y : BitVec n) : A64Run.sdiv x y = x.sdiv y := by
  unfold A64Run.sdiv
  split
  · rename_i h
    have h : y.toInt = 0 := eq_of_beq h
    have : y = 0#n := BitVec.eq_of_toInt_eq (by rw [h, BitVec.toInt_zero])
    subst this
    rw [BitVec.sdiv_zero]
  · exact BitVec.eq_of_toInt_eq (by rw [BitVec.toInt_ofInt, BitVec.toInt_sdiv])

simproc_decl bleOf (Nat.ble _ _) := Ir.Code.closedValue

theorem rem_of_sdiv {n : Nat} (x y : BitVec n) : x - x.sdiv y * y = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  have h : x.toInt.tmod y.toInt = x.toInt - x.toInt.tdiv y.toInt * y.toInt := by
    have := Int.tdiv_mul_add_tmod x.toInt y.toInt
    omega
  have e : (x - x.sdiv y * y) = BitVec.ofInt n (x.toInt.tmod y.toInt) := by
    rw [h, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg]
    congr 2
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]
  rw [e, ← BitVec.toInt_srem, BitVec.ofInt_toInt]

theorem rem_of_sdiv' {n : Nat} (x y : BitVec n) : x - y * x.sdiv y = x.srem y := by rw [BitVec.mul_comm, rem_of_sdiv]

theorem low6 (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show 63 % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem low5 (x : BitVec 32) : (x &&& 31#32).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show 31 % 2 ^ 32 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

macro "words_norm" ts:(Lean.Parser.Tactic.simpArgs)? l:(Lean.Parser.Tactic.location)? : tactic => do
  let more := match ts with | some ts => ts.raw[1].getSepArgs | none => #[]
  let more : Lean.Syntax.TSepArray [`Lean.Parser.Tactic.simpStar, `Lean.Parser.Tactic.simpErase, `Lean.Parser.Tactic.simpLemma] "," := ⟨Lean.mkSepArray more (Lean.mkAtom ",")⟩
  `(tactic| simp -implicitDefEqProofs only [rem_of_div, rem_of_div', rem_of_sdiv, rem_of_sdiv', umulh_add, umulh_add', umulh_shr, umulh_all, mul_shr, ↓magicOf, ↓magic32Of, ↓magicDOf, sdiv_same, shl_lit, mul_mul, mul_add, mul_succ, mul_succ', mul_sub, mul_pred, ↓bleOf, BitVec.reduceMul,
    BitVec.setWidth_setWidth_of_le, Nat.reduceMod, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    BitVec.reduceXOr, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceNot, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceSetWidth, BitVec.reduceEq, BitVec.reduceNe, BitVec.reduceULT, BitVec.reduceULE,
    BitVec.reduceSLT, BitVec.reduceSLE, Nat.reduceLT, Nat.reduceLeDiff, BitVec.reduceOfNat, BitVec.setWidth_eq, BitVec.getLsbD_setWidth, bit_zero, bit_low, low_mask, low6, low5, Nat.mod_mod, decide_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false, bne_iff_ne, beq_iff_eq, ne_eq, not_true_eq_false, not_false_eq_true,
    Bool.false_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_eq_false_iff_ne, ↓reduceIte, ite_true, ite_false, ite_not, $more,*] $(l)?)

section
variable {n : Nat} (x : BitVec n) (a b : Nat)

theorem xor_lits : x ^^^ BitVec.ofNat n a ^^^ BitVec.ofNat n b = x ^^^ (BitVec.ofNat n a ^^^ BitVec.ofNat n b) := BitVec.xor_assoc _ _ _
theorem and_lits : x &&& BitVec.ofNat n a &&& BitVec.ofNat n b = x &&& (BitVec.ofNat n a &&& BitVec.ofNat n b) := BitVec.and_assoc _ _ _
theorem or_lits : x ||| BitVec.ofNat n a ||| BitVec.ofNat n b = x ||| (BitVec.ofNat n a ||| BitVec.ofNat n b) := BitVec.or_assoc _ _ _
theorem add_lits : x + BitVec.ofNat n a + BitVec.ofNat n b = x + (BitVec.ofNat n a + BitVec.ofNat n b) := BitVec.add_assoc _ _ _

end

macro "words_bits" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp -implicitDefEqProofs only [BitVec.setWidth_xor, BitVec.setWidth_and, BitVec.setWidth_or, BitVec.setWidth_add, BitVec.setWidth_mul, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq, BitVec.setWidth_ofNat_of_le, BitVec.setWidth_not, xor_lits, and_lits, or_lits, add_lits,
    BitVec.reduceXOr, BitVec.reduceAnd, BitVec.reduceOr, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceLeDiff] $(l)?)

elab "words_calm " t:tacticSeq : tactic =>
  Lean.tryCatchRuntimeEx (Lean.Elab.Tactic.evalTactic t) fun err => do
    let text ← err.toMessageData.toString
    Lean.throwError text

macro "words_div" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp -implicitDefEqProofs only [shr_div, Nat.reduceLT, Nat.reducePow, BitVec.reduceOfNat] $(l)?)

theorem cons_eq {α : Type} {a b : α} {as bs : List α} (h : a = b) (t : as = bs) : a :: as = b :: bs := h ▸ t ▸ rfl

theorem and7 (x : BitVec 32) : x &&& 7#32 = 0#32 ∨ x &&& 7#32 = 1#32 ∨ x &&& 7#32 = 2#32 ∨ x &&& 7#32 = 3#32 ∨ x &&& 7#32 = 4#32 ∨ x &&& 7#32 = 5#32 ∨ x &&& 7#32 = 6#32 ∨ x &&& 7#32 = 7#32 := by
  have h : (x &&& 7#32).toNat < 8 := by rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  generalize x &&& 7#32 = y at h
  words_omega

macro "words_same" : tactic => `(tactic| first | with_reducible rfl | words_calm (with_reducible ac_rfl))

macro "words" : tactic =>
  `(tactic| first
    | words_calm words_same
    | words_calm ((try words_norm [*]) <;> words_same)
    | words_calm ((try words_norm at *) <;> (try words_div at *) <;> words_same)
    | words_calm ((try words_norm at *) <;> (try words_bits at *) <;> (try words_div at *) <;> words_same)
    | words_calm bv_omega
    | words_calm words_omega
    | words_calm words_signed
    | words_calm ((repeat' split) <;> first | words_same | words_omega | words_signed)
    | words_calm grind
    | words_calm ((repeat' split) <;> grind))

macro "words_done" ts:(Lean.Parser.Tactic.simpArgs)? : tactic => `(tactic| (words_calm ((try words_norm $(ts)?) <;> (try words_norm [*]))) <;> words)

macro "refine_auto" "[" hs:num,* "]" n:num "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (refine_total; refine_start [$hs,*] $n [$ts,*]; refine_cases h <;> words_done [$ts,*]))

macro "refine_words" : tactic => `(tactic| (repeat' first | with_reducible rfl | apply cons_eq | (apply congrArg A64Stave.U; words_done) | (apply congrArg A64Stave.I; words_done)))

macro "refine_from " h:term : tactic =>
  `(tactic| (first
    | (refine Goes.cast (by apply $h <;> first | assumption | (refine_eval [*]; done)) ?_)
    | (refine From.cast (by apply $h <;> first | assumption | (refine_eval [*]; done)) ?_)) <;> refine_words)

end A64Stave
