import X64Leaf.Sym.Alu

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymCond SymEnv SymBin evalSymExpr evalSymCond evalSymBin evalSymCmp)

theorem FlagRel.none {ρ : SymEnv} (m : Option Bool) : FlagRel ρ none m := fun _ h => by cases h

theorem FlagRel.some {ρ : SymEnv} {c : SymCond} {v : Bool} (h : evalSymCond ρ c = v) :
    FlagRel ρ (some c) (some v) := fun _ hc => by cases hc; rw [h]

theorem setWidth_idem {k : Nat} (hk : k ≤ 64) (v : BitVec 64) :
    ((v.setWidth k).setWidth 64).setWidth k = v.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, show i < 64 by omega]

theorem setWidth_inj {k : Nat} (hk : k ≤ 64) {u v : BitVec k} (h : u.setWidth 64 = v.setWidth 64) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (fun z => z.getLsbD i) h
  simpa only [BitVec.getLsbD_setWidth, show i < 64 by omega, decide_true, Bool.true_and] using this

theorem trunc_idem (wd : X64.Width) (v : BitVec 64) : X64.trunc wd (X64.trunc wd v) = X64.trunc wd v := by
  cases wd
  · exact congrArg (BitVec.setWidth 64) (setWidth_idem (k := 8) (by decide) v)
  · exact congrArg (BitVec.setWidth 64) (setWidth_idem (k := 16) (by decide) v)
  · exact congrArg (BitVec.setWidth 64) (setWidth_idem (k := 32) (by decide) v)
  · rfl

theorem trunc_lsb (wd : X64.Width) (v : BitVec 64) (i : Nat) :
    (X64.trunc wd v).getLsbD i = (decide (i < wd.bits) && v.getLsbD i) := by
  cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.getLsbD_setWidth]
  · by_cases h : i < 8
    · simp [h, show i < 64 by omega]
    · simp [h]
  · by_cases h : i < 16
    · simp [h, show i < 64 by omega]
    · simp [h]
  · by_cases h : i < 32
    · simp [h, show i < 64 by omega]
    · simp [h]
  · by_cases h : i < 64
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge v i (by omega)]

theorem trunc_ext {wd : X64.Width} {u v : BitVec 64} (h : ∀ i, i < wd.bits → u.getLsbD i = v.getLsbD i) :
    X64.trunc wd u = X64.trunc wd v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [trunc_lsb, trunc_lsb]
  by_cases hi : i < wd.bits
  · simp [hi, h i hi]
  · simp [hi]

theorem trunc_bit {wd : X64.Width} {u v : BitVec 64} (h : X64.trunc wd u = X64.trunc wd v) {i : Nat}
    (hi : i < wd.bits) : u.getLsbD i = v.getLsbD i := by
  have := congrArg (fun z => z.getLsbD i) h
  simpa only [trunc_lsb, hi, decide_true, Bool.true_and] using this

theorem bits_le_aw (wd : X64.Width) : wd.bits ≤ (awOf wd).bits := by cases wd <;> decide

theorem mask_getLsbD (aw : A64.Width) (v : BitVec 64) (i : Nat) :
    (A64.State.maskWidth aw v).getLsbD i = (decide (i < aw.bits) && v.getLsbD i) := by
  cases aw
  · exact trunc_lsb .d v i
  · exact trunc_lsb .q v i

theorem trunc_mask (wd : X64.Width) (v : BitVec 64) :
    X64.trunc wd (A64.State.maskWidth (awOf wd) v) = X64.trunc wd v := by
  apply trunc_ext
  intro i hi
  rw [mask_getLsbD]
  simp [Nat.lt_of_lt_of_le hi (bits_le_aw wd)]

theorem trunc_toNat (wd : X64.Width) (v : BitVec 64) : (X64.trunc wd v).toNat = v.toNat % 2 ^ wd.bits := by
  cases wd <;> simp only [X64.trunc, X64.Width.bits, BitVec.toNat_setWidth] <;> omega

theorem trunc_add (wd : X64.Width) {u u' v v' : BitVec 64} (h1 : X64.trunc wd u = X64.trunc wd u')
    (h2 : X64.trunc wd v = X64.trunc wd v') : X64.trunc wd (u + v) = X64.trunc wd (u' + v') := by
  have h1 := congrArg BitVec.toNat h1
  have h2 := congrArg BitVec.toNat h2
  apply BitVec.eq_of_toNat_eq
  rw [trunc_toNat, trunc_toNat] at h1 h2 ⊢
  rw [BitVec.toNat_add, BitVec.toNat_add]
  cases wd <;> simp only [X64.Width.bits] at h1 h2 ⊢ <;> omega

theorem trunc_sub (wd : X64.Width) {u u' v v' : BitVec 64} (h1 : X64.trunc wd u = X64.trunc wd u')
    (h2 : X64.trunc wd v = X64.trunc wd v') : X64.trunc wd (u - v) = X64.trunc wd (u' - v') := by
  have h1 := congrArg BitVec.toNat h1
  have h2 := congrArg BitVec.toNat h2
  apply BitVec.eq_of_toNat_eq
  rw [trunc_toNat, trunc_toNat] at h1 h2 ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_sub]
  have := u.isLt; have := u'.isLt; have := v.isLt; have := v'.isLt
  cases wd <;> simp only [X64.Width.bits] at h1 h2 ⊢ <;> omega

theorem trunc_not (wd : X64.Width) {u u' : BitVec 64} (h1 : X64.trunc wd u = X64.trunc wd u') :
    X64.trunc wd (~~~u) = X64.trunc wd (~~~u') := by
  apply trunc_ext
  intro i hi
  rw [BitVec.getLsbD_not, BitVec.getLsbD_not, trunc_bit h1 hi]

theorem trunc_mask_of {wd : X64.Width} {u x : BitVec 64} (h : u = X64.trunc wd x) :
    X64.trunc wd (A64.State.maskWidth (awOf wd) u) = X64.trunc wd x := by
  rw [trunc_mask, h, trunc_idem]

section Values

variable {ρ : SymEnv} {wd : X64.Width} {a b : SymExpr} {x y : BitVec 64}

theorem eval_add (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (.bin .add (awOf wd) a b)) = X64.trunc wd (x + y) := by
  simp only [evalSymExpr, evalSymBin]
  rw [trunc_mask]
  exact trunc_add wd (trunc_mask_of ha) (trunc_mask_of hb)

theorem eval_sub (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (.bin .sub (awOf wd) a b)) = X64.trunc wd (x - y) := by
  simp only [evalSymExpr, evalSymBin]
  rw [trunc_mask]
  exact trunc_sub wd (trunc_mask_of ha) (trunc_mask_of hb)

theorem eval_and (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (.bin .and (awOf wd) a b)) = X64.trunc wd (x &&& y) := by
  simp only [evalSymExpr, evalSymBin]
  rw [trunc_mask]
  apply trunc_ext
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, trunc_bit (trunc_mask_of ha) hi, trunc_bit (trunc_mask_of hb) hi]

theorem eval_or (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (.bin .or (awOf wd) a b)) = X64.trunc wd (x ||| y) := by
  simp only [evalSymExpr, evalSymBin]
  rw [trunc_mask]
  apply trunc_ext
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, trunc_bit (trunc_mask_of ha) hi, trunc_bit (trunc_mask_of hb) hi]

theorem eval_xor (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (.bin .xor (awOf wd) a b)) = X64.trunc wd (x ^^^ y) := by
  simp only [evalSymExpr, evalSymBin]
  rw [trunc_mask]
  apply trunc_ext
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_xor, trunc_bit (trunc_mask_of ha) hi, trunc_bit (trunc_mask_of hb) hi]

theorem eval_logicAnd (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (logicE .and wd a b)) = X64.trunc wd (x &&& y) := by
  unfold logicE
  split
  · rename_i h
    rw [ha, trunc_idem]
    have hxy : X64.trunc wd x = X64.trunc wd y := by rw [← ha, ← hb, h]
    apply trunc_ext
    intro i hi
    rw [BitVec.getLsbD_and, ← trunc_bit hxy hi, Bool.and_self]
  · exact eval_and ha hb

theorem eval_logicOr (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y) :
    X64.trunc wd (evalSymExpr ρ (logicE .or wd a b)) = X64.trunc wd (x ||| y) := by
  unfold logicE
  split
  · rename_i h
    rw [ha, trunc_idem]
    have hxy : X64.trunc wd x = X64.trunc wd y := by rw [← ha, ← hb, h]
    apply trunc_ext
    intro i hi
    rw [BitVec.getLsbD_or, ← trunc_bit hxy hi, Bool.or_self]
  · exact eval_or ha hb

theorem eval_not (ha : evalSymExpr ρ a = X64.trunc wd x) :
    X64.trunc wd (evalSymExpr ρ (.un .not (awOf wd) a)) = X64.trunc wd (~~~x) := by
  simp only [evalSymExpr, A64Leaf.evalSymUn]
  rw [trunc_mask]
  exact trunc_not wd (by rw [ha, trunc_idem])

theorem eval_neg (ha : evalSymExpr ρ a = X64.trunc wd x) :
    X64.trunc wd (evalSymExpr ρ (.un .neg (awOf wd) a)) = X64.trunc wd (0#64 - x) := by
  simp only [evalSymExpr, A64Leaf.evalSymUn]
  rw [trunc_mask]
  exact trunc_sub wd rfl (by rw [ha, trunc_idem])

end Values

theorem msb_d (v : BitVec 64) : X64.msb .d v = (v.setWidth 32).msb := by
  rw [BitVec.msb_eq_getLsbD_last]
  simp [X64.msb, X64.Width.bits]

theorem msb_q (v : BitVec 64) : X64.msb .q v = v.msb := by
  rw [BitVec.msb_eq_getLsbD_last]; rfl

theorem low_of {u v : BitVec 64} (h : X64.trunc .d u = X64.trunc .d v) : u.setWidth 32 = v.setWidth 32 :=
  setWidth_inj (by decide) h

theorem low_trunc {u v : BitVec 64} (h : u = X64.trunc .d v) : u.setWidth 32 = v.setWidth 32 := by
  rw [h]; exact setWidth_idem (by decide) v

theorem msb_congr {wd : X64.Width} {u v : BitVec 64} (h : X64.trunc wd u = X64.trunc wd v) :
    X64.msb wd u = X64.msb wd v := trunc_bit h (by cases wd <;> decide)

theorem isZero_congr {wd : X64.Width} {u v : BitVec 64} (h : X64.trunc wd u = X64.trunc wd v) :
    X64.isZero wd u = X64.isZero wd v := by unfold X64.isZero; rw [h]

theorem zero_flag {wd : X64.Width} {u v : BitVec 64} (hw : wd = .d ∨ wd = .q)
    (h : X64.trunc wd u = X64.trunc wd v) : evalSymCmp .eq (awOf wd) u 0#64 = X64.isZero wd v := by
  rcases hw with rfl | rfl
  · rw [← isZero_congr h]
    simp only [evalSymCmp, awOf, X64.isZero, X64.trunc]
    apply beq_congr
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact setWidth_inj (by decide) h
  · rw [← isZero_congr h]; rfl

theorem zero_flag_narrow {wd : X64.Width} {u v : BitVec 64} (hw : wd = .b ∨ wd = .w)
    (h : X64.trunc wd u = X64.trunc wd v) : evalSymCmp .eq .w (X64.trunc wd u) 0#64 = X64.isZero wd v := by
  rw [← isZero_congr h]
  have hlt : (X64.trunc wd u).toNat < 2 ^ 32 := by
    rw [trunc_toNat]; rcases hw with rfl | rfl <;> simp only [X64.Width.bits] <;> omega
  simp only [evalSymCmp, X64.isZero]
  exact beq_congr (low_inj_z hlt (by decide))

theorem sign_flag {wd : X64.Width} {u v : BitVec 64} (hw : wd = .d ∨ wd = .q)
    (h : X64.trunc wd u = X64.trunc wd v) : evalSymCmp .slt (awOf wd) u 0#64 = X64.msb wd v := by
  rcases hw with rfl | rfl
  · rw [msb_d, ← low_of h, BitVec.msb_eq_toInt]; rfl
  · rw [msb_q, ← (show u = v from h), BitVec.msb_eq_toInt]; rfl

theorem sign_bit {ρ : SymEnv} {wd : X64.Width} {e : SymExpr} {v : BitVec 64} (hw : wd = .d ∨ wd = .q)
    (h : X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v) :
    evalSymCond ρ (.bit (awOf wd) e ((awOf wd).bits - 1)) = X64.msb wd v := by
  rcases hw with rfl | rfl
  · rw [← msb_congr h]
    simp [evalSymCond, awOf, X64.msb, X64.Width.bits, A64.Width.bits]
  · rw [← msb_congr h]; rfl

theorem zeroFlags_rel {ρ : SymEnv} {wd : X64.Width} {r : SymExpr} {v : BitVec 64} {g : X64.Flags}
    (h : X64.trunc wd (evalSymExpr ρ r) = X64.trunc wd v) (hc : g.cf = some false) (ho : g.of = some false)
    (hz : g.zf = some (X64.isZero wd v)) (hs : g.sf = some (X64.msb wd v)) : FlagsRel ρ (zeroFlags wd r) g := by
  have h0 : FlagRel ρ (some .ff) (some false) := FlagRel.some rfl
  cases wd with
  | b | w =>
    refine ⟨hc ▸ h0, FlagRel.none _, FlagRel.none _, ?_, FlagRel.none _, ho ▸ h0⟩
    rw [hz]
    refine FlagRel.some ?_
    change evalSymCmp .eq .w (evalSymExpr ρ (zextE _ r)) 0#64 = _
    rw [eval_zextE]
    exact zero_flag_narrow (by simp) h
  | d | q =>
    refine ⟨hc ▸ h0, FlagRel.none _, FlagRel.none _, ?_, ?_, ho ▸ h0⟩
    · rw [hz]; exact FlagRel.some (zero_flag (by simp) h)
    · rw [hs]; exact FlagRel.some (sign_flag (by simp) h)

theorem add_ov_32 (x y : BitVec 32) :
    ((x + y).toInt != x.toInt + y.toInt) = (x.msb == y.msb && (x + y).msb != x.msb) := by
  have h := BitVec.toInt_add x y
  have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
  have h3 := BitVec.le_toInt y; have h4 := BitVec.toInt_lt (x := y)
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, Bool.and_eq_true, beq_iff_eq, ne_eq, decide_eq_decide]
  unfold Int.bmod at h
  generalize (x + y).toInt = s at *
  generalize x.toInt = a at *
  generalize y.toInt = b at *
  simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.cast_ofNat_Int] at *
  split at h <;> omega

theorem add_ov_64 (x y : BitVec 64) :
    ((x + y).toInt != x.toInt + y.toInt) = (x.msb == y.msb && (x + y).msb != x.msb) := by
  have h := BitVec.toInt_add x y
  have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
  have h3 := BitVec.le_toInt y; have h4 := BitVec.toInt_lt (x := y)
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, Bool.and_eq_true, beq_iff_eq, ne_eq, decide_eq_decide]
  unfold Int.bmod at h
  generalize (x + y).toInt = s at *
  generalize x.toInt = a at *
  generalize y.toInt = b at *
  simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.cast_ofNat_Int] at *
  split at h <;> omega

theorem sub_ov_32 (x y : BitVec 32) :
    ((x - y).toInt != x.toInt - y.toInt) = (x.msb != y.msb && (x - y).msb != x.msb) := by
  have h : (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ 32) := BitVec.toInt_sub
  have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
  have h3 := BitVec.le_toInt y; have h4 := BitVec.toInt_lt (x := y)
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_decide]
  unfold Int.bmod at h
  generalize (x - y).toInt = s at *
  generalize x.toInt = a at *
  generalize y.toInt = b at *
  simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.cast_ofNat_Int] at *
  split at h <;> omega

theorem sub_ov_64 (x y : BitVec 64) :
    ((x - y).toInt != x.toInt - y.toInt) = (x.msb != y.msb && (x - y).msb != x.msb) := by
  have h : (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
  have h1 := BitVec.le_toInt x; have h2 := BitVec.toInt_lt (x := x)
  have h3 := BitVec.le_toInt y; have h4 := BitVec.toInt_lt (x := y)
  rw [BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, BitVec.msb_eq_toInt, Bool.eq_iff_iff]
  simp only [bne_iff_ne, Bool.and_eq_true, ne_eq, decide_eq_decide]
  unfold Int.bmod at h
  generalize (x - y).toInt = s at *
  generalize x.toInt = a at *
  generalize y.toInt = b at *
  simp only [Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.cast_ofNat_Int] at *
  split at h <;> omega

theorem flagsAdd_val (wd : X64.Width) (x y : BitVec 64) : (X64.flagsAdd wd x y false).1 = X64.trunc wd (x + y) := by
  simp [X64.flagsAdd]

theorem flagsSub_val (wd : X64.Width) (x y : BitVec 64) : (X64.flagsSub wd x y false).1 = X64.trunc wd (x - y) := by
  simp [X64.flagsSub]

theorem trunc_add_low (wd : X64.Width) (x y : BitVec 64) :
    X64.trunc wd (X64.trunc wd (x + y + (if false = true then 1#64 else 0#64))) = X64.trunc wd (x + y) := by
  rw [trunc_idem]; simp

theorem trunc_sub_low (wd : X64.Width) (x y : BitVec 64) :
    X64.trunc wd (X64.trunc wd (x - y - (if false = true then 1#64 else 0#64))) = X64.trunc wd (x - y) := by
  rw [trunc_idem]; simp

theorem low_add (x y : BitVec 64) : (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]; omega

theorem low_sub (x y : BitVec 64) : (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := y.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]; omega

section Flags

variable {ρ : SymEnv} {a b : SymExpr} {x y : BitVec 64}

theorem msb_n (wd : X64.Width) (v : BitVec 64) (h : wd = .b ∨ wd = .w) : X64.msb wd v = (v.setWidth wd.bits).msb := by
  rw [BitVec.msb_eq_getLsbD_last]
  rcases h with rfl | rfl <;> simp [X64.msb, X64.Width.bits]

theorem low_n {wd : X64.Width} {u v : BitVec 64} (h : wd = .b ∨ wd = .w) (hu : X64.trunc wd u = X64.trunc wd v) :
    u.setWidth wd.bits = v.setWidth wd.bits := by
  rcases h with rfl | rfl <;> exact setWidth_inj (by decide) hu

theorem narrow_bits {wd : X64.Width} (h : wd = .b ∨ wd = .w) : wd.bits = 8 ∨ wd.bits = 16 := by
  rcases h with rfl | rfl <;> simp [X64.Width.bits]

theorem ov_add_narrow {wd : X64.Width} (h : wd = .b ∨ wd = .w) (ha : evalSymExpr ρ a = X64.trunc wd x)
    (hb : evalSymExpr ρ b = X64.trunc wd y) : evalSymCond ρ (Leaf.ovNarrow .add wd.bits a b) =
      (X64.msb wd x == X64.msb wd y && X64.msb wd (X64.trunc wd (x + y + (if false = true then 1#64 else 0#64))) != X64.msb wd x) := by
  have hs : (x + y).setWidth wd.bits = x.setWidth wd.bits + y.setWidth wd.bits :=
    BitVec.setWidth_add _ _ (by cases wd <;> decide)
  rw [Leaf.ArithNarrow.ov_add (x := x) (y := y) (narrow_bits h) (low_n h (by rw [ha, trunc_idem])) (low_n h (by rw [hb, trunc_idem])),
    msb_congr (trunc_add_low wd x y), msb_n wd _ h, msb_n wd _ h, msb_n wd _ h, hs]

theorem ov_sub_narrow {wd : X64.Width} (h : wd = .b ∨ wd = .w) (ha : evalSymExpr ρ a = X64.trunc wd x)
    (hb : evalSymExpr ρ b = X64.trunc wd y) : evalSymCond ρ (Leaf.ovNarrow .sub wd.bits a b) =
      (X64.msb wd x != X64.msb wd y && X64.msb wd (X64.trunc wd (x - y - (if false = true then 1#64 else 0#64))) != X64.msb wd x) := by
  have hs : (x - y).setWidth wd.bits = x.setWidth wd.bits - y.setWidth wd.bits := by
    have hw : wd.bits ≤ 64 := by cases wd <;> decide
    rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ hw, BitVec.setWidth_neg_of_le hw, BitVec.sub_eq_add_neg]
  rw [Leaf.ArithNarrow.ov_sub (x := x) (y := y) (narrow_bits h) (low_n h (by rw [ha, trunc_idem])) (low_n h (by rw [hb, trunc_idem])),
    msb_congr (trunc_sub_low wd x y), msb_n wd _ h, msb_n wd _ h, msb_n wd _ h, hs]

theorem carry_narrow {wd : X64.Width} (h : wd = .b ∨ wd = .w) (ha : evalSymExpr ρ a = X64.trunc wd x)
    (hb : evalSymExpr ρ b = X64.trunc wd y) :
    evalSymCond ρ (.cmp .ult .w (.const (BitVec.ofNat 64 (2 ^ wd.bits - 1))) (.bin .add (awOf wd) a b)) =
      decide (2 ^ wd.bits ≤ (X64.trunc wd x).toNat + (X64.trunc wd y).toNat + false.toNat) := by
  have h1 := trunc_toNat wd x
  have h2 := trunc_toNat wd y
  generalize X64.trunc wd x = u at ha h1 ⊢
  generalize X64.trunc wd y = v at hb h2 ⊢
  rcases h with rfl | rfl <;>
    (simp only [evalSymCond, evalSymCmp, evalSymExpr, evalSymBin, awOf, A64.State.maskWidth, ha, hb, X64.Width.bits,
       BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.toNat_false, Nat.reducePow, Nat.reduceSub,
       Nat.reduceMod] at h1 h2 ⊢
     rw [Bool.eq_iff_iff]
     simp only [decide_eq_true_eq]
     refine Iff.trans ?_ decide_eq_true_iff.symm
     omega)

theorem addFlags_rel {wd : X64.Width} (ha : evalSymExpr ρ a = X64.trunc wd x)
    (hb : evalSymExpr ρ b = X64.trunc wd y) : FlagsRel ρ (addFlags wd a b) (X64.flagsAdd wd x y false).2 := by
  have hv := eval_add ha hb
  have hr := trunc_add_low wd x y
  have hz : X64.trunc wd (evalSymExpr ρ (.bin .add (awOf wd) a b)) =
      X64.trunc wd (X64.trunc wd (x + y + (if false = true then 1#64 else 0#64))) := hv.trans hr.symm
  cases wd with
  | b | w =>
    refine ⟨FlagRel.some (carry_narrow (by simp) ha hb), FlagRel.none _, FlagRel.none _, FlagRel.some ?_, FlagRel.none _,
      FlagRel.some (ov_add_narrow (by simp) ha hb)⟩
    change evalSymCmp .eq .w (evalSymExpr ρ (zextE _ _)) 0#64 = _
    rw [eval_zextE]
    exact zero_flag_narrow (by simp) hz
  | d =>
    refine ⟨FlagRel.some ?_, FlagRel.none _, FlagRel.none _, FlagRel.some (zero_flag (by simp) hz),
      FlagRel.some (sign_bit (by simp) hz), FlagRel.some ?_⟩
    · simp only [evalSymCond, awOf, A64Leaf.evalAddCarry, ha, hb, X64.Width.bits, X64.trunc,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat, Bool.toNat_false]
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, decide_eq_true_eq, ne_eq]; omega
    · simp only [evalSymCond, awOf, A64Leaf.evalAddOv]
      rw [low_trunc ha, low_trunc hb, add_ov_32, msb_d, msb_d, msb_d, low_of hr, low_add]
  | q =>
    refine ⟨FlagRel.some ?_, FlagRel.none _, FlagRel.none _, FlagRel.some (zero_flag (by simp) hz),
      FlagRel.some (sign_bit (by simp) hz), FlagRel.some ?_⟩
    · simp only [evalSymCond, awOf, A64Leaf.evalAddCarry, ha, hb]
      change ((BitVec.ofNat 64 (x.toNat + y.toNat)).toNat != x.toNat + y.toNat) =
        decide (2 ^ 64 ≤ x.toNat + y.toNat + 0)
      have := x.isLt; have := y.isLt
      rw [Bool.eq_iff_iff, BitVec.toNat_ofNat]; simp only [bne_iff_ne, decide_eq_true_eq, ne_eq]; omega
    · simp only [evalSymCond, awOf, A64Leaf.evalAddOv]
      rw [ha, hb, msb_q, msb_q, msb_q]
      change ((x + y).toInt != x.toInt + y.toInt) = _
      rw [add_ov_64]; simp [X64.trunc]

theorem subFlags_rel {wd : X64.Width} (ha : evalSymExpr ρ a = X64.trunc wd x)
    (hb : evalSymExpr ρ b = X64.trunc wd y) : FlagsRel ρ (subFlags wd a b) (X64.flagsSub wd x y false).2 := by
  have hv := eval_sub ha hb
  have hr := trunc_sub_low wd x y
  have hz : X64.trunc wd (evalSymExpr ρ (.bin .sub (awOf wd) a b)) =
      X64.trunc wd (X64.trunc wd (x - y - (if false = true then 1#64 else 0#64))) := hv.trans hr.symm
  unfold subFlags
  split
  · rename_i h0
    have hy : X64.trunc wd y = X64.trunc wd 0#64 := by
      rw [← hb, h0]; cases wd <;> rfl
    have hx : X64.trunc wd (X64.trunc wd (x - y - (if false = true then 1#64 else 0#64))) = X64.trunc wd x := by
      rw [hr, trunc_sub wd (rfl : X64.trunc wd x = X64.trunc wd x) hy, BitVec.sub_zero]
    have hm : X64.msb wd y = false := by rw [msb_congr hy]; cases wd <;> rfl
    refine zeroFlags_rel (v := X64.trunc wd (x - y - (if false = true then 1#64 else 0#64)))
      (by rw [ha, trunc_idem, hx]) ?_ ?_ rfl rfl
    · simp only [X64.flagsSub]
      rw [hy]
      have : (X64.trunc wd 0#64).toNat = 0 := by cases wd <;> rfl
      rw [this]
      exact congrArg some (decide_eq_false (by simp))
    · simp only [X64.flagsSub]
      rw [msb_congr hx, hm]
      simp
  · cases wd with
    | b | w =>
      refine ⟨FlagRel.some ?_, FlagRel.none _, FlagRel.none _, FlagRel.some ?_, FlagRel.none _, 
        FlagRel.some (ov_sub_narrow (by simp) ha hb)⟩
      · simp only [evalSymCond, A64Leaf.evalSubNoBorrow, ha, hb, trunc_toNat, X64.Width.bits,
          BitVec.toNat_setWidth, Bool.toNat_false]
        rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
      · change evalSymCmp .eq .w (evalSymExpr ρ (.bin .sub .w a b)) 0#64 = X64.isZero _ (X64.trunc _ _)
        rw [isZero_congr hr]
        simp only [evalSymExpr, evalSymBin, evalSymCmp, ha, hb, X64.isZero, A64.State.maskWidth]
        apply beq_congr
        rw [show BitVec.setWidth 32 0#64 = 0#32 from rfl, bv32_eq_zero, bv64_eq_zero]
        have := x.isLt; have := y.isLt
        simp only [trunc_toNat, BitVec.toNat_setWidth, BitVec.toNat_sub, X64.Width.bits]
        omega
    | d =>
      refine ⟨FlagRel.some ?_, FlagRel.none _, FlagRel.none _, FlagRel.some (zero_flag (by simp) hz),
        FlagRel.some (sign_bit (by simp) hz), FlagRel.some ?_⟩
      · simp only [evalSymCond, awOf, A64Leaf.evalSubNoBorrow, ha, hb, trunc_toNat, X64.Width.bits,
          BitVec.toNat_setWidth, Bool.toNat_false]
        rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
      · simp only [evalSymCond, awOf, A64Leaf.evalSubOv]
        rw [low_trunc ha, low_trunc hb, sub_ov_32, msb_d, msb_d, msb_d, low_of hr, low_sub]
    | q =>
      refine ⟨FlagRel.some ?_, FlagRel.none _, FlagRel.none _, FlagRel.some (zero_flag (by simp) hz),
        FlagRel.some (sign_bit (by simp) hz), FlagRel.some ?_⟩
      · simp only [evalSymCond, awOf, A64Leaf.evalSubNoBorrow, ha, hb]
        change (!decide (y.toNat ≤ x.toNat)) = decide (x.toNat < y.toNat + 0)
        rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]; omega
      · simp only [evalSymCond, awOf, A64Leaf.evalSubOv]
        rw [ha, hb, msb_q, msb_q, msb_q]
        change ((x - y).toInt != x.toInt - y.toInt) = _
        rw [sub_ov_64]; simp [X64.trunc]

theorem neg_ov_narrow {wd : X64.Width} (h : wd = .b ∨ wd = .w) (ha : evalSymExpr ρ a = X64.trunc wd x) :
    evalSymCond ρ (.cmp .eq .w a (.const (BitVec.ofNat 64 (2 ^ (wd.bits - 1))))) =
      (X64.msb wd 0#64 != X64.msb wd x && X64.msb wd (X64.trunc wd (0#64 - x - (if false = true then 1#64 else 0#64))) != X64.msb wd 0#64) := by
  rw [msb_congr (trunc_sub_low wd 0#64 x), msb_n wd _ h, msb_n wd _ h, msb_n wd _ h]
  simp only [evalSymCond, evalSymCmp, evalSymExpr, ha]
  have := x.isLt
  rcases h with rfl | rfl <;>
    (rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.msb_eq_decide, Bool.eq_iff_iff]
     simp only [X64.trunc, X64.Width.bits, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, ← BitVec.toNat_inj,
       BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reduceSub, Nat.reducePow]
     omega)

theorem negFlags_rel {wd : X64.Width} (ha : evalSymExpr ρ a = X64.trunc wd x) :
    FlagsRel ρ (negFlags wd a) (X64.flagsSub wd 0#64 x false).2 := by
  have hv := eval_neg ha
  have hr := trunc_sub_low wd 0#64 x
  have hn : X64.trunc wd (evalSymExpr ρ (.un .neg (awOf wd) a)) =
      X64.trunc wd (X64.trunc wd (0#64 - x - (if false = true then 1#64 else 0#64))) := hv.trans hr.symm
  have hcf : ∀ aw, (aw = A64.Width.w ∧ wd ≠ .q ∨ aw = .x ∧ wd = .q) →
      evalSymCmp .ne aw (evalSymExpr ρ a) 0#64 = decide ((X64.trunc wd 0#64).toNat < (X64.trunc wd x).toNat + 0) := by
    intro aw hw
    rw [ha, show (X64.trunc wd 0#64).toNat = 0 by cases wd <;> rfl]
    rcases hw with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
    · have hx := x.isLt
      simp only [evalSymCmp, bne]
      rw [Bool.eq_iff_iff, show BitVec.setWidth 32 0#64 = 0#32 from rfl]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, bv32_eq_zero,
        BitVec.toNat_setWidth, trunc_toNat]
      cases wd <;> simp only [X64.Width.bits]
      · omega
      · omega
      · omega
      · exact absurd rfl hq
    · change (!(x == 0#64)) = decide (0 < x.toNat + 0)
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq, bv64_eq_zero]
      omega
  have hzf : ∀ aw, (aw = A64.Width.w ∧ wd ≠ .q ∨ aw = .x ∧ wd = .q) → evalSymCmp .eq aw (evalSymExpr ρ a) 0#64 =
      X64.isZero wd (X64.trunc wd (0#64 - x - (if false = true then 1#64 else 0#64))) := by
    intro aw hw
    rw [isZero_congr hr, ha]
    have hx := x.isLt
    rcases hw with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
    · simp only [evalSymCmp, X64.isZero]
      apply beq_congr
      rw [show BitVec.setWidth 32 0#64 = 0#32 from rfl, bv32_eq_zero, bv64_eq_zero]
      simp only [BitVec.toNat_setWidth, trunc_toNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
      cases wd <;> simp only [X64.Width.bits]
      · omega
      · omega
      · omega
      · exact absurd rfl hq
    · simp only [evalSymCmp, X64.isZero]
      apply beq_congr
      rw [bv64_eq_zero, bv64_eq_zero]
      simp only [X64.trunc, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  cases wd with
  | b | w =>
    exact ⟨FlagRel.some (hcf .w (.inl ⟨rfl, by decide⟩)), FlagRel.none _, FlagRel.none _, FlagRel.some (hzf .w (.inl ⟨rfl, by decide⟩)),
      FlagRel.none _, FlagRel.some (neg_ov_narrow (by simp) ha)⟩
  | d =>
    refine ⟨FlagRel.some (hcf .w (.inl ⟨rfl, by decide⟩)), FlagRel.none _, FlagRel.none _, FlagRel.some (hzf .w (.inl ⟨rfl, by decide⟩)),
      FlagRel.some (sign_bit (wd := .d) (by simp) hn), FlagRel.some ?_⟩
    change evalSymCmp .eq .w (evalSymExpr ρ a) 0x8000_0000#64 = _
    simp only [evalSymCmp]
    rw [low_trunc ha, msb_d, msb_d, msb_d, low_of hr, low_sub, BitVec.msb_eq_decide, BitVec.msb_eq_decide,
      BitVec.msb_eq_decide, Bool.eq_iff_iff]
    have := (x.setWidth 32).isLt
    simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, ← BitVec.toNat_inj,
      BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at *
    omega
  | q =>
    refine ⟨FlagRel.some (hcf .x (.inr ⟨rfl, rfl⟩)), FlagRel.none _, FlagRel.none _, FlagRel.some (hzf .x (.inr ⟨rfl, rfl⟩)),
      FlagRel.some (sign_bit (wd := .q) (by simp) hn), FlagRel.some ?_⟩
    change evalSymCmp .eq .x (evalSymExpr ρ a) 0x8000_0000_0000_0000#64 = _
    simp only [evalSymCmp]
    rw [ha, msb_q, msb_q, msb_q, show X64.trunc .q (0#64 - x - (if false = true then 1#64 else 0#64)) = 0#64 - x from hr,
      BitVec.msb_eq_decide, BitVec.msb_eq_decide, BitVec.msb_eq_decide, Bool.eq_iff_iff]
    have := x.isLt
    simp only [beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_decide, ← BitVec.toNat_inj,
      BitVec.toNat_sub, BitVec.toNat_ofNat, X64.trunc] at *
    omega

theorem symBin_rel {wd : X64.Width} {op : X64.AluOp} {e : SymExpr} {f : SymFlags} (cf : Option Bool)
    (ha : evalSymExpr ρ a = X64.trunc wd x) (hb : evalSymExpr ρ b = X64.trunc wd y)
    (h : symBin op wd a b = some (e, f)) : ∃ v g, X64.aluBin op wd x y cf = .ok (v, g) ∧
      X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v ∧ FlagsRel ρ f g := by
  cases op <;> cases h
  case add =>
    exact ⟨_, _, rfl, (eval_add ha hb).trans (trunc_add_low wd x y).symm, addFlags_rel ha hb⟩
  case sub =>
    exact ⟨_, _, rfl, (eval_sub ha hb).trans (trunc_sub_low wd x y).symm, subFlags_rel ha hb⟩
  case cmp =>
    exact ⟨_, _, rfl, (eval_sub ha hb).trans (trunc_sub_low wd x y).symm, subFlags_rel ha hb⟩
  case and => exact ⟨_, _, rfl, eval_logicAnd ha hb, zeroFlags_rel (eval_logicAnd ha hb) rfl rfl rfl rfl⟩
  case test => exact ⟨_, _, rfl, eval_logicAnd ha hb, zeroFlags_rel (eval_logicAnd ha hb) rfl rfl rfl rfl⟩
  case or => exact ⟨_, _, rfl, eval_logicOr ha hb, zeroFlags_rel (eval_logicOr ha hb) rfl rfl rfl rfl⟩
  case xor => exact ⟨_, _, rfl, eval_xor ha hb, zeroFlags_rel (eval_xor ha hb) rfl rfl rfl rfl⟩

theorem symUn_rel {wd : X64.Width} {op : X64.UnOp} {f : SymFlags} {g : X64.Flags}
    (ha : evalSymExpr ρ a = X64.trunc wd x) (hf : FlagsRel ρ f g) :
    X64.trunc wd (evalSymExpr ρ (symUn op wd a f).1) = X64.trunc wd (X64.aluUn op wd x g).1 ∧
      FlagsRel ρ (symUn op wd a f).2 (X64.aluUn op wd x g).2 := by
  have h1 : evalSymExpr ρ (.const 1#64) = X64.trunc wd 1#64 := by cases wd <;> rfl
  cases op with
  | not => exact ⟨by change _ = X64.trunc wd (X64.trunc wd _); rw [trunc_idem]; exact eval_not ha, hf⟩
  | neg =>
    refine ⟨?_, negFlags_rel ha⟩
    change _ = X64.trunc wd (X64.flagsSub wd 0#64 x false).1
    rw [flagsSub_val, trunc_idem]; exact eval_neg ha
  | inc =>
    have h := addFlags_rel ha h1
    refine ⟨?_, ⟨hf.cf, h.pf, h.af, h.zf, h.sf, h.of⟩⟩
    change _ = X64.trunc wd (X64.flagsAdd wd x 1#64 false).1
    rw [flagsAdd_val, trunc_idem]; exact eval_add ha h1
  | dec =>
    have h := subFlags_rel ha h1
    refine ⟨?_, ⟨hf.cf, h.pf, h.af, h.zf, h.sf, h.of⟩⟩
    change _ = X64.trunc wd (X64.flagsSub wd x 1#64 false).1
    rw [flagsSub_val, trunc_idem]; exact eval_sub ha h1

end Flags

theorem merge_congr {wd : X64.Width} {u v : BitVec 64} (old : BitVec 64) (h : X64.trunc wd u = X64.trunc wd v) :
    X64.merge wd old u = X64.merge wd old v := by
  cases wd
  · exact congrArg (fun z => (old &&& 0xffff_ffff_ffff_ff00#64) ||| z) h
  · exact congrArg (fun z => (old &&& 0xffff_ffff_ffff_0000#64) ||| z) h
  · exact h
  · exact h

end X64Leaf
