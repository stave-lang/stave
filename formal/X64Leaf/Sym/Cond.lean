import X64Leaf.Sym.State

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymExpr SymCond SymCmp SymEnv SymBin SymUn evalSymExpr evalSymCond evalSymCmp evalSymBin
  simpConst simpNot simpAnd
  simpOr simpCanon normCond CanonIntsOk eval_simpNot eval_simpAnd eval_simpOr eval_simpCanon eval_simpConst
  eval_normCond)

abbrev CanonInts := List (Nat × Bool × Nat)

def isZ32 (ci : CanonInts) : SymExpr → Bool
  | .const v => v.toNat < 2 ^ 32
  | .var id => ci.any (fun p => p.1 == id && !p.2.1 && p.2.2 ≤ 32)
  | .un (.zext k) _ _ => k ≤ 32
  | .bin .add .w _ _ | .bin .sub .w _ _ | .bin .mul .w _ _ | .bin .and .w _ _ | .bin .or .w _ _
  | .bin .xor .w _ _ | .un .not .w _ | .un .neg .w _ => true
  | .bin .udiv .w _ _ | .bin .umod .w _ _ | .bin .lsl .w _ _ | .bin .lsr .w _ _ | .un .clz .w _ | .un .ones .w _ => true
  | .bin .and .x a b => isZ32 ci a || isZ32 ci b
  | .bin .or .x a b | .bin .xor .x a b => isZ32 ci a && isZ32 ci b
  | .load _ .b false _ _ | .load _ .h false _ _ | .load _ .w false _ _ => true
  | .ite _ a b => isZ32 ci a && isZ32 ci b
  | _ => false

def isS32 (ci : CanonInts) : SymExpr → Bool
  | .const v => (v.setWidth 32).signExtend 64 == v
  | .var id => ci.any (fun p => p.1 == id && ((p.2.1 && p.2.2 ≤ 32) || (!p.2.1 && p.2.2 ≤ 31)))
  | .un (.sext k) .x _ => k ≤ 32
  | .un (.zext k) _ _ => k ≤ 31
  | .load _ .b _ .x _ | .load _ .h _ .x _ | .load _ .w true .x _ => true
  | .load _ .b false _ _ | .load _ .h false _ _ => true
  | .ite _ a b => isS32 ci a && isS32 ci b
  | _ => false

def widen (ci : CanonInts) (op : SymCmp) (wd : A64.Width) (a b : SymExpr) : A64.Width :=
  match wd with
  | .x => .x
  | .w =>
    match op with
    | .eq | .ne => if (isZ32 ci a && isZ32 ci b) || (isS32 ci a && isS32 ci b) then .x else .w
    | .ult | .ule => if isZ32 ci a && isZ32 ci b then .x else .w
    | .slt | .sle => if isS32 ci a && isS32 ci b then .x else .w

def topE : A64.Width → BitVec 64
  | .w => 0xffff_ffff#64
  | .x => 0xffff_ffff_ffff_ffff#64

def cmpE (op : SymCmp) (wd : A64.Width) (a b : SymExpr) : SymCond :=
  match op, a, b with
  | op, .const x, .const y => if evalSymCmp op wd x y then .tt else .ff
  | .eq, .const x, b => .cmp .eq wd b (.const x)
  | .ne, .const x, b => .cmp .ne wd b (.const x)
  | .ult, a, .const x => if x == 0#64 then .ff else .cmp .ult wd a (.const x)
  | .ult, .const x, b =>
    if x == 0#64 then .cmp .ne wd b (.const 0#64)
    else if x == topE wd then .ff
    else .cmp .ult wd (.const x) b
  | .ule, a, .const x => if x == 0#64 then .cmp .eq wd a (.const 0#64) else .cmp .ule wd a (.const x)
  | .ule, .const x, b => if x == 0#64 then .tt else .cmp .ule wd (.const x) b
  | op, a, b => .cmp op wd a b

def orE (a b : SymCond) : SymCond :=
  match a, b with
  | .cmp .eq wd x (.const z), .cmp .slt wd' x' (.const z') =>
    if wd == wd' && x == x' && z == z' then .cmp .sle wd x (.const z) else simpOr a b
  | _, _ => simpOr a b

def andE (a b : SymCond) : SymCond :=
  match a, b with
  | .cmp .ne wd x (.const z), .cmp .sle wd' (.const z') x' =>
    if wd == wd' && x == x' && z == z' then .cmp .slt wd (.const z) x else simpAnd a b
  | _, _ => simpAnd a b

def tidyE (ci : CanonInts) (e : SymExpr) : SymExpr := simpCanon ci (simpConst e)

def cmpN (ci : CanonInts) (op : SymCmp) (wd : A64.Width) (a b : SymExpr) : SymCond :=
  match op, a, b with
  | .eq, .bin .sub .w x y, .const z =>
    if z == 0#64 then cmpE .eq (widen ci .eq .w x y) x y
    else cmpE .eq (widen ci .eq wd (.bin .sub .w x y) (.const z)) (.bin .sub .w x y) (.const z)
  | .ne, .bin .sub .w x y, .const z =>
    if z == 0#64 then cmpE .ne (widen ci .ne .w x y) x y
    else cmpE .ne (widen ci .ne wd (.bin .sub .w x y) (.const z)) (.bin .sub .w x y) (.const z)
  | op, a, b => cmpE op (widen ci op wd a b) a b

def tidyFuel (ci : CanonInts) : Nat → SymCond → SymCond
  | 0, c => c
  | fuel + 1, c =>
    match normCond c with
    | .and a b => andE (tidyFuel ci fuel a) (tidyFuel ci fuel b)
    | .or a b => orE (tidyFuel ci fuel a) (tidyFuel ci fuel b)
    | .not a => simpNot (tidyFuel ci fuel a)
    | .cmp op wd a b =>
      let a := tidyE ci a
      let b := tidyE ci b
      match op, a, b with
      | .ne, .ite c (.const x) (.const y), .const z =>
        if x == 1#64 && y == 0#64 && z == 0#64 then tidyFuel ci fuel c
        else cmpN ci .ne wd a b
      | .eq, .ite c (.const x) (.const y), .const z =>
        if x == 1#64 && y == 0#64 && z == 0#64 then simpNot (tidyFuel ci fuel c)
        else cmpN ci .eq wd a b
      | op, a, b => cmpN ci op wd a b
    | c => c

def tidy (ci : CanonInts) (c : SymCond) : SymCond := tidyFuel ci 24 c

theorem lt_of_setWidth {k : Nat} (hk : k ≤ 32) (v : BitVec k) : (v.setWidth 64).toNat < 2 ^ 32 := by
  have h1 : v.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans h1 (by decide))]
  exact h1

theorem zextBv_lt {k : Nat} (hk : k ≤ 32) (v : BitVec 64) : (A64Leaf.zextBv k v).toNat < 2 ^ 32 := by
  simp only [A64Leaf.zextBv, show ¬ k ≥ 64 by omega, ite_false]
  exact lt_of_setWidth hk _

theorem lt_maskWidth {wd : A64.Width} {v : BitVec 64} (h : v.toNat < 2 ^ 32) :
    (A64.State.maskWidth wd v).toNat < 2 ^ 32 := by
  cases wd
  · exact lt_of_setWidth (Nat.le_refl 32) _
  · exact h

theorem getD_lt {k : Nat} (hk : k ≤ 32) (o : Option (BitVec k)) :
    ((o.map (fun v => v.setWidth 64)).getD 0#64).toNat < 2 ^ 32 := by
  cases o
  · change (0#64).toNat < _; decide
  · exact lt_of_setWidth hk _

theorem mask_le (wd : A64.Width) (v : BitVec 64) : (A64.State.maskWidth wd v).toNat ≤ v.toNat := by
  cases wd
  · simp only [A64.State.maskWidth, BitVec.toNat_setWidth]
    have := v.isLt; omega
  · exact Nat.le_refl _

theorem clz_go (v : BitVec 64) (n : Nat) : ∀ (m i acc : Nat), n - i = m → acc ≤ i → i ≤ n → A64Leaf.clzBv.go v n i acc ≤ n
  | 0, i, acc, hm, ha, hi => by
    unfold A64Leaf.clzBv.go
    rw [ite_eq_left (show i ≥ n by omega)]
    omega
  | m + 1, i, acc, hm, ha, hi => by
    unfold A64Leaf.clzBv.go
    rw [ite_eq_right (show ¬ i ≥ n by omega)]
    by_cases h : v.getLsbD (n - 1 - i) = true
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]
      exact clz_go v n m (i + 1) (acc + 1) (by omega) (by omega) (by omega)

theorem clz_le (v : BitVec 64) (n : Nat) : A64Leaf.clzBv v n ≤ n :=
  clz_go v n n 0 0 (by omega) (Nat.le_refl _) (Nat.zero_le _)

theorem count_le (v : BitVec 64) : ∀ n, A64Leaf.onesBv v n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    unfold A64Leaf.onesBv
    have := count_le v n
    have := Bool.toNat_le (v.getLsbD n)
    omega

theorem isZ32_sound {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) : ∀ (e : SymExpr),
    isZ32 ci e = true → (evalSymExpr ρ e).toNat < 2 ^ 32
  | .const v, h => by simp only [isZ32] at h; exact of_decide_eq_true h
  | .var id, h => by
    simp only [isZ32, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := h
    have := hci p hp
    simp only [h2, Bool.false_eq_true, ite_false, h1] at this
    change (ρ.vars id).toNat < _
    rw [← this]
    exact zextBv_lt h3 _
  | .un op wd a, h => by
    cases op with
    | zext k =>
      simp only [isZ32] at h
      simp only [evalSymExpr, A64Leaf.evalSymUn]
      exact lt_maskWidth (zextBv_lt (of_decide_eq_true h) _)
    | not | neg =>
      cases wd
      · exact lt_of_setWidth (Nat.le_refl 32) _
      · simp only [isZ32, Bool.false_eq_true] at h
    | clz | ones =>
      cases wd
      · first
          | (have := clz_le (evalSymExpr ρ a) 32; simp only [evalSymExpr, A64Leaf.evalSymUn, BitVec.toNat_ofNat]; omega)
          | (have := count_le (evalSymExpr ρ a) 32; simp only [evalSymExpr, A64Leaf.evalSymUn, BitVec.toNat_ofNat]; omega)
      · simp only [isZ32, Bool.false_eq_true] at h
    | _ => cases wd <;> simp only [isZ32, Bool.false_eq_true] at h
  | .bin op wd a b, h => by
    cases op with
    | udiv | umod | lsl | lsr =>
      cases wd
      · simp only [evalSymExpr, A64Leaf.evalSymBin]
        repeat' split
        all_goals first
          | exact lt_of_setWidth (Nat.le_refl 32) _
          | decide
      · simp only [isZ32, Bool.false_eq_true] at h
    | add | sub | mul =>
      cases wd
      · exact lt_of_setWidth (Nat.le_refl 32) _
      · simp only [isZ32, Bool.false_eq_true] at h
    | and =>
      cases wd
      · exact lt_of_setWidth (Nat.le_refl 32) _
      · simp only [isZ32, Bool.or_eq_true] at h
        change (evalSymExpr ρ a &&& evalSymExpr ρ b).toNat < _
        rw [BitVec.toNat_and]
        rcases h with h | h
        · exact Nat.lt_of_le_of_lt Nat.and_le_left (isZ32_sound hci a h)
        · exact Nat.lt_of_le_of_lt Nat.and_le_right (isZ32_sound hci b h)
    | or =>
      cases wd
      · exact lt_of_setWidth (Nat.le_refl 32) _
      · simp only [isZ32, Bool.and_eq_true] at h
        change (evalSymExpr ρ a ||| evalSymExpr ρ b).toNat < _
        rw [BitVec.toNat_or]
        exact Nat.or_lt_two_pow (isZ32_sound hci a h.1) (isZ32_sound hci b h.2)
    | xor =>
      cases wd
      · exact lt_of_setWidth (Nat.le_refl 32) _
      · simp only [isZ32, Bool.and_eq_true] at h
        change (evalSymExpr ρ a ^^^ evalSymExpr ρ b).toNat < _
        rw [BitVec.toNat_xor]
        exact Nat.xor_lt_two_pow (isZ32_sound hci a h.1) (isZ32_sound hci b h.2)
    | _ => cases wd <;> simp only [isZ32, Bool.false_eq_true] at h
  | .extr _ _ _ _, h => by simp only [isZ32, Bool.false_eq_true] at h
  | .ite c a b, h => by
    simp only [isZ32, Bool.and_eq_true] at h
    simp only [evalSymExpr]
    split
    · exact isZ32_sound hci a h.1
    · exact isZ32_sound hci b h.2
  | .load id mw s wd a, h => by
    cases mw <;> cases s <;> first | (simp only [isZ32, Bool.false_eq_true] at h; done) | skip
    · exact getD_lt (k := 8) (by decide) _
    · exact getD_lt (k := 16) (by decide) _
    · exact getD_lt (k := 32) (by decide) _

def S32 (v : BitVec 64) : Prop := (v.setWidth 32).signExtend 64 = v

theorem S32.of_sext {k : Nat} (hk : k ≤ 32) (v : BitVec k) : S32 (v.signExtend 64) := by
  unfold S32
  apply BitVec.eq_of_toInt_eq
  have h32 : (v.signExtend 64).setWidth 32 = v.signExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
      show i < 64 by omega]
  rw [h32, BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le hk,
    BitVec.toInt_signExtend_of_le (by omega)]

theorem S32.of_lt {v : BitVec 64} (h : v.toNat < 2 ^ 31) : S32 v := by
  unfold S32
  have hm : (v.setWidth 32).msb = false := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_setWidth]
    exact decide_eq_false (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  omega

theorem zextBv_S32 {k : Nat} (hk : k ≤ 31) (v : BitVec 64) : S32 (A64Leaf.zextBv k v) := by
  apply S32.of_lt
  simp only [A64Leaf.zextBv, show ¬ k ≥ 64 by omega, ite_false, BitVec.toNat_setWidth]
  have h1 : v.toNat % 2 ^ k < 2 ^ 31 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hk)
  omega

theorem sextBv_S32 {k : Nat} (hk : k ≤ 32) (v : BitVec 64) : S32 (A64Leaf.sextBv k v) := by
  simp only [A64Leaf.sextBv, show ¬ k ≥ 64 by omega, ite_false]
  exact S32.of_sext hk _

theorem maskWidth_S32 {v : BitVec 64} (wd : A64.Width) (h : v.toNat < 2 ^ 31) : S32 (A64.State.maskWidth wd v) := by
  cases wd
  · apply S32.of_lt
    simp only [A64.State.maskWidth, BitVec.toNat_setWidth]
    omega
  · exact S32.of_lt h

theorem getD_S32_of_lt {k : Nat} (hk : k ≤ 31) (o : Option (BitVec k)) :
    S32 ((o.map (fun v => v.setWidth 64)).getD 0#64) := by
  cases o
  · exact S32.of_lt (v := 0#64) (by decide)
  · rename_i v
    apply S32.of_lt
    have h1 : v.toNat < 2 ^ 31 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk)
    change (v.setWidth 64).toNat < _
    rw [BitVec.toNat_setWidth]
    omega

theorem getD_S32_of_sext {k : Nat} (hk : k ≤ 32) (o : Option (BitVec k)) :
    S32 ((o.map (fun v => v.signExtend 64)).getD 0#64) := by
  cases o
  · exact S32.of_lt (v := 0#64) (by decide)
  · exact S32.of_sext hk _

theorem isS32_sound {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) : ∀ (e : SymExpr),
    isS32 ci e = true → S32 (evalSymExpr ρ e)
  | .const v, h => by simp only [isS32] at h; exact beq_iff_eq.mp h
  | .var id, h => by
    simp only [isS32, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨p, hp, h1, h2⟩ := h
    have := hci p hp
    change S32 (ρ.vars id)
    rw [h1] at this
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · simp only [h2, ite_true] at this
      rw [← this]; exact sextBv_S32 h3 _
    · simp only [h2, Bool.false_eq_true, ite_false] at this
      rw [← this]; exact zextBv_S32 h3 _
  | .un op wd inner, h => by
    cases op with
    | sext k =>
      cases wd
      · simp only [isS32, Bool.false_eq_true] at h
      · simp only [isS32] at h; exact sextBv_S32 (of_decide_eq_true h) _
    | zext k =>
      simp only [isS32] at h
      have hk : k ≤ 31 := of_decide_eq_true h
      simp only [evalSymExpr, A64Leaf.evalSymUn]
      apply maskWidth_S32
      simp only [A64Leaf.zextBv, show ¬ k ≥ 64 by omega, ite_false, BitVec.toNat_setWidth]
      have h1 : (evalSymExpr ρ inner).toNat % 2 ^ k < 2 ^ 31 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hk)
      omega
    | _ => simp only [isS32, Bool.false_eq_true] at h
  | .bin _ _ _ _, h => by simp only [isS32, Bool.false_eq_true] at h
  | .extr _ _ _ _, h => by simp only [isS32, Bool.false_eq_true] at h
  | .ite c a b, h => by
    simp only [isS32, Bool.and_eq_true] at h
    simp only [evalSymExpr]
    split
    · exact isS32_sound hci a h.1
    · exact isS32_sound hci b h.2
  | .load id mw s wd a, h => by
    cases mw <;> cases s <;> cases wd <;> first | (simp only [isS32, Bool.false_eq_true] at h; done) | skip
    · exact getD_S32_of_lt (k := 8) (by decide) _
    · exact getD_S32_of_lt (k := 8) (by decide) _
    · exact getD_S32_of_sext (k := 8) (by decide) _
    · exact getD_S32_of_lt (k := 16) (by decide) _
    · exact getD_S32_of_lt (k := 16) (by decide) _
    · exact getD_S32_of_sext (k := 16) (by decide) _
    · exact getD_S32_of_sext (k := 32) (by decide) _

theorem low_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 32) : (v.setWidth 32).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem low_inj_z {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x.setWidth 32 = y.setWidth 32) ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [low_toNat hx, low_toNat hy] at this
    exact BitVec.eq_of_toNat_eq this
  · intro h; rw [h]

theorem low_inj_s {x y : BitVec 64} (hx : S32 x) (hy : S32 y) :
    (x.setWidth 32 = y.setWidth 32) ↔ x = y := by
  constructor
  · intro h; rw [← hx, ← hy, h]
  · intro h; rw [h]

theorem low_toInt {v : BitVec 64} (h : S32 v) : (v.setWidth 32).toInt = v.toInt := by
  have h1 := congrArg BitVec.toInt h
  rw [BitVec.toInt_signExtend_of_le (by decide)] at h1
  exact h1

theorem beq_congr {α β : Type} [DecidableEq α] [DecidableEq β] {a b : α} {c d : β} (h : a = b ↔ c = d) :
    (a == b) = (c == d) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact h

theorem eval_widen {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (op : SymCmp) (wd : A64.Width)
    (a b : SymExpr) :
    evalSymCmp op (widen ci op wd a b) (evalSymExpr ρ a) (evalSymExpr ρ b) =
      evalSymCmp op wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  have hz : ∀ e, isZ32 ci e = true → (evalSymExpr ρ e).toNat < 2 ^ 32 := isZ32_sound hci
  have hs : ∀ e, isS32 ci e = true → S32 (evalSymExpr ρ e) := isS32_sound hci
  cases wd with
  | x => rfl
  | w =>
    have inj : ((isZ32 ci a && isZ32 ci b) || (isS32 ci a && isS32 ci b)) = true →
        (((evalSymExpr ρ a).setWidth 32 = (evalSymExpr ρ b).setWidth 32) ↔ evalSymExpr ρ a = evalSymExpr ρ b) := by
      intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · exact low_inj_z (hz _ h.1) (hz _ h.2)
      · exact low_inj_s (hs _ h.1) (hs _ h.2)
    cases op <;> simp only [widen] <;> split <;> try rfl
    all_goals rename_i h
    · simp only [evalSymCmp]; exact (beq_congr (inj h)).symm
    · simp only [evalSymCmp, bne]; exact congrArg (!·) (beq_congr (inj h)).symm
    · simp only [Bool.and_eq_true] at h
      simp only [evalSymCmp, low_toNat (hz _ h.1), low_toNat (hz _ h.2)]
    · simp only [Bool.and_eq_true] at h
      simp only [evalSymCmp, low_toNat (hz _ h.1), low_toNat (hz _ h.2)]
    · simp only [Bool.and_eq_true] at h
      simp only [evalSymCmp, low_toInt (hs _ h.1), low_toInt (hs _ h.2)]
    · simp only [Bool.and_eq_true] at h
      simp only [evalSymCmp, low_toInt (hs _ h.1), low_toInt (hs _ h.2)]

theorem bv64_eq_zero {v : BitVec 64} : v = 0#64 ↔ v.toNat = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem bv32_eq_zero {v : BitVec 32} : v = 0#32 ↔ v.toNat = 0 :=
  ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩

theorem dec_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : decide p = decide q := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact h

theorem cmp_ult_zero (wd : A64.Width) (a : BitVec 64) : evalSymCmp .ult wd a 0#64 = false := by
  cases wd <;> exact decide_eq_false (Nat.not_lt_zero _)

theorem cmp_zero_ult (wd : A64.Width) (a : BitVec 64) : evalSymCmp .ult wd 0#64 a = evalSymCmp .ne wd a 0#64 := by
  cases wd
  · simp only [evalSymCmp, bne]
    rw [Bool.eq_iff_iff]
    have : (a.setWidth 32 = 0#32) ↔ (a.setWidth 32).toNat = 0 := bv32_eq_zero
    change decide (0 < (a.setWidth 32).toNat) = true ↔ (!(a.setWidth 32 == 0#32)) = true
    simp only [decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, this]
    omega
  · simp only [evalSymCmp, bne]
    rw [Bool.eq_iff_iff]
    have : (a = 0#64) ↔ a.toNat = 0 := bv64_eq_zero
    change decide (0 < a.toNat) = true ↔ (!(a == 0#64)) = true
    simp only [decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, this]
    omega

theorem cmp_zero_ule (wd : A64.Width) (a : BitVec 64) : evalSymCmp .ule wd 0#64 a = true := by
  cases wd <;> exact decide_eq_true (Nat.zero_le _)

theorem cmp_ule_zero (wd : A64.Width) (a : BitVec 64) : evalSymCmp .ule wd a 0#64 = evalSymCmp .eq wd a 0#64 := by
  cases wd
  · simp only [evalSymCmp]
    rw [Bool.eq_iff_iff]
    have : (a.setWidth 32 = 0#32) ↔ (a.setWidth 32).toNat = 0 := bv32_eq_zero
    change decide ((a.setWidth 32).toNat ≤ 0) = true ↔ (a.setWidth 32 == 0#32) = true
    simp only [decide_eq_true_eq, beq_iff_eq, this]
    omega
  · simp only [evalSymCmp]
    rw [Bool.eq_iff_iff]
    have : (a = 0#64) ↔ a.toNat = 0 := bv64_eq_zero
    change decide (a.toNat ≤ 0) = true ↔ (a == 0#64) = true
    simp only [decide_eq_true_eq, beq_iff_eq, this]
    omega

theorem cmp_eq_comm (wd : A64.Width) (a b : BitVec 64) : evalSymCmp .eq wd a b = evalSymCmp .eq wd b a := by
  cases wd <;> exact beq_congr eq_comm

theorem cmp_ne_comm (wd : A64.Width) (a b : BitVec 64) : evalSymCmp .ne wd a b = evalSymCmp .ne wd b a := by
  cases wd <;> exact congrArg (!·) (beq_congr eq_comm)

theorem cmp_top_ult (wd : A64.Width) (a : BitVec 64) : evalSymCmp .ult wd (topE wd) a = false := by
  cases wd
  · have := (a.setWidth 32).isLt
    exact decide_eq_false (by change ¬ (4294967295 : Nat) < _; omega)
  · have := a.isLt
    exact decide_eq_false (by change ¬ (18446744073709551615 : Nat) < _; omega)

theorem eval_cmpE (ρ : SymEnv) (op : SymCmp) (wd : A64.Width) (a b : SymExpr) :
    evalSymCond ρ (cmpE op wd a b) = evalSymCmp op wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  unfold cmpE
  split
  · split
    · rename_i h; exact h.symm
    · rename_i h; exact (Bool.eq_false_iff.mpr h).symm
  · exact cmp_eq_comm _ _ _
  · exact cmp_ne_comm _ _ _
  · split
    · rename_i h; rw [beq_iff_eq.mp h]; exact (cmp_ult_zero _ _).symm
    · rfl
  · split
    · rename_i h; rw [beq_iff_eq.mp h]; exact (cmp_zero_ult _ _).symm
    · split
      · rename_i h; rw [beq_iff_eq.mp h]; exact (cmp_top_ult _ _).symm
      · rfl
  · split
    · rename_i h; rw [beq_iff_eq.mp h]; exact (cmp_ule_zero _ _).symm
    · rfl
  · split
    · rename_i h; rw [beq_iff_eq.mp h]; exact (cmp_zero_ule _ _).symm
    · rfl
  · rfl

theorem cmp_eq_or_slt (wd : A64.Width) (x z : BitVec 64) :
    (evalSymCmp .eq wd x z || evalSymCmp .slt wd x z) = evalSymCmp .sle wd x z := by
  cases wd
  · simp only [evalSymCmp]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj]
    omega
  · simp only [evalSymCmp]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← BitVec.toInt_inj]
    omega

theorem cmp_ne_and_sle (wd : A64.Width) (x z : BitVec 64) :
    (evalSymCmp .ne wd x z && evalSymCmp .sle wd z x) = evalSymCmp .slt wd z x := by
  cases wd
  · simp only [evalSymCmp]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, ← BitVec.toInt_inj]
    omega
  · simp only [evalSymCmp]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, ← BitVec.toInt_inj]
    omega

theorem eval_orE (ρ : SymEnv) (a b : SymCond) :
    evalSymCond ρ (orE a b) = (evalSymCond ρ a || evalSymCond ρ b) := by
  unfold orE
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact (cmp_eq_or_slt _ _ _).symm
    · exact eval_simpOr ρ _ _
  · exact eval_simpOr ρ _ _

theorem eval_andE (ρ : SymEnv) (a b : SymCond) :
    evalSymCond ρ (andE a b) = (evalSymCond ρ a && evalSymCond ρ b) := by
  unfold andE
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact (cmp_ne_and_sle _ _ _).symm
    · exact eval_simpAnd ρ _ _
  · exact eval_simpAnd ρ _ _

theorem eval_tidyE {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (e : SymExpr) :
    evalSymExpr ρ (tidyE ci e) = evalSymExpr ρ e := by
  unfold tidyE
  rw [eval_simpCanon ρ ci hci, eval_simpConst]

theorem cmp_ne_bit (wd : A64.Width) (c : Bool) :
    evalSymCmp .ne wd (if c then 1#64 else 0#64) 0#64 = c := by
  cases wd <;> cases c <;> decide

theorem cmp_eq_bit (wd : A64.Width) (c : Bool) :
    evalSymCmp .eq wd (if c then 1#64 else 0#64) 0#64 = !c := by
  cases wd <;> cases c <;> decide

theorem sub_low_zero (x y : BitVec 64) :
    (evalSymBin .sub .w x y = 0#64) ↔ x.setWidth 32 = y.setWidth 32 := by
  have h1 : (x.setWidth 32 = y.setWidth 32) ↔ (x.setWidth 32).toNat = (y.setWidth 32).toNat :=
    BitVec.toNat_inj.symm
  have hx := (x.setWidth 32).isLt
  have hy := (y.setWidth 32).isLt
  rw [h1, bv64_eq_zero]
  simp only [evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_sub] at *
  omega

theorem cmp_sub_zero_eq (wd : A64.Width) (x y : BitVec 64) :
    evalSymCmp .eq wd (evalSymBin .sub .w x y) 0#64 = evalSymCmp .eq .w x y := by
  have hlt : (evalSymBin .sub .w x y).toNat < 2 ^ 32 := lt_of_setWidth (Nat.le_refl 32) _
  cases wd
  · exact beq_congr ((low_inj_z hlt (by decide)).trans (sub_low_zero x y))
  · exact beq_congr (sub_low_zero x y)

theorem cmp_sub_zero_ne (wd : A64.Width) (x y : BitVec 64) :
    evalSymCmp .ne wd (evalSymBin .sub .w x y) 0#64 = evalSymCmp .ne .w x y := by
  have h := cmp_sub_zero_eq wd x y
  cases wd <;> exact congrArg (!·) h

theorem eval_cmpN {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (op : SymCmp) (wd : A64.Width)
    (a b : SymExpr) : evalSymCond ρ (cmpN ci op wd a b) = evalSymCmp op wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  unfold cmpN
  split
  · split
    · rename_i h
      rw [eval_cmpE, eval_widen hci, beq_iff_eq.mp h]
      exact (cmp_sub_zero_eq _ _ _).symm
    · rw [eval_cmpE, eval_widen hci]
  · split
    · rename_i h
      rw [eval_cmpE, eval_widen hci, beq_iff_eq.mp h]
      exact (cmp_sub_zero_ne _ _ _).symm
    · rw [eval_cmpE, eval_widen hci]
  · rw [eval_cmpE, eval_widen hci]

theorem eval_tidyFuel {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) : ∀ (fuel : Nat) (c : SymCond),
    evalSymCond ρ (tidyFuel ci fuel c) = evalSymCond ρ c
  | 0, _ => rfl
  | fuel + 1, c => by
    have ih := eval_tidyFuel hci fuel
    have hgen : ∀ op wd a b, evalSymCond ρ (cmpN ci op wd (tidyE ci a) (tidyE ci b)) =
        evalSymCond ρ (.cmp op wd a b) := by
      intro op wd a b
      rw [eval_cmpN hci, eval_tidyE hci, eval_tidyE hci]; rfl
    rw [← eval_normCond ρ c]
    unfold tidyFuel
    split
    · rename_i a b h
      rw [h, eval_andE, ih, ih]; rfl
    · rename_i a b h
      rw [h, eval_orE, ih, ih]; rfl
    · rename_i a h
      rw [h, eval_simpNot, ih]; rfl
    · rename_i op wd a b h
      rw [h, ← hgen op wd a b]
      dsimp only
      split
      · rename_i c' x y z ha hb
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
          rw [eval_cmpN hci, ha, hb, ih]
          exact (cmp_ne_bit _ _).symm
        · rw [ha, hb]
      · rename_i c' x y z ha hb
        split
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
          rw [eval_cmpN hci, ha, hb, eval_simpNot, ih]
          exact (cmp_eq_bit _ _).symm
        · rw [ha, hb]
      · rfl
    · rfl

theorem eval_tidy {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (c : SymCond) :
    evalSymCond ρ (tidy ci c) = evalSymCond ρ c := eval_tidyFuel hci 24 c

def fitsZ (ci : CanonInts) (k : Nat) : SymExpr → Bool
  | .const v => decide (v.toNat < 2 ^ k)
  | .var id => ci.any (fun p => p.1 == id && !p.2.1 && decide (p.2.2 ≤ k))
  | .un (.zext j) _ a => decide (j ≤ k) || fitsZ ci k a
  | .bin .and _ a b => fitsZ ci k a || fitsZ ci k b
  | .bin .or _ a b | .bin .xor _ a b => fitsZ ci k a && fitsZ ci k b
  | .bin .add .w _ _ | .bin .sub .w _ _ | .bin .mul .w _ _ => decide (32 ≤ k)
  | .load _ .b false _ _ => decide (8 ≤ k)
  | .load _ .h false _ _ => decide (16 ≤ k)
  | .load _ .w false _ _ => decide (32 ≤ k)
  | .ite _ a b => fitsZ ci k a && fitsZ ci k b
  | _ => false

def dropZ (ci : CanonInts) (op : SymUn) (wd : A64.Width) (a : SymExpr) : SymExpr :=
  match op, wd with
  | .zext k, .x => if fitsZ ci k a then a else .un (.zext k) .x a
  | op, wd => .un op wd a

def flipX : SymExpr → SymExpr
  | .ite c (.const x) (.const y) =>
    if x == 0#64 && y == 1#64 then .ite (simpNot c) (.const 1#64) (.const 0#64) else .ite c (.const x) (.const y)
  | .bin .xor wd (.ite c (.const x) (.const y)) (.const z) =>
    if x == 1#64 && y == 0#64 && z == 1#64 then .ite (simpNot c) (.const 1#64) (.const 0#64)
    else .bin .xor wd (.ite c (.const x) (.const y)) (.const z)
  | .bin .and wd (.un (.zext k) .x a) (.const z) =>
    if decide (z.toNat < 2 ^ k) then .bin .and wd a (.const z) else .bin .and wd (.un (.zext k) .x a) (.const z)
  | e => e

theorem zextBv_lt_pow (j : Nat) (v : BitVec 64) : (A64Leaf.zextBv j v).toNat < 2 ^ j := by
  unfold A64Leaf.zextBv
  split
  · exact Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega))
  · simp only [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (Nat.two_pow_pos j))

theorem zextBv_le (j : Nat) (v : BitVec 64) : (A64Leaf.zextBv j v).toNat ≤ v.toNat := by
  unfold A64Leaf.zextBv
  split
  · exact Nat.le_refl _
  · simp only [BitVec.toNat_setWidth]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mod_le _ _)

theorem pow_mono {n j k : Nat} (h : n < 2 ^ j) (hk : j ≤ k) : n < 2 ^ k :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hk)

theorem getD_lt_pow {j k : Nat} (hj : j ≤ k) (o : Option (BitVec j)) :
    ((o.map (fun v => v.setWidth 64)).getD 0#64).toNat < 2 ^ k := by
  cases o
  · exact Nat.two_pow_pos k
  · rename_i v
    change (v.setWidth 64).toNat < _
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (pow_mono v.isLt hj)

theorem fitsZ_sound {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (k : Nat) : ∀ (e : SymExpr),
    fitsZ ci k e = true → (evalSymExpr ρ e).toNat < 2 ^ k
  | .const v, h => by simp only [fitsZ] at h; exact of_decide_eq_true h
  | .var id, h => by
    simp only [fitsZ, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨p, hp, ⟨h1, h2⟩, h3⟩ := h
    have := hci p hp
    simp only [h2, Bool.false_eq_true, ite_false, h1] at this
    change (ρ.vars id).toNat < _
    rw [← this]
    exact pow_mono (zextBv_lt_pow _ _) h3
  | .un op wd a, h => by
    cases op with
    | zext j =>
      simp only [fitsZ, Bool.or_eq_true, decide_eq_true_eq] at h
      simp only [evalSymExpr, A64Leaf.evalSymUn]
      refine Nat.lt_of_le_of_lt (mask_le _ _) ?_
      rcases h with h | h
      · exact pow_mono (zextBv_lt_pow _ _) h
      · exact Nat.lt_of_le_of_lt (zextBv_le _ _) (fitsZ_sound hci k a h)
    | _ => simp only [fitsZ, Bool.false_eq_true] at h
  | .bin op wd a b, h => by
    have low : ∀ v : BitVec 64, 32 ≤ k → (A64.State.maskWidth .w v).toNat < 2 ^ k :=
      fun v hk => pow_mono (lt_of_setWidth (Nat.le_refl 32) _) hk
    cases op with
    | add | sub | mul =>
      cases wd
      · simp only [fitsZ, decide_eq_true_eq] at h; exact low _ h
      · simp only [fitsZ, Bool.false_eq_true] at h
    | and =>
      simp only [fitsZ, Bool.or_eq_true] at h
      simp only [evalSymExpr, evalSymBin]
      refine Nat.lt_of_le_of_lt (mask_le _ _) ?_
      rw [BitVec.toNat_and]
      rcases h with h | h
      · exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left (mask_le _ _)) (fitsZ_sound hci k a h)
      · exact Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_right (mask_le _ _)) (fitsZ_sound hci k b h)
    | or =>
      simp only [fitsZ, Bool.and_eq_true] at h
      simp only [evalSymExpr, evalSymBin]
      refine Nat.lt_of_le_of_lt (mask_le _ _) ?_
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt (mask_le _ _) (fitsZ_sound hci k a h.1))
        (Nat.lt_of_le_of_lt (mask_le _ _) (fitsZ_sound hci k b h.2))
    | xor =>
      simp only [fitsZ, Bool.and_eq_true] at h
      simp only [evalSymExpr, evalSymBin]
      refine Nat.lt_of_le_of_lt (mask_le _ _) ?_
      rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (mask_le _ _) (fitsZ_sound hci k a h.1))
        (Nat.lt_of_le_of_lt (mask_le _ _) (fitsZ_sound hci k b h.2))
    | _ => simp only [fitsZ, Bool.false_eq_true] at h
  | .extr _ _ _ _, h => by simp only [fitsZ, Bool.false_eq_true] at h
  | .ite c a b, h => by
    simp only [fitsZ, Bool.and_eq_true] at h
    simp only [evalSymExpr]
    split
    · exact fitsZ_sound hci k a h.1
    · exact fitsZ_sound hci k b h.2
  | .load id mw s wd a, h => by
    cases mw <;> cases s <;> first | (simp only [fitsZ, Bool.false_eq_true] at h; done) | skip
    · simp only [fitsZ, decide_eq_true_eq] at h; exact getD_lt_pow (j := 8) h _
    · simp only [fitsZ, decide_eq_true_eq] at h; exact getD_lt_pow (j := 16) h _
    · simp only [fitsZ, decide_eq_true_eq] at h; exact getD_lt_pow (j := 32) h _

theorem zextBv_of_lt {k : Nat} {v : BitVec 64} (h : v.toNat < 2 ^ k) : A64Leaf.zextBv k v = v := by
  unfold A64Leaf.zextBv
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt v.isLt]

theorem eval_dropZ {ρ : SymEnv} {ci : CanonInts} (hci : CanonIntsOk ρ ci) (op : SymUn) (wd : A64.Width)
    (a : SymExpr) : evalSymExpr ρ (dropZ ci op wd a) = evalSymExpr ρ (.un op wd a) := by
  unfold dropZ
  split
  · split
    · rename_i k h
      exact (zextBv_of_lt (fitsZ_sound hci k a h)).symm
    · rfl
  · rfl

theorem mask_zext_and (wd : A64.Width) (k : Nat) (v z : BitVec 64) (h : z.toNat < 2 ^ k) :
    evalSymBin .and wd (A64Leaf.zextBv k v) z = evalSymBin .and wd v z := by
  have hz : ∀ i, k ≤ i → z.getLsbD i = false := fun i hi =>
    Nat.testBit_lt_two_pow (pow_mono h hi)
  have hb : ∀ i, (A64Leaf.zextBv k v &&& z).getLsbD i = (v &&& z).getLsbD i := by
    intro i
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
    by_cases hi : k ≤ i
    · rw [hz i hi, Bool.and_false, Bool.and_false]
    · unfold A64Leaf.zextBv
      split
      · rfl
      · by_cases h64 : i < 64
        · simp [h64, show i < k by omega]
        · simp [BitVec.getLsbD_of_ge z i (by omega)]
  have he : A64Leaf.zextBv k v &&& z = v &&& z := BitVec.eq_of_getLsbD_eq fun i _ => hb i
  cases wd
  · have hm : ∀ u : BitVec 64, A64.State.maskWidth .w u &&& A64.State.maskWidth .w z = A64.State.maskWidth .w (u &&& z) := by
      intro u
      simp only [A64.State.maskWidth, BitVec.setWidth_and]
    simp only [evalSymBin]
    rw [hm, hm, he]
  · exact he

theorem eval_flipX (ρ : SymEnv) (e : SymExpr) : evalSymExpr ρ (flipX e) = evalSymExpr ρ e := by
  unfold flipX
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [evalSymExpr, eval_simpNot]
      cases evalSymCond ρ _ <;> rfl
    · rfl
  · split
    · rename_i wd _ _ _ _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      simp only [evalSymExpr, eval_simpNot]
      cases evalSymCond ρ _ <;> cases wd <;> rfl
    · rfl
  · split
    · rename_i h
      exact (mask_zext_and _ _ _ _ (of_decide_eq_true h)).symm
    · rfl
  · rfl

end X64Leaf
