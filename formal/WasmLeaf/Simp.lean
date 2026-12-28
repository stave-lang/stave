import WasmLeaf.Term

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)

theorem add0 {w : Nat} (x : BitVec w) : x + 0 = x := BitVec.add_zero x
theorem zadd {w : Nat} (x : BitVec w) : 0 + x = x := BitVec.zero_add x
theorem mul1 (x : W64) : x * 1 = x := BitVec.mul_one x
theorem zsub {w : Nat} (x : BitVec w) : 0 - x = -x := BitVec.zero_sub x

def fit (t : IntTy) (a : Tm) : Tm := match t with | .i32 => mkLow a | .i64 => a

def fitV (t : IntTy) (x : W64) : W64 := match t with | .i32 => up (lo x) | .i64 => x

theorem fit_eval (θ : Env) (t : IntTy) (a : Tm) : eval θ (fit t a) = fitV t (eval θ a) := by
  cases t with
  | i32 => exact mkLow_eval θ a
  | i64 => rfl

def isConst : Tm → Bool | .const _ => true | _ => false

def mkAdd (t : IntTy) : Tm → Tm → Tm
  | .const x, .const y => .const (binV t .add x y)
  | .bin t' .add a (.const x), .const y =>
    if t' = t then
      let z := binV t .add x y
      if z = 0 then fit t a else .bin t .add a (.const z)
    else .bin t .add (.bin t' .add a (.const x)) (.const y)
  | .const x, .bin t' .add a (.const y) =>
    if t' = t then .bin t .add a (.const (binV t .add x y)) else .bin t .add (.bin t' .add a (.const y)) (.const x)
  | a, .const y => if y = 0 then fit t a else .bin t .add a (.const y)
  | .const x, b => if x = 0 then fit t b else .bin t .add b (.const x)
  | .bin t1 .add a (.const x), .bin t2 .add b (.const y) =>
    if t1 = t ∧ t2 = t then .bin t .add (.bin t .add a b) (.const (binV t .add x y))
    else .bin t .add (.bin t1 .add a (.const x)) (.bin t2 .add b (.const y))
  | .bin t' .add a (.const x), b =>
    if t' = t then .bin t .add (.bin t .add a b) (.const x) else .bin t .add (.bin t' .add a (.const x)) b
  | a, .bin t' .add b (.const y) =>
    if t' = t then .bin t .add (.bin t .add a b) (.const y) else .bin t .add a (.bin t' .add b (.const y))
  | a, b => .bin t .add a b

theorem add_v (t : IntTy) (x y : W64) : binV t .add x y = fitV t (x + y) := by
  cases t <;> simp only [binV, tot, IntBin.eval, fitV, lo_add]

theorem fitV_add_l (t : IntTy) (x y : W64) : fitV t (fitV t x + y) = fitV t (x + y) := by
  cases t <;> simp only [fitV, lo_add, lo_up]

theorem fitV_add_r (t : IntTy) (x y : W64) : fitV t (x + fitV t y) = fitV t (x + y) := by
  cases t <;> simp only [fitV, lo_add, lo_up]

theorem mkAdd_eval (θ : Env) (t : IntTy) (a b : Tm) : eval θ (mkAdd t a b) = binV t .add (eval θ a) (eval θ b) := by
  rw [mkAdd.eq_def]
  split
  · rfl
  · rename_i t' a x y
    split
    · rename_i h; subst h
      simp only [eval, add_v]
      split
      · rename_i hz
        rw [fit_eval, fitV_add_l, BitVec.add_assoc, ← fitV_add_r, hz, add0]
      · simp only [eval, add_v, fitV_add_l, fitV_add_r, BitVec.add_assoc]
    · rfl
  · rename_i t' x a y
    split
    · rename_i h; subst h
      simp only [eval, add_v, fitV_add_r]
      congr 1
      ac_rfl
    · simp only [eval, add_v, BitVec.add_comm]
  · split
    · rename_i h; subst h
      rw [fit_eval, add_v]
      simp only [eval, add0]
    · rfl
  · split
    · rename_i h; subst h
      rw [fit_eval, add_v]
      simp only [eval, zadd]
    · simp only [eval, add_v, BitVec.add_comm]
  · split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      simp only [eval, add_v, fitV_add_l, fitV_add_r]
      congr 1
      ac_rfl
    · rfl
  · split
    · rename_i h; subst h
      simp only [eval, add_v, fitV_add_l]
      congr 1
      ac_rfl
    · rfl
  · split
    · rename_i h; subst h
      simp only [eval, add_v, fitV_add_l, fitV_add_r]
      congr 1
      ac_rfl
    · rfl
  · rfl

def strip1 : Tm → Option Tm
  | .rel _ .eq y (.const v) => if v = 0 ∧ isBool y then some y else none
  | _ => none

theorem lo_zero {x : W64} (h : x = 0 ∨ x = 1) : lo x = 0 ↔ x = 0 := by
  rcases h with rfl | rfl <;> decide

theorem eq0_v (t : IntTy) {x : W64} (h : x = 0 ∨ x = 1) : relV t .eq x 0 = if x = 0 then 1 else 0 := by
  rcases h with rfl | rfl <;> cases t <;> decide

theorem strip1_eval (θ : Env) {a y : Tm} (h : strip1 a = some y) :
    eval θ a = (if eval θ y = 0 then 1 else 0) ∧ (eval θ y = 0 ∨ eval θ y = 1) := by
  unfold strip1 at h
  split at h
  · split at h
    · rename_i hv
      cases h
      obtain ⟨rfl, hb⟩ := hv
      have := isBool_eval θ _ hb
      exact ⟨eq0_v _ this, this⟩
    · cases h
  · cases h

def mkEq (t : IntTy) (a b : Tm) : Tm :=
  match a, b with
  | .const x, .const y => .const (relV t .eq x y)
  | .const x, b => .rel t .eq b (.const x)
  | a, .const y =>
    if y = 0 then match strip1 a with
      | some y => y
      | none => .rel t .eq a (.const 0)
    else .rel t .eq a (.const y)
  | a, b => .rel t .eq a b

theorem eq_comm_v (t : IntTy) (x y : W64) : relV t .eq x y = relV t .eq y x := by
  cases t <;> simp only [relV, IntRel.eval] <;> congr 1 <;> exact Bool.beq_comm

theorem mkEq_eval (θ : Env) (t : IntTy) (a b : Tm) : eval θ (mkEq t a b) = relV t .eq (eval θ a) (eval θ b) := by
  unfold mkEq
  split
  · rfl
  · exact eq_comm_v t _ _
  · split
    · rename_i h; subst h
      split
      · rename_i y hy
        obtain ⟨h1, h2⟩ := strip1_eval θ hy
        simp only [eval]
        rw [h1]
        rcases h2 with e | e <;> rw [e] <;> cases t <;> decide
      · rfl
    · rfl
  · rfl

def mkBin (t : IntTy) (op : IntBin) (a b : Tm) : Tm :=
  match op with
  | .add => mkAdd t a b
  | .sub => match a, b with
    | .const x, .const y => .const (binV t .sub x y)
    | a, .const y => mkAdd t a (.const (binV t .sub 0 y))
    | a, b => .bin t .sub a b
  | .mul => match a, b with
    | .const x, .const y => .const (binV t .mul x y)
    | a, .const y => mulC a y
    | .const x, b => mulC b x
    | a, b => .bin t .mul a b
  | .shl => match a, b with
    | .const x, .const y => .const (binV t .shl x y)
    | a, .const y => if y = 0 then fit t a else .bin t .shl a (.const y)
    | a, b => .bin t .shl a b
  | .and => match a, b with
    | .const x, .const y => .const (binV t .and x y)
    | .const x, b => .bin t .and b (.const x)
    | a, .const y => if y = 1 ∧ isBool a then a else .bin t .and a (.const y)
    | a, b => .bin t .and a b
  | .or => match a, b with
    | .const x, .const y => .const (binV t .or x y)
    | .const x, b => .bin t .or b (.const x)
    | a, b => .bin t .or a b
  | .xor => match a, b with
    | .const x, .const y => .const (binV t .xor x y)
    | .const x, b => .bin t .xor b (.const x)
    | a, .const y => if y = 1 ∧ isBool a then mkEq .i32 a (.const 0) else .bin t .xor a (.const y)
    | a, b => .bin t .xor a b
  | op => match a, b with
    | .const x, .const y => .const (binV t op x y)
    | a, b => .bin t op a b
where
  mulC (a : Tm) (y : W64) : Tm :=
    if y = 0 then .const 0 else match pow2? y with
    | some 0 => fit t a
    | some k => if k < 32 then .bin t .shl a (.const (BitVec.ofNat 64 k)) else .bin t .mul a (.const y)
    | none => .bin t .mul a (.const y)

theorem mul_v (t : IntTy) (x y : W64) : binV t .mul x y = fitV t (x * y) := by
  cases t <;> simp only [binV, tot, IntBin.eval, fitV, lo_mul]

theorem shl_v (t : IntTy) (x : W64) {k : Nat} (h : k < 32) : binV t .shl x (BitVec.ofNat 64 k) = fitV t (x <<< k) := by
  have e : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  cases t with
  | i32 =>
    simp only [binV, tot, IntBin.eval, fitV, lo_shl]
    rw [lo_toNat, e, Nat.mod_mod_of_dvd _ (by decide), small_mod h]
  | i64 =>
    simp only [binV, tot, IntBin.eval, fitV]
    rw [e, small_mod (show k < 64 by omega)]

theorem shl_mul (x : W64) (k : Nat) : x <<< k = x * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_mod_mod]

theorem mulC_eval (θ : Env) (t : IntTy) (a : Tm) (y : W64) : eval θ (mkBin.mulC t a y) = binV t .mul (eval θ a) y := by
  unfold mkBin.mulC
  split
  · rename_i h
    rw [h, mul_v, show eval θ a * 0 = 0 from BitVec.mul_zero]
    cases t <;> rfl
  split
  · rename_i h
    obtain ⟨_, rfl⟩ := pow2_some h
    rw [fit_eval, mul_v, show BitVec.ofNat 64 (2 ^ 0) = (1 : W64) from rfl, mul1]
  · rename_i k _ h
    obtain ⟨_, rfl⟩ := pow2_some h
    split
    · rename_i hk
      simp only [eval]
      rw [shl_v t _ hk, mul_v, shl_mul]
    · rfl
  · rfl

theorem comm_v (t : IntTy) (op : IntBin) (h : op = .and ∨ op = .or ∨ op = .xor ∨ op = .mul) (x y : W64) :
    binV t op x y = binV t op y x := by
  rcases h with rfl | rfl | rfl | rfl <;> cases t <;>
    simp only [binV, tot, IntBin.eval, BitVec.and_comm, BitVec.or_comm, BitVec.xor_comm, BitVec.mul_comm]

theorem sub_v (t : IntTy) (x y : W64) : binV t .add x (binV t .sub 0 y) = binV t .sub x y := by
  cases t with
  | i32 =>
    simp only [binV, tot, IntBin.eval, lo_up]
    congr 1
    rw [show lo 0 = 0 from rfl, zsub, BitVec.sub_eq_add_neg]
  | i64 =>
    simp only [binV, tot, IntBin.eval]
    rw [zsub, BitVec.sub_eq_add_neg]

theorem shl0_v (t : IntTy) (x : W64) : binV t .shl x 0 = fitV t x := by
  have := shl_v t x (k := 0) (by omega)
  rw [show BitVec.ofNat 64 0 = (0 : W64) from rfl] at this
  rw [this, BitVec.shiftLeft_zero]

theorem mkBin_eval (θ : Env) (t : IntTy) (op : IntBin) (a b : Tm) :
    eval θ (mkBin t op a b) = binV t op (eval θ a) (eval θ b) := by
  unfold mkBin
  split
  · exact mkAdd_eval θ t a b
  · split
    · rfl
    · rw [mkAdd_eval]; exact sub_v t _ _
    · rfl
  · split
    · rfl
    · exact mulC_eval θ t _ _
    · rw [mulC_eval]; exact comm_v t .mul (by simp) _ _
    · rfl
  · split
    · rfl
    · split
      · rename_i h; subst h; rw [fit_eval]; exact (shl0_v t _).symm
      · rfl
    · rfl
  · split
    · rfl
    · exact comm_v t .and (by simp) _ _
    · split
      · rename_i _ a _ y _ h
        obtain ⟨rfl, hb⟩ := h
        simp only [eval]
        rcases isBool_eval θ _ hb with e | e <;> rw [e] <;> cases t <;> decide
      · rfl
    · rfl
  · split
    · rfl
    · exact comm_v t .or (by simp) _ _
    · rfl
  · split
    · rfl
    · exact comm_v t .xor (by simp) _ _
    · split
      · rename_i _ a _ y _ h
        obtain ⟨rfl, hb⟩ := h
        rw [mkEq_eval]
        simp only [eval]
        rcases isBool_eval θ _ hb with e | e <;> rw [e] <;> cases t <;> decide
      · rfl
    · rfl
  · split <;> rfl

def mkNot (a : Tm) : Tm := mkEq .i32 a (.const 0)

def mkRelT (t : IntTy) (op : IntRel) (a b : Tm) : Tm :=
  match op with
  | .eq => mkEq t a b
  | .ne => mkNot (mkEq t a b)
  | .ltS => lt .ltS a b | .ltU => lt .ltU a b | .gtS => lt .ltS b a | .gtU => lt .ltU b a
  | .leS => mkNot (lt .ltS b a) | .leU => mkNot (lt .ltU b a)
  | .geS => mkNot (lt .ltS a b) | .geU => mkNot (lt .ltU a b)
where
  lt (op : IntRel) (a b : Tm) : Tm :=
    match a, b with
    | .const x, .const y => .const (relV t op x y)
    | a, b => .rel t op a b

theorem lt_eval (θ : Env) (t : IntTy) (op : IntRel) (a b : Tm) :
    eval θ (mkRelT.lt t op a b) = relV t op (eval θ a) (eval θ b) := by
  unfold mkRelT.lt
  split <;> rfl

theorem not_v (b : Bool) : relV .i32 .eq (b2 b) 0 = b2 (!b) := by cases b <;> decide

theorem relV_b2 (t : IntTy) (op : IntRel) (x y : W64) :
    relV t op x y = b2 (match t with | .i32 => op.eval (lo x) (lo y) | .i64 => op.eval x y) := by cases t <;> rfl

theorem mkNot_eval (θ : Env) (a : Tm) : eval θ (mkNot a) = relV .i32 .eq (eval θ a) 0 := mkEq_eval θ .i32 a _

theorem sle_not {w : Nat} (x y : BitVec w) : x.sle y = !(y.slt x) := by
  simp only [BitVec.sle, BitVec.slt]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem ule_not {w : Nat} (x y : BitVec w) : x.ule y = !(y.ult x) := by
  simp only [BitVec.ule, BitVec.ult]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem mkRelT_eval (θ : Env) (t : IntTy) (op : IntRel) (a b : Tm) :
    eval θ (mkRelT t op a b) = relV t op (eval θ a) (eval θ b) := by
  unfold mkRelT
  cases op <;> simp only [mkNot_eval, mkEq_eval, lt_eval]
  case ne => rw [relV_b2 t .eq, not_v, relV_b2 t .ne]; cases t <;> rfl
  case leS => rw [relV_b2 t .ltS, not_v, relV_b2 t .leS]; cases t <;> simp only [IntRel.eval, sle_not]
  case leU => rw [relV_b2 t .ltU, not_v, relV_b2 t .leU]; cases t <;> simp only [IntRel.eval, ule_not]
  case geS => rw [relV_b2 t .ltS, not_v, relV_b2 t .geS]; cases t <;> simp only [IntRel.eval, sle_not]
  case geU => rw [relV_b2 t .ltU, not_v, relV_b2 t .geU]; cases t <;> simp only [IntRel.eval, ule_not]
  all_goals cases t <;> rfl

def slim (op : IntRel) : Bool := match op with | .ltS | .gtS | .leS | .geS => false | _ => true

def mkRel (t : IntTy) (op : IntRel) (a b : Tm) : Tm :=
  if t = .i64 ∧ slim op = true ∧ is32 a = true ∧ is32 b = true then mkRelT .i32 op a b else mkRelT t op a b

theorem mkRel_eval (θ : Env) (t : IntTy) (op : IntRel) (a b : Tm) :
    eval θ (mkRel t op a b) = relV t op (eval θ a) (eval θ b) := by
  unfold mkRel
  split
  · rename_i h
    obtain ⟨rfl, h1, h2, h3⟩ := h
    rw [mkRelT_eval, relV_b2, relV_b2]
    have ha := is32_eval θ _ h2
    have hb := is32_eval θ _ h3
    have ea := congrArg BitVec.toNat ha
    have eb := congrArg BitVec.toNat hb
    rw [up_toNat] at ea eb
    have he : (lo (eval θ a) = lo (eval θ b)) ↔ eval θ a = eval θ b := ⟨fun e => by rw [← ha, e, hb], fun e => by rw [e]⟩
    congr 1
    cases op <;> first | cases h1 | skip
    all_goals simp only [IntRel.eval, BitVec.ult, BitVec.ule, ea, eb]
    · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact he
    · rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]; exact not_congr he
  · exact mkRelT_eval θ t op a b

def mkUn (t : IntTy) (op : IntUn) (a : Tm) : Tm :=
  match a with | .const x => .const (unV t op x) | a => .un t op a

theorem mkUn_eval (θ : Env) (t : IntTy) (op : IntUn) (a : Tm) : eval θ (mkUn t op a) = unV t op (eval θ a) := by
  unfold mkUn; split <;> rfl

def mkSext (n : Nat) (a : Tm) : Tm := match a with | .const x => .const (sextV n x) | a => .sext n a

theorem mkSext_eval (θ : Env) (n : Nat) (a : Tm) : eval θ (mkSext n a) = sextV n (eval θ a) := by
  unfold mkSext; split <;> rfl

def mkIte (c a b : Tm) : Tm :=
  match c with
  | .const x => if x = 0 then b else a
  | c => if a = b then a else .ite c a b

theorem mkIte_eval (θ : Env) (c a b : Tm) : eval θ (mkIte c a b) = if eval θ c = 0 then eval θ b else eval θ a := by
  unfold mkIte
  split
  · rename_i x
    show _ = if x = 0 then _ else _
    split <;> rfl
  · split
    · rename_i h; subst h; split <;> rfl
    · rfl

def ub : Tm → Nat
  | .const v => v.toNat
  | .rel _ _ _ _ => 1
  | .bin t .and a b => min (min (ub a) (ub b)) (match t with | .i32 => 2 ^ 32 - 1 | .i64 => 2 ^ 64 - 1)
  | .bin .i64 .add a b => if ub a + ub b < 2 ^ 64 then ub a + ub b else 2 ^ 64 - 1
  | .bin .i32 _ _ _ => 2 ^ 32 - 1
  | .un _ _ _ => 64
  | .low a => min (ub a) (2 ^ 32 - 1)
  | .load op _ _ => match op with | .u8 => 255 | .u16 => 65535 | .i64 | .f64 => 2 ^ 64 - 1 | _ => 2 ^ 32 - 1
  | .ite _ a b => max (ub a) (ub b)
  | _ => 2 ^ 64 - 1

theorem up_le (x : BitVec 32) : (up x).toNat ≤ 2 ^ 32 - 1 := by rw [up_toNat]; have := x.isLt; omega

theorem count_le {w : Nat} (op : IntUn) (x : BitVec w) : (op.eval x).toNat ≤ w := by
  have hl : ∀ l : List Bool, l.length ≤ w → (BitVec.ofNat w l.length).toNat ≤ w := by
    intro l h
    rw [BitVec.toNat_ofNat]
    exact Nat.le_trans (Nat.mod_le _ _) h
  have hb : (Ir.bitsOf w x.toNat).length = w := by simp [Ir.bitsOf]
  cases op with
  | clz => exact hl _ (Nat.le_trans (List.takeWhile_sublist _).length_le (by rw [List.length_reverse, hb]; exact Nat.le_refl _))
  | ctz => exact hl _ (Nat.le_trans (List.takeWhile_sublist _).length_le (by rw [hb]; exact Nat.le_refl _))
  | popcnt => exact hl _ (Nat.le_trans (List.length_filter_le _ _) (by rw [hb]; exact Nat.le_refl _))

theorem b2_le (b : Bool) : (b2 b).toNat ≤ 1 := by cases b <;> decide

theorem ub_le (θ : Env) : ∀ t : Tm, (eval θ t).toNat ≤ ub t := by
  have top : ∀ x : W64, x.toNat ≤ 2 ^ 64 - 1 := fun x => by have := x.isLt; omega
  intro t
  induction t with
  | const v => exact Nat.le_refl _
  | rel t op a b _ _ => simp only [eval, relV_b2, ub]; exact b2_le _
  | bin t op a b ha hb =>
    cases op
    case and =>
      simp only [ub]
      cases t with
      | i32 =>
        simp only [eval, binV, tot, IntBin.eval]
        have h1 := up_le (lo (eval θ a) &&& lo (eval θ b))
        rw [up_toNat, BitVec.toNat_and, lo_toNat, lo_toNat] at h1 ⊢
        have h2 : (eval θ a).toNat % 2 ^ 32 &&& (eval θ b).toNat % 2 ^ 32 ≤ (eval θ a).toNat % 2 ^ 32 := Nat.and_le_left
        have h3 : (eval θ a).toNat % 2 ^ 32 &&& (eval θ b).toNat % 2 ^ 32 ≤ (eval θ b).toNat % 2 ^ 32 := Nat.and_le_right
        have := Nat.mod_le (eval θ a).toNat (2 ^ 32)
        have := Nat.mod_le (eval θ b).toNat (2 ^ 32)
        omega
      | i64 =>
        simp only [eval, binV, tot, IntBin.eval, BitVec.toNat_and]
        have h2 : (eval θ a).toNat &&& (eval θ b).toNat ≤ (eval θ a).toNat := Nat.and_le_left
        have h3 : (eval θ a).toNat &&& (eval θ b).toNat ≤ (eval θ b).toNat := Nat.and_le_right
        have := top (eval θ a)
        omega
    case add =>
      cases t with
      | i32 => exact up_le _
      | i64 =>
        simp only [ub]
        split
        · simp only [eval, binV, tot, IntBin.eval, BitVec.toNat_add]
          exact Nat.le_trans (Nat.mod_le _ _) (by omega)
        · exact top _
    all_goals cases t <;> first | exact up_le _ | exact top _
  | un t op a _ =>
    simp only [eval, ub]
    cases t with
    | i32 => simp only [unV, up_toNat]; exact Nat.le_trans (count_le _ _) (by omega)
    | i64 => exact count_le _ _
  | low a ha =>
    simp only [eval, ub, up_toNat, lo_toNat]
    omega
  | load op v a _ =>
    cases op <;> simp only [eval, loadV, LoadOp.value, bitsV, ub]
    case u8 => rw [up_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    case u16 => rw [up_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    case i64 => exact top _
    case f64 => exact top _
    all_goals exact up_le _
  | ite c a b _ ha hb => simp only [eval, ub]; split <;> omega
  | atom n => exact top _
  | sext n a _ => exact top _

abbrev Fact := Tm × Bool

def Holds (θ : Env) (fs : List Fact) : Prop := ∀ f ∈ fs, (eval θ f.1 ≠ 0) ↔ f.2 = true

def strip : Tm → Tm × Bool
  | .rel t .eq y (.const v) => if v = 0 ∧ (t = .i64 ∨ is32 y) then ((strip y).1, !(strip y).2) else (.rel t .eq y (.const v), true)
  | t => (t, true)

theorem relV_ne (t : IntTy) (op : IntRel) (x y : W64) :
    relV t op x y ≠ 0 ↔ (match t with | .i32 => op.eval (lo x) (lo y) | .i64 => op.eval x y) = true := by
  rw [relV_b2, b2_ne]

theorem strip_eval (θ : Env) (t : Tm) : eval θ t ≠ 0 ↔ ((eval θ (strip t).1 ≠ 0) ↔ (strip t).2 = true) := by
  fun_induction strip t with
  | case1 t y v h ih =>
    obtain ⟨rfl, h⟩ := h
    have e : eval θ (.rel t .eq y (.const 0)) ≠ 0 ↔ ¬ eval θ y ≠ 0 := by
      simp only [eval, relV_ne, Decidable.not_not]
      cases t with
      | i64 => simp [IntRel.eval]
      | i32 =>
        have h1 := is32_eval θ y (by simpa using h)
        simp only [IntRel.eval, beq_iff_eq]
        exact ⟨fun e => by rw [← h1, e]; rfl, fun e => by rw [e]⟩
    rw [e, ih]
    cases (strip y).2 <;> simp
  | case2 t y v h => simp
  | case3 t => simp

def known (t : Tm) : Option Bool :=
  match t with
  | .const v => some (v != 0)
  | .rel .i64 .ltU a (.const c) => if ub a < c.toNat then some true else if c = 0 then some false else none
  | .rel .i32 .ltU a (.const c) =>
    if ub a < c.toNat ∧ c.toNat < 2 ^ 32 then some true else if c = 0 then some false else none
  | .rel .i64 .ltU (.const c) a => if ub a ≤ c.toNat then some false else none
  | .rel .i32 .ltU (.const c) a => if ub a ≤ c.toNat ∧ c.toNat < 2 ^ 32 then some false else none
  | .rel .i64 .eq a (.const c) => if ub a < c.toNat then some false else none
  | _ => none

theorem ultN {w : Nat} (x y : BitVec w) : (IntRel.ltU.eval x y = true) ↔ x.toNat < y.toNat := by
  simp [IntRel.eval, BitVec.ult]

theorem known_eval (θ : Env) {t : Tm} {b : Bool} (h : known t = some b) : eval θ t ≠ 0 ↔ b = true := by
  have z : (0 : W64).toNat = 0 := rfl
  unfold known at h
  split at h
  · cases h; simp [eval]
  · rename_i a c
    have hu := ub_le θ a
    simp only [eval, relV_ne, ultN]
    split at h
    · cases h; simp only [iff_true]; omega
    · split at h
      · rename_i hc; cases h; rw [hc, z]; simp
      · cases h
  · rename_i a c
    have hu := ub_le θ a
    simp only [eval, relV_ne, ultN, lo_toNat]
    split at h
    · cases h; simp only [iff_true]; omega
    · split at h
      · rename_i hc; cases h; rw [hc, z]; simp
      · cases h
  · rename_i c a _
    have hu := ub_le θ a
    simp only [eval, relV_ne, ultN]
    split at h
    · cases h; simp only [Bool.false_eq_true, iff_false]; omega
    · cases h
  · rename_i c a _
    have hu := ub_le θ a
    simp only [eval, relV_ne, ultN, lo_toNat]
    split at h
    · cases h; simp only [Bool.false_eq_true, iff_false]; omega
    · cases h
  · rename_i a c
    have hu := ub_le θ a
    split at h
    · cases h
      simp only [eval, relV_ne, IntRel.eval, beq_iff_eq, Bool.false_eq_true, iff_false]
      intro e; rw [e] at hu; omega
    · cases h
  · cases h

def look (fs : List Fact) (t : Tm) : Option Bool := (fs.find? (·.1 == t)).map (·.2)

theorem look_eval {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : Tm} {b : Bool} (h : look fs t = some b) :
    eval θ t ≠ 0 ↔ b = true := by
  unfold look at h
  cases e : fs.find? (·.1 == t) with
  | none => rw [e] at h; cases h
  | some f =>
    rw [e] at h
    cases h
    have h1 := hf f (List.mem_of_find?_eq_some e)
    have h2 := List.find?_some e
    simp only [beq_iff_eq] at h2
    rwa [h2] at h1

def footOf (fs : List Fact) (t : Tm) : Nat :=
  fs.foldl (fun n f => match f with
    | (.rel .i64 .ltU (.const c) a, true) => if a = t then max n (c.toNat + 1) else n
    | (.rel .i64 .ltU a (.const c), false) => if a = t then max n c.toNat else n
    | (.rel .i32 .ltU (.const c) a, true) => if a = t ∧ is32 t = true ∧ c.toNat < 2 ^ 32 then max n (c.toNat + 1) else n
    | (.rel .i32 .ltU a (.const c), false) => if a = t ∧ is32 t = true ∧ c.toNat < 2 ^ 32 then max n c.toNat else n
    | (.rel .i64 .eq a (.const c), true) => if a = t then max n c.toNat else n
    | (a, true) => if a = t then max n 1 else n
    | _ => n) (match t with | .const c => c.toNat | _ => 0)

theorem footOf_le {θ : Env} {t : Tm} {fs : List Fact} (hf : Holds θ fs) : footOf fs t ≤ (eval θ t).toNat := by
  unfold footOf
  have h0 : (match t with | .const c => c.toNat | _ => 0) ≤ (eval θ t).toNat := by
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  revert h0
  generalize (match t with | .const c => c.toNat | _ => 0) = n
  induction fs generalizing n with
  | nil => intro h; exact h
  | cons f fs ih =>
    intro h
    rw [List.foldl_cons]
    refine ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) _ ?_
    have h1 := hf f (List.mem_cons_self ..)
    split
    · rename_i c a
      split
      · rename_i e; subst e
        simp only [eval, relV_ne, ultN, iff_true] at h1
        omega
      · exact h
    · rename_i a c
      split
      · rename_i e; subst e
        simp only [eval, relV_ne, ultN, Bool.false_eq_true, iff_false] at h1
        omega
      · exact h
    · rename_i c a
      split
      · rename_i e; obtain ⟨e, e2, e3⟩ := e; subst e
        have := congrArg BitVec.toNat (is32_eval θ _ e2)
        rw [up_toNat, lo_toNat] at this
        simp only [eval, relV_ne, ultN, iff_true, lo_toNat] at h1
        omega
      · exact h
    · rename_i a c
      split
      · rename_i e; obtain ⟨e, e2, e3⟩ := e; subst e
        have := congrArg BitVec.toNat (is32_eval θ _ e2)
        rw [up_toNat, lo_toNat] at this
        simp only [eval, relV_ne, ultN, Bool.false_eq_true, iff_false, lo_toNat] at h1
        omega
      · exact h
    · rename_i a c
      split
      · rename_i e; subst e
        simp only [eval, relV_ne, IntRel.eval, beq_iff_eq, iff_true] at h1
        rw [h1] at h ⊢
        omega
      · exact h
    · rename_i a _ _ _
      split
      · rename_i e; subst e
        simp only [iff_true] at h1
        have : 0 < (eval θ a).toNat := Nat.pos_of_ne_zero fun k => h1 (BitVec.eq_of_toNat_eq (k.trans rfl))
        omega
      · exact h
    · exact h

def lb0 (fs : List Fact) (t : Tm) : Nat := max (footOf fs t) (match t with
  | .bin .i64 .add a (.const c) => footOf fs a + c.toNat - 2 ^ 64
  | _ => 0)

theorem lb0_le {θ : Env} {fs : List Fact} (hf : Holds θ fs) (t : Tm) : lb0 fs t ≤ (eval θ t).toNat := by
  unfold lb0
  refine Nat.max_le.mpr ⟨footOf_le hf, ?_⟩
  split
  · rename_i a c
    have h1 := footOf_le (t := a) hf
    have h2 := (eval θ a).isLt
    have h3 := c.isLt
    simp only [eval, binV, tot, IntBin.eval, BitVec.toNat_add]
    omega
  · exact Nat.zero_le _

theorem clz_lt {w : Nat} {x : BitVec w} (h : x ≠ 0) : (IntUn.clz.eval x).toNat ≤ w - 1 := by
  have hb : (Ir.bitsOf w x.toNat).reverse.length = w := by simp [Ir.bitsOf]
  have hs := List.takeWhile_sublist (fun b : Bool => !b) (l := (Ir.bitsOf w x.toNat).reverse)
  have hl : ((Ir.bitsOf w x.toNat).reverse.takeWhile (!·)).length < w := by
    refine Nat.lt_of_le_of_ne (Nat.le_trans hs.length_le (Nat.le_of_eq hb)) fun e => h ?_
    have he := hs.eq_of_length (e.trans hb.symm)
    have hall : ∀ b ∈ (Ir.bitsOf w x.toNat).reverse, (!b) = true := by
      intro b hm
      rw [← he] at hm
      exact List.all_eq_true.mp List.all_takeWhile b hm
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := hall (x.toNat.testBit i) (by
      rw [List.mem_reverse]
      unfold Ir.bitsOf
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    simpa [BitVec.getLsbD] using this
  show (BitVec.ofNat w _).toNat ≤ _
  rw [BitVec.toNat_ofNat]
  exact Nat.le_trans (Nat.mod_le _ _) (by omega)

def capOf (fs : List Fact) (t : Tm) (n : Nat) : Nat :=
  fs.foldl (fun n f => match f with
    | (.rel .i64 .ltU a c, true) => if a = t then min n (ub c - 1) else n
    | (.rel .i64 .ltU (.const c) a, false) => if a = t then min n c.toNat else n
    | (.rel .i32 .ltU a c, true) => if a = t ∧ is32 t = true ∧ is32 c = true then min n (ub c - 1) else n
    | (.rel .i32 .ltU (.const c) a, false) => if a = t ∧ is32 t = true ∧ c.toNat < 2 ^ 32 then min n c.toNat else n
    | (.rel .i64 .eq a (.const c), true) => if a = t then min n c.toNat else n
    | (a, false) => if a = t then 0 else n
    | _ => n) n

theorem capOf_le {θ : Env} {t : Tm} : ∀ {fs : List Fact} {n : Nat}, Holds θ fs → (eval θ t).toNat ≤ n → (eval θ t).toNat ≤ capOf fs t n := by
  intro fs
  induction fs with
  | nil => intro n _ h; exact h
  | cons f fs ih =>
    intro n hf h
    unfold capOf
    rw [List.foldl_cons]
    refine ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) ?_
    have h1 := hf f (List.mem_cons_self ..)
    split
    · rename_i a c
      split
      · rename_i e; subst e
        have := ub_le θ c
        simp only [eval, relV_ne, ultN, iff_true] at h1
        omega
      · exact h
    · rename_i c a
      split
      · rename_i e; subst e
        simp only [eval, relV_ne, ultN, Bool.false_eq_true, iff_false] at h1
        omega
      · exact h
    · rename_i a c
      split
      · rename_i e; obtain ⟨e, e2, e3⟩ := e; subst e
        have := congrArg BitVec.toNat (is32_eval θ _ e2)
        rw [up_toNat, lo_toNat] at this
        have h4 := congrArg BitVec.toNat (is32_eval θ _ e3)
        rw [up_toNat, lo_toNat] at h4
        have := ub_le θ c
        simp only [eval, relV_ne, ultN, iff_true, lo_toNat] at h1
        omega
      · exact h
    · rename_i c a
      split
      · rename_i e; obtain ⟨e, e2, e3⟩ := e; subst e
        have := congrArg BitVec.toNat (is32_eval θ _ e2)
        rw [up_toNat, lo_toNat] at this
        simp only [eval, relV_ne, ultN, Bool.false_eq_true, iff_false, lo_toNat] at h1
        omega
      · exact h
    · rename_i a c
      split
      · rename_i e; subst e
        simp only [eval, relV_ne, IntRel.eval, beq_iff_eq, iff_true] at h1
        rw [h1] at h ⊢
        omega
      · exact h
    · rename_i a _ _
      split
      · rename_i e; subst e
        simp only [Bool.false_eq_true, iff_false, Decidable.not_not] at h1
        rw [h1]
        exact Nat.le_refl _
      · exact h
    · exact h

def topV : IntTy → Nat | .i32 => 2 ^ 32 - 1 | .i64 => 2 ^ 64 - 1

theorem topV_le (t : IntTy) (op : IntBin) (x y : W64) : (binV t op x y).toNat ≤ topV t := by
  cases t with
  | i32 => exact up_le _
  | i64 => have := (binV .i64 op x y).isLt; show _ ≤ 2 ^ 64 - 1; omega

theorem binV_nat (t : IntTy) {x y : W64} {op : IntBin} {r : Nat} (hr : r ≤ topV t)
    (h32 : t = .i32 → (tot op (lo x) (lo y)).toNat ≤ r) (h64 : t = .i64 → (tot op x y).toNat ≤ r) : (binV t op x y).toNat ≤ r := by
  cases t with
  | i32 => simp only [binV, up_toNat]; exact h32 rfl
  | i64 => exact h64 rfl

def ubF (fs : List Fact) (t : Tm) : Nat := capOf fs t (match t with
  | .bin t .add a b => if ubF fs a + ubF fs b ≤ topV t then ubF fs a + ubF fs b else topV t
  | .bin t .mul a (.const c) => if ubF fs a * c.toNat ≤ topV t then ubF fs a * c.toNat else topV t
  | .bin t .shl a (.const k) => if k.toNat < 32 ∧ ubF fs a * 2 ^ k.toNat ≤ topV t then ubF fs a * 2 ^ k.toNat else topV t
  | .bin t .shrU a (.const k) => if k.toNat < 32 then min (ubF fs a) (topV t) / 2 ^ k.toNat else topV t
  | .bin t .remU _ (.const c) => if c.toNat < 2 ^ 32 then c.toNat else topV t
  | .bin t .divU a (.const _) => min (ubF fs a) (topV t)
  | .bin t .sub a b => if ubF fs b ≤ lb0 fs a ∧ ubF fs a ≤ topV t then ubF fs a else topV t
  | .bin t .and a b => min (min (ubF fs a) (ubF fs b)) (topV t)
  | .low a => min (ubF fs a) (2 ^ 32 - 1)
  | .ite _ a b => max (ubF fs a) (ubF fs b)
  | .un .i64 .clz a => if 0 < lb0 fs a then 63 else 64
  | t => ub t)

theorem ubF_le {θ : Env} {fs : List Fact} (hf : Holds θ fs) : ∀ t : Tm, (eval θ t).toNat ≤ ubF fs t := by
  intro t
  induction t with
  | atom n => unfold ubF; exact capOf_le hf (ub_le θ _)
  | const v => unfold ubF; exact capOf_le hf (ub_le θ _)
  | rel t op a b _ _ => unfold ubF; exact capOf_le hf (ub_le θ _)
  | un t op a _ =>
    unfold ubF
    refine capOf_le hf ?_
    split <;> rename_i heq <;> try (cases heq; done)
    · cases heq
      have h1 := count_le .clz (eval θ a)
      split
      · rename_i h0
        refine clz_lt fun e => ?_
        have := lb0_le hf a
        rw [e] at this
        have h0' : (0 : W64).toNat = 0 := rfl
        omega
      · exact h1
    · exact ub_le θ _
  | sext n a _ => unfold ubF; exact capOf_le hf (ub_le θ _)
  | load op v a _ => unfold ubF; exact capOf_le hf (ub_le θ _)
  | low a ha =>
    unfold ubF
    refine capOf_le hf ?_
    simp only [eval, up_toNat, lo_toNat]
    omega
  | ite c a b _ ha hb =>
    unfold ubF
    refine capOf_le hf ?_
    simp only [eval]
    split <;> omega
  | bin t op a b ha hb =>
    have hla : (lo (eval θ a)).toNat ≤ ubF fs a := by rw [lo_toNat]; exact Nat.le_trans (Nat.mod_le _ _) ha
    have hlb : (lo (eval θ b)).toNat ≤ ubF fs b := by rw [lo_toNat]; exact Nat.le_trans (Nat.mod_le _ _) hb
    unfold ubF
    refine capOf_le hf ?_
    split
    all_goals rename_i heq
    · rename_i t' a' b'
      cases heq
      simp only [eval]
      split
      · rename_i hs
        refine binV_nat t hs (fun _ => ?_) (fun _ => ?_) <;> simp only [tot, IntBin.eval, BitVec.toNat_add] <;>
          exact Nat.le_trans (Nat.mod_le _ _) (by omega)
      · exact topV_le _ _ _ _
    · rename_i t' a' c
      cases heq
      simp only [eval]
      have hc : (lo c).toNat ≤ c.toNat := by rw [lo_toNat]; exact Nat.mod_le _ _
      split
      · rename_i hs
        refine binV_nat t hs (fun _ => ?_) (fun _ => ?_) <;> simp only [tot, IntBin.eval, BitVec.toNat_mul] <;>
          refine Nat.le_trans (Nat.mod_le _ _) ?_
        · exact Nat.mul_le_mul hla hc
        · exact Nat.mul_le_mul ha (Nat.le_refl _)
      · exact topV_le _ _ _ _
    · rename_i t' a' c
      cases heq
      simp only [eval]
      split
      · rename_i hs
        refine binV_nat t hs.2 (fun _ => ?_) (fun _ => ?_) <;> simp only [tot, IntBin.eval, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] <;>
          refine Nat.le_trans (Nat.mod_le _ _) ?_
        · rw [lo_toNat c, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hs.1]
          exact Nat.mul_le_mul hla (Nat.le_refl _)
        · rw [Nat.mod_eq_of_lt (show c.toNat < 64 by omega)]
          exact Nat.mul_le_mul ha (Nat.le_refl _)
      · exact topV_le _ _ _ _
    · rename_i t' a' c
      cases heq
      simp only [eval]
      split
      · rename_i hs
        cases t with
        | i32 =>
          simp only [binV, tot, IntBin.eval, up_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, topV]
          rw [lo_toNat c, Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt hs]
          exact Nat.div_le_div_right (Nat.le_min.mpr ⟨hla, by have := (lo (eval θ a)).isLt; omega⟩)
        | i64 =>
          simp only [binV, tot, IntBin.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, topV]
          rw [Nat.mod_eq_of_lt (show c.toNat < 64 by omega)]
          exact Nat.div_le_div_right (Nat.le_min.mpr ⟨ha, by have := (eval θ a).isLt; omega⟩)
      · exact topV_le _ _ _ _
    · rename_i t' a' c
      cases heq
      simp only [eval]
      split
      · rename_i hs
        cases t with
        | i32 =>
          simp only [binV, tot, IntBin.eval, up_toNat]
          by_cases h0 : lo c = 0
          · rw [ite_eq_left h0]; exact Nat.zero_le _
          · rw [ite_eq_right h0]
            show (lo (eval θ a) % lo c).toNat ≤ _
            rw [BitVec.toNat_umod, lo_toNat c, Nat.mod_eq_of_lt hs]
            have : 0 < c.toNat := by
              rcases Nat.eq_zero_or_pos c.toNat with e | e
              · exact absurd (BitVec.eq_of_toNat_eq (by rw [lo_toNat, e]; rfl)) h0
              · exact e
            exact Nat.le_of_lt (Nat.mod_lt _ this)
        | i64 =>
          simp only [binV, tot, IntBin.eval]
          by_cases h0 : c = 0
          · rw [ite_eq_left h0]; exact Nat.zero_le _
          · rw [ite_eq_right h0]
            show (eval θ a % c).toNat ≤ _
            rw [BitVec.toNat_umod]
            have : 0 < c.toNat := by
              rcases Nat.eq_zero_or_pos c.toNat with e | e
              · exact absurd (BitVec.eq_of_toNat_eq (by rw [e]; rfl)) h0
              · exact e
            exact Nat.le_of_lt (Nat.mod_lt _ this)
      · exact topV_le _ _ _ _
    · rename_i t' a' c
      cases heq
      simp only [eval]
      refine Nat.le_min.mpr ⟨?_, topV_le _ _ _ _⟩
      cases t with
      | i32 =>
        simp only [binV, tot, IntBin.eval, up_toNat]
        split
        · rename_i v e
          split at e <;> cases e
          exact Nat.le_trans (show (lo (eval θ a) / lo c).toNat ≤ _ by rw [BitVec.toNat_udiv]; exact Nat.div_le_self _ _) hla
        · exact Nat.zero_le _
      | i64 =>
        simp only [binV, tot, IntBin.eval]
        split
        · rename_i v e
          split at e <;> cases e
          exact Nat.le_trans (show (eval θ a / c).toNat ≤ _ by rw [BitVec.toNat_udiv]; exact Nat.div_le_self _ _) ha
        · exact Nat.zero_le _
    · rename_i t' a' b'
      cases heq
      simp only [eval]
      split
      · rename_i hs
        have h3 := lb0_le hf a
        refine binV_nat t hs.2 (fun e => ?_) (fun _ => ?_) <;> simp only [tot, IntBin.eval, BitVec.toNat_sub]
        · subst e
          have h2 : ubF fs a ≤ 2 ^ 32 - 1 := hs.2
          rw [lo_toNat, lo_toNat]
          omega
        · have := (eval θ a).isLt
          omega
      · exact topV_le _ _ _ _
    · rename_i t' a' b'
      cases heq
      simp only [eval]
      refine Nat.le_min.mpr ⟨?_, topV_le _ _ _ _⟩
      cases t with
      | i32 =>
        simp only [binV, tot, IntBin.eval, up_toNat, BitVec.toNat_and]
        exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left hla, Nat.le_trans Nat.and_le_right hlb⟩
      | i64 =>
        simp only [binV, tot, IntBin.eval, BitVec.toNat_and]
        exact Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left ha, Nat.le_trans Nat.and_le_right hb⟩
    · cases heq
    · cases heq
    · cases heq
    · exact ub_le θ _

def lbF (fs : List Fact) : Tm → Nat
  | .low a => max (footOf fs (.low a)) (if ubF fs a < 2 ^ 32 then footOf fs a else 0)
  | .bin .i64 .add a b => max (lb0 fs (.bin .i64 .add a b)) (if ubF fs a + ubF fs b < 2 ^ 64 then footOf fs a + footOf fs b else 0)
  | t => footOf fs t

theorem lbF_le {θ : Env} {fs : List Fact} (hf : Holds θ fs) (t : Tm) : lbF fs t ≤ (eval θ t).toNat := by
  unfold lbF
  split
  · rename_i a
    refine Nat.max_le.mpr ⟨footOf_le hf, ?_⟩
    split
    · have h1 := ubF_le hf a
      have h2 := footOf_le (t := a) hf
      simp only [eval, up_toNat, lo_toNat]
      omega
    · exact Nat.zero_le _
  · rename_i a b
    refine Nat.max_le.mpr ⟨lb0_le hf _, ?_⟩
    split
    · have h1 := ubF_le hf a
      have h2 := ubF_le hf b
      have h3 := footOf_le (t := a) hf
      have h4 := footOf_le (t := b) hf
      simp only [eval, binV, tot, IntBin.eval, BitVec.toNat_add]
      omega
    · exact Nat.zero_le _
  · exact footOf_le hf

def sameSum (fs : List Fact) : Tm → Tm → Bool
  | .bin .i64 .add x c, .bin .i32 .add y d => x = y ∧ c = d ∧ ubF fs x + ubF fs c < 2 ^ 32
  | .bin .i64 .mul x c, .bin .i32 .mul y d => x = y ∧ c = d ∧ ubF fs x * ubF fs c < 2 ^ 32
  | _, _ => false

theorem sameSum_ok {θ : Env} {fs : List Fact} (hf : Holds θ fs) {a b : Tm} (h : sameSum fs a b = true) : eval θ a = eval θ b := by
  unfold sameSum at h
  split at h
  · rename_i x c y d
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    have h1 := ubF_le hf x
    have h2 := ubF_le hf c
    refine BitVec.eq_of_toNat_eq ?_
    simp only [eval, binV, tot, IntBin.eval, up_toNat, BitVec.toNat_add, lo_toNat]
    omega
  · rename_i x c y d
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    have h1 := ubF_le hf x
    have h2 := ubF_le hf c
    have h3 := Nat.mul_le_mul h1 h2
    refine BitVec.eq_of_toNat_eq ?_
    simp only [eval, binV, tot, IntBin.eval, up_toNat, BitVec.toNat_mul, lo_toNat]
    rw [← Nat.mul_mod, Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show _ < 2 ^ 32 by omega)]
  · cases h

def knownF (fs : List Fact) (t : Tm) : Option Bool :=
  match t with
  | .rel t .ltU a b => if t = .i64 ∨ (is32 a = true ∧ is32 b = true) then
      if ubF fs a < lbF fs b then some true else if ubF fs b ≤ lbF fs a then some false else none
    else none
  | .rel t .eq a b => if t = .i64 ∨ (is32 a = true ∧ is32 b = true) then
      if sameSum fs a b = true then some true else if ubF fs a < lbF fs b ∨ ubF fs b < lbF fs a then some false else none
    else none
  | t => if ubF fs t = 0 then some false else if 0 < lbF fs t then some true else none

theorem lo_eq {x y : W64} (hx : up (lo x) = x) (hy : up (lo y) = y) : (lo x = lo y ↔ x = y) ∧ (lo x).toNat = x.toNat ∧ (lo y).toNat = y.toNat := by
  refine ⟨⟨fun e => by rw [← hx, e, hy], fun e => by rw [e]⟩, ?_, ?_⟩
  · have := congrArg BitVec.toNat hx; rw [up_toNat] at this; exact this
  · have := congrArg BitVec.toNat hy; rw [up_toNat] at this; exact this

theorem knownF_eval {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : Tm} {b : Bool} (h : knownF fs t = some b) :
    eval θ t ≠ 0 ↔ b = true := by
  unfold knownF at h
  split at h
  · rename_i t a c
    split at h
    · rename_i hw
      have ha := ubF_le hf a
      have hc := ubF_le hf c
      have la := lbF_le hf a
      have lc := lbF_le hf c
      have key : eval θ (.rel t .ltU a c) ≠ 0 ↔ (eval θ a).toNat < (eval θ c).toNat := by
        simp only [eval, relV_ne]
        cases t with
        | i64 => exact ultN _ _
        | i32 =>
          have hw := hw.resolve_left (fun k => nomatch k)
          obtain ⟨_, e1, e2⟩ := lo_eq (is32_eval θ _ hw.1) (is32_eval θ _ hw.2)
          simp only [ultN, e1, e2]
      rw [key]
      split at h
      · cases h; simp only [iff_true]; omega
      · split at h
        · cases h; simp only [Bool.false_eq_true, iff_false]; omega
        · cases h
    · cases h
  · rename_i t a c
    split at h
    · rename_i hw
      have ha := ubF_le hf a
      have hc := ubF_le hf c
      have la := lbF_le hf a
      have lc := lbF_le hf c
      have key : eval θ (.rel t .eq a c) ≠ 0 ↔ eval θ a = eval θ c := by
        simp only [eval, relV_ne]
        cases t with
        | i64 => simp [IntRel.eval]
        | i32 =>
          have hw := hw.resolve_left (fun k => nomatch k)
          obtain ⟨e, _, _⟩ := lo_eq (is32_eval θ _ hw.1) (is32_eval θ _ hw.2)
          simp only [IntRel.eval, beq_iff_eq, e]
      rw [key]
      split at h
      · rename_i hs
        cases h; simp only [iff_true]; exact sameSum_ok hf hs
      split at h
      · cases h; simp only [Bool.false_eq_true, iff_false]; intro e; rw [e] at ha la; omega
      · cases h
    · cases h
  · split at h
    · rename_i h0
      cases h
      have := ubF_le hf t
      simp only [Bool.false_eq_true, iff_false, Decidable.not_not]
      exact BitVec.eq_of_toNat_eq (by have h0' : (0 : W64).toNat = 0 := rfl; omega)
    · split at h
      · rename_i h0
        cases h
        have := lbF_le hf t
        simp only [iff_true]
        intro e
        rw [e] at this
        have h0' : (0 : W64).toNat = 0 := rfl
        omega
      · cases h

def broad (fs : List Fact) (t : Tm) : Tm :=
  match t with
  | .bin .i32 .add x (.const c) =>
    if is32 x = true ∧ c.toNat < 2 ^ 32 ∧ 2 ^ 32 ≤ lb0 fs x + c.toNat then .bin .i64 .add x (.const (c + 18446744069414584320#64))
    else if ubF fs x + c.toNat < 2 ^ 32 then .bin .i64 .add x (.const c) else t
  | t => t

theorem broad_ok {θ : Env} {fs : List Fact} (hf : Holds θ fs) (t : Tm) : eval θ (broad fs t) = eval θ t := by
  unfold broad
  split
  · rename_i x c
    have h1 := ubF_le hf x
    have h2 := lb0_le hf x
    by_cases h : is32 x = true ∧ c.toNat < 2 ^ 32 ∧ 2 ^ 32 ≤ lb0 fs x + c.toNat
    · rw [ite_eq_left h]
      obtain ⟨h3, h4, h5⟩ := h
      have h6 := congrArg BitVec.toNat (is32_eval θ _ h3)
      rw [up_toNat, lo_toNat] at h6
      refine BitVec.eq_of_toNat_eq ?_
      have h7 : (c + 18446744069414584320#64).toNat = c.toNat + 18446744069414584320 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      simp only [eval, binV, tot, IntBin.eval, up_toNat]
      rw [BitVec.toNat_add, h7, BitVec.toNat_add, lo_toNat, lo_toNat]
      omega
    · rw [ite_eq_right h]
      split
      · refine BitVec.eq_of_toNat_eq ?_
        simp only [eval, binV, tot, IntBin.eval, up_toNat, BitVec.toNat_add, lo_toNat]
        omega
      · rfl
  · rfl

def broaden (fs : List Fact) : Tm → Tm
  | .rel .i32 .ltU a b => if is32 a = true ∧ is32 b = true then .rel .i64 .ltU (broad fs a) (broad fs b) else .rel .i32 .ltU a b
  | .rel .i32 .eq a b => if is32 a = true ∧ is32 b = true then .rel .i64 .eq (broad fs a) (broad fs b) else .rel .i32 .eq a b
  | t => t

theorem broaden_ok {θ : Env} {fs : List Fact} (hf : Holds θ fs) (t : Tm) : eval θ (broaden fs t) ≠ 0 ↔ eval θ t ≠ 0 := by
  unfold broaden
  split
  · rename_i a b
    split
    · rename_i h
      obtain ⟨_, e1, e2⟩ := lo_eq (is32_eval θ _ h.1) (is32_eval θ _ h.2)
      simp only [eval, relV_ne, broad_ok hf, ultN, e1, e2]
    · exact Iff.rfl
  · rename_i a b
    split
    · rename_i h
      obtain ⟨e, _, _⟩ := lo_eq (is32_eval θ _ h.1) (is32_eval θ _ h.2)
      simp only [eval, relV_ne, broad_ok hf, IntRel.eval, beq_iff_eq, e]
    · exact Iff.rfl
  · exact Iff.rfl

def decide1 (fs : List Fact) (t : Tm) : Option Bool :=
  match known t with
  | some b => some b
  | none =>
    let s := strip t
    match known s.1 with
    | some b => some (b == s.2)
    | none => ((look fs s.1).or ((knownF fs s.1).or (look fs (broaden fs s.1)))).map (· == s.2)

theorem decide1_eval {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : Tm} {b : Bool} (h : decide1 fs t = some b) :
    eval θ t ≠ 0 ↔ b = true := by
  unfold decide1 at h
  split at h
  · rename_i b' e; cases h; exact known_eval θ e
  · dsimp only at h
    split at h
    · rename_i b' e
      cases h
      rw [strip_eval, known_eval θ e]
      cases b' <;> cases (strip t).2 <;> decide
    · obtain ⟨b', e, h⟩ := Option.map_eq_some_iff.mp h
      subst h
      have e' : eval θ (strip t).1 ≠ 0 ↔ b' = true := by
        rcases Option.or_eq_some_iff.mp e with e | ⟨_, e⟩
        · exact look_eval hf e
        · rcases Option.or_eq_some_iff.mp e with e | ⟨_, e⟩
          · exact knownF_eval hf e
          · exact (broaden_ok hf _).symm.trans (look_eval hf e)
      rw [strip_eval, e']
      cases b' <;> cases (strip t).2 <;> decide

def decideT (fs : List Fact) (t : Tm) : Option Bool :=
  match decide1 fs t with
  | some b => some b
  | none => match t with
    | .bin .i32 .and a b =>
      if isBool a ∧ isBool b then match decide1 fs a, decide1 fs b with
        | some false, _ | _, some false => some false
        | some true, some true => some true
        | _, _ => none
      else none
    | .bin .i32 .or a b =>
      if isBool a ∧ isBool b then match decide1 fs a, decide1 fs b with
        | some true, _ | _, some true => some true
        | some false, some false => some false
        | _, _ => none
      else none
    | _ => none

theorem decideT_eval {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : Tm} {b : Bool} (h : decideT fs t = some b) :
    eval θ t ≠ 0 ↔ b = true := by
  unfold decideT at h
  split at h
  · rename_i b' e; cases h; exact decide1_eval hf e
  · split at h
    · split at h
      · rename_i x y _ hb
        have hx := isBool_eval θ _ hb.1
        have hy := isBool_eval θ _ hb.2
        have kx := fun c (e : decide1 fs x = some c) => decide1_eval hf e
        have ky := fun c (e : decide1 fs y = some c) => decide1_eval hf e
        simp only [eval, binV]
        split at h <;> cases h
        · rename_i e; have := kx _ e; rcases hx with e1 | e1 <;> rcases hy with e2 | e2 <;> rw [e1] at this <;> rw [e1, e2] <;> revert this <;> decide
        · rename_i e _; have := ky _ e; rcases hx with e1 | e1 <;> rcases hy with e2 | e2 <;> rw [e2] at this <;> rw [e1, e2] <;> revert this <;> decide
        · rename_i e e'; have := kx _ e; have t2 := ky _ e'; rcases hx with e1 | e1 <;> rcases hy with e2 | e2 <;> rw [e1] at this <;> rw [e2] at t2 <;> rw [e1, e2] <;> revert this t2 <;> decide
      · cases h
    · split at h
      · rename_i x y _ hb
        have hx := isBool_eval θ _ hb.1
        have hy := isBool_eval θ _ hb.2
        have kx := fun c (e : decide1 fs x = some c) => decide1_eval hf e
        have ky := fun c (e : decide1 fs y = some c) => decide1_eval hf e
        simp only [eval, binV]
        split at h <;> cases h
        · rename_i e; have := kx _ e; rcases hx with e1 | e1 <;> rcases hy with e2 | e2 <;> rw [e1] at this <;> rw [e1, e2] <;> revert this <;> decide
        · rename_i e _; have := ky _ e; rcases hx with e1 | e1 <;> rcases hy with e2 | e2 <;> rw [e2] at this <;> rw [e1, e2] <;> revert this <;> decide
        · rename_i e e'; have := kx _ e; have t2 := ky _ e'; rcases hx with e1 | e1 <;> rcases hy with e2 | e2 <;> rw [e1] at this <;> rw [e2] at t2 <;> rw [e1, e2] <;> revert this t2 <;> decide
      · cases h
    · cases h

def learn (fs : List Fact) (t : Tm) (b : Bool) : List Fact :=
  let s := strip t
  (s.1, b == s.2) :: fs

def dead : List Fact → Bool
  | [] => false
  | f :: fs => fs.any fun g => knownF [f] g.1 == some (!g.2)

theorem dead_ok {θ : Env} {fs : List Fact} (hf : Holds θ fs) : dead fs = false := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    refine Bool.eq_false_iff.mpr fun h => ?_
    obtain ⟨g, h1, h2⟩ := List.any_eq_true.mp h
    rw [beq_iff_eq] at h2
    have h3 := knownF_eval (fs := [f]) (fun x hx => hf x (List.mem_singleton.mp hx ▸ List.mem_cons_self ..)) h2
    have h4 := hf g (List.mem_cons_of_mem _ h1)
    rw [h4] at h3
    cases g.2 <;> simp at h3

theorem learn_holds {θ : Env} {fs : List Fact} (hf : Holds θ fs) {t : Tm} {b : Bool} (h : eval θ t ≠ 0 ↔ b = true) :
    Holds θ (learn fs t b) := by
  intro f hm
  rcases List.mem_cons.mp hm with rfl | hm
  · dsimp only
    rw [strip_eval] at h
    revert h
    cases b <;> cases (strip t).2 <;> simp
  · exact hf f hm

end WasmLeaf
