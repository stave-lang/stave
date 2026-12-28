import Ir.Act
import WasmLeaf.Simp

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)
open Ir (IT)

def Size (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64
instance (n : Nat) : Decidable (Size n) := inferInstanceAs (Decidable (_ ∨ _))

def canon (n : Nat) (z : Int) : W64 := if n = 64 then BitVec.ofInt 64 z else up (BitVec.ofInt 32 z)
def wd (n : Nat) : IntTy := if n = 64 then .i64 else .i32
def vt (n : Nat) : ValTy := if n = 64 then .i64 else .i32

structure IsInt (it : IT) (θ : Env) (a : Tm) (z : Int) : Prop where
  fits : it.fits z = true
  ev : eval θ a = canon it.bits z

theorem fits_iff (it : IT) (z : Int) : it.fits z = true ↔ it.lo ≤ z ∧ z ≤ it.hi := by
  unfold IT.fits
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem lo_ofInt (z : Int) : lo (BitVec.ofInt 64 z) = BitVec.ofInt 32 z := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem canon_lo (n : Nat) (z : Int) : lo (canon n z) = BitVec.ofInt 32 z := by
  unfold canon; split
  · exact lo_ofInt z
  · exact lo_up _

theorem canon_ne {n : Nat} (h : n ≠ 64) (z : Int) : canon n z = up (BitVec.ofInt 32 z) := by
  unfold canon; rw [ite_eq_right h]

theorem ofInt_sub' (w : Nat) (x y : Int) : BitVec.ofInt w (x - y) = BitVec.ofInt w x - BitVec.ofInt w y := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

theorem canon_add (n : Nat) (x y : Int) : binV (wd n) .add (canon n x) (canon n y) = canon n (x + y) := by
  by_cases h : n = 64
  · subst h; simp only [wd, canon, ite_true, binV, tot, IntBin.eval, BitVec.ofInt_add]
  · simp only [wd, h, ite_false, binV, tot, IntBin.eval, lo_up, canon_ne h, BitVec.ofInt_add]

theorem canon_sub (n : Nat) (x y : Int) : binV (wd n) .sub (canon n x) (canon n y) = canon n (x - y) := by
  by_cases h : n = 64
  · subst h; simp only [wd, canon, ite_true, binV, tot, IntBin.eval, ofInt_sub']
  · simp only [wd, h, ite_false, binV, tot, IntBin.eval, lo_up, canon_ne h, ofInt_sub']

theorem canon_mul (n : Nat) (x y : Int) : binV (wd n) .mul (canon n x) (canon n y) = canon n (x * y) := by
  by_cases h : n = 64
  · subst h; simp only [wd, canon, ite_true, binV, tot, IntBin.eval, BitVec.ofInt_mul]
  · simp only [wd, h, ite_false, binV, tot, IntBin.eval, lo_up, canon_ne h, BitVec.ofInt_mul]

def norm (it : IT) (a : Tm) : Tm :=
  if it.bits = 8 ∨ it.bits = 16 then
    if it.signed then mkLow (mkSext it.bits a) else mkBin .i32 .and a (.const (BitVec.ofNat 64 (2 ^ it.bits - 1)))
  else a

theorem wrap_cong (it : IT) (z : Int) : ∃ k : Int, it.wrap z = z + k * (2 ^ it.bits : Nat) := by
  unfold IT.wrap IT.rep
  have hp : (0 : Int) < (2 ^ it.bits : Nat) := by exact_mod_cast Nat.two_pow_pos _
  have h0 := Int.emod_nonneg z (Int.ne_of_gt hp)
  have h1 := Int.emod_add_mul_ediv z (2 ^ it.bits : Nat)
  rw [Int.toNat_of_nonneg h0]
  split
  · refine ⟨-(z / (2 ^ it.bits : Nat)) - 1, ?_⟩
    rw [Int.sub_mul, Int.neg_mul, Int.mul_comm (z / _)]
    omega
  · refine ⟨-(z / (2 ^ it.bits : Nat)), ?_⟩
    rw [Int.neg_mul, Int.mul_comm (z / _)]
    omega

theorem ofInt_shift (w : Nat) (z k : Int) : BitVec.ofInt w (z + k * (2 ^ w : Nat)) = BitVec.ofInt w z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.add_mul_emod_self_right]

theorem wrap_fits {it : IT} (h : Size it.bits) (z : Int) : it.fits (it.wrap z) = true := by
  obtain ⟨s, n⟩ := it
  rw [fits_iff]
  unfold IT.wrap IT.rep IT.lo IT.hi
  rcases h with h | h | h | h <;> dsimp only at h <;> subst h <;> cases s <;>
    simp only [Bool.false_eq_true, false_and, true_and, ite_true, ite_false, Nat.reduceSub, Nat.reducePow, Int.reducePow] <;>
    first | omega | (split <;> omega)

theorem wrap_id {it : IT} (h : Size it.bits) {z : Int} (hz : it.fits z = true) : it.wrap z = z := by
  obtain ⟨s, n⟩ := it
  rw [fits_iff] at hz
  unfold IT.lo IT.hi at hz
  unfold IT.wrap IT.rep
  rcases h with h | h | h | h <;> dsimp only at h <;> subst h <;> cases s <;>
    simp only [Bool.false_eq_true, false_and, true_and, ite_true, ite_false, Nat.reduceSub, Nat.reducePow, Int.reducePow] at hz ⊢ <;>
    first | omega | (split <;> omega)

theorem sext_ofInt {n : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32) (z : Int) :
    sextV n (up (BitVec.ofInt 32 z)) = BitVec.ofInt 64 (IT.wrap ⟨true, n⟩ z) := by
  unfold sextV
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt]
  have e : ((up (BitVec.ofInt 32 z)).setWidth n).toNat = (z % (2 ^ n : Nat)).toNat := by
    rw [BitVec.toNat_setWidth, up_toNat, BitVec.toNat_ofInt]
    rcases hn with rfl | rfl | rfl <;> omega
  rw [BitVec.toInt_eq_toNat_cond, e]
  unfold IT.wrap IT.rep
  rcases hn with rfl | rfl | rfl <;>
    simp only [true_and, Nat.reduceSub, Nat.reducePow, Int.bmod_def] <;> split <;> split <;> omega

theorem norm_ok {it : IT} {θ : Env} {a : Tm} {z : Int} (h : Size it.bits) (ha : eval θ a = canon it.bits z) :
    IsInt it θ (norm it a) (it.wrap z) := by
  refine ⟨wrap_fits h z, ?_⟩
  unfold norm
  obtain ⟨s, n⟩ := it
  dsimp only at h ha ⊢
  split
  · rename_i hs
    have h64 : n ≠ 64 := by omega
    rw [canon_ne h64] at ha ⊢
    split
    · rename_i hsg; subst hsg
      rw [mkLow_eval, mkSext_eval, ha, sext_ofInt (by omega), lo_ofInt]
    · rename_i hsg
      have : s = false := by simpa using hsg
      subst this
      rw [mkBin_eval, ha]
      simp only [eval, binV, tot, IntBin.eval, lo_up]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofInt, BitVec.toNat_ofInt, lo_toNat, BitVec.toNat_ofNat]
      unfold IT.wrap IT.rep
      have hm : ∀ v : Nat, v &&& (2 ^ n - 1) = v % 2 ^ n := fun v => Nat.and_two_pow_sub_one_eq_mod v n
      rcases hs with rfl | rfl
      · rw [show (2 ^ 8 - 1) % 2 ^ 64 % 2 ^ 32 = 2 ^ 8 - 1 from rfl, hm]
        simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
        omega
      · rw [show (2 ^ 16 - 1) % 2 ^ 64 % 2 ^ 32 = 2 ^ 16 - 1 from rfl, hm]
        simp only [Bool.false_eq_true, false_and, ite_false, Nat.reducePow]
        omega
  · rename_i hs
    rw [ha]
    obtain ⟨k, hk⟩ := wrap_cong ⟨s, n⟩ z
    dsimp only at hk
    rw [hk]
    rcases h with h | h | h | h
    · omega
    · omega
    · subst h; rw [canon_ne (by decide), canon_ne (by decide), ofInt_shift]
    · subst h; simp only [canon, ite_true]; rw [ofInt_shift]

inductive Plan
  | val (ss : List SV)
  | trap (k : Ir.TrapKind)
  | none
  | ite (c : Tm) (p q : Plan)
deriving Repr

inductive Got (P : List SV → Prop) (Q : Ir.TrapKind → Prop) (θ : Env) : Plan → Prop
  | val {ss : List SV} : P ss → Got P Q θ (.val ss)
  | trap {k : Ir.TrapKind} : Q k → Got P Q θ (.trap k)
  | yes {c : Tm} {p q : Plan} : eval θ c ≠ 0 → Got P Q θ p → Got P Q θ (.ite c p q)
  | no {c : Tm} {p q : Plan} : eval θ c = 0 → Got P Q θ q → Got P Q θ (.ite c p q)

theorem Got.imp {P P' : List SV → Prop} {Q Q' : Ir.TrapKind → Prop} {θ : Env} {p : Plan} (h : Got P Q θ p)
    (hp : ∀ ss, P ss → P' ss) (hq : ∀ k, Q k → Q' k) : Got P' Q' θ p := by
  induction h with
  | val h => exact .val (hp _ h)
  | trap h => exact .trap (hq _ h)
  | yes h _ ih => exact .yes h ih
  | no h _ ih => exact .no h ih

theorem Got.split {P : List SV → Prop} {Q : Ir.TrapKind → Prop} {θ : Env} {c : Tm} {p q : Plan}
    (h1 : eval θ c ≠ 0 → Got P Q θ p) (h2 : eval θ c = 0 → Got P Q θ q) : Got P Q θ (.ite c p q) := by
  by_cases h : eval θ c = 0
  · exact .no h (h2 h)
  · exact .yes h (h1 h)

def Fine (it : IT) (θ : Env) (r : Ir.Res) (p : Plan) : Prop :=
  Got (fun ss => ∃ a z, r = .ok z ∧ ss = [⟨vt it.bits, a⟩] ∧ IsInt it θ a z) (fun k => r = .trap k) θ p

def ext (s : Bool) (a : Tm) : Tm := if s then mkSext 32 a else mkLow a

theorem ext_ok {s : Bool} {n : Nat} {θ : Env} {a : Tm} {z : Int} (hn : n ≠ 64) (hs : Size n) (h : IsInt ⟨s, n⟩ θ a z) :
    eval θ (ext s a) = BitVec.ofInt 64 z := by
  have h1 := h.ev
  rw [canon_ne hn] at h1
  have h2 := h.fits
  rw [fits_iff] at h2
  unfold IT.lo IT.hi at h2
  unfold ext
  cases s with
  | true =>
    simp only [ite_true, mkSext_eval, h1]
    rw [sext_ofInt (by omega), wrap_id (.inr (.inr (.inl rfl)))]
    rw [fits_iff]
    unfold IT.lo IT.hi
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [ite_true, Nat.reduceSub, Int.reducePow] at h2 ⊢ <;> omega
  | false =>
    simp only [Bool.false_eq_true, ite_false, mkLow_eval, h1, lo_up]
    apply BitVec.eq_of_toNat_eq
    rw [up_toNat, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    rcases hs with rfl | rfl | rfl | rfl <;> simp only [Bool.false_eq_true, ite_false, Int.reducePow] at h2 <;> omega

theorem ne_v (t : IntTy) (x y : W64) : relV t .ne x y ≠ 0 ↔ (match t with | .i32 => lo x ≠ lo y | .i64 => x ≠ y) := by
  rw [relV_ne]; cases t <;> simp [IntRel.eval]

theorem canon_inj {it : IT} (h : Size it.bits) {x y : Int} (hx : it.fits x = true) (hy : it.fits y = true)
    (e : canon it.bits x = canon it.bits y) : x = y := by
  obtain ⟨s, n⟩ := it
  rw [fits_iff] at hx hy
  unfold IT.lo IT.hi at hx hy
  dsimp only at h e
  have e2 := congrArg BitVec.toNat e
  rcases h with rfl | rfl | rfl | rfl <;> cases s <;>
    simp only [canon, Nat.reduceEqDiff, ite_false, ite_true, up_toNat, BitVec.toNat_ofInt, Bool.false_eq_true, Nat.reduceSub,
      Int.reducePow, Nat.reducePow] at hx hy e2 <;> omega

def mulU (a b : Tm) : Plan :=
  let r := mkBin .i64 .mul a b
  let byConst := fun (a : Tm) (c : W64) =>
    if c = 0 ∨ c = 1 then Plan.val [⟨.i64, r⟩]
    else .ite (mkRel .i64 .gtU a (.const ((BitVec.allOnes 64).udiv c))) (.trap .overflow) (.val [⟨.i64, r⟩])
  match a, b with
  | a, .const c => byConst a c
  | .const c, b => byConst b c
  | a, b => .ite (mkRel .i64 .ne b (.const 0))
      (.ite (mkRel .i64 .ne (mkBin .i64 .divU r b) a) (.trap .overflow) (.val [⟨.i64, r⟩])) (.val [⟨.i64, r⟩])

def mulS (a b : Tm) : Plan :=
  let r := mkBin .i64 .mul a b
  .ite (mkRel .i64 .ne b (.const 0))
    (.ite (mkBin .i32 .and (mkRel .i64 .eq b (.const (BitVec.allOnes 64))) (mkRel .i64 .eq a (.const (BitVec.intMin 64)))) (.trap .overflow)
      (.ite (mkRel .i64 .ne (mkBin .i64 .divS r b) a) (.trap .overflow) (.val [⟨.i64, r⟩]))) (.val [⟨.i64, r⟩])

def checked (it : IT) (op : IntBin) (a b : Tm) : Option Plan :=
  if it.bits = 64 then
    let r := mkBin .i64 op a b
    match op, it.signed with
    | .add, false => some (.ite (mkRel .i64 .ltU r a) (.trap .overflow) (.val [⟨.i64, r⟩]))
    | .sub, false => some (.ite (mkRel .i64 .ltU a b) (.trap .overflow) (.val [⟨.i64, r⟩]))
    | .add, true => some (.ite (mkRel .i64 .ltS (mkBin .i64 .and (mkBin .i64 .xor a r) (mkBin .i64 .xor b r)) (.const 0))
        (.trap .overflow) (.val [⟨.i64, r⟩]))
    | .sub, true => some (.ite (mkRel .i64 .ltS (mkBin .i64 .and (mkBin .i64 .xor a b) (mkBin .i64 .xor a r)) (.const 0))
        (.trap .overflow) (.val [⟨.i64, r⟩]))
    | .mul, false => some (mulU a b)
    | .mul, true => some (mulS a b)
    | _, _ => none
  else if it.bits = 32 then
    let r := mkBin .i64 op (ext it.signed a) (ext it.signed b)
    some (.ite (mkRel .i64 .ne r (ext it.signed (mkLow r))) (.trap .overflow) (.val [⟨.i32, mkLow r⟩]))
  else
    let r := mkBin .i32 op a b
    some (.ite (mkRel .i32 .ne r (norm it r)) (.trap .overflow) (.val [⟨.i32, r⟩]))

def intOp : IntBin → Int → Int → Int
  | .add, x, y => x + y | .sub, x, y => x - y | _, x, y => x * y

def Lin (op : IntBin) : Prop := op = .add ∨ op = .sub ∨ op = .mul

theorem lin_canon {op : IntBin} (h : Lin op) (n : Nat) (x y : Int) :
    binV (wd n) op (canon n x) (canon n y) = canon n (intOp op x y) := by
  rcases h with rfl | rfl | rfl
  · exact canon_add n x y
  · exact canon_sub n x y
  · exact canon_mul n x y

theorem mul_abs {x y : Int} {B : Nat} (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) : (x * y).natAbs ≤ B * B := by
  rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy

theorem lin_small {op : IntBin} (h : Lin op) {x y : Int} (hx : -4294967296 < x ∧ x < 4294967296)
    (hy : -4294967296 < y ∧ y < 4294967296) :
    -18446744073709551616 < intOp op x y ∧ intOp op x y < 18446744073709551616 := by
  rcases h with rfl | rfl | rfl <;> simp only [intOp]
  · omega
  · omega
  · have := mul_abs (x := x) (y := y) (B := 4294967295) (by omega) (by omega)
    omega

theorem lin_small_s {op : IntBin} (h : Lin op) {x y : Int} {B : Nat} (hB : 2 ≤ B) (hx : x.natAbs ≤ B)
    (hy : y.natAbs ≤ B) : (intOp op x y).natAbs ≤ B * B := by
  have : B + B ≤ B * B := by have := Nat.mul_le_mul_right B hB; omega
  rcases h with rfl | rfl | rfl <;> simp only [intOp]
  · omega
  · omega
  · exact mul_abs hx hy

theorem mul_nonneg' {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := Int.mul_nonneg hx hy

theorem keep_ok {it : IT} {z : Int} (h : it.fits z = true) : it.keep z = .ok z := by unfold IT.keep; rw [ite_eq_left h]
theorem keep_no {it : IT} {z : Int} (h : ¬ it.fits z = true) : it.keep z = .trap .overflow := by unfold IT.keep; rw [ite_eq_right h]

end WasmLeaf
