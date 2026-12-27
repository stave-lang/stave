import A64Stave.RefineRun

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Ir (IT Val Types Ty Key Mem Total Arith Cast Act)
open Ir.Code (Res.act closedValue Names)

def isU (T : Types) (t : Ty) (n : Nat) : Bool := match T.key t with
  | .int false w => w.bits == n
  | _ => false

def isI (T : Types) (t : Ty) (n : Nat) : Bool := match T.key t with
  | .int true w => w.bits == n
  | _ => false

def isB (T : Types) (t : Ty) : Bool := match T.key t with
  | .bool => true
  | _ => false

simproc_decl isUOf (isU _ _ _) := closedValue
simproc_decl isIOf (isI _ _ _) := closedValue
simproc_decl isBOf (isB _ _) := closedValue

section
variable {T : Types} {t u : Ty} {n k : Nat}

theorem isU_key (h : isU T t n = true) : ∃ w, T.key t = .int false w ∧ w.bits = n := by
  unfold isU at h
  split at h
  · rename_i w hw; exact ⟨w, hw, eq_of_beq h⟩
  · cases h

theorem isI_key (h : isI T t n = true) : ∃ w, T.key t = .int true w ∧ w.bits = n := by
  unfold isI at h
  split at h
  · rename_i w hw; exact ⟨w, hw, eq_of_beq h⟩
  · cases h

theorem isB_key (h : isB T t = true) : T.key t = .bool := by
  unfold isB at h
  split at h
  · assumption
  · cases h

theorem isU_it (h : isU T t n = true) : (T.key t).it = IT.mk false n ∧ ∀ z, (T.key t).val z = .int z := by
  obtain ⟨w, hk, rfl⟩ := isU_key h
  rw [hk]
  exact ⟨rfl, fun _ => rfl⟩

theorem isI_it (h : isI T t n = true) : (T.key t).it = IT.mk true n ∧ ∀ z, (T.key t).val z = .int z := by
  obtain ⟨w, hk, rfl⟩ := isI_key h
  rw [hk]
  exact ⟨rfl, fun _ => rfl⟩

theorem isI_two (h : isI T t n = true) : 8 ≤ n := by
  obtain ⟨w, _, rfl⟩ := isI_key h
  cases w <;> decide

theorem wrapI (z : Int) (h : 1 ≤ n) : (IT.mk true n).wrap z = (BitVec.ofInt n z).toInt := by
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  unfold IT.wrap IT.rep
  simp only [true_and, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofInt]
  split <;> split <;> omega

theorem total_un {o : Total} (hu : isU T t n = true) (he : o ≠ .eq) (hn : o ≠ .ne) (hw : o ≠ .mulWide) (h1 : o ≠ .checkedAdd) (h2 : o ≠ .checkedSub)
    (h3 : o ≠ .checkedMul) (a b : Val) : Total.run T t u o a b = .int (o.int (IT.mk false n) a.toInt b.toInt) := by
  obtain ⟨h, hv⟩ := isU_it hu
  cases o <;> first | contradiction | (show (T.key t).val _ = _; rw [hv, h])

theorem total_in {o : Total} (hu : isI T t n = true) (he : o ≠ .eq) (hn : o ≠ .ne) (hw : o ≠ .mulWide) (h1 : o ≠ .checkedAdd) (h2 : o ≠ .checkedSub)
    (h3 : o ≠ .checkedMul) (a b : Val) : Total.run T t u o a b = .int (o.int (IT.mk true n) a.toInt b.toInt) := by
  obtain ⟨h, hv⟩ := isI_it hu
  cases o <;> first | contradiction | (show (T.key t).val _ = _; rw [hv, h])

theorem total_bo {o : Total} (hu : isB T t = true) (he : o ≠ .eq) (hn : o ≠ .ne) (hw : o ≠ .mulWide) (h1 : o ≠ .checkedAdd) (h2 : o ≠ .checkedSub)
    (h3 : o ≠ .checkedMul) (a b : Val) : Total.run T t u o a b = .bool (o.int (IT.mk false 1) a.toInt b.toInt != 0) := by
  have h := isB_key hu
  cases o <;> first | contradiction | (show (T.key t).val _ = _; rw [h]; rfl)

variable (x y : BitVec n)

macro "tot" o:term:max h:term:max : tactic => `(tactic| rw [total_un (o := $o) $h nofun nofun nofun nofun nofun nofun])
macro "toti" o:term:max h:term:max : tactic => `(tactic| rw [total_in (o := $o) $h nofun nofun nofun nofun nofun nofun])
macro "totb" o:term:max h:term:max : tactic => `(tactic| rw [total_bo (o := $o) $h nofun nofun nofun nofun nofun nofun])

theorem u_add (h : isU T t n = true) : Total.run T t u .addWrap (U x) (U y) = U (x + y) := by
  tot .addWrap h; exact congrArg Val.int (int_add x y)

theorem u_sub (h : isU T t n = true) : Total.run T t u .subWrap (U x) (U y) = U (x - y) := by
  tot .subWrap h; exact congrArg Val.int (int_sub x y)

theorem u_mul (h : isU T t n = true) : Total.run T t u .mulWrap (U x) (U y) = U (x * y) := by
  tot .mulWrap h; exact congrArg Val.int (int_mul x y)

theorem u_and (h : isU T t n = true) : Total.run T t u .and (U x) (U y) = U (x &&& y) := by
  tot .and h; exact congrArg Val.int (int_and x y)

theorem u_or (h : isU T t n = true) : Total.run T t u .or (U x) (U y) = U (x ||| y) := by
  tot .or h; exact congrArg Val.int (int_or x y)

theorem u_xor (h : isU T t n = true) : Total.run T t u .xor (U x) (U y) = U (x ^^^ y) := by
  tot .xor h; exact congrArg Val.int (int_xor x y)

theorem u_not (h : isU T t n = true) (b : Val) : Total.run T t u .not (U x) b = U (~~~x) := by
  tot .not h; exact congrArg Val.int (int_not x)

theorem masked_u (s : Bool) (y : BitVec k) : (IT.mk s n).masked (y.toNat : Int) = y.toNat % n := by
  unfold IT.masked
  rw [← Int.natCast_emod, Int.toNat_natCast]

theorem u_shl (h : isU T t n = true) (y : BitVec k) : Total.run T t u .shlWrap (U x) (U y) = U (x <<< (y.toNat % n)) := by
  tot .shlWrap h
  show Val.int ((IT.mk false n).wrap ((x.toNat : Int) * 2 ^ (IT.mk false n).masked (y.toNat : Int))) = _
  rw [masked_u]
  exact congrArg Val.int (int_shl x _)

theorem u_shr (h : isU T t n = true) (y : BitVec k) : Total.run T t u .shrWrap (U x) (U y) = U (x >>> (y.toNat % n)) := by
  tot .shrWrap h
  show Val.int ((x.toNat : Int) / 2 ^ (IT.mk false n).masked (y.toNat : Int)) = _
  rw [masked_u]
  exact congrArg Val.int (int_shr x _)

theorem i_add (h : isI T t n = true) : Total.run T t u .addWrap (I x) (I y) = I (x + y) := by
  toti .addWrap h
  show Val.int ((IT.mk true n).wrap (x.toInt + y.toInt)) = _
  rw [wrapI _ (by have := isI_two h; omega), BitVec.ofInt_add, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rfl

theorem i_sub (h : isI T t n = true) : Total.run T t u .subWrap (I x) (I y) = I (x - y) := by
  toti .subWrap h
  show Val.int ((IT.mk true n).wrap (x.toInt - y.toInt)) = _
  rw [wrapI _ (by have := isI_two h; omega), Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg]
  rfl

theorem i_mul (h : isI T t n = true) : Total.run T t u .mulWrap (I x) (I y) = I (x * y) := by
  toti .mulWrap h
  show Val.int ((IT.mk true n).wrap (x.toInt * y.toInt)) = _
  rw [wrapI _ (by have := isI_two h; omega), BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rfl

theorem i_shr (h : isI T t n = true) (y : BitVec k) : Total.run T t u .shrWrap (I x) (U y) = I (x.sshiftRight (y.toNat % n)) := by
  toti .shrWrap h
  show Val.int (x.toInt / 2 ^ (IT.mk true n).masked (y.toNat : Int)) = _
  rw [masked_u]
  exact congrArg Val.int (int_sar x _)

theorem i_shr_lit (h : isI T t n = true) (j : Nat) (hj : j < n) (hk : j < 2 ^ (k - 1)) (h1 : 1 ≤ k) :
    Total.run T t u .shrWrap (I x) (I (BitVec.ofNat k j)) = I (x.sshiftRight j) := by
  toti .shrWrap h
  show Val.int (x.toInt / 2 ^ (IT.mk true n).masked (BitVec.ofNat k j).toInt) = _
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h3 : (BitVec.ofNat k j).toInt = j := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  have h4 : (IT.mk true n).masked (j : Int) = j := by
    unfold IT.masked
    dsimp only
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
  rw [h3, h4]
  exact congrArg Val.int (int_sar x _)

theorem bool_of (c : Prop) [Decidable c] : ((if c then 1 else 0 : Int) != 0) = decide c := by
  by_cases h : c <;> simp [h]

theorem u_lt (h : isB T t = true) : Total.run T t u .lt (U x) (U y) = .bool (x.ult y) := by
  totb .lt h
  show Val.bool ((if (x.toNat : Int) < (y.toNat : Int) then 1 else 0 : Int) != 0) = _
  rw [bool_of]
  simp only [BitVec.ult, Int.ofNat_lt]

theorem u_le (h : isB T t = true) : Total.run T t u .le (U x) (U y) = .bool (x.ule y) := by
  totb .le h
  show Val.bool ((if (x.toNat : Int) ≤ (y.toNat : Int) then 1 else 0 : Int) != 0) = _
  rw [bool_of]
  simp only [BitVec.ule, Int.ofNat_le]

theorem u_gt (h : isB T t = true) : Total.run T t u .gt (U x) (U y) = .bool (y.ult x) := by
  totb .gt h
  show Val.bool ((if (y.toNat : Int) < (x.toNat : Int) then 1 else 0 : Int) != 0) = _
  rw [bool_of]
  simp only [BitVec.ult, Int.ofNat_lt]

theorem u_ge (h : isB T t = true) : Total.run T t u .ge (U x) (U y) = .bool (y.ule x) := by
  totb .ge h
  show Val.bool ((if (y.toNat : Int) ≤ (x.toNat : Int) then 1 else 0 : Int) != 0) = _
  rw [bool_of]
  simp only [BitVec.ule, Int.ofNat_le]

theorem i_lt (h : isB T t = true) : Total.run T t u .lt (I x) (I y) = .bool (x.slt y) := by
  totb .lt h; exact congrArg Val.bool (bool_of _)

theorem i_le (h : isB T t = true) : Total.run T t u .le (I x) (I y) = .bool (x.sle y) := by
  totb .le h; exact congrArg Val.bool (bool_of _)

theorem i_gt (h : isB T t = true) : Total.run T t u .gt (I x) (I y) = .bool (y.slt x) := by
  totb .gt h; exact congrArg Val.bool (bool_of _)

theorem i_ge (h : isB T t = true) : Total.run T t u .ge (I x) (I y) = .bool (y.sle x) := by
  totb .ge h; exact congrArg Val.bool (bool_of _)

theorem u_same : (U x).same (U y) = (x == y) := by
  show ((x.toNat : Int) == (y.toNat : Int)) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  omega

theorem i_same : (I x).same (I y) = (x == y) := by
  show (x.toInt == y.toInt) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj]

theorem b_same (a b : Bool) : (Val.bool a).same (.bool b) = (a == b) := by cases a <;> cases b <;> rfl

theorem v_eq (a b : Val) : Total.run T t u .eq a b = .bool (a.same b) := rfl
theorem v_ne (a b : Val) : Total.run T t u .ne a b = .bool (!a.same b) := rfl

theorem b_and (h : isB T t = true) (a b : Bool) : Total.run T t u .and (.bool a) (.bool b) = .bool (a && b) := by
  totb .and h; cases a <;> cases b <;> rfl

theorem b_or (h : isB T t = true) (a b : Bool) : Total.run T t u .or (.bool a) (.bool b) = .bool (a || b) := by
  totb .or h; cases a <;> cases b <;> rfl

theorem b_xor (h : isB T t = true) (a b : Bool) : Total.run T t u .xor (.bool a) (.bool b) = .bool (a ^^ b) := by
  totb .xor h; cases a <;> cases b <;> rfl

theorem b_not (h : isB T t = true) (a : Bool) (b : Val) : Total.run T t u .not (.bool a) b = .bool (!a) := by
  totb .not h; cases a <;> rfl

theorem cast_run {c : Cast} (hc : c = .exact ∨ c = .wrap) {s : Bool} (hu : (T.key t).it = IT.mk s n) (hv : ∀ z, (T.key t).val z = .int z)
    (hk : ∃ w, T.key t = .int s w) (z : Int) (v : Val) (h : v.toInt = z) (hn : v = .int z ∨ ∃ b, v = .bool b) : Cast.run T t c v = .int ((IT.mk s n).wrap z) := by
  obtain ⟨w, hk⟩ := hk
  subst h
  rcases hc with rfl | rfl
  · unfold Cast.run
    rw [hk] at hu hv ⊢
    rcases hn with hn | ⟨b, rfl⟩
    · rw [hn]
      show (Key.int s w).val ((Key.int s w).it.wrap _) = _
      rw [hu]; rfl
    · show (Key.int s w).val ((Key.int s w).it.wrap _) = _
      rw [hu]; rfl
  · show (T.key t).val ((T.key t).it.wrap _) = _
    rw [hu, hv]

theorem cast_uu {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t n = true) (x : BitVec k) : Cast.run T t c (U x) = U (x.setWidth n) := by
  obtain ⟨w, hk, _⟩ := isU_key h
  rw [cast_run hc (isU_it h).1 (isU_it h).2 ⟨w, hk⟩ _ _ rfl (.inl rfl)]
  show Val.int ((IT.mk false n).wrap (x.toNat : Int)) = _
  rw [wrapU_nat, BitVec.ofNat_toNat]
  rfl

theorem cast_iu {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t n = true) (x : BitVec k) : Cast.run T t c (I x) = U (x.signExtend n) := by
  obtain ⟨w, hk, _⟩ := isU_key h
  rw [cast_run hc (isU_it h).1 (isU_it h).2 ⟨w, hk⟩ _ _ rfl (.inl rfl)]
  show Val.int ((IT.mk false n).wrap x.toInt) = _
  rw [wrapU]
  rfl

theorem cast_ii {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t n = true) (x : BitVec k) : Cast.run T t c (I x) = I (x.signExtend n) := by
  obtain ⟨w, hk, _⟩ := isI_key h
  rw [cast_run hc (isI_it h).1 (isI_it h).2 ⟨w, hk⟩ _ _ rfl (.inl rfl)]
  show Val.int ((IT.mk true n).wrap x.toInt) = _
  rw [wrapI _ (by have := isI_two h; omega)]
  rfl

theorem cast_ui {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t n = true) (x : BitVec k) : Cast.run T t c (U x) = I (x.setWidth n) := by
  obtain ⟨w, hk, _⟩ := isI_key h
  rw [cast_run hc (isI_it h).1 (isI_it h).2 ⟨w, hk⟩ _ _ rfl (.inl rfl)]
  show Val.int ((IT.mk true n).wrap (x.toNat : Int)) = _
  rw [wrapI _ (by have := isI_two h; omega), BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  rfl

theorem cast_bu {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t n = true) (b : Bool) : Cast.run T t c (.bool b) = U ((BitVec.ofBool b).setWidth n) := by
  obtain ⟨w, hk, _⟩ := isU_key h
  rw [cast_run hc (isU_it h).1 (isU_it h).2 ⟨w, hk⟩ _ _ rfl (.inr ⟨b, rfl⟩)]
  have : (Val.bool b).toInt = (((BitVec.ofBool b).toNat : Nat) : Int) := by cases b <;> rfl
  rw [this, wrapU_nat, BitVec.ofNat_toNat]
  rfl

theorem cast_uu8 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 8 = true) (x : BitVec k) : Cast.run T t c (U x) = U (x.setWidth 8) := cast_uu hc h x
theorem cast_uu16 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 16 = true) (x : BitVec k) : Cast.run T t c (U x) = U (x.setWidth 16) := cast_uu hc h x
theorem cast_uu32 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 32 = true) (x : BitVec k) : Cast.run T t c (U x) = U (x.setWidth 32) := cast_uu hc h x
theorem cast_uu64 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 64 = true) (x : BitVec k) : Cast.run T t c (U x) = U (x.setWidth 64) := cast_uu hc h x
theorem cast_iu8 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 8 = true) (x : BitVec k) : Cast.run T t c (I x) = U (x.signExtend 8) := cast_iu hc h x
theorem cast_iu16 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 16 = true) (x : BitVec k) : Cast.run T t c (I x) = U (x.signExtend 16) := cast_iu hc h x
theorem cast_iu32 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 32 = true) (x : BitVec k) : Cast.run T t c (I x) = U (x.signExtend 32) := cast_iu hc h x
theorem cast_iu64 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 64 = true) (x : BitVec k) : Cast.run T t c (I x) = U (x.signExtend 64) := cast_iu hc h x
theorem cast_ii8 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 8 = true) (x : BitVec k) : Cast.run T t c (I x) = I (x.signExtend 8) := cast_ii hc h x
theorem cast_ii16 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 16 = true) (x : BitVec k) : Cast.run T t c (I x) = I (x.signExtend 16) := cast_ii hc h x
theorem cast_ii32 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 32 = true) (x : BitVec k) : Cast.run T t c (I x) = I (x.signExtend 32) := cast_ii hc h x
theorem cast_ii64 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 64 = true) (x : BitVec k) : Cast.run T t c (I x) = I (x.signExtend 64) := cast_ii hc h x
theorem cast_ui8 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 8 = true) (x : BitVec k) : Cast.run T t c (U x) = I (x.setWidth 8) := cast_ui hc h x
theorem cast_ui16 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 16 = true) (x : BitVec k) : Cast.run T t c (U x) = I (x.setWidth 16) := cast_ui hc h x
theorem cast_ui32 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 32 = true) (x : BitVec k) : Cast.run T t c (U x) = I (x.setWidth 32) := cast_ui hc h x
theorem cast_ui64 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isI T t 64 = true) (x : BitVec k) : Cast.run T t c (U x) = I (x.setWidth 64) := cast_ui hc h x
theorem cast_bu8 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 8 = true) (b : Bool) : Cast.run T t c (.bool b) = U ((BitVec.ofBool b).setWidth 8) := cast_bu hc h b
theorem cast_bu16 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 16 = true) (b : Bool) : Cast.run T t c (.bool b) = U ((BitVec.ofBool b).setWidth 16) := cast_bu hc h b
theorem cast_bu32 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 32 = true) (b : Bool) : Cast.run T t c (.bool b) = U ((BitVec.ofBool b).setWidth 32) := cast_bu hc h b
theorem cast_bu64 {c : Cast} (hc : c = .exact ∨ c = .wrap) (h : isU T t 64 = true) (b : Bool) : Cast.run T t c (.bool b) = U ((BitVec.ofBool b).setWidth 64) := cast_bu hc h b

end

theorem lit_u (n : Nat) (z : Int) (h : 0 ≤ z ∧ z < (2 ^ n : Nat)) : Val.int z = U (BitVec.ofInt n z) := by
  unfold U
  rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt h.1 h.2, Int.toNat_of_nonneg h.1]

theorem lit32 (z : Int) (h : (decide (0 ≤ z) && decide (z < 4294967296)) = true) : Key.val (.int false .w32) z = U (BitVec.ofInt 32 z) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact lit_u 32 z (by omega)

theorem lit64 (z : Int) (h : (decide (0 ≤ z) && decide (z < 18446744073709551616)) = true) : Key.val (.int false .w64) z = U (BitVec.ofInt 64 z) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact lit_u 64 z (by omega)

theorem litSize (z : Int) (h : (decide (0 ≤ z) && decide (z < 18446744073709551616)) = true) : Key.val (.int false .size) z = U (BitVec.ofInt 64 z) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact lit_u 64 z (by omega)

theorem litI32 (z : Int) (h : (decide (-2147483648 ≤ z) && decide (z < 2147483648)) = true) : Key.val (.int true .w32) z = I (BitVec.ofInt 32 z) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  show Val.int z = Val.int _
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  congr 1
  split <;> omega

theorem litI64 (z : Int) (h : (decide (-9223372036854775808 ≤ z) && decide (z < 9223372036854775808)) = true) :
    Key.val (.int true .w64) z = I (BitVec.ofInt 64 z) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  show Val.int z = Val.int _
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  congr 1
  split <;> omega

def isW (w : Ir.IntW) (n : Nat) : Bool := w.bits == n

simproc_decl isWOf (isW _ _) := closedValue

section
variable {n k : Nat} {m : Mem} {w : Ir.IntW}

theorem keepU (z : Int) : (IT.mk false n).keep z = if 0 ≤ z ∧ z < ((2 ^ n : Nat) : Int) then .ok z else .trap .overflow := by
  unfold IT.keep IT.fits IT.lo IT.hi
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
  have : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
  rw [this]
  congr 1
  exact propext (by omega)

theorem keepI (z : Int) : (IT.mk true n).keep z = if -(2 ^ (n - 1) : Nat) ≤ z ∧ z < ((2 ^ (n - 1) : Nat) : Int) then .ok z else .trap .overflow := by
  unfold IT.keep IT.fits IT.lo IT.hi
  simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq]
  have : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by simp
  rw [this]
  congr 1
  exact propext (by omega)

theorem keep_out (z : Int) : (IT.mk true n).keep z = if (decide (z ≥ 2 ^ (n - 1)) || decide (z < -2 ^ (n - 1))) = false then .ok z else .trap .overflow := by
  rw [keepI z]
  have : ((2 ^ (n - 1) : Nat) : Int) = (2 : Int) ^ (n - 1) := by simp
  rw [this]
  congr 1
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact propext (by omega)

theorem act_ite {c d : Prop} [Decidable c] [Decidable d] {z v : Int} {key : Key} (hk : key.val z = .int z) (hc : c ↔ d) (hz : d → z = v) :
    Res.act key m (if c then .ok z else .trap .overflow) = if d then .val (some (.int v)) m else .trap .overflow := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hc.1 h), ← hz (hc.1 h), ← hk]; rfl
  · rw [ite_eq_right h, ite_eq_right (mt hc.2 h)]; rfl

variable (x y : BitVec n)

theorem do_add (h : isW w n = true) : Res.act (.int false w) m (Arith.run (Key.int false w).it .add (U x).toInt (U y).toInt) =
    if x.toNat + y.toNat < 2 ^ n then .val (some (U (x + y))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk false _).keep ((x.toNat : Int) + (y.toNat : Int))) = _
  rw [keepU]
  refine act_ite rfl (by omega) fun h => ?_
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
  rfl

theorem do_sub (h : isW w n = true) : Res.act (.int false w) m (Arith.run (Key.int false w).it .sub (U x).toInt (U y).toInt) =
    if y.toNat ≤ x.toNat then .val (some (U (x - y))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk false _).keep ((x.toNat : Int) - (y.toNat : Int))) = _
  rw [keepU]
  have h1 := x.isLt
  have h2 := y.isLt
  refine act_ite rfl (by omega) fun _ => ?_
  rw [BitVec.toNat_sub]
  rw [show 2 ^ w.bits - y.toNat + x.toNat = x.toNat - y.toNat + 2 ^ w.bits by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem do_mul (h : isW w n = true) : Res.act (.int false w) m (Arith.run (Key.int false w).it .mul (U x).toInt (U y).toInt) =
    if x.toNat * y.toNat < 2 ^ n then .val (some (U (x * y))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk false _).keep ((x.toNat : Int) * (y.toNat : Int))) = _
  rw [keepU, ← Int.natCast_mul]
  refine act_ite rfl (by omega) fun h => ?_
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem do_div (h : isW w n = true) : Res.act (.int false w) m (Arith.run (Key.int false w).it .div (U x).toInt (U y).toInt) =
    if y ≠ 0#n then .val (some (U (x / y))) m else .trap .divByZero := by
  cases eq_of_beq h
  show Res.act _ m (if (y.toNat : Int) = 0 then .trap .divByZero else (IT.mk false _).keep ((x.toNat : Int).tdiv (y.toNat : Int))) = _
  have h0 : (y.toNat : Int) = 0 ↔ y = 0#_ := by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
  by_cases hy : y = 0#_
  · rw [ite_eq_left (h0.2 hy), ite_eq_right (not_not_intro hy)]; rfl
  · rw [ite_eq_right (mt h0.1 hy), ite_eq_left hy, keepU, ← Int.ofNat_tdiv, ← BitVec.toNat_udiv, ite_eq_left ⟨by omega, by have := (x / y).isLt; omega⟩]
    rfl

theorem do_rem (h : isW w n = true) : Res.act (.int false w) m (Arith.run (Key.int false w).it .rem (U x).toInt (U y).toInt) =
    if y ≠ 0#n then .val (some (U (x % y))) m else .trap .divByZero := by
  cases eq_of_beq h
  show Res.act _ m (if (y.toNat : Int) = 0 then .trap .divByZero else if (IT.mk false _).fits ((x.toNat : Int).tdiv (y.toNat : Int)) then
    .ok ((x.toNat : Int).tmod (y.toNat : Int)) else .trap .overflow) = _
  have h0 : (y.toNat : Int) = 0 ↔ y = 0#_ := by rw [← BitVec.toNat_inj]; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega
  by_cases hy : y = 0#_
  · rw [ite_eq_left (h0.2 hy), ite_eq_right (not_not_intro hy)]; rfl
  · have hf : (IT.mk false w.bits).fits ((x.toNat : Int).tdiv (y.toNat : Int)) = true := by
      have := keepU (n := w.bits) ((x.toNat : Int).tdiv (y.toNat : Int))
      rw [← Int.ofNat_tdiv, ← BitVec.toNat_udiv, ite_eq_left ⟨by omega, by have := (x / y).isLt; omega⟩] at this
      rw [← Int.ofNat_tdiv, ← BitVec.toNat_udiv]
      unfold IT.keep at this
      split at this
      · assumption
      · cases this
    rw [ite_eq_right (mt h0.1 hy), ite_eq_left hy, ite_eq_left hf, ← Int.ofNat_tmod, ← BitVec.toNat_umod]
    rfl

theorem amountU (s : Bool) (y : BitVec k) : (IT.mk s n).amount (y.toNat : Int) = if y.toNat < n then some y.toNat else none := by
  unfold IT.amount
  dsimp only
  by_cases h : y.toNat < n
  · rw [ite_eq_left h, ite_eq_left ⟨by omega, by omega⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem bits_pos : 8 ≤ w.bits := by cases w <;> decide

theorem do_adds (h : isW w n = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .add (I x).toInt (I y).toInt) =
    if x.saddOverflow y = false then .val (some (I (x + y))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk true _).keep (x.toInt + y.toInt)) = _
  rw [keep_out]
  exact act_ite rfl .rfl fun h => (BitVec.toInt_add_of_not_saddOverflow (Bool.eq_false_iff.mp h)).symm

theorem do_subs (h : isW w n = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .sub (I x).toInt (I y).toInt) =
    if x.ssubOverflow y = false then .val (some (I (x - y))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk true _).keep (x.toInt - y.toInt)) = _
  rw [keep_out]
  exact act_ite rfl .rfl fun h => (BitVec.toInt_sub_of_not_ssubOverflow (Bool.eq_false_iff.mp h)).symm

theorem do_muls (h : isW w n = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .mul (I x).toInt (I y).toInt) =
    if x.smulOverflow y = false then .val (some (I (x * y))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk true _).keep (x.toInt * y.toInt)) = _
  rw [keep_out]
  exact act_ite rfl .rfl fun h => (BitVec.toInt_mul_of_not_smulOverflow (Bool.eq_false_iff.mp h)).symm

theorem do_negs (h : isW w n = true) (z : Int) : Res.act (.int true w) m (Arith.run (Key.int true w).it .neg (I x).toInt z) =
    if x.negOverflow = false then .val (some (I (-x))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m ((IT.mk true _).keep (-x.toInt)) = _
  have h8 := bits_pos (w := w)
  have h1 := BitVec.le_toInt x
  have h2 := BitVec.toInt_lt (x := x)
  rw [keep_out]
  refine act_ite rfl ?_ fun h => (BitVec.toInt_neg_of_not_negOverflow (Bool.eq_false_iff.mp h)).symm
  unfold BitVec.negOverflow
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

theorem keep_div (hn : ¬(x = BitVec.intMin n ∧ y = -1#n)) : (IT.mk true n).fits (x.toInt.tdiv y.toInt) = true := by
  rw [← BitVec.toInt_sdiv_of_ne_or_ne x y (by simpa only [Decidable.not_and_iff_or_not] using hn)]
  have h1 := BitVec.le_toInt (x.sdiv y)
  have h2 := BitVec.toInt_lt (x := x.sdiv y)
  unfold IT.fits IT.lo IT.hi
  simp only [ite_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem keep_not (h : 8 ≤ n) (hx : x = BitVec.intMin n) (hy : y = -1#n) : (IT.mk true n).fits (x.toInt.tdiv y.toInt) = false := by
  subst hx hy
  have h1 : (-1#n).toInt = -1 := by
    rw [BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes, ite_eq_left (by omega)]
  rw [h1, BitVec.toInt_intMin_of_pos (by omega), Int.tdiv_neg, Int.tdiv_one, Int.neg_neg]
  unfold IT.fits IT.lo IT.hi
  simp only [ite_true, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem toInt_zero_iff : y.toInt = 0 ↔ y = 0#n := ⟨fun h => BitVec.eq_of_toInt_eq (by rw [h, BitVec.toInt_zero]), fun h => by rw [h, BitVec.toInt_zero]⟩

theorem do_divs (h : isW w n = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .div (I x).toInt (I y).toInt) =
    if y ≠ 0#n then (if ¬(x = BitVec.intMin n ∧ y = -1#n) then .val (some (I (x.sdiv y))) m else .trap .overflow) else .trap .divByZero := by
  cases eq_of_beq h
  have h8 := bits_pos (w := w)
  show Res.act _ m (if y.toInt = 0 then .trap .divByZero else (IT.mk true _).keep (x.toInt.tdiv y.toInt)) = _
  by_cases hy : y = 0#_
  · rw [ite_eq_left ((toInt_zero_iff y).2 hy), ite_eq_right (not_not_intro hy)]; rfl
  · rw [ite_eq_right (mt (toInt_zero_iff y).1 hy), ite_eq_left hy]
    unfold IT.keep
    by_cases hn : x = BitVec.intMin w.bits ∧ y = -1#w.bits
    · rw [ite_eq_right (not_not_intro hn), keep_not x y h8 hn.1 hn.2]; rfl
    · rw [ite_eq_left hn, keep_div x y hn, ← BitVec.toInt_sdiv_of_ne_or_ne x y (by simpa only [Decidable.not_and_iff_or_not] using hn)]; rfl

theorem do_rems (h : isW w n = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .rem (I x).toInt (I y).toInt) =
    if y ≠ 0#n then (if ¬(x = BitVec.intMin n ∧ y = -1#n) then .val (some (I (x.srem y))) m else .trap .overflow) else .trap .divByZero := by
  cases eq_of_beq h
  have h8 := bits_pos (w := w)
  show Res.act _ m (if y.toInt = 0 then .trap .divByZero else if (IT.mk true _).fits (x.toInt.tdiv y.toInt) then .ok (x.toInt.tmod y.toInt) else .trap .overflow) = _
  by_cases hy : y = 0#_
  · rw [ite_eq_left ((toInt_zero_iff y).2 hy), ite_eq_right (not_not_intro hy)]; rfl
  · rw [ite_eq_right (mt (toInt_zero_iff y).1 hy), ite_eq_left hy]
    by_cases hn : x = BitVec.intMin w.bits ∧ y = -1#w.bits
    · rw [ite_eq_right (not_not_intro hn), keep_not x y h8 hn.1 hn.2]; rfl
    · rw [ite_eq_left hn, keep_div x y hn, ← BitVec.toInt_srem]; rfl

theorem amountI (s : Bool) (hn : n ≤ 2 ^ (k - 1)) (y : BitVec k) : (IT.mk s n).amount y.toInt = if y.toNat < n then some y.toNat else none := by
  unfold IT.amount
  dsimp only
  have h1 := y.isLt
  have h2 : 2 ^ k ≤ 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 := BitVec.toInt_eq_toNat_cond y
  by_cases h : y.toNat < n
  · have h4 : y.toInt = (y.toNat : Int) := by
      rw [h3]
      split
      · rfl
      · rename_i h5
        have : 2 ^ k = 2 * 2 ^ (k - 1) ∨ k = 0 := by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact .inr h
          · exact .inl (by rw [← Nat.pow_succ']; congr 1; omega)
        rcases this with h6 | rfl
        · omega
        · simp only [Nat.pow_zero] at *; omega
    rw [ite_eq_left h, h4, ite_eq_left ⟨by omega, by omega⟩]; rfl
  · rw [ite_eq_right h, ite_eq_right]
    rw [h3]
    split <;> omega

def isAmount (n k : Nat) : Bool := Nat.ble n (2 ^ (k - 1))

simproc_decl isAmountOf (isAmount _ _) := closedValue

theorem do_shls (h : isW w n = true) (y : BitVec k) (hk : isAmount n k = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .shl (I x).toInt (I y).toInt) =
    if y.toNat < n then .val (some (I (x <<< y.toNat))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m (match (IT.mk true _).amount y.toInt with
    | some k => .ok ((IT.mk true _).wrap (x.toInt * 2 ^ k)) | none => .trap .overflow) = _
  rw [amountI _ (Nat.le_of_ble_eq_true hk)]
  by_cases hy : y.toNat < w.bits
  · rw [ite_eq_left hy, ite_eq_left hy]
    show Act.val (some (Val.int ((IT.mk true _).wrap (x.toInt * 2 ^ y.toNat)))) m = _
    have e : BitVec.ofInt w.bits (x.toInt * 2 ^ y.toNat) = x <<< y.toNat := by
      rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.shiftLeft_eq_mul_twoPow]
      congr 1
      rw [show ((2 : Int) ^ y.toNat) = ((2 ^ y.toNat : Nat) : Int) by simp, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_twoPow]
    rw [wrapI _ (by have := bits_pos (w := w); omega), e]; rfl
  · rw [ite_eq_right hy, ite_eq_right hy]; rfl

theorem do_shrs (h : isW w n = true) (y : BitVec k) (hk : isAmount n k = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .shr (I x).toInt (I y).toInt) =
    if y.toNat < n then .val (some (I (x.sshiftRight y.toNat))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m (match (IT.mk true _).amount y.toInt with
    | some k => .ok (x.toInt / 2 ^ k) | none => .trap .overflow) = _
  rw [amountI _ (Nat.le_of_ble_eq_true hk)]
  by_cases hy : y.toNat < w.bits
  · rw [ite_eq_left hy, ite_eq_left hy]
    show Act.val (some (Val.int _)) m = _
    rw [int_sar]; rfl
  · rw [ite_eq_right hy, ite_eq_right hy]; rfl

theorem do_shl (h : isW w n = true) (y : BitVec k) : Res.act (.int false w) m (Arith.run (Key.int false w).it .shl (U x).toInt (U y).toInt) =
    if y.toNat < n then .val (some (U (x <<< y.toNat))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m (match (IT.mk false _).amount (y.toNat : Int) with
    | some k => .ok ((IT.mk false _).wrap ((x.toNat : Int) * 2 ^ k)) | none => .trap .overflow) = _
  rw [amountU]
  by_cases hy : y.toNat < w.bits
  · rw [ite_eq_left hy, ite_eq_left hy]
    show Act.val (some (Val.int _)) m = _
    rw [int_shl]; rfl
  · rw [ite_eq_right hy, ite_eq_right hy]; rfl

theorem do_shr (h : isW w n = true) (y : BitVec k) : Res.act (.int false w) m (Arith.run (Key.int false w).it .shr (U x).toInt (U y).toInt) =
    if y.toNat < n then .val (some (U (x >>> y.toNat))) m else .trap .overflow := by
  cases eq_of_beq h
  show Res.act _ m (match (IT.mk false _).amount (y.toNat : Int) with
    | some k => .ok ((x.toNat : Int) / 2 ^ k) | none => .trap .overflow) = _
  rw [amountU]
  by_cases hy : y.toNat < w.bits
  · rw [ite_eq_left hy, ite_eq_left hy]
    show Act.val (some (Val.int _)) m = _
    rw [int_shr]; rfl
  · rw [ite_eq_right hy, ite_eq_right hy]; rfl

end

section
variable {m : Mem} {w : Ir.IntW}

theorem do_divs32 (x y : BitVec 32) (h : isW w 32 = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .div (I x).toInt (I y).toInt) =
    if y ≠ 0#32 then (if ¬(x = 2147483648#32 ∧ y = 4294967295#32) then .val (some (I (x.sdiv y))) m else .trap .overflow) else .trap .divByZero := do_divs x y h

theorem do_rems32 (x y : BitVec 32) (h : isW w 32 = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .rem (I x).toInt (I y).toInt) =
    if y ≠ 0#32 then (if ¬(x = 2147483648#32 ∧ y = 4294967295#32) then .val (some (I (x.srem y))) m else .trap .overflow) else .trap .divByZero := do_rems x y h

theorem do_divs64 (x y : BitVec 64) (h : isW w 64 = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .div (I x).toInt (I y).toInt) =
    if y ≠ 0#64 then (if ¬(x = 9223372036854775808#64 ∧ y = 18446744073709551615#64) then .val (some (I (x.sdiv y))) m else .trap .overflow) else .trap .divByZero := do_divs x y h

theorem do_rems64 (x y : BitVec 64) (h : isW w 64 = true) : Res.act (.int true w) m (Arith.run (Key.int true w).it .rem (I x).toInt (I y).toInt) =
    if y ≠ 0#64 then (if ¬(x = 9223372036854775808#64 ∧ y = 18446744073709551615#64) then .val (some (I (x.srem y))) m else .trap .overflow) else .trap .divByZero := do_rems x y h

end

section
open Ir.Code (wpAct)
variable {call : Ir.FnId → List Val → Mem → Ir.Code.Post → Prop} {K : Names → Mem → Prop} {e : Names} {m n : Mem} {r : Option Ir.Vid} {v : Option Val} {t : Ir.TrapKind}

theorem act_when {c : Prop} [Decidable c] {a : Act} : wpAct call m K e r (if c then a else .trap t) = (c ∧ wpAct call m K e r a) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact propext ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
  · rw [ite_eq_right h]; exact propext ⟨fun k => k.elim, fun k => absurd k.1 h⟩

theorem act_if {c : Prop} [Decidable c] : wpAct call m K e r (if c then .val v n else .trap t) = (c ∧ K (e.set r v) n) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact propext ⟨fun k => ⟨h, k⟩, fun k => k.2⟩
  · rw [ite_eq_right h]; exact propext ⟨fun k => k.elim, fun k => absurd k.1 h⟩

end

theorem act_select {F : Ir.Fixed} {B : Ir.Tables} {m : Mem} {fill : Ir.Raw} {ty : Option Ty} {tys : List (Option Ty)} {c : Bool} {a b : Val}
    (h : Ir.Code.exactOp B .select ty tys = true) : Ir.act F B m fill .select ty tys [.bool c, a, b] = .val (some (if c then a else b)) m :=
  ite_eq_right (Ir.Code.not_param h)

theorem ite_U {n : Nat} {c : Prop} [Decidable c] (x y : BitVec n) : (if c then U x else U y) = U (if c then x else y) := by split <;> rfl
theorem ite_I {n : Nat} {c : Prop} [Decidable c] (x y : BitVec n) : (if c then I x else I y) = I (if c then x else y) := by split <;> rfl
theorem ite_B {c : Prop} [Decidable c] (x y : Bool) : (if c then Val.bool x else .bool y) = .bool (if c then x else y) := by split <;> rfl

theorem U_inj {n : Nat} {x y : BitVec n} : U x = U y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have : (x.toNat : Int) = y.toNat := by injection h
  exact BitVec.eq_of_toNat_eq (by omega)

theorem I_inj {n : Nat} {x y : BitVec n} : I x = I y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  exact BitVec.eq_of_toInt_eq (by injection h)

theorem U_same_width {n : Nat} (x : BitVec n) : U (x.setWidth n) = U x := by rw [BitVec.setWidth_eq]

end A64Stave
