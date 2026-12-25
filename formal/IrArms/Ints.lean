import IrKit
set_option autoImplicit false

namespace Ir.Arms

variable {s : Bool} {w : IntW} {z a b : Int}

theorem rep_val (t : IT) (z : Int) : (t.rep z : Int) = z % (2 ^ t.bits : Nat) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := Nat.two_pow_pos t.bits; omega))

theorem rep_lt (t : IT) (z : Int) : t.rep z < 2 ^ t.bits := by
  have h := rep_val t z
  have := Int.emod_lt_of_pos z (b := (2 ^ t.bits : Nat)) (by have := Nat.two_pow_pos t.bits; omega)
  omega

theorem rep_congr {t : IT} (h : a % (2 ^ t.bits : Nat) = b % (2 ^ t.bits : Nat)) : t.rep a = t.rep b := by
  unfold IT.rep; rw [h]

theorem wrap_congr {t : IT} (h : a % (2 ^ t.bits : Nat) = b % (2 ^ t.bits : Nat)) : t.wrap a = t.wrap b := by
  unfold IT.wrap; rw [rep_congr h]

theorem wrap_same (h : (IT.mk s w.bits).fits z = true) : (IT.mk s w.bits).wrap z = z := by
  unfold IT.fits IT.lo IT.hi at h
  unfold IT.wrap IT.rep
  cases s <;> cases w <;> simp [IntW.bits] at h ⊢ <;> first | omega | (split <;> omega)

theorem wrap_fits (s : Bool) (w : IntW) (z : Int) : (IT.mk s w.bits).fits ((IT.mk s w.bits).wrap z) = true := by
  unfold IT.fits IT.lo IT.hi IT.wrap IT.rep
  cases s <;> cases w <;> simp [IntW.bits] <;> first | omega | (split <;> omega)

theorem wrap_rep (h : (IT.mk s w.bits).fits z = true) : (IT.mk s w.bits).wrap ((IT.mk s w.bits).rep z) = z := by
  refine (wrap_congr ?_).trans (wrap_same h)
  rw [rep_val]; exact Int.emod_emod_of_dvd _ (Int.dvd_refl _)

theorem clamp_same (h : (IT.mk s w.bits).fits z = true) : (IT.mk s w.bits).clamp z = z := by
  unfold IT.fits at h
  unfold IT.clamp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem fits_zero (s : Bool) (w : IntW) : (IT.mk s w.bits).fits 0 = true := by cases s <;> cases w <;> rfl
theorem fits_one (s : Bool) (w : IntW) : (IT.mk s w.bits).fits 1 = true := by cases s <;> cases w <;> rfl

def eval (t : IT) (op : Op) (a b : Int) : Option Int :=
  match op with
  | .arith o => match o.run t a b with | .ok z => some z | .trap _ => none
  | .total .eq | .total .ne | .total .mulWide | .total .checkedAdd | .total .checkedSub | .total .checkedMul => none
  | .total o => some (o.int t a b)
  | _ => none

theorem run_eval {T : Types} {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} {r : Int}
    (h : eval (T.key (ty.getD 0)).it op (vs.getD 0 (.int 0)).toInt (vs.getD 1 (.int 0)).toInt = some r) :
    runScalar T op ty tys vs = .val (some ((T.key (ty.getD 0)).val r)) := by
  cases op with
  | arith o =>
    simp only [eval, runScalar] at h ⊢
    generalize o.run _ _ _ = q at h ⊢
    cases q <;> cases h; rfl
  | total o => cases o <;> first | (cases h; done) | (simp only [eval, Option.some.injEq] at h; subst h; rfl)
  | _ => cases h

def right : Op → Option Int
  | .arith .add | .arith .sub | .arith .shl | .arith .shr | .total .addWrap | .total .subWrap | .total .addSat | .total .subSat
  | .total .shlWrap | .total .shrWrap | .total .rotl | .total .rotr | .total .or | .total .xor => some 0
  | .arith .mul | .arith .div | .total .mulWrap | .total .mulSat => some 1
  | _ => none

def left : Op → Option Int
  | .arith .add | .total .addWrap | .total .addSat | .total .or | .total .xor => some 0
  | .arith .mul | .total .mulWrap | .total .mulSat => some 1
  | _ => none

def nil : Op → Bool
  | .arith .mul | .total .mulWrap | .total .mulSat | .total .and => true
  | _ => false

theorem keep_same (h : (IT.mk s w.bits).fits z = true) : (IT.mk s w.bits).keep z = .ok z := by
  unfold IT.keep; rw [h]; rfl

theorem amount_zero (s : Bool) (w : IntW) : (IT.mk s w.bits).amount 0 = some 0 := by cases w <;> rfl
theorem masked_zero (s : Bool) (w : IntW) : (IT.mk s w.bits).masked 0 = 0 := by cases w <;> rfl
theorem rep_zero (t : IT) : t.rep 0 = 0 := by simp [IT.rep]

theorem bits_back : ∀ (n x : Nat), ofBits (bitsOf n x) = x % 2 ^ n
  | 0, x => by simp [ofBits, bitsOf, Nat.mod_one]
  | n + 1, x => by
    have e : bitsOf (n + 1) x = x.testBit 0 :: bitsOf n (x / 2) := by
      simp only [bitsOf, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left fun i _ => Nat.testBit_succ x i
    have h := bits_back n (x / 2)
    unfold ofBits at h ⊢
    rw [e, List.foldr_cons, h, Nat.testBit_zero, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one x with k | k <;> simp [k]

theorem map_same {f : List Bool → List Bool} (hf : ∀ l, l.length = w.bits → f l = l) (hz : (IT.mk s w.bits).fits z = true) :
    (IT.mk s w.bits).map f z = z := by
  unfold IT.map
  rw [hf _ (by simp [bitsOf]), bits_back, Nat.mod_eq_of_lt (rep_lt _ z), wrap_rep hz]

theorem rotl_zero (hz : (IT.mk s w.bits).fits z = true) :
    (IT.mk s w.bits).map (fun l => l.drop (w.bits - 0) ++ l.take (w.bits - 0)) z = z :=
  map_same (fun l h => by simp [← h]) hz

theorem rotr_zero (hz : (IT.mk s w.bits).fits z = true) :
    (IT.mk s w.bits).map (fun l => l.drop 0 ++ l.take 0) z = z := map_same (fun l _ => by simp) hz

theorem right_spec {op : Op} {e : Int} (h : right op = some e) (hz : (IT.mk s w.bits).fits z = true) :
    eval ⟨s, w.bits⟩ op z e = some z := by
  unfold right at h
  split at h <;> cases h
  all_goals simp only [eval, Arith.run, Total.int, amount_zero, masked_zero, rep_zero, Int.add_zero, Int.sub_zero, Int.mul_one,
    Int.pow_zero, Int.ediv_one, Int.tdiv_one, keep_same hz, wrap_same hz, clamp_same hz, ite_false, Int.one_ne_zero,
    show ∀ n, Nat.lor n 0 = n from Nat.or_zero, show ∀ n, Nat.xor n 0 = n from Nat.xor_zero, wrap_rep hz, rotl_zero hz, rotr_zero hz]

theorem left_spec {op : Op} {e : Int} (h : left op = some e) (hz : (IT.mk s w.bits).fits z = true) :
    eval ⟨s, w.bits⟩ op e z = some z := by
  unfold left at h
  split at h <;> cases h
  all_goals simp only [eval, Arith.run, Total.int, rep_zero, Int.zero_add, Int.one_mul, keep_same hz, wrap_same hz, clamp_same hz,
    show ∀ n, Nat.lor 0 n = n from Nat.zero_or, show ∀ n, Nat.xor 0 n = n from Nat.zero_xor, wrap_rep hz]

theorem nil_right {op : Op} (h : nil op = true) (z : Int) : eval ⟨s, w.bits⟩ op z 0 = some 0 := by
  have h0 := fits_zero s w
  unfold nil at h
  split at h <;> first | (cases h; done) | skip
  all_goals simp only [eval, Arith.run, Total.int, rep_zero, Int.mul_zero, keep_same h0, wrap_same h0, clamp_same h0,
    show ∀ n, Nat.land n 0 = 0 from Nat.and_zero, Int.natCast_zero]

theorem nil_left {op : Op} (h : nil op = true) (z : Int) : eval ⟨s, w.bits⟩ op 0 z = some 0 := by
  have h0 := fits_zero s w
  unfold nil at h
  split at h <;> first | (cases h; done) | skip
  all_goals simp only [eval, Arith.run, Total.int, rep_zero, Int.zero_mul, keep_same h0, wrap_same h0, clamp_same h0,
    show ∀ n, Nat.land 0 n = 0 from Nat.zero_and, Int.natCast_zero]

theorem ones_spec {k : Int} (hk : (IT.mk s w.bits).rep k = 2 ^ w.bits - 1) (hz : (IT.mk s w.bits).fits z = true) :
    eval ⟨s, w.bits⟩ (.total .and) z k = some z ∧ eval ⟨s, w.bits⟩ (.total .and) k z = some z := by
  have h1 := Nat.mod_eq_of_lt (rep_lt ⟨s, w.bits⟩ z)
  constructor
  · simp only [eval, Total.int, hk]
    rw [show ∀ m n, Nat.land m n = m &&& n from fun _ _ => rfl, Nat.and_two_pow_sub_one_eq_mod, h1, wrap_rep hz]
  · simp only [eval, Total.int, hk]
    rw [show ∀ m n, Nat.land m n = m &&& n from fun _ _ => rfl, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, h1, wrap_rep hz]

theorem or_ones {x n : Nat} (h : x < 2 ^ n) : x ||| (2 ^ n - 1) = 2 ^ n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases k : i < n
  · simp [k]
  · simp [k, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt k)))]

theorem full_spec {k : Int} (hk : (IT.mk s w.bits).rep k = 2 ^ w.bits - 1) (fk : (IT.mk s w.bits).fits k = true) (z : Int) :
    eval ⟨s, w.bits⟩ (.total .or) z k = some k ∧ eval ⟨s, w.bits⟩ (.total .or) k z = some k := by
  have h := or_ones (rep_lt ⟨s, w.bits⟩ z)
  constructor
  · simp only [eval, Total.int]
    rw [show ∀ m n, Nat.lor m n = m ||| n from fun _ _ => rfl, hk, h, ← hk, wrap_rep fk]
  · simp only [eval, Total.int]
    rw [show ∀ m n, Nat.lor m n = m ||| n from fun _ _ => rfl, Nat.or_comm, hk, h, ← hk, wrap_rep fk]

end Ir.Arms
