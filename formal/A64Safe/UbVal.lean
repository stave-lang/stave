import A64Run.OutStep

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

inductive Root where
  | num
  | sp
  | dat (k : Nat)
  deriving DecidableEq, Repr, Inhabited

structure AV where
  root : Root
  lo : Int
  hi : Int
  m : Nat
  r : Int
  deriving DecidableEq, Repr, Inhabited

abbrev Roots := Root → Int

def AV.Has (R : Roots) (a : AV) (v : BitVec 64) : Prop :=
  ∃ o : Int, a.lo ≤ o ∧ o ≤ a.hi ∧ (a.m : Int) ∣ o - a.r ∧ (2 ^ 64 : Int) ∣ R a.root + o - v.toNat

abbrev Als := List (Nat × Nat × Nat)

def alOf (al : Als) : Root → Nat × Int
  | .num => (0, 0)
  | .sp => (16, 0)
  | .dat k => match al.find? (·.1 == k) with
    | some (_, m, r) => (m, r)
    | none => (1, 0)

structure ROk (al : Als) (R : Roots) : Prop where
  num : R .num = 0
  al : ∀ t, ((alOf al t).1 : Int) ∣ R t - (alOf al t).2

def P64 : Nat := 18446744073709551616

def full (m : Nat) (r : Int) : AV := ⟨.num, 0, 18446744073709551615, m, r⟩

def top : AV := full 1 0

def lit (n : Int) : AV := ⟨.num, n, n, 0, n⟩

theorem has_full {R : Roots} (hR : R .num = 0) {m : Nat} {r : Int} {v : BitVec 64} (h : (m : Int) ∣ v.toNat - r) : (full m r).Has R v := by
  refine ⟨v.toNat, ?_, ?_, h, ?_⟩
  · show (0 : Int) ≤ _
    omega
  · show _ ≤ (18446744073709551615 : Int)
    have := v.isLt
    omega
  · show _ ∣ R .num + _ - _
    rw [hR]
    exact ⟨0, by omega⟩

theorem has_top {R : Roots} (hR : R .num = 0) (v : BitVec 64) : top.Has R v :=
  has_full hR ⟨v.toNat - 0, by omega⟩

theorem has_lit {R : Roots} (hR : R .num = 0) (n : Int) (v : BitVec 64) (h : (2 ^ 64 : Int) ∣ n - v.toNat) : (lit n).Has R v := by
  refine ⟨n, Int.le_refl _, Int.le_refl _, ?_, ?_⟩
  · show ((0 : Nat) : Int) ∣ n - n
    exact ⟨0, by omega⟩
  · show _ ∣ R .num + n - _
    rw [hR]
    simpa using h

theorem has_nat {R : Roots} (hR : R .num = 0) (v : BitVec 64) : (lit v.toNat).Has R v :=
  has_lit hR _ _ ⟨0, by omega⟩

def AV.toNum (al : Als) (a : AV) : AV :=
  if a.root = .num then a
  else
    let (m, r) := alOf al a.root
    full (Nat.gcd (Nat.gcd a.m m) P64) (a.r + r)

theorem dvdN {a b : Nat} {x : Int} (h : a ∣ b) (hx : (b : Int) ∣ x) : (a : Int) ∣ x :=
  Int.dvd_trans (Int.ofNat_dvd.mpr h) hx

theorem toNum_root (al : Als) (a : AV) : (a.toNum al).root = .num := by
  unfold AV.toNum
  split
  · assumption
  · rfl

theorem toNum_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {v : BitVec 64} (h : a.Has R v) : (a.toNum al).Has R v := by
  unfold AV.toNum
  split
  · exact h
  · obtain ⟨o, _, _, hm, hv⟩ := h
    apply has_full hR.num
    have h1 : ((Nat.gcd (Nat.gcd a.m (alOf al a.root).1) P64 : Nat) : Int) ∣ o - a.r :=
      dvdN (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) hm
    have h2 : ((Nat.gcd (Nat.gcd a.m (alOf al a.root).1) P64 : Nat) : Int) ∣ R a.root - (alOf al a.root).2 :=
      dvdN (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (hR.al a.root)
    have h3 : ((Nat.gcd (Nat.gcd a.m (alOf al a.root).1) P64 : Nat) : Int) ∣ R a.root + o - v.toNat :=
      dvdN (Nat.gcd_dvd_right _ _) (by exact hv)
    have h4 := Int.dvd_sub (Int.dvd_add h1 h2) h3
    have e : o - a.r + (R a.root - (alOf al a.root).2) - (R a.root + o - ↑v.toNat) = ↑v.toNat - (a.r + (alOf al a.root).2) := by omega
    rw [e] at h4
    exact h4

def AV.add (al : Als) (a b : AV) : AV :=
  if b.root = .num then ⟨a.root, a.lo + b.lo, a.hi + b.hi, Nat.gcd a.m b.m, a.r + b.r⟩
  else if a.root = .num then ⟨b.root, a.lo + b.lo, a.hi + b.hi, Nat.gcd a.m b.m, a.r + b.r⟩
  else
    let a := a.toNum al
    let b := b.toNum al
    ⟨.num, a.lo + b.lo, a.hi + b.hi, Nat.gcd a.m b.m, a.r + b.r⟩

theorem add_core {R : Roots} {a b : AV} {t : Root} {x y v : BitVec 64} (ha : a.Has R x) (hb : b.Has R y)
    (ht : R a.root + R b.root = R t) (hv : (2 ^ 64 : Int) ∣ (x.toNat : Int) + y.toNat - v.toNat) :
    AV.Has R ⟨t, a.lo + b.lo, a.hi + b.hi, Nat.gcd a.m b.m, a.r + b.r⟩ v := by
  obtain ⟨o, l1, u1, m1, v1⟩ := ha
  obtain ⟨p, l2, u2, m2, v2⟩ := hb
  refine ⟨o + p, by simp only []; omega, by simp only []; omega, ?_, ?_⟩
  · have h1 := dvdN (Nat.gcd_dvd_left a.m b.m) m1
    have h2 := dvdN (Nat.gcd_dvd_right a.m b.m) m2
    have h3 := Int.dvd_add h1 h2
    have e : o - a.r + (p - b.r) = o + p - (a.r + b.r) := by omega
    rw [e] at h3
    exact h3
  · show _ ∣ R t + (o + p) - _
    rw [← ht]
    omega

theorem add_sum {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {x y v : BitVec 64} (ha : a.Has R x) (hb : b.Has R y)
    (hv : (2 ^ 64 : Int) ∣ (x.toNat : Int) + y.toNat - v.toNat) : (a.add al b).Has R v := by
  unfold AV.add
  split
  · next h => exact add_core ha hb (by rw [h, hR.num]; omega) hv
  · split
    · next h => exact add_core ha hb (by rw [h, hR.num]; omega) hv
    · exact add_core (toNum_ok hR ha) (toNum_ok hR hb) (by rw [toNum_root, toNum_root, hR.num]; rfl) hv

theorem add_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {x y : BitVec 64} (ha : a.Has R x) (hb : b.Has R y) :
    (a.add al b).Has R (x + y) := by
  refine add_sum hR ha hb ?_
  rw [BitVec.toNat_add]
  have := x.isLt
  have := y.isLt
  omega

def AV.neg (a : AV) : AV := ⟨.num, -a.hi, -a.lo, a.m, -a.r⟩

theorem neg_ok {R : Roots} (hR : R .num = 0) {a : AV} (ht : a.root = .num) {x : BitVec 64} (ha : a.Has R x) : a.neg.Has R (0#64 - x) := by
  obtain ⟨o, l, u, m, v⟩ := ha
  rw [ht, hR] at v
  refine ⟨-o, by simp only [AV.neg]; omega, by simp only [AV.neg]; omega, ?_, ?_⟩
  · have h := Int.dvd_neg.mpr m
    have e : -(o - a.r) = -o - -a.r := by omega
    rw [e] at h
    exact h
  · show _ ∣ R .num + -o - _
    rw [hR, BitVec.toNat_sub]
    have := x.isLt
    have : (0#64).toNat = 0 := rfl
    omega

def AV.sub (al : Als) (a b : AV) : AV :=
  if a.root = b.root then ⟨.num, a.lo - b.hi, a.hi - b.lo, Nat.gcd a.m b.m, a.r - b.r⟩
  else a.add al (b.toNum al).neg

theorem sub_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {x y : BitVec 64} (ha : a.Has R x) (hb : b.Has R y) :
    (a.sub al b).Has R (x - y) := by
  unfold AV.sub
  split
  · next h =>
    obtain ⟨o, l1, u1, m1, v1⟩ := ha
    obtain ⟨p, l2, u2, m2, v2⟩ := hb
    refine ⟨o - p, by simp only []; omega, by simp only []; omega, ?_, ?_⟩
    · have h1 := dvdN (Nat.gcd_dvd_left a.m b.m) m1
      have h2 := dvdN (Nat.gcd_dvd_right a.m b.m) m2
      have h3 := Int.dvd_sub h1 h2
      have e : o - a.r - (p - b.r) = o - p - (a.r - b.r) := by omega
      rw [e] at h3
      exact h3
    · show _ ∣ R .num + (o - p) - _
      rw [hR.num, BitVec.toNat_sub]
      rw [← h] at v2
      have := x.isLt
      have := y.isLt
      omega
  · have h := add_ok hR ha (neg_ok hR.num (toNum_root al b) (toNum_ok hR hb))
    have e : x + (0#64 - y) = x - y := by
      rw [BitVec.zero_sub, BitVec.sub_eq_add_neg]
    rw [e] at h
    exact h

def AV.dvdBy (a : AV) : Nat := Nat.gcd (Nat.gcd a.m a.r.natAbs) P64

theorem num_mod {R : Roots} (hR : R .num = 0) {a : AV} (ht : a.root = .num) {x : BitVec 64} (ha : a.Has R x) :
    ((Nat.gcd a.m P64 : Nat) : Int) ∣ x.toNat - a.r := by
  obtain ⟨o, l, u, m, v⟩ := ha
  rw [ht, hR] at v
  have h1 := dvdN (Nat.gcd_dvd_left a.m P64) m
  have h2 : ((Nat.gcd a.m P64 : Nat) : Int) ∣ 0 + o - x.toNat := dvdN (Nat.gcd_dvd_right a.m P64) (by exact v)
  have h3 := Int.dvd_sub h1 h2
  have e : o - a.r - (0 + o - ↑x.toNat) = ↑x.toNat - a.r := by omega
  rw [e] at h3
  exact h3

theorem dvdBy_ok {R : Roots} (hR : R .num = 0) {a : AV} (ht : a.root = .num) {x : BitVec 64} (ha : a.Has R x) :
    a.dvdBy ∣ x.toNat := by
  have h := num_mod hR ht ha
  have h1 : ((a.dvdBy : Nat) : Int) ∣ x.toNat - a.r :=
    dvdN (Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.gcd_dvd_left _ _)) h
  have h2 : ((a.dvdBy : Nat) : Int) ∣ a.r :=
    Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)))
  have h3 := Int.dvd_add h1 h2
  have e : (x.toNat : Int) - a.r + a.r = x.toNat := by omega
  rw [e] at h3
  exact Int.ofNat_dvd.mp h3

def AV.shl (al : Als) (a : AV) (n : Nat) : AV :=
  let a := a.toNum al
  ⟨.num, a.lo * (2 ^ n : Nat), a.hi * (2 ^ n : Nat), a.m * 2 ^ n, a.r * (2 ^ n : Nat)⟩

theorem shl_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {x : BitVec 64} (ha : a.Has R x) (n : Nat) : (a.shl al n).Has R (x <<< n) := by
  have h := toNum_ok hR ha
  have hr := toNum_root al a
  unfold AV.shl
  simp only []
  generalize a.toNum al = b at h hr ⊢
  obtain ⟨o, l, u, m, v⟩ := h
  rw [hr, hR.num] at v
  refine ⟨o * (2 ^ n : Nat), ?_, ?_, ?_, ?_⟩
  · exact Int.mul_le_mul_of_nonneg_right l (Int.natCast_nonneg _)
  · exact Int.mul_le_mul_of_nonneg_right u (Int.natCast_nonneg _)
  · have h := Int.mul_dvd_mul_right ((2 ^ n : Nat) : Int) m
    rw [Int.sub_mul] at h
    simpa using h
  · show _ ∣ R .num + _ - _
    rw [hR.num, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 := Int.mul_dvd_mul_right ((2 ^ n : Nat) : Int) v
    have h2 : (2 ^ 64 : Int) ∣ (0 + o - ↑x.toNat) * ((2 ^ n : Nat) : Int) := Int.dvd_trans ⟨((2 ^ n : Nat) : Int), rfl⟩ h1
    have h3 : (2 ^ 64 : Int) ∣ ((x.toNat * 2 ^ n : Nat) : Int) - ((x.toNat * 2 ^ n % 2 ^ 64 : Nat) : Int) := by omega
    have h4 := Int.dvd_add h2 h3
    have e : (0 + o - ↑x.toNat) * ((2 ^ n : Nat) : Int) + (((x.toNat * 2 ^ n : Nat) : Int) - ((x.toNat * 2 ^ n % 2 ^ 64 : Nat) : Int))
        = 0 + o * ((2 ^ n : Nat) : Int) - ((x.toNat * 2 ^ n % 2 ^ 64 : Nat) : Int) := by
      rw [Int.sub_mul, Int.add_mul, Int.natCast_mul]
      omega
    rw [e] at h4
    exact h4

def small (a : AV) : Bool := decide (a.root = .num) && decide (0 ≤ a.lo) && decide (a.hi < 18446744073709551616)

theorem small_ok {R : Roots} (hR : R .num = 0) {a : AV} (hs : small a = true) {x : BitVec 64} (ha : a.Has R x) :
    a.lo ≤ x.toNat ∧ (x.toNat : Int) ≤ a.hi ∧ (a.m : Int) ∣ x.toNat - a.r := by
  unfold small at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨o, l, u, m, v⟩ := ha
  rw [hs.1.1, hR] at v
  have := x.isLt
  have e : o = x.toNat := by omega
  subst e
  exact ⟨l, u, m⟩

def signed (a : AV) : Bool := decide (a.root = .num) && decide (-9223372036854775808 ≤ a.lo) && decide (a.hi < 9223372036854775808)

theorem signed_ok {R : Roots} (hR : R .num = 0) {a : AV} (hs : signed a = true) {x : BitVec 64} (ha : a.Has R x) :
    a.lo ≤ x.toInt ∧ x.toInt ≤ a.hi ∧ (a.m : Int) ∣ x.toInt - a.r := by
  unfold signed at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨o, l, u, m, v⟩ := ha
  rw [hs.1.1, hR] at v
  have := x.isLt
  have e : o = x.toInt := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  subst e
  exact ⟨l, u, m⟩

def AV.zext (al : Als) (a : AV) (n : Nat) : AV :=
  if small a && decide (a.hi < (2 ^ n : Nat)) then a
  else if decide (n ≤ 64 ∧ (alOf al a.root).1 % 2 ^ n = 0 ∧ (alOf al a.root).2 = 0 ∧ a.hi - a.lo / (2 ^ n : Nat) * (2 ^ n : Nat) < (2 ^ n : Nat)) then
    ⟨.num, a.lo - a.lo / (2 ^ n : Nat) * (2 ^ n : Nat), a.hi - a.lo / (2 ^ n : Nat) * (2 ^ n : Nat), a.m, a.r - a.lo / (2 ^ n : Nat) * (2 ^ n : Nat)⟩
  else
    let a := a.toNum al
    ⟨.num, 0, ((2 ^ n - 1 : Nat) : Int), Nat.gcd a.m (Nat.gcd P64 (2 ^ n)), a.r⟩

theorem zext_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {x : BitVec 64} (ha : a.Has R x) (n : Nat) {v : BitVec 64}
    (hv : v.toNat = x.toNat % 2 ^ n) : (a.zext al n).Has R v := by
  unfold AV.zext
  split
  · next h =>
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have hx := small_ok hR.num h.1 ha
    have e : v = x := by
      apply BitVec.eq_of_toNat_eq
      rw [hv, Nat.mod_eq_of_lt]
      omega
    rw [e]
    exact ha
  split
  · next h =>
    obtain ⟨h1, h2, h3, h5⟩ := of_decide_eq_true h
    obtain ⟨o, l, u, hm, hv'⟩ := ha
    have d1 := hR.al a.root
    rw [h3, Int.sub_zero] at d1
    have d2 : ((2 ^ n : Nat) : Int) ∣ R a.root := dvdN (Nat.dvd_of_mod_eq_zero h2) d1
    have d3 : ((2 ^ n : Nat) : Int) ∣ R a.root + o - x.toNat := by
      refine Int.dvd_trans ?_ hv'
      have := Nat.pow_dvd_pow 2 h1
      have := Int.ofNat_dvd.mpr this
      simpa using this
    have d4 := Int.dvd_sub d3 d2
    have e4 : R a.root + o - x.toNat - R a.root = o - x.toNat := by omega
    rw [e4] at d4
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have e5 : (v.toNat : Int) = o - a.lo / (2 ^ n : Nat) * (2 ^ n : Nat) := by
      rw [hv]
      generalize 2 ^ n = P at *
      obtain ⟨q, hq⟩ := d4
      have e8 := Int.emod_add_mul_ediv a.lo (P : Int)
      have e9 := Int.emod_nonneg a.lo (show (P : Int) ≠ 0 by omega)
      rw [Int.mul_comm] at e8
      have e7 : ((x.toNat % P : Nat) : Int) = (o - a.lo / (P : Int) * P) % (P : Int) := by
        rw [Int.natCast_emod, show (x.toNat : Int) = o - P * q by omega, Int.sub_mul_emod_self_left, Int.sub_mul_emod_self_right]
      rw [e7]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    refine ⟨o - a.lo / (2 ^ n : Nat) * (2 ^ n : Nat), by simp only []; omega, by simp only []; omega, ?_, ?_⟩
    · show _ ∣ o - _ - (a.r - _)
      rw [show ∀ y : Int, o - y - (a.r - y) = o - a.r from fun y => by omega]
      exact hm
    · show _ ∣ R .num + _ - _
      rw [hR.num, e5]
      exact ⟨0, by omega⟩
  · have h := num_mod hR.num (toNum_root al a) (toNum_ok hR ha)
    simp only []
    generalize a.toNum al = b at h ⊢
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hl := Nat.mod_lt x.toNat hp
    refine ⟨v.toNat, by simp only []; omega, by simp only []; omega, ?_, ?_⟩
    · have h1 : ((Nat.gcd b.m (Nat.gcd P64 (2 ^ n)) : Nat) : Int) ∣ x.toNat - b.r :=
        dvdN (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))) h
      have h2 : ((Nat.gcd b.m (Nat.gcd P64 (2 ^ n)) : Nat) : Int) ∣ ((2 ^ n * (x.toNat / 2 ^ n) : Nat) : Int) :=
        Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) (Nat.dvd_mul_right _ _))
      have h3 := Int.dvd_sub h1 h2
      have h4 := Nat.div_add_mod x.toNat (2 ^ n)
      have e : (x.toNat : Int) - b.r - ((2 ^ n * (x.toNat / 2 ^ n) : Nat) : Int) = v.toNat - b.r := by
        rw [hv]
        generalize 2 ^ n * (x.toNat / 2 ^ n) = q at h4 ⊢
        omega
      rw [e] at h3
      exact h3
    · show _ ∣ R .num + _ - _
      rw [hR.num]
      exact ⟨0, by omega⟩

def AV.sext (al : Als) (a : AV) (n : Nat) : AV :=
  if signed a && decide (-(2 ^ (n - 1) : Nat) ≤ a.lo) && decide (a.hi < (2 ^ (n - 1) : Nat)) then a
  else
    let a := a.toNum al
    ⟨.num, -(2 ^ (n - 1) : Nat), ((2 ^ (n - 1) : Nat) : Int) - 1, Nat.gcd a.m (Nat.gcd P64 (2 ^ n)), a.r⟩

theorem sext_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {x : BitVec 64} (ha : a.Has R x) (n : Nat) (hn : 0 < n) (hn' : n ≤ 64) :
    (a.sext al n).Has R ((x.setWidth n).signExtend 64) := by
  have hp : 0 < 2 ^ (n - 1) := Nat.pow_pos (by decide)
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hle : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn'
  have hdvd : 2 ^ n ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hn'
  have hi : ((x.setWidth n).signExtend 64).toInt = (x.setWidth n).toInt := BitVec.toInt_signExtend_of_le hn'
  have hs : (x.setWidth n).toNat = x.toNat % 2 ^ n := BitVec.toNat_setWidth _ _
  have hc := BitVec.toInt_eq_toNat_cond (x.setWidth n)
  have hl := Nat.mod_lt x.toNat (Nat.pow_pos (n := n) (show 0 < 2 by decide))
  have h4 := Nat.div_add_mod x.toNat (2 ^ n)
  rw [hs] at hc
  have key : ((2 ^ n : Nat) : Int) ∣ x.toNat - (x.setWidth n).toInt ∧ -((2 ^ (n - 1) : Nat) : Int) ≤ (x.setWidth n).toInt ∧ (x.setWidth n).toInt < ((2 ^ (n - 1) : Nat) : Int) := by
    have hd : ((2 ^ n : Nat) : Int) ∣ ((2 ^ n * (x.toNat / 2 ^ n) : Nat) : Int) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
    generalize hq : 2 ^ n * (x.toNat / 2 ^ n) = q at h4 hd
    generalize hw : x.toNat % 2 ^ n = w at *
    split at hc
    · rw [hc]
      refine ⟨?_, by omega, by omega⟩
      have e : (x.toNat : Int) - w = q := by omega
      rw [e]
      exact hd
    · rw [hc]
      refine ⟨?_, by omega, by omega⟩
      have e : (x.toNat : Int) - (w - ((2 ^ n : Nat) : Int)) = q + ((2 ^ n : Nat) : Int) := by omega
      rw [e]
      exact Int.dvd_add hd (Int.dvd_refl _)
  unfold AV.sext
  split
  · next h =>
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    have hx := signed_ok hR.num h.1.1 ha
    have hxi := BitVec.toInt_eq_toNat_cond x
    have e : (x.setWidth n).signExtend 64 = x := by
      apply BitVec.eq_of_toInt_eq
      rw [hi]
      have k := key.1
      have hz : ((2 ^ n : Nat) : Int) ∣ x.toInt - (x.setWidth n).toInt := by
        have h64 : ((2 ^ n : Nat) : Int) ∣ x.toNat - x.toInt := by
          rw [hxi]
          split
          · exact ⟨0, by omega⟩
          · have : (x.toNat : Int) - (↑x.toNat - ((2 ^ 64 : Nat) : Int)) = ((2 ^ 64 : Nat) : Int) := by omega
            rw [this]
            exact Int.ofNat_dvd.mpr hdvd
        have := Int.dvd_sub k h64
        have e : (x.toNat : Int) - (x.setWidth n).toInt - (↑x.toNat - x.toInt) = x.toInt - (x.setWidth n).toInt := by omega
        rw [e] at this
        exact this
      obtain ⟨c, hc'⟩ := hz
      have h1 := key.2.1
      have h3 := key.2.2
      have hc0 : c = 0 := by
        rw [h2] at hc'
        have hP : (0 : Int) < ((2 ^ (n - 1) : Nat) : Int) := by omega
        have e2 : (((2 * 2 ^ (n - 1) : Nat)) : Int) = 2 * ((2 ^ (n - 1) : Nat) : Int) := by omega
        rw [e2] at hc'
        generalize ((2 ^ (n - 1) : Nat) : Int) = P at *
        by_cases c1 : 1 ≤ c
        · have : 2 * P * 1 ≤ 2 * P * c := Int.mul_le_mul_of_nonneg_left c1 (by omega)
          omega
        · by_cases c2 : c ≤ -1
          · have : 2 * P * c ≤ 2 * P * (-1) := Int.mul_le_mul_of_nonneg_left c2 (by omega)
            omega
          · omega
      rw [hc0] at hc'
      omega
    rw [e]
    exact ha
  · have h := num_mod hR.num (toNum_root al a) (toNum_ok hR ha)
    simp only []
    generalize a.toNum al = b at h ⊢
    refine ⟨(x.setWidth n).toInt, key.2.1, by simp only []; have := key.2.2; omega, ?_, ?_⟩
    · have h1 : ((Nat.gcd b.m (Nat.gcd P64 (2 ^ n)) : Nat) : Int) ∣ x.toNat - b.r :=
        dvdN (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))) h
      have h2 := dvdN (Nat.dvd_trans (Nat.gcd_dvd_right b.m _) (Nat.gcd_dvd_right P64 (2 ^ n))) key.1
      have h3 := Int.dvd_sub h1 h2
      have e : (x.toNat : Int) - b.r - (↑x.toNat - (x.setWidth n).toInt) = (x.setWidth n).toInt - b.r := by omega
      rw [e] at h3
      exact h3
    · show _ ∣ R .num + _ - _
      rw [hR.num]
      have hj := BitVec.toInt_eq_toNat_cond ((x.setWidth n).signExtend 64)
      rw [hi] at hj
      split at hj <;> omega

def AV.shr (a : AV) (n : Nat) : AV :=
  if small a then ⟨.num, a.lo / (2 ^ n : Nat), a.hi / (2 ^ n : Nat), 1, 0⟩ else ⟨.num, 0, ((P64 / 2 ^ n : Nat) : Int), 1, 0⟩

theorem one_dvd' (x : Int) : ((1 : Nat) : Int) ∣ x := ⟨x, by omega⟩

theorem shr_ok {R : Roots} (hR : R .num = 0) {a : AV} {x : BitVec 64} (ha : a.Has R x) (n : Nat) : (a.shr n).Has R (x >>> n) := by
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have hv : (x >>> n).toNat = x.toNat / 2 ^ n := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hz : (2 ^ 64 : Int) ∣ R .num + (x >>> n).toNat - (x >>> n).toNat := by rw [hR]; exact ⟨0, by omega⟩
  unfold AV.shr
  split
  · next h =>
    have hx := small_ok hR h ha
    refine ⟨(x >>> n).toNat, ?_, ?_, one_dvd' _, hz⟩
    · show a.lo / _ ≤ _
      rw [hv, Int.natCast_ediv]
      exact Int.ediv_le_ediv (by omega) hx.1
    · show _ ≤ a.hi / _
      rw [hv, Int.natCast_ediv]
      exact Int.ediv_le_ediv (by omega) hx.2.1
  · refine ⟨(x >>> n).toNat, by simp only []; omega, ?_, one_dvd' _, hz⟩
    show _ ≤ ((P64 / 2 ^ n : Nat) : Int)
    rw [hv]
    have := Nat.div_le_div_right (c := 2 ^ n) (Nat.le_of_lt (show x.toNat < P64 from x.isLt))
    omega

def AV.sar (a : AV) (n : Nat) : AV :=
  if signed a then ⟨.num, a.lo / (2 ^ n : Nat), a.hi / (2 ^ n : Nat), 1, 0⟩ else top

theorem has_int {R : Roots} (hR : R .num = 0) {lo hi : Int} {v : BitVec 64} (h1 : lo ≤ v.toInt) (h2 : v.toInt ≤ hi) : AV.Has R ⟨.num, lo, hi, 1, 0⟩ v := by
  refine ⟨v.toInt, h1, h2, one_dvd' _, ?_⟩
  show _ ∣ R .num + _ - _
  rw [hR]
  have hj := BitVec.toInt_eq_toNat_cond v
  split at hj <;> omega

theorem has_range {R : Roots} (hR : R .num = 0) {lo hi : Int} {v : BitVec 64} (h1 : lo ≤ v.toNat) (h2 : (v.toNat : Int) ≤ hi) : AV.Has R ⟨.num, lo, hi, 1, 0⟩ v := by
  refine ⟨v.toNat, h1, h2, one_dvd' _, ?_⟩
  show _ ∣ R .num + _ - _
  rw [hR]
  exact ⟨0, by omega⟩

theorem sar_ok {R : Roots} (hR : R .num = 0) {a : AV} {x : BitVec 64} (ha : a.Has R x) (n : Nat) : (a.sar n).Has R (x.sshiftRight n) := by
  unfold AV.sar
  split
  · next h =>
    have hx := signed_ok hR h ha
    have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hv : (x.sshiftRight n).toInt = x.toInt / ((2 ^ n : Nat) : Int) := by
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    apply has_int hR
    · rw [hv]
      exact Int.ediv_le_ediv (by omega) hx.1
    · rw [hv]
      exact Int.ediv_le_ediv (by omega) hx.2.1
  · exact has_top hR _

def lowMask (c : Nat) : Bool := decide (Nat.log2 (c + 1) < 65) && decide (c + 1 = 2 ^ Nat.log2 (c + 1))

theorem lowMask_ok {c : Nat} (h : lowMask c = true) : c = 2 ^ Nat.log2 (c + 1) - 1 ∧ Nat.log2 (c + 1) ≤ 64 := by
  unfold lowMask at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  omega

def pow2 (g : Nat) : Nat := if 2 ^ Nat.log2 g = g then g else 1

theorem pow2_dvd (g : Nat) : pow2 g ∣ g := by
  unfold pow2
  split
  · exact Nat.dvd_refl _
  · exact Nat.one_dvd _

theorem pow2_is (g : Nat) : ∃ t, pow2 g = 2 ^ t := by
  unfold pow2
  split
  · next h => exact ⟨_, h.symm⟩
  · exact ⟨0, rfl⟩

theorem pow_and (t x c : Nat) (h : 2 ^ t ∣ c) : 2 ^ t ∣ x &&& c := by
  obtain ⟨d, rfl⟩ := h
  refine Nat.dvd_of_mod_eq_zero ?_
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.zero_testBit]
  by_cases hi : i < t
  · have : ¬ i ≥ t := by omega
    simp [this]
  · simp [hi]

theorem pow_or (t x c : Nat) (h : 2 ^ t ∣ x) (h' : 2 ^ t ∣ c) : 2 ^ t ∣ x ||| c := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := h'
  refine Nat.dvd_of_mod_eq_zero ?_
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.zero_testBit]
  by_cases hi : i < t
  · have : ¬ i ≥ t := by omega
    simp [this]
  · simp [hi]

theorem pow_xor (t x c : Nat) (h : 2 ^ t ∣ x) (h' : 2 ^ t ∣ c) : 2 ^ t ∣ x ^^^ c := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, rfl⟩ := h'
  refine Nat.dvd_of_mod_eq_zero ?_
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.zero_testBit]
  by_cases hi : i < t
  · have : ¬ i ≥ t := by omega
    simp [this]
  · simp [hi]

theorem has_dvd {R : Roots} (hR : R .num = 0) {hi : Int} {m : Nat} {v : BitVec 64} (h : (v.toNat : Int) ≤ hi) (hm : m ∣ v.toNat) :
    AV.Has R ⟨.num, 0, hi, m, 0⟩ v := by
  refine ⟨v.toNat, by simp only []; omega, h, ?_, ?_⟩
  · show (m : Int) ∣ ↑v.toNat - 0
    rw [Int.sub_zero]
    exact Int.ofNat_dvd.mpr hm
  · show _ ∣ R .num + _ - _
    rw [hR]
    exact ⟨0, by omega⟩

def downBy (c : Nat) : Nat := P64 - c

def AV.andC (al : Als) (a : AV) (c : Nat) : AV :=
  if lowMask c then a.zext al (Nat.log2 (c + 1))
  else
    let n := Nat.log2 (downBy c)
    if decide (n ≤ 63) && decide (c + 2 ^ n = P64) && decide ((alOf al a.root).1 % 2 ^ n = 0) && decide ((alOf al a.root).2 % (2 ^ n : Nat) = 0)
    then ⟨a.root, a.lo - ((2 ^ n - 1 : Nat) : Int), a.hi, 2 ^ n, 0⟩
    else ⟨.num, 0, if small a then min a.hi c else c, pow2 (Nat.gcd c P64), 0⟩

theorem and_down (x n c : Nat) (hx : x < P64) (hn : n ≤ 64) (hc : c + 2 ^ n = P64) : x &&& c = x - x % 2 ^ n := by
  have hP : P64 = 2 ^ 64 := rfl
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
  have h4 := Nat.div_add_mod x (2 ^ n)
  have e : x - x % 2 ^ n = 2 ^ n * (x / 2 ^ n) := by omega
  rw [e]
  have hc' : c = 2 ^ n * (2 ^ (64 - n) - 1) := by
    rw [Nat.mul_sub, ← Nat.pow_add, Nat.add_sub_cancel' hn]
    omega
  subst hc'
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : i ≥ n
  · by_cases h6 : i < 64
    · have : i - n < 64 - n := by omega
      simp [hi, this, Nat.sub_add_cancel hi]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (by rw [hP]; exact Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this, Nat.sub_add_cancel hi]
  · simp [hi]

theorem andC_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {x : BitVec 64} (ha : a.Has R x) (c : Nat) {v : BitVec 64}
    (hv : v.toNat = x.toNat &&& c) : (a.andC al c).Has R v := by
  unfold AV.andC
  split
  · next h =>
    have hc := lowMask_ok h
    apply zext_ok hR ha
    rw [hv]
    conv => lhs; rw [hc.1]
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  · simp only []
    split
    · next h =>
      generalize Nat.log2 (downBy c) = n at h ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hn, hc⟩, h1⟩, h2⟩ := h
      rw [and_down x.toNat n c x.isLt (by omega) hc] at hv
      have h3 := hR.al a.root
      have h4 : ((2 ^ n : Nat) : Int) ∣ R a.root := by
        have a1 := dvdN (Nat.dvd_of_mod_eq_zero h1) h3
        have a2 := Int.dvd_add a1 (Int.dvd_of_emod_eq_zero h2)
        have e : R a.root - (alOf al a.root).2 + (alOf al a.root).2 = R a.root := by omega
        rw [e] at a2
        exact a2
      obtain ⟨o, l, u, m, d⟩ := ha
      have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
      have hl := Nat.mod_lt x.toNat hp
      have hle := Nat.mod_le x.toNat (2 ^ n)
      refine ⟨o - ((x.toNat % 2 ^ n : Nat) : Int), by simp only []; omega, by simp only []; omega, ?_, ?_⟩
      · show ((2 ^ n : Nat) : Int) ∣ _ - 0
        rw [Int.sub_zero]
        have b1 : ((2 ^ n : Nat) : Int) ∣ R a.root + o - x.toNat := Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (show n ≤ 64 by omega))) d
        have b2 : ((2 ^ n : Nat) : Int) ∣ ((2 ^ n * (x.toNat / 2 ^ n) : Nat) : Int) := Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
        have b3 := Int.dvd_add (Int.dvd_sub b1 h4) b2
        have h5 := Nat.div_add_mod x.toNat (2 ^ n)
        generalize 2 ^ n * (x.toNat / 2 ^ n) = q at b3 h5
        have e : R a.root + o - ↑x.toNat - R a.root + (q : Int) = o - ((x.toNat % 2 ^ n : Nat) : Int) := by omega
        rw [e] at b3
        exact b3
      · show _ ∣ R a.root + _ - _
        rw [hv]
        have e : R a.root + (o - ((x.toNat % 2 ^ n : Nat) : Int)) - ((x.toNat - x.toNat % 2 ^ n : Nat) : Int) = R a.root + o - x.toNat := by omega
        rw [e]
        exact d
    · apply has_dvd hR.num
      · rw [hv]
        split
        · next h =>
          have h1 := (small_ok hR.num h ha).2.1
          have h2 : x.toNat &&& c ≤ x.toNat := Nat.and_le_left
          have h3 : x.toNat &&& c ≤ c := Nat.and_le_right
          omega
        · have h3 : x.toNat &&& c ≤ c := Nat.and_le_right
          omega
      · rw [hv]
        obtain ⟨t, ht⟩ := pow2_is (Nat.gcd c P64)
        have h1 := Nat.dvd_trans (pow2_dvd (Nat.gcd c P64)) (Nat.gcd_dvd_left c P64)
        rw [ht] at h1 ⊢
        exact pow_and t _ _ h1

def AV.bitsOf (a : AV) : Nat := if small a then Nat.log2 (a.hi.toNat + 1) + 1 else 64

theorem bitsOf_ok {R : Roots} (hR : R .num = 0) {a : AV} {x : BitVec 64} (ha : a.Has R x) : x.toNat < 2 ^ a.bitsOf := by
  unfold AV.bitsOf
  split
  · next h =>
    have h1 := (small_ok hR h ha).2.1
    have h2 : a.hi.toNat + 1 < 2 ^ (Nat.log2 (a.hi.toNat + 1) + 1) := Nat.lt_log2_self
    omega
  · exact x.isLt

def AV.orX (al : Als) (a b : AV) : AV :=
  let a := a.toNum al
  let b := b.toNum al
  ⟨.num, 0, ((2 ^ (max a.bitsOf b.bitsOf) - 1 : Nat) : Int), pow2 (Nat.gcd a.dvdBy b.dvdBy), 0⟩

theorem orX_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {x y v : BitVec 64} (ha : a.Has R x) (hb : b.Has R y)
    (hv : v.toNat = x.toNat ||| y.toNat ∨ v.toNat = x.toNat ^^^ y.toNat) : (a.orX al b).Has R v := by
  have h1 := toNum_ok hR ha
  have h2 := toNum_ok hR hb
  have r1 := toNum_root al a
  have r2 := toNum_root al b
  unfold AV.orX
  simp only []
  generalize a.toNum al = a' at *
  generalize b.toNum al = b' at *
  have b1 := bitsOf_ok hR.num h1
  have b2 := bitsOf_ok hR.num h2
  have d1 := dvdBy_ok hR.num r1 h1
  have d2 := dvdBy_ok hR.num r2 h2
  have c1 : x.toNat < 2 ^ (max a'.bitsOf b'.bitsOf) := Nat.lt_of_lt_of_le b1 (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
  have c2 : y.toNat < 2 ^ (max a'.bitsOf b'.bitsOf) := Nat.lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  obtain ⟨t, ht⟩ := pow2_is (Nat.gcd a'.dvdBy b'.dvdBy)
  have e := pow2_dvd (Nat.gcd a'.dvdBy b'.dvdBy)
  rw [ht] at e
  have e1 := Nat.dvd_trans (Nat.dvd_trans e (Nat.gcd_dvd_left _ _)) d1
  have e2 := Nat.dvd_trans (Nat.dvd_trans e (Nat.gcd_dvd_right _ _)) d2
  have hlt : v.toNat < 2 ^ (max a'.bitsOf b'.bitsOf) ∧ 2 ^ t ∣ v.toNat := by
    rcases hv with hv | hv <;> rw [hv]
    · exact ⟨Nat.or_lt_two_pow c1 c2, pow_or _ _ _ e1 e2⟩
    · exact ⟨Nat.xor_lt_two_pow c1 c2, pow_xor _ _ _ e1 e2⟩
  apply has_dvd hR.num
  · omega
  · rw [ht]
    exact hlt.2

def AV.andX (al : Als) (a b : AV) : AV :=
  let a := a.toNum al
  let b := b.toNum al
  ⟨.num, 0, ((2 ^ (min a.bitsOf b.bitsOf) - 1 : Nat) : Int), 1, 0⟩

theorem andX_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {x y v : BitVec 64} (ha : a.Has R x) (hb : b.Has R y)
    (hv : v.toNat = x.toNat &&& y.toNat) : (a.andX al b).Has R v := by
  have b1 := bitsOf_ok hR.num (toNum_ok hR ha)
  have b2 := bitsOf_ok hR.num (toNum_ok hR hb)
  unfold AV.andX
  simp only []
  generalize (a.toNum al).bitsOf = p at *
  generalize (b.toNum al).bitsOf = q at *
  have h1 : x.toNat &&& y.toNat ≤ x.toNat := Nat.and_le_left
  have h2 : x.toNat &&& y.toNat ≤ y.toNat := Nat.and_le_right
  have h3 : v.toNat < 2 ^ min p q := by
    rw [hv]
    rcases Nat.le_total p q with h | h
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right h]; omega
  apply has_range hR.num
  · omega
  · omega

def AV.mul (al : Als) (a b : AV) : AV :=
  let a := a.toNum al
  let b := b.toNum al
  let m := Nat.gcd (Nat.gcd (a.m * b.m) (a.m * b.r.natAbs)) (b.m * a.r.natAbs)
  let r := a.r * b.r
  if 0 ≤ a.lo ∧ 0 ≤ b.lo then ⟨.num, a.lo * b.lo, a.hi * b.hi, m, r⟩
  else if 0 ≤ b.lo ∧ b.lo = b.hi then ⟨.num, a.lo * b.lo, a.hi * b.lo, m, r⟩
  else if 0 ≤ a.lo ∧ a.lo = a.hi then ⟨.num, b.lo * a.lo, b.hi * a.lo, m, r⟩
  else full (Nat.gcd m P64) r

theorem mul_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {x y : BitVec 64} (ha : a.Has R x) (hb : b.Has R y) :
    (a.mul al b).Has R (x * y) := by
  have h1 := toNum_ok hR ha
  have h2 := toNum_ok hR hb
  have r1 := toNum_root al a
  have r2 := toNum_root al b
  unfold AV.mul
  simp only []
  generalize a.toNum al = a' at *
  generalize b.toNum al = b' at *
  obtain ⟨o, l1, u1, m1, v1⟩ := h1
  obtain ⟨p, l2, u2, m2, v2⟩ := h2
  rw [r1, hR.num] at v1
  rw [r2, hR.num] at v2
  have hv : (2 ^ 64 : Int) ∣ R .num + o * p - (x * y).toNat := by
    rw [hR.num, BitVec.toNat_mul]
    obtain ⟨c, hc⟩ := v1
    obtain ⟨d, hd⟩ := v2
    have e1 : o = x.toNat + 2 ^ 64 * c := by omega
    have e2 : p = y.toNat + 2 ^ 64 * d := by omega
    have k1 : (2 ^ 64 : Int) ∣ o * p - x.toNat * y.toNat := by
      refine ⟨c * p + x.toNat * d, ?_⟩
      have f1 : o * p = x.toNat * p + 2 ^ 64 * c * p := by rw [e1, Int.add_mul]
      have f2 : (x.toNat : Int) * p = x.toNat * y.toNat + x.toNat * (2 ^ 64 * d) := by rw [e2, Int.mul_add]
      have f3 : (x.toNat : Int) * (2 ^ 64 * d) = 2 ^ 64 * (x.toNat * d) := by rw [← Int.mul_assoc, Int.mul_comm (x.toNat : Int), Int.mul_assoc]
      have f4 : (2 ^ 64 : Int) * c * p = 2 ^ 64 * (c * p) := Int.mul_assoc _ _ _
      rw [f1, f2, f3, f4, Int.mul_add]
      omega
    have k2 : ((x.toNat * y.toNat : Nat) : Int) = x.toNat * y.toNat := Int.natCast_mul _ _
    generalize (x.toNat : Int) * y.toNat = z at k1 k2
    generalize x.toNat * y.toNat = w at k2 ⊢
    generalize o * p = q at k1 ⊢
    omega
  have hm : ((Nat.gcd (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs) : Nat) : Int) ∣ o * p - a'.r * b'.r := by
    obtain ⟨c, hc⟩ := m1
    obtain ⟨d, hd⟩ := m2
    have e1 : o = a'.r + a'.m * c := by omega
    have e2 : p = b'.r + b'.m * d := by omega
    have q1 : ((Nat.gcd (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs) : Nat) : Int) ∣ (a'.m : Int) * b'.m := by
      rw [← Int.natCast_mul]
      exact Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have q2 : ((Nat.gcd (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs) : Nat) : Int) ∣ (a'.m : Int) * b'.r := by
      have h := Int.ofNat_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs)) (Nat.gcd_dvd_right _ _))
      have e : a'.m * b'.r.natAbs = ((a'.m : Int) * b'.r).natAbs := by rw [Int.natAbs_mul]; rfl
      rw [e] at h
      rw [e]
      exact Int.dvd_natAbs.mp h
    have q3 : ((Nat.gcd (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs) : Nat) : Int) ∣ (b'.m : Int) * a'.r := by
      have h := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs))
      have e : b'.m * a'.r.natAbs = ((b'.m : Int) * a'.r).natAbs := by rw [Int.natAbs_mul]; rfl
      rw [e] at h
      rw [e]
      exact Int.dvd_natAbs.mp h
    generalize Nat.gcd (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs) = g at *
    have t1 := Int.dvd_trans q1 (Int.dvd_mul_right ((a'.m : Int) * b'.m) (c * d))
    have t2 := Int.dvd_trans q2 (Int.dvd_mul_right ((a'.m : Int) * b'.r) c)
    have t3 := Int.dvd_trans q3 (Int.dvd_mul_right ((b'.m : Int) * a'.r) d)
    have t := Int.dvd_add (Int.dvd_add t1 t2) t3
    have e : (a'.m : Int) * b'.m * (c * d) + a'.m * b'.r * c + b'.m * a'.r * d = o * p - a'.r * b'.r := by
      rw [e1, e2, Int.add_mul, Int.mul_add, Int.mul_add]
      have s1 : (a'.m : Int) * c * (b'.m * d) = a'.m * b'.m * (c * d) := by
        rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc c, ← Int.mul_assoc (b'.m : Int), Int.mul_comm c]
      have s2 : (a'.m : Int) * c * b'.r = a'.m * b'.r * c := by rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm c]
      have s3 : a'.r * (b'.m * d) = (b'.m : Int) * a'.r * d := by rw [← Int.mul_assoc, Int.mul_comm a'.r]
      rw [s1, s2, s3]
      omega
    rw [e] at t
    exact t
  split
  · next h =>
    exact ⟨o * p, Int.mul_le_mul l1 l2 h.2 (Int.le_trans h.1 l1), Int.mul_le_mul u1 u2 (Int.le_trans h.2 l2) (Int.le_trans h.1 (Int.le_trans l1 u1)), hm, hv⟩
  · split
    · next h =>
      have e : p = b'.lo := by omega
      subst e
      exact ⟨o * b'.lo, Int.mul_le_mul_of_nonneg_right l1 h.1, Int.mul_le_mul_of_nonneg_right u1 h.1, hm, hv⟩
    · split
      · next h =>
        have e : o = a'.lo := by omega
        subst e
        refine ⟨p * a'.lo, Int.mul_le_mul_of_nonneg_right l2 h.1, Int.mul_le_mul_of_nonneg_right u2 h.1, ?_, ?_⟩
        · rw [Int.mul_comm p]; exact hm
        · rw [Int.mul_comm p]; exact hv
      · apply has_full hR.num
        rw [hR.num] at hv
        have t1 := dvdN (Nat.gcd_dvd_left _ P64) hm
        have t2 := dvdN (Nat.gcd_dvd_right (Nat.gcd (Nat.gcd (a'.m * b'.m) (a'.m * b'.r.natAbs)) (b'.m * a'.r.natAbs)) P64) (show ((P64 : Nat) : Int) ∣ _ from hv)
        have t3 := Int.dvd_sub t1 t2
        have e : o * p - a'.r * b'.r - (0 + o * p - ↑(x * y).toNat) = ↑(x * y).toNat - a'.r * b'.r := by omega
        rw [e] at t3
        exact t3

def AV.div (a b : AV) : AV :=
  if small a then ⟨.num, 0, if small b && decide (1 ≤ b.lo) then a.hi / b.lo else a.hi, 1, 0⟩ else top

theorem div_ok {R : Roots} (hR : R .num = 0) {a b : AV} {x y v : BitVec 64} (ha : a.Has R x) (hb : b.Has R y)
    (hv : v.toNat = x.toNat / y.toNat) : (a.div b).Has R v := by
  unfold AV.div
  split
  · next h =>
    have h1 := small_ok hR h ha
    apply has_range hR
    · omega
    · rw [hv]
      split
      · next h' =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at h'
        have h2 := small_ok hR h'.1 hb
        rw [Int.le_ediv_iff_mul_le (by omega)]
        have h3 := Nat.div_mul_le_self x.toNat y.toNat
        have h4 : ((x.toNat / y.toNat : Nat) : Int) * b.lo ≤ ((x.toNat / y.toNat : Nat) : Int) * y.toNat := Int.mul_le_mul_of_nonneg_left h2.1 (Int.natCast_nonneg _)
        have h5 : ((x.toNat / y.toNat : Nat) : Int) * y.toNat = ((x.toNat / y.toNat * y.toNat : Nat) : Int) := (Int.natCast_mul _ _).symm
        omega
      · have := Nat.div_le_self x.toNat y.toNat
        omega
  · exact has_top hR _

def AV.join (al : Als) (a b : AV) : AV :=
  if a.root = b.root then ⟨a.root, min a.lo b.lo, max a.hi b.hi, Nat.gcd (Nat.gcd a.m b.m) (a.r - b.r).natAbs, a.r⟩
  else
    let a := a.toNum al
    let b := b.toNum al
    ⟨.num, min a.lo b.lo, max a.hi b.hi, Nat.gcd (Nat.gcd a.m b.m) (a.r - b.r).natAbs, a.r⟩

theorem join_core {R : Roots} {a b : AV} {t : Root} {v : BitVec 64} (h : a.Has R v ∨ b.Has R v) (ha : a.root = t) (hb : b.root = t) :
    AV.Has R ⟨t, min a.lo b.lo, max a.hi b.hi, Nat.gcd (Nat.gcd a.m b.m) (a.r - b.r).natAbs, a.r⟩ v := by
  rcases h with ⟨o, l, u, m, d⟩ | ⟨o, l, u, m, d⟩
  · refine ⟨o, by simp only []; omega, by simp only []; omega, dvdN (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) m, ?_⟩
    rw [← ha]
    exact d
  · refine ⟨o, by simp only []; omega, by simp only []; omega, ?_, ?_⟩
    · have h1 := dvdN (Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd a.m b.m) (a.r - b.r).natAbs) (Nat.gcd_dvd_right _ _)) m
      have h2 := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right (Nat.gcd a.m b.m) (a.r - b.r).natAbs))
      have h3 := Int.dvd_sub h1 h2
      have e : o - b.r - (a.r - b.r) = o - a.r := by omega
      rw [e] at h3
      exact h3
    · rw [← hb]
      exact d

theorem join_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {v : BitVec 64} (h : a.Has R v ∨ b.Has R v) : (a.join al b).Has R v := by
  unfold AV.join
  split
  · next e => exact join_core h rfl e.symm
  · exact join_core (h.imp (toNum_ok hR) (toNum_ok hR)) (toNum_root al a) (toNum_root al b)

def AV.le (al : Als) (a b : AV) : Bool :=
  let a' := if a.root = b.root then a else a.toNum al
  decide (a'.root = b.root) && decide (a'.m % b.m = 0 ∧ (a'.r - b.r) % (b.m : Int) = 0) &&
    (decide (b.lo ≤ a'.lo) && decide (a'.hi ≤ b.hi) || (decide (b.root = .num) && decide (b.lo ≤ 0) && decide (18446744073709551615 ≤ b.hi) && decide (P64 % b.m = 0)))

theorem le_core {R : Roots} (hR : R .num = 0) {a b : AV} {v : BitVec 64} (h : a.Has R v) (h0 : a.root = b.root) (h1 : a.m % b.m = 0)
    (h2 : (a.r - b.r) % (b.m : Int) = 0) (h3 : (b.lo ≤ a.lo ∧ a.hi ≤ b.hi) ∨ (((b.root = .num ∧ b.lo ≤ 0) ∧ 18446744073709551615 ≤ b.hi) ∧ P64 % b.m = 0)) : b.Has R v := by
  obtain ⟨o, l, u, m, d⟩ := h
  have k1 := dvdN (Nat.dvd_of_mod_eq_zero h1) m
  have k2 := Int.dvd_add k1 (Int.dvd_of_emod_eq_zero h2)
  have e : o - a.r + (a.r - b.r) = o - b.r := by omega
  rw [e] at k2
  rcases h3 with h3 | ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩
  · exact ⟨o, by omega, by omega, k2, by rw [← h0]; exact d⟩
  · have := v.isLt
    refine ⟨v.toNat, by omega, by omega, ?_, by rw [h3, hR]; exact ⟨0, by omega⟩⟩
    rw [h0, h3, hR] at d
    have k3 := dvdN (Nat.dvd_of_mod_eq_zero h6) (show ((P64 : Nat) : Int) ∣ _ from d)
    have k4 := Int.dvd_sub k2 k3
    have e : o - b.r - (0 + o - ↑v.toNat) = ↑v.toNat - b.r := by omega
    rw [e] at k4
    exact k4

theorem le_ok {al : Als} {R : Roots} (hR : ROk al R) {a b : AV} {v : BitVec 64} (hle : a.le al b = true) (h : a.Has R v) : b.Has R v := by
  unfold AV.le at hle
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hle
  refine le_core hR.num (a := if a.root = b.root then a else a.toNum al) ?_ hle.1.1 hle.1.2.1 hle.1.2.2 hle.2
  split
  · exact h
  · exact toNum_ok hR h

def AV.atMost (a : AV) (c : Int) : AV := if small a then { a with hi := min a.hi c } else a

def AV.atLeast (a : AV) (c : Int) : AV := if small a then { a with lo := max a.lo c } else a

theorem atMost_ok {R : Roots} (hR : R .num = 0) {a : AV} {x : BitVec 64} (ha : a.Has R x) {c : Int} (h : (x.toNat : Int) ≤ c) : (a.atMost c).Has R x := by
  unfold AV.atMost
  split
  · next hs =>
    have h1 := small_ok hR hs ha
    unfold small at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨x.toNat, h1.1, by simp only []; omega, h1.2.2, by simp only []; rw [hs.1.1, hR]; exact ⟨0, by omega⟩⟩
  · exact ha

theorem atLeast_ok {R : Roots} (hR : R .num = 0) {a : AV} {x : BitVec 64} (ha : a.Has R x) {c : Int} (h : c ≤ (x.toNat : Int)) : (a.atLeast c).Has R x := by
  unfold AV.atLeast
  split
  · next hs =>
    have h1 := small_ok hR hs ha
    unfold small at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨x.toNat, by simp only []; omega, h1.2.1, h1.2.2, by simp only []; rw [hs.1.1, hR]; exact ⟨0, by omega⟩⟩
  · exact ha

def AV.tight (a : AV) : AV := if 0 < a.m ∧ a.lo < a.hi then { a with hi := a.hi - (a.hi - a.r) % (a.m : Int), lo := a.lo + (a.r - a.lo) % (a.m : Int) } else a

theorem emod_le_self (x : Int) {m : Int} (hm : 0 < m) (hx : 0 ≤ x) : x % m ≤ x := by
  rw [Int.emod_def]
  have h2 : 0 ≤ m * (x / m) := Int.mul_nonneg (by omega) (Int.ediv_nonneg hx (by omega))
  omega

theorem tight_ok {R : Roots} {a : AV} {v : BitVec 64} (h : a.Has R v) : a.tight.Has R v := by
  unfold AV.tight
  split
  · next k =>
    obtain ⟨o, l, u, d, e⟩ := h
    refine ⟨o, ?_, ?_, d, e⟩
    · show a.lo + (a.r - a.lo) % (a.m : Int) ≤ o
      have hm : (0 : Int) < a.m := by omega
      have h1 : (o - a.lo) % (a.m : Int) = (a.r - a.lo) % (a.m : Int) := by
        obtain ⟨q, hq⟩ := d
        rw [show o - a.lo = (a.r - a.lo) + (a.m : Int) * q by omega, Int.add_mul_emod_self_left]
      have h2 := emod_le_self (o - a.lo) hm (by omega)
      omega
    · show o ≤ a.hi - (a.hi - a.r) % (a.m : Int)
      have hm : (0 : Int) < a.m := by omega
      have h1 : (a.hi - o) % (a.m : Int) = (a.hi - a.r) % (a.m : Int) := by
        obtain ⟨q, hq⟩ := d
        rw [show a.hi - a.r = (a.hi - o) + (a.m : Int) * q by omega, Int.add_mul_emod_self_left]
      have h2 := emod_le_self (a.hi - o) hm (by omega)
      omega
  · exact h

end A64Safe.Ub
