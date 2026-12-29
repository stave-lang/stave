import A64Safe.UbGhost

set_option autoImplicit false
set_option exponentiation.threshold 4096

namespace A64Safe.Ub

open A64 A64Run
open Arm64 (FpPrec FpClass fpSign fpExpNat fpFracNat fpClassify fpCompare fpToIntTrunc)

def halfF (p : FpPrec) : Nat := 2 ^ (p.widthBits - 1)

def magF (p : FpPrec) (x : BitVec 64) : Nat := x.toNat % halfF p

def infF (p : FpPrec) : Nat := p.maxExpField * 2 ^ p.fracBits

def nanF (p : FpPrec) (x : BitVec 64) : Bool := decide (infF p < magF p x)

def ordF (p : FpPrec) (x : BitVec 64) : Int := if fpSign p x then -(magF p x : Int) else magF p x

theorem parts (p : FpPrec) (x : BitVec 64) : fpExpNat p x = magF p x / 2 ^ p.fracBits ∧ fpFracNat p x = magF p x % 2 ^ p.fracBits ∧ magF p x < halfF p := by
  have m (a n : Nat) : a &&& (2 ^ n - 1) = a % 2 ^ n := Nat.and_two_pow_sub_one_eq_mod a n
  refine ⟨?_, ?_, Nat.mod_lt _ (by cases p <;> decide)⟩
  · unfold fpExpNat magF
    rw [Nat.shiftRight_eq_div_pow]
    cases p
    · have : x.toNat / 2 ^ 10 &&& 31 = _ % 2 ^ 5 := m (x.toNat / 2 ^ 10) 5
      simp only [FpPrec.fracBits, FpPrec.expFieldMaskNat, halfF, FpPrec.widthBits] at this ⊢
      omega
    · have : x.toNat / 2 ^ 23 &&& 255 = _ % 2 ^ 8 := m (x.toNat / 2 ^ 23) 8
      simp only [FpPrec.fracBits, FpPrec.expFieldMaskNat, halfF, FpPrec.widthBits] at this ⊢
      omega
    · have : x.toNat / 2 ^ 52 &&& 2047 = _ % 2 ^ 11 := m (x.toNat / 2 ^ 52) 11
      simp only [FpPrec.fracBits, FpPrec.expFieldMaskNat, halfF, FpPrec.widthBits] at this ⊢
      omega
  · unfold fpFracNat magF
    cases p
    · have : x.toNat &&& 1023 = _ % 2 ^ 10 := m x.toNat 10
      simp only [FpPrec.fracBits, FpPrec.fracMaskNat, halfF, FpPrec.widthBits] at this ⊢
      omega
    · have : x.toNat &&& 8388607 = _ % 2 ^ 23 := m x.toNat 23
      simp only [FpPrec.fracBits, FpPrec.fracMaskNat, halfF, FpPrec.widthBits] at this ⊢
      omega
    · have : x.toNat &&& 4503599627370495 = _ % 2 ^ 52 := m x.toNat 52
      simp only [FpPrec.fracBits, FpPrec.fracMaskNat, halfF, FpPrec.widthBits] at this ⊢
      omega

inductive Cls (u t m : Nat) : Bool → FpClass → Prop
  | pz : m = 0 → Cls u t m false .posZero
  | nz : m = 0 → Cls u t m true .negZero
  | pi : m = t → Cls u t m false .posInf
  | ni : m = t → Cls u t m true .negInf
  | qn {s : Bool} : t < m → Cls u t m s .qnan
  | sn {s : Bool} : t < m → Cls u t m s .snan
  | no {s : Bool} : u ≤ m → m < t → Cls u t m s .normal
  | su {s : Bool} : 0 < m → m < u → Cls u t m s .subnormal

theorem cls (p : FpPrec) (x : BitVec 64) : Cls (2 ^ p.fracBits) (infF p) (magF p x) (fpSign p x) (fpClassify p x) := by
  obtain ⟨h1, h2, h3⟩ := parts p x
  have key : ∀ e f, e = magF p x / 2 ^ p.fracBits → f = magF p x % 2 ^ p.fracBits →
      (e = 0 → f = 0 → magF p x = 0) ∧ (e = 0 → f ≠ 0 → 0 < magF p x ∧ magF p x < 2 ^ p.fracBits) ∧ (e = p.maxExpField → f = 0 → magF p x = infF p) ∧
      (e = p.maxExpField → f ≠ 0 → infF p < magF p x) ∧ (e ≠ 0 → e ≠ p.maxExpField → 2 ^ p.fracBits ≤ magF p x ∧ magF p x < infF p) := by
    intro e f he hf
    subst he hf
    cases p <;> simp only [infF, halfF, FpPrec.fracBits, FpPrec.maxExpField, FpPrec.widthBits] at h3 ⊢ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨k1, k2, k3, k4, k5⟩ := key _ _ h1 h2
  unfold fpClassify
  simp only []
  split
  · next a =>
    have a := beq_iff_eq.mp a
    split
    · next b =>
      have b := beq_iff_eq.mp b
      split
      · next s => exact s ▸ .nz (k1 a b)
      · next s => exact Bool.eq_false_iff.mpr s ▸ .pz (k1 a b)
    · next b =>
      have b : fpFracNat p x ≠ 0 := fun e => b (beq_iff_eq.mpr e)
      exact .su (k2 a b).1 (k2 a b).2
  · next a =>
    have a : fpExpNat p x ≠ 0 := fun e => a (beq_iff_eq.mpr e)
    split
    · next c =>
      have c := beq_iff_eq.mp c
      split
      · next b =>
        have b := beq_iff_eq.mp b
        split
        · next s => exact s ▸ .ni (k3 c b)
        · next s => exact Bool.eq_false_iff.mpr s ▸ .pi (k3 c b)
      · next b =>
        have b : fpFracNat p x ≠ 0 := fun e => b (beq_iff_eq.mpr e)
        split
        · exact .qn (k4 c b)
        · exact .sn (k4 c b)
    · next c =>
      have c : fpExpNat p x ≠ p.maxExpField := fun e => c (beq_iff_eq.mpr e)
      exact .no (k5 a c).1 (k5 a c).2

theorem mag_cmp (p : FpPrec) (a b : BitVec 64) : Arm64.fpCompareFiniteMag p a b = if magF p a < magF p b then .lt else if magF p b < magF p a then .gt else .eq := by
  obtain ⟨a1, a2, _⟩ := parts p a
  obtain ⟨b1, b2, _⟩ := parts p b
  unfold Arm64.fpCompareFiniteMag
  simp only [a1, a2, b1, b2]
  cases p
  all_goals (repeat' split)
  all_goals first | rfl | (exfalso; simp only [FpPrec.fracBits] at *; omega)

def Cmp4 (p : FpPrec) (x : BitVec 64) (k : Int) (n z c v : Bool) : Prop :=
  (nanF p x = true ∧ n = false ∧ z = false ∧ c = true ∧ v = true) ∨
    (nanF p x = false ∧ n = decide (ordF p x < k) ∧ z = decide (ordF p x = k) ∧ c = decide (k ≤ ordF p x) ∧ v = false)

theorem inf_pos (p : FpPrec) : 0 < infF p := by cases p <;> decide

theorem cmp_flags (p : FpPrec) (sig : Bool) (a b : BitVec 64) (hb : nanF p b = false) :
    Cmp4 p a (ordF p b) (fpCompare p sig a b false).1.n (fpCompare p sig a b false).1.z (fpCompare p sig a b false).1.c (fpCompare p sig a b false).1.v := by
  have hi := inf_pos p
  have hb : ¬ infF p < magF p b := of_decide_eq_false hb
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hut : 2 ^ p.fracBits ≤ infF p := by cases p <;> decide
  have ca := cls p a
  have cb := cls p b
  unfold fpCompare Arm64.fpFlushInput Arm64.fpIsZero
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, mag_cmp]
  unfold Cmp4 nanF ordF
  generalize fpClassify p a = x at ca
  generalize fpClassify p b = y at cb
  generalize fpSign p a = sa at ca
  generalize fpSign p b = sb at cb
  generalize 2 ^ p.fracBits = u at *
  generalize infF p = t at *
  generalize magF p a = ma at *
  generalize magF p b = mb at *
  have tri : (ma < mb ∧ ¬ mb < ma) ∨ (ma = mb) ∨ (mb < ma ∧ ¬ ma < mb) := by omega
  cases ca <;> cases cb
  all_goals first | (exfalso; omega) | skip
  all_goals (try cases sa) <;> (try cases sb)
  all_goals rcases tri with ⟨l1, l2⟩ | l1 | ⟨l1, l2⟩
  all_goals first | (exfalso; omega) | skip
  all_goals (try subst l1)
  all_goals (try simp only [l1, l2, ite_true, ite_false])
  all_goals simp [*]
  all_goals (try omega)

def scaled (p : FpPrec) (m : Nat) : Nat := if m / 2 ^ p.fracBits = 0 then m % 2 ^ p.fracBits * 2 else (2 ^ p.fracBits + m % 2 ^ p.fracBits) * 2 ^ (m / 2 ^ p.fracBits)

def below (p : FpPrec) : Nat := (p.bias + p.fracBits).toNat

def whole (p : FpPrec) (m : Nat) : Nat := scaled p m / 2 ^ below p

theorem scaled_mono (p : FpPrec) {m n : Nat} (h : m ≤ n) : scaled p m ≤ scaled p n := by
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  unfold scaled
  generalize 2 ^ p.fracBits = u at *
  have q : m / u ≤ n / u := Nat.div_le_div_right h
  have r1 := Nat.mod_lt m hu
  have r2 := Nat.mod_lt n hu
  have d1 := Nat.div_add_mod m u
  have d2 := Nat.div_add_mod n u
  generalize m % u = a at *
  generalize n % u = b at *
  generalize m / u = e at *
  generalize n / u = f at *
  rcases Nat.lt_or_ge e f with k | k
  · have hf : f ≠ 0 := by omega
    rw [ite_eq_right hf]
    have b1 : 2 * u * 2 ^ (f - 1) ≤ (u + b) * 2 ^ f := by
      have : 2 ^ f = 2 * 2 ^ (f - 1) := by rw [← Nat.pow_succ', show (f - 1).succ = f by omega]
      rw [this, Nat.mul_comm 2 u, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    refine Nat.le_trans ?_ b1
    split
    · have : 1 ≤ 2 ^ (f - 1) := Nat.one_le_two_pow
      calc a * 2 ≤ 2 * u * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul_left _ this
    · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  · have e0 : e = f := by omega
    subst e0
    have : a ≤ b := by omega
    split
    · omega
    · exact Nat.mul_le_mul_right _ (by omega)

theorem whole_mono (p : FpPrec) {m n : Nat} (h : m ≤ n) : whole p m ≤ whole p n := Nat.div_le_div_right (scaled_mono p h)

def maxI (n : Nat) (sg : Bool) : Int := if sg then (if n == 32 then 0x7fffffff else 0x7fffffffffffffff) else (if n == 32 then 0xffffffff else 0xffffffffffffffff)

def minI (n : Nat) (sg : Bool) : Int := if sg then (if n == 32 then -0x80000000 else -0x8000000000000000) else 0

def fitsF (p : FpPrec) (n : Nat) (sg : Bool) (lo hi : Int) : Bool :=
  decide (hi < infF p ∧ -(infF p : Int) < lo ∧ (whole p hi.toNat : Int) ≤ maxI n sg ∧ minI n sg ≤ -(whole p (-lo).toNat : Int))

theorem shift_le (v s : Nat) : (Arm64.shiftRightSticky v s).1 ≤ v / 2 ^ s := by
  unfold Arm64.shiftRightSticky
  split
  · next h => rw [beq_iff_eq.mp h, Nat.pow_zero, Nat.div_one]; exact Nat.le_refl _
  · split
    · exact Nat.zero_le _
    · show v >>> s ≤ _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.le_refl _

def rawMag (p : FpPrec) (x : BitVec 64) : Nat :=
  let (_, e, sig) := Arm64.fpUnpackFinite p x
  (if e >= 0 then (let sl := e.toNat; if sl > 70 then (1 <<< 70, false) else (sig <<< sl, false)) else (let sr := (-e).toNat; Arm64.shiftRightSticky sig sr) : Nat × Bool).1

theorem raw_le (p : FpPrec) (x : BitVec 64) : rawMag p x ≤ whole p (magF p x) := by
  obtain ⟨h1, h2, _⟩ := parts p x
  have hu : 0 < 2 ^ p.fracBits := Nat.two_pow_pos _
  have hb : (below p : Int) = p.bias + p.fracBits ∧ p.minNormalExp = 1 - p.bias := by cases p <;> exact ⟨rfl, rfl⟩
  have key : ∀ (sig e : Nat) (E : Int), E = (e : Int) - below p → (70 < E → 1 ≤ sig) →
      (if E >= 0 then (let sl := E.toNat; if sl > 70 then (1 <<< 70, false) else (sig <<< sl, false)) else (let sr := (-E).toNat; Arm64.shiftRightSticky sig sr) : Nat × Bool).1 ≤ sig * 2 ^ e / 2 ^ below p := by
    intro sig e E hE hs
    split
    · next h0 =>
      have e1 : e = E.toNat + below p := by omega
      have e2 : sig * 2 ^ e / 2 ^ below p = sig * 2 ^ E.toNat := by
        rw [e1, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      rw [e2]
      show (if E.toNat > 70 then (1 <<< 70, false) else (sig <<< E.toNat, false) : Nat × Bool).1 ≤ _
      split
      · next h70 =>
        have h1 : 1 ≤ sig := hs (by omega)
        show 1 <<< 70 ≤ _
        rw [Nat.shiftLeft_eq]
        exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) (by omega))
      · show sig <<< E.toNat ≤ _
        rw [Nat.shiftLeft_eq]
        exact Nat.le_refl _
    · next h0 =>
      have e1 : below p = (-E).toNat + e := by omega
      show (Arm64.shiftRightSticky sig (-E).toNat).1 ≤ _
      rw [e1, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
      exact shift_le _ _
  unfold rawMag Arm64.fpUnpackFinite whole scaled
  simp only [h1, h2]
  by_cases h0 : magF p x / 2 ^ p.fracBits = 0
  · have hp : 1 < below p := by cases p <;> decide
    rw [ite_eq_left (beq_iff_eq.mpr h0), ite_eq_left h0]
    exact key _ 1 (p.minNormalExp - p.fracBits) (by omega) (fun h => absurd h (by omega))
  · rw [ite_eq_right (fun h => h0 (beq_iff_eq.mp h)), ite_eq_right h0]
    have : 1 <<< p.fracBits ||| magF p x % 2 ^ p.fracBits = 2 ^ p.fracBits + magF p x % 2 ^ p.fracBits := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ hu), Nat.shiftLeft_eq, Nat.one_mul]
    rw [this]
    exact key (2 ^ p.fracBits + magF p x % 2 ^ p.fracBits) _ (((magF p x / 2 ^ p.fracBits : Nat) : Int) - p.bias - p.fracBits) (by omega) (fun _ => by omega)

theorem clamp {v M m : Int} {a b c : BitVec 64} {q : Bool} (h1 : v ≤ M) (h2 : m ≤ v) :
    (Arm64.FpExceptions.or {} (if v > M then (a, { ioc := true }) else if v < m then (b, { ioc := true }) else (c, { ixc := q }) : BitVec 64 × Arm64.FpExceptions).2).ioc = false := by
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem trunc_ok {p : FpPrec} {x : BitVec 64} {n : Nat} {sg : Bool} {lo hi : Int} (hn : nanF p x = false) (h1 : lo ≤ ordF p x) (h2 : ordF p x ≤ hi) (h : fitsF p n sg lo hi = true) :
    (fpToIntTrunc p x n sg false).2.ioc = false := by
  have hr := raw_le p x
  have hi0 := inf_pos p
  have hn : ¬ infF p < magF p x := of_decide_eq_false hn
  obtain ⟨c1, c2, c3, c4⟩ := of_decide_eq_true h
  have cx := cls p x
  have b1 : fpSign p x = false → (rawMag p x : Int) ≤ maxI n sg := fun s => by
    unfold ordF at h2
    rw [s] at h2
    have h2 : (magF p x : Int) ≤ hi := h2
    have := whole_mono p (m := magF p x) (n := hi.toNat) (by omega)
    omega
  have b2 : fpSign p x = true → minI n sg ≤ -(rawMag p x : Int) := fun s => by
    unfold ordF at h1
    rw [s] at h1
    have h1 : lo ≤ -(magF p x : Int) := h1
    have := whole_mono p (m := magF p x) (n := (-lo).toNat) (by omega)
    omega
  have fin : magF p x < infF p := by
    unfold ordF at h1 h2
    cases hs : fpSign p x
    · rw [hs] at h2
      have h2 : (magF p x : Int) ≤ hi := h2
      omega
    · rw [hs] at h1
      have h1 : lo ≤ -(magF p x : Int) := h1
      omega
  have z1 : 0 ≤ maxI n sg := by unfold maxI; (repeat' split) <;> decide
  have z2 : minI n sg ≤ 0 := by unfold minI; (repeat' split) <;> decide
  have us : (Arm64.fpUnpackFinite p x).1 = fpSign p x := by unfold Arm64.fpUnpackFinite; simp only []; split <;> rfl
  unfold rawMag at b1 b2
  unfold fpToIntTrunc Arm64.fpFlushInput
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  generalize Arm64.fpUnpackFinite p x = w at *
  obtain ⟨s, e, sig⟩ := w
  simp only [] at us b1 b2 ⊢
  generalize fpSign p x = sb at us cx b1 b2
  subst us
  unfold maxI at b1 z1
  unfold minI at b2 z2
  generalize fpClassify p x = c at cx
  cases cx
  all_goals first | (exfalso; omega) | rfl | skip
  all_goals simp only []
  all_goals generalize (if e >= 0 then (if e.toNat > 70 then (1 <<< 70, false) else (sig <<< e.toNat, false)) else Arm64.shiftRightSticky sig (-e).toNat : Nat × Bool) = q at b1 b2 ⊢
  all_goals cases s
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true, forall_const] at b1 b2 ⊢
  all_goals exact clamp (by omega) (by omega)

end A64Safe.Ub
