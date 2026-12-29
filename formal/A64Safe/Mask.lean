import A64Safe.Span
import A64Safe.Band

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def evenBy (n : Nat) (w : Width) (t : Nat) : List Fact :=
  ⟨w, (Lin.atom n).scale (2 ^ (w.bits - t)), 0, 0⟩ :: (if w = .w then [⟨.x, (Lin.atom n).scale (2 ^ (64 - t)), 0, 0⟩] else [])

def cutBy (n : Nat) (w : Width) (a : AE) (t : Nat) : List Fact :=
  match a.l with
  | some L => let R := (L.sub (.atom n)).norm w
    ⟨w, R, 0, 2 ^ t - 1⟩ :: (if w = .x ∧ t ≤ 32 then [⟨.w, R.norm .w, 0, 2 ^ t - 1⟩] else [])
  | none => []

def maskF (n : Nat) (w : Width) (a : AE) (m : Nat) : List Fact :=
  let t := lowOf m
  if isBand m = true ∧ 1 ≤ t ∧ t ≤ w.bits then
    evenBy n w t ++ (if a.r.2 < 2 ^ (t + runOf m) then cutBy n w a t else [])
  else []

def topF (n : Nat) (w : Width) : List Fact := [⟨w, .atom n, 0, half w - 1⟩]

def maskR (M : List Nat) (A : Abs) (n : Nat) (w : Width) : Rhs → List Fact
  | .val (.bin .and x (.lit m)) => maskF n w (ae M A x w) (m % 2 ^ w.bits)
  | .val (.bin .and x (.not (.shi .asr y s))) => if x = y ∧ s + 1 = w.bits then topF n w else []
  | .val (.bin .and (.not (.shi .asr y s)) x) => if x = y ∧ s + 1 = w.bits then topF n w else []
  | _ => []

variable {M : List Nat} {A : Abs} {w : Width} {ρ : Env} {m : Mem}

theorem evenBy_on {σ : Sub} {n t q : Nat} (ht : t ≤ w.bits) (h : (σ n).toNat = 2 ^ t * q) : ∀ f ∈ evenBy n w t, f.on σ := by
  have key (k : Width) (hk : t ≤ k.bits) (hn : nat k (σ n) = 2 ^ t * q % 2 ^ k.bits) : nat k (((Lin.atom n).scale (2 ^ (k.bits - t))).val σ) = 0 := by
    rw [Lin.val_scale, Lin.val_atom, nat_mul, nat_ofNat, hn, ← Nat.mul_mod, ← Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hk, Nat.mul_mod_right]
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · exact ⟨Nat.zero_le _, Nat.le_of_eq (key w ht (by rw [nat_eq, h]))⟩
  · by_cases hw : w = .w
    · subst hw
      rw [ite_eq_left rfl, List.mem_singleton] at hf
      subst hf
      exact ⟨Nat.zero_le _, Nat.le_of_eq (key .x (Nat.le_trans ht (by decide)) (by rw [nat_eq, h]))⟩
    · rw [ite_eq_right hw] at hf
      cases hf

theorem cutBy_on {n t : Nat} {a : AE} {x : BitVec w.bits} (ha : a.on ρ w x) (h1 : (sig ρ n).toNat ≤ x.toNat)
    (h2 : x.toNat < (sig ρ n).toNat + 2 ^ t) : ∀ f ∈ cutBy n w a t, f.on (sig ρ) := by
  unfold cutBy
  split
  · rename_i L hL
    have hx := x.isLt
    have hv : x.toNat = nat w (L.val (sig ρ)) := congrArg _ (ha.1 L hL)
    have e : nat w (((L.sub (.atom n)).norm w).val (sig ρ)) = x.toNat - (sig ρ n).toNat := by
      rw [nat_norm, Lin.val_sub, Lin.val_atom, nat_sub, ← hv, nat_eq w (sig ρ n)]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h1 hx), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hp := Nat.two_pow_pos t
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨Nat.zero_le _, by show nat w _ ≤ 2 ^ t - 1; rw [e]; omega⟩
    · split at hf
      · rename_i hw
        obtain ⟨hw, hC⟩ := hw
        subst hw
        rw [List.mem_singleton] at hf
        subst hf
        refine ⟨Nat.zero_le _, ?_⟩
        show nat .w _ ≤ 2 ^ t - 1
        rw [nat_norm]
        have e' : (((L.sub (.atom n)).norm .x).val (sig ρ)).toNat = x.toNat - (sig ρ n).toNat := e
        have hq := Nat.pow_le_pow_right (n := 2) (by decide) hC
        rw [nat_w, e', Nat.mod_eq_of_lt (by omega)]
        omega
      · cases hf
  · intro f hf; cases hf

theorem maskF_on {n k : Nat} {a : AE} {x : BitVec w.bits} (ha : a.on ρ w x) (h : (sig ρ n).toNat = x.toNat &&& k) : ∀ f ∈ maskF n w a k, f.on (sig ρ) := by
  unfold maskF
  dsimp only
  split
  · rename_i hc
    obtain ⟨c1, c2, c3⟩ := hc
    rw [isBand_and c1] at h
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact evenBy_on c3 h f hf
    · split at hf
      · rename_i hr
        have hx := Nat.lt_of_le_of_lt ha.2.2 hr
        have h3 : x.toNat / 2 ^ lowOf k < 2 ^ runOf k := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)
        rw [Nat.mod_eq_of_lt h3] at h
        have h4 := Nat.div_add_mod x.toNat (2 ^ lowOf k)
        have h5 := Nat.mod_lt x.toNat (Nat.two_pow_pos (lowOf k))
        exact cutBy_on ha (by omega) (by omega) f hf
      · cases hf
  · intro f hf; cases hf

theorem sign_cut {w : Width} (x : BitVec w.bits) {s : Nat} (hs : s + 1 = w.bits) :
    (x &&& ~~~(x.sshiftRight s)).toNat = if x.toNat < half w then x.toNat else 0 := by
  have h0 := x.isLt
  have h1 : 2 ^ w.bits = 2 * half w := by
    unfold half
    rw [← Nat.pow_succ']
    congr 1
    omega
  have hs2 : 2 ^ s = half w := by unfold half; congr 1; omega
  have hp : 0 < half w := Nat.two_pow_pos _
  split
  · rename_i h
    have e : x.msb = false := by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega
    have e2 : x.sshiftRight s = 0#w.bits := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.sshiftRight_eq_of_msb_false e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs2, Nat.div_eq_of_lt h]
      rfl
    rw [e2, BitVec.not_zero, BitVec.and_allOnes]
  · rename_i h
    have e : x.msb = true := by rw [BitVec.msb_eq_true_iff_two_mul_ge]; omega
    have e2 : ~~~(x.sshiftRight s) = 0#w.bits := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.sshiftRight_eq_of_msb_true e, BitVec.not_not, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs2, BitVec.toNat_not, Nat.div_eq_of_lt (by omega)]
      rfl
    rw [e2, BitVec.and_zero]
    rfl

theorem topF_on {n : Nat} {x : BitVec w.bits} (hn : (sig ρ n).toNat = if x.toNat < half w then x.toNat else 0) : ∀ f ∈ topF n w, f.on (sig ρ) := by
  have h1 : 2 ^ w.bits = 2 * half w := by cases w <;> rfl
  have hp : 0 < half w := Nat.two_pow_pos _
  intro f hf
  unfold topF at hf
  rw [List.mem_singleton] at hf
  subst hf
  refine ⟨Nat.zero_le _, ?_⟩
  show nat w _ ≤ half w - 1
  rw [Lin.val_atom, nat_eq, hn, Nat.mod_eq_of_lt (by split <;> omega)]
  split <;> omega

theorem maskR_on {n : Nat} (h : A.on ρ m) (r : Rhs) (e : ρ n = Val.mk w (r.ev ρ w)) : ∀ f ∈ maskR M A n w r, f.on (sig ρ) := by
  have none_ : ∀ f ∈ ([] : List Fact), f.on (sig ρ) := by intro f hf; cases hf
  have hn : (sig ρ n).toNat = (r.ev ρ w).toNat := by
    unfold sig
    rw [e, show (Val.mk w (r.ev ρ w)).at64 = zx w (r.ev ρ w) by cases w <;> rfl, zx_toNat]
  unfold maskR
  split
  · rename_i x k
    refine maskF_on (ae_on M h x w) ?_
    rw [hn]
    show ((x.ev ρ w) &&& BitVec.ofNat w.bits k).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  · rename_i x y s
    split
    · rename_i hc
      obtain ⟨rfl, hs⟩ := hc
      exact topF_on (hn.trans (sign_cut (x.ev ρ w) hs))
    · exact none_
  · rename_i y s x _ _
    split
    · rename_i hc
      obtain ⟨rfl, hs⟩ := hc
      refine topF_on (x := x.ev ρ w) (hn.trans ?_)
      rw [← sign_cut _ hs, BitVec.and_comm]
      rfl
    · exact none_
  · exact none_

end A64Safe
