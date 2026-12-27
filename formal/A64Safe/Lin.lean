import A64Safe.Quest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

abbrev Sub := Nat → BitVec 64

structure Lin where
  c : Nat
  l : List (Nat × Nat)
  deriving DecidableEq, Repr

def vals (σ : Sub) : List (Nat × Nat) → BitVec 64
  | [] => 0#64
  | (i, k) :: t => BitVec.ofNat 64 k * σ i + vals σ t

def Lin.val (σ : Sub) (L : Lin) : BitVec 64 := BitVec.ofNat 64 L.c + vals σ L.l

def ins (i k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(i, k)]
  | (j, q) :: t => if i = j then (j, k + q) :: t else if i < j then (i, k) :: (j, q) :: t else (j, q) :: ins i k t

def Lin.add (a b : Lin) : Lin := ⟨a.c + b.c, a.l.foldr (fun p t => ins p.1 p.2 t) b.l⟩

def Lin.scale (m : Nat) (a : Lin) : Lin := ⟨m * a.c, a.l.map fun p => (p.1, m * p.2)⟩

def minus1 : Nat := 2 ^ 64 - 1

def Lin.sub (a b : Lin) : Lin := a.add (b.scale minus1)

def Lin.atom (i : Nat) : Lin := ⟨0, [(i, 1)]⟩

def Lin.num (n : Nat) : Lin := ⟨n, []⟩

def reduce (w : Width) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (i, k) :: t => let k := k % 2 ^ w.bits; if k = 0 then reduce w t else (i, k) :: reduce w t

def Lin.norm (w : Width) (a : Lin) : Lin := ⟨a.c % 2 ^ w.bits, reduce w a.l⟩

theorem vals_ins (σ : Sub) (i k : Nat) (l : List (Nat × Nat)) : vals σ (ins i k l) = BitVec.ofNat 64 k * σ i + vals σ l := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨j, q⟩ := p
    unfold ins
    split
    · rename_i h
      subst h
      simp only [vals, BitVec.ofNat_add, BitVec.add_mul]
      ac_rfl
    · split
      · rfl
      · simp only [vals, ih]
        ac_rfl

theorem vals_fold (σ : Sub) (a b : List (Nat × Nat)) :
    vals σ (a.foldr (fun p t => ins p.1 p.2 t) b) = vals σ a + vals σ b := by
  induction a with
  | nil => simp [vals]
  | cons p t ih =>
    obtain ⟨j, q⟩ := p
    simp only [List.foldr_cons, vals_ins, ih, vals]
    ac_rfl

theorem Lin.val_add (σ : Sub) (a b : Lin) : (a.add b).val σ = a.val σ + b.val σ := by
  simp only [Lin.val, Lin.add, vals_fold, BitVec.ofNat_add]
  ac_rfl

theorem vals_scale (σ : Sub) (m : Nat) (l : List (Nat × Nat)) :
    vals σ (l.map fun p => (p.1, m * p.2)) = BitVec.ofNat 64 m * vals σ l := by
  induction l with
  | nil => simp [vals]
  | cons p t ih =>
    simp only [List.map_cons, vals, ih, BitVec.ofNat_mul, BitVec.mul_add, BitVec.mul_assoc]

theorem Lin.val_scale (σ : Sub) (m : Nat) (a : Lin) : (a.scale m).val σ = BitVec.ofNat 64 m * a.val σ := by
  simp only [Lin.val, Lin.scale, vals_scale, BitVec.ofNat_mul, BitVec.mul_add]

theorem minus1_mul (x : BitVec 64) : BitVec.ofNat 64 minus1 * x = -x := by
  apply BitVec.eq_of_toNat_eq
  have h : BitVec.ofNat 64 minus1 = -1#64 := by decide
  rw [h, BitVec.neg_mul, BitVec.one_mul]

theorem Lin.val_sub (σ : Sub) (a b : Lin) : (a.sub b).val σ = a.val σ - b.val σ := by
  rw [Lin.sub, Lin.val_add, Lin.val_scale, minus1_mul, BitVec.sub_eq_add_neg]

theorem Lin.val_atom (σ : Sub) (i : Nat) : (Lin.atom i).val σ = σ i := by
  simp [Lin.val, Lin.atom, vals]

theorem Lin.val_num (σ : Sub) (n : Nat) : (Lin.num n).val σ = BitVec.ofNat 64 n := by
  simp [Lin.val, Lin.num, vals]

theorem of64_ofNat_mod (w : Width) (k : Nat) : of64 w (BitVec.ofNat 64 (k % 2 ^ w.bits)) = of64 w (BitVec.ofNat 64 k) := by
  rw [of64_lit, of64_lit]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.mod_mod]

theorem vals_reduce (σ : Sub) (w : Width) (l : List (Nat × Nat)) : of64 w (vals σ (reduce w l)) = of64 w (vals σ l) := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨j, q⟩ := p
    unfold reduce
    dsimp only
    split
    · rename_i h
      have h1 := of64_ofNat_mod w q
      rw [h] at h1
      simp only [vals, of64_add, of64_mul, ih, ← h1]
      have h2 : of64 w (0#64) = 0#w.bits := by cases w <;> rfl
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, h2, BitVec.zero_mul, BitVec.zero_add]
    · simp only [vals, of64_add, of64_mul, ih, of64_ofNat_mod]

theorem Lin.val_norm (σ : Sub) (w : Width) (a : Lin) : of64 w ((a.norm w).val σ) = of64 w (a.val σ) := by
  simp only [Lin.val, Lin.norm, of64_add, vals_reduce, of64_ofNat_mod]

def nat (w : Width) (x : BitVec 64) : Nat := (of64 w x).toNat

theorem nat_lt (w : Width) (x : BitVec 64) : nat w x < 2 ^ w.bits := (of64 w x).isLt

theorem nat_w (x : BitVec 64) : nat .w x = x.toNat % 2 ^ 32 := by
  show (x.setWidth 32).toNat = _
  exact BitVec.toNat_setWidth _ _

theorem nat_x (x : BitVec 64) : nat .x x = x.toNat := rfl

theorem nat_eq (w : Width) (x : BitVec 64) : nat w x = x.toNat % 2 ^ w.bits := by
  cases w
  · exact nat_w x
  · exact (Nat.mod_eq_of_lt x.isLt).symm

theorem nat_norm (σ : Sub) (w : Width) (a : Lin) : nat w ((a.norm w).val σ) = nat w (a.val σ) := by
  unfold nat; rw [Lin.val_norm]

theorem nat_add (w : Width) (x y : BitVec 64) : nat w (x + y) = (nat w x + nat w y) % 2 ^ w.bits := by
  unfold nat; rw [of64_add, BitVec.toNat_add]

theorem nat_mul (w : Width) (x y : BitVec 64) : nat w (x * y) = nat w x * nat w y % 2 ^ w.bits := by
  unfold nat; rw [of64_mul, BitVec.toNat_mul]

theorem nat_ofNat (w : Width) (n : Nat) : nat w (BitVec.ofNat 64 n) = n % 2 ^ w.bits := by
  unfold nat; rw [of64_lit, BitVec.toNat_ofNat]

theorem nat_sub (w : Width) (x y : BitVec 64) : nat w (x - y) = (2 ^ w.bits - nat w y + nat w x) % 2 ^ w.bits := by
  unfold nat; rw [of64_sub, BitVec.toNat_sub]

theorem bits_cases (w : Width) : (w = .w ∧ w.bits = 32 ∧ 2 ^ w.bits = 4294967296) ∨ (w = .x ∧ w.bits = 64 ∧ 2 ^ w.bits = 18446744073709551616) := by
  cases w
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

structure Fact where
  w : Width
  l : Lin
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

def Fact.on (σ : Sub) (f : Fact) : Prop := f.lo ≤ nat f.w (f.l.val σ) ∧ nat f.w (f.l.val σ) ≤ f.hi

abbrev Rng := Nat × Nat

def Rng.has (r : Rng) (n : Nat) : Prop := r.1 ≤ n ∧ n ≤ r.2

def meet (a b : Rng) : Rng := (max a.1 b.1, min a.2 b.2)

theorem meet_has {a b : Rng} {n : Nat} (h1 : Rng.has a n) (h2 : Rng.has b n) : Rng.has (meet a b) n :=
  ⟨Nat.max_le.2 ⟨h1.1, h2.1⟩, Nat.le_min.2 ⟨h1.2, h2.2⟩⟩

def full (w : Width) : Rng := (0, 2 ^ w.bits - 1)

theorem full_has (w : Width) (x : BitVec 64) : Rng.has (full w) (nat w x) :=
  ⟨Nat.zero_le _, by have := nat_lt w x; show _ ≤ 2 ^ w.bits - 1; omega⟩

theorem full_lt {w : Width} {n : Nat} (h : n < 2 ^ w.bits) : Rng.has (full w) n :=
  ⟨Nat.zero_le _, by show _ ≤ 2 ^ w.bits - 1; omega⟩

def slide (w : Width) (r : Rng) (d : Nat) : Rng :=
  if r.2 + d < 2 ^ w.bits then (r.1 + d, r.2 + d)
  else if 2 ^ w.bits ≤ r.1 + d ∧ r.2 + d < 2 * 2 ^ w.bits then (r.1 + d - 2 ^ w.bits, r.2 + d - 2 ^ w.bits)
  else full w

theorem slide_has {w : Width} {r : Rng} {n : Nat} (d : Nat) (h : Rng.has r n) : Rng.has (slide w r d) ((n + d) % 2 ^ w.bits) := by
  unfold slide
  obtain ⟨h1, h2⟩ := h
  split
  · rename_i h3
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.add_le_add_right h1 d, Nat.add_le_add_right h2 d⟩
  · split
    · rename_i h3 h4
      have : (n + d) % 2 ^ w.bits = n + d - 2 ^ w.bits := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [this]
      exact ⟨Nat.sub_le_sub_right (Nat.add_le_add_right h1 d) _, Nat.sub_le_sub_right (Nat.add_le_add_right h2 d) _⟩
    · exact full_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

def use (M : List Nat) (w : Width) (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if f.w = w then
    if f.l.l = L.l then
      let d := (L.c + (2 ^ w.bits - f.l.c % 2 ^ w.bits)) % 2 ^ w.bits
      let r := meet r (slide w (f.lo, f.hi) d)
      if 1 ≤ f.lo ∧ r.1 = d then (d + 1, r.2) else r
    else if 1 ≤ f.lo ∧ M.any (fun v => decide ((L.scale v).norm w = f.l)) then meet r (1, 2 ^ w.bits - 1)
    else r
  else r

theorem use_has {M : List Nat} {w : Width} {L : Lin} {f : Fact} {r : Rng} {σ : Sub} (hf : f.on σ)
    (hr : Rng.has r (nat w (L.val σ))) : Rng.has (use M w L f r) (nat w (L.val σ)) := by
  unfold use
  split
  · rename_i hw
    subst hw
    split
    · rename_i hl
      have hf0 : Rng.has (f.lo, f.hi) (nat f.w (f.l.val σ)) := hf
      have hlt := nat_lt f.w (f.l.val σ)
      have h1 := slide_has (w := f.w) ((L.c + (2 ^ f.w.bits - f.l.c % 2 ^ f.w.bits)) % 2 ^ f.w.bits) (r := (f.lo, f.hi)) hf
      have h2 : (nat f.w (f.l.val σ) + (L.c + (2 ^ f.w.bits - f.l.c % 2 ^ f.w.bits)) % 2 ^ f.w.bits) % 2 ^ f.w.bits = nat f.w (L.val σ) := by
        simp only [Lin.val, hl, nat_add, nat_ofNat]
        have := Nat.mod_lt f.l.c (Nat.two_pow_pos f.w.bits)
        rcases bits_cases f.w with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> rw [h] at this ⊢ <;> omega
      have h0 := Nat.mod_lt (L.c + (2 ^ f.w.bits - f.l.c % 2 ^ f.w.bits)) (Nat.two_pow_pos f.w.bits)
      dsimp only
      generalize (L.c + (2 ^ f.w.bits - f.l.c % 2 ^ f.w.bits)) % 2 ^ f.w.bits = d at *
      rw [h2] at h1
      have h3 := meet_has hr h1
      split
      · rename_i hd
        refine ⟨?_, h3.2⟩
        have h4 : 1 ≤ nat f.w (f.l.val σ) := Nat.le_trans hd.1 hf0.1
        have h5 := h3.1
        rw [hd.2] at h5
        show d + 1 ≤ _
        rcases Nat.lt_or_ge (nat f.w (f.l.val σ) + d) (2 ^ f.w.bits) with h6 | h6
        · rw [Nat.mod_eq_of_lt h6] at h2; omega
        · rw [Nat.mod_eq_sub_mod h6, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · exact h3
    · split
      · rename_i h
        refine meet_has hr ⟨?_, (full_has f.w _).2⟩
        obtain ⟨h1, h2⟩ := h
        rw [List.any_eq_true] at h2
        obtain ⟨v, _, h2⟩ := h2
        rw [decide_eq_true_eq] at h2
        have h3 := hf.1
        rw [← h2, nat_norm, Lin.val_scale, nat_mul] at h3
        show 1 ≤ _
        rcases Nat.eq_zero_or_pos (nat f.w (L.val σ)) with h4 | h4
        · rw [h4, Nat.mul_zero, Nat.zero_mod] at h3; omega
        · exact h4
      · exact hr
  · exact hr

def uses (M : List Nat) (w : Width) (L : Lin) : List Fact → Rng → Rng
  | [], r => r
  | f :: t, r => uses M w L t (use M w L f r)

theorem uses_has {M : List Nat} {w : Width} {L : Lin} {σ : Sub} : ∀ {fs : List Fact} {r : Rng}, (∀ f ∈ fs, f.on σ) →
    Rng.has r (nat w (L.val σ)) → Rng.has (uses M w L fs r) (nat w (L.val σ))
  | [], _, _, hr => hr
  | f :: t, _, hf, hr => uses_has (fs := t) (fun g hg => hf g (List.mem_cons_of_mem _ hg)) (use_has (hf f List.mem_cons_self) hr)

end A64Safe
