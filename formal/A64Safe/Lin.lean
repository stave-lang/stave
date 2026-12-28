import A64Run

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

def shift0 (w : Width) (v : Nat) (L : Lin) (f : Fact) : Nat := f.l.c + (2 ^ w.bits - v * L.c % 2 ^ w.bits)

def edge (w : Width) (v k : Nat) (r : Rng) : Rng :=
  (if (v * r.1 + k) % 2 ^ w.bits = 0 then r.1 + 1 else r.1, if (v * r.2 + k) % 2 ^ w.bits = 0 then r.2 - 1 else r.2)

def grid (w : Width) (v k : Nat) (r : Rng) : Rng :=
  let g := 2 ^ w.bits / v
  if k % 2 ^ w.bits = 0 ∧ 1 ≤ v ∧ v * g = 2 ^ w.bits then ((r.1 + (g - 1)) / g * g, r.2 / g * g) else r

def use (M : List Nat) (w : Width) (L : Lin) (f : Fact) (r : Rng) : Rng :=
  if f.w = w then
    if f.l.l = L.l then
      let d := (L.c + (2 ^ w.bits - f.l.c % 2 ^ w.bits)) % 2 ^ w.bits
      let r := meet r (slide w (f.lo, f.hi) d)
      if 1 ≤ f.lo ∧ r.1 = d then (d + 1, r.2) else r
    else if 1 ≤ f.lo ∨ f.hi = 0 then match M.find? (fun v => decide (((L.scale v).norm w).l = f.l.l)) with
      | some v => if 1 ≤ f.lo then edge w v (shift0 w v L f) r else grid w v (shift0 w v L f) r
      | none => r
    else r
  else r

theorem scaled_val {w : Width} {v : Nat} {L : Lin} {f : Fact} {σ : Sub} (h : ((L.scale v).norm w).l = f.l.l) :
    nat w (f.l.val σ) = (v * nat w (L.val σ) + shift0 w v L f) % 2 ^ w.bits := by
  have h1 := nat_norm σ w (L.scale v)
  rw [Lin.val_scale, nat_mul, nat_ofNat, Nat.mod_mul_mod] at h1
  have h2 : ((L.scale v).norm w).c = v * L.c % 2 ^ w.bits := rfl
  simp only [Lin.val, nat_add, nat_ofNat, h, h2, Nat.mod_mod] at h1
  simp only [Lin.val, nat_add, nat_ofNat, shift0] at h1 ⊢
  have h3 := Nat.mod_lt (v * L.c) (Nat.two_pow_pos w.bits)
  generalize v * L.c % 2 ^ w.bits = c1 at *
  generalize nat w (vals σ f.l.l) = S at *
  generalize v * ((L.c % 2 ^ w.bits + nat w (vals σ L.l)) % 2 ^ w.bits) = X at *
  rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at h1 h3 ⊢ <;> omega

theorem edge_has {w : Width} {v k n : Nat} {r : Rng} (hr : Rng.has r n) (h : (v * n + k) % 2 ^ w.bits ≠ 0) : Rng.has (edge w v k r) n := by
  obtain ⟨h1, h2⟩ := hr
  unfold edge
  refine ⟨?_, ?_⟩
  · dsimp only
    split
    · rename_i h3
      rcases Nat.lt_or_ge r.1 n with h4 | h4
      · exact h4
      · have : r.1 = n := Nat.le_antisymm h1 h4
        rw [this] at h3; exact absurd h3 h
    · exact h1
  · dsimp only
    split
    · rename_i h3
      rcases Nat.lt_or_ge n r.2 with h4 | h4
      · exact Nat.le_sub_one_of_lt h4
      · have : r.2 = n := Nat.le_antisymm h4 h2
        rw [this] at h3; exact absurd h3 h
    · exact h2

theorem grid_has {w : Width} {v k n : Nat} {r : Rng} (hr : Rng.has r n) (h : (v * n + k) % 2 ^ w.bits = 0) : Rng.has (grid w v k r) n := by
  obtain ⟨h1, h2⟩ := hr
  unfold grid
  dsimp only
  split
  · rename_i hc
    obtain ⟨c1, c2, c3⟩ := hc
    generalize 2 ^ w.bits / v = g at *
    have h4 : v * n % (v * g) = 0 := by
      rw [c3]
      have := Nat.add_mod (v * n) k (2 ^ w.bits)
      rw [h, c1, Nat.add_zero, Nat.mod_mod] at this
      exact this.symm
    rw [Nat.mul_mod_mul_left] at h4
    have h5 : n % g = 0 := by
      rcases Nat.mul_eq_zero.1 h4 with h | h
      · omega
      · exact h
    have hg : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h | h
      · rw [h, Nat.mul_zero] at c3; exact absurd c3.symm (Nat.ne_of_gt (Nat.two_pow_pos _))
      · exact h
    have h6 : n / g * g = n := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h5)
    refine ⟨?_, ?_⟩
    · show (r.1 + (g - 1)) / g * g ≤ n
      have h7 : (r.1 + (g - 1)) / g ≤ n / g := by
        have h8 : r.1 + (g - 1) < (n / g + 1) * g := by rw [Nat.add_mul, h6, Nat.one_mul]; omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h8))
      have h9 := Nat.mul_le_mul_right g h7
      rw [h6] at h9
      exact h9
    · show n ≤ r.2 / g * g
      have h9 := Nat.mul_le_mul_right g (Nat.div_le_div_right (c := g) h2)
      rw [h6] at h9
      exact h9
  · exact ⟨h1, h2⟩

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
      · split
        · rename_i v hv
          have h1 := List.find?_some hv
          rw [decide_eq_true_eq] at h1
          have h2 := scaled_val (σ := σ) h1
          split
          · rename_i hl
            exact edge_has hr (by have := hf.1; rw [h2] at this; omega)
          · rename_i hc hl
            exact grid_has hr (by have := hf.2; rw [h2] at this; omega)
        · exact hr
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
