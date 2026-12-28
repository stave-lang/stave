import A64Safe.Lin

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

structure AV where
  w : Width
  l : Lin
  r : Rng
  deriving DecidableEq, Repr

structure AE where
  l : Option Lin
  r : Rng
  deriving DecidableEq, Repr

structure Abs where
  vs : List (Nat × AV)
  fs : List Fact
  z : Nat
  ds : List (Nat × Width × E)
  up : List (Nat × Lin)
  lt : List (Width × Lin × Lin) := []
  le : List (Width × Lin × Lin) := []
  bit : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

def sig (ρ : Env) : Sub := fun i => (ρ i).at64

def Bits (p : Nat × Nat) (v : Nat) : Prop := ∀ j, (p.1.testBit j = true → v.testBit j = true) ∧ (v.testBit j = true → p.2.testBit j = true)

def AV.on (ρ : Env) (i : Nat) (v : AV) : Prop :=
  sig ρ i = zx v.w (of64 v.w (v.l.val (sig ρ))) ∧ Rng.has v.r (sig ρ i).toNat

structure Abs.on (A : Abs) (ρ : Env) (m : Mem) : Prop where
  vs : ∀ p ∈ A.vs, p.2.on ρ p.1
  fs : ∀ f ∈ A.fs, f.on (sig ρ)
  z : ∀ j, A.z.testBit j = true → (m (BitVec.ofNat 64 j)).isSome = true
  ds : ∀ p ∈ A.ds, ρ p.1 = Val.mk p.2.1 (p.2.2.ev ρ p.2.1)
  up : ∀ p ∈ A.up, ∀ j, p.1 ≤ j → j < p.1 + nat .x (p.2.val (sig ρ)) → (m (BitVec.ofNat 64 j)).isSome = true
  lt : ∀ p ∈ A.lt, nat p.1 (p.2.1.val (sig ρ)) = 0 ∨ nat p.1 (p.2.1.val (sig ρ)) < nat p.1 (p.2.2.val (sig ρ))
  le : ∀ p ∈ A.le, nat p.1 (p.2.1.val (sig ρ)) ≤ nat p.1 (p.2.2.val (sig ρ))
  bit : ∀ p ∈ A.bit, Bits p.2 (sig ρ p.1).toNat

def AE.on (ρ : Env) (w : Width) (a : AE) (v : BitVec w.bits) : Prop :=
  (∀ L, a.l = some L → v = of64 w (L.val (sig ρ))) ∧ Rng.has a.r v.toNat

def getV : List (Nat × AV) → Nat → Option AV
  | [], _ => none
  | (j, v) :: t, i => if j = i then some v else getV t i

theorem getV_mem {i : Nat} {v : AV} : ∀ {l : List (Nat × AV)}, getV l i = some v → (i, v) ∈ l
  | (j, u) :: t, h => by
    unfold getV at h
    split at h
    · rename_i e; cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (getV_mem h)

variable (M : List Nat)

def AV.rng (fs : List Fact) (i : Nat) (v : AV) : Rng :=
  let r := uses M .x (Lin.atom i) fs (uses M v.w v.l fs v.r)
  if v.w = .x ∧ r.2 < 2 ^ 32 then uses M .w (v.l.norm .w) fs r else r

theorem AV.rng_has {M : List Nat} {fs : List Fact} {i : Nat} {v : AV} {ρ : Env} (hf : ∀ f ∈ fs, f.on (sig ρ)) (h : v.on ρ i) :
    Rng.has (v.rng M fs i) (sig ρ i).toNat := by
  have h1 : nat v.w (v.l.val (sig ρ)) = (sig ρ i).toNat := by
    have := congrArg BitVec.toNat h.1
    rw [zx_toNat] at this
    exact this.symm
  have h2 : nat .x ((Lin.atom i).val (sig ρ)) = (sig ρ i).toNat := by rw [Lin.val_atom]; rfl
  have h3 := uses_has (M := M) (w := v.w) (L := v.l) hf (r := v.r) (by rw [h1]; exact h.2)
  rw [h1, ← h2] at h3
  have h4 := uses_has (M := M) (w := .x) (L := Lin.atom i) hf h3
  rw [h2] at h4
  unfold AV.rng
  dsimp only
  split
  · rename_i hc
    have h5 : nat .w ((v.l.norm .w).val (sig ρ)) = (sig ρ i).toNat := by
      rw [hc.1] at h1
      rw [nat_norm, nat_w, ← nat_x, h1]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h4.2 hc.2)
    have h6 := uses_has (M := M) (w := .w) (L := v.l.norm .w) hf (by rw [h5]; exact h4)
    rwa [h5] at h6
  · exact h4

def cap (k w : Width) : Nat := match k, w with
  | .x, .x => 2 ^ 64
  | _, _ => 2 ^ 32

def root (A : Abs) (L : Lin) (i : Nat) : Lin := match L with
  | ⟨c, [(j, 1)]⟩ => match getV A.vs j with
    | some u =>
      let r := u.rng M A.fs j
      if r.2 + c < 2 ^ 32 then ⟨c, [(j, 1)]⟩
      else if c < 2 ^ 32 ∧ r.2 < 2 ^ 32 ∧ 2 ^ 32 ≤ r.1 + c then ⟨c + (2 ^ 64 - 2 ^ 32), [(j, 1)]⟩
      else .atom i
    | none => .atom i
  | _ => .atom i

theorem root_val {A : Abs} {ρ : Env} {m : Mem} {i : Nat} {v : AV} (h : A.on ρ m) (h1 : v.on ρ i) (hw : v.w ≠ .x) :
    (root M A v.l i).val (sig ρ) = sig ρ i := by
  obtain ⟨w, L, r⟩ := v
  replace h1 := h1.1
  dsimp only at h1 hw ⊢
  cases w with
  | x => exact absurd rfl hw
  | w =>
    have one (c j : Nat) : (⟨c, [(j, 1)]⟩ : Lin).val (sig ρ) = BitVec.ofNat 64 c + sig ρ j := by simp [Lin.val, vals]
    unfold root
    split
    · rename_i c j
      rw [one] at h1
      have h4 : sig ρ i = ((BitVec.ofNat 64 c + sig ρ j).setWidth 32).setWidth 64 := h1
      split
      · rename_i u hu
        have h3 := AV.rng_has (M := M) h.fs (h.vs _ (getV_mem hu))
        dsimp only
        generalize AV.rng M A.fs j u = r at h3
        obtain ⟨h5, h6⟩ := h3
        dsimp only at h5 h6
        split
        · rename_i h2
          rw [one, h4]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        · split
          · rename_i h2
            obtain ⟨h7, h8, h9⟩ := h2
            rw [one, h4]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          · exact Lin.val_atom _ _
      · exact Lin.val_atom _ _
    · exact Lin.val_atom _ _

def varA (A : Abs) (k : Width) (i : Nat) (w : Width) : AE :=
  match getV A.vs i with
  | none => ⟨none, full w⟩
  | some v =>
    let r := v.rng M A.fs i
    ⟨if w = .w then some v.l else if k = .x ∨ r.2 < 2 ^ 32 then some (if v.w = .x then v.l else root M A v.l i) else none,
      if r.2 < cap k w then r else (0, cap k w - 1)⟩

theorem ev_var_w (ρ : Env) (k : Width) (i : Nat) : (E.var k i).ev ρ .w = (sig ρ i).setWidth 32 := by
  have h : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => of64_zx .w v
  cases k <;> simp only [E.ev, sig] <;> cases ρ i <;> simp only [Val.at32, Val.at64, of32, of64, h] <;> rfl

theorem ev_var_x (ρ : Env) (i : Nat) : (E.var .x i).ev ρ .x = sig ρ i := rfl

theorem ev_var_wx (ρ : Env) (i : Nat) : (E.var .w i).ev ρ .x = ((sig ρ i).setWidth 32).setWidth 64 := by
  have h : ∀ v : BitVec 32, (v.setWidth 64).setWidth 32 = v := fun v => of64_zx .w v
  simp only [E.ev, sig]
  cases ρ i <;> simp only [Val.at32, Val.at64, of32, h] <;> rfl

theorem varA_on {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (k : Width) (i : Nat) (w : Width) :
    (varA M A k i w).on ρ w ((E.var k i).ev ρ w) := by
  unfold varA
  split
  · exact ⟨fun L e => (by cases e), full_lt (BitVec.isLt _)⟩
  · rename_i v hv
    have h1 := h.vs _ (getV_mem hv)
    have h2 := AV.rng_has (M := M) h.fs h1
    dsimp only at h1 h2 ⊢
    generalize AV.rng M A.fs i v = r at h2
    have hx : (sig ρ i).toNat < 2 ^ 64 := (sig ρ i).isLt
    have cut : ((sig ρ i).setWidth 32).toNat = (sig ρ i).toNat % 2 ^ 32 := BitVec.toNat_setWidth _ _
    have cut' : (((sig ρ i).setWidth 32).setWidth 64).toNat = (sig ρ i).toNat % 2 ^ 32 := by
      rw [BitVec.toNat_setWidth, cut]; omega
    cases w with
    | w =>
      rw [ev_var_w]
      refine ⟨fun L e => ?_, ?_⟩
      · rw [ite_eq_left rfl] at e
        cases e
        have h3 := congrArg (of64 .w) h1.1
        refine Eq.trans (show _ = of64 .w (sig ρ i) from rfl) (h3.trans ?_)
        cases hw : v.w
        · exact of64_zx .w _
        · rfl
      · show Rng.has (if r.2 < cap k .w then r else (0, cap k .w - 1)) ((sig ρ i).setWidth 32).toNat
        rw [cut]
        have hc : cap k .w = 2 ^ 32 := by cases k <;> rfl
        rw [hc]
        split
        · rename_i h4
          rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2.2 h4)]
          exact h2
        · exact ⟨Nat.zero_le _, by show _ ≤ 2 ^ 32 - 1; omega⟩
    | x =>
      have hw : (Width.x = Width.w) = False := by simp
      simp only [hw, ite_false]
      have at_ : sig ρ i = of64 .x ((if v.w = .x then v.l else root M A v.l i).val (sig ρ)) := by
        split
        · rename_i hv; have := h1.1; rw [hv] at this; exact this
        · rename_i hv; rw [root_val M h h1 hv]; rfl
      cases k with
      | x =>
        rw [ev_var_x]
        refine ⟨fun L e => ?_, ?_⟩
        · simp only [true_or, ite_true] at e
          cases e
          exact at_
        · show Rng.has (if r.2 < 2 ^ 64 then r else (0, 2 ^ 64 - 1)) _
          split
          · exact h2
          · exact ⟨Nat.zero_le _, Nat.le_sub_one_of_lt hx⟩
      | w =>
        rw [ev_var_wx]
        have hk : (Width.w = Width.x) = False := by simp
        simp only [hk, false_or]
        refine ⟨fun L e => ?_, ?_⟩
        · split at e
          · rename_i h4
            cases e
            refine Eq.trans ?_ at_
            apply BitVec.eq_of_toNat_eq
            refine cut'.trans ?_
            exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2.2 h4)
          · cases e
        · show Rng.has (if r.2 < 2 ^ 32 then r else (0, 2 ^ 32 - 1)) (((sig ρ i).setWidth 32).setWidth 64).toNat
          rw [cut']
          split
          · rename_i h4
            rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2.2 h4)]
            exact h2
          · exact ⟨Nat.zero_le _, by show _ ≤ 2 ^ 32 - 1; omega⟩

def isNum (a : AE) : Option Nat :=
  if a.r.1 = a.r.2 then some a.r.1 else none

def top2 (n : Nat) : Nat := if n = 0 then 0 else 2 ^ (n.log2 + 1) - 1

def binR (w : Width) (o : Bin) (a b : Rng) : Rng :=
  let B := 2 ^ w.bits
  match o with
  | .add => if a.2 + b.2 < B then (a.1 + b.1, a.2 + b.2)
    else if B ≤ a.1 + b.1 then (a.1 + b.1 - B, a.2 + b.2 - B) else full w
  | .sub => if b.2 ≤ a.1 then (a.1 - b.2, a.2 - b.1)
    else if a.2 < b.1 ∧ b.2 ≤ B then (a.1 + (B - b.2), a.2 + (B - b.1)) else full w
  | .mul => if a.2 * b.2 < B then (a.1 * b.1, a.2 * b.2) else full w
  | .and => (0, min a.2 b.2)
  | .or => (max a.1 b.1, top2 (max a.2 b.2))
  | .xor => (0, top2 (max a.2 b.2))
  | .udiv => if 1 ≤ b.1 then (a.1 / b.2, a.2 / b.1) else (0, a.2)
  | .shr => if b.2 < w.bits then (a.1 / 2 ^ b.2, a.2 / 2 ^ b.1) else (0, a.2)
  | .sdiv => if a.2 < B / 2 ∧ b.2 < B / 2 then (0, a.2) else full w
  | _ => full w

theorem lt_top2 {x n : Nat} (h : x ≤ n) : x ≤ top2 n := by
  unfold top2
  split
  · omega
  · have := Nat.lt_log2_self (n := n)
    omega

theorem top2_lt (n : Nat) : top2 n = 0 ∧ n = 0 ∨ n < 2 ^ (n.log2 + 1) ∧ top2 n = 2 ^ (n.log2 + 1) - 1 := by
  unfold top2
  split
  · rename_i h; exact .inl ⟨rfl, h⟩
  · exact .inr ⟨Nat.lt_log2_self, rfl⟩

theorem binR_has (w : Width) (o : Bin) {a b : Rng} {x y : BitVec w.bits} (hx : Rng.has a x.toNat) (hy : Rng.has b y.toNat) :
    Rng.has (binR w o a b) (evBin o x y).toNat := by
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have hxl := x.isLt
  have hyl := y.isLt
  have pos := Nat.two_pow_pos w.bits
  cases o with
  | add =>
    simp only [binR, evBin]
    split
    · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact ⟨by show _ + _ ≤ _; omega, by show _ ≤ _ + _; omega⟩
    · split
      · rw [BitVec.toNat_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        exact ⟨by show _ + _ - _ ≤ _; omega, by show _ ≤ _ + _ - _; omega⟩
      · exact full_lt (BitVec.isLt _)
  | sub =>
    simp only [binR, evBin]
    split
    · rw [BitVec.toNat_sub, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      exact ⟨by show _ - _ ≤ _; omega, by show _ ≤ _ - _; omega⟩
    · split
      · rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by show _ + (_ - _) ≤ _; omega, by show _ ≤ _ + (_ - _); omega⟩
      · exact full_lt (BitVec.isLt _)
  | mul =>
    simp only [binR, evBin]
    split
    · have h1 := Nat.mul_le_mul x2 y2
      have h2 := Nat.mul_le_mul x1 y1
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
      exact ⟨h2, h1⟩
    · exact full_lt (BitVec.isLt _)
  | and =>
    simp only [binR, evBin, BitVec.toNat_and]
    exact ⟨Nat.zero_le _, Nat.le_min.2 ⟨Nat.le_trans Nat.and_le_left x2, Nat.le_trans Nat.and_le_right y2⟩⟩
  | or =>
    simp only [binR, evBin, BitVec.toNat_or]
    refine ⟨Nat.max_le.2 ⟨Nat.le_trans x1 Nat.left_le_or, Nat.le_trans y1 Nat.right_le_or⟩, ?_⟩
    rcases top2_lt (max a.2 b.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : x.toNat = 0 := by omega
      have : y.toNat = 0 := by omega
      simp [*]
    · show _ ≤ top2 _
      rw [h2]
      have := Nat.or_lt_two_pow (x := x.toNat) (y := y.toNat) (n := (max a.2 b.2).log2 + 1) (by omega) (by omega)
      omega
  | xor =>
    simp only [binR, evBin, BitVec.toNat_xor]
    refine ⟨Nat.zero_le _, ?_⟩
    rcases top2_lt (max a.2 b.2) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : x.toNat = 0 := by omega
      have : y.toNat = 0 := by omega
      simp [*]
    · show _ ≤ top2 _
      rw [h2]
      have := Nat.xor_lt_two_pow (x := x.toNat) (y := y.toNat) (n := (max a.2 b.2).log2 + 1) (by omega) (by omega)
      omega
  | udiv =>
    simp only [binR, evBin, BitVec.toNat_udiv]
    split
    · rename_i h
      refine ⟨Nat.le_trans (Nat.div_le_div_right x1) (Nat.div_le_div_left y2 (by omega)), ?_⟩
      exact Nat.le_trans (Nat.div_le_div_right x2) (Nat.div_le_div_left y1 (by omega))
    · exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) x2⟩
  | shr =>
    simp only [binR, evBin, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt y2 h)]
      refine ⟨Nat.le_trans (Nat.div_le_div_right x1) (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) y2) (Nat.two_pow_pos _)), ?_⟩
      exact Nat.le_trans (Nat.div_le_div_right x2) (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) y1) (Nat.two_pow_pos _))
    · exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) x2⟩
  | sdiv =>
    simp only [binR, evBin]
    split
    · rename_i h
      refine ⟨Nat.zero_le _, ?_⟩
      have h2 : 2 ^ w.bits / 2 * 2 = 2 ^ w.bits := by rcases bits_cases w with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e]
      have e1 : x.toInt = x.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      have e2 : y.toInt = y.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
      unfold sdiv
      split
      · simp
      · rw [e1, e2, ← Int.ofNat_tdiv]
        have h3 : x.toNat / y.toNat ≤ x.toNat := Nat.div_le_self _ _
        rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact Nat.le_trans h3 x2
    · exact full_lt (BitVec.isLt _)
  | shl => exact full_lt (BitVec.isLt _)
  | sar => exact full_lt (BitVec.isLt _)
  | ror => exact full_lt (BitVec.isLt _)

def fine (w : Width) (fs : List Fact) (l : Option Lin) (r : Rng) : AE :=
  match l with
  | none => ⟨none, r⟩
  | some L => let L := L.norm w; ⟨some L, uses M w L fs r⟩

theorem fine_on {w : Width} {fs : List Fact} {l : Option Lin} {r : Rng} {ρ : Env} {v : BitVec w.bits} (hf : ∀ f ∈ fs, f.on (sig ρ))
    (h : AE.on ρ w ⟨l, r⟩ v) : (fine M w fs l r).on ρ w v := by
  unfold fine
  split
  · exact h
  · rename_i L
    have h1 : v = of64 w ((L.norm w).val (sig ρ)) := (h.1 L rfl).trans (Lin.val_norm _ _ _).symm
    refine ⟨fun L' e => by cases e; exact h1, ?_⟩
    have h2 := h.2
    rw [h1] at h2 ⊢
    exact uses_has hf h2

def binL (o : Bin) (a b : AE) : Option Lin :=
  match o, a.l, b.l with
  | .add, some x, some y => some (x.add y)
  | .sub, some x, some y => some (x.sub y)
  | .mul, x, y => match isNum a, isNum b with
    | some n, some k => some (.num (n * k))
    | some n, _ => y.map (Lin.scale n)
    | _, some n => x.map (Lin.scale n)
    | _, _ => none
  | .and, some x, _ => match isNum b with
    | some n => if n + 1 = 2 ^ (n + 1).log2 ∧ a.r.2 ≤ n then some x else none
    | none => none
  | _, _, _ => none

def apart (o : Bin) (a b : E) (x y : AE) : Option Lin :=
  if o = .or ∨ o = .xor then
    match a, b with
    | _, .shi .lsl _ k => if x.r.2 < 2 ^ k then x.l.bind fun p => y.l.map fun q => p.add q else none
    | .shi .lsl _ k, _ => if y.r.2 < 2 ^ k then x.l.bind fun p => y.l.map fun q => p.add q else none
    | _, _ => none
  else none

def fold2 (w : Width) (o : Bin) (x y : AE) (e : AE) : AE :=
  match isNum x, isNum y with
  | some n, some k => let v := (evBin o (BitVec.ofNat w.bits n) (BitVec.ofNat w.bits k)).toNat; ⟨some (.num v), (v, v)⟩
  | _, _ => e

def shiR (w : Width) (o : ShiftKind) (r : Rng) (k : Nat) : Rng :=
  match o with
  | .lsl => if r.2 * 2 ^ k < 2 ^ w.bits then (r.1 * 2 ^ k, r.2 * 2 ^ k) else full w
  | .lsr => (r.1 / 2 ^ k, r.2 / 2 ^ k)
  | .asr => if r.2 < 2 ^ w.bits / 2 then (r.1 / 2 ^ k, r.2 / 2 ^ k) else full w
  | .ror => full w

theorem clzLoop_go_le (v : BitVec 64) (bits : Nat) : ∀ k i acc, bits - i ≤ k → i ≤ bits →
    A64.clzLoop.go v bits i acc ≤ acc + (bits - i)
  | 0, i, acc, h, _ => by
    unfold A64.clzLoop.go
    have : i ≥ bits := by omega
    simp [this]
  | k + 1, i, acc, h, hi => by
    unfold A64.clzLoop.go
    split
    · omega
    · split
      · omega
      · have ih := clzLoop_go_le v bits k (i + 1) (acc + 1) (by omega) (by omega)
        omega

theorem clzLoop_le (v : BitVec 64) (bits : Nat) : A64.clzLoop v bits ≤ bits := by
  have h := clzLoop_go_le v bits bits 0 0 (by omega) (by omega)
  simpa [A64.clzLoop] using h

theorem clzLoop_go_lt (v : BitVec 64) (bits j : Nat) (hj : j < bits) (hb : v.getLsbD j = true) :
    ∀ k i acc, bits - i ≤ k → i ≤ bits - 1 - j →
    A64.clzLoop.go v bits i acc < acc + (bits - i)
  | 0, i, acc, h, hi => by omega
  | k + 1, i, acc, h, hi => by
    unfold A64.clzLoop.go
    have hlt : ¬ i ≥ bits := by omega
    simp only [hlt, ite_false]
    by_cases he : i = bits - 1 - j
    · have : bits - 1 - i = j := by omega
      simp only [this, hb, ite_true]
      omega
    · split
      · omega
      · have ih := clzLoop_go_lt v bits j hj hb k (i + 1) (acc + 1) (by omega) (by omega)
        omega

theorem clz_bound (w : Width) (x : BitVec w.bits) :
    (evBit .clz w x).toNat ≤ w.bits ∧ (0 < x.toNat → (evBit .clz w x).toNat ≤ w.bits - 1) := by
  have hval : (evBit .clz w x).toNat = A64.clzLoop (zx w x) w.bits := by
    cases w
    · have hle := clzLoop_le (x.setWidth 64) 32
      show ((BitVec.ofNat 64 (A64.clzLoop (x.setWidth 64) 32)).setWidth 32).toNat = A64.clzLoop (x.setWidth 64) 32
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · have hle := clzLoop_le x 64
      show (BitVec.ofNat 64 (A64.clzLoop x 64)).toNat = A64.clzLoop x 64
      simp only [BitVec.toNat_ofNat]
      omega
  rw [hval]
  refine ⟨clzLoop_le _ _, fun hpos => ?_⟩
  have hex : ∃ j, j < w.bits ∧ (zx w x).getLsbD j = true := by
    apply Classical.byContradiction
    intro hall
    have hx0 : x = 0#w.bits := by
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [BitVec.getLsbD_zero]
      cases hg : x.getLsbD j
      · rfl
      · exfalso
        apply hall
        refine ⟨j, hj, ?_⟩
        cases w
        · show (x.setWidth 64).getLsbD j = true
          rw [BitVec.getLsbD_setWidth]
          have hj' : j < 64 := by change j < 32 at hj; omega
          simp [hj', hg]
        · exact hg
    subst hx0
    simp at hpos
  obtain ⟨j, hj, hb⟩ := hex
  have hlt := clzLoop_go_lt (zx w x) w.bits j hj hb w.bits 0 0 (by omega) (by omega)
  change A64.clzLoop (zx w x) w.bits < 0 + (w.bits - 0) at hlt
  omega

def ae (A : Abs) : E → Width → AE
  | .lit n, w => ⟨some (.num (n % 2 ^ w.bits)), (n % 2 ^ w.bits, n % 2 ^ w.bits)⟩
  | .var k i, w => varA M A k i w
  | .bin o a b, w =>
    let x := ae A a w
    let y := ae A b w
    fold2 w o x y (fine M w A.fs ((binL o x y).or (apart o a b x y)) (binR w o x.r y.r))
  | .shi o a k, w =>
    let x := ae A a w
    fine M w A.fs (if o = .lsl then x.l.map (Lin.scale (2 ^ k)) else none) (shiR w o x.r k)
  | .not a, w =>
    let x := ae A a w
    ⟨none, if x.r.2 < 2 ^ w.bits then (2 ^ w.bits - 1 - x.r.2, 2 ^ w.bits - 1 - x.r.1) else full w⟩
  | .low (.var _ i), w => varA M A .w i w
  | .low a, w => let x := ae A a .w; ⟨if w = .w then x.l else none, x.r⟩
  | .sx a, w => let x := ae A a .w; if x.r.2 < 2 ^ 31 then ⟨none, x.r⟩ else ⟨none, full w⟩
  | .mulh false a b, w =>
    let x := ae A a .x
    let y := ae A b .x
    let r := (x.r.1 * y.r.1 / 2 ^ 64, x.r.2 * y.r.2 / 2 ^ 64)
    ⟨none, if r.2 < 2 ^ w.bits then r else full w⟩
  | .mulh true _ _, w => ⟨none, full w⟩
  | .bit op a, w =>
    let x := ae A a w
    match isNum x with
    | some n => let v := (evBit op w (BitVec.ofNat w.bits n)).toNat; ⟨some (.num v), (v, v)⟩
    | none =>
      match op with
      | .clz => ⟨none, (0, if 0 < x.r.1 then w.bits - 1 else w.bits)⟩
      | _ => ⟨none, full w⟩

theorem num_eq {a : AE} {n : Nat} {w : Width} {ρ : Env} {v : BitVec w.bits} (h : isNum a = some n) (hv : a.on ρ w v) :
    v = BitVec.ofNat w.bits n := by
  unfold isNum at h
  split at h
  · rename_i e
    cases h
    have h1 := hv.2.1
    have h2 := hv.2.2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := v.isLt; omega)]
    omega
  · cases h

theorem binL_on {o : Bin} {a b : AE} {w : Width} {ρ : Env} {x y : BitVec w.bits} (ha : a.on ρ w x) (hb : b.on ρ w y) {L : Lin}
    (h : binL o a b = some L) : evBin o x y = of64 w (L.val (sig ρ)) := by
  unfold binL at h
  split at h
  · rename_i p q e1 e2
    cases h
    rw [Lin.val_add, of64_add, ← ha.1 _ e1, ← hb.1 _ e2]; rfl
  · rename_i p q e1 e2
    cases h
    rw [Lin.val_sub, of64_sub, ← ha.1 _ e1, ← hb.1 _ e2]; rfl
  · split at h
    · rename_i n k h1 h2
      cases h
      rw [num_eq h1 ha, num_eq h2 hb, Lin.val_num, of64_lit, BitVec.ofNat_mul]; rfl
    · rename_i n h1 h2
      rw [Option.map_eq_some_iff] at h
      obtain ⟨L', e, rfl⟩ := h
      rw [num_eq h1 ha, Lin.val_scale, of64_mul, of64_lit, ← hb.1 _ e]; rfl
    · rename_i n h1 h2
      rw [Option.map_eq_some_iff] at h
      obtain ⟨L', e, rfl⟩ := h
      rw [num_eq h1 hb, Lin.val_scale, of64_mul, of64_lit, ← ha.1 _ e, BitVec.mul_comm]; rfl
    · cases h
  · rename_i p e1
    split at h
    · rename_i n h1
      split at h
      · rename_i hn
        cases h
        rw [← ha.1 _ e1]
        apply BitVec.eq_of_toNat_eq
        have h2 : y.toNat = n := by
          have h3 := num_eq h1 hb
          have h4 := hb.2.1
          have h5 := hb.2.2
          unfold isNum at h1
          split at h1
          · cases h1; omega
          · cases h1
        show (x &&& y).toNat = x.toNat
        have h6 : n = 2 ^ (n + 1).log2 - 1 := by omega
        rw [BitVec.toNat_and, h2, h6, Nat.and_two_pow_sub_one_eq_mod, ← hn.1]
        have := ha.2.2
        exact Nat.mod_eq_of_lt (by omega)
      · cases h
    · cases h
  · cases h

theorem fold2_on {w : Width} {o : Bin} {x y e : AE} {ρ : Env} {a b : BitVec w.bits} (hx : x.on ρ w a) (hy : y.on ρ w b)
    (he : e.on ρ w (evBin o a b)) : (fold2 w o x y e).on ρ w (evBin o a b) := by
  unfold fold2
  split
  · rename_i n k h1 h2
    rw [num_eq h1 hx, num_eq h2 hy]
    refine ⟨fun L h => ?_, Nat.le_refl _, Nat.le_refl _⟩
    cases h
    rw [Lin.val_num, of64_lit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact he

theorem apart_bits {n : Nat} {x y : BitVec n} {k : Nat} (hx : x.toNat < 2 ^ k) (hy : ∀ j, j < k → y.toNat.testBit j = false) :
    x ||| y = x + y ∧ x ^^^ y = x + y := by
  have h0 : x &&& y = 0#n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    rcases Nat.lt_or_ge i k with h | h
    · have : y.getLsbD i = false := hy i h
      rw [this, Bool.and_false]
    · have : x.getLsbD i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))
      rw [this, Bool.false_and]
  have h1 : x + y = x ||| y := (BitVec.add_eq_or_of_and_eq_zero x y h0)
  refine ⟨h1.symm, ?_⟩
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h2 : (x &&& y).getLsbD i = false := by rw [h0]; exact BitVec.getLsbD_zero
  rw [BitVec.getLsbD_and] at h2
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i <;> simp_all

theorem lsl_low {n : Nat} (y : BitVec n) (k j : Nat) (h : j < k) : (y <<< k).toNat.testBit j = false := by
  show (y <<< k).getLsbD j = false
  rw [BitVec.getLsbD_shiftLeft]
  simp [h]

theorem apart_on {o : Bin} {a b : E} {x y : AE} {w : Width} {ρ : Env} (ha : x.on ρ w (a.ev ρ w)) (hb : y.on ρ w (b.ev ρ w)) {L : Lin}
    (h : apart o a b x y = some L) : evBin o (a.ev ρ w) (b.ev ρ w) = of64 w (L.val (sig ρ)) := by
  have key : ∀ L, (x.l.bind fun p => y.l.map fun q => p.add q) = some L → a.ev ρ w + b.ev ρ w = of64 w (L.val (sig ρ)) := by
    intro L h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨p, h1, h2⟩ := h
    rw [Option.map_eq_some_iff] at h2
    obtain ⟨q, h2, rfl⟩ := h2
    rw [Lin.val_add, of64_add, ← ha.1 _ h1, ← hb.1 _ h2]
  unfold apart at h
  split at h
  · rename_i ho
    split at h
    · rename_i c k
      split at h
      · rename_i hk
        have h1 := apart_bits (Nat.lt_of_le_of_lt ha.2.2 hk) (fun j hj => lsl_low (c.ev ρ w) k j hj)
        have h2 := key L h
        rcases ho with rfl | rfl
        · exact h1.1.trans h2
        · exact h1.2.trans h2
      · cases h
    · rename_i c k _
      split at h
      · rename_i hk
        have h1 := apart_bits (Nat.lt_of_le_of_lt hb.2.2 hk) (fun j hj => lsl_low (c.ev ρ w) k j hj)
        have h2 := key L h
        rcases ho with rfl | rfl
        · exact (BitVec.or_comm _ _).trans (h1.1.trans ((BitVec.add_comm _ _).trans h2))
        · exact (BitVec.xor_comm _ _).trans (h1.2.trans ((BitVec.add_comm _ _).trans h2))
      · cases h
    · cases h
  · cases h

theorem shiR_has (w : Width) (o : ShiftKind) (k : Nat) {r : Rng} {x : BitVec w.bits} (h : Rng.has r x.toNat) :
    Rng.has (shiR w o r k) (evShi o x k).toNat := by
  obtain ⟨h1, h2⟩ := h
  cases o with
  | lsl =>
    simp only [shiR, evShi]
    split
    · have h3 := Nat.mul_le_mul_right (2 ^ k) h2
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.mul_le_mul_right _ h1, h3⟩
    · exact full_lt (BitVec.isLt _)
  | lsr =>
    simp only [shiR, evShi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
  | asr =>
    simp only [shiR, evShi]
    split
    · have e : x.msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]
        omega
      rw [BitVec.sshiftRight_eq_of_msb_false e, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩
    · exact full_lt (BitVec.isLt _)
  | ror => exact full_lt (BitVec.isLt _)

theorem ae_on {A : Abs} {ρ : Env} {m : Mem} (h : A.on ρ m) (e : E) : ∀ w, (ae M A e w).on ρ w (e.ev ρ w) := by
  induction e with
  | lit n =>
    intro w
    simp only [ae, E.ev]
    refine ⟨fun L e => ?_, ?_⟩
    · cases e
      rw [Lin.val_num, of64_ofNat_mod, of64_lit]
    · rw [BitVec.toNat_ofNat]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | var k i => exact fun w => varA_on M h k i w
  | bin o a b iha ihb =>
    intro w
    simp only [ae, E.ev]
    refine fold2_on (iha w) (ihb w) (fine_on M h.fs ⟨fun L e => ?_, binR_has w o (iha w).2 (ihb w).2⟩)
    dsimp only at e
    cases hl : binL o (ae M A a w) (ae M A b w) with
    | some L' => rw [hl] at e; cases e; exact binL_on (iha w) (ihb w) hl
    | none => rw [hl] at e; exact apart_on (iha w) (ihb w) e
  | shi o a k ih =>
    intro w
    simp only [ae, E.ev]
    refine fine_on M h.fs ⟨fun L e => ?_, shiR_has w o k (ih w).2⟩
    dsimp only at e
    split at e
    · rename_i ho
      subst ho
      rw [Option.map_eq_some_iff] at e
      obtain ⟨L', e, rfl⟩ := e
      rw [Lin.val_scale, of64_mul, of64_lit, ← (ih w).1 _ e]
      apply BitVec.eq_of_toNat_eq
      simp only [evShi, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_comm]
    · cases e
  | not a ih =>
    intro w
    simp only [ae, E.ev]
    refine ⟨fun L e => (by cases e), ?_⟩
    have h1 := (ih w).2
    dsimp only
    split
    · rw [BitVec.toNat_not]
      have := (a.ev ρ w).isLt
      exact ⟨by show _ - _ - _ ≤ _; have := h1.2; omega, by show _ ≤ _ - _ - _; have := h1.1; omega⟩
    · exact full_lt (BitVec.isLt _)
  | low a ih =>
    intro w
    have gen : AE.on ρ w ⟨if w = .w then (ae M A a .w).l else none, (ae M A a .w).r⟩ (of32 w (a.ev ρ .w)) := by
      have h1 := ih .w
      cases w
      · exact h1
      · refine ⟨fun L e => (by cases e), ?_⟩
        show Rng.has _ ((a.ev ρ .w).setWidth 64).toNat
        have h2 : (a.ev ρ .w).toNat < 2 ^ 32 := (a.ev ρ .w).isLt
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        exact h1.2
    cases a with
    | var k i =>
      have h1 := varA_on M h .w i w
      have h2 : (E.low (.var k i)).ev ρ w = (E.var .w i).ev ρ w := by
        cases w
        · simp only [E.ev]
          exact (ev_var_w ρ k i).trans (ev_var_w ρ .w i).symm
        · rw [ev_var_wx, ← ev_var_w ρ k i]; rfl
      rw [h2]
      exact h1
    | _ => exact gen
  | sx a ih =>
    intro w
    simp only [ae, E.ev]
    have h1 := (ih .w).2
    split
    · rename_i h2
      refine ⟨fun L e => (by cases e), ?_⟩
      have e : (a.ev ρ .w).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]
        have := h1.2
        show 2 * _ < 2 ^ 32
        omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false e, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
      · exact h1
      · have := (a.ev ρ .w).isLt
        have h3 := h1.2
        cases w <;> simp only [Width.bits] at this ⊢ <;> omega
    · exact ⟨fun L e => (by cases e), full_lt (BitVec.isLt _)⟩
  | mulh s a b iha ihb =>
    intro w
    cases s
    · simp only [ae, E.ev]
      refine ⟨fun L e => (by cases e), ?_⟩
      have h1 := (iha .x).2
      have h2 := (ihb .x).2
      dsimp only
      split
      · rename_i hr
        have h3 : (umulh (a.ev ρ .x) (b.ev ρ .x)).toNat = (a.ev ρ .x).toNat * (b.ev ρ .x).toNat / 2 ^ 64 := by
          unfold umulh
          rw [BitVec.toNat_ofNat]
          have e1 : (a.ev ρ .x).toNat < 2 ^ 64 := (a.ev ρ .x).isLt
          have e2 : (b.ev ρ .x).toNat < 2 ^ 64 := (b.ev ρ .x).isLt
          exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' e1 e2))
        have h4 : Rng.has ((ae M A a .x).r.1 * (ae M A b .x).r.1 / 2 ^ 64, (ae M A a .x).r.2 * (ae M A b .x).r.2 / 2 ^ 64)
            (umulh (a.ev ρ .x) (b.ev ρ .x)).toNat := by
          rw [h3]
          exact ⟨Nat.div_le_div_right (Nat.mul_le_mul h1.1 h2.1), Nat.div_le_div_right (Nat.mul_le_mul h1.2 h2.2)⟩
        have h5 : (of64 w (umulh (a.ev ρ .x) (b.ev ρ .x))).toNat = (umulh (a.ev ρ .x) (b.ev ρ .x)).toNat := by
          show nat w _ = _
          rw [nat_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h4.2 hr)]
        rw [h5]
        exact h4
      · exact full_lt (BitVec.isLt _)
    · exact ⟨fun L e => (by cases e), full_lt (BitVec.isLt _)⟩
  | bit op a ih =>
    intro w
    simp only [ae, E.ev]
    have ha := ih w
    split
    · rename_i n hn
      rw [num_eq hn ha]
      refine ⟨fun L e => ?_, Nat.le_refl _, Nat.le_refl _⟩
      cases e
      rw [Lin.val_num, of64_lit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · cases op with
      | clz =>
        refine ⟨fun L e => (by cases e), Nat.zero_le _, ?_⟩
        show (evBit .clz w (a.ev ρ w)).toNat ≤ if 0 < (ae M A a w).r.1 then w.bits - 1 else w.bits
        have hb := clz_bound w (a.ev ρ w)
        split
        · rename_i hpos
          exact hb.2 (Nat.lt_of_lt_of_le hpos ha.2.1)
        · exact hb.1
      | _ => exact ⟨fun L e => (by cases e), full_lt (BitVec.isLt _)⟩

end A64Safe
