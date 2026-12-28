import A64Stave.Sem

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width State)
open Ir (Val)
open A64Run (E Env Mem ld32 ld64 ldW stW wr byteOf bytesOf zx noMem)

def ad (k : Nat) : BitVec 64 := BitVec.ofNat 64 (4 * k)

theorem is_ad {o : BitVec 64} {k : Nat} (h : o.toNat = 4 * k) : o = ad k := by
  apply BitVec.eq_of_toNat_eq
  have := o.isLt
  rw [h, ad, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  | false => rfl

def MemOk (size : Nat) (m : Mem) : Prop := ∀ a, size ≤ a.toNat → m a = none

def Holds (m : Mem) (k : Nat) (y : BitVec 32) : Prop := ∀ x, ld32 m (ad k) = some x → x = y

def CellsOk (V : VE) (m : Mem) (Z : Cells) : Prop := ∀ k t, Cells.at Z k = some t → ∃ y : BitVec 32, t.den V = U y ∧ Holds m k y

theorem ld32_first {m : Mem} {a : BitVec 64} {v : BitVec 32} (h : ld32 m a = some v) : ∃ b, m a = some b := by
  unfold ld32 State.readU32 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, h0, _⟩ := h
  exact ⟨b, h0⟩

theorem noMem_ok (size : Nat) : MemOk size noMem := fun _ _ => rfl

theorem noMem_holds (k : Nat) (y : BitVec 32) : Holds noMem k y := fun _ h => by
  obtain ⟨b, h⟩ := ld32_first h
  cases h

theorem byteOf_shift (v : BitVec 64) (i j : Nat) : byteOf (v >>> (8 * i)) j = byteOf v (i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [A64Run.getLsbD_byteOf _ _ _ hk, A64Run.getLsbD_byteOf _ _ _ hk, BitVec.getLsbD_ushiftRight]
  congr 1
  omega

theorem ld32_wr_in (m : Mem) (a v : BitVec 64) {n i : Nat} (h : i + 4 ≤ n) (hn : n ≤ 8) :
    ld32 (wr m a n v) (a + BitVec.ofNat 64 i) = some ((v >>> (8 * i)).setWidth 32) := by
  refine A64Run.read32 _ _ _ fun j hj => ?_
  show wr m a n v _ = _
  unfold wr
  rw [A64Run.add_off, A64Run.sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), byteOf_shift]

theorem ld32_congr {m m' : Mem} {a : BitVec 64} (h : ∀ i, i < 4 → m' (a + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) :
    ld32 m' a = ld32 m a := by
  have h0 := h 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  have h1 : m' (a + 1#64) = m (a + 1#64) := h 1 (by decide)
  have h2 : m' (a + 2#64) = m (a + 2#64) := h 2 (by decide)
  have h3 : m' (a + 3#64) = m (a + 3#64) := h 3 (by decide)
  unfold ld32 State.readU32
  simp only [h0, h1, h2, h3]

theorem ld32_wr_out (m : Mem) (v : BitVec 64) {a : BitVec 64} {n i k : Nat} (ha : a.toNat = 4 * i) (hk : 4 * k < 2 ^ 32) (hi : 4 * i < 2 ^ 32)
    (h : 4 * k + 4 ≤ 4 * i ∨ 4 * i + n ≤ 4 * k) (hn : n ≤ 8) : ld32 (wr m a n v) (ad k) = ld32 m (ad k) := by
  refine ld32_congr fun j hj => ?_
  unfold wr
  rw [ite_eq_right]
  unfold ad
  rw [A64Run.ofNat_add64, BitVec.toNat_sub, BitVec.toNat_ofNat, ha]
  omega

theorem st_mem {size : Nat} {m m' : Mem} {o : BitVec 64} {w : Width} {v : BitVec w.bits} (h : stW size m o w v = some m') (hs : size ≤ 2 ^ 32)
    (hm : MemOk size m) : MemOk size m' := by
  obtain ⟨h1, rfl⟩ := A64Run.st_wr w size m m' o v h
  intro a ha
  unfold wr
  rw [ite_eq_right, hm a ha]
  have := (A64Run.bytes_pos w).2
  have := a.isLt
  rw [BitVec.toNat_sub]
  omega

theorem st_w {size : Nat} {m m' : Mem} {o : BitVec 64} {v : BitVec 32} {i : Nat} (h : stW size m o .w v = some m') (hs : size ≤ 2 ^ 32)
    (ho : o.toNat = 4 * i) {k : Nat} (hk : 4 * k + 4 ≤ size) : ld32 m' (ad k) = if k = i then some v else ld32 m (ad k) := by
  obtain ⟨h1, rfl⟩ := A64Run.st_wr .w size m m' o v h
  have h1 : o.toNat + 4 ≤ size := h1
  split
  · rename_i e
    subst e
    have h2 := ld32_wr_in m o (zx .w v) (n := 4) (i := 0) (by decide) (by decide)
    have h3 : o + BitVec.ofNat 64 0 = ad k := by
      apply BitVec.eq_of_toNat_eq
      simp [ad, ho]
      omega
    rw [h3] at h2
    refine h2.trans (congrArg some ?_)
    show (((v.setWidth 64) >>> (8 * 0))).setWidth 32 = v
    apply BitVec.eq_of_toNat_eq
    have := v.isLt
    simp
  · exact ld32_wr_out m _ ho (by omega) (by omega) (show _ ∨ 4 * i + 4 ≤ 4 * k by omega) (by decide)

theorem st_x {size : Nat} {m m' : Mem} {o : BitVec 64} {v : BitVec 64} {i : Nat} (h : stW size m o .x v = some m') (hs : size ≤ 2 ^ 32)
    (ho : o.toNat = 4 * i) {k : Nat} (hk : 4 * k + 4 ≤ size) :
    ld32 m' (ad k) = if k = i then some (v.setWidth 32) else if k = i + 1 then some ((v >>> 32).setWidth 32) else ld32 m (ad k) := by
  obtain ⟨h1, rfl⟩ := A64Run.st_wr .x size m m' o v h
  have h1 : o.toNat + 8 ≤ size := h1
  split
  · rename_i e
    subst e
    have h2 := ld32_wr_in m o v (n := 8) (i := 0) (by decide) (by decide)
    have h3 : o + BitVec.ofNat 64 0 = ad k := by
      apply BitVec.eq_of_toNat_eq
      simp [ad, ho]
      omega
    rw [h3] at h2
    exact h2
  · split
    · rename_i e
      subst e
      have h2 := ld32_wr_in m o v (n := 8) (i := 4) (by decide) (by decide)
      have h3 : o + BitVec.ofNat 64 4 = ad (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, ho]
        simp [ad]
        omega
      rw [h3] at h2
      exact h2
    · exact ld32_wr_out m _ ho (by omega) (by omega) (show _ ∨ 4 * i + 8 ≤ 4 * k by omega) (by decide)

theorem ld_x {m : Mem} {o v : BitVec 64} {i : Nat} (h : ld64 m o = some v) (ho : o.toNat = 4 * i) (hi : 4 * i < 2 ^ 32) :
    ∃ a b, ld32 m (ad i) = some a ∧ ld32 m (ad (i + 1)) = some b ∧ v = (b.setWidth 64 <<< 32) ||| a.setWidth 64 := by
  unfold ld64 State.readU64 at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, h0, b, h1, h⟩ := h
  cases h
  have e0 : o = ad i := by
    apply BitVec.eq_of_toNat_eq
    simp [ad, ho]
    omega
  have e1 : o + 4#64 = ad (i + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ho]
    simp [ad]
    omega
  rw [e1] at h1
  rw [e0] at h0
  exact ⟨a, b, h0, h1, rfl⟩

theorem ld_lt {size : Nat} {m : Mem} {k : Nat} {v : BitVec 32} (h : ld32 m (ad k) = some v) (hm : MemOk size m) (hk : 4 * k < 2 ^ 64) : 4 * k < size := by
  obtain ⟨b, h⟩ := ld32_first h
  rcases Nat.lt_or_ge (4 * k) size with h1 | h1
  · exact h1
  · rw [hm (ad k) (by unfold ad; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]; exact h1)] at h
    cases h

theorem ld64_lt {size : Nat} {m : Mem} {o v : BitVec 64} {n : Nat} (h : ld64 m o = some v) (hm : MemOk size m) (ho : o.toNat = 4 * n) :
    4 * n < size := by
  unfold ld64 State.readU64 at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨a, h0, _⟩ := Option.bind_eq_some_iff.1 h
  rw [is_ad ho] at h0
  exact ld_lt h0 hm (by rw [← ho]; exact o.isLt)

theorem at_put : ∀ {Z : Cells} {k j : Nat} {x t : T}, Cells.at (Cells.put Z k x) j = some t → (j = k ∧ t = x) ∨ (j ≠ k ∧ Cells.at Z j = some t)
  | [], _, _, _, _, h => by cases h
  | z :: Z, k, j, x, t, h => by
    unfold Cells.put at h
    cases hk : Nat.beq k 0 with
    | true =>
      cases Nat.eq_of_beq_eq_true hk
      rw [hk] at h
      dsimp only [Bool.cond_true] at h
      unfold Cells.at at h ⊢
      cases hj : Nat.beq j 0 with
      | true =>
        rw [hj] at h
        exact .inl ⟨Nat.eq_of_beq_eq_true hj, (Option.some.inj h).symm⟩
      | false =>
        rw [hj] at h
        exact .inr ⟨Nat.ne_of_beq_eq_false hj, h⟩
    | false =>
      have hk' := Nat.ne_of_beq_eq_false hk
      rw [hk] at h
      dsimp only [Bool.cond_false] at h
      unfold Cells.at at h ⊢
      cases hj : Nat.beq j 0 with
      | true =>
        rw [hj] at h
        have := Nat.eq_of_beq_eq_true hj
        exact .inr ⟨by omega, h⟩
      | false =>
        rw [hj] at h
        have hj' := Nat.ne_of_beq_eq_false hj
        rcases at_put (Z := Z) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨by omega, h2⟩
        · exact .inr ⟨by omega, h2⟩

theorem put_length : ∀ (Z : Cells) (k : Nat) (x : T), (Cells.put Z k x).length = Z.length
  | [], _, _ => rfl
  | z :: Z, k, x => by
    unfold Cells.put
    cases Nat.beq k 0
    · exact congrArg (· + 1) (put_length Z _ x)
    · rfl

theorem set1_length {D : Defs} {i x : T} : ∀ (Z : Cells) (k : Nat), (set1 D i x k Z).length = Z.length
  | [], _ => rfl
  | _ :: Z, k => congrArg (· + 1) (set1_length Z (k + 1))

theorem set2_length {D : Defs} {i j x y : T} : ∀ (Z : Cells) (k : Nat), (set2 D i j x y k Z).length = Z.length
  | [], _ => rfl
  | _ :: Z, k => congrArg (· + 1) (set2_length Z (k + 1))

theorem at_lt : ∀ {Z : Cells} {k : Nat} {t : T}, Cells.at Z k = some t → k < Z.length
  | [], _, _, h => by cases h
  | z :: Z, k, t, h => by
    unfold Cells.at at h
    cases hk : Nat.beq k 0 with
    | true => rw [Nat.eq_of_beq_eq_true hk]; exact Nat.succ_pos _
    | false =>
      rw [hk] at h
      have := at_lt (Z := Z) h
      have := Nat.ne_of_beq_eq_false hk
      show k < Z.length + 1
      omega

section
variable {V : VE} {D : Defs} (hD : DefsOk V D) {i j : T} {n : Nat}
include hD

theorem isIdx_ok (hi : i.den V = .int (n : Int)) (k : Nat) : (isIdx D i k).den V = .bool (decide (k = n)) := by
  unfold isIdx
  rw [bin_den hD, hi, lit_den]
  show Val.bool ((n : Int) == (k : Int)) = _
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  omega

theorem pick_ok (hi : i.den V = .int (n : Int)) : ∀ {Z : Cells} {k : Nat} {t : T}, pick D i k Z = some t → k ≤ n → n < k + Z.length →
    ∃ u, Cells.at Z (n - k) = some u ∧ t.den V = u.den V
  | [], _, _, h, _, _ => by cases h
  | z :: Z, k, t, h, h1, h2 => by
    unfold pick at h
    split at h
    · have : n = k := by simp only [List.length_cons, List.length_nil] at h2; omega
      subst this
      rw [Nat.sub_self]
      obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨u, rfl, foldC_ok hD u⟩
    · rename_i z' Z' 
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨u, rfl, r, h3, rfl⟩ := h
      have hs := sel_ok hD (isIdx_ok hD hi k) (a := foldC D u) (b := r) (foldC_ok hD u) rfl
      by_cases hk : k = n
      · subst hk
        rw [Nat.sub_self]
        refine ⟨u, rfl, hs.trans ?_⟩
        rw [decide_eq_true rfl]
        rfl
      · obtain ⟨u', h4, h5⟩ := pick_ok hi h3 (by omega) (by simp only [List.length_cons] at *; omega)
        refine ⟨u', ?_, hs.trans ?_⟩
        · unfold Cells.at
          rw [beq_ne (show n - k ≠ 0 by omega), show n - k - 1 = n - (k + 1) by omega]
          exact h4
        · rw [decide_eq_false hk]
          exact h5

theorem set1_ok {x : T} (hi : i.den V = .int (n : Int)) : ∀ {Z : Cells} {k q : Nat} {t : T}, Cells.at (set1 D i x k Z) q = some t →
    ∃ u, Cells.at Z q = some u ∧ t.den V = if k + q = n then x.den V else u.den V
  | [], _, _, _, h => by cases h
  | z :: Z, k, q, t, h => by
    unfold set1 Cells.at at h
    unfold Cells.at
    cases hq : Nat.beq q 0 with
    | true =>
      rw [hq] at h
      cases Nat.eq_of_beq_eq_true hq
      obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨u, rfl, (sel_ok hD (isIdx_ok hD hi k) rfl (foldC_ok hD u)).trans ?_⟩
      rw [Nat.add_zero]
      by_cases hk : k = n <;> simp [hk]
    | false =>
      rw [hq] at h
      have := Nat.ne_of_beq_eq_false hq
      have h2 := set1_ok hi (Z := Z) (k := k + 1) h
      rwa [show k + 1 + (q - 1) = k + q by omega] at h2

theorem set2_ok {x y : T} (hi : i.den V = .int (n : Int)) (hj : j.den V = .int ((n + 1 : Nat) : Int)) :
    ∀ {Z : Cells} {k q : Nat} {t : T}, Cells.at (set2 D i j x y k Z) q = some t →
    ∃ u, Cells.at Z q = some u ∧ t.den V = if k + q = n then x.den V else if k + q = n + 1 then y.den V else u.den V
  | [], _, _, _, h => by cases h
  | z :: Z, k, q, t, h => by
    unfold set2 Cells.at at h
    unfold Cells.at
    cases hq : Nat.beq q 0 with
    | true =>
      rw [hq] at h
      cases Nat.eq_of_beq_eq_true hq
      obtain ⟨u, rfl, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨u, rfl, (sel_ok hD (isIdx_ok hD hi k) rfl (sel_ok hD (isIdx_ok hD hj k) rfl (foldC_ok hD u))).trans ?_⟩
      rw [Nat.add_zero]
      by_cases hk : k = n <;> by_cases hk' : k = n + 1 <;> simp [hk, hk']
    | false =>
      rw [hq] at h
      have := Nat.ne_of_beq_eq_false hq
      have h2 := set2_ok hi hj (Z := Z) (k := k + 1) h
      rwa [show k + 1 + (q - 1) = k + q by omega] at h2

theorem lo_ok {t : T} {v : BitVec 64} (h : t.den V = U v) : (lo D t).den V = U (v.setWidth 32) := by
  refine (castU_int hD (k := .w) h).trans ?_
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
  rfl

theorem hi_ok {t : T} {v : BitVec 64} (h : t.den V = U v) : (hi D t).den V = U ((v >>> 32).setWidth 32) :=
  lo_ok hD (shrN_ok hD (w := .x) h (k := 32) (by decide))

theorem pair_ok {s t : T} {a b : BitVec 32} (hs : s.den V = U a) (ht : t.den V = U b) :
    (pair D s t).den V = U ((b.setWidth 64 <<< 32) ||| a.setWidth 64) := by
  have wide {t : T} {b : BitVec 32} (ht : t.den V = U b) : (fold D (.cast .u64 t)).den V = U (b.setWidth 64) := by
    refine (castU_int hD (k := .x) ht).trans ?_
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    rfl
  rw [BitVec.or_comm]
  exact or_ok hD (w := .x) (wide hs) (shlN_ok hD (w := .x) (wide ht) (k := 32) (by decide))

theorem after_ok (hi : i.den V = .int (n : Int)) (hn : n + 1 < 2 ^ 64) : (after D i).den V = .int ((n + 1 : Nat) : Int) := by
  have h1 : i.den V = U (BitVec.ofNat 64 n) := by rw [hi, U, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine (add_ok hD (w := .x) h1 (oneU .x)).trans ?_
  show Val.int (((BitVec.ofNat 64 n) + 1#64).toNat : Int) = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  congr 2
  omega

variable {ρ : Env} {S : MEnv} {size : Nat}

theorem spot_ok (hS : MEnvOk V ρ S) (hs : size ≤ 2 ^ 32) {w : Width} {off : E} {sp : Spot} (h : spot S D size w off = some sp) :
    ∃ n, (off.ev ρ .x).toNat = 4 * n ∧ (sp = .at n ∨ ∃ i, sp = .dyn i ∧ i.den V = .int (n : Int)) := by
  unfold spot at h
  split at h
  · rename_i o
    cases hc : (Nat.beq (o % 4) 0 && Nat.ble (o + bytes w) size) <;> rw [hc] at h <;> cases h
    rw [Bool.and_eq_true] at hc
    have h1 := Nat.eq_of_beq_eq_true hc.1
    have h2 := Nat.le_of_ble_eq_true hc.2
    refine ⟨o / 4, ?_, .inl rfl⟩
    show (BitVec.ofNat 64 o).toNat = _
    rw [BitVec.toNat_ofNat]
    omega
  · cases hz : Nat.ble 2 (zE S off) <;> rw [hz] at h
    · cases h
    · obtain ⟨t, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have h2 := (zE_ok hS off .x).of_le (Nat.le_of_ble_eq_true hz)
      have h3 := xE_ok hD hS off .x t h1
      have h4 := shrN_ok hD (w := .x) h3 (k := 2) (by decide)
      have h5 := h2.2
      refine ⟨(off.ev ρ .x).toNat / 4, by omega, .inr ⟨_, rfl, h4.trans ?_⟩⟩
      rw [U, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ldT_ok (hS : MEnvOk V ρ S) (hs : size ≤ 2 ^ 32) {m : Mem} (hm : MemOk size m) {Z : Cells} (hl : size = 4 * Z.length) (hc : CellsOk V m Z)
    {w : Width} {off : E} {t : T} (h : ldT S D Z size w off = some t) {v : BitVec w.bits} (hv : ldW m (off.ev ρ .x) w = some v) :
    t.den V = U v := by
  unfold ldT at h
  have fromCell {k : Nat} {u : T} {x : BitVec 32} (h1 : Cells.at Z k = some u) (h2 : ld32 m (ad k) = some x) : u.den V = U x := by
    obtain ⟨y, h3, h4⟩ := hc k u h1
    rw [h4 x h2]
    exact h3
  have fromPick {i u : T} {n : Nat} {x : BitVec 32} (h0 : i.den V = .int (n : Int)) (h1 : pick D i 0 Z = some u) (h2 : ld32 m (ad n) = some x)
      (hn : 4 * n < 2 ^ 64) : u.den V = U x := by
    have h3 := ld_lt h2 hm hn
    obtain ⟨u', h4, h5⟩ := pick_ok hD h0 h1 (Nat.zero_le _) (by omega)
    exact h5.trans (fromCell h4 h2)
  split at h
  · rename_i k hsp
    obtain ⟨n, h1, h2 | ⟨i, h2, _⟩⟩ := spot_ok hD hS hs hsp <;> cases h2
    cases w with
    | w =>
      obtain ⟨u, h3, rfl⟩ := Option.map_eq_some_iff.1 h
      refine (foldC_ok hD u).trans (fromCell h3 ?_)
      rw [← is_ad h1]
      exact hv
    | x =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, h3, b, h4, rfl⟩ := h
      have hb := at_lt h4
      obtain ⟨x, y, h5, h6, rfl⟩ := ld_x hv h1 (by omega)
      exact pair_ok hD ((foldC_ok hD a).trans (fromCell h3 h5)) ((foldC_ok hD b).trans (fromCell h4 h6))
  · rename_i i hsp
    obtain ⟨n, h1, h2 | ⟨i, h2, hi⟩⟩ := spot_ok hD hS hs hsp <;> cases h2
    have hlt : (off.ev ρ .x).toNat < 2 ^ 64 := (off.ev ρ .x).isLt
    cases w with
    | w =>
      have hv : ld32 m (off.ev ρ .x) = some v := hv
      rw [is_ad h1] at hv
      exact fromPick hi h hv (by omega)
    | x =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, h3, b, h4, rfl⟩ := h
      have hn := ld64_lt (o := off.ev ρ .x) hv hm h1
      obtain ⟨x, y, h5, h6, rfl⟩ := ld_x hv h1 (by omega)
      exact pair_ok hD (fromPick hi h3 h5 (by omega)) (fromPick (after_ok hD hi (by omega)) h4 h6 (by omega))
  · cases h

theorem stT_ok (hS : MEnvOk V ρ S) (hs : size ≤ 2 ^ 32) {m m' : Mem} (hm : MemOk size m) {Z Z' : Cells} (hl : size = 4 * Z.length)
    (hc : CellsOk V m Z) {w : Width} {off e : E} (h : stT S D Z size w off e = some Z')
    (hv : stW size m (off.ev ρ .x) w (e.ev ρ w) = some m') : MemOk size m' ∧ size = 4 * Z'.length ∧ CellsOk V m' Z' := by
  refine ⟨st_mem hv hs hm, ?_⟩
  have hb := (A64Run.st_wr w size m m' _ _ hv).1
  have small {k : Nat} (h : k < Z.length) : 4 * k + 4 ≤ size := by omega
  have one {n : Nat} {x : BitVec 32} (hw : ∀ k, 4 * k + 4 ≤ size → ld32 m' (ad k) = if k = n then some x else ld32 m (ad k)) {Z' : Cells}
      (hz : ∀ k t, Cells.at Z' k = some t → k < Z.length ∧ (k = n → t.den V = U x) ∧ (k ≠ n → ∃ u, Cells.at Z k = some u ∧ t.den V = u.den V)) :
      CellsOk V m' Z' := by
    intro k t hk
    obtain ⟨h1, h2, h3⟩ := hz k t hk
    have h4 := hw k (small h1)
    by_cases e : k = n
    · refine ⟨x, h2 e, fun x' hx => ?_⟩
      rw [h4, ite_eq_left e] at hx
      exact (Option.some.inj hx).symm
    · obtain ⟨u, h5, h6⟩ := h3 e
      obtain ⟨y, h7, h8⟩ := hc k u h5
      refine ⟨y, h6.trans h7, fun x' hx => h8 x' ?_⟩
      rw [h4, ite_eq_right e] at hx
      exact hx
  have two {n : Nat} {x y : BitVec 32}
      (hw : ∀ k, 4 * k + 4 ≤ size → ld32 m' (ad k) = if k = n then some x else if k = n + 1 then some y else ld32 m (ad k)) {Z' : Cells}
      (hz : ∀ k t, Cells.at Z' k = some t → k < Z.length ∧ (k = n → t.den V = U x) ∧ (k = n + 1 → t.den V = U y) ∧
        (k ≠ n → k ≠ n + 1 → ∃ u, Cells.at Z k = some u ∧ t.den V = u.den V)) : CellsOk V m' Z' := by
    intro k t hk
    obtain ⟨h1, h2, h2', h3⟩ := hz k t hk
    have h4 := hw k (small h1)
    by_cases e : k = n
    · refine ⟨x, h2 e, fun x' hx => ?_⟩
      rw [h4, ite_eq_left e] at hx
      exact (Option.some.inj hx).symm
    · by_cases e' : k = n + 1
      · refine ⟨y, h2' e', fun x' hx => ?_⟩
        rw [h4, ite_eq_right e, ite_eq_left e'] at hx
        exact (Option.some.inj hx).symm
      · obtain ⟨u, h5, h6⟩ := h3 e e'
        obtain ⟨y, h7, h8⟩ := hc k u h5
        refine ⟨y, h6.trans h7, fun x' hx => h8 x' ?_⟩
        rw [h4, ite_eq_right e, ite_eq_right e'] at hx
        exact hx
  unfold stT at h
  split at h
  · rename_i k t hsp ht
    obtain ⟨n, h1, h2 | ⟨i, h2, _⟩⟩ := spot_ok hD hS hs hsp <;> cases h2
    have hx := xE_ok hD hS e w t ht
    cases w with
    | w =>
      cases h
      refine ⟨by rw [put_length]; exact hl, one (fun q hq => st_w hv hs h1 hq) fun q u hq => ?_⟩
      have h3 := at_lt hq
      rw [put_length] at h3
      refine ⟨h3, fun e => ?_, fun e => ?_⟩ <;> rcases at_put hq with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h5]; exact hx
      · exact absurd e h4
      · exact absurd h4 e
      · exact ⟨u, h5, rfl⟩
    | x =>
      cases h
      refine ⟨by rw [put_length, put_length]; exact hl, two (fun q hq => st_x hv hs h1 hq) fun q u hq => ?_⟩
      have h3 := at_lt hq
      rw [put_length, put_length] at h3
      refine ⟨h3, fun e => ?_, fun e => ?_, fun e e' => ?_⟩ <;> rcases at_put hq with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · omega
      · rcases at_put h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · rw [h7]; exact lo_ok hD hx
        · exact absurd e h6
      · rw [h5]; exact hi_ok hD hx
      · exact absurd e h4
      · exact absurd h4 e'
      · rcases at_put h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · exact absurd h6 e
        · exact ⟨u, h7, rfl⟩
  · rename_i i t hsp ht
    obtain ⟨n, h1, h2 | ⟨i, h2, hi⟩⟩ := spot_ok hD hS hs hsp <;> cases h2
    have hx := xE_ok hD hS e w t ht
    have hlt : (off.ev ρ .x).toNat < 2 ^ 64 := (off.ev ρ .x).isLt
    cases w with
    | w =>
      cases h
      refine ⟨by rw [set1_length]; exact hl, one (fun q hq => st_w hv hs h1 hq) fun q u hq => ?_⟩
      have h3 := at_lt hq
      rw [set1_length] at h3
      obtain ⟨u', h4, h5⟩ := set1_ok hD hi hq
      rw [Nat.zero_add] at h5
      refine ⟨h3, fun e => ?_, fun e => ⟨u', h4, ?_⟩⟩
      · rw [h5, ite_eq_left e]; exact hx
      · rw [h5, ite_eq_right e]
    | x =>
      cases h
      refine ⟨by rw [set2_length]; exact hl, two (fun q hq => st_x hv hs h1 hq) fun q u hq => ?_⟩
      have h3 := at_lt hq
      rw [set2_length] at h3
      obtain ⟨u', h4, h5⟩ := set2_ok hD hi (after_ok hD hi (by omega)) hq
      rw [Nat.zero_add] at h5
      refine ⟨h3, fun e => ?_, fun e => ?_, fun e e' => ⟨u', h4, ?_⟩⟩
      · rw [h5, ite_eq_left e]; exact lo_ok hD hx
      · rw [h5, ite_eq_right (by omega), ite_eq_left e]; exact hi_ok hD hx
      · rw [h5, ite_eq_right e, ite_eq_right e']
  · cases h

end

end A64Stave
