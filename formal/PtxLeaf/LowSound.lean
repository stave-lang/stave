import PtxLeaf.LowerSound
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Kit} {ρ : Rho}

def Obeys (ρ : Rho) (m : Ir.Mem) (l : Low) : Ir.Act → Prop
  | .val v m' => m' = m ∧ firstTrap ρ l.1 = none ∧ (match l.2 with
      | some (n, e) => ∃ w, v = some w ∧ keep n (wordOf w) = e.eval ρ
      | none => v = none)
  | .trap k => ∃ c, firstTrap ρ l.1 = some c ∧ kindOf c = k
  | _ => False

theorem wrapE_ok {s : Bool} {w : Ir.IntW} {v : E} {z : Int} (hv : v.eval ρ = W (regW w.bits) z) :
    (wrapE s w.bits v).eval ρ = W (regW w.bits) ((Ir.IT.mk s w.bits).wrap z) := by
  unfold wrapE
  by_cases h8 : w.bits = 8
  · rw [ite_eq_left h8, h8]
    rw [h8] at hv
    cases s
    · simp only [Bool.false_eq_true, ite_false, E.eval, hv]
      exact wrap8U z
    · simp only [ite_true, E.eval, hv]
      exact wrap8S z
  · rw [ite_eq_right h8, hv]
    have big : regW w.bits = w.bits := by cases w <;> simp [regW, Ir.IntW.bits] at *
    have hm : Wide (regW w.bits) := regW_wide
    rw [big] at hm ⊢
    exact (wrap_W hm s z).symm

theorem ofInt_natCast (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [ofInt_toNat, BitVec.toNat_ofNat]; omega

theorem rep_cast {s : Bool} {n : Nat} (z : Int) (hn : n ≤ 64) : BitVec.ofNat 64 ((Ir.IT.mk s n).rep z) = keep n (BitVec.ofInt 64 z) := by
  apply BitVec.eq_of_toNat_eq
  have h1 := N_eq n hn (BitVec.ofInt 64 z)
  unfold N at h1
  rw [h1, ofInt_toNat, BitVec.toNat_ofNat]
  unfold Ir.IT.rep
  simp only
  have h0 : ((2 ^ n : Nat) : Int) = 2 ^ n := by push_cast; rfl
  have hp : (0 : Int) < 2 ^ n := Int.pow_pos (by decide)
  have h2 : (z % 18446744073709551616) % 2 ^ n = z % 2 ^ n := by
    have : (18446744073709551616 : Int) = 2 ^ n * 2 ^ (64 - n) := by
      rw [← Int.pow_add]; have : n + (64 - n) = 64 := by omega
      rw [this]; rfl
    exact Int.emod_emod_of_dvd z ⟨2 ^ (64 - n), this⟩
  have h3 : 0 ≤ z % 2 ^ n := Int.emod_nonneg _ (by omega)
  have h4 : z % 2 ^ n < 2 ^ n := Int.emod_lt_of_pos _ hp
  have h5 : (2 : Nat) ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
  rw [h0]
  have h6 : (((z % 18446744073709551616).toNat % 2 ^ n : Nat) : Int) = z % 2 ^ n := by
    push_cast
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)), h2]
  have h7 : ((z % 2 ^ n).toNat : Int) = z % 2 ^ n := Int.toNat_of_nonneg h3
  have h8 : (z % 2 ^ n).toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h8]
  omega

theorem W_rep {m : Nat} (h : Wide m) {s : Bool} (r : Nat) (v : BitVec 64) (hr : BitVec.ofNat 64 r = v) :
    keep m v = W m ((Ir.IT.mk s m).wrap r) := by
  rw [wrap_W h, W, ofInt_natCast, hr]

theorem W_keep {m : Nat} (z : Int) : keep m (W m z) = W m z := keep_self _ _

theorem bits_ok {s : Bool} {w : Ir.IntW} (hs : ¬(w.bits = 8 ∧ s = true)) {op : BinOp} {g : Nat → Nat → Nat}
    {bv : BitVec 64 → BitVec 64 → BitVec 64}
    (hop : ∀ m a b, op.run m a b = keep m (bv a b))
    (hg : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → BitVec.ofNat 64 (g a b) = bv (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))
    (hk : ∀ m a b, keep m (bv (keep m a) (keep m b)) = keep m (bv a b))
    (h8 : ∀ a b : Nat, a < 256 → b < 256 → g a b < 256) {x y : Int}
    (hx : (Ir.IT.mk s w.bits).fits x = true) (hy : (Ir.IT.mk s w.bits).fits y = true) :
    op.run (regW w.bits) (W (regW w.bits) x) (W (regW w.bits) y)
      = W (regW w.bits) ((Ir.IT.mk s w.bits).wrap (g ((Ir.IT.mk s w.bits).rep x) ((Ir.IT.mk s w.bits).rep y))) := by
  have hle : w.bits ≤ 64 := by cases w <;> decide
  have hr : ∀ z : Int, (Ir.IT.mk s w.bits).rep z < 2 ^ w.bits := fun z => by
    unfold Ir.IT.rep
    simp only
    have h4 : z % ((2 ^ w.bits : Nat) : Int) < ((2 ^ w.bits : Nat) : Int) := Int.emod_lt_of_pos _ (by cases w <;> decide)
    have h5 : 0 ≤ z % ((2 ^ w.bits : Nat) : Int) := Int.emod_nonneg _ (by cases w <;> decide)
    omega
  have hr64 : ∀ z : Int, (Ir.IT.mk s w.bits).rep z < 2 ^ 64 := fun z =>
    Nat.lt_of_lt_of_le (hr z) (Nat.pow_le_pow_right (by decide) hle)
  rw [hop]
  by_cases h : w.bits = 8
  · cases s with
    | true => exact absurd ⟨h, rfl⟩ hs
    | false =>
      have e : ∀ {z : Int}, (Ir.IT.mk false w.bits).fits z = true → (((Ir.IT.mk false w.bits).rep z : Nat) : Int) = z := fun {z} hz => by
        rw [fits_iff, h] at hz
        unfold Ir.IT.rep
        simp only [Bool.false_eq_true, ite_false, h] at hz ⊢
        omega
      have e2 : ∀ {z : Int}, (Ir.IT.mk false w.bits).fits z = true → W (regW w.bits) z = BitVec.ofNat 64 ((Ir.IT.mk false w.bits).rep z) := fun {z} hz => by
        rw [← ofInt_natCast, e hz, W]
        apply BitVec.eq_of_toNat_eq
        have h9 := N_eq (regW w.bits) (by cases w <;> decide) (BitVec.ofInt 64 z)
        unfold N at h9
        rw [h9, ofInt_toNat]
        rw [fits_iff, h] at hz
        rw [h, show regW 8 = 16 from rfl]
        simp only [Bool.false_eq_true, ite_false] at hz
        omega
      have hlt := h8 _ _ (Nat.lt_of_lt_of_le (hr x) (by rw [h]; decide)) (Nat.lt_of_lt_of_le (hr y) (by rw [h]; decide))
      rw [e2 hx, e2 hy, ← hg _ _ (hr64 x) (hr64 y)]
      generalize g ((Ir.IT.mk false w.bits).rep x) ((Ir.IT.mk false w.bits).rep y) = r at *
      rw [h, wrap_mod (.inl rfl), show regW 8 = 16 from rfl, W]
      have : (r : Int) % 2 ^ 8 = r := by omega
      simp only [Bool.false_eq_true, false_and, ite_false, this, ofInt_natCast]
  · have big : regW w.bits = w.bits := by cases w <;> simp [regW, Ir.IntW.bits] at *
    have hm : Wide (regW w.bits) := regW_wide
    rw [big] at hm ⊢
    rw [wrap_W hm, W, W, W, ofInt_natCast, hg _ _ (hr64 x) (hr64 y), rep_cast _ hle, rep_cast _ hle, hk]

theorem not_ok {s : Bool} {w : Ir.IntW} {x : Int} :
    BinOp.xor.run (regW w.bits) (W (regW w.bits) x) (keep (regW w.bits) (BitVec.allOnes 64)) = W (regW w.bits) (-1 - x)
    ∧ W (regW w.bits) ((Ir.IT.mk s w.bits).wrap (-1 - x)) = W (regW w.bits) ((Ir.IT.mk s w.bits).wrap (2 ^ w.bits - 1 - (Ir.IT.mk s w.bits).rep x)) := by
  have hm : Wide (regW w.bits) := regW_wide
  have hle : w.bits ≤ 64 := by cases w <;> decide
  constructor
  · show keep _ (W _ x ^^^ keep _ (BitVec.allOnes 64)) = _
    rw [keep_not]
    have : ~~~(W (regW w.bits) x) = -(W (regW w.bits) x) - 1#64 := by
      rw [BitVec.neg_eq_not_add, BitVec.add_sub_cancel]
    rw [this]
    have h1 := N_W hm x
    have h2 := N_W hm (-1 - x)
    have h3 := N_inj (m := regW w.bits) (u := -(W (regW w.bits) x) - 1#64) (v := W (regW w.bits) (-1 - x)) (by
      rw [N_eq _ hm.le] at h1 ⊢
      rw [BitVec.toNat_sub, BitVec.toNat_neg]
      have := (W (regW w.bits) x).isLt
      have e1 : (1#64).toNat = 1 := rfl
      rw [e1]
      generalize regW w.bits = m at *
      rcases hm.or with rfl | rfl | rfl <;> omega)
    rw [h3, W_keep]
  · congr 1
    rw [wrap_mod (by cases w <;> decide), wrap_mod (by cases w <;> decide)]
    have h0 : (((Ir.IT.mk s w.bits).rep x : Nat) : Int) = x % 2 ^ w.bits := by
      have e : ((2 ^ w.bits : Nat) : Int) = 2 ^ w.bits := by push_cast; rfl
      unfold Ir.IT.rep
      simp only
      rw [e, Int.toNat_of_nonneg]
      exact Int.emod_nonneg _ (by cases w <;> decide)
    rw [h0]
    have : (2 ^ w.bits - 1 - x % 2 ^ w.bits) % 2 ^ w.bits = (-1 - x) % 2 ^ w.bits := by
      cases w <;> simp only [Ir.IntW.bits] <;> omega
    rw [this]

theorem byte_in {x : Int} (hx : (Ir.IT.mk true 8).fits x = true) :
    W 16 x = keep 16 ((BitVec.ofInt 8 x).signExtend 64) ∧ (Ir.IT.mk true 8).rep x = (BitVec.ofInt 8 x).toNat := by
  constructor
  · show keep 16 (BitVec.ofInt 64 x) = keep 16 (BitVec.ofInt 64 (BitVec.ofInt 8 x).toInt)
    rw [BitVec.toInt_ofInt]
    congr 2
    rw [fits_iff] at hx
    simp at hx
    unfold Int.bmod
    simp only [Nat.reducePow]
    split <;> omega
  · rw [BitVec.toNat_ofInt]; rfl

theorem byte_out (v : BitVec 8) : W 16 ((Ir.IT.mk true 8).wrap v.toNat) = keep 16 (v.signExtend 64) := by
  show keep 16 (BitVec.ofInt 64 _) = keep 16 (BitVec.ofInt 64 v.toInt)
  congr 2
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  unfold Ir.IT.wrap Ir.IT.rep
  simp only [Nat.reducePow, Nat.reduceSub, true_and]
  split <;> split <;> omega

theorem byte_ok {op : BinOp} {g : Nat → Nat → Nat} {bv : BitVec 64 → BitVec 64 → BitVec 64} {b8 : BitVec 8 → BitVec 8 → BitVec 8}
    (hop : ∀ m a b, op.run m a b = keep m (bv a b)) (hk : ∀ m a b, keep m (bv (keep m a) (keep m b)) = keep m (bv a b))
    (hs : ∀ a b, (b8 a b).signExtend 64 = bv (a.signExtend 64) (b.signExtend 64))
    (hg : ∀ a b, g a.toNat b.toNat = (b8 a b).toNat) {x y : Int}
    (hx : (Ir.IT.mk true 8).fits x = true) (hy : (Ir.IT.mk true 8).fits y = true) :
    op.run 16 (W 16 x) (W 16 y) = W 16 ((Ir.IT.mk true 8).wrap (g ((Ir.IT.mk true 8).rep x) ((Ir.IT.mk true 8).rep y))) := by
  rw [(byte_in hx).2, (byte_in hy).2, hg, byte_out, hs, hop, (byte_in hx).1, (byte_in hy).1, hk]

theorem sign_of {s : Bool} {w : Ir.IntW} {x y : Int} (hx : (Ir.IT.mk s w.bits).fits x = true) (hy : (Ir.IT.mk s w.bits).fits y = true) :
    (if s then CmpOp.ltS else CmpOp.ltU).run (regW w.bits) (W (regW w.bits) x) (W (regW w.bits) y) = decide (x < y) ∧
    (if s then CmpOp.leS else CmpOp.leU).run (regW w.bits) (W (regW w.bits) x) (W (regW w.bits) y) = decide (x ≤ y) ∧
    CmpOp.eq.run (regW w.bits) (W (regW w.bits) x) (W (regW w.bits) y) = decide (x = y) := by
  have hm : Wide (regW w.bits) := regW_wide
  have up : ∀ {z : Int}, (Ir.IT.mk s w.bits).fits z = true → (Ir.IT.mk s (regW w.bits)).fits z = true := fun {z} hz => by
    rw [fits_iff] at hz ⊢
    cases w <;> cases s <;> simp only [regW, Ir.IntW.bits, Bool.false_eq_true, ite_true, ite_false] at * <;> simp at * <;> omega
  have hx' := up hx
  have hy' := up hy
  have h1 := N_W hm x
  have h2 := N_W hm y
  have heq : (N (regW w.bits) (W (regW w.bits) x) = N (regW w.bits) (W (regW w.bits) y)) ↔ x = y := by
    rw [fits_iff] at hx' hy'
    generalize regW w.bits = m at *
    constructor
    · intro h
      rcases hm.or with rfl | rfl | rfl <;> cases s <;> simp at hx' hy' <;> omega
    · intro h; subst h; rfl
  cases s
  · have e1 := N_Wu hm hx'
    have e2 := N_Wu hm hy'
    simp only [Bool.false_eq_true, ite_false]
    rw [ltU_iff, leU_iff, eq_iff]
    refine ⟨?_, ?_, ?_⟩ <;> rw [decide_eq_decide]
    · omega
    · omega
    · exact heq
  · simp only [ite_true]
    rw [ltS_iff, leS_iff, eq_iff, Z_W hm hx', Z_W hm hy']
    refine ⟨rfl, rfl, ?_⟩
    rw [decide_eq_decide]; exact heq

theorem totalInt_ok {o : Ir.Total} {s : Bool} {w : Ir.IntW} {a b v : E} {x y : Int}
    (hx : (Ir.IT.mk s w.bits).fits x = true) (hy : (Ir.IT.mk s w.bits).fits y = true)
    (ha : a.eval ρ = W (regW w.bits) x) (hb : b.eval ρ = W (regW w.bits) y) (h : totalInt o s w.bits a b = some v) :
    v.eval ρ = W (regW w.bits) (o.int ⟨s, w.bits⟩ x y) := by
  have hm : Wide (regW w.bits) := regW_wide
  cases o <;> simp only [totalInt, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact wrapE_ok (by simp only [E.eval, ha, hb, add_W hm])
  · subst h; exact wrapE_ok (by simp only [E.eval, ha, hb, sub_W hm])
  · subst h; exact wrapE_ok (by simp only [E.eval, ha, hb, mul_W hm])
  · cases s
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h
      have hc : CmpOp.ltU.run (regW w.bits) (W (regW w.bits) x) (W (regW w.bits) y) = decide (x < y) := (sign_of hx hy).1
      simp only [E.eval, mkCmp_ok, ha, hb, hc, sub_W hm]
      have hx' : 0 ≤ x ∧ x ≤ 2 ^ w.bits - 1 := by
        simpa [Ir.IT.fits, Ir.IT.lo, Ir.IT.hi] using hx
      have hy' : 0 ≤ y ∧ y ≤ 2 ^ w.bits - 1 := by
        simpa [Ir.IT.fits, Ir.IT.lo, Ir.IT.hi] using hy
      show _ = W _ (Ir.IT.clamp ⟨false, w.bits⟩ (x - y))
      simp only [Ir.IT.clamp, Ir.IT.lo, Ir.IT.hi, Bool.false_eq_true, ite_false]
      by_cases hl : x < y
      · rw [decide_eq_true hl, ite_eq_right (by decide)]
        rw [show max (0 : Int) (min (2 ^ w.bits - 1) (x - y)) = 0 by omega]
        simp [W, keep]
      · rw [decide_eq_false hl, ite_eq_left (by decide)]
        rw [show max (0 : Int) (min (2 ^ w.bits - 1) (x - y)) = x - y by omega]
    · cases h
  · subst h
    simp only [E.eval, ha, hb]
    by_cases h8 : w.bits = 8 ∧ s = true
    · obtain ⟨h8, rfl⟩ := h8
      rw [h8] at hx hy ⊢
      exact byte_ok (op := .and) (g := Nat.land) (bv := (· &&& ·)) (b8 := (· &&& ·)) (fun _ _ _ => rfl) keep_and
        (fun _ _ => BitVec.signExtend_and) (fun _ _ => (BitVec.toNat_and _ _).symm) hx hy
    · exact bits_ok (op := .and) (g := Nat.land) (bv := (· &&& ·)) h8 (fun _ _ _ => rfl) (fun a b _ _ => BitVec.ofNat_and) keep_and
        (fun a b h _ => Nat.lt_of_le_of_lt Nat.and_le_left h) hx hy
  · subst h
    simp only [E.eval, ha, hb]
    by_cases h8 : w.bits = 8 ∧ s = true
    · obtain ⟨h8, rfl⟩ := h8
      rw [h8] at hx hy ⊢
      exact byte_ok (op := .or) (g := Nat.lor) (bv := (· ||| ·)) (b8 := (· ||| ·)) (fun _ _ _ => rfl) keep_or
        (fun _ _ => BitVec.signExtend_or) (fun _ _ => (BitVec.toNat_or _ _).symm) hx hy
    · exact bits_ok (op := .or) (g := Nat.lor) (bv := (· ||| ·)) h8 (fun _ _ _ => rfl) (fun a b _ _ => BitVec.ofNat_or) keep_or
        (fun a b h h' => Nat.or_lt_two_pow (n := 8) h h') hx hy
  · subst h
    simp only [E.eval, ha, hb]
    by_cases h8 : w.bits = 8 ∧ s = true
    · obtain ⟨h8, rfl⟩ := h8
      rw [h8] at hx hy ⊢
      exact byte_ok (op := .xor) (g := Nat.xor) (bv := (· ^^^ ·)) (b8 := (· ^^^ ·)) (fun _ _ _ => rfl) keep_xor
        (fun _ _ => BitVec.signExtend_xor) (fun _ _ => (BitVec.toNat_xor _ _).symm) hx hy
    · exact bits_ok (op := .xor) (g := Nat.xor) (bv := (· ^^^ ·)) h8 (fun _ _ _ => rfl) (fun a b _ _ => BitVec.ofNat_xor) keep_xor
        (fun a b h h' => Nat.xor_lt_two_pow (n := 8) h h') hx hy
  · subst h
    have h1 := not_ok (s := s) (w := w) (x := x)
    rw [wrapE_ok (z := -1 - x) (by simp only [E.eval, ha, ones]; exact h1.1), h1.2]
    rfl

theorem ne_not (m : Nat) (a b : BitVec 64) : CmpOp.ne.run m a b = !CmpOp.eq.run m a b := rfl

theorem boolVal (B : Ir.Tables) {t : Ir.Ty} (hk : B.types.key t = .bool) (c : Prop) [Decidable c] :
    (B.types.key t).val (if c then 1 else 0) = .bool (decide c) := by
  rw [hk]; by_cases h : c <;> simp [h, Ir.Key.val]

theorem bit_word (b : Bool) : keep 1 (wordOf (.bool b)) = bit b := by cases b <;> decide

theorem bit_ops (a b : Bool) :
    BinOp.and.run 1 (bit a) (bit b) = bit (a && b) ∧ BinOp.or.run 1 (bit a) (bit b) = bit (a || b) ∧
    BinOp.xor.run 1 (bit a) (bit b) = bit (a ^^ b) ∧ BinOp.xor.run 1 (bit a) (keep 1 (BitVec.allOnes 64)) = bit (!a) := by
  cases a <;> cases b <;> decide

theorem boolE_ok {o : Ir.Total} {ty arg : Ir.Ty} (hk : B.types.key ty = .bool) {a b v : E} {x y : Bool} {va vb : Ir.Val}
    (ha : a.eval ρ = bit x) (hb : o ≠ .not → b.eval ρ = bit y)
    (hva : va = .bool x ∨ va = .int (if x then 1 else 0)) (hvb : vb = .bool y ∨ vb = .int (if y then 1 else 0))
    (h : boolE o a b = some v) :
    ∃ z, o.run B.types ty arg va vb = .bool z ∧ v.eval ρ = bit z := by
  cases o <;> simp only [boolE, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · refine ⟨x && y, ?_, by simp only [E.eval, ha, hb (by simp), (bit_ops x y).1]⟩
    show (B.types.key ty).val ((B.types.key ty).it.wrap _) = _
    rw [hk]; rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;> cases x <;> cases y <;> rfl
  · refine ⟨x || y, ?_, by simp only [E.eval, ha, hb (by simp), (bit_ops x y).2.1]⟩
    show (B.types.key ty).val ((B.types.key ty).it.wrap _) = _
    rw [hk]; rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;> cases x <;> cases y <;> rfl
  · refine ⟨x ^^ y, ?_, by simp only [E.eval, ha, hb (by simp), (bit_ops x y).2.2.1]⟩
    show (B.types.key ty).val ((B.types.key ty).it.wrap _) = _
    rw [hk]; rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;> cases x <;> cases y <;> rfl
  · refine ⟨!x, ?_, by simp only [E.eval, ha, ones, (bit_ops x false).2.2.2]⟩
    show (B.types.key ty).val ((B.types.key ty).it.wrap _) = _
    rw [hk]; rcases hva with rfl | rfl <;> cases x <;> rfl
  · refine ⟨!(x ^^ y), ?_, by simp only [E.eval, ha, hb (by simp), ones, (bit_ops x y).2.2.1, (bit_ops (x ^^ y) false).2.2.2]⟩
    show Ir.Val.bool (va.same vb) = _
    rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;> cases x <;> cases y <;> rfl
  · refine ⟨x ^^ y, ?_, by simp only [E.eval, ha, hb (by simp), (bit_ops x y).2.2.1]⟩
    show Ir.Val.bool (!va.same vb) = _
    rcases hva with rfl | rfl <;> rcases hvb with rfl | rfl <;> cases x <;> cases y <;> rfl

end PtxLeaf
