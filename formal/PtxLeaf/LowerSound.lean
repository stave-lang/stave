import PtxLeaf.Lower
import Ir.Typed
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

theorem regW_wide {w : Ir.IntW} : Wide (regW w.bits) := by cases w <;> exact ⟨by decide⟩

theorem bit_zero (b : Bool) : bit b = 0#64 ↔ b = false := by cases b <;> decide

theorem has_int {T : Ir.Types} {d : Nat} {t : Ir.Ty} {v : Ir.Val} {s : Bool} {w : Ir.IntW} (hk : T.key t = .int s w)
    (h : T.has d t v = true) : ∃ z, v = .int z ∧ (Ir.IT.mk s w.bits).fits z = true := by
  cases d with
  | zero => cases h
  | succ d =>
    unfold Ir.Types.has at h
    rw [hk] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, rfl, h⟩

theorem has_bool {T : Ir.Types} {d : Nat} {t : Ir.Ty} {v : Ir.Val} (hk : T.key t = .bool)
    (h : T.has d t v = true) : ∃ b, v = .bool b := by
  cases d with
  | zero => cases h
  | succ d =>
    unfold Ir.Types.has at h
    rw [hk] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, rfl⟩

theorem has_thin {K : Kit} {d : Nat} {t : Ir.Ty} {v : Ir.Val} (hk : K.thin t = true)
    (h : K.T.has d t v = true) : ∃ a, v = .addr a := by
  cases d with
  | zero => cases h
  | succ d =>
    unfold Ir.Types.has at h
    unfold Kit.thin at hk
    split at hk
    · rename_i hu; rw [hu] at h
      simp only [Bool.not_eq_true'] at hk
      cases v <;> simp only [Bool.false_eq_true, hk] at h
      exact ⟨_, rfl⟩
    · rename_i hu; rw [hu] at h
      simp only [Bool.not_eq_true'] at hk
      cases v <;> simp only [Bool.false_eq_true, hk] at h
      exact ⟨_, rfl⟩
    · cases hk

theorem has_broad {K : Kit} {d : Nat} {t : Ir.Ty} {v : Ir.Val} (hk : K.broad t = true)
    (h : K.T.has d t v = true) : ∃ a n, v = .fat a n := by
  cases d with
  | zero => cases h
  | succ d =>
    unfold Ir.Types.has at h
    unfold Kit.broad at hk
    split at hk
    · rename_i hu; rw [hu] at h
      cases v <;> simp only [Bool.false_eq_true, hk, Bool.not_true] at h
      exact ⟨_, _, rfl⟩
    · rename_i hu; rw [hu] at h
      cases v <;> simp only [Bool.false_eq_true, hk, Bool.not_true] at h
      exact ⟨_, _, rfl⟩
    · cases hk

structure Seen (K : Kit) (B : Ir.Tables) (ρ : Rho) (us : List Nat) : Prop where
  tab : K.T = B.types
  typed : ∀ x ∈ us, ∀ t, K.ty x = some t → K.T.ok t (ρ.env.val x)

theorem Seen.of {K : Kit} {B : Ir.Tables} {ρ : Rho} {us vs : List Nat} (h : Seen K B ρ us) (k : ∀ x ∈ vs, x ∈ us) : Seen K B ρ vs :=
  ⟨h.tab, fun x hx => h.typed x (k x hx)⟩

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Kit} {ρ : Rho}

theorem intArg_ok {s : Bool} {w : Ir.IntW} {o : Ir.Opnd} {e : E} (h : Seen K B ρ o.uses) (k : K.intArg s w.bits o = some e) :
    ∃ z, Ir.opnd F B ρ.env o = .int z ∧ (Ir.IT.mk s w.bits).fits z = true ∧ e.eval ρ = W (regW w.bits) z := by
  cases o with
  | val x =>
    simp only [Kit.intArg, Kit.keyOf] at k
    cases hx : K.ty x with
    | none => rw [hx] at k; simp at k
    | some t =>
      rw [hx] at k
      simp only [Option.map_some] at k
      split at k
      · rename_i s' w' hkey
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
        obtain ⟨⟨rfl, hb⟩, rfl⟩ := k
        simp only [Option.some.injEq] at hkey
        obtain ⟨z, hz, hf⟩ := has_int hkey (h.typed x (by simp [Ir.Opnd.uses]) t hx)
        refine ⟨z, hz, by rw [← hb]; exact hf, ?_⟩
        show keep _ (wordOf (ρ.env.val x)) = _
        rw [hz]; rfl
      · cases k
  | int z t =>
    simp only [Kit.intArg, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at k
    obtain ⟨⟨hl, hf⟩, rfl⟩ := k
    refine ⟨z, ?_, hf, rfl⟩
    cases t with
    | none => rfl
    | some t =>
      simp only [Kit.litInt] at hl
      simp only [Ir.opnd]
      rw [← h.tab]
      split at hl
      · rename_i hk; rw [hk]; rfl
      · cases hl
  | _ => cases k

theorem boolArg_ok {o : Ir.Opnd} {e : E} (h : Seen K B ρ o.uses) (k : K.boolArg o = some e) :
    ∃ b, (Ir.opnd F B ρ.env o = .bool b ∨ Ir.opnd F B ρ.env o = .int (if b then 1 else 0)) ∧ e.eval ρ = bit b := by
  cases o with
  | val x =>
    simp only [Kit.boolArg, Kit.keyOf, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.some.injEq] at k
    obtain ⟨⟨t, ht, hk⟩, rfl⟩ := k
    obtain ⟨b, hb⟩ := has_bool hk (h.typed x (by simp [Ir.Opnd.uses]) t ht)
    refine ⟨b, .inl hb, ?_⟩
    show keep _ (wordOf (ρ.env.val x)) = _
    rw [hb]; cases b <;> rfl
  | int z t =>
    simp only [Kit.boolArg, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, Bool.or_eq_true, beq_iff_eq] at k
    obtain ⟨⟨hl, hz⟩, rfl⟩ := k
    refine ⟨z != 0, ?_, rfl⟩
    cases t with
    | none => right; rcases hz with rfl | rfl <;> rfl
    | some t =>
      left
      simp only [Kit.litBool, beq_iff_eq] at hl
      simp only [Ir.opnd]
      rw [← h.tab, hl]; rfl
  | _ => cases k

theorem ptrArg_ok {o : Ir.Opnd} {e : E} (h : Seen K B ρ o.uses) (k : K.ptrArg o = some e) :
    ∃ a, Ir.opnd F B ρ.env o = .addr a ∧ e.eval ρ = a := by
  cases o with
  | val x =>
    simp only [Kit.ptrArg] at k
    cases hx : K.ty x with
    | none => rw [hx] at k; cases k
    | some t =>
      rw [hx] at k
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨ht, rfl⟩ := k
      obtain ⟨a, ha⟩ := has_thin ht (h.typed x (by simp [Ir.Opnd.uses]) t hx)
      refine ⟨a, ha, ?_⟩
      show keep _ (wordOf (ρ.env.val x)) = _
      rw [ha]; exact keep_top (Nat.le_refl _) a
  | _ => cases k

theorem broadArg_ok {o : Ir.Opnd} {x : Nat} (h : Seen K B ρ o.uses) (k : K.broadArg o = some x) :
    ∃ a n, Ir.opnd F B ρ.env o = .fat a n ∧ (E.v x 64).eval ρ = a ∧ (E.hi x).eval ρ = n := by
  cases o with
  | val y =>
    simp only [Kit.broadArg] at k
    cases hy : K.ty y with
    | none => rw [hy] at k; cases k
    | some t =>
      rw [hy] at k
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
      obtain ⟨ht, rfl⟩ := k
      obtain ⟨a, n, ha⟩ := has_broad ht (h.typed y (by simp [Ir.Opnd.uses]) t hy)
      refine ⟨a, n, ha, ?_, ?_⟩
      · show keep _ (wordOf (ρ.env.val y)) = _
        rw [ha]; exact keep_top (Nat.le_refl _) a
      · show highOf (ρ.env.val y) = _
        rw [ha]; rfl
  | _ => cases k

theorem countArg_ok {o : Ir.Opnd} {e : E} (h : Seen K B ρ o.uses) (k : K.countArg o = some e) :
    ∃ z, Ir.opnd F B ρ.env o = .int z ∧ 0 ≤ z ∧ (N 64 (e.eval ρ) : Int) = z := by
  cases o with
  | val x =>
    simp only [Kit.countArg] at k
    split at k
    · rename_i w hk
      cases k
      obtain ⟨z, h1, h2, h3⟩ := intArg_ok (F := F) (s := false) (w := w) (o := .val x) (e := .v x (regW w.bits)) h (by
        simp [Kit.intArg, hk])
      refine ⟨z, h1, ?_, ?_⟩
      · rw [fits_iff] at h2; simp only [Bool.false_eq_true, ite_false] at h2; omega
      · rw [h3]
        have hN := N_W regW_wide (m := regW w.bits) z
        have hle : N 64 (W (regW w.bits) z) = N (regW w.bits) (W (regW w.bits) z) := by
          unfold N W; rw [keep_self, keep_top (Nat.le_refl 64)]
        rw [hle, hN]
        rw [fits_iff] at h2
        simp only [Bool.false_eq_true, ite_false] at h2
        cases w <;> simp only [regW, Ir.IntW.bits] at * <;> simp <;> omega
    · cases k
  | int z t =>
    simp only [Kit.countArg, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq] at k
    obtain ⟨⟨hl, hf⟩, rfl⟩ := k
    refine ⟨z, ?_, ?_, N_Wu ⟨.inr (.inr rfl)⟩ hf⟩
    · cases t with
      | none => rfl
      | some t =>
        simp only [Kit.litInt] at hl
        simp only [Ir.opnd]
        rw [← h.tab]
        split at hl
        · rename_i hk; rw [hk]; rfl
        · cases hl
    · rw [fits_iff] at hf; simp only [Bool.false_eq_true, ite_false] at hf; omega
  | _ => cases k

def Meets (ρ : Rho) (m : Nat) (cs : List (E × Nat)) (v : E) : Ir.Res → Prop
  | .ok z => firstTrap ρ cs = none ∧ v.eval ρ = W m z
  | .trap k => ∃ c, firstTrap ρ cs = some c ∧ kindOf c = k

theorem meets_keep {m : Nat} {t : Ir.IT} {z : Int} {c v : E} (hc : c.eval ρ = bit (!t.fits z)) (hv : v.eval ρ = W m z) :
    Meets ρ m [(c, 1)] v (t.keep z) := by
  unfold Ir.IT.keep
  by_cases h : t.fits z = true
  · rw [ite_eq_left h]
    refine ⟨?_, hv⟩
    simp only [firstTrap, hc, h]; rfl
  · rw [ite_eq_right h]
    refine ⟨1, ?_, rfl⟩
    simp only [Bool.not_eq_true] at h
    simp only [firstTrap, hc, h]; rfl

theorem small8 {s : Bool} {x : Int} (h : (Ir.IT.mk s 8).fits x = true) : -128 ≤ x ∧ x ≤ 255 ∧ (s = true → x ≤ 127) ∧ (s = false → 0 ≤ x) := by
  rw [fits_iff] at h; cases s <;> simp at h ⊢ <;> omega

theorem narrow_ok {s : Bool} {v : E} {z : Int} (hv : v.eval ρ = W 16 z) (h : -16384 ≤ z ∧ z ≤ 65535) (h1 : s = true → z ≤ 16384)
    (h2 : s = false → 0 ≤ z) : (narrow s v).eval ρ = bit (!(Ir.IT.mk s 8).fits z) := by
  unfold narrow
  cases s
  · simp only [Bool.false_eq_true, ite_false, mkCmp_ok]
    show bit (CmpOp.ltU.run 16 255#64 (v.eval ρ)) = _
    rw [hv, narrowU ⟨h2 rfl, h.2⟩]
  · simp only [ite_true, mkCmp_ok]
    show bit (CmpOp.ne.run 16 (keep 16 (sext 8 (v.eval ρ))) (v.eval ρ)) = _
    rw [hv, narrowS ⟨h.1, h1 rfl⟩]

theorem prod8 {s : Bool} {x y : Int} (hx : (Ir.IT.mk s 8).fits x = true) (hy : (Ir.IT.mk s 8).fits y = true) :
    -16384 ≤ x * y ∧ x * y ≤ 65535 ∧ (s = true → x * y ≤ 16384) ∧ (s = false → 0 ≤ x * y) := by
  have h1 := small8 hx
  have h2 := small8 hy
  cases s
  · have := mul_le (h1.2.2.2 rfl) (h2.2.2.2 rfl) h1.2.1 h2.2.1
    have := Int.mul_nonneg (h1.2.2.2 rfl) (h2.2.2.2 rfl)
    simp; omega
  · have := h1.2.2.1 rfl
    have := h2.2.2.1 rfl
    have := abs_mul (x := x) (y := y) (B := 128) (by omega) (by omega)
    simp; omega

theorem run_sub_zero {m : Nat} (h : Wide m) (x : Int) : BinOp.sub.run m 0#64 (W m x) = W m (-x) := by
  have h0 : (0#64 : BitVec 64) = W m 0 := by rcases h.or with rfl | rfl | rfl <;> decide
  rw [h0, sub_W h]; congr 1; omega

theorem eq_min {w : Ir.IntW} {x : Int} (hx : (Ir.IT.mk true w.bits).fits x = true) :
    CmpOp.eq.run (regW w.bits) (W (regW w.bits) x) (W (regW w.bits) (-(2 ^ (w.bits - 1)))) = !(Ir.IT.mk true w.bits).fits (-x) := by
  rw [eq_iff, Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, fits_iff]
  have h1 := N_W regW_wide (m := regW w.bits) x
  have h2 := N_W regW_wide (m := regW w.bits) (-(2 ^ (w.bits - 1)))
  rw [fits_iff] at hx
  simp only [ite_true, decide_eq_true_eq] at *
  generalize N (regW w.bits) (W (regW w.bits) x) = a at *
  generalize N (regW w.bits) (W (regW w.bits) (-(2 ^ (w.bits - 1)))) = b at *
  cases w <;> simp [regW, Ir.IntW.bits] at * <;> omega

theorem quotient {w : Ir.IntW} {a b : E} {x y : Int}
    (hx : (Ir.IT.mk false w.bits).fits x = true) (hy : (Ir.IT.mk false w.bits).fits y = true)
    (ha : a.eval ρ = W (regW w.bits) x) (hb : b.eval ρ = W (regW w.bits) y) :
    (mkCmp .eq (regW w.bits) b (.k 0#64)).eval ρ = bit (decide (y = 0)) ∧
    (E.bin .divU (regW w.bits) a b).eval ρ = W (regW w.bits) (x.tdiv y) ∧ (E.bin .remU (regW w.bits) a b).eval ρ = W (regW w.bits) (x.tmod y) ∧
    (Ir.IT.mk false w.bits).fits (x.tdiv y) = true := by
  have hm : Wide (regW w.bits) := regW_wide
  have up : ∀ {z : Int}, (Ir.IT.mk false w.bits).fits z = true → (Ir.IT.mk false (regW w.bits)).fits z = true := fun {z} hz => by
    rw [fits_iff] at hz ⊢
    cases w <;> simp only [regW, Ir.IntW.bits, Bool.false_eq_true, ite_false] at * <;> simp at * <;> omega
  have h1 := N_Wu hm (up hx)
  have h2 := N_Wu hm (up hy)
  have x0 : 0 ≤ x := by rw [fits_iff] at hx; simp only [Bool.false_eq_true, ite_false] at hx; exact hx.1
  have y0 : 0 ≤ y := by rw [fits_iff] at hy; simp only [Bool.false_eq_true, ite_false] at hy; exact hy.1
  have hq : x.tdiv y = x / y := Int.tdiv_eq_ediv_of_nonneg x0
  have hr : x.tmod y = x % y := Int.tmod_eq_emod_of_nonneg x0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mkCmp_ok, hb, eq_iff]
    congr 1
    have hz : N (regW w.bits) (E.eval ρ (.k 0#64)) = 0 := by unfold N keep; simp [E.eval]
    rw [hz, decide_eq_decide]
    omega
  · rw [hq]
    show keep _ (BitVec.ofNat 64 (N (regW w.bits) (a.eval ρ) / N (regW w.bits) (b.eval ρ))) = keep _ (BitVec.ofInt 64 (x / y))
    rw [ha, hb, ← BitVec.ofInt_natCast]
    congr 2
    push_cast
    rw [h1, h2]
  · rw [hr]
    show keep _ (BitVec.ofNat 64 (N (regW w.bits) (a.eval ρ) % N (regW w.bits) (b.eval ρ))) = keep _ (BitVec.ofInt 64 (x % y))
    rw [ha, hb, ← BitVec.ofInt_natCast]
    congr 2
    push_cast
    rw [h1, h2]
  · rw [hq]
    rw [fits_iff] at hx ⊢
    simp only [Bool.false_eq_true, ite_false] at hx ⊢
    exact ⟨Int.ediv_nonneg x0 y0, Int.le_trans (Int.ediv_le_self _ x0) hx.2⟩

theorem arithLow_ok {o : Ir.Arith} {s : Bool} {w : Ir.IntW} {a b v : E} {cs : List (E × Nat)} {x y : Int}
    (hx : (Ir.IT.mk s w.bits).fits x = true) (hy : (Ir.IT.mk s w.bits).fits y = true)
    (ha : a.eval ρ = W (regW w.bits) x) (hb : b.eval ρ = W (regW w.bits) y) (h : arithLow o s w.bits a b = some (cs, v)) :
    Meets ρ (regW w.bits) cs v (o.run ⟨s, w.bits⟩ x y) := by
  have hm : Wide (regW w.bits) := regW_wide
  have big : w.bits ≠ 8 → regW w.bits = w.bits := by cases w <;> simp [regW, Ir.IntW.bits]
  cases o with
  | add =>
    simp only [arithLow] at h
    simp only [Ir.Arith.run]
    have hv : (E.bin .add (regW w.bits) a b).eval ρ = W (regW w.bits) (x + y) := by
      simp only [E.eval, ha, hb, add_W hm]
    split at h
    · rename_i h8
      cases h
      refine meets_keep ?_ hv
      rw [h8] at hx hy ⊢ hv
      have h1 := small8 hx
      have h2 := small8 hy
      exact narrow_ok hv (by omega) (fun hs => by have := h1.2.2.1 hs; have := h2.2.2.1 hs; omega)
        (fun hs => by have := h1.2.2.2 hs; have := h2.2.2.2 hs; omega)
    · rename_i h8
      split at h
      · rename_i hs
        cases h
        subst hs
        refine meets_keep ?_ hv
        rw [mkCmp_ok]
        simp only [E.eval, ha, hb, add_W hm]
        rw [big h8] at hm ⊢
        rw [over_add hm hx hy]
      · rename_i hs
        cases h
        simp only [Bool.not_eq_true] at hs
        subst hs
        refine meets_keep ?_ hv
        rw [mkCmp_ok]
        simp only [E.eval, ha, hb, add_W hm]
        rw [big h8] at hm ⊢
        rw [carry_add hm hx hy]
  | sub =>
    simp only [arithLow] at h
    simp only [Ir.Arith.run]
    have hv : (E.bin .sub (regW w.bits) a b).eval ρ = W (regW w.bits) (x - y) := by
      simp only [E.eval, ha, hb, sub_W hm]
    split at h
    · rename_i h8
      obtain ⟨h8, rfl⟩ := h8
      cases h
      refine meets_keep ?_ hv
      rw [h8] at hx hy ⊢ hv
      have h1 := small8 hx
      have h2 := small8 hy
      exact narrow_ok hv (by omega) (fun hs => by have := h1.2.2.1 hs; have := h2.2.2.1 hs; omega) (fun hs => by cases hs)
    · rename_i h8
      split at h
      · rename_i hs
        cases h
        subst hs
        refine meets_keep ?_ hv
        rw [mkCmp_ok]
        simp only [E.eval, ha, hb, sub_W hm]
        rw [big (fun e => h8 ⟨e, rfl⟩)] at hm ⊢
        rw [over_sub hm hx hy]
      · rename_i hs
        cases h
        simp only [Bool.not_eq_true] at hs
        subst hs
        refine meets_keep ?_ hv
        rw [mkCmp_ok]
        simp only [ha, hb]
        by_cases h9 : w.bits = 8
        · rw [h9] at hx hy ⊢
          rw [show regW 8 = 16 from rfl, carry_sub8 hx hy]
        · rw [big h9] at hm ⊢
          rw [carry_sub hm hx hy]
  | mul =>
    simp only [arithLow] at h
    simp only [Ir.Arith.run]
    have hv : (E.bin .mul (regW w.bits) a b).eval ρ = W (regW w.bits) (x * y) := by
      simp only [E.eval, ha, hb, mul_W hm]
    split at h
    · rename_i h8
      cases h
      refine meets_keep ?_ hv
      rw [h8] at hx hy ⊢ hv
      have h1 := prod8 hx hy
      exact narrow_ok hv ⟨h1.1, h1.2.1⟩ h1.2.2.1 h1.2.2.2
    · rename_i h8
      split at h
      · rename_i hs
        cases h
        subst hs
        refine meets_keep ?_ hv
        rw [mkCmp_ok]
        simp only [E.eval, ha, hb, mul_W hm]
        rw [big h8] at hm ⊢
        rw [high_mulS hm hx hy]
      · rename_i hs
        cases h
        simp only [Bool.not_eq_true] at hs
        subst hs
        refine meets_keep ?_ hv
        rw [mkCmp_ok]
        simp only [E.eval, ha, hb]
        rw [big h8] at hm ⊢
        rw [high_mulU hm hx hy]
  | neg =>
    simp only [arithLow, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Ir.Arith.run]
    refine meets_keep ?_ ?_
    · rw [mkCmp_ok]
      simp only [E.eval, ha]
      rw [eq_min hx]
    · simp only [E.eval, ha, run_sub_zero hm]
  | div =>
    simp only [arithLow, Option.ite_none_left_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.not_eq_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := quotient hx hy ha hb
    simp only [Ir.Arith.run]
    by_cases h0 : y = 0
    · rw [ite_eq_left h0]
      exact ⟨2, by simp only [firstTrap, h1, h0, decide_true]; rfl, rfl⟩
    · rw [ite_eq_right h0]
      unfold Ir.IT.keep
      rw [ite_eq_left h4]
      exact ⟨by simp only [firstTrap, h1, h0, decide_false]; rfl, h2⟩
  | rem =>
    simp only [arithLow, Option.ite_none_left_eq_some, Option.some.injEq, Prod.mk.injEq, Bool.not_eq_true] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := quotient hx hy ha hb
    simp only [Ir.Arith.run]
    by_cases h0 : y = 0
    · rw [ite_eq_left h0]
      exact ⟨2, by simp only [firstTrap, h1, h0, decide_true]; rfl, rfl⟩
    · rw [ite_eq_right h0, ite_eq_left h4]
      exact ⟨by simp only [firstTrap, h1, h0, decide_false]; rfl, h3⟩
  | _ => cases h

end PtxLeaf
