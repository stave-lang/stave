import PtxLeaf.LowSound
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Kit} {ρ : Rho}

theorem toNat_W {m : Nat} (h : Wide m) (z : Int) : ((W m z).toNat : Int) = z % 2 ^ m := by
  have h1 := N_W h z
  have h2 : N m (W m z) = (W m z).toNat := by unfold N W; rw [keep_self]
  omega

theorem toNat_keep {m : Nat} (h : m ≤ 64) (v : BitVec 64) : (keep m v).toNat = v.toNat % 2 ^ m := N_eq m h v

theorem N_toNat {m : Nat} (h : m ≤ 64) (v : BitVec 64) : N m v = v.toNat % 2 ^ m := N_eq m h v

theorem low32 (v : BitVec 64) : (v.setWidth 32).toNat = v.toNat % 2 ^ 32 := BitVec.toNat_setWidth ..

theorem amount_small {m k : Nat} {c : BitVec 64} (h : c.toNat % 2 ^ 32 = k) (hk : k < m) : amount m c = k := by
  unfold amount; rw [low32, h]; omega

theorem shl_W {m k : Nat} (h : Wide m) {x : Int} {c : BitVec 64} (hc : amount m c = k) :
    BinOp.shl.run m (W m x) c = W m (x * 2 ^ k) := by
  apply run_W h
  have hx := toNat_W h x
  have e : N m (BinOp.shl.run m (W m x) c) = N m (W m x <<< amount m c) := N_run m .shl _ _
  rw [e, hc, N_eq m h.le, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have hd : 2 ^ m ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 h.le
  rw [Nat.mod_mod_of_dvd _ hd]
  push_cast
  rw [hx, Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.mul_emod]

theorem div_fits {s : Bool} {n : Nat} {x : Int} (k : Nat) (h : (Ir.IT.mk s n).fits x = true) : (Ir.IT.mk s n).fits (x / 2 ^ k) = true := by
  rw [fits_iff] at h ⊢
  have hp : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  have h1 : (0 : Int) < 2 ^ (n - 1) := Int.pow_pos (by decide)
  by_cases hx : 0 ≤ x
  · have h2 : x / 2 ^ k ≤ x := Int.ediv_le_self _ hx
    have h3 : 0 ≤ x / 2 ^ k := Int.ediv_nonneg hx (by omega)
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega
  · have h2 : x ≤ x / 2 ^ k := by
      rw [Int.le_ediv_iff_mul_le hp]
      have : x * 2 ^ k ≤ x * 1 := Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
      omega
    have h3 : x / 2 ^ k < 0 := Int.ediv_neg_of_neg_of_pos (by omega) hp
    cases s <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> omega

theorem shrU_W {m k : Nat} (h : Wide m) {x : Int} {c : BitVec 64} (hx : (Ir.IT.mk false m).fits x = true) (hc : amount m c = k) :
    BinOp.shrU.run m (W m x) c = W m (x / 2 ^ k) := by
  apply run_W h
  have h1 := toNat_W h x
  have h2 := N_Wu h hx
  have e : N m (BinOp.shrU.run m (W m x) c) = N m (keep m (W m x) >>> amount m c) := N_run m .shrU _ _
  rw [e, hc, N_eq m h.le, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : ((keep m (W m x)).toNat : Int) = x := h2
  push_cast
  rw [h3]

theorem ofInt_sar {k : Nat} (v : BitVec 64) : v.sshiftRight k = BitVec.ofInt 64 (v.toInt / 2 ^ k) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow]
  have h1 := BitVec.toInt_lt (x := v)
  have h2 := BitVec.le_toInt (x := v)
  have hf : (Ir.IT.mk true 64).fits v.toInt = true := by
    rw [fits_iff]; simp only [ite_true]; omega
  have hf := div_fits k hf
  rw [fits_iff] at hf
  simp only [ite_true] at hf
  symm
  push_cast
  apply Int.bmod_eq_of_le <;> omega

theorem shrS_W {m k : Nat} (h : Wide m) {x : Int} {c : BitVec 64} (hx : (Ir.IT.mk true m).fits x = true) (hc : amount m c = k) :
    BinOp.shrS.run m (W m x) c = W m (x / 2 ^ k) := by
  show keep m ((sext m (W m x)).sshiftRight (amount m c)) = _
  rw [hc, ofInt_sar]
  have : (sext m (W m x)).toInt = x := Z_W h hx
  rw [this]; rfl

theorem fits_reg {s : Bool} {w : Ir.IntW} {z : Int} (hz : (Ir.IT.mk s w.bits).fits z = true) : (Ir.IT.mk s (regW w.bits)).fits z = true := by
  rw [fits_iff] at hz ⊢
  cases w <;> cases s <;> simp only [regW, Ir.IntW.bits, Bool.false_eq_true, ite_true, ite_false] at * <;> simp at * <;> omega

theorem maskAmt_ok {n : Nat} {o : Ir.Opnd} {e : E} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (h : Seen K B ρ o.uses) (k : K.maskAmt n o = some e) :
    ∃ z, Ir.opnd F B ρ.env o = .int z ∧ (e.eval ρ).toNat % 2 ^ 32 = (z % (n : Int)).toNat := by
  cases o with
  | val x =>
    simp only [Kit.maskAmt] at k
    split at k
    · rename_i s w hx
      cases k
      obtain ⟨z, z1, z2, z3⟩ := intArg_ok (F := F) (s := s) (w := w) (o := .val x) (e := .v x (regW w.bits)) h (by simp [Kit.intArg, hx])
      refine ⟨z, z1, ?_⟩
      have hw := toNat_W (regW_wide (w := w)) z
      simp only [E.eval, mkZx_ok, BinOp.run] at z3 ⊢
      rw [z3, toNat_keep (by decide)]
      have e1 : (keep 32 (W (regW w.bits) z) &&& BitVec.ofNat 64 (n - 1)).toNat = ((W (regW w.bits) z).toNat % 2 ^ 32) % n := by
        rw [BitVec.toNat_and, toNat_keep (by decide), BitVec.toNat_ofNat]
        rcases hn with rfl | rfl | rfl | rfl
        · exact Nat.and_two_pow_sub_one_eq_mod _ 3
        · exact Nat.and_two_pow_sub_one_eq_mod _ 4
        · exact Nat.and_two_pow_sub_one_eq_mod _ 5
        · exact Nat.and_two_pow_sub_one_eq_mod _ 6
      rw [e1]
      generalize (W (regW w.bits) z).toNat = q at *
      rcases hn with rfl | rfl | rfl | rfl <;> cases w <;> simp only [regW, Ir.IntW.bits] at hw <;> simp at hw <;> omega
    · cases k
  | int z t =>
    simp only [Kit.maskAmt] at k
    split at k
    · rename_i hl
      cases k
      refine ⟨z, ?_, ?_⟩
      · cases t with
        | none => rfl
        | some t =>
          simp only [Kit.litInt] at hl
          split at hl
          · rename_i hk; simp only [Ir.opnd]; rw [← h.tab, hk]; rfl
          · cases hl
      · simp only [E.eval, BitVec.toNat_ofNat]
        rcases hn with rfl | rfl | rfl | rfl <;> omega
    · cases k
  | _ => cases k

theorem testAmt_ok {n : Nat} {o : Ir.Opnd} {p e : E} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64) (h : Seen K B ρ o.uses) (k : K.testAmt n o = some (p, e)) :
    ∃ z, Ir.opnd F B ρ.env o = .int z ∧ (if 0 ≤ z ∧ z < n then p.eval ρ = 0#64 ∧ (e.eval ρ).toNat % 2 ^ 32 = z.toNat else p.eval ρ ≠ 0#64) := by
  cases o with
  | val x =>
    simp only [Kit.testAmt] at k
    split at k
    · rename_i s w hx
      cases k
      obtain ⟨z, z1, z2, z3⟩ := intArg_ok (F := F) (s := s) (w := w) (o := .val x) (e := .v x (regW w.bits)) h (by simp [Kit.intArg, hx])
      refine ⟨z, z1, ?_⟩
      have hw := toNat_W (regW_wide (w := w)) z
      have hN : N (regW w.bits) (W (regW w.bits) z) = (W (regW w.bits) z).toNat := by unfold N W; rw [keep_self]
      have hn2 : N (regW w.bits) (BitVec.ofNat 64 n) = n := by
        rw [N_eq _ regW_wide.le, BitVec.toNat_ofNat]
        rcases hn with rfl | rfl | rfl | rfl <;> cases w <;> decide
      rw [mkCmp_ok, mkZx_ok, z3, leU_iff, hN, show E.eval ρ (.k (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n from rfl, hn2, toNat_keep (by decide)]
      rw [fits_iff] at z2
      generalize (W (regW w.bits) z).toNat = q at *
      split
      · rename_i hz
        have : ¬n ≤ q := by
          cases w <;> simp only [regW, Ir.IntW.bits] at hw <;> simp at hw <;> omega
        refine ⟨by rw [decide_eq_false this]; rfl, ?_⟩
        rcases hn with rfl | rfl | rfl | rfl <;> cases w <;> simp only [regW, Ir.IntW.bits] at hw <;> simp at hw <;> omega
      · rename_i hz
        have : n ≤ q := by
          rcases hn with rfl | rfl | rfl | rfl <;> cases w <;> cases s <;>
            simp only [regW, Ir.IntW.bits, Bool.false_eq_true, ite_true, ite_false] at hw z2 <;> simp at hw z2 <;> omega
        rw [decide_eq_true this]; decide
    · cases k
  | int z t =>
    simp only [Kit.testAmt] at k
    split at k
    · rename_i hl
      have ho : Ir.opnd F B ρ.env (.int z t) = .int z := by
        cases t with
        | none => rfl
        | some t =>
          simp only [Kit.litInt] at hl
          split at hl
          · rename_i hk; simp only [Ir.opnd]; rw [← h.tab, hk]; rfl
          · cases hl
      refine ⟨z, ho, ?_⟩
      split at k
      · rename_i hz
        cases k
        rw [ite_eq_left hz]
        refine ⟨rfl, ?_⟩
        simp only [E.eval, BitVec.toNat_ofNat]
        rcases hn with rfl | rfl | rfl | rfl <;> omega
      · rename_i hz
        cases k
        rw [ite_eq_right hz]
        show (1#64 : BitVec 64) ≠ 0#64
        decide
    · cases k
  | _ => cases k

theorem bits_cases (w : Ir.IntW) : w.bits = 8 ∨ w.bits = 16 ∨ w.bits = 32 ∨ w.bits = 64 := by cases w <;> decide

theorem shlE_ok {s : Bool} {w : Ir.IntW} {a c : E} {x : Int} {k : Nat} (ha : a.eval ρ = W (regW w.bits) x) (hk : k < w.bits)
    (hc : (c.eval ρ).toNat % 2 ^ 32 = k) : (shlE s w.bits a c).eval ρ = W (regW w.bits) ((Ir.IT.mk s w.bits).wrap (x * 2 ^ k)) := by
  have hle : w.bits ≤ regW w.bits := by cases w <;> decide
  refine wrapE_ok ?_
  show BinOp.shl.run _ (a.eval ρ) (c.eval ρ) = _
  rw [ha]
  exact shl_W regW_wide (amount_small hc (by omega))

theorem shrE_ok {s : Bool} {w : Ir.IntW} {a c : E} {x : Int} {k : Nat} (ha : a.eval ρ = W (regW w.bits) x) (hx : (Ir.IT.mk s w.bits).fits x = true)
    (hk : k < w.bits) (hc : (c.eval ρ).toNat % 2 ^ 32 = k) : (shrE s w.bits a c).eval ρ = W (regW w.bits) (x / 2 ^ k) := by
  have hle : w.bits ≤ regW w.bits := by cases w <;> decide
  have hf := fits_reg hx
  have hm := amount_small (m := regW w.bits) hc (by omega)
  unfold shrE
  cases s
  · show BinOp.shrU.run _ (a.eval ρ) (c.eval ρ) = _
    rw [ha]; exact shrU_W regW_wide hf hm
  · show BinOp.shrS.run _ (a.eval ρ) (c.eval ρ) = _
    rw [ha]; exact shrS_W regW_wide hf hm

theorem masked_lt {s : Bool} {w : Ir.IntW} (z : Int) : (Ir.IT.mk s w.bits).masked z < w.bits := by
  unfold Ir.IT.masked
  cases w <;> simp only [Ir.IntW.bits] <;> omega

theorem lowShl_ok {arith : Bool} {t : Ir.Ty} {a b : Ir.Opnd} {l : Low} {m : Ir.Mem} (left : Bool) (ha : Seen K B ρ a.uses) (hb : Seen K B ρ b.uses)
    (k : lowShift K arith left t a b = some l) : ∃ s w x z, B.types.key t = .int s w ∧ Ir.opnd F B ρ.env a = .int x ∧ Ir.opnd F B ρ.env b = .int z ∧
      Obeys ρ m l (if arith then (match Ir.Arith.run ⟨s, w.bits⟩ (if left then .shl else .shr) x z with | .ok y => .val (some (.int y)) m | .trap k => .trap k)
        else .val (some (.int (Ir.Total.int ⟨s, w.bits⟩ (if left then .shlWrap else .shrWrap) x z))) m) := by
  unfold lowShift at k
  split at k
  · rename_i s w hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨ea, hea, k⟩ := k
    obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) ha hea
    cases arith
    · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k ⊢
      obtain ⟨c, hc, rfl⟩ := k
      obtain ⟨z, z1, z2⟩ := maskAmt_ok (F := F) (bits_cases w) hb hc
      refine ⟨s, w, x, z, by rw [← ha.tab]; exact hk, x1, z1, rfl, rfl, _, rfl, ?_⟩
      have hlt := masked_lt (s := s) (w := w) z
      cases left
      · exact (shrE_ok x3 x2 hlt z2).symm
      · exact (shlE_ok x3 hlt z2).symm
    · simp only [ite_true, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.exists] at k ⊢
      obtain ⟨p, c, hc, rfl⟩ := k
      obtain ⟨z, z1, z2⟩ := testAmt_ok (F := F) (bits_cases w) hb hc
      refine ⟨s, w, x, z, by rw [← ha.tab]; exact hk, x1, z1, ?_⟩
      by_cases hz : 0 ≤ z ∧ z < w.bits
      · rw [ite_eq_left hz] at z2
        have ham : (Ir.IT.mk s w.bits).amount z = some z.toNat := by unfold Ir.IT.amount; exact ite_eq_left hz
        have hlt : z.toNat < w.bits := by omega
        cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Arith.run, ham]
        · exact ⟨rfl, by simp only [firstTrap, z2.1, ite_true], _, rfl, (shrE_ok x3 x2 hlt z2.2).symm⟩
        · exact ⟨rfl, by simp only [firstTrap, z2.1, ite_true], _, rfl, (shlE_ok x3 hlt z2.2).symm⟩
      · rw [ite_eq_right hz] at z2
        have ham : (Ir.IT.mk s w.bits).amount z = none := by unfold Ir.IT.amount; exact ite_eq_right hz
        cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, Ir.Arith.run, ham] <;>
          exact ⟨3, by simp only [firstTrap, z2, ite_false], rfl⟩
  · cases k

end PtxLeaf
