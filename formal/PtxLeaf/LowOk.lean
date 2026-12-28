import PtxLeaf.Turn
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Kit} {ρ : Rho}

theorem sext_W {m : Nat} (h : Wide m) {z : Int} (hz : (Ir.IT.mk true m).fits z = true) : sext m (W m z) = BitVec.ofInt 64 z := by
  apply BitVec.eq_of_toInt_eq
  have h1 : (sext m (W m z)).toInt = z := Z_W h hz
  rw [h1, BitVec.toInt_ofInt]
  rw [fits_iff] at hz
  simp only [ite_true] at hz
  symm
  apply Int.bmod_eq_of_le <;> rcases h.or with rfl | rfl | rfl <;> omega

theorem W_grow {m n : Nat} (h : Wide m) (k : Wide n) (hmn : m ≤ n) {z : Int} (hz : (Ir.IT.mk false m).fits z = true) : W m z = W n z := by
  apply BitVec.eq_of_toNat_eq
  have h1 := N_W h z
  have h2 := N_W k z
  have e1 : N m (W m z) = (W m z).toNat := by unfold N W; rw [keep_self]
  have e2 : N n (W n z) = (W n z).toNat := by unfold N W; rw [keep_self]
  rw [e1] at h1
  rw [e2] at h2
  rw [fits_iff] at hz
  simp only [Bool.false_eq_true, ite_false] at hz
  rcases h.or with rfl | rfl | rfl <;> rcases k.or with rfl | rfl | rfl <;> omega

theorem fits_up {s : Bool} {w : Ir.IntW} {z : Int} (hz : (Ir.IT.mk s w.bits).fits z = true) : (Ir.IT.mk s (regW w.bits)).fits z = true := by
  rw [fits_iff] at hz ⊢
  cases w <;> cases s <;> simp only [regW, Ir.IntW.bits, Bool.false_eq_true, ite_true, ite_false] at * <;> simp at * <;> omega

theorem castInt_ok {s1 s2 : Bool} {w1 w2 : Ir.IntW} {a : E} {z : Int} (hz : (Ir.IT.mk s1 w1.bits).fits z = true)
    (ha : a.eval ρ = W (regW w1.bits) z) :
    (castInt s1 w1.bits s2 w2.bits a).eval ρ = W (regW w2.bits) ((Ir.IT.mk s2 w2.bits).wrap z) := by
  unfold castInt
  apply wrapE_ok
  have h1 : Wide (regW w1.bits) := regW_wide
  have h2 : Wide (regW w2.bits) := regW_wide
  have hz' := fits_up hz
  generalize regW w1.bits = m1 at *
  generalize regW w2.bits = m at *
  cases s1
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false, mkZx_ok, ha]
    by_cases h : m ≤ m1
    · rw [Nat.min_eq_right h, W, keep_ge h]; rfl
    · have h : m1 ≤ m := by omega
      rw [Nat.min_eq_left h, W_keep, W_grow h1 h2 h hz']
  · by_cases h : m1 < m
    · simp only [h, decide_true, Bool.and_self, ite_true, E.eval, ha, sext_W h1 hz']; rfl
    · simp only [h, decide_false, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, mkZx_ok, ha]
      rw [W, keep_ge (by omega)]; rfl

theorem W_bit {m : Nat} (h : Wide m) (b : Bool) : W m (if b then 1 else 0) = bit b := by
  rcases h.or with rfl | rfl | rfl <;> cases b <;> decide

theorem sel_bit (b : Bool) (x y : BitVec 64) : (if bit b = 0#64 then y else x) = if b then x else y := by
  cases b <;> simp [bit]

theorem lowCast_ok {t : Ir.Ty} {a : Ir.Opnd} {l : Low} {m : Ir.Mem} {c : Ir.Cast} (hc : c = .exact ∨ c = .wrap)
    (h : Seen K B ρ a.uses) (k : lowCast K t a = some l) :
    Obeys ρ m l (.val (some (c.run B.types t (Ir.opnd F B ρ.env a))) m) := by
  unfold lowCast at k
  split at k
  · rename_i s w x hk
    split at k
    · rename_i s1 w1 hx
      cases k
      obtain ⟨z, h1, h2, h3⟩ := intArg_ok (F := F) (s := s1) (w := w1) (o := .val x) (e := .v x (regW w1.bits)) h (by
        simp [Kit.intArg, hx])
      refine ⟨rfl, rfl, _, rfl, ?_⟩
      rw [castInt_ok h2 h3, h1]
      rcases hc with rfl | rfl <;> simp only [Ir.Cast.run, ← h.tab, hk, Ir.Key.isInt, ite_true] <;> rfl
    · rename_i hx
      cases k
      obtain ⟨b, h1, h2⟩ := boolArg_ok (F := F) (o := .val x) (e := .v x 1) h (by simp [Kit.boolArg, hx])
      refine ⟨rfl, rfl, _, rfl, ?_⟩
      rw [wrapE_ok (z := if b then 1 else 0)]
      · rcases h1 with h1 | h1 <;> rw [h1] <;>
        rcases hc with rfl | rfl <;> simp only [Ir.Cast.run, ← h.tab, hk, Ir.Key.isInt, ite_true] <;> rfl
      · rw [W_bit regW_wide]
        show (if E.eval ρ (.v x 1) = 0#64 then 0#64 else 1#64) = _
        rw [h2, sel_bit]; cases b <;> rfl
    · cases k
  · cases k

theorem to_thin {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} (h : (match T.key t with | .ref _ u | .ptr _ u => !T.wide u | _ => false) = true)
    (hv : (∃ a, v = .addr a) ∨ ∃ z, v = .int z) : Ir.Cast.run T t .exact v = .addr v.word := by
  unfold Ir.Cast.run
  split at h
  · rename_i m u hk
    rw [hk]
    rcases hv with ⟨a, rfl⟩ | ⟨z, rfl⟩ <;> rfl
  · rename_i m u hk
    rw [hk]
    rcases hv with ⟨a, rfl⟩ | ⟨z, rfl⟩ <;> rfl
  · cases h

theorem lowPtr_ok {t : Ir.Ty} {a : Ir.Opnd} {l : Low} {m : Ir.Mem} (h : Seen K B ρ a.uses) (k : lowPtr K t a = some l) :
    Obeys ρ m l (.val (some (Ir.Cast.run B.types t .exact (Ir.opnd F B ρ.env a))) m) := by
  unfold lowPtr at k
  split at k
  · rename_i ht
    have ht' : (match B.types.key t with | .ref _ u | .ptr _ u => !B.types.wide u | _ => false) = true := by
      rw [← h.tab]; exact ht
    split at k
    · rename_i x
      split at k
      · rename_i u hu
        split at k
        · rename_i hx
          cases k
          obtain ⟨p, hp⟩ := has_thin hx (h.typed x (by simp [Ir.Opnd.uses]) u hu)
          have hp' : Ir.opnd F B ρ.env (.val x) = .addr p := hp
          refine ⟨rfl, rfl, _, rfl, ?_⟩
          rw [hp', to_thin ht' (.inl ⟨_, rfl⟩)]
          show keep 64 p = keep 64 (wordOf (ρ.env.val x))
          rw [hp]; rfl
        · split at k
          · rename_i s w hk
            split at k
            · cases k
              obtain ⟨z, hz, _⟩ := has_int hk (h.typed x (by simp [Ir.Opnd.uses]) u hu)
              have hz' : Ir.opnd F B ρ.env (.val x) = .int z := hz
              refine ⟨rfl, rfl, _, rfl, ?_⟩
              rw [hz', to_thin ht' (.inr ⟨_, rfl⟩)]
              show keep 64 _ = keep 64 (wordOf (ρ.env.val x))
              rw [hz]; rfl
            · cases k
          · cases k
      · cases k
    · rename_i z u
      split at k
      · rename_i hl
        cases k
        have hz : Ir.opnd F B ρ.env (.int z u) = .int z := by
          cases u with
          | none => rfl
          | some u =>
            simp only [Kit.litInt] at hl
            simp only [Ir.opnd]
            rw [← h.tab]
            split at hl
            · rename_i hk; rw [hk]; rfl
            · cases hl
        refine ⟨rfl, rfl, _, rfl, ?_⟩
        rw [hz, to_thin ht' (.inr ⟨_, rfl⟩)]
        exact keep_top (Nat.le_refl _) _
      · cases k
    · cases k
  · split at k
    · rename_i s w e hk hp
      cases k
      obtain ⟨p, h1, h2⟩ := ptrArg_ok (F := F) h hp
      refine ⟨rfl, rfl, _, rfl, ?_⟩
      show _ = (castInt false Ir.IntW.w64.bits s w.bits e).eval ρ
      rw [castInt_ok (s1 := false) (w1 := .w64) (z := (p.toNat : Int)), h1]
      · simp only [Ir.Cast.run, ← h.tab, hk, Ir.Key.isInt, ite_true]; rfl
      · rw [fits_iff]
        have := p.isLt
        simp only [Bool.false_eq_true, ite_false, Ir.IntW.bits]
        omega
      · rw [h2]
        show _ = W 64 _
        rw [W_toNat]; exact (Ptx.keep_64 _).symm
    · cases k

theorem isTrue_of {v : Ir.Val} {b : Bool} (h : v = .bool b ∨ v = .int (if b then 1 else 0)) : v.isTrue = b := by
  rcases h with rfl | rfl <;> cases b <;> rfl

theorem word_bit {v : Ir.Val} {b : Bool} (h : v = .bool b ∨ v = .int (if b then 1 else 0)) : keep 1 (wordOf v) = bit b := by
  rcases h with rfl | rfl <;> cases b <;> decide

theorem lowSelect_ok {t : Ir.Ty} {c a b : Ir.Opnd} {l : Low} {m : Ir.Mem}
    (hc : Seen K B ρ c.uses) (ha : Seen K B ρ a.uses) (hb : Seen K B ρ b.uses) (k : lowSelect K t c a b = some l) :
    Obeys ρ m l (.val (some (if (Ir.opnd F B ρ.env c).isTrue then Ir.opnd F B ρ.env a else Ir.opnd F B ρ.env b)) m) := by
  unfold lowSelect at k
  split at k
  · rename_i s w hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨ec, hec, ea, hea, eb, heb, rfl⟩ := k
    obtain ⟨p, p1, p2⟩ := boolArg_ok (F := F) hc hec
    obtain ⟨x, x1, _, x3⟩ := intArg_ok (F := F) ha hea
    obtain ⟨y, y1, _, y3⟩ := intArg_ok (F := F) hb heb
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    simp only [E.eval, p2, sel_bit, isTrue_of p1, x1, y1, x3, y3]
    cases p <;> rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨ec, hec, ea, hea, eb, heb, rfl⟩ := k
    obtain ⟨p, p1, p2⟩ := boolArg_ok (F := F) hc hec
    obtain ⟨x, x1, x2⟩ := boolArg_ok (F := F) ha hea
    obtain ⟨y, y1, y2⟩ := boolArg_ok (F := F) hb heb
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    simp only [E.eval, p2, x2, y2, ones, isTrue_of p1, (bit_ops p false).2.2.2, (bit_ops (!p) y).1, (bit_ops p x).1,
      (bit_ops (!p && y) (p && x)).2.1]
    cases p
    · simp only [Bool.false_eq_true, ite_false, word_bit y1]; cases y <;> rfl
    · simp only [ite_true, word_bit x1]; cases x <;> rfl
  · cases k

theorem keyVal_int {s : Bool} {w : Ir.IntW} (z : Int) : (Ir.Key.int s w).val z = .int z := rfl

theorem lowOne_ok {o : Ir.Total} {t : Ir.Ty} {a : Ir.Opnd} {l : Low} {m : Ir.Mem} {ta : Ir.Ty} {vb : Ir.Val}
    (ha : Seen K B ρ a.uses) (k : lowOne K o t a = some l) :
    Obeys ρ m l (.val (some (o.run B.types t ta (Ir.opnd F B ρ.env a) vb)) m) := by
  unfold lowOne at k
  split at k
  · rename_i s w hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨ea, hea, v, hv, rfl⟩ := k
    obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) ha hea
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    have run : o.run B.types t ta (.int x) vb = .int (o.int ⟨s, w.bits⟩ x vb.toInt) := by
      cases o <;> simp [oneE, countE, turnE] at hv <;>
        simp only [Ir.Total.run, ← ha.tab, hk, Ir.Key.it, keyVal_int, Ir.Val.toInt]
    rw [x1, run, oneE_ok (s := s) (y := vb.toInt) x2 x3 hv]
    rfl
  · cases k

theorem lowRot_ok {o : Ir.Total} {t : Ir.Ty} {a b : Ir.Opnd} {l : Low} {m : Ir.Mem} {ta : Ir.Ty} (ho : o = .rotl ∨ o = .rotr)
    (ha : Seen K B ρ a.uses) (hb : Seen K B ρ b.uses) (k : lowRot K o t a b = some l) :
    Obeys ρ m l (.val (some (o.run B.types t ta (Ir.opnd F B ρ.env a) (Ir.opnd F B ρ.env b))) m) := by
  unfold lowRot at k
  split at k
  · rename_i s w hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
    obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) ha hea
    obtain ⟨y, y1, y2, y3⟩ := intArg_ok (F := F) hb heb
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    have run : o.run B.types t ta (.int x) (.int y) = .int (o.int ⟨s, w.bits⟩ x y) := by
      rcases ho with rfl | rfl <;> simp only [Ir.Total.run, ← ha.tab, hk, Ir.Key.it, keyVal_int, Ir.Val.toInt]
    rw [x1, y1, run, rotE_ok (s := s) x3 y3 hv]
    rfl
  · cases k

theorem lowTotal_ok {o : Ir.Total} {t : Ir.Ty} {tys : List (Option Ir.Ty)} {a b : Ir.Opnd} {l : Low} {m : Ir.Mem} {ta : Ir.Ty} {vb : Ir.Val}
    (ha : Seen K B ρ a.uses) (hb : Seen K B ρ b.uses) (hvb : o ≠ .not → vb = Ir.opnd F B ρ.env b) (k : lowTotal K o t tys a b = some l) :
    Obeys ρ m l (.val (some (o.run B.types t ta (Ir.opnd F B ρ.env a) vb)) m) := by
  unfold lowTotal at k
  split at k
  · rename_i s w hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
    obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) ha hea
    unfold Kit.second at heb
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    have run : ∀ y, (o ≠ .not → vb = .int y) →
        o.run B.types t ta (.int x) vb = .int (o.int ⟨s, w.bits⟩ x y) := fun y hy => by
      by_cases hn : o = .not
      · subst hn
        simp only [Ir.Total.run, ← ha.tab, hk, Ir.Key.it, keyVal_int, Ir.Val.toInt]; rfl
      · rw [hy hn]
        cases o <;> simp only [totalInt, reduceCtorEq] at hv <;>
          simp only [Ir.Total.run, ← ha.tab, hk, Ir.Key.it, keyVal_int, Ir.Val.toInt]
    by_cases hn : o = .not
    · subst hn
      rw [ite_eq_left rfl] at heb
      cases heb
      rw [x1, run x (fun h => absurd rfl h), totalInt_ok x2 x2 x3 x3 hv]
      rfl
    · rw [ite_eq_right hn] at heb
      obtain ⟨y, y1, y2, y3⟩ := intArg_ok (F := F) hb heb
      rw [x1, run y (fun h => by rw [hvb h, y1]), totalInt_ok x2 y2 x3 y3 hv]
      rfl
  · rename_i hk
    have hk' : B.types.key t = .bool := by rw [← ha.tab]; exact hk
    have two : ∀ {ea eb v : E}, K.boolArg a = some ea → K.boolArg b = some eb → o ≠ .not → boolE o ea eb = some v →
        Obeys ρ m ([], some (1, v)) (.val (some (o.run B.types t ta (Ir.opnd F B ρ.env a) vb)) m) := fun {ea eb v} hea heb hn hv => by
      obtain ⟨x, x1, x2⟩ := boolArg_ok (F := F) ha hea
      obtain ⟨y, y1, y2⟩ := boolArg_ok (F := F) hb heb
      obtain ⟨z, z1, z2⟩ := boolE_ok (B := B) (arg := ta) (vb := vb) hk' x2 (fun _ => y2) x1 (by rw [hvb hn]; exact y1) hv
      exact ⟨rfl, rfl, _, rfl, by rw [z1, z2, bit_word]⟩
    split at k
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
      obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
      exact two hea heb (by simp) hv
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
      obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
      exact two hea heb (by simp) hv
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
      obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
      exact two hea heb (by simp) hv
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
      obtain ⟨ea, hea, v, hv, rfl⟩ := k
      obtain ⟨x, x1, x2⟩ := boolArg_ok (F := F) ha hea
      obtain ⟨z, z1, z2⟩ := boolE_ok (B := B) (arg := ta) (o := .not) (b := .k 0#64) (y := false) (vb := .bool false) hk' x2
        (fun h => absurd rfl h) x1 (.inl rfl) hv
      refine ⟨rfl, rfl, _, rfl, ?_⟩
      have z3 : Ir.Total.run B.types t ta .not (Ir.opnd F B ρ.env a) vb = .bool z := z1
      rw [z3, z2, bit_word]
    · rename_i n1 n2 n3 n4
      split at k
      · rename_i s w hp
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
        obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
        obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) ha hea
        obtain ⟨y, y1, y2, y3⟩ := intArg_ok (F := F) hb heb
        have hs := sign_of x2 y2
        have hs' := sign_of y2 x2
        have hvb' := hvb n4
        refine ⟨rfl, rfl, ?_⟩
        rw [hvb', x1, y1]
        have fin : ∀ (z : Bool), o.run B.types t ta (.int x) (.int y) = .bool z → v.eval ρ = bit z →
            ∃ u, some (o.run B.types t ta (.int x) (.int y)) = some u ∧ keep 1 (wordOf u) = v.eval ρ := fun z h1 h2 =>
          ⟨_, rfl, by rw [h1, h2, bit_word]⟩
        cases o <;> simp only [cmpInt, Option.some.injEq, reduceCtorEq] at hv <;> subst hv
        · refine fin (decide (x = y)) ?_ (by rw [mkCmp_ok, x3, y3, hs.2.2])
          show Ir.Val.bool (x == y) = _
          rfl
        · refine fin (!decide (x = y)) ?_ (by rw [mkCmp_ok, x3, y3, ne_not, hs.2.2])
          show Ir.Val.bool (!(x == y)) = _
          rfl
        · exact fin (decide (x < y)) (boolVal B hk' _) (by rw [mkCmp_ok, x3, y3, hs.1])
        · exact fin (decide (x ≤ y)) (boolVal B hk' _) (by rw [mkCmp_ok, x3, y3, hs.2.1])
        · exact fin (decide (y < x)) (boolVal B hk' _) (by rw [mkCmp_ok, x3, y3, hs'.1])
        · exact fin (decide (y ≤ x)) (boolVal B hk' _) (by rw [mkCmp_ok, x3, y3, hs'.2.1])
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
        obtain ⟨ea, hea, eb, heb, v, hv, rfl⟩ := k
        exact two hea heb n4 hv
      · cases k
  · cases k


theorem checkBounds_ok {a b : Ir.Opnd} {ea eb : E} {m : Ir.Mem} (ha : Seen K B ρ a.uses) (hb : Seen K B ρ b.uses)
    (ka : K.countArg a = some ea) (kb : K.countArg b = some eb) :
    Obeys ρ m ([(mkCmp .leU 64 eb ea, 0)], none)
      (if (Ir.opnd F B ρ.env a).toInt < (Ir.opnd F B ρ.env b).toInt then .val none m else .trap .bounds) := by
  obtain ⟨x, x1, _, x3⟩ := countArg_ok (F := F) ha ka
  obtain ⟨y, y1, _, y3⟩ := countArg_ok (F := F) hb kb
  have hc : (mkCmp .leU 64 eb ea).eval ρ = bit (!decide (x < y)) := by
    rw [mkCmp_ok, leU_iff]
    congr 1
    rw [← decide_not, decide_eq_decide]
    omega
  rw [x1, y1]
  show Obeys ρ m _ (if x < y then _ else _)
  by_cases h : x < y
  · rw [ite_eq_left h]
    exact ⟨rfl, by simp only [firstTrap, hc, h, decide_true]; rfl, rfl⟩
  · rw [ite_eq_right h]
    exact ⟨0, by simp only [firstTrap, hc, h, decide_false]; rfl, rfl⟩

theorem ofInt_mul_nat (z : Int) (k : Nat) : BitVec.ofInt 64 (z * k) = BitVec.ofInt 64 z * BitVec.ofNat 64 k := by
  rw [BitVec.ofInt_mul, ofInt_natCast]

theorem low_ok {i : Ir.Inst} {l : Low} {m : Ir.Mem} {fill : Ir.Raw} (A : Axes F ρ.sr) (h : Seen K B ρ (i.args.flatMap Ir.Opnd.uses)) (k : low K i = some l) :
    Obeys ρ m l (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env))) := by
  unfold low at k
  split at k
  · cases k
  rename_i hp
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  simp only at *
  have hT := h.tab
  rw [hT] at hp
  unfold Ir.act
  simp only
  split
  · rename_i hq; exact absurd hq hp
  clear hp
  split at k
  · rename_i t a
    split at k
    · rename_i s w hk
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
      obtain ⟨ea, hea, ⟨cs, v⟩, hv, rfl⟩ := k
      obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) (h.of (fun x hx => by simp; exact hx)) hea
      have hm := arithLow_ok x2 x2 x3 x3 hv
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, x1, Option.getD_some, ← hT, hk, Ir.Key.it, Ir.Val.toInt]
      have e : ∀ y, Ir.Arith.run ⟨s, w.bits⟩ .neg x y = Ir.Arith.run ⟨s, w.bits⟩ .neg x x := fun _ => rfl
      rw [e]
      cases hr : Ir.Arith.run ⟨s, w.bits⟩ .neg x x with
      | ok z => rw [hr] at hm; exact ⟨rfl, hm.1, _, rfl, hm.2.symm⟩
      | trap c => rw [hr] at hm; exact hm
    · cases k
  · rename_i t a b
    obtain ⟨s, w, x, z, h1, h2, h3, h4⟩ := lowShl_ok (F := F) (m := m) true (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) k
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h2, h3, Option.getD_some, h1, Ir.Key.it, Ir.Val.toInt]
    exact h4
  · rename_i t a b
    obtain ⟨s, w, x, z, h1, h2, h3, h4⟩ := lowShl_ok (F := F) (m := m) false (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) k
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h2, h3, Option.getD_some, h1, Ir.Key.it, Ir.Val.toInt]
    exact h4
  · rename_i t a b
    obtain ⟨s, w, x, z, h1, h2, h3, h4⟩ := lowShl_ok (F := F) (m := m) true (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) k
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h2, h3, Option.getD_some, Ir.Total.run, h1, Ir.Key.it, Ir.Val.toInt]
    exact h4
  · rename_i t a b
    obtain ⟨s, w, x, z, h1, h2, h3, h4⟩ := lowShl_ok (F := F) (m := m) false (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) k
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h2, h3, Option.getD_some, Ir.Total.run, h1, Ir.Key.it, Ir.Val.toInt]
    exact h4
  · rename_i o t a b hn _ _
    split at k
    · rename_i s w hk
      split at k
      · cases k
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
      obtain ⟨ea, hea, eb, heb, ⟨cs, v⟩, hv, rfl⟩ := k
      obtain ⟨x, x1, x2, x3⟩ := intArg_ok (F := F) (h.of (fun x hx => by simp; exact .inl hx)) hea
      obtain ⟨y, y1, y2, y3⟩ := intArg_ok (F := F) (h.of (fun x hx => by simp; exact .inr hx)) heb
      have hm := arithLow_ok x2 y2 x3 y3 hv
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, x1, y1, Option.getD_some, ← hT, hk, Ir.Key.it, Ir.Val.toInt]
      cases hr : Ir.Arith.run ⟨s, w.bits⟩ o x y with
      | ok z => rw [hr] at hm; exact ⟨rfl, hm.1, _, rfl, hm.2.symm⟩
      | trap c => rw [hr] at hm; exact hm
    · cases k
  · rename_i t a
    exact lowTotal_ok (h.of (fun x hx => by simp; exact hx)) (h.of (fun x hx => by simp; exact hx)) (fun h => absurd rfl h) k
  · rename_i o t a hn
    exact lowOne_ok (h.of (fun x hx => by simp; exact hx)) k
  · rename_i o t a b hn
    split at k
    · cases k
    rename_i hn
    split at k
    · rename_i hr
      exact lowRot_ok hr (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) k
    exact lowTotal_ok (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) (fun _ => rfl) k
  · rename_i t a
    split at k
    · rename_i hl
      cases k
      exact lowCast_ok (.inl rfl) (h.of (fun x hx => by simp; exact hx)) hl
    · exact lowPtr_ok (h.of (fun x hx => by simp; exact hx)) k
  · rename_i t a
    exact lowCast_ok (.inr rfl) (h.of (fun x hx => by simp; exact hx)) k
  · rename_i t c a b
    exact lowSelect_ok (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr (.inl hx)))
      (h.of (fun x hx => by simp; exact .inr (.inr hx))) k
  · rename_i a t _
    split at k
    · rename_i hk
      cases k
      refine ⟨rfl, rfl, _, rfl, ?_⟩
      rw [← hT, Option.getD_some, hk]
      show keep 32 (BitVec.ofInt 64 ((F.axis a).toNat : Int)) = keep 32 (ρ.sr (sregOf a))
      rw [A a, ofInt_natCast, small_keep (F.axis a).isLt]
    · cases k
  · rename_i t a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨x, hx, rfl⟩ := k
    obtain ⟨p, n, q1, q2, _⟩ := broadArg_ok (F := F) (h.of (fun x hx => by simp; exact hx)) hx
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, q1]
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    rw [q2]; exact keep_top (Nat.le_refl _) p
  · rename_i t a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨x, hx, rfl⟩ := k
    obtain ⟨p, n, q1, _, q2⟩ := broadArg_ok (F := F) (h.of (fun x hx => by simp; exact hx)) hx
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, q1]
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    rw [q2]
    show keep 64 (BitVec.ofInt 64 (n.toNat : Int)) = n
    rw [ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact keep_top (Nat.le_refl _) n
  · rename_i a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨eb, heb, ea, hea, rfl⟩ := k
    exact checkBounds_ok (h.of (fun x hx => by simp; exact .inl hx)) (h.of (fun x hx => by simp; exact .inr hx)) hea heb
  · cases k; exact ⟨_, rfl, kindOf_panicNo _⟩
  · rename_i t a b
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨p, hp, k⟩ := k
    obtain ⟨q, q1, q2⟩ := ptrArg_ok (F := F) (h.of (fun x hx => by simp; exact .inl hx)) hp
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, q1]
    split at k
    · rename_i z u
      split at k
      · rename_i hl
        cases k
        have hz : (Ir.opnd F B ρ.env (.int z u)).toInt = z := by
          obtain ⟨z', h1, h2⟩ : ∃ z', Ir.opnd F B ρ.env (.int z u) = .int z' ∧ z' = z := by
            cases u with
            | none => exact ⟨z, rfl, rfl⟩
            | some u =>
              simp only [Kit.litInt] at hl
              simp only [Ir.opnd]
              rw [← hT]
              split at hl
              · rename_i hk; rw [hk]; exact ⟨z, rfl, rfl⟩
              · cases hl
          rw [h1, h2]; rfl
        refine ⟨rfl, rfl, _, rfl, ?_⟩
        rw [hz, hT]
        simp only [E.eval, q2]
        show keep 64 _ = keep 64 _
        rfl
      · cases k
    · rename_i x
      split at k
      · rename_i s w hx
        split at k
        · rename_i hw
          cases k
          obtain ⟨z, z1, z2, z3⟩ := intArg_ok (F := F) (s := s) (w := w) (o := .val x) (e := .v x (regW w.bits))
            (h.of (fun x hx => by simp; exact .inr hx)) (by simp [Kit.intArg, hx])
          rw [hw] at z3
          refine ⟨rfl, rfl, _, rfl, ?_⟩
          rw [z1, hT]
          have z4 : E.eval ρ (.v x 64) = BitVec.ofInt 64 z := z3.trans (keep_top (Nat.le_refl _) _)
          simp only [E.eval] at z4 ⊢
          simp only [z4, q2]
          show keep 64 (q + BitVec.ofInt 64 (z * _)) = keep 64 (keep 64 (_ * _) + q)
          rw [keep_top (Nat.le_refl _) (_ * _), BitVec.add_comm, ofInt_mul_nat]
        · cases k
      · cases k
    · cases k
  · rename_i j t a
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨p, hp, rfl⟩ := k
    obtain ⟨q, q1, q2⟩ := ptrArg_ok (F := F) (h.of (fun x hx => by simp; exact hx)) hp
    refine ⟨rfl, rfl, _, rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, q1, E.eval, q2, hT]
    rfl
  · cases k

end PtxLeaf
