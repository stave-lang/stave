import A64Leaf.SymA64Trace

set_option autoImplicit false

namespace A64Leaf

def IrEnvRel (T : Ir.Types) (ρ : SymEnv) (irEnv : Ir.Env) (symEnv : List (Ir.Vid × Ir.Ty × SymExpr)) : Prop :=
  ∀ p ∈ symEnv, ∃ v : Ir.Val, irEnv[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2)

def NonNegVarsOk (ρ : SymEnv) (nn : List Nat) : Prop :=
  ∀ id ∈ nn, 0 ≤ (ρ.vars id).toInt

theorem valRep_toInt_eq {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T t v w) :
    match T.key t with
    | .int true _ => v.toInt = w.toInt
    | .int false _ => v.toInt = (w.toNat : Int)
    | .bool => v.toInt = (w.toNat : Int)
    | .char => v.toInt = (w.toNat : Int)
    | .ref _ _ | .ptr _ _ => v.toInt = (w.toNat : Int)
    | _ => False := by
  unfold ValRep at hv
  cases hk : T.key t with
  | int s bw =>
    rw [hk] at hv
    cases v <;> try exact hv.elim
    rename_i z
    obtain ⟨hfit, rfl⟩ := hv
    cases s
    · simp only [Ir.Val.toInt, BitVec.toNat_ofInt]
      have hpos : (0 : Int) ≤ z := by
        unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
        exact hfit.1
      have hlt64 : z < (2 ^ 64 : Int) := by
        unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
        have hb : bw.bits ≤ 64 := by cases bw <;> decide
        have hp : (2 ^ bw.bits : Int) ≤ 2 ^ 64 := by exact_mod_cast Nat.pow_le_pow_right (by omega) hb
        omega
      have hm : z % (2 ^ 64 : Int) = z := Int.emod_eq_of_lt hpos hlt64
      change z = ((z % ((2 ^ 64 : Nat) : Int)).toNat : Int)
      have hm' : z % ((2 ^ 64 : Nat) : Int) = z := by exact_mod_cast hm
      rw [hm', Int.toNat_of_nonneg hpos]
    · simp only [Ir.Val.toInt]
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at hfit
      have hb : bw.bits ≤ 64 := by cases bw <;> decide
      have hp : (2 ^ (bw.bits - 1) : Int) ≤ 2 ^ 63 := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
      have hlo : -(2 ^ 63 : Int) ≤ z := by omega
      have hhi : z < (2 ^ 63 : Int) := by omega
      rw [BitVec.toInt_ofInt]
      have hbmod : ∀ (x : Int), -(2 ^ 63 : Int) ≤ x → x < (2 ^ 63 : Int) → x.bmod (2 ^ 64) = x := by
        intro x h1 h2; unfold Int.bmod; simp only [show (2 ^ 64 : Nat) = 18446744073709551616 from by decide]; omega
      exact (hbmod z hlo hhi).symm
  | bool =>
    rw [hk] at hv
    cases v <;> try exact hv.elim
    rename_i b; subst hv; cases b <;> decide
  | char =>
    rw [hk] at hv
    cases v <;> try exact hv.elim
    rename_i z; obtain ⟨h0, h32, rfl⟩ := hv
    simp only [Ir.Val.toInt, BitVec.toNat_ofInt]
    have hm : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt h0 (by omega)
    rw [hm, Int.toNat_of_nonneg h0]
  | ref _ u =>
    rw [hk] at hv
    cases v <;> try exact hv.elim
    rename_i a; obtain ⟨_, rfl⟩ := hv; rfl
  | ptr _ u =>
    rw [hk] at hv
    cases v <;> try exact hv.elim
    rename_i a; obtain ⟨_, rfl⟩ := hv; rfl
  | _ => rw [hk] at hv; exact hv.elim

theorem valRep_word_eq {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T t v w) : v.word = w := by
  unfold ValRep at hv
  cases hk : T.key t with
  | int s bw =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    exact hv.2.symm
  | bool =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    rename_i b; rw [hv]; cases b <;> rfl
  | char =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    exact hv.2.2.symm
  | ref _ _ =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    exact hv.2.symm
  | ptr _ _ =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    exact hv.2.symm
  | _ => rw [hk] at hv; exact hv.elim

theorem valRep_isTrue_eq {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T t v w) : v.isTrue = (w != 0#64) := by
  have hti := valRep_toInt_eq hv
  unfold ValRep at hv
  cases hk : T.key t with
  | int s bw =>
    rw [hk] at hv hti; cases v <;> try exact hv.elim
    rename_i z; obtain ⟨_, rfl⟩ := hv
    simp only [Ir.Val.isTrue, Ir.Val.toInt] at hti ⊢
    cases s
    · by_cases hz : z = 0
      · subst hz; decide
      · have hw0 : BitVec.ofInt 64 z ≠ 0#64 := fun he => by
          rw [he, show (0#64).toNat = 0 from rfl] at hti; omega
        simp [bne, beq_eq_false_iff_ne.mpr hz, beq_eq_false_iff_ne.mpr hw0]
    · by_cases hz : z = 0
      · subst hz; decide
      · have hw0 : BitVec.ofInt 64 z ≠ 0#64 := fun he => by
          rw [he, show (0#64).toInt = 0 from rfl] at hti; omega
        simp [bne, beq_eq_false_iff_ne.mpr hz, beq_eq_false_iff_ne.mpr hw0]
  | bool =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    rename_i b; rw [hv]; cases b <;> decide
  | char =>
    rw [hk] at hv; cases v <;> try exact hv.elim
    rename_i z; obtain ⟨h0, h32, rfl⟩ := hv
    simp only [Ir.Val.isTrue, Ir.Val.toInt]
    by_cases hz : z = 0
    · subst hz; decide
    · have hw0 : BitVec.ofInt 64 z ≠ 0#64 := fun he => by
        have := congrArg BitVec.toNat he; simp [BitVec.toNat_ofInt] at this; omega
      simp [bne, beq_eq_false_iff_ne.mpr hz, beq_eq_false_iff_ne.mpr hw0]
  | ref _ _ =>
    rw [hk] at hv; cases v with
    | addr a =>
      obtain ⟨_, hw⟩ := hv; subst hw
      simp only [Ir.Val.isTrue, Ir.Val.toInt]
      by_cases ha : w = 0#64
      · rw [ha]; decide
      · have hnz : w.toNat ≠ 0 := fun h0 => ha (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hnz' : (w.toNat : Int) ≠ 0 := by omega
        simp [bne, beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hnz']
    | _ => exact hv.elim
  | ptr _ _ =>
    rw [hk] at hv; cases v with
    | addr a =>
      obtain ⟨_, hw⟩ := hv; subst hw
      simp only [Ir.Val.isTrue, Ir.Val.toInt]
      by_cases ha : w = 0#64
      · rw [ha]; decide
      · have hnz : w.toNat ≠ 0 := fun h0 => ha (BitVec.eq_of_toNat_eq (by simpa using h0))
        have hnz' : (w.toNat : Int) ≠ 0 := by omega
        simp [bne, beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hnz']
    | _ => exact hv.elim
  | _ => rw [hk] at hv; exact hv.elim

theorem valRep_keyEq {T : Ir.Types} {t1 t2 : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (heq : keyEq T (T.key t1) (T.key t2) = true) (hv : ValRep T t1 v w) :
    ValRep T t2 v w := by
  unfold keyEq at heq
  unfold ValRep at hv ⊢
  cases h1 : T.key t1 <;> cases h2 : T.key t2 <;> simp only [h1, h2] at heq hv ⊢
  all_goals try (cases heq)
  · simp only [Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨hs, hb⟩ := heq; subst hs
    cases v with
    | int z => exact ⟨by rw [← hb]; exact hv.1, hv.2⟩
    | _ => exact hv.elim
  · exact hv
  · exact hv
  · cases v with
    | addr a =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at heq
      exact ⟨heq.2, hv.2⟩
    | _ => exact hv.elim
  · cases v with
    | addr a =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at heq
      exact ⟨heq.2, hv.2⟩
    | _ => exact hv.elim

theorem valRep_isScalar {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T t v w) : isScalarTy T t = true := by
  unfold ValRep at hv; unfold isScalarTy
  cases hk : T.key t <;> simp only [hk] at hv ⊢
  all_goals try rfl
  · cases v <;> try exact hv.elim
    simp [hv.1]
  · cases v <;> try exact hv.elim
    simp [hv.1]
  all_goals exact hv.elim

theorem valRep_same_iff {T : Ir.Types} {t : Ir.Ty} {v1 v2 : Ir.Val} {w1 w2 : BitVec 64}
    (h1 : ValRep T t v1 w1) (h2 : ValRep T t v2 w2) :
    v1.same v2 = (match T.key t with
      | .int _ .w64 | .int _ .size | .ref _ _ | .ptr _ _ => w1 == w2
      | _ => w1.setWidth 32 == w2.setWidth 32) := by
  unfold ValRep at h1 h2
  cases hk : T.key t with
  | int s bw =>
    simp only [hk] at h1 h2 ⊢
    cases v1 with
    | int z1 =>
      cases v2 with
      | int z2 =>
        obtain ⟨hf1, rfl⟩ := h1; obtain ⟨hf2, rfl⟩ := h2
        have hsame : (Ir.Val.int z1).same (.int z2) = (z1 == z2) := rfl
        rw [hsame]
        have hfit_i := fun {z : Int} (hf : (Ir.IT.mk s bw.bits).fits z = true) => by
          unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          exact hf
        have hz1 := hfit_i hf1; have hz2 := hfit_i hf2
        have hbmod64 : ∀ (x : Int), -(2 ^ 63 : Int) ≤ x → x < (2 ^ 63 : Int) → x.bmod (2 ^ 64) = x := by
          intro x ha hb; unfold Int.bmod; simp only [show (2 ^ 64 : Nat) = 18446744073709551616 from by decide]; omega
        have h32eq : ∀ (x1 x2 : Int), -(2 ^ 31 : Int) ≤ x1 → x1 < (2 ^ 31 : Int) →
            -(2 ^ 31 : Int) ≤ x2 → x2 < (2 ^ 31 : Int) →
            (BitVec.ofInt 64 x1).setWidth 32 = (BitVec.ofInt 64 x2).setWidth 32 → x1 = x2 := by
          intro x1 x2 a1 b1 a2 b2 he
          have h1 : (BitVec.ofInt 64 x1).setWidth 32 = BitVec.ofInt 32 x1 := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
          have h2 : (BitVec.ofInt 64 x2).setWidth 32 = BitVec.ofInt 32 x2 := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
          rw [h1, h2] at he
          have hti := congrArg BitVec.toInt he
          have h32 : ∀ (x : Int), -(2 ^ 31 : Int) ≤ x → x < (2 ^ 31 : Int) → (BitVec.ofInt 32 x).toInt = x := by
            intro x a b; rw [BitVec.toInt_ofInt]; unfold Int.bmod; simp only [show (2 ^ 32 : Nat) = 4294967296 from by decide]; omega
          rw [h32 x1 a1 b1, h32 x2 a2 b2] at hti; exact hti
        have hu32 : ∀ (x1 x2 : Int), 0 ≤ x1 → x1 < 2 ^ 32 → 0 ≤ x2 → x2 < 2 ^ 32 →
            (BitVec.ofInt 64 x1).setWidth 32 = (BitVec.ofInt 64 x2).setWidth 32 → x1 = x2 := by
          intro x1 x2 a1 b1 a2 b2 he
          have htn := congrArg BitVec.toNat he
          have h64 : ((2 ^ 64 : Nat) : Int) = 18446744073709551616 := by decide
          have h32 : (2 ^ 32 : Nat) = 4294967296 := by decide
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt] at htn
          rw [Int.emod_eq_of_lt a1 (by omega), Int.emod_eq_of_lt a2 (by omega)] at htn
          omega
        have hu64 : ∀ (x1 x2 : Int), 0 ≤ x1 → x1 < 2 ^ 64 → 0 ≤ x2 → x2 < 2 ^ 64 →
            BitVec.ofInt 64 x1 = BitVec.ofInt 64 x2 → x1 = x2 := by
          intro x1 x2 a1 b1 a2 b2 he
          have htn := congrArg BitVec.toNat he
          rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt, Int.emod_eq_of_lt a1 (by omega), Int.emod_eq_of_lt a2 (by omega)] at htn
          omega
        cases bw <;> cases s <;>
          (simp only [Ir.IntW.bits, Bool.false_eq_true, ite_false, ite_true] at hz1 hz2
           apply Bool.eq_iff_iff.mpr
           simp only [beq_iff_eq]
           refine ⟨fun he => by subst he; rfl, fun he => ?_⟩)
        · exact hu32 z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · exact h32eq z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · exact hu32 z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · exact h32eq z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · exact hu32 z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · exact h32eq z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · exact hu64 z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · have hti := congrArg BitVec.toInt he
          rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, hbmod64 z1 (by omega) (by omega), hbmod64 z2 (by omega) (by omega)] at hti
          exact hti
        · exact hu64 z1 z2 (by omega) (by omega) (by omega) (by omega) he
        · have hti := congrArg BitVec.toInt he
          rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt, hbmod64 z1 (by omega) (by omega), hbmod64 z2 (by omega) (by omega)] at hti
          exact hti
      | _ => exact h2.elim
    | _ => exact h1.elim
  | bool =>
    simp only [hk] at h1 h2
    cases v1 with
    | bool b1 =>
      cases v2 with
      | bool b2 => rw [h1, h2]; cases b1 <;> cases b2 <;> decide
      | _ => exact h2.elim
    | _ => exact h1.elim
  | char =>
    simp only [hk] at h1 h2
    cases v1 with
    | int z1 =>
      cases v2 with
      | int z2 =>
        obtain ⟨a1, b1, rfl⟩ := h1; obtain ⟨a2, b2, rfl⟩ := h2
        apply Bool.eq_iff_iff.mpr
        simp only [Ir.Val.same, Ir.Val.toInt, beq_iff_eq]
        constructor
        · intro he; subst he; rfl
        · intro he; have htn := congrArg BitVec.toNat he; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt] at htn; omega
      | _ => exact h2.elim
    | _ => exact h1.elim
  | ref _ _ =>
    simp only [hk] at h1 h2
    cases v1 with
    | addr a1 =>
      cases v2 with
      | addr a2 =>
        obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2
        apply Bool.eq_iff_iff.mpr
        simp only [Ir.Val.same, Ir.Val.toInt, beq_iff_eq]
        constructor
        · intro h; exact BitVec.eq_of_toNat_eq (by omega)
        · intro h; subst h; rfl
      | _ => exact h2.elim
    | _ => exact h1.elim
  | ptr _ _ =>
    simp only [hk] at h1 h2
    cases v1 with
    | addr a1 =>
      cases v2 with
      | addr a2 =>
        obtain ⟨_, rfl⟩ := h1; obtain ⟨_, rfl⟩ := h2
        apply Bool.eq_iff_iff.mpr
        simp only [Ir.Val.same, Ir.Val.toInt, beq_iff_eq]
        constructor
        · intro h; exact BitVec.eq_of_toNat_eq (by omega)
        · intro h; subst h; rfl
      | _ => exact h2.elim
    | _ => exact h1.elim
  | _ => rw [hk] at h1; exact False.elim h1

inductive IrArgRel (T : Ir.Types) (ρ : SymEnv) : IrSymArg → Ir.Val → Prop where
  | typed {ty : Ir.Ty} {e : SymExpr} {v : Ir.Val}
      (hv : ValRep T ty v (evalSymExpr ρ e)) : IrArgRel T ρ (.typed ty e) v
  | lit {z : Int} (hlo : -(2 ^ 63 : Int) ≤ z) (hhi : z < 2 ^ 64) :
      IrArgRel T ρ (.lit z (.const (BitVec.ofInt 64 z))) (.int z)

theorem IrArgRel.expr_val_toInt_word {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val}
    (h : IrArgRel T ρ arg v) :
    v.word = evalSymExpr ρ arg.expr ∧
    (v.isTrue = (evalSymExpr ρ arg.expr != 0#64)) := by
  cases h with
  | typed hv => exact ⟨valRep_word_eq hv, valRep_isTrue_eq hv⟩
  | lit hlo hhi =>
    rename_i z
    refine ⟨rfl, ?_⟩
    simp only [Ir.Val.isTrue, IrSymArg.expr, evalSymExpr, Ir.Val.toInt]
    by_cases hz : z = 0
    · rw [hz]; decide
    · have hw0 : BitVec.ofInt 64 z ≠ 0#64 := fun he => by
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofInt, show (0#64).toNat = 0 from rfl] at this
        omega
      simp [bne, beq_eq_false_iff_ne.mpr hz, beq_eq_false_iff_ne.mpr hw0]

theorem argMatchesTy_sound {T : Ir.Types} {ρ : SymEnv} {want : Ir.Ty} {arg : IrSymArg} {v : Ir.Val}
    (hrel : IrArgRel T ρ arg v) (hchk : argMatchesTy T want arg = true) :
    ValRep T want v (evalSymExpr ρ arg.expr) := by
  cases hrel with
  | typed hv =>
    exact valRep_keyEq hchk hv
  | lit hlo hhi =>
    unfold argMatchesTy intLitFitsKey at hchk
    unfold ValRep
    cases hk : T.key want <;> simp only [hk] at hchk ⊢ <;> try cases hchk
    · exact ⟨hchk, rfl⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact ⟨hchk.1, hchk.2, rfl⟩

theorem argIsNarrowPtr_sound {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val} {pty : Ir.Ty}
    (hrel : IrArgRel T ρ arg v) (hchk : argIsNarrowPtr T arg = some pty) :
    ValRep T pty v (evalSymExpr ρ arg.expr) ∧ keyIsNarrowPtr T (T.key pty) = true := by
  cases hrel with
  | typed hv =>
    rename_i ty e
    unfold argIsNarrowPtr at hchk
    cases hnp : keyIsNarrowPtr T (T.key ty) with
    | true => simp [hnp] at hchk; rw [← hchk]; exact ⟨hv, hnp⟩
    | false => simp [hnp] at hchk
  | lit _ _ => simp [argIsNarrowPtr] at hchk

theorem irOpndSym_sound {F : Ir.Fixed} {M : Ir.Module} {ρ : SymEnv} {irEnv : Ir.Env}
    {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)} {o : Ir.Opnd} {arg : IrSymArg}
    (henv : IrEnvRel M.tab.types ρ irEnv symEnv)
    (hsym : irOpndSym M symEnv o = some arg) :
    IrArgRel M.tab.types ρ arg (Ir.opnd F M.tab irEnv o) := by
  cases o with
  | val vid =>
    unfold irOpndSym at hsym
    simp only [Option.map_eq_some_iff] at hsym
    obtain ⟨p, hf, hpeq⟩ := hsym
    subst hpeq
    have hmem := List.mem_of_find?_eq_some hf
    have heq : p.1 = vid := eq_of_beq (by simpa using List.find?_some hf)
    obtain ⟨v, hget, hv⟩ := henv p hmem
    rw [heq] at hget
    have hval : Ir.opnd F M.tab irEnv (.val vid) = v := by
      unfold Ir.opnd Ir.Env.val
      simp [Std.TreeMap.getD_eq_getD_getElem?, hget]
    rw [hval]
    exact .typed hv
  | int z tyOpt =>
    cases tyOpt with
    | none =>
      unfold irOpndSym at hsym
      by_cases hb : (decide (-(2 ^ 63 : Int) ≤ z) && decide (z < 2 ^ 64)) = true
      · simp only [hb, ite_true, Option.some.injEq] at hsym; cases hsym
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        exact .lit hb.1 hb.2
      · simp only [hb, Bool.false_eq_true, ite_false] at hsym; cases hsym
    | some ty =>
      unfold irOpndSym at hsym
      cases hk : M.tab.types.key ty with
      | int s bw =>
        simp only [hk] at hsym
        by_cases hfit : (Ir.IT.mk s bw.bits).fits z = true
        · simp only [ite_eq_left hfit, Option.some.injEq] at hsym; cases hsym
          apply IrArgRel.typed
          unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨hfit, rfl⟩
        · simp only [ite_eq_right hfit] at hsym; cases hsym
      | bool =>
        simp only [hk] at hsym; cases hsym
        apply IrArgRel.typed
        unfold ValRep; rw [hk]
        simp only [Ir.opnd, hk, Ir.Key.val, evalSymExpr]
      | char =>
        simp only [hk] at hsym
        by_cases hb : (decide (0 ≤ z) && decide (z < 2 ^ 32)) = true
        · simp only [ite_eq_left hb, Option.some.injEq] at hsym; cases hsym
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨hb.1, hb.2, rfl⟩
        · simp only [ite_eq_right hb] at hsym; cases hsym
      | ref _ u =>
        simp only [hk] at hsym
        by_cases hnw : M.tab.types.wide u = true
        · simp [hnw] at hsym
        · simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsym; cases hsym
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨by cases h : M.tab.types.wide u <;> simp_all, rfl⟩
      | ptr _ u =>
        simp only [hk] at hsym
        by_cases hnw : M.tab.types.wide u = true
        · simp [hnw] at hsym
        · simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsym; cases hsym
          apply IrArgRel.typed; unfold ValRep; rw [hk]
          simp only [Ir.opnd, hk, Ir.Key.val]
          exact ⟨by cases h : M.tab.types.wide u <;> simp_all, rfl⟩
      | _ => simp only [hk] at hsym; cases hsym
  | _ => cases hsym

theorem isNonNegArg_sound {T : Ir.Types} {ρ : SymEnv} {nn : List Nat} {arg : IrSymArg} {v : Ir.Val}
    (hnn : NonNegVarsOk ρ nn) (hrel : IrArgRel T ρ arg v) (hchk : isNonNegArg nn arg = true) :
    0 ≤ (evalSymExpr ρ arg.expr).toInt ∧
    (∀ ty, arg = .typed ty arg.expr → v.toInt = (evalSymExpr ρ arg.expr).toInt ∨ (0 ≤ v.toInt ∧ v.toInt < 2 ^ 63)) := by
  cases hrel with
  | typed hv =>
    rename_i ty e
    unfold isNonNegArg isNonNegSym at hchk
    dsimp only at hchk
    have hnn_bv : 0 ≤ (evalSymExpr ρ e).toInt := by
      rw [← eval_simpConst ρ e]
      cases hs : simpConst e <;> rw [hs] at hchk <;> simp at hchk
      · exact hchk
      · exact hnn _ hchk
      · rename_i op wd sub
        cases op <;> simp at hchk
        rename_i bits
        simp only [evalSymExpr, evalSymUn, zextBv, show ¬(bits ≥ 64) by omega, ite_false]
        cases wd
        · simp only [A64.State.maskWidth]
          rw [BitVec.toInt_eq_toNat_cond]
          have h1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth bits (evalSymExpr ρ sub))))).toNat < 2 ^ 32 := by
            simp only [BitVec.toNat_setWidth]
            have := Nat.mod_lt ((evalSymExpr ρ sub).toNat % 2 ^ bits % 2 ^ 64) (show 0 < 2 ^ 32 by decide)
            rw [Nat.mod_eq_of_lt (by omega)]; exact this
          rw [ite_eq_left (by omega)]
          omega
        · simp only [A64.State.maskWidth]
          rw [BitVec.toInt_eq_toNat_cond]
          have h1 : (((evalSymExpr ρ sub).setWidth bits).setWidth 64).toNat < 2 ^ 63 := by
            simp only [BitVec.toNat_setWidth]
            have hlt : (evalSymExpr ρ sub).toNat % 2 ^ bits < 2 ^ bits := Nat.mod_lt _ (Nat.two_pow_pos bits)
            have hle : 2 ^ bits ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
            have hm : (evalSymExpr ρ sub).toNat % 2 ^ bits % 2 ^ 64 = (evalSymExpr ρ sub).toNat % 2 ^ bits :=
              Nat.mod_eq_of_lt (by omega)
            omega
          rw [ite_eq_left (by omega)]
          omega
    refine ⟨hnn_bv, fun ty' he => ?_⟩
    cases he
    simp only [IrSymArg.expr]
    have hti := valRep_toInt_eq hv
    cases hk : T.key ty with
    | int s bw =>
      simp only [hk] at hv hti; cases s
      · have htn : (evalSymExpr ρ e).toNat < 2 ^ 63 := by
          rw [BitVec.toInt_eq_toNat_cond] at hnn_bv; omega
        left; rw [hti, BitVec.toInt_eq_toNat_cond]; rw [ite_eq_left (by omega)]
      · exact Or.inl hti
    | bool | char | ref _ _ | ptr _ _ =>
      simp only [hk] at hv hti
      have htn : (evalSymExpr ρ e).toNat < 2 ^ 63 := by
        rw [BitVec.toInt_eq_toNat_cond] at hnn_bv; omega
      left; rw [hti, BitVec.toInt_eq_toNat_cond]; rw [ite_eq_left (by omega)]
    | _ => simp only [hk] at hti
  | lit hlo hhi =>
    unfold isNonNegArg at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    refine ⟨?_, fun _ he => by cases he⟩
    simp only [IrSymArg.expr, evalSymExpr, BitVec.toInt_ofInt]
    unfold Int.bmod
    simp only [show (2 ^ 64 : Nat) = 18446744073709551616 from by decide]
    omega

theorem canonizeIrInt_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T ty v w) :
    evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.const w)) = w := by
  unfold canonizeIrInt
  cases hk : T.key ty with
  | int s bw =>
    cases s
    · simp only
      by_cases h64 : bw.bits < 64
      · simp only [h64, ite_true, evalSymExpr, evalSymUn, A64.State.maskWidth]
        unfold ValRep at hv; rw [hk] at hv
        cases v <;> try exact hv.elim
        exact valRep_int_zext_eq T ty bw _ w hk h64 (by unfold ValRep; rw [hk]; exact hv)
      · simp [h64, evalSymExpr]
    · simp only
      by_cases h64 : bw.bits < 64
      · simp only [h64, ite_true, evalSymExpr, evalSymUn, A64.State.maskWidth]
        unfold ValRep at hv; rw [hk] at hv
        cases v <;> try exact hv.elim
        exact valRep_int_sext_eq T ty bw _ w hk h64 (by unfold ValRep; rw [hk]; exact hv)
      · simp [h64, evalSymExpr]
  | bool =>
    simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
    unfold ValRep at hv; rw [hk] at hv
    cases v <;> try exact hv.elim
    rename_i b; subst hv; cases b <;> decide
  | _ => rfl

theorem goJumpArgs_sound_nodup {F : Ir.Fixed} {M : Ir.Module} {blk : Ir.Bid} {term : Ir.Term}
    {ρ : SymEnv} {irEnv : Ir.Env} {symEnv : List (Ir.Vid × Ir.Ty × SymExpr)}
    {params : List (Ir.Vid × Ir.Ty)} {args : List Ir.Opnd}
    {out : List (Ir.Vid × Ir.Ty × SymExpr)}
    (henv : IrEnvRel M.tab.types ρ irEnv symEnv)
    (hlen : params.length = args.length)
    (hnodup : (params.map (·.1)).Nodup)
    (hgo : goJumpArgs M blk term symEnv (params.zip args) = .ok out) :
    out.map (·.1) = params.map (·.1) ∧
    ∀ p ∈ out, ∃ v : Ir.Val,
      (Ir.bind params (args.map (Ir.opnd F M.tab irEnv)) irEnv)[p.1]? = some v ∧
      ValRep M.tab.types p.2.1 v (evalSymExpr ρ p.2.2) := by
  have hnotin_fold : ∀ (qs : List ((Ir.Vid × Ir.Ty) × Ir.Val)) (m : Ir.Env) (k : Ir.Vid),
      k ∉ qs.map (fun q => q.1.1) →
      (qs.foldl (fun acc q => acc.insert q.1.1 q.2) m)[k]? = m[k]? := by
    intro qs
    induction qs with
    | nil => intro _ _ _; rfl
    | cons q qr ihq =>
      intro m k hnk
      simp only [List.map_cons, List.mem_cons, not_or] at hnk
      rw [List.foldl_cons, ihq _ _ hnk.2, Std.TreeMap.getElem?_insert]
      simp [show q.1.1 ≠ k from Ne.symm hnk.1]
  have hzip_mem : ∀ (l1 : List (Ir.Vid × Ir.Ty)) (l2 : List Ir.Val) (x : Ir.Vid),
      x ∈ (l1.zip l2).map (fun q => q.1.1) → x ∈ l1.map (·.1) := by
    intro l1
    induction l1 with
    | nil => intro _ _ hx; simp at hx
    | cons u us ih1 =>
      intro l2 x hx
      cases l2 with
      | nil => simp at hx
      | cons b bs =>
        simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact Or.inr (ih1 bs x hx')
  have haux : ∀ (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Opnd) (e0 : Ir.Env)
      (res : List (Ir.Vid × Ir.Ty × SymExpr)),
      ps.length = as.length →
      (ps.map (·.1)).Nodup →
      goJumpArgs M blk term symEnv (ps.zip as) = .ok res →
      res.map (·.1) = ps.map (·.1) ∧
      ∀ p ∈ res, ∃ v : Ir.Val,
        (Ir.bind ps (as.map (Ir.opnd F M.tab irEnv)) e0)[p.1]? = some v ∧
        ValRep M.tab.types p.2.1 v (evalSymExpr ρ p.2.2) := by
    intro ps
    induction ps with
    | nil =>
      intro as e0 res hlen' _ hgo'
      cases as <;> simp at hlen'
      simp [goJumpArgs] at hgo'; subst hgo'
      exact ⟨rfl, fun _ h => by cases h⟩
    | cons hd tl ih =>
      intro as e0 res hlen' hnd hgo'
      cases as with
      | nil => simp at hlen'
      | cons a0 ar =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen'
        simp only [List.map_cons, List.nodup_cons] at hnd
        simp only [List.zip_cons_cons, goJumpArgs] at hgo'
        cases ho : irOpndSym M symEnv a0 with
        | none => rw [ho] at hgo'; cases hgo'
        | some sarg =>
          rw [ho] at hgo'; dsimp only at hgo'
          by_cases hm : argMatchesTy M.tab.types hd.2 sarg = true
          · rw [show (!argMatchesTy M.tab.types hd.2 sarg) = false by rw [hm]; rfl] at hgo'
            simp only [Bool.false_eq_true, ite_false] at hgo'
            cases ht : goJumpArgs M blk term symEnv (tl.zip ar) with
            | error _ => rw [ht] at hgo'; cases hgo'
            | ok xs =>
              rw [ht] at hgo'; simp only [Except.map, Except.ok.injEq] at hgo'; subst hgo'
              have hv0 := argMatchesTy_sound (irOpndSym_sound (F := F) henv ho) hm
              have ⟨hmap, hih⟩ := ih ar (e0.insert hd.1 (Ir.opnd F M.tab irEnv a0)) xs hlen' hnd.2 ht
              refine ⟨by simp [hmap], ?_⟩
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · change ∃ v, (Ir.bind tl (ar.map (Ir.opnd F M.tab irEnv)) (e0.insert hd.1 (Ir.opnd F M.tab irEnv a0)))[hd.1]? = some v ∧ _
                unfold Ir.bind
                rw [hnotin_fold (tl.zip (ar.map (Ir.opnd F M.tab irEnv))) _ hd.1 (fun hm' => hnd.1 (hzip_mem _ _ _ hm'))]
                rw [Std.TreeMap.getElem?_insert]
                simp [eval_simpConst, hv0]
              · exact hih p hp'
          · rw [show (!argMatchesTy M.tab.types hd.2 sarg) = true by
              cases h : argMatchesTy M.tab.types hd.2 sarg <;> simp_all] at hgo'
            simp only [ite_true] at hgo'; cases hgo'
  exact haux params args irEnv out hlen hnodup hgo

theorem bind_valRep_find {T : Ir.Types} {ρ : SymEnv} {e : Ir.Env}
    {args : List (Ir.Vid × Ir.Ty × SymExpr)} {vid : Ir.Vid} {ty : Ir.Ty} {irE : SymExpr}
    (hargs : ∀ p ∈ args, ∃ v, e[p.1]? = some v ∧ ValRep T p.2.1 v (evalSymExpr ρ p.2.2))
    (hf : args.find? (fun p => p.1 == vid) = some (vid, ty, irE)) :
    ∃ v, e[vid]? = some v ∧ ValRep T ty v (evalSymExpr ρ irE) :=
  hargs (vid, ty, irE) (List.mem_of_find?_eq_some hf)

end A64Leaf
