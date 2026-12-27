import A64Leaf.SymIrMem

set_option autoImplicit false

namespace A64Leaf

def tyWidth (T : Ir.Types) (ty : Ir.Ty) : A64.Width :=
  match T.key ty with
  | .int _ .w64 | .int _ .size | .ref _ _ | .ptr _ _ => .x
  | _ => .w

theorem int_fit_toInt_w {T : Ir.Types} {ty : Ir.Ty} {s : Bool} {bw : Ir.IntW} {v : Ir.Val} {w : BitVec 64}
    (hk : T.key ty = .int s bw) (h32 : bw.bits ≤ 32) (hv : ValRep T ty v w) :
    if s then v.toInt = (w.setWidth 32).toInt else v.toInt = ((w.setWidth 32).toNat : Int) := by
  unfold ValRep at hv; rw [hk] at hv
  cases v <;> try exact hv.elim
  rename_i z; obtain ⟨hf, rfl⟩ := hv
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  cases s
  · simp only [Bool.false_eq_true, ite_false, Ir.Val.toInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt] at hf ⊢
    have hpow : (2 : Int) ^ bw.bits ≤ 2 ^ 32 := by exact_mod_cast Nat.pow_le_pow_right (by omega) h32
    have h64 : z % ((2 ^ 64 : Nat) : Int) = z := Int.emod_eq_of_lt hf.1 (by omega)
    rw [h64]; omega
  · simp only [ite_true, Ir.Val.toInt] at hf ⊢
    have hpow : (2 : Int) ^ (bw.bits - 1) ≤ 2 ^ 31 := by
      have : bw.bits - 1 ≤ 31 := by omega
      exact_mod_cast Nat.pow_le_pow_right (by omega) this
    have hsw : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; omega
    rw [hsw, BitVec.toInt_ofInt]
    unfold Int.bmod
    simp only [show (2 ^ 32 : Nat) = 4294967296 from by decide]
    omega

theorem it_rep_lt (t : Ir.IT) (z : Int) : t.rep z < 2 ^ t.bits := by
  unfold Ir.IT.rep
  have hp : (0 : Int) < ((2 ^ t.bits : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos t.bits
  have hm := Int.emod_nonneg z (Int.ne_of_gt hp)
  have hlt := Int.emod_lt_of_pos z hp
  have : ((z % ((2 ^ t.bits : Nat) : Int)).toNat : Int) < ((2 ^ t.bits : Nat) : Int) := by
    rw [Int.toNat_of_nonneg hm]; exact hlt
  exact_mod_cast this

theorem it_rep_wrap (t : Ir.IT) (z : Int) : t.rep (t.wrap z) = t.rep z := by
  have hp : (0 : Int) < ((2 ^ t.bits : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos t.bits
  have hm := Int.emod_nonneg z (Int.ne_of_gt hp)
  have hmod_id : ((t.rep z : Int) % ((2 ^ t.bits : Nat) : Int)) = z % ((2 ^ t.bits : Nat) : Int) := by
    unfold Ir.IT.rep; rw [Int.toNat_of_nonneg hm, Int.emod_emod]
  unfold Ir.IT.wrap
  cases hs : t.signed
  · simp only [Bool.false_eq_true, false_and, ite_false]
    change ((t.rep z : Int) % ((2 ^ t.bits : Nat) : Int)).toNat = t.rep z
    rw [hmod_id]; rfl
  · simp only [true_and]
    by_cases hh : 2 ^ (t.bits - 1) ≤ t.rep z
    · rw [ite_eq_left hh]
      change (((t.rep z : Int) - ((2 ^ t.bits : Nat) : Int)) % ((2 ^ t.bits : Nat) : Int)).toNat = t.rep z
      rw [Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod, hmod_id]; rfl
    · rw [ite_eq_right hh]
      change ((t.rep z : Int) % ((2 ^ t.bits : Nat) : Int)).toNat = t.rep z
      rw [hmod_id]; rfl

theorem it_rep_nat (s : Bool) (bits n : Nat) : (Ir.IT.mk s bits).rep (n : Int) = n % 2 ^ bits := by
  unfold Ir.IT.rep
  have : ((n : Int) % ((2 ^ bits : Nat) : Int)) = ((n % 2 ^ bits : Nat) : Int) := (Int.natCast_emod n (2 ^ bits)).symm
  rw [this, Int.toNat_natCast]

theorem it_rep_mod_bv (s : Bool) (bits : Nat) (hle : bits ≤ 64) (z : Int) :
    (BitVec.ofInt 64 z).toNat % 2 ^ bits = (Ir.IT.mk s bits).rep z := by
  rw [BitVec.toNat_ofInt]
  unfold Ir.IT.rep
  have hdvd : (2 ^ bits : Int) ∣ (2 ^ 64 : Int) := by exact_mod_cast Nat.pow_dvd_pow 2 hle
  have hp : (0 : Int) < 2 ^ bits := by exact_mod_cast Nat.two_pow_pos bits
  have hnn64 : 0 ≤ z % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg z (by decide)
  have hnn_b : 0 ≤ z % ((2 ^ bits : Nat) : Int) := Int.emod_nonneg z (Int.ne_of_gt hp)
  have heq : (z % ((2 ^ 64 : Nat) : Int)) % ((2 ^ bits : Nat) : Int) = z % ((2 ^ bits : Nat) : Int) :=
    Int.emod_emod_of_dvd z (by exact_mod_cast hdvd)
  have hc : (((z % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ bits : Nat) : Int) = ((z % ((2 ^ bits : Nat) : Int)).toNat : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn64, Int.toNat_of_nonneg hnn_b]; exact heq
  exact_mod_cast hc

theorem it_wrap_eq_of_fits {t : Ir.IT} {z : Int} (hpos : 0 < t.bits) (hf : t.fits z = true) : t.wrap z = z := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hf
  unfold Ir.IT.wrap Ir.IT.rep
  cases hs : t.signed <;> simp only [hs, ite_true, Bool.false_eq_true, ite_false,
    Bool.and_eq_true, decide_eq_true_eq] at hf ⊢
  · have hlt : z < ((2 ^ t.bits : Nat) : Int) := by
      have : ((2 ^ t.bits : Nat) : Int) = (2 : Int) ^ t.bits := by exact_mod_cast rfl
      omega
    rw [Int.emod_eq_of_lt hf.1 hlt, Int.toNat_of_nonneg hf.1]
    exact ite_eq_right (by simp)
  · have hpow : (2 : Nat) ^ t.bits = 2 * 2 ^ (t.bits - 1) := by
      have : t.bits = (t.bits - 1) + 1 := by omega
      rw [this]; exact Nat.pow_succ'
    have hpow_i : ((2 ^ t.bits : Nat) : Int) = 2 * (2 : Int) ^ (t.bits - 1) := by exact_mod_cast hpow
    have hcast_p : ((2 ^ (t.bits - 1) : Nat) : Int) = (2 : Int) ^ (t.bits - 1) := by exact_mod_cast rfl
    by_cases hneg : z < 0
    · have hm : z % ((2 ^ t.bits : Nat) : Int) = z + ((2 ^ t.bits : Nat) : Int) := by
        have h1 : (z + ((2 ^ t.bits : Nat) : Int)) % ((2 ^ t.bits : Nat) : Int) = z % ((2 ^ t.bits : Nat) : Int) := by
          rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
        rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm]
      have hge : 2 ^ (t.bits - 1) ≤ (z + ((2 ^ t.bits : Nat) : Int)).toNat := by
        omega
      simp only [true_and, hge, ite_true]
      rw [Int.toNat_of_nonneg (by omega)]; omega
    · have hm : z % ((2 ^ t.bits : Nat) : Int) = z := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]
      have hlt : ¬ (2 ^ (t.bits - 1) ≤ z.toNat) := by
        omega
      simp only [true_and, hlt, ite_false]
      rw [Int.toNat_of_nonneg (by omega)]

theorem int_wrap_fits (t : Ir.IT) (hpos : 0 < t.bits) (z : Int) : t.fits (t.wrap z) = true := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi Ir.IT.wrap
  have hr_lt := it_rep_lt t z
  cases t.signed
  · simp only [Bool.false_eq_true, false_and, ite_false, Bool.and_eq_true, decide_eq_true_eq]
    have hlt_i : (t.rep z : Int) < (2 : Int) ^ t.bits := by exact_mod_cast hr_lt
    exact ⟨by omega, by omega⟩
  · simp only [ite_true, true_and, Bool.and_eq_true, decide_eq_true_eq]
    have hpow : (2 : Nat) ^ t.bits = 2 * 2 ^ (t.bits - 1) := by
      have h1 : t.bits = (t.bits - 1) + 1 := by omega
      rw [h1]; exact Nat.pow_succ'
    have hpow_i : (2 : Int) ^ t.bits = 2 * (2 : Int) ^ (t.bits - 1) := by exact_mod_cast hpow
    have hlt_i : (t.rep z : Int) < (2 : Int) ^ t.bits := by exact_mod_cast hr_lt
    have hge1 : (1 : Int) ≤ (2 : Int) ^ (t.bits - 1) := by exact_mod_cast Nat.two_pow_pos (t.bits - 1)
    by_cases hh : 2 ^ (t.bits - 1) ≤ t.rep z
    · rw [ite_eq_left hh]
      have hhi : (2 : Int) ^ (t.bits - 1) ≤ (t.rep z : Int) := by exact_mod_cast hh
      have hcast : ((2 ^ t.bits : Nat) : Int) = (2 : Int) ^ t.bits := by exact_mod_cast rfl
      rw [hcast]
      exact ⟨by omega, by omega⟩
    · rw [ite_eq_right hh]
      have hhi : (t.rep z : Int) < (2 : Int) ^ (t.bits - 1) := by
        have : t.rep z < 2 ^ (t.bits - 1) := by omega
        exact_mod_cast this
      exact ⟨by omega, by omega⟩

theorem canonizeIrInt_wrap_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {z : Int} {e : SymExpr}
    (hk : T.key ty = .int s bw)
    (heq : (evalSymExpr ρ e).toNat % 2 ^ bw.bits = (Ir.IT.mk s bw.bits).rep z) :
    ValRep T ty ((Ir.Key.int s bw).val ((Ir.IT.mk s bw.bits).wrap z))
      (evalSymExpr ρ (canonizeIrInt (some (.int s bw)) e)) := by
  have hpos : 0 < bw.bits := by cases bw <;> decide
  have hfit := int_wrap_fits (Ir.IT.mk s bw.bits) hpos z
  unfold ValRep; rw [hk]; simp only [Ir.Key.val]
  refine ⟨hfit, ?_⟩
  have hlow : ValRepAt .lowBits T ty (.int ((Ir.IT.mk s bw.bits).wrap z)) (evalSymExpr ρ e) := by
    unfold ValRepAt; rw [hk]
    exact ⟨hfit, heq.trans (it_rep_wrap (Ir.IT.mk s bw.bits) z).symm⟩
  unfold canonizeIrInt
  cases s
  · simp only
    by_cases h64 : bw.bits < 64
    · simp only [h64, ite_true, evalSymExpr, evalSymUn, A64.State.maskWidth]
      exact valRepAt_lowBits_zext hk h64 hlow
    · have h64eq : bw.bits = 64 := by cases bw <;> simp [Ir.IntW.bits] at h64 ⊢
      simp only [h64, ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have hrep := heq
      rw [show bw.bits = 64 from h64eq, Nat.mod_eq_of_lt (evalSymExpr ρ e).isLt] at hrep
      rw [show bw.bits = 64 from h64eq]
      exact hrep.trans (it_rep_wrap (Ir.IT.mk false 64) z).symm
  · simp only
    by_cases h64 : bw.bits < 64
    · simp only [h64, ite_true, evalSymExpr, evalSymUn, A64.State.maskWidth]
      exact valRepAt_lowBits_sext hk h64 hlow
    · have h64eq : bw.bits = 64 := by cases bw <;> simp [Ir.IntW.bits] at h64 ⊢
      simp only [h64, ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have hrep := heq
      rw [show bw.bits = 64 from h64eq, Nat.mod_eq_of_lt (evalSymExpr ρ e).isLt] at hrep
      rw [show bw.bits = 64 from h64eq]
      exact hrep.trans (it_rep_wrap (Ir.IT.mk true 64) z).symm

theorem canonizeIrInt_fits_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {z : Int} {e : SymExpr}
    (hk : T.key ty = .int s bw) (hfit : (Ir.IT.mk s bw.bits).fits z = true)
    (heq : (evalSymExpr ρ e).toNat % 2 ^ bw.bits = (Ir.IT.mk s bw.bits).rep z) :
    ValRep T ty ((Ir.Key.int s bw).val z)
      (evalSymExpr ρ (canonizeIrInt (some (.int s bw)) e)) := by
  have h := canonizeIrInt_wrap_sound hk heq
  rwa [it_wrap_eq_of_fits (by cases bw <;> simp [Ir.IT.bits, Ir.IntW.bits]) hfit] at h

theorem valRep_rep_eq {T : Ir.Types} {ty : Ir.Ty} {s : Bool} {bw : Ir.IntW} {v : Ir.Val} {w : BitVec 64}
    (hk : T.key ty = .int s bw) (hv : ValRep T ty v w) :
    w.toNat % 2 ^ bw.bits = (Ir.IT.mk s bw.bits).rep v.toInt := by
  unfold ValRep at hv; rw [hk] at hv
  cases v <;> try exact hv.elim
  rename_i z; obtain ⟨_, rfl⟩ := hv
  exact it_rep_mod_bv s bw.bits (by cases bw <;> decide) z

theorem valRep_int_unfold {T : Ir.Types} {ty : Ir.Ty} {s : Bool} {bw : Ir.IntW} {v : Ir.Val} {w : BitVec 64}
    (hk : T.key ty = .int s bw) (hv : ValRep T ty v w) :
    ∃ z : Int, v = .int z ∧ (Ir.IT.mk s bw.bits).fits z = true ∧ w = BitVec.ofInt 64 z := by
  unfold ValRep at hv; rw [hk] at hv
  cases v <;> try exact hv.elim
  exact ⟨_, rfl, hv.1, hv.2⟩

theorem total_bool_bit_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .bool)
    (ha : ValRep T ty a (evalSymExpr ρ ea))
    (hb : ValRep T ty b (evalSymExpr ρ eb))
    (op : Ir.Total) (sop : SymBin)
    (hpair : (op = .and ∧ sop = .and) ∨ (op = .or ∧ sop = .or) ∨ (op = .xor ∧ sop = .xor)) :
    ValRep T ty (op.run T ty ty a b)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin sop .w ea eb))) := by
  unfold ValRep at ha hb ⊢; rw [hk] at ha hb ⊢
  cases a <;> try exact ha.elim
  cases b <;> try exact hb.elim
  rename_i ba bb
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold canonizeIrInt
     simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Key.val, Ir.Val.toInt,
       evalSymExpr, evalSymUn, evalSymBin, A64.State.maskWidth, ha, hb]
     cases ba <;> cases bb <;> decide)

theorem total_arith_bit_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : ValRep T ty b (evalSymExpr ρ eb))
    (op : Ir.Total) (sop : SymBin)
    (hpair : (op = .addWrap ∧ sop = .add) ∨ (op = .subWrap ∧ sop = .sub) ∨
      (op = .mulWrap ∧ sop = .mul) ∨ (op = .and ∧ sop = .and) ∨
      (op = .or ∧ sop = .or) ∨ (op = .xor ∧ sop = .xor)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    ValRep T ty (op.run T ty ty a b)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin sop wd ea eb))) := by
  intro wd
  have hra := valRep_rep_eq hk ha
  have hrb := valRep_rep_eq hk hb
  obtain ⟨za, rfl, _, hea⟩ := valRep_int_unfold hk ha
  obtain ⟨zb, rfl, _, heb⟩ := valRep_int_unfold hk hb
  have hbit_eq : ∀ (f : Nat → Nat → Nat),
      (∀ x y i, (f x y).testBit i = (f (if x.testBit i then 1 else 0) (if y.testBit i then 1 else 0)).testBit 0) →
      ∀ (x y n : Nat), f (x % 2 ^ n) (y % 2 ^ n) % 2 ^ n = f x y % 2 ^ n := by
    intro f hf x y n
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < n
    · simp only [hi, decide_true, Bool.true_and]
      rw [hf (x % 2 ^ n) (y % 2 ^ n) i, hf x y i, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp [hi]
    · simp [hi]
  rw [hk]
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk
    rcases h3264 with rfl | rfl | rfl <;>
      (simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, BitVec.toNat_setWidth,
        BitVec.toNat_add, BitVec.toNat_ofInt, Ir.IT.rep, Ir.IntW.bits]; omega)
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk
    rcases h3264 with rfl | rfl | rfl <;>
      (simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, BitVec.toNat_setWidth,
        BitVec.toNat_sub, BitVec.toNat_ofInt, Ir.IT.rep, Ir.IntW.bits]; omega)
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb, BitVec.toNat_setWidth,
        BitVec.toNat_mul, Ir.IntW.bits]
      have hm1 : (BitVec.ofInt 64 za).setWidth 32 * (BitVec.ofInt 64 zb).setWidth 32 = (BitVec.ofInt 64 (za * zb)).setWidth 32 := by
        apply BitVec.eq_of_toNat_eq
        have h1 := congrArg BitVec.toNat ((BitVec.ofInt_mul (n := 32) za zb).symm)
        simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofInt] at h1 ⊢
        have hc : ∀ x : Int, ((x % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ 32) = (x % ((2 ^ 32 : Nat) : Int)).toNat := fun x => by
          have := it_rep_mod_bv s 32 (by decide) x; rwa [BitVec.toNat_ofInt] at this
        rw [hc za, hc zb, hc (za * zb)]; exact h1
      have h2 := congrArg BitVec.toNat hm1
      simp only [BitVec.toNat_mul, BitVec.toNat_setWidth] at h2
      have hlt32 : ∀ x : Nat, x % 2 ^ 32 < 2 ^ 64 := fun x => by omega
      simp only [hlt32, Nat.mod_eq_of_lt, Nat.mod_mod]
      have h2' : ((BitVec.ofInt 64 za).toNat % 2 ^ 32 * ((BitVec.ofInt 64 zb).toNat % 2 ^ 32)) % 2 ^ 32 =
          (BitVec.ofInt 64 (za * zb)).toNat % 2 ^ 32 := by
        simpa [BitVec.toNat_mul, BitVec.toNat_setWidth] using h2
      have hlt64 : ∀ x : Nat, x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := fun x => Nat.mod_mod_of_dvd x (by decide)
      rw [hlt64, h2']
      exact it_rep_mod_bv s 32 (by decide) (za * zb)
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb]
      rw [← BitVec.ofInt_mul]; exact it_rep_mod_bv s 64 (by decide) (za * zb)
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, heb]
      rw [← BitVec.ofInt_mul]; exact it_rep_mod_bv s 64 (by decide) (za * zb)
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk; rw [it_rep_nat]
    rw [show (Ir.IT.mk s bw.bits).rep za = (evalSymExpr ρ ea).toNat % 2 ^ bw.bits from hra.symm,
        show (Ir.IT.mk s bw.bits).rep zb = (evalSymExpr ρ eb).toNat % 2 ^ bw.bits from hrb.symm]
    have hbw : ∀ x y n, ((x % 2 ^ n) &&& (y % 2 ^ n)) % 2 ^ n = (x &&& y) % 2 ^ n :=
      hbit_eq Nat.land (fun x y i => by
        change (x &&& y).testBit i = ((if x.testBit i = true then 1 else 0) &&& (if y.testBit i = true then 1 else 0)).testBit 0
        rw [Nat.testBit_and, Nat.testBit_and]
        cases x.testBit i <;> cases y.testBit i <;> rfl)
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_and, Ir.IntW.bits]
      have hlt : ∀ x : Nat, x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := fun x => Nat.mod_eq_of_lt (by omega)
      simp only [hlt, Nat.mod_mod]; rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_and, Ir.IntW.bits]
      have ha_lt := (evalSymExpr ρ ea).isLt; have hb_lt := (evalSymExpr ρ eb).isLt
      simp [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_and, Ir.IntW.bits]
      have ha_lt := (evalSymExpr ρ ea).isLt; have hb_lt := (evalSymExpr ρ eb).isLt
      simp [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk; rw [it_rep_nat]
    rw [show (Ir.IT.mk s bw.bits).rep za = (evalSymExpr ρ ea).toNat % 2 ^ bw.bits from hra.symm,
        show (Ir.IT.mk s bw.bits).rep zb = (evalSymExpr ρ eb).toNat % 2 ^ bw.bits from hrb.symm]
    have hbw : ∀ x y n, ((x % 2 ^ n) ||| (y % 2 ^ n)) % 2 ^ n = (x ||| y) % 2 ^ n :=
      hbit_eq Nat.lor (fun x y i => by
        change (x ||| y).testBit i = ((if x.testBit i = true then 1 else 0) ||| (if y.testBit i = true then 1 else 0)).testBit 0
        rw [Nat.testBit_or, Nat.testBit_or]
        cases x.testBit i <;> cases y.testBit i <;> rfl)
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_or, Ir.IntW.bits]
      have hlt : ∀ x : Nat, x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := fun x => Nat.mod_eq_of_lt (by omega)
      simp only [hlt, Nat.mod_mod]; rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_or, Ir.IntW.bits]
      have ha_lt := (evalSymExpr ρ ea).isLt; have hb_lt := (evalSymExpr ρ eb).isLt
      simp [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_or, Ir.IntW.bits]
      have ha_lt := (evalSymExpr ρ ea).isLt; have hb_lt := (evalSymExpr ρ eb).isLt
      simp [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk; rw [it_rep_nat]
    rw [show (Ir.IT.mk s bw.bits).rep za = (evalSymExpr ρ ea).toNat % 2 ^ bw.bits from hra.symm,
        show (Ir.IT.mk s bw.bits).rep zb = (evalSymExpr ρ eb).toNat % 2 ^ bw.bits from hrb.symm]
    have hbw : ∀ x y n, ((x % 2 ^ n) ^^^ (y % 2 ^ n)) % 2 ^ n = (x ^^^ y) % 2 ^ n :=
      hbit_eq Nat.xor (fun x y i => by
        change (x ^^^ y).testBit i = ((if x.testBit i = true then 1 else 0) ^^^ (if y.testBit i = true then 1 else 0)).testBit 0
        rw [Nat.testBit_xor, Nat.testBit_xor]
        cases x.testBit i <;> cases y.testBit i <;> rfl)
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_setWidth, BitVec.toNat_xor, Ir.IntW.bits]
      have hlt : ∀ x : Nat, x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := fun x => Nat.mod_eq_of_lt (by omega)
      simp only [hlt, Nat.mod_mod]; rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_xor, Ir.IntW.bits]
      have ha_lt := (evalSymExpr ρ ea).isLt; have hb_lt := (evalSymExpr ρ eb).isLt
      simp [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, BitVec.toNat_xor, Ir.IntW.bits]
      have ha_lt := (evalSymExpr ρ ea).isLt; have hb_lt := (evalSymExpr ρ eb).isLt
      simp [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]

theorem total_not_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a : Ir.Val} {ea : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    ValRep T ty (Ir.Total.not.run T ty ty a a)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.un .not wd ea))) := by
  intro wd
  have hra := valRep_rep_eq hk ha
  rw [hk]
  simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it]
  apply canonizeIrInt_wrap_sound hk
  have hsub_lt := it_rep_lt (Ir.IT.mk s bw.bits) a.toInt
  have hcast : ((2 ^ bw.bits - 1 - (Ir.IT.mk s bw.bits).rep a.toInt : Nat) : Int) =
      (2 ^ bw.bits : Int) - 1 - ((Ir.IT.mk s bw.bits).rep a.toInt : Int) := by
    change ((2 ^ bw.bits - 1 - (Ir.IT.mk s bw.bits).rep a.toInt : Nat) : Int) =
      ((2 ^ bw.bits : Nat) : Int) - 1 - ((Ir.IT.mk s bw.bits).rep a.toInt : Int)
    omega
  rw [← hcast, it_rep_nat, ← hra]
  rcases h3264 with rfl | rfl | rfl <;>
    (simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, BitVec.toNat_setWidth,
      BitVec.toNat_not, Ir.IntW.bits]; omega)

theorem masked_eq_bv_mod (s : Bool) (bits : Nat) (h3264 : bits = 32 ∨ bits = 64)
    {T : Ir.Types} {ρ : SymEnv} {arg : IrSymArg} {v : Ir.Val}
    (hrel : IrArgRel T ρ arg v) (hint : argIsIntOrLit64 T arg = true) :
    (Ir.IT.mk s bits).masked v.toInt = (evalSymExpr ρ arg.expr).toNat % bits := by
  have hdvd : (bits : Int) ∣ (2 ^ 64 : Int) := by rcases h3264 with rfl | rfl <;> decide
  have hw_eq : (evalSymExpr ρ arg.expr).toNat = (BitVec.ofInt 64 v.toInt).toNat := by
    cases hrel with
    | typed hv =>
      rename_i ty e
      unfold ValRep at hv; unfold argIsIntOrLit64 at hint
      cases hk : T.key ty <;> simp only [hk] at hv hint
      all_goals try exact hv.elim
      · cases v <;> try exact hv.elim
        exact congrArg BitVec.toNat hv.2
      · cases v <;> try exact hv.elim
        rename_i b; dsimp only [IrSymArg.expr]; rw [hv]; cases b <;> simp [Ir.Val.toInt]
      · cases v <;> try exact hv.elim
        exact congrArg BitVec.toNat hv.2.2
      · cases hint
      · cases hint
    | lit _ _ => rfl
  rw [hw_eq, BitVec.toNat_ofInt]
  unfold Ir.IT.masked
  have heq : (v.toInt % ((2 ^ 64 : Nat) : Int)) % (bits : Int) = v.toInt % (bits : Int) :=
    Int.emod_emod_of_dvd v.toInt (by exact_mod_cast hdvd)
  have hnn64 : 0 ≤ v.toInt % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg v.toInt (by decide)
  have hnn_b : 0 ≤ v.toInt % (bits : Int) := Int.emod_nonneg v.toInt (by rcases h3264 with rfl | rfl <;> decide)
  have hc : ((v.toInt % (bits : Int)).toNat : Int) = (((v.toInt % ((2 ^ 64 : Nat) : Int)).toNat % bits : Nat) : Int) := by
    rw [Int.natCast_emod, Int.toNat_of_nonneg hnn64, Int.toNat_of_nonneg hnn_b]; exact heq.symm
  exact_mod_cast hc

theorem total_shift_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea : SymExpr} {barg : IrSymArg}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : IrArgRel T ρ barg b)
    (hbint : argIsIntOrLit64 T barg = true) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    let sop := if s then SymBin.asr else SymBin.lsr
    ValRep T ty (Ir.Total.shlWrap.run T ty ty a b)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin .lsl wd ea barg.expr))) ∧
    ValRep T ty (Ir.Total.shrWrap.run T ty ty a b)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin sop wd ea barg.expr))) := by
  intro wd sop
  have hbits3264 : bw.bits = 32 ∨ bw.bits = 64 := by rcases h3264 with rfl | rfl | rfl <;> simp [Ir.IntW.bits]
  have hmask := masked_eq_bv_mod s bw.bits hbits3264 hb hbint
  obtain ⟨za, rfl, hfit_a, hea⟩ := valRep_int_unfold hk ha
  have hsh_eq : ∀ (n : Nat) (x : Int) (k : Nat),
      (BitVec.ofInt n x).toNat * 2 ^ k % 2 ^ n = ((x * (2 : Int) ^ k) % ((2 ^ n : Nat) : Int)).toNat := by
    intro n x k
    rw [BitVec.toNat_ofInt]
    have hp : (0 : Int) < ((2 ^ n : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos n
    have hnn := Int.emod_nonneg x (Int.ne_of_gt hp)
    have hmul : (x * (2 : Int) ^ k) % ((2 ^ n : Nat) : Int) =
        ((x % ((2 ^ n : Nat) : Int)) * ((2 ^ k : Nat) : Int)) % ((2 ^ n : Nat) : Int) := by
      have hp_eq : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by exact_mod_cast rfl
      have h1 := Int.mul_emod (x % ((2 ^ n : Nat) : Int)) ((2 ^ k : Nat) : Int) ((2 ^ n : Nat) : Int)
      have h2 := Int.mul_emod x ((2 ^ k : Nat) : Int) ((2 ^ n : Nat) : Int)
      rw [hp_eq, h2, h1, Int.emod_emod]
    rw [hmul]
    have hcast_n : ((x % ((2 ^ n : Nat) : Int)).toNat * 2 ^ k % 2 ^ n : Nat) =
        ((((x % ((2 ^ n : Nat) : Int)).toNat : Int) * ((2 ^ k : Nat) : Int)) % ((2 ^ n : Nat) : Int)).toNat := by
      rw [← Int.natCast_mul, ← Int.natCast_emod, Int.toNat_natCast]
    have hmul_eq : (x % ((2 ^ n : Nat) : Int)) * ((2 ^ k : Nat) : Int) =
        ((x % ((2 ^ n : Nat) : Int)).toNat : Int) * ((2 ^ k : Nat) : Int) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [hmul_eq, ← hcast_n]
  have hshr_unsigned : ∀ (n : Nat) (x : Int) (k : Nat), 0 ≤ x → x < (2 ^ n : Int) →
      (BitVec.ofInt n x).toNat >>> k = (x / (2 : Int) ^ k).toNat := by
    intro n x k h0 hlt
    rw [Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt,
        Int.emod_eq_of_lt h0 (by exact_mod_cast hlt)]
    have hx : x = (x.toNat : Int) := (Int.toNat_of_nonneg h0).symm
    conv => rhs; rw [hx]
    have hdiv : ((x.toNat : Int) / ((2 : Int) ^ k)) = ((x.toNat / 2 ^ k : Nat) : Int) := by
      have : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by exact_mod_cast rfl
      rw [this, ← Int.natCast_ediv]
    rw [hdiv, Int.toNat_natCast]
  have hshr_signed : ∀ (n : Nat) (x : Int) (k : Nat), 0 < n → n ≤ 64 →
      -(2 ^ (n - 1) : Int) ≤ x → x < (2 ^ (n - 1) : Int) →
      (BitVec.ofInt n x).sshiftRight k = BitVec.ofInt n (x / (2 : Int) ^ k) := by
    intro n x k hpos hle hlo hhi
    apply BitVec.eq_of_toInt_eq
    have hpow : (2 : Nat) ^ n = 2 * 2 ^ (n - 1) := by
      have hsub : n = (n - 1) + 1 := by omega
      rw [hsub]; exact Nat.pow_succ'
    have hbmod_id : ∀ y : Int, -(2 ^ (n - 1) : Int) ≤ y → y < (2 ^ (n - 1) : Int) → y.bmod (2 ^ n) = y := by
      intro y a1 a2; unfold Int.bmod
      have hp_i : ((2 ^ n : Nat) : Int) = 2 * (2 : Int) ^ (n - 1) := by exact_mod_cast hpow
      have hhalf_i : (((2 ^ n : Nat) : Int) + 1) / 2 = (2 : Int) ^ (n - 1) := by
        have hpos_p : (0 : Int) < (2 : Int) ^ (n - 1) := by exact_mod_cast Nat.two_pow_pos (n - 1)
        omega
      by_cases hy : y < 0
      · have hmod : y % ((2 ^ n : Nat) : Int) = y + ((2 ^ n : Nat) : Int) := by
          have h1 : (y + ((2 ^ n : Nat) : Int)) % ((2 ^ n : Nat) : Int) = y % ((2 ^ n : Nat) : Int) := by
            rw [Int.add_emod, Int.emod_self, Int.add_zero, Int.emod_emod]
          rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
        dsimp only; rw [hmod, hhalf_i, ite_eq_right (by omega)]; omega
      · have hmod : y % ((2 ^ n : Nat) : Int) = y := Int.emod_eq_of_lt (by omega) (by omega)
        dsimp only; rw [hmod, hhalf_i, ite_eq_left (by omega)]
    have h2p : (0 : Int) < (2 : Int) ^ k := by exact_mod_cast Nat.two_pow_pos k
    have h1p : (1 : Int) ≤ (2 : Int) ^ k := by omega
    have hpow_ge : (0 : Int) ≤ (2 : Int) ^ (n - 1) := by exact_mod_cast Nat.zero_le (2 ^ (n - 1))
    have hlo_q : -(2 ^ (n - 1) : Int) ≤ x / (2 : Int) ^ k :=
      Int.le_ediv_of_mul_le h2p (by
        have hmul : (2 : Int) ^ (n - 1) * 1 ≤ (2 : Int) ^ (n - 1) * (2 : Int) ^ k :=
          Int.mul_le_mul_of_nonneg_left h1p hpow_ge
        have hneg : -((2 : Int) ^ (n - 1)) * (2 : Int) ^ k = -((2 : Int) ^ (n - 1) * (2 : Int) ^ k) := Int.neg_mul _ _
        omega)
    have hhi_q : x / (2 : Int) ^ k < (2 ^ (n - 1) : Int) :=
      Int.ediv_lt_of_lt_mul h2p (by
        have hmul : (2 : Int) ^ (n - 1) * 1 ≤ (2 : Int) ^ (n - 1) * (2 : Int) ^ k :=
          Int.mul_le_mul_of_nonneg_left h1p hpow_ge
        omega)
    rw [BitVec.toInt_sshiftRight, BitVec.toInt_ofInt, hbmod_id x hlo hhi,
        BitVec.toInt_ofInt, hbmod_id _ hlo_q hhi_q, Int.shiftRight_eq_div_pow, Int.natCast_pow]
    rfl
  rw [hk]
  constructor
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    apply canonizeIrInt_wrap_sound hk
    change (evalSymExpr ρ (.bin .lsl wd ea barg.expr)).toNat % 2 ^ bw.bits =
      (Ir.IT.mk s bw.bits).rep (za * 2 ^ (Ir.IT.mk s bw.bits).masked b.toInt)
    rw [hmask]
    rcases h3264 with rfl | rfl | rfl
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits,
        BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have hlt32 : ∀ x : Nat, x % 2 ^ 32 < 2 ^ 64 := fun x => by omega
      have hsh32 : ((evalSymExpr ρ barg.expr).toNat % 2 ^ 32) % 32 = (evalSymExpr ρ barg.expr).toNat % 32 := by omega
      simp only [hsh32, hlt32, Nat.mod_eq_of_lt, Nat.mod_mod]
      have hzb : (BitVec.ofInt 64 za).toNat % 2 ^ 32 = (BitVec.ofInt 32 za).toNat := by
        have := it_rep_mod_bv s 32 (by decide) za
        rw [BitVec.toNat_ofInt] at this ⊢; exact this
      rw [hzb]; exact hsh_eq 32 za _
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod]
      exact hsh_eq 64 za ((evalSymExpr ρ barg.expr).toNat % 64)
    · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits,
        BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod]
      exact hsh_eq 64 za ((evalSymExpr ρ barg.expr).toNat % 64)
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.Val.toInt]
    have hfit_shr : (Ir.IT.mk s bw.bits).fits (za / 2 ^ (Ir.IT.mk s bw.bits).masked b.toInt) = true := by
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit_a ⊢
      have hpos : (0 : Int) < (2 : Int) ^ (Ir.IT.mk s bw.bits).masked b.toInt := by exact_mod_cast Nat.two_pow_pos _
      have hge1 : (1 : Int) ≤ (2 : Int) ^ (Ir.IT.mk s bw.bits).masked b.toInt := by omega
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit_a ⊢
      cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] at hfit_a ⊢
      · have hpos_p : (0 : Int) < (2 : Int) ^ bw.bits := by exact_mod_cast Nat.two_pow_pos bw.bits
        have hcast_b : ((2 ^ bw.bits : Nat) : Int) = (2 : Int) ^ bw.bits := by exact_mod_cast rfl
        have hmul : (2 : Int) ^ bw.bits * 1 ≤ (2 : Int) ^ bw.bits * (2 : Int) ^ (Ir.IT.mk false bw.bits).masked b.toInt :=
          Int.mul_le_mul_of_nonneg_left hge1 (by omega)
        have hza_lt : za < (2 : Int) ^ bw.bits := by
          have h2 : za ≤ (2 : Int) ^ bw.bits - 1 := hfit_a.2
          omega
        have h1 : za / (2 : Int) ^ (Ir.IT.mk false bw.bits).masked b.toInt < (2 : Int) ^ bw.bits :=
          Int.ediv_lt_of_lt_mul hpos (by omega)
        exact ⟨Int.ediv_nonneg hfit_a.1 (by omega), by omega⟩
      · have hp : (0 : Int) ≤ (2 : Int) ^ (bw.bits - 1) := by exact_mod_cast Nat.zero_le _
        have hmul : (2 : Int) ^ (bw.bits - 1) * 1 ≤ (2 : Int) ^ (bw.bits - 1) * (2 : Int) ^ (Ir.IT.mk true bw.bits).masked b.toInt :=
          Int.mul_le_mul_of_nonneg_left hge1 hp
        have hneg : -((2 : Int) ^ (bw.bits - 1)) * (2 : Int) ^ (Ir.IT.mk true bw.bits).masked b.toInt =
            -((2 : Int) ^ (bw.bits - 1) * (2 : Int) ^ (Ir.IT.mk true bw.bits).masked b.toInt) := Int.neg_mul _ _
        exact ⟨Int.le_ediv_of_mul_le hpos (by omega),
               by have := Int.ediv_lt_of_lt_mul hpos (by omega : za < (2 : Int) ^ (bw.bits - 1) * (2 : Int) ^ (Ir.IT.mk true bw.bits).masked b.toInt); omega⟩
    apply canonizeIrInt_fits_sound hk hfit_shr; rw [hmask]
    unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit_a
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit_a
    have hsh32 : ((evalSymExpr ρ barg.expr).setWidth 32).toNat % 32 = (evalSymExpr ρ barg.expr).toNat % 32 := by
      simp [BitVec.toNat_setWidth]
    rcases h3264 with rfl | rfl | rfl <;> cases s
    · simp only [wd, sop, Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits] at hfit_a ⊢
      have hsw : (BitVec.ofInt 64 za).setWidth 32 = BitVec.ofInt 32 za := by
        apply BitVec.eq_of_toNat_eq; have := it_rep_mod_bv false 32 (by decide) za
        rw [BitVec.toNat_ofInt] at this; rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; exact this
      have hrt : ∀ x : BitVec 32, (x.setWidth 64).setWidth 32 = x := fun x => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
      have hsh32' : ((BitVec.setWidth 64 (BitVec.setWidth 32 (evalSymExpr ρ barg.expr))).toNat % 32) = (evalSymExpr ρ barg.expr).toNat % 32 := by
        simp [BitVec.toNat_setWidth]
      rw [hsh32', hsw, hrt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
          hshr_unsigned 32 za _ hfit_a.1 (by omega)]
      have hq_nn : 0 ≤ za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32) := Int.ediv_nonneg hfit_a.1 (by exact_mod_cast Nat.zero_le _)
      have hq_lt : za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32) < ((2 ^ 32 : Nat) : Int) := by
        have hpos : (0 : Int) < (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32) := by exact_mod_cast Nat.two_pow_pos _
        have hge1 : (1 : Int) ≤ (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32) := by omega
        have hmul : (4294967296 : Int) * 1 ≤ 4294967296 * (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32) :=
          Int.mul_le_mul_of_nonneg_left hge1 (by decide)
        exact Int.ediv_lt_of_lt_mul hpos (by omega)
      unfold Ir.IT.rep; rw [Int.emod_eq_of_lt hq_nn hq_lt]
      simp only [Nat.mod_eq_of_lt (show (za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32)).toNat < 2 ^ 32 by omega),
                 Nat.mod_eq_of_lt (show (za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32)).toNat < 2 ^ 64 by omega)]
    · simp only [wd, sop, ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits] at hfit_a ⊢
      have hsw : (BitVec.ofInt 64 za).setWidth 32 = BitVec.ofInt 32 za := by
        apply BitVec.eq_of_toNat_eq; have := it_rep_mod_bv true 32 (by decide) za
        rw [BitVec.toNat_ofInt] at this; rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]; exact this
      have hrt : ∀ x : BitVec 32, (x.setWidth 64).setWidth 32 = x := fun x => by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
      have hsh32' : ((BitVec.setWidth 64 (BitVec.setWidth 32 (evalSymExpr ρ barg.expr))).toNat % 32) = (evalSymExpr ρ barg.expr).toNat % 32 := by
        simp [BitVec.toNat_setWidth]
      rw [hsh32', hsw, hrt, hshr_signed 32 za _ (by decide) (by decide) (by omega) (by omega)]
      have hmod := it_rep_mod_bv true 32 (by decide) (za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32))
      rw [BitVec.toNat_ofInt] at hmod
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
      have hp32 : (0 : Int) < ((2 ^ 32 : Nat) : Int) := by decide
      have hlt32 : ((za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32)) % ((2 ^ 32 : Nat) : Int)).toNat < 2 ^ 32 := by
        have hm := Int.emod_lt_of_pos (za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32)) hp32
        have hnn := Int.emod_nonneg (za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32)) (Int.ne_of_gt hp32)
        have : (((za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 32)) % ((2 ^ 32 : Nat) : Int)).toNat : Int) < ((2 ^ 32 : Nat) : Int) := by
          rw [Int.toNat_of_nonneg hnn]; exact hm
        exact_mod_cast this
      rw [Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt hlt32]
      exact (by rfl : _ = (Ir.IT.mk true 32).rep _)
    · simp only [wd, sop, Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits] at hfit_a ⊢
      rw [BitVec.toNat_ushiftRight, hshr_unsigned 64 za _ hfit_a.1 (by omega)]
      unfold Ir.IT.rep
      have hq_nn : 0 ≤ za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) := Int.ediv_nonneg hfit_a.1 (by exact_mod_cast Nat.zero_le _)
      have hq_lt : za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) < ((2 ^ 64 : Nat) : Int) := by
        have hpos : (0 : Int) < (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) := by exact_mod_cast Nat.two_pow_pos _
        have hge1 : (1 : Int) ≤ (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) := by omega
        have hmul : (18446744073709551616 : Int) * 1 ≤ 18446744073709551616 * (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) :=
          Int.mul_le_mul_of_nonneg_left hge1 (by decide)
        exact Int.ediv_lt_of_lt_mul hpos (by omega)
      rw [Int.emod_eq_of_lt hq_nn hq_lt]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [wd, sop, ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits] at hfit_a ⊢
      rw [hshr_signed 64 za _ (by decide) (by decide) (by omega) (by omega)]
      exact it_rep_mod_bv true 64 (by decide) _
    · simp only [wd, sop, Bool.false_eq_true, ite_false, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits] at hfit_a ⊢
      rw [BitVec.toNat_ushiftRight, hshr_unsigned 64 za _ hfit_a.1 (by omega)]
      unfold Ir.IT.rep
      have hq_nn : 0 ≤ za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) := Int.ediv_nonneg hfit_a.1 (by exact_mod_cast Nat.zero_le _)
      have hq_lt : za / (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) < ((2 ^ 64 : Nat) : Int) := by
        have hpos : (0 : Int) < (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) := by exact_mod_cast Nat.two_pow_pos _
        have hge1 : (1 : Int) ≤ (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) := by omega
        have hmul : (18446744073709551616 : Int) * 1 ≤ 18446744073709551616 * (2 : Int) ^ ((evalSymExpr ρ barg.expr).toNat % 64) :=
          Int.mul_le_mul_of_nonneg_left hge1 (by decide)
        exact Int.ediv_lt_of_lt_mul hpos (by omega)
      rw [Int.emod_eq_of_lt hq_nn hq_lt]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [wd, sop, ite_true, evalSymExpr, evalSymBin, A64.State.maskWidth, hea, Ir.IntW.bits] at hfit_a ⊢
      rw [hshr_signed 64 za _ (by decide) (by decide) (by omega) (by omega)]
      exact it_rep_mod_bv true 64 (by decide) _

theorem ofBits_testBit (bs : List Bool) (i : Nat) :
    (Ir.ofBits bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [Ir.ofBits]
  | cons b bs ih =>
    simp only [Ir.ofBits, List.foldr_cons]
    change ((if b then 1 else 0) + 2 * Ir.ofBits bs).testBit i = (b :: bs).getD i false
    cases i with
    | zero => cases b <;> simp [Nat.testBit_zero]
    | succ k =>
      have : ((if b then 1 else 0) + 2 * Ir.ofBits bs) / 2 = Ir.ofBits bs := by
        cases b
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
      rw [Nat.testBit_succ, this, ih k]; rfl

theorem bitsOf_length (n x : Nat) : (Ir.bitsOf n x).length = n := by simp [Ir.bitsOf]

theorem bitsOf_getD (n x i : Nat) :
    (Ir.bitsOf n x).getD i false = (decide (i < n) && x.testBit i) := by
  unfold Ir.bitsOf
  by_cases hi : i < n
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, hi]

private theorem clzBv_go_eq (v : BitVec 64) (bits : Nat) (hbits : bits ≤ 64) :
    ∀ (i acc : Nat), i ≤ bits →
      clzBv.go v bits i acc =
        acc + (((List.range (bits - i)).map (fun j => v.toNat.testBit (bits - 1 - (i + j)))).takeWhile (!·)).length := by
  intro i acc hi
  unfold clzBv.go
  by_cases hge : i ≥ bits
  · rw [ite_eq_left hge, show bits - i = 0 by omega]; simp
  · rw [ite_eq_right hge]
    have hget : v.getLsbD (bits - 1 - i) = v.toNat.testBit (bits - 1 - i) := rfl
    have hlist : List.range (bits - i) = 0 :: (List.range (bits - (i + 1))).map (· + 1) := by
      rw [show bits - i = (bits - (i + 1)) + 1 by omega, List.range_succ_eq_map]
    rw [hlist]; simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    by_cases hbit : v.getLsbD (bits - 1 - i) = true
    · rw [ite_eq_left hbit]; rw [hget] at hbit; simp [hbit]
    · rw [ite_eq_right hbit]; rw [hget] at hbit
      have hf : v.toNat.testBit (bits - 1 - i) = false := by cases h : v.toNat.testBit (bits - 1 - i) <;> simp_all
      simp only [hf, Bool.not_false, List.takeWhile_cons_of_pos, List.length_cons]
      have ih := clzBv_go_eq v bits hbits (i + 1) (acc + 1) (by omega)
      have hmap : List.map (fun x => v.toNat.testBit (bits - 1 - (i + (x + 1)))) (List.range (bits - (i + 1))) =
          List.map (fun j => v.toNat.testBit (bits - 1 - (i + 1 + j))) (List.range (bits - (i + 1))) := by
        apply List.map_congr_left; intro j _; congr 2; omega
      change clzBv.go v bits (i + 1) (acc + 1) = _
      rw [ih, hmap]; omega

theorem total_clz_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a : Ir.Val} {ea : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    ValRep T ty (Ir.Total.clz.run T ty ty a a)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.un .clz wd ea))) := by
  intro wd
  have hra := valRep_rep_eq hk ha
  rw [hk]; simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it]
  have hlen_tw : ∀ {α : Type} (p : α → Bool) (l : List α), (l.takeWhile p).length ≤ l.length := by
    intro α p l; induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.takeWhile_cons, List.length_cons]
      split <;> simp <;> omega
  have hlen_le : ∀ n x, ((Ir.bitsOf n x).reverse.takeWhile (!·)).length ≤ n := fun n x => by
    calc _ ≤ (Ir.bitsOf n x).reverse.length := hlen_tw _ _
      _ = n := by simp [bitsOf_length]
  have hfit_c : (Ir.IT.mk s bw.bits).fits ↑(((Ir.bitsOf bw.bits ((Ir.IT.mk s bw.bits).rep a.toInt)).reverse.takeWhile (!·)).length) = true := by
    have hl := hlen_le bw.bits ((Ir.IT.mk s bw.bits).rep a.toInt)
    unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi
    cases s <;> cases bw <;> simp [Ir.IntW.bits] at hl ⊢ <;> omega
  apply canonizeIrInt_fits_sound hk hfit_c
  rw [it_rep_nat]
  have hclz_eq : ∀ n : Nat, n ≤ 64 →
      clzBv (evalSymExpr ρ ea) n = ((Ir.bitsOf n ((evalSymExpr ρ ea).toNat % 2 ^ n)).reverse.takeWhile (!·)).length := by
    intro n hn; unfold clzBv
    rw [clzBv_go_eq _ n hn 0 0 (by omega), Nat.zero_add, Nat.sub_zero]
    congr 2; unfold Ir.bitsOf
    rw [← List.map_reverse]
    have hrev_eq : (List.range n).reverse = (List.range n).map (fun j => n - 1 - j) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_reverse, List.length_range, List.getElem_range, List.getElem_map]
    rw [hrev_eq]; simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left; intro j hj
    have hlt : j < n := List.mem_range.mp hj
    simp [Nat.testBit_mod_two_pow, show n - 1 - j < n by omega]
  rcases h3264 with rfl | rfl | rfl <;>
    (simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits] at hra ⊢
     rw [← hra, ← hclz_eq _ (by omega)]
     simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth])

private theorem rbitBv_go_tb (v : BitVec 64) (bits : Nat) (hbits : bits ≤ 64) :
    ∀ (i : Nat) (acc : BitVec 64), i ≤ bits →
      (∀ j, j < bits - i → acc.getLsbD j = false) →
      ∀ k < bits,
        (rbitBv.go v bits i acc).getLsbD k =
          if k < bits - i then v.getLsbD (bits - 1 - k) else acc.getLsbD k := by
  intro i acc hi hacc k hk
  unfold rbitBv.go
  by_cases hge : i ≥ bits
  · rw [ite_eq_left hge, ite_eq_right (by omega)]
  · rw [ite_eq_right hge]
    have hacc' : ∀ j, j < bits - (i + 1) →
        (acc ||| if v.getLsbD i then 1#64 <<< (bits - 1 - i) else 0#64).getLsbD j = false := by
      intro j hj; rw [BitVec.getLsbD_or, hacc j (by omega), Bool.false_or]
      by_cases hbi : v.getLsbD i = true
      · rw [ite_eq_left hbi, BitVec.getLsbD_shiftLeft]; simp [show j < bits - 1 - i by omega, show j < 64 by omega]
      · rw [ite_eq_right hbi, BitVec.getLsbD_zero]
    rw [rbitBv_go_tb v bits hbits (i + 1) _ (by omega) hacc' k hk]
    by_cases h1 : k < bits - (i + 1)
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k = bits - 1 - i
      · rw [ite_eq_left (by omega : k < bits - i), h2, show bits - 1 - (bits - 1 - i) = i by omega,
          BitVec.getLsbD_or, hacc (bits - 1 - i) (by omega), Bool.false_or]
        by_cases hbi : v.getLsbD i = true
        · rw [ite_eq_left hbi, BitVec.getLsbD_shiftLeft]; simp [show bits - 1 - i < 64 by omega, BitVec.getLsbD_one, hbi]
        · rw [ite_eq_right hbi, BitVec.getLsbD_zero]; cases h : v.getLsbD i <;> simp_all
      · rw [ite_eq_right (by omega : ¬(k < bits - i)), BitVec.getLsbD_or]
        by_cases hbi : v.getLsbD i = true
        · rw [ite_eq_left hbi, BitVec.getLsbD_shiftLeft]
          by_cases hlt' : k < bits - 1 - i
          · simp [hlt', show k < 64 by omega]
          · simp [hlt', show k < 64 by omega, BitVec.getLsbD_one, show k - (bits - 1 - i) ≠ 0 by omega]
        · rw [ite_eq_right hbi, BitVec.getLsbD_zero, Bool.or_false]

theorem total_rotr_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a b : Ir.Val} {ea : SymExpr} {barg : IrSymArg}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) (hb : IrArgRel T ρ barg b)
    (hbint : argIsIntOrLit64 T barg = true) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    ValRep T ty (Ir.Total.rotr.run T ty ty a b)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.bin .ror wd ea barg.expr))) := by
  intro wd
  have hbits3264 : bw.bits = 32 ∨ bw.bits = 64 := by rcases h3264 with rfl | rfl | rfl <;> simp [Ir.IntW.bits]
  have hmask := masked_eq_bv_mod s bw.bits hbits3264 hb hbint
  have hra := valRep_rep_eq hk ha
  rw [hk]; simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.IT.map]
  apply canonizeIrInt_wrap_sound hk
  rw [it_rep_nat, hmask]
  have hrot_tb : ∀ (n x k i : Nat), k < n → i < n →
      (Ir.ofBits ((Ir.bitsOf n x).drop k ++ (Ir.bitsOf n x).take k)).testBit i =
        if i < n - k then x.testBit (i + k) else x.testBit (i - (n - k)) := by
    intro n x k i hk' hi; rw [ofBits_testBit]
    have hdl : ((Ir.bitsOf n x).drop k).length = n - k := by simp [bitsOf_length]
    by_cases hlt : i < n - k
    · rw [ite_eq_left hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_getD]
      simp [show k + i < n by omega, Nat.add_comm]
    · rw [ite_eq_right hlt, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
        hdl, List.getElem?_take_of_lt (by omega), ← List.getD_eq_getElem?_getD, bitsOf_getD]
      simp [show i - (n - k) < n by omega]
  have hrep_eq : (Ir.IT.mk s bw.bits).rep a.toInt = (evalSymExpr ρ ea).toNat % 2 ^ bw.bits := hra.symm
  rw [hrep_eq]
  have hrot_eq : ∀ (n x k : Nat), n = 32 ∨ n = 64 → k < n →
      (if k = 0 then x % 2 ^ n else ((x % 2 ^ n) >>> k ||| (x % 2 ^ n) <<< (n - k)) % 2 ^ n) =
      Ir.ofBits ((Ir.bitsOf n (x % 2 ^ n)).drop k ++ (Ir.bitsOf n (x % 2 ^ n)).take k) % 2 ^ n := by
    intro n x k hn hk'
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < n
    · rw [Nat.testBit_mod_two_pow, hrot_tb n _ k i hk' hi]
      by_cases hk0 : k = 0
      · subst hk0; simp [Nat.testBit_mod_two_pow, hi]
      · simp only [hk0, ite_false, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and,
          Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
        by_cases hlt : i < n - k
        · simp [hlt, show ¬(n - k ≤ i) by omega, show k + i < n by omega, Nat.add_comm]
        · simp [hlt, show n - k ≤ i by omega, show ¬(k + i < n) by omega, show i - (n - k) < n by omega]
    · by_cases hk0 : k = 0 <;> simp [hk0, Nat.testBit_mod_two_pow, hi]
  have hrot_id : ∀ (n x : Nat), x % 2 ^ n = Ir.ofBits (Ir.bitsOf n (x % 2 ^ n)) % 2 ^ n := by
    intro n x; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ofBits_testBit, bitsOf_getD]
    by_cases hi : i < n <;> simp [hi, Nat.testBit_mod_two_pow]
  have hpow64_val : (18446744073709551616 : Nat) = 2 ^ 64 := by decide
  have hpow32_val : (4294967296 : Nat) = 2 ^ 32 := by decide
  rcases h3264 with rfl | rfl | rfl
  · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, Ir.IntW.bits]
    have hsh : ((BitVec.setWidth 64 (BitVec.setWidth 32 (evalSymExpr ρ barg.expr))).toNat % 32) = (evalSymExpr ρ barg.expr).toNat % 32 := by
      simp [BitVec.toNat_setWidth]
    have h := hrot_eq 32 (evalSymExpr ρ ea).toNat ((evalSymExpr ρ barg.expr).toNat % 32) (Or.inl rfl) (by omega)
    simp only [hsh]
    by_cases hk0 : (evalSymExpr ρ barg.expr).toNat % 32 = 0
    · have hlt_ea : (evalSymExpr ρ ea).toNat % 2 ^ 32 < 2 ^ 64 := by omega
      simp only [hk0, beq_self_eq_true, ite_true, BitVec.toNat_setWidth, hpow32_val,
        Nat.mod_eq_of_lt hlt_ea, Nat.mod_mod, List.drop_zero, List.take_zero, List.append_nil]
      exact hrot_id 32 (evalSymExpr ρ ea).toNat
    · have hbne : ((evalSymExpr ρ barg.expr).toNat % 32 == 0) = false := beq_false_of_ne hk0
      have hlt_ea : (evalSymExpr ρ ea).toNat % 2 ^ 32 < 2 ^ 64 := by omega
      simp only [hbne, Bool.false_eq_true, ite_false, BitVec.toNat_setWidth, BitVec.toNat_or,
        BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hpow32_val]
      rw [Nat.mod_eq_of_lt hlt_ea, Nat.mod_mod]
      rw [ite_eq_right hk0] at h
      rw [← h]; apply Nat.eq_of_testBit_eq; intro i
      simp only [hpow32_val, Nat.testBit_mod_two_pow, Nat.testBit_or]
      by_cases hi : i < 32
      · simp [hi, show i < 64 by omega]
      · simp [hi]
  · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, Ir.IntW.bits]
    have h := hrot_eq 64 (evalSymExpr ρ ea).toNat ((evalSymExpr ρ barg.expr).toNat % 64) (Or.inr rfl) (by omega)
    have ha_lt := (evalSymExpr ρ ea).isLt
    by_cases hk0 : (evalSymExpr ρ barg.expr).toNat % 64 = 0
    · simp only [hk0, beq_self_eq_true, ite_true, List.drop_zero, List.take_zero, List.append_nil]
      simpa [Nat.mod_eq_of_lt ha_lt] using hrot_id 64 (evalSymExpr ρ ea).toNat
    · have hbne : ((evalSymExpr ρ barg.expr).toNat % 64 == 0) = false := beq_false_of_ne hk0
      simp only [hbne, Bool.false_eq_true, ite_false, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hpow64_val]
      rw [ite_eq_right hk0, Nat.mod_eq_of_lt ha_lt] at h
      rw [Nat.mod_eq_of_lt ha_lt, ← h]; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow]
      by_cases hi : i < 64 <;> simp [hi]
  · simp only [wd, evalSymExpr, evalSymBin, A64.State.maskWidth, Ir.IntW.bits]
    have h := hrot_eq 64 (evalSymExpr ρ ea).toNat ((evalSymExpr ρ barg.expr).toNat % 64) (Or.inr rfl) (by omega)
    have ha_lt := (evalSymExpr ρ ea).isLt
    by_cases hk0 : (evalSymExpr ρ barg.expr).toNat % 64 = 0
    · simp only [hk0, beq_self_eq_true, ite_true, List.drop_zero, List.take_zero, List.append_nil]
      simpa [Nat.mod_eq_of_lt ha_lt] using hrot_id 64 (evalSymExpr ρ ea).toNat
    · have hbne : ((evalSymExpr ρ barg.expr).toNat % 64 == 0) = false := beq_false_of_ne hk0
      simp only [hbne, Bool.false_eq_true, ite_false, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hpow64_val]
      rw [ite_eq_right hk0, Nat.mod_eq_of_lt ha_lt] at h
      rw [Nat.mod_eq_of_lt ha_lt, ← h]; apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow]
      by_cases hi : i < 64 <;> simp [hi]

theorem total_rbit_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a : Ir.Val} {ea : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) :
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    ValRep T ty (Ir.Total.reverseBits.run T ty ty a a)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.un .rbit wd ea))) := by
  intro wd
  have hra := valRep_rep_eq hk ha
  have hrep_eq : (Ir.IT.mk s bw.bits).rep a.toInt = (evalSymExpr ρ ea).toNat % 2 ^ bw.bits := hra.symm
  rw [hk]; simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.IT.map]
  apply canonizeIrInt_wrap_sound hk; rw [it_rep_nat, hrep_eq]
  rcases h3264 with rfl | rfl | rfl
  · simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 32
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ofBits_testBit]
      have hrb := rbitBv_go_tb (BitVec.setWidth 64 (BitVec.setWidth 32 (evalSymExpr ρ ea))) 32 (by omega) 0 0#64 (by omega) (fun _ _ => BitVec.getLsbD_zero) i hi
      simp only [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]
      have hrev : (Ir.bitsOf 32 ((evalSymExpr ρ ea).toNat % 2 ^ 32)).reverse.getD i false = (evalSymExpr ρ ea).toNat.testBit (31 - i) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [bitsOf_length]; omega)]
        simp only [bitsOf_length, ← List.getD_eq_getElem?_getD, bitsOf_getD, show 32 - 1 - i < 32 by omega, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
      rw [hrev]; change (rbitBv _ 32).getLsbD i = _; rw [rbitBv, hrb]
      simp only [Nat.sub_zero, hi, ite_true, BitVec.getLsbD_setWidth, show 31 - i < 32 by omega, decide_true, Bool.true_and, show 32 - 1 - i < 64 by omega]; rfl
    · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
  · simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ofBits_testBit]
      have hrev : (Ir.bitsOf 64 ((evalSymExpr ρ ea).toNat % 2 ^ 64)).reverse.getD i false = (evalSymExpr ρ ea).toNat.testBit (63 - i) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [bitsOf_length]; omega)]
        simp only [bitsOf_length, ← List.getD_eq_getElem?_getD, bitsOf_getD, show 64 - 1 - i < 64 by omega, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
      simp only [hi, decide_true, Bool.true_and]
      rw [hrev]; change (rbitBv _ 64).getLsbD i = _
      rw [rbitBv, rbitBv_go_tb _ 64 (by omega) 0 0#64 (by omega) (fun _ _ => BitVec.getLsbD_zero) i hi]
      simp only [Nat.sub_zero, hi, ite_true]; rfl
    · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
  · simp only [wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ofBits_testBit]
      have hrev : (Ir.bitsOf 64 ((evalSymExpr ρ ea).toNat % 2 ^ 64)).reverse.getD i false = (evalSymExpr ρ ea).toNat.testBit (63 - i) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [bitsOf_length]; omega)]
        simp only [bitsOf_length, ← List.getD_eq_getElem?_getD, bitsOf_getD, show 64 - 1 - i < 64 by omega, decide_true, Bool.true_and, Nat.testBit_mod_two_pow]
      simp only [hi, decide_true, Bool.true_and]
      rw [hrev]; change (rbitBv _ 64).getLsbD i = _
      rw [rbitBv, rbitBv_go_tb _ 64 (by omega) 0 0#64 (by omega) (fun _ _ => BitVec.getLsbD_zero) i hi]
      simp only [Nat.sub_zero, hi, ite_true]; rfl
    · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]

private theorem chunks_bswap32_getD (x i : Nat) (hi : i < 32) :
    ((Ir.chunks (Ir.bitsOf 32 x)).reverse.flatten).getD i false =
      x.testBit ((3 - i / 8) * 8 + i % 8) := by
  have hchunks : Ir.chunks (Ir.bitsOf 32 x) =
      [(Ir.bitsOf 32 x).take 8, ((Ir.bitsOf 32 x).drop 8).take 8,
       ((Ir.bitsOf 32 x).drop 16).take 8, ((Ir.bitsOf 32 x).drop 24).take 8] := by
    simp [Ir.chunks, bitsOf_length, List.range_succ]
  rw [hchunks]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have hl : ∀ k, k ≤ 24 → (((Ir.bitsOf 32 x).drop k).take 8).length = 8 := fun k hk => by simp [bitsOf_length]; omega
  have hget : ∀ k j, k ≤ 24 → j < 8 → (((Ir.bitsOf 32 x).drop k).take 8).getD j false = x.testBit (k + j) := fun k j hk hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_getD]
    simp [show k + j < 32 by omega]
  have hstep : ∀ (bs tl : List Bool) (idx : Nat), bs.length = 8 →
      (bs ++ tl).getD idx false = if idx < 8 then bs.getD idx false else tl.getD (idx - 8) false := fun bs tl idx hbs => by
    by_cases h : idx < 8
    · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbs, ← List.getD_eq_getElem?_getD]
  rw [hstep _ _ i (hl 24 (by omega))]
  by_cases h0 : i < 8
  · rw [ite_eq_left h0, hget 24 i (by omega) h0]; congr 1; omega
  rw [ite_eq_right h0, hstep _ _ (i - 8) (hl 16 (by omega))]
  by_cases h1 : i < 16
  · rw [ite_eq_left (by omega), hget 16 (i - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega), hstep _ _ (i - 8 - 8) (hl 8 (by omega))]
  by_cases h2 : i < 24
  · rw [ite_eq_left (by omega), hget 8 (i - 8 - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega)]
  have h0_get := hget 0 (i - 8 - 8 - 8) (by omega) (by omega)
  simp only [List.drop_zero] at h0_get
  rw [h0_get]; congr 1; omega

private theorem chunks_bswap64_getD (x i : Nat) (hi : i < 64) :
    ((Ir.chunks (Ir.bitsOf 64 x)).reverse.flatten).getD i false =
      x.testBit ((7 - i / 8) * 8 + i % 8) := by
  have hchunks : Ir.chunks (Ir.bitsOf 64 x) =
      [(Ir.bitsOf 64 x).take 8, ((Ir.bitsOf 64 x).drop 8).take 8,
       ((Ir.bitsOf 64 x).drop 16).take 8, ((Ir.bitsOf 64 x).drop 24).take 8,
       ((Ir.bitsOf 64 x).drop 32).take 8, ((Ir.bitsOf 64 x).drop 40).take 8,
       ((Ir.bitsOf 64 x).drop 48).take 8, ((Ir.bitsOf 64 x).drop 56).take 8] := by
    simp [Ir.chunks, bitsOf_length, List.range_succ]
  rw [hchunks]; simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  have hl : ∀ k, k ≤ 56 → (((Ir.bitsOf 64 x).drop k).take 8).length = 8 := fun k hk => by simp [bitsOf_length]; omega
  have hget : ∀ k j, k ≤ 56 → j < 8 → (((Ir.bitsOf 64 x).drop k).take 8).getD j false = x.testBit (k + j) := fun k j hk hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD, bitsOf_getD]
    simp [show k + j < 64 by omega]
  have hstep : ∀ (bs tl : List Bool) (idx : Nat), bs.length = 8 →
      (bs ++ tl).getD idx false = if idx < 8 then bs.getD idx false else tl.getD (idx - 8) false := fun bs tl idx hbs => by
    by_cases h : idx < 8
    · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbs, ← List.getD_eq_getElem?_getD]
  rw [hstep _ _ i (hl 56 (by omega))]
  by_cases h0 : i < 8
  · rw [ite_eq_left h0, hget 56 i (by omega) h0]; congr 1; omega
  rw [ite_eq_right h0, hstep _ _ (i - 8) (hl 48 (by omega))]
  by_cases h1 : i < 16
  · rw [ite_eq_left (by omega), hget 48 (i - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega), hstep _ _ (i - 8 - 8) (hl 40 (by omega))]
  by_cases h2 : i < 24
  · rw [ite_eq_left (by omega), hget 40 (i - 8 - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega), hstep _ _ (i - 8 - 8 - 8) (hl 32 (by omega))]
  by_cases h3 : i < 32
  · rw [ite_eq_left (by omega), hget 32 (i - 8 - 8 - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega), hstep _ _ (i - 8 - 8 - 8 - 8) (hl 24 (by omega))]
  by_cases h4 : i < 40
  · rw [ite_eq_left (by omega), hget 24 (i - 8 - 8 - 8 - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega), hstep _ _ (i - 8 - 8 - 8 - 8 - 8) (hl 16 (by omega))]
  by_cases h5 : i < 48
  · rw [ite_eq_left (by omega), hget 16 (i - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega), hstep _ _ (i - 8 - 8 - 8 - 8 - 8 - 8) (hl 8 (by omega))]
  by_cases h6 : i < 56
  · rw [ite_eq_left (by omega), hget 8 (i - 8 - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)]; congr 1; omega
  rw [ite_eq_right (by omega)]
  have h0_get := hget 0 (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) (by omega) (by omega)
  simp only [List.drop_zero] at h0_get
  rw [h0_get]; congr 1; omega

private theorem bswap32Bv_getLsbD (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (bswap32Bv x).getLsbD i = x.toNat.testBit ((3 - i / 8) * 8 + i % 8) := by
  have hm0 : ∀ j : Nat, j < 32 → (0x0000_00ff#32).getLsbD j = decide (j < 8) :=
    fun j hj => (by decide : ∀ k : Fin 32, (0x0000_00ff#32).getLsbD k.val = decide (k.val < 8)) ⟨j, hj⟩
  have hm1 : ∀ j : Nat, j < 32 → (0x0000_ff00#32).getLsbD j = decide (8 ≤ j ∧ j < 16) :=
    fun j hj => (by decide : ∀ k : Fin 32, (0x0000_ff00#32).getLsbD k.val = decide (8 ≤ k.val ∧ k.val < 16)) ⟨j, hj⟩
  have hm2 : ∀ j : Nat, j < 32 → (0x00ff_0000#32).getLsbD j = decide (16 ≤ j ∧ j < 24) :=
    fun j hj => (by decide : ∀ k : Fin 32, (0x00ff_0000#32).getLsbD k.val = decide (16 ≤ k.val ∧ k.val < 24)) ⟨j, hj⟩
  have hm3 : ∀ j : Nat, j < 32 → (0xff00_0000#32).getLsbD j = decide (24 ≤ j) :=
    fun j hj => (by decide : ∀ k : Fin 32, (0xff00_0000#32).getLsbD k.val = decide (24 ≤ k.val)) ⟨j, hj⟩
  have hbyte : ∀ j : Nat, j < 32 →
      ((x &&& 0x0000_00ff#32) <<< 24 ||| (x &&& 0x0000_ff00#32) <<< 8 |||
       (x &&& 0x00ff_0000#32) >>> 8 ||| (x &&& 0xff00_0000#32) >>> 24).getLsbD j =
      if j < 8 then x.getLsbD (24 + j)
      else if j < 16 then x.getLsbD (8 + j)
      else if j < 24 then x.getLsbD (j - 8)
      else x.getLsbD (j - 24) := by
    intro j hj
    have h0 : ((x &&& 0x0000_00ff#32) <<< 24).getLsbD j = (decide (24 ≤ j) && x.getLsbD (j - 24)) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases h : j < 24
      · simp [h, show ¬(24 ≤ j) by omega]
      · simp [h, show 24 ≤ j by omega, BitVec.getLsbD_and, hm0 (j - 24) (by omega), show j - 24 < 8 by omega, hj]
    have h1 : ((x &&& 0x0000_ff00#32) <<< 8).getLsbD j = (decide (16 ≤ j ∧ j < 24) && x.getLsbD (j - 8)) := by
      rw [BitVec.getLsbD_shiftLeft]
      by_cases h : j < 8
      · simp [h, show ¬(16 ≤ j ∧ j < 24) by omega]
      · simp only [h, decide_false, Bool.false_eq_true, not_false_eq_true, Bool.true_and, hj, decide_true,
          BitVec.getLsbD_and, hm1 (j - 8) (by omega)]
        by_cases h' : 16 ≤ j ∧ j < 24
        · simp [h', show 8 ≤ j - 8 ∧ j - 8 < 16 by omega]
        · simp [h', show ¬(8 ≤ j - 8 ∧ j - 8 < 16) by omega]
    have h2 : ((x &&& 0x00ff_0000#32) >>> 8).getLsbD j = (decide (8 ≤ j ∧ j < 16) && x.getLsbD (8 + j)) := by
      rw [BitVec.getLsbD_ushiftRight]
      by_cases h : 8 + j < 32
      · simp only [BitVec.getLsbD_and, hm2 (8 + j) h]
        by_cases h' : 8 ≤ j ∧ j < 16
        · simp [h', show 16 ≤ 8 + j ∧ 8 + j < 24 by omega]
        · simp [h', show ¬(16 ≤ 8 + j ∧ 8 + j < 24) by omega]
      · simp [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 8 + j), show ¬(8 ≤ j ∧ j < 16) by omega]
    have h3 : ((x &&& 0xff00_0000#32) >>> 24).getLsbD j = (decide (j < 8) && x.getLsbD (24 + j)) := by
      rw [BitVec.getLsbD_ushiftRight]
      by_cases h : 24 + j < 32
      · simp only [BitVec.getLsbD_and, hm3 (24 + j) h]
        have h' : j < 8 := by omega
        simp [h', show 24 ≤ 24 + j by omega]
      · simp [BitVec.getLsbD_of_ge _ _ (by omega : 32 ≤ 24 + j), show ¬(j < 8) by omega]
    simp only [BitVec.getLsbD_or, h0, h1, h2, h3]
    by_cases a0 : j < 8
    · simp [a0, show ¬(8 ≤ j ∧ j < 16) by omega, show ¬(16 ≤ j ∧ j < 24) by omega, show ¬(24 ≤ j) by omega]
    · by_cases a1 : j < 16
      · simp [a0, a1, show 8 ≤ j ∧ j < 16 by omega, show ¬(16 ≤ j ∧ j < 24) by omega, show ¬(24 ≤ j) by omega]
      · by_cases a2 : j < 24
        · simp [a0, a1, a2, show ¬(8 ≤ j ∧ j < 16) by omega, show 16 ≤ j ∧ j < 24 by omega, show ¬(24 ≤ j) by omega]
        · simp [a0, a1, a2, show ¬(8 ≤ j ∧ j < 16) by omega, show ¬(16 ≤ j ∧ j < 24) by omega, show 24 ≤ j by omega]
  rw [bswap32Bv, hbyte i hi]
  by_cases a0 : i < 8
  · simp only [a0, ite_true, show (3 - i / 8) * 8 + i % 8 = 24 + i by omega]; rfl
  · by_cases a1 : i < 16
    · simp only [a0, a1, ite_false, ite_true, show (3 - i / 8) * 8 + i % 8 = 8 + i by omega]; rfl
    · by_cases a2 : i < 24
      · simp only [a0, a1, a2, ite_false, ite_true, show (3 - i / 8) * 8 + i % 8 = i - 8 by omega]; rfl
      · simp only [a0, a1, a2, ite_false, show (3 - i / 8) * 8 + i % 8 = i - 24 by omega]; rfl

theorem total_bswap_sound {T : Ir.Types} {ρ : SymEnv} {ty : Ir.Ty}
    {s : Bool} {bw : Ir.IntW} {a : Ir.Val} {ea : SymExpr}
    (hk : T.key ty = .int s bw) (h3264 : bw = .w32 ∨ bw = .w64 ∨ bw = .size)
    (ha : ValRep T ty a (evalSymExpr ρ ea)) :
    let sop := match bw with | .w32 => SymUn.rev32 | _ => SymUn.rev64
    let wd := match bw with | .w32 => A64.Width.w | _ => A64.Width.x
    ValRep T ty (Ir.Total.bswap.run T ty ty a a)
      (evalSymExpr ρ (canonizeIrInt (some (T.key ty)) (.un sop wd ea))) := by
  intro sop wd
  have hra := valRep_rep_eq hk ha
  have hrep_eq : (Ir.IT.mk s bw.bits).rep a.toInt = (evalSymExpr ρ ea).toNat % 2 ^ bw.bits := hra.symm
  rw [hk]; simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.it, Ir.IT.map]
  apply canonizeIrInt_wrap_sound hk; rw [it_rep_nat, hrep_eq]
  have h64 : ∀ (x : BitVec 64) i, i < 64 →
      ((bswap32Bv (x.setWidth 32)).setWidth 64 <<< 32 ||| (bswap32Bv ((x >>> 32).setWidth 32)).setWidth 64).toNat.testBit i =
        (Ir.ofBits ((Ir.chunks (Ir.bitsOf 64 (x.toNat % 2 ^ 64))).reverse.flatten)).testBit i := by
    intro x i hi
    rw [ofBits_testBit, chunks_bswap64_getD _ i hi]
    change ((bswap32Bv (x.setWidth 32)).setWidth 64 <<< 32 ||| (bswap32Bv ((x >>> 32).setWidth 32)).setWidth 64).getLsbD i = _
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases h32 : i < 32
    · simp only [h32, decide_true, Bool.true_and, Bool.false_and,
        Bool.false_or, BitVec.getLsbD_setWidth, hi,
        Nat.testBit_mod_two_pow, show (7 - i / 8) * 8 + i % 8 < 64 by omega]
      rw [bswap32Bv_getLsbD _ i h32]
      have hidx : 32 + ((3 - i / 8) * 8 + i % 8) = (7 - i / 8) * 8 + i % 8 := by omega
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, show (3 - i / 8) * 8 + i % 8 < 32 by omega, decide_true, Bool.true_and,
        show (7 - i / 8) * 8 + i % 8 < 64 by omega, hidx, h32]
      rfl
    · simp only [h32, decide_false, Bool.false_and, not_false_eq_true, Bool.true_and,
        Bool.or_false, BitVec.getLsbD_setWidth, hi, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
        Nat.testBit_mod_two_pow, show (7 - i / 8) * 8 + i % 8 < 64 by omega,
        BitVec.getLsbD_of_ge (bswap32Bv ((x >>> 32).setWidth 32)) i (by omega : 32 ≤ i)]
      rw [bswap32Bv_getLsbD _ (i - 32) (by omega)]
      have hidx : (3 - (i - 32) / 8) * 8 + (i - 32) % 8 = (7 - i / 8) * 8 + i % 8 := by omega
      simp only [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow,
        show (3 - (i - 32) / 8) * 8 + (i - 32) % 8 < 32 by omega, decide_true, Bool.true_and,
        show (7 - i / 8) * 8 + i % 8 < 32 by omega, hidx, Bool.not_false, Bool.or_false]
  rcases h3264 with rfl | rfl | rfl
  · simp only [sop, wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 32
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, ofBits_testBit, chunks_bswap32_getD _ i hi]
      simp only [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and, show i < 64 by omega]
      change (bswap32Bv ((evalSymExpr ρ ea).setWidth 32)).getLsbD i = _
      rw [bswap32Bv_getLsbD _ i hi]
      simp only [BitVec.toNat_setWidth, Nat.testBit_mod_two_pow, show (3 - i / 8) * 8 + i % 8 < 32 by omega, decide_true, Bool.true_and]
    · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
  · simp only [sop, wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp only [hi, decide_true, Bool.true_and]
      exact h64 _ i hi
    · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]
  · simp only [sop, wd, evalSymExpr, evalSymUn, A64.State.maskWidth, Ir.IntW.bits]
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 64
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]; simp only [hi, decide_true, Bool.true_and]
      exact h64 _ i hi
    · simp only [Nat.testBit_mod_two_pow, hi, decide_false, Bool.false_and]

private theorem valRep_cmp_key {T : Ir.Types} {t0 : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    (hv : ValRep T t0 v w) :
    match T.key t0 with
    | .int true .w64 | .int true .size => v.toInt = w.toInt
    | .int false .w64 | .int false .size | .ref _ _ | .ptr _ _ => v.toInt = (w.toNat : Int)
    | .int true _ => v.toInt = (w.setWidth 32).toInt
    | .int false _ | .bool | .char => v.toInt = ((w.setWidth 32).toNat : Int)
    | _ => False := by
  have hti := valRep_toInt_eq hv
  cases hk0 : T.key t0 <;> simp only [hk0] at hti ⊢
  all_goals try exact hti
  · rename_i s bw
    cases bw with
    | w64 | size => cases s <;> exact hti
    | w8 | w16 | w32 =>
      have hw := int_fit_toInt_w hk0 (by decide) hv
      cases s <;> simpa using hw
  · unfold ValRep at hv; rw [hk0] at hv
    cases v <;> try exact hv.elim
    rw [hv]; rename_i b; cases b <;> decide
  · unfold ValRep at hv; rw [hk0] at hv
    cases v <;> try exact hv.elim
    obtain ⟨h0, h32, rw_⟩ := hv
    rw [rw_]; simp only [Ir.Val.toInt, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    have h64 : _ = _ := Int.emod_eq_of_lt h0 (by omega : _ < ((2 ^ 64 : Nat) : Int))
    rw [h64]; omega

theorem total_cmp_sound {T : Ir.Types} {ρ : SymEnv} {ty t0 : Ir.Ty}
    {a b : Ir.Val} {ea eb : SymExpr}
    (hk : T.key ty = .bool)
    (ha : ValRep T t0 a (evalSymExpr ρ ea)) (hb : ValRep T t0 b (evalSymExpr ρ eb))
    (op : Ir.Total)
    (hop : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    let argTy := T.key t0
    let cmpWd := match argTy with
      | .int _ .w64 | .int _ .size | .ref _ _ | .ptr _ _ => A64.Width.x
      | _ => A64.Width.w
    let signed := match argTy with | .int true _ => true | _ => false
    let cop := match op with
      | .eq => SymCmp.eq
      | .ne => SymCmp.ne
      | .lt => if signed then SymCmp.slt else SymCmp.ult
      | .le => if signed then SymCmp.sle else SymCmp.ule
      | .gt => if signed then SymCmp.slt else SymCmp.ult
      | _ => if signed then SymCmp.sle else SymCmp.ule
    let c := match op with
      | .gt | .ge => SymCond.cmp cop cmpWd eb ea
      | _ => SymCond.cmp cop cmpWd ea eb
    ValRep T ty (op.run T ty t0 a b) (evalSymExpr ρ (.ite c (.const 1#64) (.const 0#64))) := by
  intro argTy cmpWd signed cop c
  unfold ValRep; rw [hk]
  have hsame := valRep_same_iff ha hb
  have hka := valRep_cmp_key ha
  have hkb := valRep_cmp_key hb
  have hbv_ite : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) →
      ((if decide P = true then (1#64 : BitVec 64) else 0#64) =
       if ((if Q then (1 : Int) else 0) != 0) = true then 1#64 else 0#64) := by
    intro P Q _ _ hiff; by_cases h : P
    · rw [if_pos (decide_eq_true h), if_pos (by simp [hiff.mp h])]
    · rw [if_neg (by simp [h]), if_neg (by simp [show ¬Q from fun q => h (hiff.mpr q)])]
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Ir.Total.run, cop, c, evalSymExpr, evalSymCond, evalSymCmp, hsame]
    cases hk0 : T.key t0 <;> simp only [argTy, cmpWd, hk0]
    · rename_i s bw; cases bw <;> rfl
    all_goals rfl
  · simp only [Ir.Total.run, cop, c, evalSymExpr, evalSymCond, evalSymCmp, hsame]
    cases hk0 : T.key t0 <;> simp only [argTy, cmpWd, hk0]
    · rename_i s bw; cases bw <;> simp [bne]
    all_goals simp [bne]
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.val, cop, c, evalSymExpr, evalSymCond, evalSymCmp]
    cases hk0 : T.key t0 <;> simp only [argTy, cmpWd, signed, hk0] at hka hkb ⊢
    all_goals try exact hka.elim
    · rename_i s bw; cases bw <;> cases s <;>
        (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
    all_goals (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.val, cop, c, evalSymExpr, evalSymCond, evalSymCmp]
    cases hk0 : T.key t0 <;> simp only [argTy, cmpWd, signed, hk0] at hka hkb ⊢
    all_goals try exact hka.elim
    · rename_i s bw; cases bw <;> cases s <;>
        (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
    all_goals (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.val, cop, c, evalSymExpr, evalSymCond, evalSymCmp]
    cases hk0 : T.key t0 <;> simp only [argTy, cmpWd, signed, hk0] at hka hkb ⊢
    all_goals try exact hka.elim
    · rename_i s bw; cases bw <;> cases s <;>
        (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
    all_goals (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
  · simp only [Ir.Total.run, hk, Ir.Total.int, Ir.Key.val, cop, c, evalSymExpr, evalSymCond, evalSymCmp]
    cases hk0 : T.key t0 <;> simp only [argTy, cmpWd, signed, hk0] at hka hkb ⊢
    all_goals try exact hka.elim
    · rename_i s bw; cases bw <;> cases s <;>
        (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))
    all_goals (rw [hka, hkb]; exact hbv_ite _ _ (by constructor <;> intro hh <;> omega))

end A64Leaf
