import A64Safe.UbSub
import A64Safe.UbSeal

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run
open Arm64 (FpPrec fpToIntTrunc)

def rdF (s : State) (p : FpPrec) (r : Reg) : BitVec 64 := Arm64.readFpScalar (toArch s) p r

theorem rd_same {s t : State} {r : Reg} (h : t.vregs ⟨r.toNat, r.isLt⟩ = s.vregs ⟨r.toNat, r.isLt⟩) (p : FpPrec) : rdF t p r = rdF s p r := by
  show BitVec.extractLsb' 0 64 (t.vregs ⟨r.toNat, r.isLt⟩) &&& p.widthMask = BitVec.extractLsb' 0 64 (s.vregs ⟨r.toNat, r.isLt⟩) &&& p.widthMask
  rw [h]

structure FA where
  vals : List (Reg × FpPrec × BitVec 64) := []
  rng : List (Reg × FpPrec × Int × Int) := []
  cmp : Option (Reg × FpPrec × Int) := none
  abs : List (Reg × FpPrec × Bool × Int × Int) := []
  nz : List Reg := []
  deriving DecidableEq, Repr, Inhabited

structure FitOk (a : FA) (s : State) : Prop where
  vals : ∀ r p v, (r, p, v) ∈ a.vals → rdF s p r = v
  rng : ∀ r p lo hi, (r, p, lo, hi) ∈ a.rng → nanF p (rdF s p r) = false ∧ lo ≤ ordF p (rdF s p r) ∧ ordF p (rdF s p r) ≤ hi
  cmp : ∀ r p k, a.cmp = some (r, p, k) → Cmp4 p (rdF s p r) k s.nzcv.n s.nzcv.z s.nzcv.c s.nzcv.v
  abs : ∀ r p z lo hi, (r, p, z, lo, hi) ∈ a.abs → Abs p (rdF s p r) z lo hi
  nz : ∀ r, r ∈ a.nz → (gpr s r.toNat).setWidth 32 ≠ 0#32

theorem gpr_same {s t : State} (h : t.gprs = s.gprs) (r : Nat) : gpr t r = gpr s r := by unfold gpr; rw [h]

theorem fit_none (s : State) : FitOk {} s := ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h), fun _ h => (by cases h)⟩

theorem fit_same {a : FA} {s t : State} (h : FitOk a s) (hv : t.vregs = s.vregs) (hg : t.gprs = s.gprs) (hf : t.nzcv = s.nzcv) : FitOk a t := by
  have e (p : FpPrec) (r : Reg) : rdF t p r = rdF s p r := rd_same (by rw [hv]) p
  exact ⟨fun r p v m => (e p r).trans (h.vals r p v m), fun r p lo hi m => by rw [e]; exact h.rng r p lo hi m, fun r p k m => by rw [e, hf]; exact h.cmp r p k m, fun r p z lo hi m => by rw [e]; exact h.abs r p z lo hi m, fun r m => by rw [gpr_same hg]; exact h.nz r m⟩

def FA.drop (a : FA) (d : Reg) : FA :=
  { vals := a.vals.filter fun q => q.1 != d, rng := a.rng.filter fun q => q.1 != d, cmp := match a.cmp with | some (r, p, k) => if r = d then none else some (r, p, k) | none => none, abs := a.abs.filter fun q => q.1 != d, nz := a.nz }

def FA.after (a : FA) (d : Arm64.Dst) : FA :=
  let a := if d.setsFlags then { a with cmp := none } else a
  let a := match d.gprOf with | some (r, _) => { a with nz := a.nz.filter (· != r) } | none => a
  match d.vecOf with
  | some r => a.drop r
  | none => a

theorem flags_off {a : FA} {s t : State} (h : FitOk a s) (hv : t.vregs = s.vregs) (hg : t.gprs = s.gprs) : FitOk { a with cmp := none } t := by
  have e (p : FpPrec) (r : Reg) : rdF t p r = rdF s p r := rd_same (by rw [hv]) p
  exact ⟨fun r p v m => (e p r).trans (h.vals r p v m), fun r p lo hi m => by rw [e]; exact h.rng r p lo hi m, fun r p k m => (by cases m), fun r p z lo hi m => by rw [e]; exact h.abs r p z lo hi m, fun r m => by rw [gpr_same hg]; exact h.nz r m⟩

theorem fit_nz {a : FA} {t : State} (l : List Reg) (h : FitOk { a with nz := [] } t) (hl : ∀ r, r ∈ l → (gpr t r.toNat).setWidth 32 ≠ 0#32) : FitOk { a with nz := l } t :=
  ⟨h.vals, h.rng, h.cmp, h.abs, hl⟩

theorem fit_after {a : FA} {s t : State} (h : FitOk a s) {d : Arm64.Dst} (ho : Only d s t) : FitOk (a.after d) t := by
  have hv {r : Reg} (hr : d.vecOf ≠ some r) (p : FpPrec) : rdF t p r = rdF s p r := rd_same (ho.vregs ⟨r.toNat, r.isLt⟩ (by simpa using hr)) p
  have hg {r : Reg} (hr : ∀ b, d.gprOf ≠ some (r, b)) : gpr t r.toNat = gpr s r.toNat := by
    unfold gpr
    split
    · next hl => exact ho.gprs ⟨r.toNat, hl⟩ (by simpa using hr)
    · rfl
  have hn : ∀ r, r ∈ (match d.gprOf with | some (r, _) => a.nz.filter (· != r) | none => a.nz) → (gpr t r.toNat).setWidth 32 ≠ 0#32 := by
    intro r m
    cases hq : d.gprOf with
    | none => rw [hq] at m; rw [hg (by rw [hq]; exact fun _ c => by cases c)]; exact h.nz r m
    | some q =>
      obtain ⟨q, b⟩ := q
      rw [hq] at m
      obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      rw [hg (by rw [hq]; intro b' c; cases c; simp at m2)]
      exact h.nz r m1
  cases hd : d.vecOf with
  | none =>
    have e (p : FpPrec) (r : Reg) : rdF t p r = rdF s p r := hv (by rw [hd]; exact fun c => by cases c) p
    unfold FA.after
    rw [hd]
    simp only []
    have hc : ∀ r p k, (if d.setsFlags then { a with cmp := none } else a).cmp = some (r, p, k) → Cmp4 p (rdF t p r) k t.nzcv.n t.nzcv.z t.nzcv.c t.nzcv.v := by
      intro r p k m
      split at m
      · cases m
      · next hf => rw [e, ho.nzcv (Bool.eq_false_iff.mpr hf)]; exact h.cmp r p k m
    cases hs : d.setsFlags <;> rw [hs] at hc <;> cases hq : d.gprOf <;> rw [hq] at hn <;>
      exact ⟨fun r p v m => (e p r).trans (h.vals r p v m), fun r p lo hi m => by rw [e]; exact h.rng r p lo hi m, hc, fun r p z lo hi m => by rw [e]; exact h.abs r p z lo hi m, hn⟩
  | some r =>
    have hf : d.setsFlags = false := by cases d <;> first | rfl | cases hd
    have hq : d.gprOf = none := by cases d <;> first | rfl | cases hd
    have hw {q : Reg} (hq : q ≠ r) (p : FpPrec) : rdF t p q = rdF s p q := hv (by rw [hd]; exact fun c => hq (Option.some.inj c).symm) p
    rw [hq] at hn
    unfold FA.after FA.drop
    simp only [hd, hf, hq, Bool.false_eq_true, ite_false]
    refine ⟨fun q p v m => ?_, fun q p lo hi m => ?_, fun q p k m => ?_, fun q p z lo hi m => ?_, hn⟩
    · obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      rw [hw (by simpa using m2)]
      exact h.vals q p v m1
    · obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      rw [hw (by simpa using m2)]
      exact h.rng q p lo hi m1
    · cases hc : a.cmp with
      | none => rw [hc] at m; cases m
      | some x =>
        obtain ⟨r', p', k'⟩ := x
        rw [hc] at m
        simp only [] at m
        split at m
        · cases m
        · next hq =>
          cases m
          rw [hw hq, ho.nzcv hf]
          exact h.cmp _ _ _ hc
    · obtain ⟨m1, m2⟩ := List.mem_filter.mp m
      rw [hw (by simpa using m2)]
      exact h.abs q p z lo hi m1

def numAt (A : St) (n : Reg) : Option (BitVec 64) :=
  let v := at_ A.x n.toNat
  if n.toNat < 31 ∧ v.root = .num ∧ v.lo = v.hi then some (BitVec.ofInt 64 v.lo) else none

theorem num_at {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {n : Reg} {v : BitVec 64} (hn : numAt A n = some v) : gpr s n.toNat = v := by
  unfold numAt at hn
  simp only [] at hn
  split at hn
  · next hc =>
    obtain ⟨h1, h2, h3⟩ := hc
    cases hn
    obtain ⟨o, a1, a2, _, a3⟩ := h.x n.toNat h1
    have e : o = (at_ A.x n.toNat).lo := by omega
    rw [h2, hR, e] at a3
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have := (gpr s n.toNat).isLt
    omega
  · cases hn

def valF (a : FA) (p : FpPrec) (r : Reg) : Option (BitVec 64) := (a.vals.find? fun q => q.1 == r && q.2.1 == p).map (·.2.2)

theorem val_f {a : FA} {s : State} (h : FitOk a s) {p : FpPrec} {r : Reg} {v : BitVec 64} (hv : valF a p r = some v) : rdF s p r = v := by
  unfold valF at hv
  obtain ⟨⟨r', p', v'⟩, h1, rfl⟩ := Option.map_eq_some_iff.mp hv
  have h2 := List.find?_some h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  exact h.vals _ _ _ (List.mem_of_find?_eq_some h1)

def constF (A : St) : Arm64.SimdFpInst → Option (Reg × FpPrec × BitVec 64)
  | .fmovGpr .dFromX d n => (numAt A n).map fun v => (d, .f64, v)
  | .fmovGpr .sFromW d n => (numAt A n).map fun v => (d, .f32, (v.setWidth 32).setWidth 64)
  | .fmovImm p d k => some (d, p, Arm64.fpExpandImm p k)
  | _ => none

theorem exec_fmov {s : State} {i : Arm64.SimdFpInst} {p : FpPrec} {d : Reg} {x : BitVec 64}
    (h : ∃ q, Arm64.execSimdFp i (toArch s) = .ok { { Arm64.writeFpScalar (toArch s) p d x with fpsr := q } with pc := (toArch s).pc + 4#64 }) {u : State} (hu : execFp s i = some u) : rdF u p d = x &&& p.widthMask := by
  obtain ⟨q, h⟩ := h
  rw [exec_of h] at hu
  cases hu
  show BitVec.extractLsb' 0 64 (if (⟨d.toNat, d.isLt⟩ : Fin 32) == ⟨d.toNat, d.isLt⟩ then BitVec.zeroExtend 128 (x &&& p.widthMask) else _) &&& p.widthMask = _
  rw [ite_eq_left (beq_self_eq_true _)]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : j < 128 := by omega
  simp [hj, h1]

theorem const_ok {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s u : State} (h : Good D R A s) {i : Arm64.SimdFpInst} {d : Reg} {p : FpPrec} {v : BitVec 64} (hc : constF A i = some (d, p, v))
    (hu : execFp s i = some u) : rdF u p d = v &&& p.widthMask := by
  unfold constF at hc
  split at hc
  · next d n =>
    obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp hc
    cases h2
    rw [← num_at hR h h1]
    exact exec_fmov ⟨(toArch s).fpsr, by simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none]; rfl⟩ hu
  · next d n =>
    obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.mp hc
    cases h2
    rw [← num_at hR h h1]
    exact exec_fmov ⟨(toArch s).fpsr, by simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none]; rfl⟩ hu
  · cases hc
    exact exec_fmov ⟨(toArch s).fpsr, by simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none]; rfl⟩ hu
  · cases hc

def outcome (cc : Cond) (b n z c v : Bool) : Bool := Nzcv.condHolds cc ⟨n, z, c, v⟩ == b

def lowest : Int := -9223372036854775808

def oldR (a : FA) (r : Reg) (p : FpPrec) : Int × Int :=
  match a.rng.find? fun q => q.1 == r && q.2.1 == p with
  | some (_, _, l, h) => (l, h)
  | none => (lowest, -lowest)

def learnF (a : FA) (cc : Cond) (b : Bool) : FA :=
  match a.cmp with
  | none => a
  | some (r, p, k) =>
    if outcome cc b false false true true && (a.rng.find? fun q => q.1 == r && q.2.1 == p).isNone then a
    else
      let L := outcome cc b true false false false
      let E := outcome cc b false true true false
      let G := outcome cc b false false true false
      let lo := if L then lowest else if E then k else k + 1
      let hi := if G then -lowest else if E then k else k - 1
      { a with rng := (r, p, max lo (oldR a r p).1, min hi (oldR a r p).2) :: a.rng }

theorem ord_range (p : FpPrec) (x : BitVec 64) : lowest ≤ ordF p x ∧ ordF p x ≤ -lowest := by
  have h := (parts p x).2.2
  have : halfF p ≤ 9223372036854775808 := by cases p <;> decide
  unfold ordF lowest
  split <;> omega

theorem learn_f {a : FA} {s t : State} (h : FitOk a s) (hv : t.vregs = s.vregs) (hg : t.gprs = s.gprs) (hf : t.nzcv = s.nzcv) {cc : Cond} {b : Bool} (hb : Nzcv.condHolds cc s.nzcv = b) : FitOk (learnF a cc b) t := by
  have h := fit_same h hv hg hf
  rw [← hf] at hb
  unfold learnF
  cases hc : a.cmp with
  | none => exact h
  | some q =>
    obtain ⟨r, p, k⟩ := q
    simp only []
    split
    · exact h
    · next hn =>
      have c := h.cmp _ _ _ hc
      have hb' : ∀ n z c v, t.nzcv.n = n → t.nzcv.z = z → t.nzcv.c = c → t.nzcv.v = v → outcome cc b n z c v = true := by
        intro n z c v h1 h2 h3 h4
        subst h1 h2 h3 h4
        unfold outcome
        rw [beq_iff_eq]
        exact hb
      have rg := ord_range p (rdF t p r)
      rcases c with ⟨c0, c1, c2, c3, c4⟩ | ⟨c0, c1, c2, c3, c4⟩
      · exfalso
        rw [hb' _ _ _ _ c1 c2 c3 c4, Bool.true_and] at hn
        cases hr : a.rng.find? fun q => q.1 == r && q.2.1 == p with
        | none => rw [hr] at hn; exact hn rfl
        | some q =>
          obtain ⟨r', p', l, h'⟩ := q
          have h2 := List.find?_some hr
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rw [(h.rng _ _ _ _ (List.mem_of_find?_eq_some hr)).1] at c0
          cases c0
      · have ho := hb' _ _ _ _ c1 c2 c3 c4
        have old : (oldR a r p).1 ≤ ordF p (rdF t p r) ∧ ordF p (rdF t p r) ≤ (oldR a r p).2 := by
          unfold oldR
          cases hr : a.rng.find? fun q => q.1 == r && q.2.1 == p with
          | none => exact rg
          | some q =>
            obtain ⟨r', p', l, h'⟩ := q
            have h2 := List.find?_some hr
            simp only [Bool.and_eq_true, beq_iff_eq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact (h.rng _ _ _ _ (List.mem_of_find?_eq_some hr)).2
        have new : (if outcome cc b true false false false then lowest else if outcome cc b false true true false then k else k + 1) ≤ ordF p (rdF t p r) ∧
            ordF p (rdF t p r) ≤ (if outcome cc b false false true false then -lowest else if outcome cc b false true true false then k else k - 1) := by
          rcases Int.lt_trichotomy (ordF p (rdF t p r)) k with l | l | l
          · rw [decide_eq_true l, decide_eq_false (by omega), decide_eq_false (by omega)] at ho
            rw [ho]
            simp only [ite_true]
            repeat' split
            all_goals omega
          · rw [decide_eq_false (by omega), decide_eq_true l, decide_eq_true (by omega)] at ho
            rw [ho]
            simp only [ite_true]
            repeat' split
            all_goals omega
          · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega)] at ho
            rw [ho]
            simp only [ite_true]
            repeat' split
            all_goals omega
        refine ⟨h.vals, fun r' p' lo hi m => ?_, fun r' p' k' m => h.cmp r' p' k' (hc.trans m), h.abs, h.nz⟩
        rcases List.mem_cons.mp m with m | m
        · cases m
          exact ⟨c0, by omega, by omega⟩
        · exact h.rng _ _ _ _ m

theorem fz_all (s : State) (p : FpPrec) : Arm64.fpcrFz (toArch s) p = false := by
  cases p with
  | f16 => show (0#32).getLsbD 19 = false; decide
  | f32 => show (0#32).getLsbD 24 = false; decide
  | f64 => show (0#32).getLsbD 24 = false; decide

abbrev Size := Bool × Int × Int

def Size.ok (p : FpPrec) (q : Size) : Bool := decide (p.minNormalExp ≤ q.2.1 ∧ q.2.2 ≤ p.maxNormalExp)

def absOf (a : FA) (p : FpPrec) (r : Reg) : Option Size :=
  match a.abs.find? fun q => q.1 == r && q.2.1 == p with
  | some q => some q.2.2
  | none => (valF a p r).bind fun k => if Size.ok p (sizeF p k) then some (sizeF p k) else none

theorem abs_of {a : FA} {s : State} (h : FitOk a s) {p : FpPrec} {r : Reg} {q : Size} (hq : absOf a p r = some q) : Abs p (rdF s p r) q.1 q.2.1 q.2.2 := by
  unfold absOf at hq
  split at hq
  · next x hx =>
    obtain ⟨r', p', z, lo, hi⟩ := x
    have h2 := List.find?_some hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    cases hq
    exact h.abs _ _ _ _ _ (List.mem_of_find?_eq_some hx)
  · obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.mp hq
    split at h2
    · next ho =>
      cases h2
      obtain ⟨o1, o2⟩ := of_decide_eq_true ho
      rw [val_f h h1]
      exact const_abs o1 o2
    · cases h2

def some0 (A : St) (n : Reg) (w : Bool) : Bool :=
  let v := at_ A.x n.toNat
  decide (n.toNat < 31 ∧ v.root = .num ∧ 1 ≤ v.lo ∧ v.hi < (if w then 18446744073709551616 else 4294967296))

theorem some_0 {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {n : Reg} {w : Bool} (hn : some0 A n w = true) :
    gpr s n.toNat ≠ 0#64 ∧ (w = false → (gpr s n.toNat).setWidth 32 ≠ 0#32) := by
  obtain ⟨h1, h2, h3, h4⟩ := of_decide_eq_true hn
  obtain ⟨o, a1, a2, _, a3⟩ := h.x n.toNat h1
  rw [h2, hR] at a3
  have hl := (gpr s n.toNat).isLt
  constructor
  · intro c
    rw [c] at a3
    have : (0#64).toNat = 0 := rfl
    split at h4 <;> omega
  · intro hw c
    subst hw
    have c := congrArg BitVec.toNat c
    rw [BitVec.toNat_setWidth] at c
    have : (0#32).toNat = 0 := rfl
    simp only [Bool.false_eq_true, ite_false] at h4
    omega

def arithF (A : St) (a : FA) : Arm64.SimdFpInst → Option (Reg × FpPrec × Size)
  | .scvtf w p d n => some (d, p, !(some0 A n w || (!w && a.nz.contains n)), 0, if w then 64 else 32)
  | .fmul p d n m => (absOf a p n).bind fun x => (absOf a p m).map fun y => (d, p, x.1 || y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + 2)
  | .fdiv p d n m => (absOf a p n).bind fun x => (absOf a p m).bind fun y => if y.1 then none else some (d, p, x.1, x.2.1 - y.2.2 - 1, x.2.2 - y.2.1 + 1)
  | _ => none

theorem arith_ok {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {a : FA} {s u : State} (h : Good D R A s) (ha : FitOk a s) {i : Arm64.SimdFpInst} {d : Reg} {p : FpPrec} {q : Size} (hc : arithF A a i = some (d, p, q))
    (ho : Size.ok p q = true) (hu : execFp s i = some u) : Abs p (rdF u p d) q.1 q.2.1 q.2.2 := by
  obtain ⟨o1, o2⟩ := of_decide_eq_true ho
  have cut : ∀ x : BitVec 64, Abs p x q.1 q.2.1 q.2.2 → Abs p (x &&& p.widthMask) q.1 q.2.1 q.2.2 := by
    intro x hx
    have : magF p (x &&& p.widthMask) = magF p x := by
      unfold magF halfF
      rw [BitVec.toNat_and]
      cases p
      · have := Nat.and_two_pow_sub_one_eq_mod x.toNat 16
        simp only [FpPrec.widthMask, FpPrec.widthBits] at *
        show (x.toNat &&& 65535) % _ = _
        have : x.toNat &&& 65535 = x.toNat % 2 ^ 16 := this
        omega
      · have := Nat.and_two_pow_sub_one_eq_mod x.toNat 32
        show (x.toNat &&& 4294967295) % 2 ^ (32 - 1) = _ % 2 ^ (32 - 1)
        have : x.toNat &&& 4294967295 = x.toNat % 2 ^ 32 := this
        omega
      · have := Nat.and_two_pow_sub_one_eq_mod x.toNat 64
        show (x.toNat &&& 18446744073709551615) % 2 ^ (64 - 1) = _ % 2 ^ (64 - 1)
        have : x.toNat &&& 18446744073709551615 = x.toNat % 2 ^ 64 := this
        omega
    exact ⟨hx.low, hx.high, by rw [this]; exact hx.mem⟩
  have hz := fz_all s p
  have run {e : BitVec 64 × Arm64.FpExceptions} (h1 : Arm64.execSimdFp i (toArch s) = .ok { { Arm64.writeFpScalar (toArch s) p d e.1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr e.2 } with pc := (toArch s).pc + 4#64 })
      (h2 : Abs p e.1 q.1 q.2.1 q.2.2) : Abs p (rdF u p d) q.1 q.2.1 q.2.2 := by
    rw [exec_fmov ⟨_, h1⟩ hu]
    exact cut _ h2
  unfold arithF at hc
  split at hc
  · next w p' d' n =>
    cases hc
    refine run (e := Arm64.fpFromSigned p (if w then (gpr s n.toNat).toInt else ((gpr s n.toNat).setWidth 32).toInt) 0#2 false) ?_ ?_
    · simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, rm_ok, hz, readX, readW]
    · cases w with
      | true =>
        have b1 := BitVec.le_toInt (gpr s n.toNat)
        have b2 := BitVec.toInt_lt (x := gpr s n.toNat)
        refine int_abs p (k := 64) (by simp only [ite_true]; omega) (fun h0 => ?_) o2
        cases hs : some0 A n true with
        | false => rfl
        | true => exact absurd (BitVec.eq_of_toInt_eq (by simpa using h0)) (some_0 hR h hs).1
      | false =>
        have b1 := BitVec.le_toInt ((gpr s n.toNat).setWidth 32)
        have b2 := BitVec.toInt_lt (x := (gpr s n.toNat).setWidth 32)
        refine int_abs p (k := 32) (by simp only [Bool.false_eq_true, ite_false]; omega) (fun h0 => ?_) o2
        have h0 : (gpr s n.toNat).setWidth 32 = 0#32 := BitVec.eq_of_toInt_eq (by simpa using h0)
        cases hs : some0 A n false with
        | true => exact absurd h0 ((some_0 hR h hs).2 rfl)
        | false =>
          cases ht : a.nz.contains n with
          | true => exact absurd h0 (ha.nz n (List.contains_iff_mem.mp ht))
          | false => rfl
  · next p' d' n m =>
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨y, h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4
    refine run (e := Arm64.fpMul p false (rdF s p n) (rdF s p m) 0#2 false) ?_ (mul_abs (abs_of ha h1) (abs_of ha h3) o1 o2)
    simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, dn_ok, rm_ok, hz]
    rfl
  · next p' d' n m =>
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨y, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
    split at h4
    · cases h4
    · next hy =>
      cases h4
      have k := abs_of ha h3
      rw [Bool.eq_false_iff.mpr hy] at k
      refine run (e := Arm64.fpDiv p false (rdF s p n) (rdF s p m) 0#2 false) ?_ (div_abs (abs_of ha h1) k o1 o2)
      simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, dn_ok, rm_ok, hz]
      rfl
  · cases hc

def zeroF (a : FA) (len i j : Nat) (wd : Width) (rt : Reg) (imm : BitVec 19) (zero : Bool) : FA :=
  match targetI len i (imm.signExtend 64 <<< 2) with
  | some g => if wd = .w ∧ g ≠ i + 1 ∧ j ≤ 4294967296 ∧ decide (j ≠ i + 1) ≠ zero then { a with nz := rt :: a.nz } else a
  | none => a

def stepF (A : St) (len i j : Nat) (w : BitVec 32) (a : FA) : FA :=
  match decode w with
  | some (.cbz wd rt imm) => zeroF a len i j wd rt imm true
  | some (.cbnz wd rt imm) => zeroF a len i j wd rt imm false
  | some (.bCond cc imm) =>
    match targetI len i (imm.signExtend 64 <<< 2) with
    | some g => if g = i + 1 ∨ 4294967296 < j then a else learnF a cc (decide (j ≠ i + 1))
    | none => a
  | some (.b _) => a
  | some _ => (match effU w with | some d => a.after d | none => {})
  | none =>
    match decodeDM w, decodeV w, decodeFp w with
    | none, none, some (.fcmp p n m z _) =>
      match (if z then some 0#64 else valF a p m) with
      | some k => if nanF p k then { a with cmp := none } else { a with cmp := some (n, p, ordF p k) }
      | none => { a with cmp := none }
    | none, none, some f =>
      let b := a.after (Arm64.simdDst f)
      let b := match arithF A a f with
        | some (d, p, q) => if Size.ok p q then { b with abs := (d, p, q) :: b.abs } else b
        | none => b
      match constF A f with
      | some (d, p, v) => { b with vals := (d, p, v &&& p.widthMask) :: b.vals }
      | none => b
    | none, some (.imm rd v), _ =>
      { a.after (.vec rd) with vals := (rd, .f64, v.extractLsb' 0 64 &&& FpPrec.f64.widthMask) :: (rd, .f32, v.extractLsb' 0 64 &&& FpPrec.f32.widthMask) :: (a.after (.vec rd)).vals }
    | _, _, _ => (match effU w with | some d => a.after d | none => {})

theorem fp_word {s u : State} {w : BitVec 32} {i : Arm64.SimdFpInst} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (h1 : decode w = none) (h2 : decodeDM w = none) (h3 : decodeV w = none)
    (h4 : decodeFp w = some i) (hn : next1 s = some u) : execFp s i = some u ∧ Only (Arm64.simdDst i) s u := by
  rw [next1_none ha hw h1 (by simp [h4])] at hn
  unfold execX at hn
  rw [h2, h3, h4] at hn
  have hn : execFp s i = some u := hn
  obtain ⟨t, e, o⟩ := fp_only (decodeFp_sve h4) s
  rw [hn] at e
  cases e
  exact ⟨hn, o⟩

theorem by_eff {a : FA} {s u : State} {w : BitVec 32} (h : FitOk a s) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) :
    FitOk (match effU w with | some d => a.after d | none => {}) u := by
  cases he : effU w with
  | none => exact fit_none u
  | some d =>
    obtain ⟨t, e, o⟩ := effU_ok he ha hw
    have : t = u := by
      simp only [runN, hn, Option.bind_some, Option.some.injEq] at e
      exact e.symm
    subst this
    exact fit_after h o

theorem cmp_flagsZ {s u : State} {p : FpPrec} {n m : Reg} {z sig : Bool} {k : BitVec 64} (hu : execFp s (.fcmp p n m z sig) = some u) (hk : (if z then 0#64 else rdF s p m) = k) (hn : nanF p k = false) :
    u.vregs = s.vregs ∧ Cmp4 p (rdF s p n) (ordF p k) u.nzcv.n u.nzcv.z u.nzcv.c u.nzcv.v := by
  have hz := fz_all s p
  have e : ∃ q, Arm64.execSimdFp (.fcmp p n m z sig) (toArch s) = .ok { { Arm64.setNzcv (toArch s) (Arm64.fpCompare p sig (rdF s p n) k false).1 with fpsr := q } with pc := (toArch s).pc + 4#64 } := by
    subst hk
    refine ⟨Arm64.mergeFpsr (toArch s).fpsr (Arm64.fpCompare p sig (rdF s p n) (if z then 0#64 else rdF s p m) false).2, ?_⟩
    simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, hz]
    rfl
  obtain ⟨q, e⟩ := e
  rw [exec_of e] at hu
  cases hu
  exact ⟨rfl, cmp_flags p sig _ k hn⟩

theorem pc_two {base : BitVec 64} {x y : Nat} (hx : x ≤ 4294967296) (hy : y ≤ 4294967296) (e : pcOf base x = pcOf base y) : x = y := by
  unfold pcOf at e
  have e1 := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1
  have := base.isLt
  omega

theorem target_lt {len i g : Nat} {d : BitVec 64} (h : targetI len i d = some g) : g < len := by
  unfold targetI at h
  dsimp only at h
  split at h
  · next hc => cases h; exact hc.2
  · cases h

theorem zero_ok {base : BitVec 64} {len i j : Nat} (hlen : len < 4294967296) (hi : i < len) {a : FA} {s u : State} (h : FitOk a s) (hp : s.pc = pcOf base i) (hq : u.pc = pcOf base j)
    {wd : Width} {rt : Reg} {imm : BitVec 19} {zero : Bool} (ht : u = if (s.readGpr rt wd == 0#64) = zero then s.setPc (s.pc + (imm.signExtend 64 <<< 2)) else advance s) : FitOk (zeroF a len i j wd rt imm zero) u := by
  have same : u.vregs = s.vregs ∧ u.gprs = s.gprs ∧ u.nzcv = s.nzcv := by rw [ht]; split <;> exact ⟨rfl, rfl, rfl⟩
  have b := fit_same h same.1 same.2.1 same.2.2
  unfold zeroF
  split
  · next g hg =>
    split
    · next hc =>
      obtain ⟨rfl, c1, c2, c3⟩ := hc
      have hl := target_lt hg
      have h2 := target_ok hg base
      have k : (s.readGpr rt .w == 0#64) = false := by
        split at ht
        · next hz =>
          have e : pcOf base j = pcOf base g := by rw [← hq, ht, ← h2, ← hp]; rfl
          have := pc_two c2 (by omega) e
          rw [decide_eq_true (by omega : j ≠ i + 1)] at c3
          rw [hz]
          cases zero <;> simp at c3 ⊢
        · next hz =>
          have e : pcOf base j = pcOf base (i + 1) := by rw [← hq, ht, ← pc_next, ← hp]; rfl
          have := pc_two c2 (by omega) e
          rw [decide_eq_false (by omega : ¬ j ≠ i + 1)] at c3
          cases zero
          · simp at c3
          · simpa using hz
      refine ⟨b.vals, b.rng, b.cmp, b.abs, fun r m => ?_⟩
      rcases List.mem_cons.mp m with m | m
      · subst m
        rw [gpr_same same.2.1]
        intro c
        have : s.readGpr r .w = 0#64 := by
          rw [readGpr_eq]
          show ((gpr s r.toNat).setWidth 32).setWidth 64 = 0#64
          rw [c]
          rfl
        rw [this] at k
        cases k
      · exact b.nz r m
    · exact b
  · exact b

theorem step_f {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {base : BitVec 64} {len i j : Nat} (hlen : len < 4294967296) (hi : i < len) {a : FA} {s u : State} {w : BitVec 32} (h : FitOk a s) (hA : Good D R A s)
    (hp : s.pc = pcOf base i) (hq : u.pc = pcOf base j) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) : FitOk (stepF A len i j w a) u := by
  unfold stepF
  split
  · next wd rt imm hd =>
    have ht := word_took ha hw hd hn (fun _ _ => mem_unmod) rfl
    refine zero_ok hlen hi h hp hq ?_
    unfold execInstr at ht
    cases hc : s.readGpr rt wd == 0#64 <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht
  · next wd rt imm hd =>
    have ht := word_took ha hw hd hn (fun _ _ => mem_unmod) rfl
    refine zero_ok hlen hi h hp hq ?_
    unfold execInstr at ht
    cases hc : s.readGpr rt wd == 0#64 <;> simp only [bne, hc, Bool.not_true, Bool.not_false, ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht
  · next cc imm hd =>
    have ht := word_took ha hw hd hn (fun _ _ => mem_unmod) rfl
    unfold execInstr at ht
    have same : u.vregs = s.vregs ∧ u.gprs = s.gprs ∧ u.nzcv = s.nzcv := by
      cases hc : Nzcv.condHolds cc s.nzcv <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht <;> (have ht : u = _ := ht) <;> rw [ht] <;> exact ⟨rfl, rfl, rfl⟩
    split
    · next g hg =>
      split
      · exact fit_same h same.1 same.2.1 same.2.2
      · next hj =>
        refine learn_f h same.1 same.2.1 same.2.2 ?_
        have h2 := target_ok hg base
        have inj : ∀ x y : Nat, x ≤ 4294967296 → y ≤ 4294967296 → pcOf base x = pcOf base y → x = y := by
          intro x y hx hy e
          unfold pcOf at e
          have e1 := congrArg BitVec.toNat e
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1
          have := base.isLt
          omega
        have hgl : g ≤ 4294967296 := by
          unfold targetI at hg
          dsimp only at hg
          split at hg
          · next hc => cases hg; omega
          · cases hg
        cases hc : Nzcv.condHolds cc s.nzcv with
        | true =>
          simp only [hc, ite_true] at ht
          have ht : u = s.setPc _ := ht
          have e : pcOf base j = pcOf base g := by
            rw [← hq, ht, ← h2, ← hp]
            rfl
          have := inj j g (by omega) hgl e
          symm
          exact decide_eq_true (by omega)
        | false =>
          simp only [hc, Bool.false_eq_true, ite_false] at ht
          have ht : u = advance s := ht
          have e : pcOf base j = pcOf base (i + 1) := by
            rw [← hq, ht, ← pc_next, ← hp]
            rfl
          have := inj j (i + 1) (by omega) (by omega) e
          symm
          exact decide_eq_false (by omega)
    · exact fit_same h same.1 same.2.1 same.2.2
  · next imm hd =>
    have ht := word_took ha hw hd hn (fun _ _ => mem_unmod) rfl
    have ht : u = s.setPc _ := ht
    exact fit_same h (by rw [ht]; rfl) (by rw [ht]; rfl) (by rw [ht]; rfl)
  · exact by_eff h ha hw hn
  · next hd =>
    split
    · next p n m z sig h2 h3 h4 =>
      obtain ⟨he, ho⟩ := fp_word ha hw hd h2 h3 h4 hn
      have hv : u.vregs = s.vregs := funext fun x => ho.vregs x (fun c => by cases c)
      have hg : u.gprs = s.gprs := funext fun x => ho.gprs x (fun _ c => by cases c)
      split
      · next k hk =>
        split
        · exact flags_off h hv hg
        · next hnan =>
          have hk' : (if z then 0#64 else rdF s p m) = k := by
            cases z
            · exact val_f h hk
            · cases hk; rfl
          obtain ⟨_, c⟩ := cmp_flagsZ he hk' (Bool.eq_false_iff.mpr hnan)
          have b := flags_off h hv hg
          refine ⟨b.vals, b.rng, fun r' p' k' m => ?_, b.abs, b.nz⟩
          cases m
          have e : rdF u p n = rdF s p n := rd_same (by rw [hv]) p
          rw [e]
          exact c
      · exact flags_off h hv hg
    · next f _ h2 h3 h4 =>
      obtain ⟨he, ho⟩ := fp_word ha hw hd h2 h3 h4 hn
      have b := fit_after h ho
      have b : FitOk (match arithF A a f with
        | some (d, p, q) => if Size.ok p q then { a.after (Arm64.simdDst f) with abs := (d, p, q) :: (a.after (Arm64.simdDst f)).abs } else a.after (Arm64.simdDst f)
        | none => a.after (Arm64.simdDst f)) u := by
        split
        · next d p q hq =>
          split
          · next hk =>
            refine ⟨b.vals, b.rng, b.cmp, fun r' p' z' l' h' m => ?_, b.nz⟩
            rcases List.mem_cons.mp m with m | m
            · cases m
              exact arith_ok hR hA h hq hk he
            · exact b.abs _ _ _ _ _ m
          · exact b
        · exact b
      simp only []
      split
      · next d p v hc =>
        refine ⟨fun r' p' v' m => ?_, b.rng, b.cmp, b.abs, b.nz⟩
        rcases List.mem_cons.mp m with m | m
        · cases m
          exact const_ok hR hA hc he
        · exact b.vals _ _ _ m
      · exact b
    · next rd v h2 h3 =>
      have he : effU w = some (.vec rd) := by
        unfold effU effOf
        rw [hd, h2, h3]
        rfl
      have b := by_eff h ha hw hn
      rw [he] at b
      have hu : u = advance { s with vregs := fun i => if i.val = rd.toNat then v else s.vregs i } := by
        rw [next1_none ha hw hd (by simp [h3])] at hn
        unfold execX at hn
        rw [h2, h3] at hn
        exact (Option.some.inj hn).symm
      have e (p : FpPrec) : rdF u p rd = v.extractLsb' 0 64 &&& p.widthMask := by
        rw [hu]
        show BitVec.extractLsb' 0 64 (if rd.toNat = rd.toNat then v else _) &&& _ = _
        rw [ite_eq_left rfl]
      refine ⟨fun r' p' v' m => ?_, b.rng, b.cmp, b.abs, b.nz⟩
      rcases List.mem_cons.mp m with m | m
      · cases m; exact e _
      · rcases List.mem_cons.mp m with m | m
        · cases m; exact e _
        · exact b.vals _ _ _ m
    · exact by_eff h ha hw hn

structure FB where
  f : FA := {}
  pr : Option (Reg × Reg × FpPrec) := none
  gt : List (Reg × Reg × FpPrec) := []
  df : List (Reg × Reg × Reg × FpPrec) := []
  sg : Option (Reg × FpPrec) := none
  deriving DecidableEq, Repr, Inhabited

def Cmp2 (p : FpPrec) (x y : BitVec 64) (f : Nzcv) : Prop :=
  ((nanF p x = true ∨ nanF p y = true) ∧ f = ⟨false, false, true, true⟩) ∨ (nanF p x = false ∧ nanF p y = false ∧ Cmp4 p x (ordF p y) f.n f.z f.c f.v)

def holdsA (c : Arm64.Cond) (f : Nzcv) : Bool := Arm64.Cond.conditionHolds c ⟨f.n, f.z, f.c, f.v⟩

def diffF (p : FpPrec) (x y : BitVec 64) : BitVec 64 := Arm64.fpMask p (Arm64.fpSub p false x y 0#2 false).1

structure PairOk (b : FB) (s : State) : Prop where
  f : FitOk b.f s
  pr : ∀ n m p, b.pr = some (n, m, p) → Cmp2 p (rdF s p n) (rdF s p m) s.nzcv
  gt : ∀ n m p, (n, m, p) ∈ b.gt → nanF p (rdF s p n) = false ∧ nanF p (rdF s p m) = false ∧ ordF p (rdF s p m) < ordF p (rdF s p n)
  df : ∀ d n m p, (d, n, m, p) ∈ b.df → rdF s p d = diffF p (rdF s p n) (rdF s p m)
  sg : ∀ d p, b.sg = some (d, p) → ∃ x y, rdF s p d = diffF p x y ∧ Cmp2 p x y s.nzcv

def onlyA (cc : Arm64.Cond) : Bool := !holdsA cc ⟨false, false, true, true⟩ && !holdsA cc ⟨true, false, false, false⟩ && !holdsA cc ⟨false, true, true, false⟩

def onlyG (cc : Cond) (b : Bool) : Bool := !outcome cc b false false true true && !outcome cc b true false false false && !outcome cc b false true true false

def pairF (len i j : Nat) (w : BitVec 32) (b : FB) : Option (Reg × Reg × FpPrec) × List (Reg × Reg × FpPrec) :=
  match decode w with
  | some (.bCond cc imm) =>
    match targetI len i (imm.signExtend 64 <<< 2), b.pr with
    | some g, some q => if g ≠ i + 1 ∧ j ≤ 4294967296 ∧ onlyG cc (decide (j ≠ i + 1)) = true then (none, q :: b.gt) else (none, b.gt)
    | _, _ => (none, b.gt)
  | d => (match d, decodeDM w, decodeV w, decodeFp w with
      | none, none, none, some (.fcmp p n m false _) => some (n, m, p)
      | _, _, _, _ => none, match effU w with
      | some d => b.gt.filter fun q => d.vecOf != some q.1 && d.vecOf != some q.2.1
      | none => [])

def subF (w : BitVec 32) (b : FB) : Option (Reg × FpPrec × Int × Int) :=
  match decode w, decodeDM w, decodeV w, decodeFp w with
  | none, none, none, some (.fsub p d n m) => if b.gt.contains (n, m, p) then some (d, p, 0, -lowest) else none
  | _, _, _, _ => none

def pickF (w : BitVec 32) (b : FB) : Option (Reg × FpPrec × Int × Int) :=
  match decode w, decodeDM w, decodeV w, decodeFp w with
  | none, none, none, some (.fcsel p d n m cc) => if b.sg = some (n, p) ∧ onlyA cc = true then (match valF b.f p m with
      | some k => if nanF p k then none else some (d, p, min 0 (ordF p k), -lowest)
      | none => none) else none
  | _, _, _, _ => none

def keptF (w : BitVec 32) (b : FB) : List (Reg × Reg × Reg × FpPrec) :=
  match effU w with
  | some d => b.df.filter fun q => d.vecOf != some q.1 && d.vecOf != some q.2.1 && d.vecOf != some q.2.2.1
  | none => []

def dfF (w : BitVec 32) (b : FB) : List (Reg × Reg × Reg × FpPrec) :=
  match decode w, decodeDM w, decodeV w, decodeFp w with
  | none, none, none, some (.fsub p d n m) => if d ≠ n ∧ d ≠ m then (d, n, m, p) :: keptF w b else keptF w b
  | _, _, _, _ => keptF w b

def sgF (w : BitVec 32) (b : FB) : Option (Reg × FpPrec) :=
  let old := match effU w, b.sg with
    | some d, some q => if d.setsFlags = false ∧ d.vecOf ≠ some q.1 then some q else none
    | _, _ => none
  match decode w, decodeDM w, decodeV w, decodeFp w with
  | none, none, none, some (.fcmp p n m false _) => (b.df.find? fun q => q.2.1 == n && q.2.2.1 == m && q.2.2.2 == p).map fun q => (q.1, p)
  | _, _, _, _ => old

def moreF (w : BitVec 32) (b : FB) : Option (Reg × FpPrec × Int × Int) :=
  match subF w b with
  | some x => some x
  | none => pickF w b

def stepB (A : St) (len i j : Nat) (w : BitVec 32) (b : FB) : FB :=
  let a := stepF A len i j w b.f
  let q := pairF len i j w b
  { f := match moreF w b with | some x => { a with rng := x :: a.rng } | none => a, pr := q.1, gt := q.2, df := dfF w b, sg := sgF w b }

theorem cmp_two {s u : State} {p : FpPrec} {n m : Reg} {sig : Bool} (hu : execFp s (.fcmp p n m false sig) = some u) : u.vregs = s.vregs ∧ Cmp2 p (rdF s p n) (rdF s p m) u.nzcv := by
  have hz := fz_all s p
  have e : Arm64.execSimdFp (.fcmp p n m false sig) (toArch s) = .ok { { Arm64.setNzcv (toArch s) (Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).1 with fpsr := Arm64.mergeFpsr (toArch s).fpsr (Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).2 } with pc := (toArch s).pc + 4#64 } := by
    simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, hz]
    rfl
  rw [exec_of e] at hu
  cases hu
  refine ⟨rfl, ?_⟩
  unfold Cmp2
  cases hm : nanF p (rdF s p m) with
  | true =>
    refine Or.inl ⟨Or.inr rfl, ?_⟩
    show (⟨(Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).1.n, _, _, _⟩ : Nzcv) = _
    have c := cls p (rdF s p m)
    have hm := of_decide_eq_true hm
    have q : Arm64.fpClassify p (rdF s p m) = .qnan ∨ Arm64.fpClassify p (rdF s p m) = .snan := by
      have hu : 2 ^ p.fracBits ≤ infF p := by cases p <;> decide
      generalize Arm64.fpSign p (rdF s p m) = z at c
      generalize Arm64.fpClassify p (rdF s p m) = k at c ⊢
      cases c <;> first | (exact Or.inl rfl) | (exact Or.inr rfl) | (exfalso; omega)
    have t : (Arm64.fpClassify p (rdF s p n) == .qnan || Arm64.fpClassify p (rdF s p n) == .snan || Arm64.fpClassify p (rdF s p m) == .qnan || Arm64.fpClassify p (rdF s p m) == .snan) = true := by
      rcases q with q | q <;> rw [q] <;> simp
    unfold Arm64.fpCompare Arm64.fpFlushInput
    simp only [Bool.false_and, Bool.false_eq_true, ite_false, t, ite_true]
    rfl
  | false =>
    have c := cmp_flags p sig (rdF s p n) (rdF s p m) hm
    cases hn : nanF p (rdF s p n) with
    | false => exact Or.inr ⟨rfl, rfl, c⟩
    | true =>
      refine Or.inl ⟨Or.inl rfl, ?_⟩
      rcases c with ⟨_, c1, c2, c3, c4⟩ | ⟨c0, _⟩
      · show (⟨(Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).1.n, (Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).1.z, (Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).1.c, (Arm64.fpCompare p sig (rdF s p n) (rdF s p m) false).1.v⟩ : Nzcv) = _
        rw [c1, c2, c3, c4]
      · rw [hn] at c0; cases c0

theorem only_g {cc : Cond} {b : Bool} (h : onlyG cc b = true) {p : FpPrec} {x y : BitVec 64} {f : Nzcv} (hc : Cmp2 p x y f) (hb : Nzcv.condHolds cc f = b) : nanF p x = false ∧ nanF p y = false ∧ ordF p y < ordF p x := by
  unfold onlyG at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hb' : ∀ n z c v, f = ⟨n, z, c, v⟩ → outcome cc b n z c v = true := by
    intro n z c v e
    unfold outcome
    rw [beq_iff_eq, ← e]
    exact hb
  rcases hc with ⟨_, c⟩ | ⟨c1, c2, c | ⟨_, k1, k2, k3, k4⟩⟩
  · rw [hb' _ _ _ _ c] at h1; cases h1
  · rw [c1] at c; cases c.1
  · refine ⟨c1, c2, ?_⟩
    have ho := hb' f.n f.z f.c f.v rfl
    rw [k1, k2, k3, k4] at ho
    rcases Int.lt_trichotomy (ordF p x) (ordF p y) with l | l | l
    · rw [decide_eq_true l, decide_eq_false (by omega), decide_eq_false (by omega)] at ho
      rw [ho] at h2; cases h2
    · rw [decide_eq_false (by omega), decide_eq_true l, decide_eq_true (by omega)] at ho
      rw [ho] at h3; cases h3
    · exact l

theorem diff_plus {p : FpPrec} {x y : BitVec 64} (g1 : nanF p x = false) (g2 : nanF p y = false) (g3 : ordF p y < ordF p x) : nanF p (diffF p x y) = false ∧ 0 ≤ ordF p (diffF p x y) := by
  have k := sub_plus g1 g2 g3
  obtain ⟨m1, m2⟩ := mask_ok p (Arm64.fpSub p false x y 0#2 false).1
  unfold diffF
  refine ⟨by unfold nanF; rw [m1]; exact k.1, ?_⟩
  have e : ordF p (Arm64.fpMask p (Arm64.fpSub p false x y 0#2 false).1) = ordF p (Arm64.fpSub p false x y 0#2 false).1 := by unfold ordF; rw [m1, m2]
  rw [e]
  exact k.2

theorem sub_run {s u : State} {p : FpPrec} {d n m : Reg} (he : execFp s (.fsub p d n m) = some u) : rdF u p d = diffF p (rdF s p n) (rdF s p m) := by
  have hz := fz_all s p
  refine exec_fmov ⟨Arm64.mergeFpsr (toArch s).fpsr (Arm64.fpSub p false (rdF s p n) (rdF s p m) 0#2 false).2, ?_⟩ he
  simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none, dn_ok, rm_ok, hz]
  rfl

theorem sel_run {s u : State} {p : FpPrec} {d n m : Reg} {cc : Arm64.Cond} (he : execFp s (.fcsel p d n m cc) = some u) : rdF u p d = if holdsA cc s.nzcv then rdF s p n else rdF s p m := by
  have e : rdF u p d = (if holdsA cc s.nzcv then rdF s p n else rdF s p m) &&& p.widthMask := by
    refine exec_fmov ⟨(toArch s).fpsr, ?_⟩ he
    simp only [Arm64.execSimdFp, Arm64.isSveInst, Bool.false_eq_true, ite_false, trap_none]
    rfl
  rw [e]
  split <;> (unfold rdF Arm64.readFpScalar; rw [BitVec.and_assoc, BitVec.and_self])

theorem only_a {cc : Arm64.Cond} (h : onlyA cc = true) {p : FpPrec} {x y : BitVec 64} {f : Nzcv} (hc : Cmp2 p x y f) (hb : holdsA cc f = true) : nanF p x = false ∧ nanF p y = false ∧ ordF p y < ordF p x := by
  unfold onlyA at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases hc with ⟨_, c⟩ | ⟨c1, c2, c | ⟨_, k1, k2, k3, k4⟩⟩
  · rw [c, h1] at hb; cases hb
  · rw [c1] at c; cases c.1
  · refine ⟨c1, c2, ?_⟩
    have e : f = ⟨f.n, f.z, f.c, f.v⟩ := rfl
    rw [e, k1, k2, k3, k4] at hb
    rcases Int.lt_trichotomy (ordF p x) (ordF p y) with l | l | l
    · rw [decide_eq_true l, decide_eq_false (by omega), decide_eq_false (by omega), h2] at hb
      cases hb
    · rw [decide_eq_false (by omega), decide_eq_true l, decide_eq_true (by omega), h3] at hb
      cases hb
    · exact l

theorem keep_reg {w : BitVec 32} {s u : State} {d : Arm64.Dst} (he : effU w = some d) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) :
    (∀ r p, d.vecOf ≠ some r → rdF u p r = rdF s p r) ∧ (d.setsFlags = false → u.nzcv = s.nzcv) := by
  obtain ⟨t, e, o⟩ := effU_ok he ha hw
  have : t = u := by
    simp only [runN, hn, Option.bind_some, Option.some.injEq] at e
    exact e.symm
  subst this
  exact ⟨fun r p hr => rd_same (o.vregs ⟨r.toNat, r.isLt⟩ (by simpa using hr)) p, o.nzcv⟩

theorem kept_ok {b : FB} {s u : State} {w : BitVec 32} (h : PairOk b s) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) (d n m : Reg) (p : FpPrec) (hm : (d, n, m, p) ∈ keptF w b) : rdF u p d = diffF p (rdF u p n) (rdF u p m) := by
  unfold keptF at hm
  split at hm
  · next e he =>
    obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
    simp only [Bool.and_eq_true, bne_iff_ne] at m2
    have k := (keep_reg he ha hw hn).1
    rw [k _ _ m2.1.1, k _ _ m2.1.2, k _ _ m2.2]
    exact h.df _ _ _ _ m1
  · cases hm

theorem df_ok {b : FB} {s u : State} {w : BitVec 32} (h : PairOk b s) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) : ∀ d n m p, (d, n, m, p) ∈ dfF w b → rdF u p d = diffF p (rdF u p n) (rdF u p m) := by
  intro d n m p hm
  unfold dfF at hm
  split at hm
  · next p' d' n' m' h1 h2 h3 h4 =>
    split at hm
    · next hne =>
      rcases List.mem_cons.mp hm with hm | hm
      · cases hm
        obtain ⟨he, ho⟩ := fp_word ha hw h1 h2 h3 h4 hn
        have k (r : Reg) (hr : d ≠ r) : rdF u p r = rdF s p r := rd_same (ho.vregs ⟨r.toNat, r.isLt⟩ (fun e => hr (by simpa using Option.some.inj e))) p
        rw [sub_run he, k _ hne.1, k _ hne.2]
      · exact kept_ok h ha hw hn _ _ _ _ hm
    · exact kept_ok h ha hw hn _ _ _ _ hm
  · exact kept_ok h ha hw hn _ _ _ _ hm

theorem sg_ok {b : FB} {s u : State} {w : BitVec 32} (h : PairOk b s) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) : ∀ d p, sgF w b = some (d, p) → ∃ x y, rdF u p d = diffF p x y ∧ Cmp2 p x y u.nzcv := by
  intro d p hs
  unfold sgF at hs
  simp only [] at hs
  split at hs
  · next p' n m sig h1 h2 h3 h4 =>
    obtain ⟨⟨d', n', m', q⟩, hf, he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    have m1 := List.mem_of_find?_eq_some hf
    have m2 := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at m2
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := m2
    obtain ⟨he, _⟩ := fp_word ha hw h1 h2 h3 h4 hn
    obtain ⟨v1, v2⟩ := cmp_two he
    exact ⟨_, _, (rd_same (by rw [v1]) _).trans (h.df _ _ _ _ m1), v2⟩
  · split at hs
    · next e q he hq =>
      split at hs
      · next hc =>
        cases hs
        obtain ⟨k1, k2⟩ := keep_reg he ha hw hn
        obtain ⟨x, y, e1, e2⟩ := h.sg _ _ hq
        exact ⟨x, y, (k1 _ _ hc.2).trans e1, by rw [k2 hc.1]; exact e2⟩
      · cases hs
    · cases hs

theorem more_ok {b : FB} {s u : State} {w : BitVec 32} (h : PairOk b s) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) {r : Reg} {p : FpPrec} {lo hi : Int} (hs : moreF w b = some (r, p, lo, hi)) :
    nanF p (rdF u p r) = false ∧ lo ≤ ordF p (rdF u p r) ∧ ordF p (rdF u p r) ≤ hi := by
  unfold moreF at hs
  split at hs
  · next x hx =>
    cases hs
    unfold subF at hx
    split at hx
    · next p' d n m h1 h2 h3 h4 =>
      split at hx
      · next hg =>
        cases hx
        obtain ⟨he, _⟩ := fp_word ha hw h1 h2 h3 h4 hn
        obtain ⟨g1, g2, g3⟩ := h.gt _ _ _ (List.contains_iff_mem.mp hg)
        rw [sub_run he]
        obtain ⟨k1, k2⟩ := diff_plus g1 g2 g3
        exact ⟨k1, k2, (ord_range p _).2⟩
      · cases hx
    · cases hx
  · unfold pickF at hs
    split at hs
    · next p' d n m cc h1 h2 h3 h4 =>
      split at hs
      · next hc =>
        split at hs
        · next k hk =>
          split at hs
          · cases hs
          · next hkn =>
            cases hs
            obtain ⟨he, _⟩ := fp_word ha hw h1 h2 h3 h4 hn
            rw [sel_run he]
            cases hh : holdsA cc s.nzcv with
            | true =>
              obtain ⟨x, y, e1, e2⟩ := h.sg _ _ hc.1
              obtain ⟨g1, g2, g3⟩ := only_a hc.2 e2 hh
              obtain ⟨k1, k2⟩ := diff_plus g1 g2 g3
              simp only [ite_true]
              rw [e1]
              exact ⟨k1, by omega, (ord_range p _).2⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              rw [val_f h.f hk]
              exact ⟨by simpa using hkn, by omega, (ord_range p _).2⟩
        · cases hs
      · cases hs
    · cases hs

theorem step_b {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {base : BitVec 64} {len i j : Nat} (hlen : len < 4294967296) (hi : i < len) {b : FB} {s u : State} {w : BitVec 32} (h : PairOk b s) (hA : Good D R A s)
    (hp : s.pc = pcOf base i) (hq : u.pc = pcOf base j) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) : PairOk (stepB A len i j w b) u := by
  have hf := step_f hR hlen hi h.f hA hp hq ha hw hn
  have hgt : ∀ q, q ∈ (pairF len i j w b).2 → nanF q.2.2 (rdF u q.2.2 q.1) = false ∧ nanF q.2.2 (rdF u q.2.2 q.2.1) = false ∧ ordF q.2.2 (rdF u q.2.2 q.2.1) < ordF q.2.2 (rdF u q.2.2 q.1) := by
    intro q hm
    unfold pairF at hm
    split at hm
    · next cc imm hd =>
      have ht := word_took ha hw hd hn (fun _ _ => mem_unmod) rfl
      unfold execInstr at ht
      have same : u.vregs = s.vregs := by
        cases hc : Nzcv.condHolds cc s.nzcv <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht <;> (have ht : u = _ := ht) <;> rw [ht] <;> rfl
      have e (p : FpPrec) (r : Reg) : rdF u p r = rdF s p r := rd_same (by rw [same]) p
      rw [e, e]
      split at hm
      · next g q' hg hpr =>
        split at hm
        · next hc =>
          obtain ⟨c1, c2, c3⟩ := hc
          rcases List.mem_cons.mp hm with hm | hm
          · subst hm
            refine only_g c3 (h.pr _ _ _ hpr) ?_
            have hl := target_lt hg
            have h2 := target_ok hg base
            cases hc : Nzcv.condHolds cc s.nzcv with
            | true =>
              simp only [hc, ite_true] at ht
              have ht : u = s.setPc _ := ht
              have e : pcOf base j = pcOf base g := by rw [← hq, ht, ← h2, ← hp]; rfl
              have := pc_two c2 (by omega) e
              exact (decide_eq_true (by omega)).symm
            | false =>
              simp only [hc, Bool.false_eq_true, ite_false] at ht
              have ht : u = advance s := ht
              have e : pcOf base j = pcOf base (i + 1) := by rw [← hq, ht, ← pc_next, ← hp]; rfl
              have := pc_two c2 (by omega) e
              exact (decide_eq_false (by omega)).symm
          · exact h.gt _ _ _ hm
        · exact h.gt _ _ _ hm
      · exact h.gt _ _ _ hm
    · simp only [] at hm
      split at hm
      · next d he =>
        obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
        obtain ⟨t, e, o⟩ := effU_ok he ha hw
        have : t = u := by
          simp only [runN, hn, Option.bind_some, Option.some.injEq] at e
          exact e.symm
        subst this
        rw [Bool.and_eq_true] at m2
        have k {r : Reg} (hr : d.vecOf ≠ some r) (p : FpPrec) : rdF t p r = rdF s p r := rd_same (o.vregs ⟨r.toNat, r.isLt⟩ (by simpa using hr)) p
        rw [k (by simpa using m2.1), k (by simpa using m2.2)]
        exact h.gt _ _ _ m1
      · cases hm
  refine ⟨?_, ?_, fun n m p hm => hgt (n, m, p) hm, df_ok h ha hw hn, sg_ok h ha hw hn⟩
  · unfold stepB
    simp only []
    cases hs : moreF w b with
    | none => exact hf
    | some x =>
      refine ⟨hf.vals, fun r p lo hi hm => ?_, hf.cmp, hf.abs, hf.nz⟩
      rcases List.mem_cons.mp hm with hm | hm
      · subst hm
        exact more_ok h ha hw hn hs
      · exact hf.rng _ _ _ _ hm
  · intro n m p hm
    have hm : (pairF len i j w b).1 = some (n, m, p) := hm
    unfold pairF at hm
    split at hm
    · split at hm
      · split at hm <;> cases hm
      · cases hm
    · simp only [] at hm
      split at hm
      · next p' n' m' sig h1 h2 h3 h4 =>
        cases hm
        obtain ⟨he, _⟩ := fp_word ha hw h1 h2 h3 h4 hn
        obtain ⟨v1, v2⟩ := cmp_two he
        have e (r : Reg) : rdF u p r = rdF s p r := rd_same (by rw [v1]) p
        rw [e, e]
        exact v2
      · cases hm

def insideF (a : FA) (p : FpPrec) (r : Reg) (n : Nat) (sg : Bool) : Bool :=
  (a.rng.any fun (r', p', lo, hi) => r' == r && p' == p && fitsF p n sg lo hi) || (match valF a p r with | some k => !nanF p k && fitsF p n sg (ordF p k) (ordF p k) | none => false) || match absOf a p r with | some q => fitsF p n sg (-(pw p q.2.2 : Int)) (pw p q.2.2) | none => false

def fitChk (c : Cfg) (i : Nat) (_ : St) (b : FB) : Bool :=
  let a := b.f
  match c.code[i]? with
  | none => false
  | some sl => !slotConv sl || (match sl with
    | .word w => (match decodeFp w with
      | some (.fcvtzs b p _ n) => insideF a p n (if b then 64 else 32) true
      | some (.fcvtzu b p _ n) => insideF a p n (if b then 64 else 32) false
      | _ => false)
    | _ => false)

def nextF (c : Cfg) (i : Nat) (A : St) (q : Nat × St) (a : FB) : FB :=
  match c.code[i]? with
  | some (.word w) => stepB A c.code.length i q.1 w a
  | _ => {}

def leF (a b : FA) : Bool :=
  b.vals.all (fun q => a.vals.contains q) && b.rng.all (fun (r, p, lo, hi) => (a.rng.any fun (r', p', lo', hi') => r' == r && p' == p && decide (lo ≤ lo') && decide (hi' ≤ hi)) || a.vals.any fun (r', p', v) => r' == r && p' == p && !nanF p v && decide (lo ≤ ordF p v) && decide (ordF p v ≤ hi)) && (b.cmp == none || b.cmp == a.cmp) && (b.abs.all fun q => a.abs.contains q) && b.nz.all fun q => a.nz.contains q

theorem le_f {a b : FA} {s : State} (h : leF a b = true) (ha : FitOk a s) : FitOk b s := by
  unfold leF at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun r p v m => ha.vals r p v (List.contains_iff_mem.mp (List.all_eq_true.mp h1 _ m)), fun r p lo hi m => ?_, fun r p k m => ?_, fun r p z lo hi m => ha.abs r p z lo hi (List.contains_iff_mem.mp (List.all_eq_true.mp h4 _ m)), fun r m => ha.nz r (List.contains_iff_mem.mp (List.all_eq_true.mp h5 _ m))⟩
  · have h2 := List.all_eq_true.mp h2 _ m
    simp only [] at h2
    rw [Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · obtain ⟨⟨r', p', lo', hi'⟩, m1, m2⟩ := List.any_eq_true.mp h2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at m2
      obtain ⟨⟨⟨rfl, rfl⟩, l1⟩, l2⟩ := m2
      obtain ⟨k0, k1, k2⟩ := ha.rng _ _ _ _ m1
      exact ⟨k0, by omega, by omega⟩
    · obtain ⟨⟨r', p', v⟩, m1, m2⟩ := List.any_eq_true.mp h2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at m2
      obtain ⟨⟨⟨⟨rfl, rfl⟩, k0⟩, k1⟩, k2⟩ := m2
      rw [ha.vals _ _ _ m1]
      exact ⟨k0, k1, k2⟩
  · rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h3
    rcases h3 with h3 | h3
    · rw [h3] at m; cases m
    · exact ha.cmp r p k (h3 ▸ m)

theorem ghost_id {c : Cfg} {W : World} {t g : State} (h : GoesG c W W.s0 (fun _ u _ => u) t g) : g = t := by
  cases h <;> rfl

def leB (a b : FB) : Bool := leF a.f b.f && (b.pr == none || b.pr == a.pr) && (b.gt.all fun q => a.gt.contains q) && (b.df.all fun q => a.df.contains q) && (b.sg == none || b.sg == a.sg)

theorem le_b {a b : FB} {s : State} (h : leB a b = true) (ha : PairOk a s) : PairOk b s := by
  unfold leB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h2 h5
  refine ⟨le_f h1 ha.f, fun n m p e => ?_, fun n m p e => ha.gt n m p (List.contains_iff_mem.mp (List.all_eq_true.mp h3 _ e)), fun d n m p e => ha.df d n m p (List.contains_iff_mem.mp (List.all_eq_true.mp h4 _ e)), fun d p e => ?_⟩
  · rcases h2 with h2 | h2
    · rw [h2] at e; cases e
    · exact ha.pr n m p (h2 ▸ e)
  · rcases h5 with h5 | h5
    · rw [h5] at e; cases e
    · exact ha.sg d p (h5 ▸ e)

theorem pair_none (s : State) : PairOk {} s := ⟨fit_none s, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

theorem fit_sim {c : Cfg} {W : World} (h : Starts c W) (hlen : c.code.length < 4294967296) (chk : Nat → St → FB → Bool) : Sim c W W.s0 (fun _ u _ => u) ({} : FB) (nextF c) leB chk PairOk where
  rel0 := pair_none _
  le _ _ _ h1 h2 := le_b h1 h2
  step := by
    intro t u i A l p a g hg hp hA hn hpl hq hm hB hc hr
    have e := ghost_id hg
    subst e
    have hg := ghost_goes hg
    have hl := next_len hn
    have hs := List.getElem?_eq_getElem hl
    unfold nextF
    rw [hs]
    cases hw : c.code[i]'hl with
    | word w =>
      simp only []
      have hat := h.placed _ _ hs
      rw [hw] at hat
      have hr4 : g.readU32 g.pc = some w := by rw [hp]; exact word_loaded hat (goes_img h hg)
      have ha : g.pc.toNat % 4 = 0 := by rw [hp]; exact pc_aligned h.align _
      obtain ⟨i', sl, e1, e2, _, e3⟩ := hm
      have hij := pcOf_inj (List.getElem?_eq_some_iff.mp e2).1 hl hlen (e1.symm.trans hp)
      subst hij
      rw [hs, hw] at e2
      cases e2
      rcases e3 with ⟨_, _, e3⟩ | ⟨e3, _⟩
      · exact step_b h.ok.num hlen hl hr hA hp hq ha hr4 e3
      · have : stepB A c.code.length i' p.1 w a = {} := by
          unfold isCall at e3
          simp only [] at e3
          unfold stepB stepF pairF moreF subF pickF dfF keptF sgF effU effOf
          cases hd : decode w with
          | none => rw [hd] at e3; cases e3
          | some j => rw [hd] at e3; cases j <;> first | rfl | cases e3
        rw [this]
        exact pair_none u
    | call k => exact pair_none u
    | tail k => exact pair_none u
    | page r k => exact pair_none u
    | adrAt r k => exact pair_none u
    | addLo r rn k => exact pair_none u
    | tls hi r rn k => exact pair_none u
    | tabLo r rn k mw rel ents => exact pair_none u
    | loadD rt rn k => exact pair_none u
    | loadQ rt rn k => exact pair_none u
    | memLo op rt rn k => exact pair_none u
    | litAt op rt k => exact pair_none u
    | gotLo rt rn g k => exact pair_none u

def misfit (s : State) : Bool :=
  match s.readU32 s.pc with
  | some w => convAny w && (match decodeFp w with
    | some (.fcvtzs b p _ n) => (fpToIntTrunc p (rdF s p n) (if b then 64 else 32) true false).2.ioc
    | some (.fcvtzu b p _ n) => (fpToIntTrunc p (rdF s p n) (if b then 64 else 32) false false).2.ioc
    | _ => true)
  | none => false

theorem inside_ok {a : FA} {s : State} (h : FitOk a s) {p : FpPrec} {r : Reg} {n : Nat} {sg : Bool} (hi : insideF a p r n sg = true) : (fpToIntTrunc p (rdF s p r) n sg false).2.ioc = false := by
  unfold insideF at hi
  rw [Bool.or_eq_true, Bool.or_eq_true] at hi
  rcases hi with (hi | hi) | hi
  · obtain ⟨⟨r', p', lo, hi⟩, m1, m2⟩ := List.any_eq_true.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at m2
    obtain ⟨⟨rfl, rfl⟩, m2⟩ := m2
    obtain ⟨k0, k1, k2⟩ := h.rng _ _ _ _ m1
    exact trunc_ok k0 k1 k2 m2
  · split at hi
    · next k hk =>
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hi
      rw [val_f h hk]
      exact trunc_ok hi.1 (Int.le_refl _) (Int.le_refl _) hi.2
    · cases hi
  · split at hi
    · next q hq =>
      have k := abs_of h hq
      exact trunc_ok k.nan k.ord.1 k.ord.2 hi
    · cases hi

theorem fit_here {c : Cfg} {W : World} (h : Starts c W) {g : State} (hg : Goes c W g) {i : Nat} {A : St} {a : FB} {l : List (Nat × St)} (h1 : g.pc = pcOf W.base i) (h3 : PairOk a g) (h4 : fitChk c i A a = true) (h5 : c.next i A = some l) :
    misfit g = false := by
  have hs := List.getElem?_eq_getElem (next_len h5)
  cases hq : isConv g with
  | false =>
    unfold isConv at hq
    unfold misfit
    split
    · next w hw => rw [hw] at hq; rw [show convAny w = false from hq]; rfl
    · rfl
  | true =>
    have k := slot_conv (h.placed _ _ hs) h1 (goes_img h hg) hq
    unfold fitChk at h4
    rw [hs] at h4
    simp only [k, Bool.not_true, Bool.false_or] at h4
    have hat := h.placed _ _ hs
    cases hw : c.code[i]'(next_len h5) with
    | word w =>
      rw [hw] at h4 hat
      have hr4 : g.readU32 g.pc = some w := by rw [h1]; exact word_loaded hat (goes_img h hg)
      unfold misfit
      rw [hr4]
      simp only [] at h4 ⊢
      split at h4
      · next hf => rw [inside_ok h3.f h4]; exact Bool.and_false _
      · next hf => rw [inside_ok h3.f h4]; exact Bool.and_false _
      · cases h4
    | call k => rw [hw] at h4; cases h4
    | tail k => rw [hw] at h4; cases h4
    | page r k => rw [hw] at h4; cases h4
    | adrAt r k => rw [hw] at h4; cases h4
    | addLo r rn k => rw [hw] at h4; cases h4
    | tls hi r rn k => rw [hw] at h4; cases h4
    | tabLo r rn k mw rel ents => rw [hw] at h4; cases h4
    | loadD rt rn k => rw [hw] at h4; cases h4
    | loadQ rt rn k => rw [hw] at h4; cases h4
    | memLo op rt rn k => rw [hw] at h4; cases h4
    | litAt op rt k => rw [hw] at h4; cases h4
    | gotLo rt rn g k => rw [hw] at h4; cases h4

theorem floats_at {c : Cfg} {chk : Nat → St → FB → Bool} {inv : List (Nat × St × FB)} {fuel : Nat} (hc : checkG c ({} : FB) inv chk (nextF c) leB fuel = true) {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) :
    ∃ i A a l, t.pc = pcOf W.base i ∧ PairOk a t ∧ chk i A a = true ∧ c.next i A = some l := by
  have hlen : c.code.length < 4294967296 := by
    unfold checkG at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1.1).1
  obtain ⟨g, hG⟩ := goes_ghost W.s0 (fun _ u _ => u) hg
  have e := ghost_id hG
  subst e
  obtain ⟨i, A, a, f, l, h1, h2, h3, h4, h5, _⟩ := track (fit_sim h hlen chk) hc h hG
  exact ⟨i, A, a, l, h1, h3, h4, h5⟩

theorem floats_fit {c : Cfg} {inv : List (Nat × St × FB)} {fuel : Nat} (hc : checkG c ({} : FB) inv (fitChk c) (nextF c) leB fuel = true) {W : World} (h : Starts c W) {t : State}
    (hg : Goes c W t) : misfit t = false := by
  obtain ⟨i, A, a, l, h1, h3, h4, h5⟩ := floats_at hc h hg
  exact fit_here h hg h1 h3 h4 h5

end A64Safe.Ub
