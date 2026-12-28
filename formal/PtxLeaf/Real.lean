import PtxLeaf.Whole
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)
open Ir.Soft (fmt)

def Calm (F : Ir.Fixed) (T : Ir.Types) (i : Ir.Inst) (as : List Ir.Val) : Prop :=
  ∀ t, i.ty = some t → T.param i.op t (i.tys.map (Cx.keyAt T)) = true →
    F.pure i.op (T.key t :: (i.tys.map (Cx.keyAt T)).map Ir.Key.plain) as =
      Ir.Soft.pure 0 T i.op (T.key t :: (i.tys.map (Cx.keyAt T)).map Ir.Key.plain) as ∧
    ∀ w, T.key t = .float w →
      (fmt w).isNan (Ir.nat ((Ir.Soft.pure 0 T i.op (T.key t :: (i.tys.map (Cx.keyAt T)).map Ir.Key.plain) as).at 0 w.bytes)) = false

theorem at_read {n : Nat} {bs : List UInt8} (h : bs.length = n) : (Ir.Soft.read bs.toArray).at 0 n = bs := by
  subst h
  refine List.ext_getElem (by simp [Ir.Raw.at]) fun i h1 h2 => ?_
  simp [Ir.Raw.at, Ir.Soft.read, h2]

theorem nat_bytes (n : Nat) : ∀ r, Ir.nat (Ir.bytes n r) = r % 256 ^ n := by
  induction n with
  | zero => intro r; simp [Ir.bytes, Ir.nat, Nat.mod_one]
  | succ n ih =>
    intro r
    show (UInt8.ofNat r).toNat + 256 * Ir.nat (Ir.bytes n (r / 256)) = _
    rw [ih, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, Nat.mod_mul]
    congr 1

theorem keep_bytes {w : Ir.FltW} {ty : Ptx.Ty} (h : Cx.realTy w = some ty) (r : Nat) :
    keep (8 * w.bytes) (BitVec.ofNat 64 r) = keep (8 * w.bytes) (BitVec.ofNat 64 (Ir.nat (Ir.bytes w.bytes r))) := by
  rw [nat_bytes]
  apply BitVec.eq_of_toNat_eq
  cases w <;> simp only [Cx.realTy, reduceCtorEq] at h <;>
    unfold keep <;> simp only [Ir.FltW.bytes, BitVec.toNat_setWidth, BitVec.toNat_ofNat] <;> omega

variable {F : Ir.Fixed} {B : Ir.Tables} {ρ : Rho} {c : Cx} {s0 s : Ptx.State} {m : Ir.Mem} {y : Sy} {e : Ptx.Env}

theorem act_lanes {i : Ir.Inst} {t : Ir.Ty} {as : List Ir.Val} {fill : Ir.Raw} {r : Ir.Raw} (hc : Calm F B.types i as) (ht : i.ty = some t)
    (hp : B.types.param i.op t (i.tys.map (Cx.keyAt B.types)) = true) (hm : i.op.mayTrap = false)
    (hr : Ir.Soft.pure 0 B.types i.op (B.types.key t :: (i.tys.map (Cx.keyAt B.types)).map Ir.Key.plain) as = r) :
    Ir.act F B m fill i.op i.ty i.tys as = .val (some (B.types.load t r)) m ∧
      ∀ w, B.types.key t = .float w → (fmt w).isNan (Ir.nat (r.at 0 w.bytes)) = false := by
  obtain ⟨h1, h2⟩ := hc t ht hp
  rw [hr] at h1 h2
  refine ⟨?_, h2⟩
  rw [ht]
  unfold Ir.act
  change (if B.types.param i.op t (i.tys.map (Cx.keyAt B.types)) = true then F.lanes B.types i.op t (i.tys.map (Cx.keyAt B.types)) as m else _) = _
  rw [ite_eq_left hp]
  unfold Ir.Fixed.lanes
  simp only [hm, Bool.false_eq_true, ite_false, h1]

theorem load_float {T : Ir.Types} {t : Ir.Ty} {w : Ir.FltW} (hk : T.key t = .float w) (R : Nat) :
    T.load t (Ir.Soft.read (Ir.bytes w.bytes R).toArray) = .bits (Ir.bytes w.bytes R) := by
  simp only [Ir.Types.load, Ir.Types.depth, Ir.Types.decode, hk, at_read (length_bytes _ _)]

theorem load_bool {T : Ir.Types} {t : Ir.Ty} (hk : T.key t = .bool) (b : Bool) :
    T.load t (Ir.Soft.read (Ir.bytes 1 (if b then 1 else 0)).toArray) = .bool b := by
  simp only [Ir.Types.load, Ir.Types.depth, Ir.Types.decode, hk]
  cases b <;> rfl

theorem isNan_eq (f : Ir.Soft.Fmt) (b : Nat) :
    f.isNan b = (decide (b / 2 ^ f.mant % 2 ^ f.ebits = f.full) && decide (b % 2 ^ f.mant ≠ 0)) := by
  unfold Ir.Soft.Fmt.isNan Ir.Soft.Fmt.read
  by_cases h1 : b / 2 ^ f.mant % 2 ^ f.ebits = f.full
  · by_cases h2 : b % 2 ^ f.mant = 0 <;> simp [h1, h2]
  · by_cases h2 : b / 2 ^ f.mant % 2 ^ f.ebits = 0
    · simp only [h2]
      rw [h2] at h1
      simp [h1]
    · simp [h1, h2]

theorem isNan_mod {w : Ir.FltW} {ty : Ptx.Ty} (h : Cx.realTy w = some ty) (r : Nat) :
    (fmt w).isNan (Ir.nat (Ir.bytes w.bytes r)) = (fmt w).isNan r := by
  rw [nat_bytes, isNan_eq, isNan_eq]
  cases w <;> simp only [Cx.realTy, reduceCtorEq] at h
  · have h1 : r % 256 ^ 4 / 2 ^ 23 % 2 ^ 8 = r / 2 ^ 23 % 2 ^ 8 := by omega
    have h2 : r % 256 ^ 4 % 2 ^ 23 = r % 2 ^ 23 := by omega
    simp only [fmt, Ir.Soft.Fmt.mant, Ir.FltW.bytes, Nat.reduceSub, h1, h2]
    congr 1 <;> exact decide_eq_decide.mpr Iff.rfl
  · have h1 : r % 256 ^ 8 / 2 ^ 52 % 2 ^ 11 = r / 2 ^ 52 % 2 ^ 11 := by omega
    have h2 : r % 256 ^ 8 % 2 ^ 52 = r % 2 ^ 52 := by omega
    simp only [fmt, Ir.Soft.Fmt.mant, Ir.FltW.bytes, Nat.reduceSub, h1, h2]
    congr 1 <;> exact decide_eq_decide.mpr Iff.rfl

theorem realArg_ok {w : Ir.FltW} {a : Ir.Opnd} {x : E} (hv : Seen c.K B ρ a.uses) (k : c.realArg w a = some x) :
    ∃ bs, Ir.opnd F B ρ.env a = .bits bs ∧ bs.length = w.bytes ∧ x.eval ρ = keep (8 * w.bytes) (BitVec.ofNat 64 (Ir.nat bs)) := by
  cases a with
  | val v =>
    simp only [Cx.realArg, Kit.keyOf, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.some.injEq] at k
    obtain ⟨⟨u, hu, hk'⟩, rfl⟩ := k
    obtain ⟨bs, b1, b2⟩ := has_float hk' (hv.typed v (by simp [Ir.Opnd.uses]) u hu)
    exact ⟨bs, b1, b2, by simp only [E.eval, b1]; rfl⟩
  | float w' b =>
    simp only [Cx.realArg, Option.ite_none_right_eq_some, Option.some.injEq] at k
    obtain ⟨rfl, rfl⟩ := k
    exact ⟨_, rfl, length_bytes _ _, rfl⟩
  | _ => cases k

theorem keep_real {w : Ir.FltW} {ty : Ptx.Ty} (h : Cx.realTy w = some ty) {bs : List UInt8} (hb : bs.length = w.bytes) :
    ty.bits = 8 * w.bytes ∧ ty.signed = false ∧ ty.float = true ∧ ty.fmt = fmt w ∧ (keep (8 * w.bytes) (BitVec.ofNat 64 (Ir.nat bs))).toNat = Ir.nat bs := by
  have := lt_256 _ _ hb
  cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> refine ⟨rfl, rfl, rfl, rfl, ?_⟩ <;>
    unfold keep <;> simp only [Ir.FltW.bytes, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at * <;> omega

def Cx.Direct.Gives (ρ : Rho) (w : Ir.Val) : Cx.Direct → Prop
  | .two op ty p q n => ∃ v, Ptx.evalBin op ty (p.eval ρ) (q.eval ρ) = some v ∧ keep n v = keep n (wordOf w)
  | .conv r dt st p n => ∃ v, Ptx.evalCvt r dt st (p.eval ρ) = some v ∧ keep n v = keep n (wordOf w)
  | .whole dt st p n => ∃ v b, Ptx.evalCvt (some .rzi) dt st (p.eval ρ) = some v ∧ Ptx.evalCmp .nan st (p.eval ρ) (p.eval ρ) = some b ∧
      (b = true → Ptx.nanInt dt st = 0 → keep n v = 0#64) ∧ keep n (wordOf w) = if b then 0#64 else keep n v
  | .one op ty p n => ∃ v, Ptx.evalUn op ty (p.eval ρ) = some v ∧ keep n v = keep n (wordOf w)
  | .three op ty p q r n => ∃ v, Ptx.evalTern op ty (p.eval ρ) (q.eval ρ) (r.eval ρ) = some v ∧ keep n v = keep n (wordOf w)
  | .test o ty p q => ∃ b, Ptx.evalCmp o ty (p.eval ρ) (q.eval ρ) = some b ∧ w = .bool b
  | .calc p n => keep n (wordOf w) = p.eval ρ

theorem meets_ok {z : Sy} (h : Holds ρ s z) {ty : Ptx.Ty} {u : Opnd} {p : E} (k : Cx.meets z ty u p = true) : s.opnd e ty u = some (p.eval ρ) := by
  unfold Cx.meets at k
  split at k
  · rename_i u' hu
    rw [beq_iff_eq] at k
    rw [Sy.opnd_ok h hu, ← norm_eq h.eqs u', k, norm_eq h.eqs]
  · cases k

theorem lose_ok {z : Sy} (h : Holds ρ s z) (d : Reg) (r : BitVec 64) : Holds ρ (s.setReg d r).advance (Cx.lose z d) := by
  refine ⟨congrArg (· + 1) h.pc, fun r2 e2 hr2 => ?_, h.eqs, h.slots⟩
  simp only [Cx.lose, List.mem_filter, bne_iff_ne, ne_eq] at hr2
  show (s.setReg _ _).reg r2 = _
  rw [Ptx.State.reg_setReg_other _ _ _ _ hr2.2]
  exact h.regs _ _ hr2.1

theorem mend_ok {x : Nat} {w : Ir.Val} {d : Reg} {r : BitVec 64} {st : Ptx.Ty} {p : E} {n : Nat} {b : Bool} {z v : Sy} (h : Rel c s0 ρ m s v)
    (hd : s.reg d = some (keep d.cls.bits r)) (hn : d.cls.bits = n) (hc : Ptx.evalCmp .nan st (p.eval ρ) (p.eval ρ) = some b)
    (hw : keep n (wordOf w) = if b then 0#64 else keep n r) (k : c.mend v x d st p n = some z) :
    ∃ u, Solo e s u ∧ Rel c s0 (ρ.put x w) m u z := by
  unfold Cx.mend at k
  split at k
  · rename_i ty q u1 u2 t d' d2 q' hb1 hb2
    split at k
    · rename_i hh
      obtain ⟨rfl, t1, m1, m2, rfl, rfl, rfl, hq, t2, hz, hs, ht, hp⟩ := hh
      cases k
      have s1 : Ptx.step e s = .next (s.setPred q' b).advance := by
        rw [step_at h.code h.holds.pc hb1 t1]
        simp only [Ptx.run]
        rw [withOpnd_ok (meets_ok h.holds m1), withOpnd_ok (meets_ok h.holds m2), hc]
      have h' : Rel c s0 ρ m (s.setPred q' b).advance (Cx.lose v q') := h.same (same_set _ _ _) (lose_ok h.holds q' _)
      have rq : (s.setPred q' b).advance.pred q' = some b := by
        show ((s.setReg q' _).reg q').map _ = _
        rw [Ptx.State.reg_setReg, hp]
        cases b <;> rfl
      have rd : (s.setPred q' b).advance.reg d2 = some (keep d2.cls.bits r) := by
        show (s.setReg q' _).reg d2 = _
        rw [Ptx.State.reg_setReg_other _ _ _ _ hq]; exact hd
      generalize (s.setPred q' b).advance = s' at *
      have ex : ∀ y, t.ext y = keep t.bits y := fun y => by rw [ext_eq, hs]; rfl
      have s2 : Ptx.step e s' = .next (s'.setReg d2 (if b then 0#64 else keep n r)).advance := by
        rw [step_at h'.code h'.holds.pc hb2 t2]
        simp only [Ptx.run, Ptx.withPred, rq]
        cases b with
        | true =>
          simp only [ite_true]
          rw [withOpnd_ok (v := 0#64) (by exact hz), ex]
          have : keep t.bits 0#64 = 0#64 := by unfold keep; simp
          rw [this]; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [withOpnd_ok (v := keep d2.cls.bits r) (by exact rd), ex, ht, hn, keep_self]; rfl
      refine ⟨_, (Solo.one s1).trans (.one s2), (h'.same (same_set _ _ _) (Holds.set h'.holds (x := .k (keep d2.cls.bits _)) rfl)).put (give_ok h'.holds ?_)⟩
      rw [hw, hn]
      cases b
      · exact keep_self _ _
      · show keep n 0#64 = 0#64
        unfold keep; simp
    · cases k
  · cases k

theorem runs_ok {x : Nat} {w : Ir.Val} {d : Cx.Direct} {z : Sy} (h : Rel c s0 ρ m s y) (g : d.Gives ρ w) (k : c.runs y x d = some z) :
    ∃ u, Solo e s u ∧ Rel c s0 (ρ.put x w) m u z := by
  unfold Cx.runs at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨v, hv, k⟩ := k
  obtain ⟨u, u1, u2⟩ := h.go (e := e) hv
  have land : ∀ {i : Instr} {d : Reg} {r : BitVec 64} {n : Nat}, c.fn.body[v.pc]? = some (.instr none i) → i.typed = true →
      Ptx.run e u i = .next (u.setReg d r).advance → keep d.cls.bits r = keep n (wordOf w) →
      ∃ u', Solo e s u' ∧ Rel c s0 (ρ.put x w) m u' (v.give d x n) := fun {i d r n} hb ht st hr =>
    ⟨_, u1.trans (.one ((step_at u2.code u2.holds.pc hb ht).trans st)),
      (u2.same (same_set _ _ _) (Holds.set u2.holds (x := .k (keep d.cls.bits r)) rfl)).put (give_ok u2.holds hr)⟩
  split at k
  · rename_i hb
    split at k
    · rename_i hd
      obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := hd
      cases k
      obtain ⟨r, g1, g2⟩ := g
      refine land (r := r) hb h1 ?_ (by rw [h2]; exact g2)
      simp only [Ptx.run]
      rw [withOpnd_ok (meets_ok u2.holds h3), withOpnd_ok (meets_ok u2.holds h4), g1]; rfl
    · cases k
  · rename_i hb
    split at k
    · rename_i hd
      obtain ⟨rfl, rfl, rfl, h1, h2, h3⟩ := hd
      cases k
      obtain ⟨r, g1, g2⟩ := g
      refine land (r := r) hb h1 ?_ (by rw [h2]; exact g2)
      simp only [Ptx.run]
      rw [withOpnd_ok (meets_ok u2.holds h3), g1]; rfl
    · cases k
  · rename_i dt' st' d a hb
    split at k
    · rename_i hd
      obtain ⟨rfl, rfl, h1, h2, h3⟩ := hd
      obtain ⟨r, b, g1, g2, g3, g4⟩ := g
      have st : Ptx.run e u (.cvt (some .rzi) dt' st' d a) = .next (u.setReg d r).advance := by
        simp only [Ptx.run]
        rw [withOpnd_ok (meets_ok u2.holds h3), g1]; rfl
      split at k
      · rename_i hz
        cases k
        refine land (r := r) hb h1 st ?_
        rw [h2, g4]
        cases b
        · rfl
        · exact g3 rfl hz
      · obtain ⟨u', w1, w2⟩ := mend_ok (e := e) (r := r) (b := b) (u2.same (same_set _ _ _) (lose_ok u2.holds _ r)) (by
          show (u.setReg _ _).reg _ = _
          exact Ptx.State.reg_setReg _ _ _) h2 g2 g4 k
        exact ⟨u', (u1.trans (.one ((step_at u2.code u2.holds.pc hb h1).trans st))).trans w1, w2⟩
    · cases k
  · rename_i hb
    split at k
    · rename_i hd
      obtain ⟨rfl, rfl, h1, h2, h3⟩ := hd
      cases k
      obtain ⟨r, g1, g2⟩ := g
      refine land (r := r) hb h1 ?_ (by rw [h2]; exact g2)
      simp only [Ptx.run]
      rw [withOpnd_ok (meets_ok u2.holds h3), g1]; rfl
    · cases k
  · rename_i hb
    split at k
    · rename_i hd
      obtain ⟨rfl, rfl, h1, h2, h3, h4, h5⟩ := hd
      cases k
      obtain ⟨r, g1, g2⟩ := g
      refine land (r := r) hb h1 ?_ (by rw [h2]; exact g2)
      simp only [Ptx.run]
      rw [withOpnd_ok (meets_ok u2.holds h3), withOpnd_ok (meets_ok u2.holds h4), withOpnd_ok (meets_ok u2.holds h5), g1]; rfl
    · cases k
  · rename_i hb
    split at k
    · rename_i hd
      obtain ⟨rfl, rfl, h1, h2, h3, h4⟩ := hd
      cases k
      obtain ⟨b, g1, rfl⟩ := g
      refine land (r := if b then 1#64 else 0#64) hb h1 ?_ (by rw [h2]; cases b <;> rfl)
      simp only [Ptx.run]
      rw [withOpnd_ok (meets_ok u2.holds h3), withOpnd_ok (meets_ok u2.holds h4), g1]; rfl
    · cases k
  · exact ⟨u, u1, u2.put (learn_ok u2.holds (by rw [norm_eq u2.holds.eqs]; exact g) k)⟩
  · cases k

theorem ext_float {w : Ir.FltW} {ty : Ptx.Ty} (h : Cx.realTy w = some ty) (v : BitVec 64) : ty.ext (keep (8 * w.bytes) v) = keep (8 * w.bytes) v := by
  have key : ty.signed = false ∧ ty.bits = 8 * w.bytes := by
    cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> exact ⟨rfl, rfl⟩
  rw [ext_eq, key.1, key.2]
  exact keep_self _ _

theorem flip_xor {w : Ir.FltW} {ty : Ptx.Ty} (h : Cx.realTy w = some ty) {a : List UInt8} (ha : a.length = w.bytes) :
    keep ty.bits (BitVec.ofNat 64 (Ir.nat (Ir.bytes w.bytes ((fmt w).flip (Ir.nat a))))) =
      BinOp.xor.run ty.bits (keep (8 * w.bytes) (BitVec.ofNat 64 (Ir.nat a))) (BitVec.ofNat 64 (2 ^ (ty.bits - 1))) := by
  obtain ⟨h1, -, -, -, h5⟩ := keep_real h ha
  have hl := lt_256 _ _ ha
  rw [h1, ← keep_bytes h]
  generalize Ir.nat a = A at *
  show _ = keep _ (_ ^^^ _)
  apply BitVec.eq_of_toNat_eq
  unfold keep at h5 ⊢
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_xor, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold Ir.Soft.Fmt.flip Ir.Soft.Fmt.neg? Ir.Soft.Fmt.sign
  have key : ∀ n, A < 2 ^ (n + 1) → A ^^^ 2 ^ n = if A.testBit n then A - 2 ^ n else A + 2 ^ n := fun n hn => by
    have e1 := Nat.div_add_mod (A ^^^ 2 ^ n) (2 ^ n)
    have e2 := Nat.div_add_mod A (2 ^ n)
    have hp := Nat.two_pow_pos n
    rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero, Nat.div_self hp] at e1
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hq : A / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hn; exact hn)
    have hq' : A / 2 ^ n = 0 ∨ A / 2 ^ n = 1 := by
      generalize A / 2 ^ n = q at hq
      omega
    rcases hq' with hq' | hq' <;> rw [hq'] at e1 e2 ⊢ <;>
      simp only [Nat.zero_xor, Nat.xor_self, Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.reduceMod, Nat.zero_mod, decide_true, ite_true] at e1 e2 ⊢
    · rw [← e1, e2, Nat.add_comm]; simp
    · rw [← e1]; omega
  cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · have := key 31 (by simp only [Ir.FltW.bytes] at hl; omega)
    simp only [fmt, Ir.Soft.Fmt.mant, Ir.FltW.bytes] at hl ⊢
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, ite_true] at this hl ⊢
    rw [this]
    by_cases hb : A.testBit 31 = true
    · have := Nat.ge_two_pow_of_testBit hb
      simp only [hb, ite_true]; omega
    · simp only [hb, ite_false, Bool.false_eq_true]; omega
  · have := key 63 (by simp only [Ir.FltW.bytes] at hl; omega)
    simp only [fmt, Ir.Soft.Fmt.mant, Ir.FltW.bytes] at hl ⊢
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, ite_true] at this hl ⊢
    rw [this]
    by_cases hb : A.testBit 63 = true
    · have := Nat.ge_two_pow_of_testBit hb
      simp only [hb, ite_true]; omega
    · simp only [hb, ite_false, Bool.false_eq_true]; omega

theorem intTy_ok {s : Bool} {iw : Ir.IntW} {ty : Ptx.Ty} (h : Cx.intTy s iw = some ty) {z : Int} (hz : (Ir.IT.mk s iw.bits).fits z = true) :
    ty.conv = true ∧ ty.float = false ∧ Ptx.intOf ty (ty.ext (W (regW iw.bits) z)) = z := by
  have hz' : (Ir.IT.mk s (regW iw.bits)).fits z = true := by
    rw [fits_iff] at hz ⊢
    cases s <;> cases iw <;> simp [regW, Ir.IntW.bits] at hz ⊢ <;> omega
  have key : ty.bits = regW iw.bits ∧ ty.signed = s ∧ ty.conv = true ∧ ty.float = false := by
    cases s <;> cases iw <;> simp only [Cx.intTy, Option.some.injEq] at h <;> subst h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨k3, k4, ?_⟩
  unfold Ptx.intOf
  rw [ext_eq, k1, k2]
  cases s with
  | true => exact Z_W regW_wide hz'
  | false => exact N_Wu regW_wide hz'

theorem wrap128 {s : Bool} {iw : Ir.IntW} {z : Int} (hz : (Ir.IT.mk s iw.bits).fits z = true) :
    (Ir.IT.mk true 128).wrap ((Ir.IT.mk true 128).rep z) = z := by
  rw [fits_iff] at hz
  unfold Ir.IT.wrap Ir.IT.rep
  cases s <;> cases iw <;> simp [Ir.IntW.bits] at hz ⊢ <;> split <;> omega

section Soft

variable {T : Ir.Types} {w u : Ir.FltW} {a b : List UInt8}

theorem soft_neg (ha : a.length = w.bytes) : Ir.Soft.pure 0 T (.arith .neg) [.float w, .float w] [.bits a] =
    Ir.Soft.read (Ir.bytes w.bytes ((fmt w).flip (Ir.nat a))).toArray := by
  have ta : a.take w.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.arith, Ir.Soft.pack, Ir.Soft.El.bytes, ta, Except.map, List.range_succ]

def realOf (w : Ir.FltW) (o : Ptx.Bin) (a b : Nat) : Nat :=
  match o with
  | .addRn => (fmt w).add a b
  | .subRn => (fmt w).sub a b
  | .mulRn => (fmt w).mul a b
  | .divRn => (fmt w).div a b
  | _ => 0

theorem soft_two {o : Ir.Arith} {op : Ptx.Bin} (ho : Cx.realBin o = some op) (ha : a.length = w.bytes) (hb : b.length = w.bytes) :
    Ir.Soft.pure 0 T (.arith o) [.float w, .float w, .float w] [.bits a, .bits b] =
      Ir.Soft.read (Ir.bytes w.bytes (realOf w op (Ir.nat a) (Ir.nat b))).toArray := by
  have ta : a.take w.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  have tb : b.take w.bytes = b := List.take_of_length_le (Nat.le_of_eq hb)
  cases o <;> simp only [Cx.realBin, reduceCtorEq, Option.some.injEq] at ho <;> subst ho <;>
    simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.arith, Ir.Soft.pack, Ir.Soft.El.bytes, realOf, ta, tb, Except.map, List.range_succ]

theorem soft_test {o : Ir.Total} {op : Ptx.Cmp} (ho : Cx.realCmp o = some op) (ha : a.length = w.bytes) (hb : b.length = w.bytes) :
    Ir.Soft.pure 0 T (.total o) [.bool, .float w, .float w] [.bits a, .bits b] =
      Ir.Soft.read (Ir.bytes 1 (if Ptx.cmpFloat op ((fmt w).order (Ir.nat a) (Ir.nat b)) then 1 else 0)).toArray := by
  have ta : a.take w.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  have tb : b.take w.bytes = b := List.take_of_length_le (Nat.le_of_eq hb)
  cases o <;> simp only [Cx.realCmp, reduceCtorEq, Option.some.injEq] at ho <;> subst ho <;>
    simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.total, Ir.Soft.pack, Ir.Soft.El.bytes, Ptx.cmpFloat, ta, tb, List.range_succ]

theorem soft_conv {k : Ir.Cast} (hk : k ≠ .try) (hw : u ≠ w) (ha : a.length = u.bytes) :
    Ir.Soft.pure 0 T (.cast k) [.float w, .float u] [.bits a] = Ir.Soft.read (Ir.bytes w.bytes ((fmt u).convert (fmt w) (Ir.nat a))).toArray := by
  have ta : a.take u.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  cases k <;> first | (exact absurd rfl hk) |
    simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.convert, Ir.Soft.pack, Ir.Soft.El.bytes, ta, hw, List.range_succ]

theorem soft_int {k : Ir.Cast} (hk : k ≠ .try) {z : Int} (hz : (Ir.IT.mk true 128).wrap ((Ir.IT.mk true 128).rep z) = z) :
    Ir.Soft.pure 0 T (.cast k) [.float w, .int true .w64] [.int z] = Ir.Soft.read (Ir.bytes w.bytes (Ptx.Float.ofInt (fmt w) z)).toArray := by
  cases k <;> first | (exact absurd rfl hk) |
    simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.convert, Ir.Soft.pack, Ir.Soft.El.bytes, Ir.Val.toInt, hz, Ptx.Float.ofInt]

theorem soft_whole {a : List UInt8} {s : Bool} {iw : Ir.IntW} (ha : a.length = u.bytes) :
    Ir.Soft.pure 0 T (.cast .sat) [.int s iw, .float u] [.bits a] =
      Ir.Soft.read (Ir.bytes (iw.bits / 8) ((Ir.IT.mk s iw.bits).rep (satZ (fmt u) (Ir.IT.mk s iw.bits) (Ir.nat a)))).toArray := by
  have ta : a.take u.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, convert_sat, Ir.Soft.pack, Ir.Soft.El.bytes, ta, List.range_succ, Ir.Key.it]

def realUn (w : Ir.FltW) (o : Ir.FltOp) (a : Nat) : Nat :=
  match o with
  | .sqrt => (fmt w).sqrt a
  | .floor | .ceil | .round | .trunc => (fmt w).whole o a
  | _ => a % (fmt w).sign true

theorem soft_un {o : Ir.FltOp} (ho : o = .sqrt ∨ o = .floor ∨ o = .ceil ∨ o = .round ∨ o = .trunc ∨ o = .abs) (ha : a.length = w.bytes) :
    Ir.Soft.pure 0 T (.flt o) [.float w, .float w] [.bits a] = Ir.Soft.read (Ir.bytes w.bytes (realUn w o (Ir.nat a))).toArray := by
  have ta : a.take w.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.pack, Ir.Soft.El.bytes, realUn, ta, List.range_succ]

theorem soft_fma {d : List UInt8} (ha : a.length = w.bytes) (hb : b.length = w.bytes) (hd : d.length = w.bytes) :
    Ir.Soft.pure 0 T (.flt .fma) [.float w, .float w, .float w, .float w] [.bits a, .bits b, .bits d] =
      Ir.Soft.read (Ir.bytes w.bytes ((fmt w).fma (Ir.nat a) (Ir.nat b) (Ir.nat d))).toArray := by
  have ta : a.take w.bytes = a := List.take_of_length_le (Nat.le_of_eq ha)
  have tb : b.take w.bytes = b := List.take_of_length_le (Nat.le_of_eq hb)
  have td : d.take w.bytes = d := List.take_of_length_le (Nat.le_of_eq hd)
  simp [Ir.Soft.pure, Ir.Soft.eval, Ir.Soft.scalar, Ir.Soft.shape, Ir.Soft.el, Ir.Soft.lanes, Ir.Soft.pack, Ir.Soft.El.bytes, ta, tb, td, List.range_succ]

end Soft

theorem abs_and {w : Ir.FltW} {ty : Ptx.Ty} (h : Cx.realTy w = some ty) {a : List UInt8} (ha : a.length = w.bytes) :
    keep ty.bits (BitVec.ofNat 64 (Ir.nat (Ir.bytes w.bytes (Ir.nat a % (fmt w).sign true)))) =
      BinOp.and.run ty.bits (keep (8 * w.bytes) (BitVec.ofNat 64 (Ir.nat a))) (BitVec.ofNat 64 (2 ^ (ty.bits - 1) - 1)) := by
  obtain ⟨h1, -, -, -, h5⟩ := keep_real h ha
  have hl := lt_256 _ _ ha
  rw [h1, ← keep_bytes h]
  generalize Ir.nat a = A at *
  show _ = keep _ (_ &&& _)
  apply BitVec.eq_of_toNat_eq
  unfold keep at h5 ⊢
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, h5, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · have := Nat.and_two_pow_sub_one_eq_mod A 31
    simp only [fmt, Ir.Soft.Fmt.sign, Ir.Soft.Fmt.mant, Ir.FltW.bytes, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, ite_true] at this hl ⊢
    rw [this]; omega
  · have := Nat.and_two_pow_sub_one_eq_mod A 63
    simp only [fmt, Ir.Soft.Fmt.sign, Ir.Soft.Fmt.mant, Ir.FltW.bytes, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, ite_true] at this hl ⊢
    rw [this]; omega

theorem nan_order (f : Ir.Soft.Fmt) (a : Nat) : Ptx.cmpFloat .nan (f.order a a) = f.isNan a := by
  unfold Ptx.cmpFloat Ir.Soft.Fmt.order Ir.Soft.Fmt.isNan
  cases f.read a <;> rfl

theorem load_whole {T : Ir.Types} {t : Ir.Ty} {s : Bool} {iw : Ir.IntW} (hk : T.key t = .int s iw) (h8 : iw ≠ .w8) (Z : Int) :
    ∃ w, T.load t (Ir.Soft.read (Ir.bytes (iw.bits / 8) ((Ir.IT.mk s iw.bits).rep Z)).toArray) = w ∧
      keep iw.bits (wordOf w) = W iw.bits Z := by
  refine ⟨_, rfl, ?_⟩
  have hw : Wide iw.bits := by cases iw <;> first | (exact absurd rfl h8) | exact ⟨by decide⟩
  have hr : (Ir.Soft.read (Ir.bytes (iw.bits / 8) ((Ir.IT.mk s iw.bits).rep Z)).toArray).nat 0 (iw.bits / 8) = (Ir.IT.mk s iw.bits).rep Z % 256 ^ (iw.bits / 8) := by
    show Ir.nat (Ir.Raw.at _ 0 _) = _
    rw [at_read (length_bytes _ _), nat_bytes]
  simp only [Ir.Types.load, Ir.Types.depth, Ir.Types.decode, hk, hr]
  show W iw.bits ((Ir.IT.mk s iw.bits).wrap _) = _
  rw [wrap_W hw]
  apply W_congr hw
  unfold Ir.IT.rep
  cases iw <;> first | (exact absurd rfl h8) | (simp only [Ir.IntW.bits]; omega)

theorem direct_ok {i : Ir.Inst} {t : Ir.Ty} {d : Cx.Direct} {fill : Ir.Raw} (hs : Seen c.K B ρ (i.args.flatMap Ir.Opnd.uses)) (ht : i.ty = some t)
    (hc : Calm F B.types i (i.args.map (Ir.opnd F B ρ.env))) (k : c.direct t i.op i.args (i.tys.map (Cx.keyAt c.K.T)) = some d) :
    ∃ w, Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env)) = .val (some w) m ∧ d.Gives ρ w := by
  have hT := hs.tab
  obtain ⟨res, op, ty, args, tys, site⟩ := i
  simp only at hs ht hc k ⊢
  subst ht
  rw [hT] at k
  unfold Cx.direct at k
  split at k
  · rename_i a u w hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨ty, hty, p, hp, k⟩ := k
    split at k
    · rename_i hu
      subst hu; cases k
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simpa using hx)) hp
      simp only [List.map, a1] at hc ⊢
      obtain ⟨r1, -⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes u.bytes ((fmt u).flip (Ir.nat a'))).toArray) hc rfl (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar, hk, Ir.Key.opaque]) rfl
        (by rw [hks, hk]; exact soft_neg a2)
      refine ⟨_, r1.trans (by rw [load_float hk]), ?_⟩
      show keep _ _ = BinOp.xor.run _ (p.eval ρ) _
      rw [a3]
      exact flip_xor hty a2
    · cases k
  · rename_i o a b u v w hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨ty, hty, op, hop, p, hp, q, hq, k⟩ := k
    split at k
    · rename_i hu
      obtain ⟨rfl, rfl⟩ := hu; cases k
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inl hx)) hp
      obtain ⟨b', b1, b2, b3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inr hx)) hq
      simp only [List.map, a1, b1] at hc ⊢
      obtain ⟨r1, r2⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes v.bytes (realOf v op (Ir.nat a') (Ir.nat b'))).toArray) hc rfl (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar, hk, Ir.Key.opaque]) rfl
        (by rw [hks, hk]; exact soft_two hop a2 b2)
      have r3 := r2 _ hk
      rw [at_read (length_bytes _ _), isNan_mod hty] at r3
      obtain ⟨h1, -, h3, h4, h5⟩ := keep_real hty a2
      obtain ⟨-, -, -, -, h6⟩ := keep_real hty b2
      refine ⟨_, r1.trans (by rw [load_float hk]), BitVec.ofNat 64 (realOf _ op (Ir.nat a') (Ir.nat b')), ?_, by rw [h1]; exact keep_bytes hty _⟩
      rw [a3, b3]
      cases o <;> simp only [Cx.realBin, reduceCtorEq, Option.some.injEq] at hop <;> subst hop <;>
        simp only [Ptx.evalBin, ext_float hty, h3, ite_true, h4, h5, h6, Ptx.Float.real, realOf] at r3 ⊢ <;> rw [r3] <;> rfl
    · cases k
  · rename_i o a u w hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨ty, hty, p, hp, k⟩ := k
    split at k
    · rename_i hu
      subst hu
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simpa using hx)) hp
      have ho : o = .sqrt ∨ o = .floor ∨ o = .ceil ∨ o = .round ∨ o = .trunc ∨ o = .abs := by
        cases o <;> simp only [Cx.realFn, reduceCtorEq] at k <;> simp
      simp only [List.map, a1] at hc ⊢
      obtain ⟨r1, r2⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes u.bytes (realUn u o (Ir.nat a'))).toArray) hc rfl
        (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise]) (by rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
        (by rw [hks, hk]; exact soft_un ho a2)
      have r3 := r2 _ hk
      rw [at_read (length_bytes _ _), isNan_mod hty] at r3
      obtain ⟨h1, -, h3, h4, h5⟩ := keep_real hty a2
      have hv : ty.conv = false := by revert h3; cases ty <;> decide
      refine ⟨_, r1.trans (by rw [load_float hk]), ?_⟩
      have fin : keep ty.bits (BitVec.ofNat 64 (realUn u o (Ir.nat a'))) = keep ty.bits (wordOf (.bits (Ir.bytes u.bytes (realUn u o (Ir.nat a'))))) := by
        rw [h1]; exact keep_bytes hty _
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> cases k
      · refine ⟨_, ?_, fin⟩
        rw [a3]
        simp only [Ptx.evalUn, ext_float hty, h3, ite_true, h4, h5, Ptx.Float.real]
        simp only [realUn] at r3 ⊢
        rw [r3]; rfl
      all_goals first
        | (refine ⟨_, ?_, fin⟩
           rw [a3]
           unfold Ptx.evalCvt
           dsimp only
           rw [ext_float hty, h5, h4, h3, hv]
           simp only [realUn] at r3 ⊢
           simp only [Bool.false_and, Bool.and_false, Bool.and_self, Bool.false_eq_true, ite_false, ite_true, Option.bind_some, Ptx.Rnd.whole, Ptx.Float.real]
           rw [r3]; rfl)
        | (show keep _ _ = BinOp.and.run _ (p.eval ρ) _
           rw [a3]
           exact abs_and hty a2)
    · cases k
  · rename_i a b d u v x w hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨ty, hty, p, hp, q, hq, r, hr, k⟩ := k
    split at k
    · rename_i hu
      obtain ⟨rfl, rfl, rfl⟩ := hu; cases k
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inl hx)) hp
      obtain ⟨b', b1, b2, b3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inr (.inl hx))) hq
      obtain ⟨d', d1, d2, d3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inr (.inr hx))) hr
      simp only [List.map, a1, b1, d1] at hc ⊢
      obtain ⟨r1, r2⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes x.bytes ((fmt x).fma (Ir.nat a') (Ir.nat b') (Ir.nat d'))).toArray) hc rfl
        (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise]) rfl
        (by rw [hks, hk]; exact soft_fma a2 b2 d2)
      have r3 := r2 _ hk
      rw [at_read (length_bytes _ _), isNan_mod hty] at r3
      obtain ⟨h1, -, h3, h4, h5⟩ := keep_real hty a2
      obtain ⟨-, -, -, -, h6⟩ := keep_real hty b2
      obtain ⟨-, -, -, -, h7⟩ := keep_real hty d2
      refine ⟨_, r1.trans (by rw [load_float hk]), BitVec.ofNat 64 ((fmt x).fma (Ir.nat a') (Ir.nat b') (Ir.nat d')), ?_, by rw [h1]; exact keep_bytes hty _⟩
      rw [a3, b3, d3]
      simp only [Ptx.evalTern, ext_float hty, h3, ite_true, h4, h5, h6, h7, Ptx.Float.real]
      rw [r3]; rfl
    · cases k
  · rename_i o a b w v hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨ty, hty, op, hop, p, hp, q, hq, k⟩ := k
    split at k
    · rename_i hu
      subst hu; cases k
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inl hx)) hp
      obtain ⟨b', b1, b2, b3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simp; exact .inr hx)) hq
      simp only [List.map, a1, b1] at hc ⊢
      obtain ⟨r1, -⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes 1 (if Ptx.cmpFloat op ((fmt v).order (Ir.nat a') (Ir.nat b')) then 1 else 0)).toArray) hc rfl (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar, hk, Ir.Key.opaque]) rfl
        (by rw [hks, hk]; exact soft_test hop a2 b2)
      obtain ⟨h1, -, h3, h4, h5⟩ := keep_real hty a2
      obtain ⟨-, -, -, -, h6⟩ := keep_real hty b2
      refine ⟨_, r1.trans (by rw [load_bool hk]), _, ?_, rfl⟩
      rw [a3, b3]
      unfold Ptx.evalCmp
      have hi : ty.int = false := by revert h3; cases ty <;> decide
      simp only [ext_float hty, h3, hi, ite_true, h4, h5, h6, Bool.false_eq_true, ite_false]
    · cases k
  · rename_i o a u w hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨dt, hdt, st, hst, p, hp, k⟩ := k
    split at k
    · rename_i hu
      cases k
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simpa using hx)) hp
      simp only [List.map, a1] at hc ⊢
      obtain ⟨r1, r2⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes w.bytes ((fmt u).convert (fmt w) (Ir.nat a'))).toArray) hc rfl (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar, hk, Ir.Key.opaque]) rfl
        (by rw [hks, hk]; exact soft_conv hu.2 hu.1 a2)
      have r3 := r2 _ hk
      rw [at_read (length_bytes _ _), isNan_mod hdt] at r3
      obtain ⟨h1, -, h3, h4, h5⟩ := keep_real hst a2
      refine ⟨_, r1.trans (by rw [load_float hk]), BitVec.ofNat 64 ((fmt u).convert (fmt w) (Ir.nat a')), ?_, by
        have hb : dt.bits = 8 * w.bytes := by cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hdt <;> subst hdt <;> rfl
        rw [hb]; exact keep_bytes hdt _⟩
      rw [a3]
      unfold Ptx.evalCvt
      dsimp only
      rw [ext_float hst, h5, h4]
      have hf : dt.fmt = fmt w := by cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hdt <;> subst hdt <;> rfl
      rw [hf]
      unfold Ptx.Float.real
      rw [r3]
      have hn := hu.1
      cases u <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hst <;> subst hst <;>
        cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hdt <;> subst hdt <;> first | (exact absurd rfl hn) | rfl
    · cases k
  · rename_i a u s iw hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨dt, hdt, st, hst, p, hp, k⟩ := k
    split at k
    · rename_i h8
      cases k
      obtain ⟨a', a1, a2, a3⟩ := realArg_ok (F := F) (hs.of (fun x hx => by simpa using hx)) hp
      simp only [List.map, a1] at hc ⊢
      obtain ⟨r1, -⟩ := act_lanes (m := m) (fill := fill)
        (r := Ir.Soft.read (Ir.bytes (iw.bits / 8) ((Ir.IT.mk s iw.bits).rep (satZ (fmt u) (Ir.IT.mk s iw.bits) (Ir.nat a')))).toArray) hc rfl
        (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar, hk, Ir.Key.opaque]) rfl
        (by rw [hks, hk]; exact soft_whole a2)
      obtain ⟨w, w1, w2⟩ := load_whole hk h8 (satZ (fmt u) (Ir.IT.mk s iw.bits) (Ir.nat a'))
      rw [w1] at r1
      obtain ⟨h1, -, h3, h4, h5⟩ := keep_real hst a2
      have kn : fmt u = fmt .f32 ∨ fmt u = fmt .f64 := by cases u <;> simp only [Cx.realTy, reduceCtorEq] at hst <;> first | exact .inl rfl | exact .inr rfl
      have kd : dt.bits = iw.bits ∧ dt.signed = s ∧ dt.conv = true ∧ dt.float = false := by
        cases s <;> cases iw <;> simp only [Cx.intTy, Option.some.injEq] at hdt <;> subst hdt <;>
          first | (exact absurd rfl h8) | exact ⟨rfl, rfl, rfl, rfl⟩
      have kc : st.conv = false ∧ st.int = false := by cases u <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hst <;> subst hst <;> exact ⟨rfl, rfl⟩
      obtain ⟨d1, d2, d3, d4⟩ := kd
      refine ⟨w, r1, BitVec.ofInt 64 (Ptx.Float.toInt (fmt u) .trunc s iw.bits (Ptx.nanInt dt st) (Ir.nat a')), (fmt u).isNan (Ir.nat a'), ?_, ?_, ?_, ?_⟩
      · rw [a3]
        unfold Ptx.evalCvt
        dsimp only
        rw [ext_float hst, h5, h4, kc.1, d3, d4, h3, d2, d1]
        rfl
      · rw [a3]
        unfold Ptx.evalCmp
        dsimp only
        rw [ext_float hst, h5, h4, kc.2, h3]
        simp only [Bool.false_eq_true, ite_false, ite_true, Option.some.injEq]
        exact nan_order _ _
      · intro hb hz
        rw [toInt_sat kn, hb, ite_eq_left rfl, hz]
        unfold keep; simp
      · rw [d1, w2, toInt_sat kn]
        cases hb : (fmt u).isNan (Ir.nat a')
        · rfl
        · simp only [ite_true]
          have : satZ (fmt u) (Ir.IT.mk s iw.bits) (Ir.nat a') = 0 := by
            unfold satZ
            unfold Ir.Soft.Fmt.isNan at hb
            cases hr : (fmt u).read (Ir.nat a') <;> rw [hr] at hb <;> first | rfl | cases hb
          rw [this]; unfold W keep; simp
    · cases k
  · rename_i o a s iw w hks hk
    rw [hT] at hk
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
    obtain ⟨dt, hdt, st, hst, p, hp, k⟩ := k
    split at k
    · rename_i hu
      cases k
      obtain ⟨z, a1, a2, a3⟩ := intArg_ok (F := F) (hs.of (fun x hx => by simpa using hx)) hp
      simp only [List.map, a1] at hc ⊢
      obtain ⟨r1, -⟩ := act_lanes (m := m) (fill := fill) (r := Ir.Soft.read (Ir.bytes w.bytes (Ptx.Float.ofInt (fmt w) z)).toArray) hc rfl (by rw [hks]; simp [Ir.Types.param, Ir.Op.lanewise, Ir.Op.scalar, hk, Ir.Key.opaque]) rfl
        (by rw [hks, hk]; exact soft_int hu (wrap128 a2))
      obtain ⟨h1, h2, h3⟩ := intTy_ok hst a2
      refine ⟨_, r1.trans (by rw [load_float hk]), BitVec.ofNat 64 (Ptx.Float.ofInt (fmt w) z), ?_, by
        have hb : dt.bits = 8 * w.bytes := by cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hdt <;> subst hdt <;> rfl
        rw [hb]; exact keep_bytes hdt _⟩
      rw [a3]
      unfold Ptx.evalCvt
      dsimp only
      rw [h3, h1]
      cases w <;> simp only [Cx.realTy, reduceCtorEq, Option.some.injEq] at hdt <;> subst hdt <;> rfl
    · cases k
  · cases k

theorem real_ok {i : Ir.Inst} {fill : Ir.Raw} {z : Sy} (h : Rel c s0 ρ m s y) (hs : Seen c.K B ρ (i.args.flatMap Ir.Opnd.uses))
    (hc : Calm F B.types i (i.args.map (Ir.opnd F B ρ.env))) (k : c.real y i = some z) :
    ∃ x w u, i.res = some x ∧ Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B ρ.env)) = .val (some w) m ∧
      Solo e s u ∧ Rel c s0 (ρ.put x w) m u z := by
  unfold Cx.real at k
  split at k
  · rename_i x t hx ht
    simp only [Option.bind_eq_some_iff] at k
    obtain ⟨d, hd, k⟩ := k
    obtain ⟨w, w1, w2⟩ := direct_ok (m := m) (fill := fill) hs ht hc hd
    obtain ⟨u, u1, u2⟩ := runs_ok (e := e) h w2 k
    exact ⟨x, w, u, hx, w1, u1, u2⟩
  · cases k

end PtxLeaf
