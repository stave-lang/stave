import PtxLeaf.Access
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

structure Kept (s t : Ptx.State) : Prop where
  fn : t.fn = s.fn
  mapped : t.glob.mapped = s.glob.mapped
  shr : t.shr = s.shr
  param : t.param = s.param
  locals : t.locals = s.locals
  sreg : t.sreg = s.sreg
  callers : t.callers = s.callers

theorem Kept.same {a b c : Ptx.State} (h : Kept a b) (k : Same b c) : Kept a c :=
  ⟨k.fn.trans h.fn, by rw [k.glob, h.mapped], k.shr.trans h.shr, k.param.trans h.param, k.locals.trans h.locals,
    k.sreg.trans h.sreg, k.callers.trans h.callers⟩

structure Rel (c : Cx) (s0 : Ptx.State) (ρ : Rho) (m : Ir.Mem) (s : Ptx.State) (y : Sy) : Prop where
  fn : s0.fn = c.fn
  kept : Kept s0 s
  fixed : Fixed ρ s0
  holds : Holds ρ s y
  mem : MemRel s0.glob m s.glob
  ok : m.Ok
  live : m.live = ρ.live

namespace Rel

variable {c : Cx} {s0 s t : Ptx.State} {ρ : Rho} {m : Ir.Mem} {y z : Sy}

theorem code (h : Rel c s0 ρ m s y) : s.fn = c.fn := h.kept.fn.trans h.fn
theorem now (h : Rel c s0 ρ m s y) : Fixed ρ s := fun r hr => by rw [h.kept.sreg]; exact h.fixed r hr

theorem same (h : Rel c s0 ρ m s y) (k : Same s t) (hz : Holds ρ t z) : Rel c s0 ρ m t z :=
  ⟨h.fn, h.kept.same k, h.fixed, hz, by rw [k.glob]; exact h.mem, h.ok, h.live⟩

theorem put (h : Rel c s0 ρ m s y) {x : Nat} {w : Ir.Val} (hz : Holds (ρ.put x w) s z) : Rel c s0 (ρ.put x w) m s z :=
  ⟨h.fn, h.kept, h.fixed, hz, h.mem, h.ok, h.live⟩

theorem go {e : Ptx.Env} (h : Rel c s0 ρ m s y) (k : c.go y = some z) : ∃ t, Solo e s t ∧ Rel c s0 ρ m t z := by
  obtain ⟨t, t1, t2, t3⟩ := go_ok (e := e) h.code h.holds h.now k
  exact ⟨t, t1, h.same t3 t2⟩

end Rel

theorem same_set (s : Ptx.State) (d : Reg) (v : BitVec 64) : Same s (s.setReg d v).advance := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lt_256 (n : Nat) (bs : List UInt8) (h : bs.length = n) : Ir.nat bs < 256 ^ n := by
  induction bs generalizing n with
  | nil => subst h; exact Nat.zero_lt_one
  | cons b bs ih =>
    subst h
    show b.toNat + 256 * Ir.nat bs < 256 ^ (bs.length + 1)
    have := ih _ rfl
    have := b.toNat_lt
    rw [Nat.pow_succ]; omega

theorem has_float {T : Ir.Types} {d : Nat} {t : Ir.Ty} {v : Ir.Val} {w : Ir.FltW} (hk : T.key t = .float w)
    (h : T.has d t v = true) : ∃ bs, v = .bits bs ∧ bs.length = w.bytes := by
  cases d with
  | zero => cases h
  | succ d =>
    unfold Ir.Types.has at h
    rw [hk] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    exact ⟨_, rfl, by simpa using h⟩

variable {F : Ir.Fixed} {B : Ir.Tables} {ρ : Rho}

theorem store_float {T : Ir.Types} {t : Ir.Ty} {w : Ir.FltW} {bs : List UInt8} (hw : w = .f32 ∨ w = .f64) (hk : T.key t = .float w) (hs : (T.lay t).size = w.bytes)
    (hb : bs.length = w.bytes) : ∃ Z, T.store t (.bits bs) = Ir.cells (Ir.bytes w.bytes Z) ∧
      (keep (8 * w.bytes) (BitVec.ofNat 64 (Ir.nat bs))).toNat % 256 ^ w.bytes = Z % 256 ^ w.bytes := by
  refine ⟨Ir.nat bs, ?_, ?_⟩
  · unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    simp only [hk, hs]
    rw [fit_cells hb, ← hb, bytes_nat]
  · have := lt_256 _ _ hb
    unfold keep
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rcases hw with rfl | rfl <;> simp only [Ir.FltW.bytes] at * <;> omega

theorem store_num {c : Cx} {t : Ir.Ty} {mt : Ptx.Ty} {n : Nat} {v : Ir.Opnd} {x : E} (h : c.memKind t mt = some (.num n)) (hv : Seen c.K B ρ v.uses)
    (k : c.storeArg t v = some x) : ∃ Z, c.K.T.store t (Ir.opnd F B ρ.env v) = Ir.cells (Ir.bytes mt.bytes Z) ∧
      (x.eval ρ).toNat % 256 ^ mt.bytes = Z % 256 ^ mt.bytes := by
  have hs := kind_size h
  unfold Cx.memKind at h
  split at h
  · cases h
  unfold Cx.storeArg at k
  split at h
  · rename_i s w hk
    rw [hk] at k
    split at h
    · rename_i hc
      obtain ⟨z, z1, z2, z3⟩ := intArg_ok (F := F) hv k
      have hb : mt.bytes = w.bits / 8 := by unfold Ptx.Ty.bytes; rw [hc.1]; cases w <;> rfl
      refine ⟨(Ir.IT.mk s w.bits).rep z, ?_, ?_⟩
      · unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
        simp only [hk, hs, z1, Ir.Key.isInt, ite_true]
        exact fit_cells (length_bytes _ _)
      · have e1 := N_W (regW_wide (w := w)) z
        rw [N_eq _ regW_wide.le] at e1
        have e2 : (((Ir.IT.mk s w.bits).rep z : Nat) : Int) = z % 2 ^ w.bits := by
          unfold Ir.IT.rep
          rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by cases w <;> simp [Ir.IntW.bits]))]
          cases w <;> rfl
        rw [z3, hb]
        have := (W (regW w.bits) z).isLt
        cases w <;> simp only [regW, Ir.IntW.bits] at * <;> simp at * <;> omega
    · cases h
  · split at h <;> cases h
  all_goals try (cases h)
  · rename_i hk
    rw [hk] at k
    split at h
    · rename_i hc; subst hc; cases h
      cases v with
      | val y =>
        simp only [Kit.keyOf, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.some.injEq] at k
        obtain ⟨⟨u, hu, hk'⟩, rfl⟩ := k
        obtain ⟨bs, b1, b2⟩ := has_float hk' (hv.typed y (by simp [Ir.Opnd.uses]) u hu)
        have := store_float (T := c.K.T) (.inl rfl) hk hs b2
        simp only [Ir.opnd, E.eval, b1]
        exact this
      | float w' b =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
        obtain ⟨rfl, rfl⟩ := k
        exact store_float (T := c.K.T) (.inl rfl) hk hs (length_bytes _ _)
      | _ => cases k
    · cases h
  · rename_i hk
    rw [hk] at k
    split at h
    · rename_i hc; subst hc; cases h
      cases v with
      | val y =>
        simp only [Kit.keyOf, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.some.injEq] at k
        obtain ⟨⟨u, hu, hk'⟩, rfl⟩ := k
        obtain ⟨bs, b1, b2⟩ := has_float hk' (hv.typed y (by simp [Ir.Opnd.uses]) u hu)
        have := store_float (T := c.K.T) (.inr rfl) hk hs b2
        simp only [Ir.opnd, E.eval, b1]
        exact this
      | float w' b =>
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at k
        obtain ⟨rfl, rfl⟩ := k
        exact store_float (T := c.K.T) (.inr rfl) hk hs (length_bytes _ _)
      | _ => cases k
    · cases h
  all_goals
    rename_i u hk
    rw [hk] at k
    split at h
    · rename_i hc; cases h
      have hb : mt.bytes = 8 := by unfold Ptx.Ty.bytes; rw [hc.1]
      obtain ⟨q, q1, q2⟩ := ptrArg_ok (F := F) hv k
      refine ⟨q.toNat, ?_, by rw [q2]⟩
      unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
      simp only [hk, hs, q1, hc.2.2, hb, Bool.false_eq_true, ite_false]
      exact fit_cells (length_bytes _ _)
    · cases h

theorem store_flag {c : Cx} {t : Ir.Ty} {mt : Ptx.Ty} {v : Ir.Opnd} {x : E} (h : c.memKind t mt = some .flag) (hv : Seen c.K B ρ v.uses)
    (k : c.K.boolArg v = some x) : ∃ Z, c.K.T.store t (Ir.opnd F B ρ.env v) = Ir.cells (Ir.bytes mt.bytes Z) ∧
      ((E.sel x (.k 1#64) (.k 0#64)).eval ρ).toNat % 256 ^ mt.bytes = Z % 256 ^ mt.bytes := by
  have hs := kind_size h
  obtain ⟨b, b1, b2⟩ := boolArg_ok (F := F) hv k
  have hk : c.K.T.key t = .bool ∧ mt = .u8 := by
    unfold Cx.memKind at h
    split at h
    · cases h
    split at h
    · split at h <;> cases h
    · rename_i hk; split at h
      · rename_i hc; exact ⟨hk, hc⟩
      · cases h
    all_goals first | (split at h <;> cases h) | cases h
  obtain ⟨hk, rfl⟩ := hk
  refine ⟨if b then 1 else 0, ?_, ?_⟩
  · unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    simp only [hk, hs]
    rcases b1 with b1 | b1 <;> rw [b1] <;> cases b <;> exact fit_cells rfl
  · simp only [E.eval, b2, sel_bit]
    cases b <;> rfl

end PtxLeaf
