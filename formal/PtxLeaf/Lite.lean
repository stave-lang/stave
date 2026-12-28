import PtxLeaf.Sim
import PtxLeaf.Edge
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

structure Lite (c : Cx) (ρ : Rho) (s : Ptx.State) (y : Sy) : Prop where
  fn : s.fn = c.fn
  fixed : Fixed ρ s
  holds : Holds ρ s y

variable {ρ : Rho} {c : Cx} {s t : Ptx.State} {y z : Sy} {e : Ptx.Env}

theorem Lite.same (h : Lite c ρ s y) (k : Same s t) (hz : Holds ρ t z) : Lite c ρ t z :=
  ⟨k.fn.trans h.fn, h.fixed.same k, hz⟩

theorem Lite.go (h : Lite c ρ s y) (k : c.go y = some z) : ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t := by
  obtain ⟨t, t1, t2, t3⟩ := go_ok (e := e) h.fn h.holds h.fixed k
  exact ⟨t, t1, h.same t3 t2, t3⟩

theorem Lite.branch {x : E} {a b : Sy} (h : Lite c ρ s y) (k : c.branch y x = some (a, b)) :
    ∃ u, Solo e s u ∧ Lite c ρ u (if x.eval ρ = 0#64 then b else a) ∧ Same s u := by
  unfold Cx.branch at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨z, hz, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hz
  split at k
  · rename_i g l hb
    simp only [Option.bind_eq_some_iff] at k
    obtain ⟨t, ht, k⟩ := k
    split at k
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      have hp := pred_of u2.holds hc.2
      rw [norm_eq u2.holds.eqs] at hp
      have st := guard_step (e := e) u2.fn (by rw [u2.holds.pc]; exact hb) hc.1 hp ht
      have ha : Lite c ρ (u.goto t) { z with pc := t } := u2.same (Same.go u _) (goto_holds u2.holds t)
      have hb : Lite c ρ u.advance { z with pc := z.pc + 1 } :=
        u2.same (Same.go u _) ⟨congrArg (· + 1) u2.holds.pc, u2.holds.regs, u2.holds.eqs, u2.holds.slots⟩
      refine ⟨_, u1.trans (.one st), ?_, u3.trans (by split <;> exact Same.go u _)⟩
      by_cases h0 : x.eval ρ = 0#64 <;> cases hg : g.neg <;> simp only [hg, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at k <;>
        obtain ⟨rfl, rfl⟩ := k <;> simp [h0, ha, hb]
    · cases k
  · cases k

theorem ldo_step {o : Option Ptx.Order} {mt : Ptx.Ty} {d r : Reg} {off : Nat} {a v : BitVec 64} (hr : s.reg r = some a) (ho : off < 2 ^ 31)
    (ha : (a + BitVec.ofNat 64 off).toNat % mt.bytes = 0) (hv : s.glob.load (a + BitVec.ofNat 64 off) mt.bytes = some v) :
    Ptx.run e s (.ld o .glob mt [d] ⟨.reg r, off⟩) = .next (s.setReg d (mt.ext v)).advance := by
  have h0 : ¬2 ^ 31 ≤ off := Nat.not_le.mpr ho
  simp only [Ptx.run, Ptx.execLd, Ptx.place, Ptx.State.base, hr, List.length_cons, List.length_nil, Ptx.aligned, h0, ite_false]
  generalize a + BitVec.ofNat 64 off = w at *
  simp [ha, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr, Ptx.loads, hv, Ptx.setRegs]

theorem sto_step {o : Option Ptx.Order} {mt : Ptx.Ty} {q r : Reg} {off : Nat} {a v : BitVec 64} {g : Ptx.Mem} (hr : s.reg r = some a)
    (hq : s.reg q = some v) (ho : off < 2 ^ 31) (ha : (a + BitVec.ofNat 64 off).toNat % mt.bytes = 0)
    (hv : s.glob.store (a + BitVec.ofNat 64 off) mt.bytes v = some g) :
    Ptx.run e s (.st o .glob mt ⟨.reg r, off⟩ [.reg q]) = .next (Ptx.State.advance { s with glob := g }) := by
  have h0 : ¬2 ^ 31 ≤ off := Nat.not_le.mpr ho
  simp only [Ptx.run, Ptx.execSt, Ptx.opnds, Ptx.State.opnd, hq, Ptx.place, Ptx.State.base, hr, List.length_cons, List.length_nil,
    Ptx.aligned, Option.bind_eq_bind, Option.bind_some, Option.pure_def, h0, ite_false]
  generalize a + BitVec.ofNat 64 off = w at *
  simp [ha, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr, Ptx.stores, hv, Ptx.Place.write, Ptx.State.setSpace]

theorem Lite.ldg {mt : Ptx.Ty} {off : Nat} {x : E} {v : BitVec 64} (h : Lite c ρ s y) (k : c.ldg y mt off x = some z)
    (hx : keep mt.bits v = x.eval ρ) (ha : (ρ.par 0 + BitVec.ofNat 64 off).toNat % mt.bytes = 0)
    (hv : s.glob.load (ρ.par 0 + BitVec.ofNat 64 off) mt.bytes = some v) : ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t := by
  unfold Cx.ldg at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i o mt' d r off' hb
    split at k
    · rename_i hc
      obtain ⟨_, rfl, rfl, c4, c5, c6, c7⟩ := hc
      cases k
      have hr := holds_reg u2.holds c7
      have st : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb c6).trans (ldo_step hr c4 ha (by rw [u3.glob]; exact hv))
      exact ⟨_, u1.trans (.one st), u2.same (same_set _ _ _) (Holds.set u2.holds (by rw [c5, keep_ext]; exact hx)), u3.trans (same_set _ _ _)⟩
    · cases k
  · cases k

theorem Lite.stg {mt : Ptx.Ty} {off : Nat} {x : E} {g : Ptx.Mem} (h : Lite c ρ s y) (k : c.stg y mt off x = some z)
    (ha : (ρ.par 0 + BitVec.ofNat 64 off).toNat % mt.bytes = 0)
    (hv : s.glob.store (ρ.par 0 + BitVec.ofNat 64 off) mt.bytes (x.eval ρ) = some g) :
    ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same { s with glob := g } t := by
  unfold Cx.stg at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i o mt' r off' q hb
    split at k
    · rename_i hc
      obtain ⟨_, rfl, rfl, c4, c5, c6, c7⟩ := hc
      cases k
      have hr := holds_reg u2.holds c6
      have hq := holds_reg u2.holds c7
      have st : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb c5).trans (sto_step hr hq c4 ha (by rw [u3.glob]; exact hv))
      exact ⟨_, u1.trans (.one st), ⟨u2.fn, u2.fixed, ⟨congrArg (· + 1) u2.holds.pc, u2.holds.regs, u2.holds.eqs, u2.holds.slots⟩⟩,
        ⟨u3.fn, rfl, u3.shr, u3.param, u3.locals, u3.loc, u3.sreg, u3.callers⟩⟩
    · cases k
  · cases k

theorem Lite.least {x : E} {g : Ptx.Mem} {o : BitVec 64} (h : Lite c ρ s y) (k : c.least y x = some z)
    (ha : (ρ.par 0).toNat % 8 = 0) (ho : s.glob.load (ρ.par 0) 8 = some o)
    (hv : s.glob.store (ρ.par 0) 8 (if o.toNat ≤ (x.eval ρ).toNat then o else x.eval ρ) = some g) :
    ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same { s with glob := g } t := by
  unfold Cx.least at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i o' d r q hb
    split at k
    · rename_i hc
      obtain ⟨rfl, c2, c3, c4⟩ := hc
      cases k
      have hr := holds_reg u2.holds c3
      have hq := holds_reg u2.holds c4
      have hr : u.reg r = some (ρ.par 0) := hr
      have k64 : ∀ v : BitVec 64, keep (Ptx.Ty.bits .u64) v = v := fun v => keep_top (Nat.le_refl _) v
      have h0 : ρ.par 0 + BitVec.ofNat 64 0 = ρ.par 0 := BitVec.add_zero _
      have st : Ptx.step e u = .ask (.atom none .glob .min .u64 (ρ.par 0) (x.eval ρ) 0#64 d) u := by
        rw [step_at u2.fn u2.holds.pc hb c2]
        simp only [Ptx.run, Ptx.place, Ptx.State.base, hr, h0, Ptx.aligned]
        simp [ha, Ptx.Ty.bytes, Ptx.Ty.bits, Ptx.withOpnd, Ptx.State.opnd, hq, Ptx.Place.addr]
      have al : alone (.atom none .glob .min .u64 (ρ.par 0) (x.eval ρ) 0#64 d) u = some (({ u with glob := g } : Ptx.State).setReg d o).advance := by
        show (do
          let old ← u.glob.load (ρ.par 0) 8
          let m ← u.glob.store (ρ.par 0) 8 (← Ptx.AtomOp.eval .min .u64 old (x.eval ρ) 0#64)
          Ptx.State.answer { u with glob := m } (.atom none .glob .min .u64 (ρ.par 0) (x.eval ρ) 0#64 d) (.val old)) = _
        rw [u3.glob, ho]
        have : Ptx.AtomOp.eval .min .u64 o (x.eval ρ) 0#64 = some (if o.toNat ≤ (x.eval ρ).toNat then o else x.eval ρ) := by
          show some (if (keep _ o).toNat ≤ (keep _ (x.eval ρ)).toNat then keep _ o else keep _ (x.eval ρ)) = _
          rw [k64, k64]
        simp only [Option.bind_eq_bind, Option.bind_some, this, hv]
        rfl
      refine ⟨_, u1.trans (.ask st al (.here _)), ⟨u2.fn, u2.fixed, congrArg (· + 1) u2.holds.pc, fun r2 e2 hm => ?_, u2.holds.eqs, u2.holds.slots⟩,
        ⟨u3.fn, rfl, u3.shr, u3.param, u3.locals, u3.loc, u3.sreg, u3.callers⟩⟩
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hm
      show (Ptx.State.setReg { u with glob := g } d o).reg r2 = _
      rw [Ptx.State.reg_setReg_other _ _ _ _ hm.2]
      exact u2.holds.regs _ _ hm.1
    · cases k
  · cases k

structure Shared (e : Ptx.Env) (s : Ptx.State) (b : BitVec 64) : Prop where
  sym : s.symbol e flagName = some b
  aligned : b.toNat % 4 = 0
  word : ∃ v, s.shr.load b 4 = some v

theorem load_fits (g : Ptx.Mem) (n : Nat) : ∀ {a v : BitVec 64}, g.load a n = some v → g.fits a n = true := by
  induction n with
  | zero => intro a v _; rfl
  | succ n ih =>
    intro a v h
    unfold Ptx.Mem.load at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hi, hh, _⟩ := h
    unfold Ptx.Mem.get at hb
    split at hb
    · rename_i hm
      unfold Ptx.Mem.fits
      rw [hm, ih hh]; rfl
    · cases hb

theorem Shared.same {b : BitVec 64} (h : Shared e s b) (h1 : t.locals = s.locals) (h2 : t.shr = s.shr) : Shared e t b :=
  ⟨by rw [← h.sym]; unfold Ptx.State.symbol; rw [h1], h.aligned, by rw [h2]; exact h.word⟩

theorem Lite.leave {b : BitVec 64} (h : Lite c ρ s y) (k : c.leave y = true) (S : Shared e s b) :
    ∃ t, Solo e s t ∧ Ptx.step e t = .exit t ∧ t.glob = s.glob ∧ t.shr.load b 4 = some 1#64 := by
  unfold Cx.leave at k
  split at k
  · rename_i w hw
    obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
    split at k
    · rename_i o d n q hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
      obtain ⟨⟨⟨⟨rfl, rfl⟩, k3⟩, k4⟩, k5⟩ := k
      have S' := S.same (t := u) u3.locals u3.shr
      obtain ⟨v, hv⟩ := S'.word
      have hq : u.reg q = some 1#64 := holds_reg u2.holds k4
      have hs := S'.sym
      have ha := S'.aligned
      have h0 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero _
      have st : Ptx.step e u = .ask (.atom none .shared .exch .b32 b 1#64 0#64 d) u := by
        rw [step_at u2.fn u2.holds.pc hb k3]
        simp only [Ptx.run, Ptx.place, Ptx.State.base, hs, h0, Ptx.aligned]
        simp [ha, Ptx.Ty.bytes, Ptx.Ty.bits, Ptx.withOpnd, Ptx.State.opnd, hq, Ptx.Place.addr]
      have hst : u.shr.store b 4 1#64 = some (u.shr.put b 4 1#64) := by
        unfold Ptx.Mem.store; rw [ite_eq_left (load_fits _ _ hv)]
      have al : alone (.atom none .shared .exch .b32 b 1#64 0#64 d) u = some (({ u with shr := u.shr.put b 4 1#64 } : Ptx.State).setReg d v).advance := by
        show (do
          let old ← u.shr.load b 4
          let m ← u.shr.store b 4 (← Ptx.AtomOp.eval .exch .b32 old 1#64 0#64)
          Ptx.State.answer { u with shr := m } (.atom none .shared .exch .b32 b 1#64 0#64 d) (.val old)) = _
        rw [hv]
        have : Ptx.AtomOp.eval .exch .b32 v 1#64 0#64 = some 1#64 := rfl
        simp only [Option.bind_eq_bind, Option.bind_some, this, hst]
        rfl
      have out : ∀ T : Ptx.State, T.fn = c.fn → T.pc = w.pc + 1 → Ptx.step e T = .exit T := fun T h1 h2 =>
        (step_at (f := c.fn) (pc := w.pc + 1) h1 h2 k5 rfl).trans rfl
      refine ⟨_, u1.trans (.ask st al (.here _)), ?_, u3.glob, ?_⟩
      · exact out _ u2.fn (congrArg (· + 1) u2.holds.pc)
      · show (u.shr.put b 4 1#64).load b 4 = _
        rw [Ptx.Mem.load_put _ _ _ _ (by decide) (load_fits _ _ hv)]
        rfl
    · cases k
  · cases k

end PtxLeaf
