import PtxLeaf.Cold
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

variable {ρ : Rho} {c : Cx} {s t : Ptx.State} {y z : Sy} {e : Ptx.Env}

structure Room (fn : Func) (s : Ptx.State) : Prop where
  place : ∀ d ∈ fn.vars, d.space = .loc → ∃ a, s.locals d.name = some a ∧ a.toNat % (d.align.getD d.ty.bytes) = 0 ∧
    a.toNat + d.bytes ≤ 2 ^ 64 ∧ s.loc.fits a d.bytes = true
  apart : ∀ d ∈ fn.vars, ∀ d' ∈ fn.vars, d.space = .loc → d'.space = .loc → d.name ≠ d'.name → ∀ a a', s.locals d.name = some a →
    s.locals d'.name = some a' → a.toNat + d.bytes ≤ a'.toNat ∨ a'.toNat + d'.bytes ≤ a.toNat

def PartIn (s : Ptx.State) (name : String) (off n : Nat) (v : BitVec 64) : Prop :=
  ∃ M, s.param name = some M ∧ M.load (BitVec.ofNat 64 off) n = some v

theorem fits_all {m : Ptx.Mem} : ∀ {n : Nat} {a : BitVec 64}, m.fits a n = true ↔ ∀ k, k < n → m.mapped (a + BitVec.ofNat 64 k) = true
  | 0, a => by simp [Ptx.Mem.fits]
  | n + 1, a => by
    rw [Ptx.Mem.fits, Bool.and_eq_true, fits_all]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | zero => rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1
      | succ k => rw [← add_shift]; exact h2 k (Nat.lt_of_succ_lt_succ hk)
    · intro h
      refine ⟨?_, fun k hk => by rw [add_shift]; exact h (k + 1) (Nat.succ_lt_succ hk)⟩
      have := h 0 (Nat.succ_pos n)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem Room.mapped {fn : Func} (h : Room fn s) (h1 : t.locals = s.locals) (h2 : t.loc.mapped = s.loc.mapped) : Room fn t := by
  constructor
  · intro d hd hs
    obtain ⟨a, a1, a2, a3, a4⟩ := h.place d hd hs
    exact ⟨a, by rw [h1]; exact a1, a2, a3, by rw [fits_all] at a4 ⊢; rw [h2]; exact a4⟩
  · rw [h1]; exact h.apart

theorem ldpo_step {d : Reg} {n : String} {off : Nat} {v : BitVec 64} (h : PartIn s n off 8 v) (h1 : off < 2 ^ 31) (h2 : off % 8 = 0) :
    Ptx.run e s (.ld none .param .u64 [d] ⟨.sym n, off⟩) = .next (s.setReg d v).advance := by
  obtain ⟨M, m1, m2⟩ := h
  have h0 : ¬2 ^ 31 ≤ off := Nat.not_le.mpr h1
  have h3 : (off % (Ptx.Ty.bytes .u64 * (0 + 1)) == 0) = true := by
    show (off % 8 == 0) = true
    rw [h2]; rfl
  have m2' : M.load (BitVec.ofNat 64 off) (Ptx.Ty.bytes .u64) = some v := m2
  simp only [Ptx.run, Ptx.execLd, Ptx.place, ite_eq_right h0, h3, ite_true, Ptx.Place.mem, m1, Ptx.Place.addr, List.length_cons, List.length_nil,
    Ptx.loads, m2', Option.pure_def, Option.bind_eq_bind, Option.bind_some, Ptx.setRegs]
  rfl

theorem stl_step {q : Reg} {l : String} {off : Nat} {a v : BitVec 64} {g : Ptx.Mem} (hr : s.locals l = some a)
    (hq : s.reg q = some v) (ho : off < 2 ^ 31) (ha : Ptx.aligned (a + BitVec.ofNat 64 off) 8 = true)
    (hv : s.loc.store (a + BitVec.ofNat 64 off) 8 v = some g) :
    Ptx.run e s (.st none .loc .u64 ⟨.sym l, off⟩ [.reg q]) = .next (Ptx.State.advance { s with loc := g }) := by
  have h0 : ¬2 ^ 31 ≤ off := Nat.not_le.mpr ho
  have hv' : s.loc.store (a + BitVec.ofNat 64 off) (Ptx.Ty.bytes .u64) v = some g := hv
  have ha' : Ptx.aligned (a + BitVec.ofNat 64 off) (Ptx.Ty.bytes .u64 * (0 + 1)) = true := ha
  simp only [Ptx.run, Ptx.execSt, Ptx.opnds, Ptx.State.opnd, hq, Ptx.place, Ptx.State.base, Ptx.State.symbol, hr, List.length_cons, List.length_nil,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_eq_right h0, ha', ite_true, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr,
    Ptx.stores, hv', Ptx.Place.write, Ptx.State.setSpace]

theorem spot_at {l : String} {o : Nat} (R : Room c.fn s) (h : c.spot l o = true) :
    o < 2 ^ 31 ∧ ∃ d ∈ c.fn.vars, d.space = .loc ∧ d.name = l ∧ o + 8 ≤ d.bytes ∧ ∃ a, s.locals l = some a ∧ a.toNat + d.bytes ≤ 2 ^ 64 ∧
      Ptx.aligned (a + BitVec.ofNat 64 o) 8 = true ∧ s.loc.fits (a + BitVec.ofNat 64 o) 8 = true := by
  unfold Cx.spot at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨h1, h2⟩, d, hd, h3, rfl, h5, h6⟩ := h
  obtain ⟨a, a1, a2, a3, a4⟩ := R.place d hd h3
  refine ⟨h1, d, hd, h3, rfl, h5, a, a1, a3, ?_, ?_⟩
  · have h8 : a.toNat % 8 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h6) (Nat.dvd_of_mod_eq_zero a2))
    unfold Ptx.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, beq_iff_eq]
    omega
  · rw [fits_all] at a4 ⊢
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact a4 _ (by omega)

theorem slot_other {l l' : String} {o o' : Nat} {a v w : BitVec 64} {g : Ptx.Mem} (R : Room c.fn s) (h : c.spot l o = true) (h' : c.spot l' o' = true)
    (hd : l' ≠ l ∨ o' + 8 ≤ o ∨ o + 8 ≤ o') (ha : s.locals l = some a) (hg : s.loc.store (a + BitVec.ofNat 64 o) 8 v = some g)
    (hs : SlotIs s l' o' w) (h1 : t.locals = s.locals) (h2 : t.loc = g) : SlotIs t l' o' w := by
  obtain ⟨a', a1, a2, a3⟩ := hs
  refine ⟨a', by rw [h1]; exact a1, a2, ?_⟩
  rw [h2, ← a3]
  refine load_congr 8 (Ptx.Mem.mapped_store hg) fun i hi => Ptx.Mem.byte_store_other hg fun j hj hc => ?_
  obtain ⟨_, d, d1, d2, d3, d4, b, b1, b2, _⟩ := spot_at R h
  obtain ⟨_, d', e1, e2, e3, e4, b', c1, c2, _⟩ := spot_at R h'
  rw [ha] at b1; cases b1
  rw [a1] at c1; cases c1
  have hc := congrArg BitVec.toNat hc
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hc
  by_cases hn : l' = l
  · subst hn
    rw [ha] at a1; cases a1
    have := hd.resolve_left (fun h => h rfl)
    omega
  · subst d3 e3
    have := R.apart d d1 d' e1 d2 e2 (Ne.symm hn) _ _ ha a1
    omega

theorem Lite.spill {name : String} {off : Nat} {x : E} (h : Lite c ρ s y) (k : c.spill y name off x = some z) (R : Room c.fn s)
    (h1 : off < 2 ^ 31) (h2 : off % 8 = 0) (hv : PartIn s name off 8 (x.eval ρ)) : ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t ∧ Room c.fn t := by
  unfold Cx.spill at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i d n k0 l o q hb1 hb2
    split at k
    · rename_i hc
      obtain ⟨rfl, rfl, c3, rfl, c5, c6, c7, c8⟩ := hc
      cases k
      have R1 : Room c.fn u := R.mapped u3.locals u3.loc
      have hv' : PartIn u n k0 8 (x.eval ρ) := by unfold PartIn; rw [u3.param]; exact hv
      have s1 : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb1 c5).trans (ldpo_step hv' h1 h2)
      have R2 : Room c.fn (u.setReg q (x.eval ρ)).advance := R1.mapped rfl rfl
      have h3 : Holds ρ (u.setReg q (x.eval ρ)).advance (w.set q x) := Holds.set u2.holds (by rw [c3]; exact keep_top (Nat.le_refl _) _)
      obtain ⟨o1, d, d1, d2, d3, d4, a, a1, a2, a3, a4⟩ := spot_at R2 c7
      have hreg : (u.setReg q (x.eval ρ)).advance.reg q = some (x.eval ρ) := by
        show (u.setReg q _).reg q = _
        rw [Ptx.State.reg_setReg, c3]; exact congrArg some (keep_top (Nat.le_refl _) _)
      have hst : ∃ g, (u.setReg q (x.eval ρ)).advance.loc.store (a + BitVec.ofNat 64 o) 8 (x.eval ρ) = some g := by
        unfold Ptx.Mem.store; rw [a4]; exact ⟨_, rfl⟩
      obtain ⟨g, hg⟩ := hst
      have s2 : Ptx.step e (u.setReg q (x.eval ρ)).advance = _ :=
        (step_at (s := (u.setReg q (x.eval ρ)).advance) (f := c.fn) (pc := w.pc + 1) u2.fn (congrArg (· + 1) u2.holds.pc) hb2 c6).trans (stl_step (s := (u.setReg q (x.eval ρ)).advance) a1 hreg o1 a3 hg)
      refine ⟨_, u1.trans (.next s1 (.one s2)), ⟨u2.fn, u2.fixed, ⟨congrArg (· + 2) u2.holds.pc, h3.regs, h3.eqs, fun q' x' hx' => ?_⟩⟩,
        u3.trans ⟨rfl, rfl, rfl, rfl, rfl, Ptx.Mem.mapped_store hg, rfl, rfl⟩, R2.mapped rfl (Ptx.Mem.mapped_store hg)⟩
      rcases List.mem_cons.mp hx' with hx' | hx'
      · cases hx'
        refine ⟨a, a1, a3, ?_⟩
        rw [show (Ptx.State.advance { (u.setReg q (x.eval ρ)).advance with loc := g }).loc = g from rfl, Ptx.Mem.load_store (by decide) hg]
        exact congrArg some (keep_top (Nat.le_refl _) _)
      · rw [List.all_eq_true] at c8
        have h5 := c8 _ hx'
        unfold Cx.clearOf at h5
        rw [Bool.and_eq_true, decide_eq_true_eq] at h5
        exact slot_other R2 c7 h5.1 h5.2 a1 hg (h3.slots _ _ hx') rfl rfl
    · cases k
  · cases k

end PtxLeaf
