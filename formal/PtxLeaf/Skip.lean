import PtxLeaf.Spill
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

variable {ρ : Rho} {c : Cx} {s t : Ptx.State} {y z : Sy} {e : Ptx.Env}

theorem ldpn_step {d : Reg} {n : String} {off : Nat} {v : BitVec 64} {mt : Ptx.Ty} (h : PartIn s n off mt.bytes v) (h1 : off < 2 ^ 31) (h2 : off % mt.bytes = 0) :
    Ptx.run e s (.ld none .param mt [d] ⟨.sym n, off⟩) = .next (s.setReg d (mt.ext v)).advance := by
  obtain ⟨M, m1, m2⟩ := h
  have h0 : ¬2 ^ 31 ≤ off := Nat.not_le.mpr h1
  have h3 : (off % (mt.bytes * (0 + 1)) == 0) = true := by
    show (off % (mt.bytes * 1) == 0) = true
    rw [Nat.mul_one, h2]; rfl
  simp only [Ptx.run, Ptx.execLd, Ptx.place, ite_eq_right h0, h3, ite_true, Ptx.Place.mem, m1, Ptx.Place.addr, List.length_cons, List.length_nil,
    Ptx.loads, m2, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Ptx.setRegs]

theorem stln_step {q : Reg} {l : String} {off : Nat} {a v : BitVec 64} {g : Ptx.Mem} {mt : Ptx.Ty} (hr : s.locals l = some a)
    (hq : s.reg q = some v) (ho : off < 2 ^ 31) (ha : Ptx.aligned (a + BitVec.ofNat 64 off) mt.bytes = true)
    (hv : s.loc.store (a + BitVec.ofNat 64 off) mt.bytes v = some g) :
    Ptx.run e s (.st none .loc mt ⟨.sym l, off⟩ [.reg q]) = .next (Ptx.State.advance { s with loc := g }) := by
  have h0 : ¬2 ^ 31 ≤ off := Nat.not_le.mpr ho
  have ha' : Ptx.aligned (a + BitVec.ofNat 64 off) (mt.bytes * (0 + 1)) = true := by rw [Nat.zero_add, Nat.mul_one]; exact ha
  simp only [Ptx.run, Ptx.execSt, Ptx.opnds, Ptx.State.opnd, hq, Ptx.place, Ptx.State.base, Ptx.State.symbol, hr, List.length_cons, List.length_nil,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, ite_eq_right h0, ha', ite_true, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr,
    Ptx.stores, hv, Ptx.Place.write, Ptx.State.setSpace]

theorem held_at {l : String} {o w : Nat} (hw : w ∣ 2 ^ 64) (R : Room c.fn s) (h : c.held l o w = true) :
    o < 2 ^ 31 ∧ ∃ d ∈ c.fn.vars, d.space = .loc ∧ d.name = l ∧ o + w ≤ d.bytes ∧ ∃ a, s.locals l = some a ∧ a.toNat + d.bytes ≤ 2 ^ 64 ∧
      Ptx.aligned (a + BitVec.ofNat 64 o) w = true ∧ s.loc.fits (a + BitVec.ofNat 64 o) w = true := by
  unfold Cx.held at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨⟨h1, h2⟩, d, hd, h3, rfl, h5, h6⟩ := h
  obtain ⟨a, a1, a2, a3, a4⟩ := R.place d hd h3
  refine ⟨h1, d, hd, h3, rfl, h5, a, a1, a3, ?_, ?_⟩
  · have h8 : w ∣ a.toNat := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h6) (Nat.dvd_of_mod_eq_zero a2)
    have h9 : w ∣ o := Nat.dvd_of_mod_eq_zero h2
    unfold Ptx.aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, beq_iff_eq]
    have e1 : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 (by decide))
    rw [e1, Nat.mod_mod_of_dvd _ hw]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add h8 h9)
  · rw [fits_all] at a4 ⊢
    intro k hk
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact a4 _ (by omega)

theorem slot_apart {l l' : String} {o o' n : Nat} {a v w : BitVec 64} {g : Ptx.Mem} (hw : n ∣ 2 ^ 64) (R : Room c.fn s) (h : c.held l o n = true) (h' : c.spot l' o' = true)
    (hd : l' ≠ l ∨ o' + 8 ≤ o ∨ o + n ≤ o') (ha : s.locals l = some a) (hg : s.loc.store (a + BitVec.ofNat 64 o) n v = some g)
    (hs : SlotIs s l' o' w) (h1 : t.locals = s.locals) (h2 : t.loc = g) : SlotIs t l' o' w := by
  obtain ⟨a', a1, a2, a3⟩ := hs
  refine ⟨a', by rw [h1]; exact a1, a2, ?_⟩
  rw [h2, ← a3]
  refine load_congr 8 (Ptx.Mem.mapped_store hg) fun i hi => Ptx.Mem.byte_store_other hg fun j hj hc => ?_
  obtain ⟨_, d, d1, d2, d3, d4, b, b1, b2, _⟩ := held_at hw R h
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

theorem Lite.skip {name : String} {size off w : Nat} (h : Lite c ρ s y) (k : c.skip name size off y = some (w, z)) (R : Room c.fn s)
    (hv : ∀ o n, 0 < n → n ≤ 8 → o + n ≤ size → ∃ v, PartIn s name o n v) : ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t ∧ Room c.fn t := by
  unfold Cx.skip at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨x, hx, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hx
  split at k
  · rename_i mt d n k0 mt' l o q hb1 hb2
    split at k
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, c5, c6, c7, c8, c9, c10, c11⟩ := hc
      cases k
      have hp : 0 < mt'.bytes ∧ mt'.bytes ≤ 8 ∧ mt'.bytes ∣ 2 ^ 64 := by cases mt' <;> decide
      obtain ⟨v, hv'⟩ := hv k0 mt'.bytes hp.1 hp.2.1 c7
      have hv' : PartIn u n k0 mt'.bytes v := by unfold PartIn; rw [u3.param]; exact hv'
      have s1 : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb1 c5).trans (ldpn_step hv' c9 c8)
      generalize hr : mt'.ext v = r at s1
      have R2 : Room c.fn (u.setReg q r).advance := (R.mapped u3.locals u3.loc : Room c.fn u).mapped rfl rfl
      obtain ⟨o1, d, d1, d2, d3, d4, a, a1, a2, a3, a4⟩ := held_at hp.2.2 R2 c10
      have hreg : (u.setReg q r).advance.reg q = some (keep q.cls.bits r) := Ptx.State.reg_setReg _ _ _
      have hst : ∃ g, (u.setReg q r).advance.loc.store (a + BitVec.ofNat 64 o) mt'.bytes (keep q.cls.bits r) = some g := by
        unfold Ptx.Mem.store; rw [a4]; exact ⟨_, rfl⟩
      obtain ⟨g, hg⟩ := hst
      have s2 : Ptx.step e (u.setReg q r).advance = _ :=
        (step_at (s := (u.setReg q r).advance) (f := c.fn) (pc := x.pc + 1) u2.fn (congrArg (· + 1) u2.holds.pc) hb2 c6).trans (stln_step (s := (u.setReg q r).advance) a1 hreg o1 a3 hg)
      refine ⟨_, u1.trans (.next s1 (.one s2)), ⟨u2.fn, u2.fixed, ⟨congrArg (· + 2) u2.holds.pc, fun r2 e2 hr2 => ?_, u2.holds.eqs, fun q' x' hx' => ?_⟩⟩,
        u3.trans ⟨rfl, rfl, rfl, rfl, rfl, Ptx.Mem.mapped_store hg, rfl, rfl⟩, R2.mapped rfl (Ptx.Mem.mapped_store hg)⟩
      · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hr2
        show (u.setReg _ _).reg r2 = _
        rw [Ptx.State.reg_setReg_other _ _ _ _ hr2.2]
        exact u2.holds.regs _ _ hr2.1
      · rw [List.all_eq_true] at c11
        have h5 := c11 _ hx'
        unfold Cx.apartOf at h5
        rw [Bool.and_eq_true, decide_eq_true_eq] at h5
        exact slot_apart hp.2.2 R2 c10 h5.1 h5.2 a1 hg (u2.holds.slots _ _ hx') rfl rfl
    · cases k
  · cases k

theorem Lite.skips {name : String} {size : Nat} : ∀ {n off : Nat} {s : Ptx.State} {y : Sy}, Lite c ρ s y → c.skips name size n off y = some z → Room c.fn s →
    (∀ o n, 0 < n → n ≤ 8 → o + n ≤ size → ∃ v, PartIn s name o n v) → ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t
  | 0, _, _, _, _, k, _, _ => by cases k
  | n + 1, off, s, y, h, k, R, hv => by
    unfold Cx.skips at k
    split at k
    · cases k; exact ⟨s, .here s, h, .refl s⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at k
      obtain ⟨w, x, hx, k⟩ := k
      obtain ⟨u, u1, u2, u3, u4⟩ := h.skip (e := e) hx R hv
      obtain ⟨t, t1, t2, t3⟩ := Lite.skips u2 k u4 fun o n a b c => by unfold PartIn; rw [u3.param]; exact hv o n a b c
      exact ⟨t, u1.trans t1, t2, u3.trans t3⟩

end PtxLeaf
