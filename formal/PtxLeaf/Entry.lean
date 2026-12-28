import PtxLeaf.Skip
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

variable {ρ : Rho} {c : Cx} {s t : Ptx.State} {y z : Sy} {e : Ptx.Env}

def ArgIn (T : Ir.Types) (s : Ptx.State) (name : String) (t : Ir.Ty) (v : Ir.Val) : Prop :=
  ∃ raw : Ir.Raw, v = T.load t raw ∧ ∀ o n, 0 < n → n ≤ 8 → o + n ≤ (T.lay t).size → PartIn s name o n (BitVec.ofNat 64 (raw.nat o n))

structure Launch (c : Cx) (ps : List (Ir.Vid × Ir.Ty)) (as : List Ir.Val) (ρ : Rho) (s : Ptx.State) : Prop where
  fn : s.fn = c.fn
  pc : s.pc = 0
  callers : s.callers = []
  sreg : Fixed ρ s
  args : ∀ (i x t : Nat) (v : Ir.Val) (p : Ptx.ParamDecl), ps[i]? = some (x, t) → as[i]? = some v → c.fn.head.params[i]? = some p →
    Sized c.K.T t p → ArgIn c.K.T s p.name t v
  err : ∀ p, c.fn.head.params[ps.length]? = some p → Long p → InParam s p.name 8 (ρ.par 0)
  seq : ∀ p, c.fn.head.params[ps.length + 1]? = some p → Long p → InParam s p.name 8 (ρ.par 1)
  pass : ρ.par 0 = 0#64 ∨ (keep 32 (ρ.par 1) ≠ 0xffffffff#64 ∧
    (keep 32 (ρ.par 2) = 0xffffffff#64 ∨ keep 32 (ρ.par 2) = keep 32 (ρ.par 1)))

theorem ldp_step {o : Option Ptx.Order} {mt : Ptx.Ty} {d : Reg} {n : String} {v : BitVec 64} (h : InParam s n mt.bytes v) :
    Ptx.run e s (.ld o .param mt [d] ⟨.sym n, 0⟩) = .next (s.setReg d (mt.ext v)).advance := by
  obtain ⟨M, h1, h2⟩ := h
  simp only [Ptx.run, Ptx.execLd, Ptx.place]
  simp [Ptx.Place.mem, h1, Ptx.Place.addr, Ptx.loads, h2, Ptx.setRegs]

theorem Lite.par {name : String} {x : E} {v : BitVec 64} (h : Lite c ρ s y) (k : c.par y name x = some z) (hx : v = x.eval ρ)
    (hv : InParam s name 8 v) : ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t := by
  unfold Cx.par at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i o d n hb
    split at k
    · rename_i hc
      obtain ⟨_, rfl, c3, c4⟩ := hc
      cases k
      have hv' : InParam u n (Ptx.Ty.bytes .u64) v := by unfold InParam; rw [u3.param]; exact hv
      have st : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb c4).trans (ldp_step hv')
      refine ⟨_, u1.trans (.one st), u2.same (same_set _ _ _) (Holds.set u2.holds ?_), u3.trans (same_set _ _ _)⟩
      rw [c3, ← hx]
      exact (keep_ext .u64 v).trans (keep_top (Nat.le_refl _) v)
    · cases k
  · cases k

theorem guarded_step {g : Ptx.Guard} {i : Instr} {f : Func} {b : Bool} (hf : s.fn = f) (hb : f.body[s.pc]? = some (.instr (some g) i))
    (hg : g.typed = true) (hp : s.pred g.p = some b) : Ptx.step e s = if b != g.neg then Ptx.exec e s i else .next s.advance := by
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf, hb]
  simp only [hg, ite_true, Ptx.withPred, hp]

theorem Lite.out {x : E} (h : Lite c ρ s y) (k : c.out y x = some z) (hx : x.eval ρ = 0#64) :
    ∃ t, Solo e s t ∧ Lite c ρ t z ∧ Same s t := by
  unfold Cx.out at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i g hb
    split at k
    · rename_i hc
      obtain ⟨c1, c2, c3⟩ := hc
      cases k
      have hp := pred_of u2.holds c3
      rw [norm_eq u2.holds.eqs, hx] at hp
      have st := guarded_step (e := e) u2.fn (by rw [u2.holds.pc]; exact hb) c1 hp
      rw [c2] at st
      exact ⟨_, u1.trans (.one st), u2.same (Same.go u _) ⟨congrArg (· + 1) u2.holds.pc, u2.holds.regs, u2.holds.eqs, u2.holds.slots⟩, u3.trans (Same.go u _)⟩
    · cases k
  · cases k

theorem load_broad {t : Ir.Ty} (hb : c.K.broad t = true) (raw : Ir.Raw) : c.K.T.load t raw = .fat (raw.word 0) (raw.word 8) := by
  unfold Kit.broad at hb
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  split at hb
  · rename_i hk
    rw [hk]
    simp only [hb, ite_true, Nat.zero_add]
  · rename_i hk
    rw [hk]
    simp only [hb, ite_true, Nat.zero_add]
  · cases hb

theorem Lite.wide {x t : Nat} {p : Ptx.ParamDecl} (h : Lite c ρ s y) (k : c.wide y x p = some z) (R : Room c.fn s) (hb : c.K.broad t = true)
    (hz : (c.K.T.lay t).size = 16) (hv : ArgIn c.K.T s p.name t (ρ.env.val x)) : ∃ u, Solo e s u ∧ Lite c ρ u z ∧ Same s u := by
  unfold Cx.wide at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨raw, r1, r2⟩ := hv
  rw [load_broad hb] at r1
  have p1 : PartIn s p.name 0 8 ((E.v x 64).eval ρ) := by
    show PartIn s p.name 0 8 (keep 64 (wordOf (ρ.env.val x)))
    rw [r1]
    show PartIn s p.name 0 8 (keep 64 (raw.word 0))
    rw [keep_top (Nat.le_refl _)]
    exact r2 0 8 (by decide) (by decide) (by omega)
  obtain ⟨u, u1, u2, u3, u4⟩ := h.spill (e := e) hw R (by decide) (by decide) p1
  have p2 : PartIn u p.name 8 8 ((E.hi x).eval ρ) := by
    show PartIn u p.name 8 8 (highOf (ρ.env.val x))
    rw [r1]
    unfold PartIn; rw [u3.param]
    exact r2 8 8 (by decide) (by decide) (by omega)
  obtain ⟨v, v1, v2, v3, _⟩ := u2.spill (e := e) k u4 (by decide) (by decide) p2
  exact ⟨v, u1.trans v1, v2, u3.trans v3⟩

theorem Lite.arg {x t : Nat} {p : Ptx.ParamDecl} (h : Lite c ρ s y) (k : c.arg y x t p = some z)
    (R : Room c.fn s) (hv : ArgIn c.K.T s p.name t (ρ.env.val x)) : ∃ u, Solo e s u ∧ Lite c ρ u z ∧ Same s u := by
  unfold Cx.arg at k
  split at k
  · rename_i hb
    split at k
    · rename_i hz
      exact h.wide k R hb hz hv
    · cases k
  split at k
  · obtain ⟨raw, _, r2⟩ := hv
    exact h.skips k R fun o n a b c => ⟨_, r2 o n a b c⟩
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  obtain ⟨raw, r1, r2⟩ := hv
  split at k
  · rename_i o mt d n hb
    split at k
    · rename_i hc
      obtain ⟨_, rfl, _, c5⟩ := hc
      have hin : ∀ K, c.memKind t mt = some K → InParam u p.name mt.bytes (BitVec.ofNat 64 (raw.nat 0 mt.bytes)) := fun K hk => by
        have hs := kind_size hk
        have hp : 0 < mt.bytes ∧ mt.bytes ≤ 8 := by cases mt <;> simp [Ptx.Ty.bytes, Ptx.Ty.bits] <;> cases hk
        have h3 := r2 0 mt.bytes hp.1 hp.2 (by rw [hs]; omega)
        unfold InParam; rw [u3.param]; exact h3
      split at k
      · rename_i n hk
        split at k
        · rename_i hd
          cases k
          have st : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb c5).trans (ldp_step (hin _ hk))
          refine ⟨_, u1.trans (.one st), u2.same (same_set _ _ _) (Holds.set u2.holds ?_), u3.trans (same_set _ _ _)⟩
          rw [hd, load_num hk raw]
          show _ = keep n (wordOf (ρ.env.val x))
          rw [r1]
        · cases k
      · rename_i hk
        split at k
        · rename_i q d' hb2
          split at k
          · rename_i hd
            obtain ⟨rfl, hd1, hd2, hd3⟩ := hd
            cases k
            have hin := hin _ hk
            obtain ⟨rfl, hv⟩ := load_flag hk raw
            have s1 : Ptx.step e u = _ := (step_at u2.fn u2.holds.pc hb c5).trans (ldp_step hin)
            have hn : raw.nat 0 (Ptx.Ty.bytes .u8) = (raw 0).toNat := nat_one _
            rw [hn] at s1
            generalize hby : raw 0 = by0 at *
            generalize hu' : (u.setReg d' (Ptx.Ty.ext .u8 (BitVec.ofNat 64 by0.toNat))).advance = u' at *
            have hpc : u'.pc = w.pc + 1 := by rw [← hu']; exact congrArg (· + 1) u2.holds.pc
            have hh : Holds ρ u' { w with regs := w.regs.filter (·.1 != d'), pc := w.pc + 1 } := by
              refine ⟨hpc, fun r2 e2 hr2 => ?_, u2.holds.eqs, by rw [← hu']; exact u2.holds.slots⟩
              simp only [List.mem_filter, bne_iff_ne, ne_eq] at hr2
              rw [← hu']
              show (u.setReg _ _).reg r2 = _
              rw [Ptx.State.reg_setReg_other _ _ _ _ hr2.2]
              exact u2.holds.regs _ _ hr2.1
            have hsm : Same u u' := by rw [← hu']; exact same_set _ _ _
            have h2 := u2.same hsm hh
            have hreg' : u'.reg d' = some (BitVec.ofNat 64 by0.toNat) := by
              rw [← hu']
              show (u.setReg _ _).reg d' = _
              rw [Ptx.State.reg_setReg, hd1]
              exact congrArg some (flag_reg by0)
            have s2 := flag_run (e := e) h2.fn hpc hb2 hd3 hreg'
            refine ⟨_, u1.trans (.next s1 (.one s2)), h2.same (same_set _ _ _) (Holds.set h2.holds ?_), u3.trans (hsm.trans (same_set _ _ _))⟩
            show _ = keep 1 (wordOf (ρ.env.val x))
            rw [r1, hv, hd2]
            cases (by0 != 0) <;> rfl
          · cases k
        · cases k
      · cases k
    · cases k
  · cases k

theorem ArgIn.same {T : Ir.Types} {n : String} {ty : Ir.Ty} {v : Ir.Val} (h : ArgIn T s n ty v) (k : t.param = s.param) : ArgIn T t n ty v := by
  obtain ⟨raw, h1, h2⟩ := h
  exact ⟨raw, h1, fun o n a b c => by unfold PartIn; rw [k]; exact h2 o n a b c⟩

theorem Lite.args : ∀ {ps : List (Ir.Vid × Ir.Ty)} {ds : List Ptx.ParamDecl} {s : Ptx.State} {y : Sy}, Lite c ρ s y → c.args ps ds y = some z → Room c.fn s →
    (∀ (i x t : Nat) (p : Ptx.ParamDecl), ps[i]? = some (x, t) → ds[i]? = some p → Sized c.K.T t p → ArgIn c.K.T s p.name t (ρ.env.val x)) →
    ∃ u, Solo e s u ∧ Lite c ρ u z ∧ Same s u
  | [], _, s, y, h, k, _, _ => by
    simp only [Cx.args, Option.some.injEq] at k
    exact ⟨s, .here s, k ▸ h, .refl s⟩
  | (x, t) :: ps, p :: ds, s, y, h, k, R, hv => by
    unfold Cx.args at k
    split at k
    · rename_i hz
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
      obtain ⟨w, hw, k⟩ := k
      obtain ⟨u, u1, u2, u3⟩ := h.arg (e := e) hw R (hv 0 x t p rfl rfl hz)
      obtain ⟨v, v1, v2, v3⟩ := Lite.args u2 k (R.mapped u3.locals u3.loc) fun i x' t' p' h1 h2 h3 => (hv (i + 1) x' t' p' h1 h2 h3).same u3.param
      exact ⟨v, u1.trans v1, v2, u3.trans v3⟩
    · cases k
  | _ :: _, [], _, _, _, k, _, _ => by cases k

theorem Lite.gate {ps : List (Ir.Vid × Ir.Ty)} {as : List Ir.Val} {pc : Nat} (L : Launch c ps as ρ s) (k : c.gate ps.length = some pc)
    (R : ρ.par 0 ≠ 0#64 → Rec ρ s.glob) :
    ∃ t, Solo e s t ∧ Lite c ρ t ⟨pc, [(c.err, .par 0), (c.seq, seqE)], [], []⟩ ∧ Same s t := by
  unfold Cx.gate at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at k
  obtain ⟨a, b, hn, y1, k1, y2, k2, t1, y3, k3, y4, k4, y5, k5, t2, y6, k6, t3, y7, k7, k⟩ := k
  unfold Cx.names at hn
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hn
  obtain ⟨p1, hp1, p2, hp2, hn⟩ := hn
  split at hn
  · rename_i hw
    cases hn
    split at k
    · rename_i hc
      obtain ⟨c1, c2, c3, c4, c5⟩ := hc
      cases k
      have shut : ∀ {u : Ptx.State} {w : Sy}, Lite c ρ u w → c.record w = true → w.pc = t1.pc → Same s u →
          Lite c ρ u ⟨t1.pc, [(c.err, .par 0), (c.seq, seqE)], [], []⟩ := fun {u w} h hr hp _ => by
        unfold Cx.record at hr
        rw [Bool.and_eq_true] at hr
        refine ⟨h.fn, h.fixed, h.holds.pc.trans hp, fun r x hx => ?_, fun a b hab => (by cases hab), fun a b hab => by cases hab⟩
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact holds_reg h.holds hr.1
        · exact holds_reg h.holds hr.2
      have h0 : Lite c ρ s ⟨0, [], [], []⟩ := ⟨L.fn, L.sreg, ⟨L.pc, fun r x hx => (List.not_mem_nil hx).elim, fun a b hab => (List.not_mem_nil hab).elim, fun a b hab => (List.not_mem_nil hab).elim⟩⟩
      obtain ⟨u1, a1, b1, d1⟩ := h0.par (e := e) k1 rfl (L.err p1 hp1 hw.2.2.2.1)
      obtain ⟨u2, a2, b2, d2⟩ := b1.par (e := e) k2 (v := ρ.par 1) rfl (by
        obtain ⟨Q, q1, q2⟩ := L.seq p2 hp2 hw.2.2.2.2
        exact ⟨Q, by rw [d1.param]; exact q1, q2⟩)
      obtain ⟨u3, a3, b3, d3⟩ := b2.branch (e := e) k3
      have d13 := d1.trans (d2.trans d3)
      have a13 := a1.trans (a2.trans a3)
      have hz : (E.eval ρ (.cmp .eq 64 (.par 0) (.k 0#64)) = 0#64) ↔ ρ.par 0 ≠ 0#64 := by
        show bit (keep 64 (ρ.par 0) == keep 64 0#64) = 0#64 ↔ _
        rw [keep_top (Nat.le_refl _), keep_top (Nat.le_refl _), bit_zero]
        simp
      by_cases he : ρ.par 0 = 0#64
      · rw [ite_eq_right (fun hc => hz.mp hc he)] at b3
        exact ⟨u3, a13, shut b3 c3 rfl d13, d13⟩
      · rw [ite_eq_left (hz.mpr he)] at b3
        have R := R he
        obtain ⟨g1, g2⟩ := L.pass.resolve_left he
        have eq32 : ∀ a b : E, (E.eval ρ (.cmp .eq 32 a b) = 0#64) ↔ keep 32 (a.eval ρ) ≠ keep 32 (b.eval ρ) := fun a b => by
          show bit (keep 32 (a.eval ρ) == keep 32 (b.eval ρ)) = 0#64 ↔ _
          rw [bit_zero]; simp
        obtain ⟨u4, a4, b4, d4⟩ := b3.out (e := e) k4 ((eq32 _ _).mpr (by
          show keep 32 (keep 32 (ρ.par 1)) ≠ 0xffffffff#64
          rw [keep_self]; exact g1))
        have d14 := d13.trans d4
        have al4 : (ρ.par 0 + BitVec.ofNat 64 8).toNat % 4 = 0 := by
          have := R.aligned; have := R.room
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        obtain ⟨u5, a5, b5, d5⟩ := b4.ldg (e := e) k5 (v := ρ.par 2) rfl al4 (by rw [d14.glob]; exact R.seen)
        obtain ⟨u6, a6, b6, d6⟩ := b5.branch (e := e) k6
        have d16 := d14.trans (d5.trans d6)
        have a16 := a13.trans (a4.trans (a5.trans a6))
        have f1 : E.eval ρ (.cmp .eq 32 flagE (.k 0xffffffff#64)) = 0#64 ↔ keep 32 (ρ.par 2) ≠ 0xffffffff#64 :=
          (eq32 _ _).trans (by
            show keep 32 (keep 32 (ρ.par 2)) ≠ 0xffffffff#64 ↔ _
            rw [keep_self])
        by_cases hf : keep 32 (ρ.par 2) = 0xffffffff#64
        · rw [ite_eq_right (fun hc => f1.mp hc hf)] at b6
          exact ⟨u6, a16, shut b6 c4 c1 d16, d16⟩
        · rw [ite_eq_left (f1.mpr hf)] at b6
          obtain ⟨u7, a7, b7, d7⟩ := b6.branch (e := e) k7
          have g3 := g2.resolve_left hf
          have f2 : E.eval ρ (.cmp .eq 32 flagE seqE) ≠ 0#64 := fun hc => (eq32 _ _).mp hc (by
            show keep 32 (keep 32 (ρ.par 2)) = keep 32 (keep 32 (ρ.par 1))
            rw [keep_self, keep_self]; exact g3)
          rw [ite_eq_right f2] at b7
          exact ⟨u7, a16.trans a7, shut b7 c5 c2 (d16.trans d7), d16.trans d7⟩
    · cases k
  · cases hn

theorem Lite.clear {b : BitVec 64} (h : Lite c ρ s y) (k : c.clear y = some z) (S : Shared e s b) :
    ∃ t g, Solo e s t ∧ Lite c ρ t z ∧ Same { s with shr := g } t ∧ Shared e t b := by
  unfold Cx.clear at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at k
  obtain ⟨w, hw, k⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := h.go (e := e) hw
  split at k
  · rename_i g o n q hb
    split at k
    · rename_i hc
      obtain ⟨rfl, c2, c3, c4, rfl, c6, c7⟩ := hc
      simp only [Option.bind_eq_some_iff] at k
      obtain ⟨w2, hw2, k⟩ := k
      split at k
      · rename_i hbar
        cases k
        have hp := pred_of u2.holds c4
        have st := guarded_step (e := e) u2.fn (by rw [u2.holds.pc]; exact hb) c2 hp
        rw [c3] at st
        have S' := S.same (t := u) u3.locals u3.shr
        obtain ⟨v, hv⟩ := S'.word
        have fits := load_fits _ _ hv
        have hq : u.reg q = some 0#64 := holds_reg u2.holds c6
        have h0 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero _
        have hs := S'.sym
        have ha := S'.aligned
        have hst : u.shr.store b 4 0#64 = some (u.shr.put b 4 0#64) := by
          unfold Ptx.Mem.store; rw [ite_eq_left fits]
        have ex : Ptx.exec e u (.st none .shared .u32 ⟨.sym flagName, 0⟩ [.reg q]) =
            .next (Ptx.State.advance { u with shr := u.shr.put b 4 0#64 }) := by
          unfold Ptx.exec
          rw [ite_eq_left c7]
          simp only [Ptx.run, Ptx.execSt, Ptx.opnds, Ptx.State.opnd, hq, Ptx.place, Ptx.State.base, hs, List.length_cons, List.length_nil, h0,
            Ptx.aligned, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          simp [ha, Ptx.Ty.bytes, Ptx.Ty.bits, Ptx.Place.mem, Ptx.State.space, Ptx.Place.addr, Ptx.stores, hst, Ptx.Place.write, Ptx.State.setSpace]
        rw [ex] at st
        have next : ∃ u' g', Ptx.step e u = .next u' ∧ Same { u with shr := g' } u' ∧ u'.pc = u.pc + 1 ∧ ((∀ r, u'.reg r = u.reg r) ∧ u'.loc = u.loc) ∧
            Shared e u' b := by
          by_cases hb : (E.eval ρ firstE != 0#64) = true
          · rw [hb] at st
            refine ⟨_, u.shr.put b 4 0#64, st, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨fun r => rfl, rfl⟩, S'.sym, S'.aligned, keep (8 * 4) 0#64, ?_⟩
            exact Ptx.Mem.load_put _ _ _ _ (by decide) fits
          · have hb : (E.eval ρ firstE != 0#64) = false := by simpa using hb
            rw [hb] at st
            exact ⟨_, u.shr, st, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨fun r => rfl, rfl⟩, S'.sym, S'.aligned, v, hv⟩
        obtain ⟨u', g', n1, n2, n3, ⟨n4, n6⟩, n5⟩ := next
        have hl : Lite c ρ u' { w with pc := w.pc + 1 } := by
          refine ⟨n2.fn.trans u2.fn, ?_, n3.trans (congrArg (· + 1) u2.holds.pc), fun r x hx => ?_, u2.holds.eqs, fun q x hx => ?_⟩
          · intro r hr; rw [n2.sreg]; exact u2.fixed r hr
          · rw [n4]; exact u2.holds.regs r x hx
          · obtain ⟨a, a1, a2, a3⟩ := u2.holds.slots q x hx
            exact ⟨a, by rw [n2.locals]; exact a1, a2, by rw [n6]; exact a3⟩
        obtain ⟨v1, a1, a2, a3⟩ := hl.go (e := e) hw2
        have stb : Ptx.step e v1 = .ask (.barSync 0#32 none) v1 :=
          (step_at a2.fn a2.holds.pc hbar rfl).trans rfl
        have al : alone (.barSync 0#32 none) v1 = some v1.advance := rfl
        have hg := Same.go v1 (v1.pc + 1)
        refine ⟨v1.advance, g', u1.trans (.next n1 (a1.trans (.ask stb al (.here _)))),
          a2.same hg ⟨congrArg (· + 1) a2.holds.pc, a2.holds.regs, a2.holds.eqs, a2.holds.slots⟩, ?_, n5.same (a3.trans hg).locals (a3.trans hg).shr⟩
        have a4 := n2.trans (a3.trans hg)
        exact ⟨a4.fn.trans u3.fn, a4.glob.trans u3.glob, a4.shr, a4.param.trans u3.param, a4.locals.trans u3.locals, a4.loc.trans u3.loc,
          a4.sreg.trans u3.sreg, a4.callers.trans u3.callers⟩
      · cases k
    · cases k
  · cases k

theorem Lite.start {b0 : Ir.Block} {as : List Ir.Val} {shared : Bool} {b : BitVec 64} (L : Launch c b0.params as ρ s) (k : c.open_ b0 shared = true)
    (R : ρ.par 0 ≠ 0#64 → Rec ρ s.glob) (S : shared = true → Shared e s b) (Q : Room c.fn s)
    (hv : ∀ (i x t : Nat) (p : Ptx.ParamDecl), b0.params[i]? = some (x, t) → c.fn.head.params[i]? = some p → Sized c.K.T t p → ArgIn c.K.T s p.name t (ρ.env.val x)) :
    ∃ t g z, Solo e s t ∧ Lite c ρ t z ∧ Same { s with shr := g } t ∧ (shared = true → Shared e t b) ∧ c.start 0 = some z.pc ∧
      z.slots = c.slots ∧ ∀ p ∈ c.inv 0, z.holds p.1 p.2 = true := by
  unfold Cx.open_ at k
  rw [beq_iff_eq] at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
  obtain ⟨pc, k1, y1, k2, y2, k3, y3, k4, ⟨k5, k7⟩, k6⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := Lite.gate (e := e) L k1 R
  have mid : ∃ t g, Solo e s t ∧ Lite c ρ t y1 ∧ Same { s with shr := g } t ∧ (shared = true → Shared e t b) := by
    unfold Cx.mayClear at k2
    cases shared
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at k2
      subst k2
      exact ⟨u, s.shr, u1, u2, u3, fun h => by cases h⟩
    · simp only [ite_true] at k2
      obtain ⟨t, g, t1, t2, t3, t4⟩ := u2.clear (e := e) k2 ((S rfl).same u3.locals u3.shr)
      exact ⟨t, g, u1.trans t1, t2, ⟨t3.fn.trans u3.fn, t3.glob.trans u3.glob, t3.shr, t3.param.trans u3.param, t3.locals.trans u3.locals, t3.loc.trans u3.loc,
        t3.sreg.trans u3.sreg, t3.callers.trans u3.callers⟩, fun _ => t4⟩
  obtain ⟨t, g, t1, t2, t3, t4⟩ := mid
  obtain ⟨v, v1, v2, v3⟩ := t2.args (e := e) k3 (Q.mapped t3.locals t3.loc) fun i x t' p h1 h2 h3 => (hv i x t' p h1 h2 h3).same t3.param
  obtain ⟨w, w1, w2, w3⟩ := v2.go (e := e) k4
  have h := v3.trans w3
  exact ⟨w, g, y3, t1.trans (v1.trans w1), w2, t3.trans h, fun hs => (t4 hs).same h.locals h.shr, k5, of_decide_eq_true k7, k6⟩

theorem scope_step {st : Stmt} (hf : s.fn = c.fn) (hb : c.fn.body[s.pc]? = some st) (h : st = .openScope) : Ptx.step e s = .next s.advance := by
  subst h
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf, hb]

theorem decl_step {p : Ptx.ParamDecl} (hf : s.fn = c.fn) (hb : c.fn.body[s.pc]? = some (.param p)) :
    Ptx.step e s = .next (s.setParam p.name (Ptx.Mem.fresh p.bytes)).advance := by
  unfold Ptx.step Ptx.State.fetch Ptx.Func.fetch
  rw [hf, hb]

theorem word_in (v : BitVec 64) (h : v.toNat < 2 ^ 32) :
    ∃ M, (Ptx.Mem.fresh 4).store 0#64 4 v = some M ∧ M.load 0#64 4 = some v := by
  have hf : (Ptx.Mem.fresh 4).fits 0#64 4 = true := by decide
  have hs : (Ptx.Mem.fresh 4).store 0#64 4 v = some ((Ptx.Mem.fresh 4).put 0#64 4 v) := by unfold Ptx.Mem.store; rw [ite_eq_left hf]
  refine ⟨_, hs, (Ptx.Mem.load_store (by decide) hs).trans (congrArg some ?_)⟩
  apply BitVec.eq_of_toNat_eq
  unfold keep
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  omega

theorem tell_run {trap : String} {pc code : Nat} (h : Lite c ρ s y) (hp : y.pc = pc) (k : c.tell trap pc code = true) :
    ∃ t p q, Solo e s t ∧ Ptx.step e t = .ask (.call trap [p, q] none) t ∧ t.glob = s.glob ∧ t.callers = s.callers ∧
      InParam t p 4 (BitVec.ofNat 64 (code % 16)) ∧ InParam t q 4 (BitVec.ofNat 64 (code / 16)) := by
  unfold Cx.tell at k
  split at k
  · cases k
  rename_i z hz
  have h0 : Lite c ρ s ⟨pc, [], [], []⟩ := ⟨h.fn, h.fixed, ⟨h.holds.pc.trans hp, fun _ _ hr => (List.not_mem_nil hr).elim, fun _ _ hr => (List.not_mem_nil hr).elim, fun _ _ hr => (List.not_mem_nil hr).elim⟩⟩
  obtain ⟨u, u1, u2, u3⟩ := Lite.go (c := c.free) (e := e) ⟨h0.fn, h0.fixed, h0.holds⟩ hz
  have hfn : u.fn = c.fn := u2.fn
  have hpc : u.pc = z.pc := u2.holds.pc
  split at k
  · rename_i p q a rk b rs f a' b' b0 b1 b2 b3 b4 b5
    simp only [decide_eq_true_eq] at k
    obtain ⟨rfl, rfl, hne, hp4, hq4, rfl, rfl, rfl, t1, t2, hk, hs, hlt⟩ := k
    have rk1 := holds_reg u2.holds hk
    have rs1 := holds_reg u2.holds hs
    simp only [E.eval] at rk1 rs1
    obtain ⟨M1, m1, m2⟩ := word_in (BitVec.ofNat 64 (code % 16)) (by rw [BitVec.toNat_ofNat]; omega)
    obtain ⟨M2, m3, m4⟩ := word_in (BitVec.ofNat 64 (code / 16)) (by rw [BitVec.toNat_ofNat]; omega)
    have s0 : Ptx.step e u = _ := scope_step (c := c) hfn (by rw [hpc]; exact b0) rfl
    generalize hu1 : u.advance = v1 at s0
    have p1 : v1.pc = z.pc + 1 := by rw [← hu1]; exact congrArg (· + 1) hpc
    have f1 : v1.fn = c.fn := by rw [← hu1]; exact hfn
    have s1 : Ptx.step e v1 = _ := decl_step (c := c) f1 (by rw [p1]; exact b1)
    generalize hu2 : (v1.setParam p.name (Ptx.Mem.fresh p.bytes)).advance = v2 at s1
    have p2 : v2.pc = z.pc + 2 := by rw [← hu2]; exact congrArg (· + 1) p1
    have f2 : v2.fn = c.fn := by rw [← hu2]; exact f1
    have s2 : Ptx.step e v2 = _ := decl_step (c := c) f2 (by rw [p2]; exact b2)
    generalize hu3 : (v2.setParam q.name (Ptx.Mem.fresh q.bytes)).advance = v3 at s2
    have p3 : v3.pc = z.pc + 3 := by rw [← hu3]; exact congrArg (· + 1) p2
    have f3 : v3.fn = c.fn := by rw [← hu3]; exact f2
    have r3 : ∀ r, v3.reg r = u.reg r := fun r => by rw [← hu3, ← hu2, ← hu1]; rfl
    have q3a : v3.param p.name = some (Ptx.Mem.fresh 4) := by
      rw [← hu3, ← hu2]
      simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam, hne, hp4]
    have q3b : v3.param q.name = some (Ptx.Mem.fresh 4) := by
      rw [← hu3]
      simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam, hq4]
    have s3 : Ptx.step e v3 = _ := (step_at f3 p3 b3 t1).trans (stp_step ((r3 _).trans rk1) q3a m1)
    generalize hu4 : (v3.setParam p.name M1).advance = v4 at s3
    have p4 : v4.pc = z.pc + 4 := by rw [← hu4]; exact congrArg (· + 1) p3
    have f4 : v4.fn = c.fn := by rw [← hu4]; exact f3
    have r4 : ∀ r, v4.reg r = u.reg r := fun r => by rw [← hu4]; exact r3 r
    have q4a : v4.param p.name = some M1 := by
      rw [← hu4]
      simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam]
    have q4b : v4.param q.name = some (Ptx.Mem.fresh 4) := by
      rw [← hu4]
      simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam, Ne.symm hne]
      exact q3b
    have s4 : Ptx.step e v4 = _ := (step_at f4 p4 b4 t2).trans (stp_step ((r4 _).trans rs1) q4b m3)
    generalize hu5 : (v4.setParam q.name M2).advance = v5 at s4
    have p5 : v5.pc = z.pc + 5 := by rw [← hu5]; exact congrArg (· + 1) p4
    have f5 : v5.fn = c.fn := by rw [← hu5]; exact f4
    have q5a : v5.param p.name = some M1 := by
      rw [← hu5]
      simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam, hne]
      exact q4a
    have q5b : v5.param q.name = some M2 := by
      rw [← hu5]
      simp [Ptx.State.advance, Ptx.State.goto, Ptx.State.setParam]
    have s5 : Ptx.step e v5 = _ := (step_at f5 p5 b5 rfl).trans rfl
    refine ⟨v5, p.name, q.name, u1.trans (.next s0 (.next s1 (.next s2 (.next s3 (.one s4))))), s5, ?_, ?_, ⟨M1, q5a, m2⟩, ⟨M2, q5b, m4⟩⟩
    · rw [← hu5, ← hu4, ← hu3, ← hu2, ← hu1]; exact u3.glob
    · rw [← hu5, ← hu4, ← hu3, ← hu2, ← hu1]; exact u3.callers
  · cases k

theorem enter_run {b0 : Ir.Block} (h : Lite c ρ s ⟨0, [], [], []⟩) (k : c.enter b0 = true) (Q : Room c.fn s)
    (hv : ∀ (i x t : Nat) (p : Ptx.ParamDecl), b0.params[i]? = some (x, t) → c.fn.head.params[i]? = some p → Sized c.K.T t p → ArgIn c.K.T s p.name t (ρ.env.val x)) :
    ∃ u z, Solo e s u ∧ Lite c ρ u z ∧ Same s u ∧ c.start 0 = some z.pc ∧ z.slots = c.slots ∧ ∀ p ∈ c.inv 0, z.holds p.1 p.2 = true := by
  unfold Cx.enter at k
  rw [beq_iff_eq] at k
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at k
  obtain ⟨y1, h1, y2, h2, ⟨⟨_, h3⟩, h5⟩, h4⟩ := k
  obtain ⟨u, u1, u2, u3⟩ := Lite.args (e := e) h h1 Q hv
  obtain ⟨v, v1, v2, v3⟩ := u2.go (e := e) h2
  exact ⟨v, y2, u1.trans v1, v2, u3.trans v3, h3, of_decide_eq_true h5, h4⟩

end PtxLeaf
