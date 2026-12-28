import PtxLeaf.Lite
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

variable {ρ : Rho} {c : Cx} {s t : Ptx.State} {y z : Sy} {e : Ptx.Env}

theorem load_congr {g g' : Ptx.Mem} (n : Nat) : ∀ {a : BitVec 64}, g.mapped = g'.mapped →
    (∀ k, k < n → g.byte (a + BitVec.ofNat 64 k) = g'.byte (a + BitVec.ofNat 64 k)) → g.load a n = g'.load a n := by
  induction n with
  | zero => intro a _ _; rfl
  | succ n ih =>
    intro a hm hb
    have h0 := hb 0 (Nat.succ_pos n)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    unfold Ptx.Mem.load
    rw [ih hm (fun k hk => by rw [add_shift]; exact hb (k + 1) (Nat.succ_lt_succ hk))]
    unfold Ptx.Mem.get
    rw [hm, h0]

structure Rec (ρ : Rho) (g : Ptx.Mem) : Prop where
  aligned : (ρ.par 0).toNat % 8 = 0
  room : (ρ.par 0).toNat + 12 ≤ 2 ^ 64
  word : g.load (ρ.par 0) 8 = some (ρ.par 3)
  seen : g.load (ρ.par 0 + 8#64) 4 = some (ρ.par 2)
  apart : ∀ k, k < 12 → ¬∃ r ∈ ρ.live, r.has (ρ.par 0 + BitVec.ofNat 64 k) 1 = true

inductive Told (g g' : Ptx.Mem) (err seq cur key : BitVec 64) : Prop
  | none : err = 0#64 → g' = g → Told g g' err seq cur key
  | late : err ≠ 0#64 → cur.toNat < key.toNat → g' = g → Told g g' err seq cur key
  | said : err ≠ 0#64 → key.toNat ≤ cur.toNat → g'.load err 8 = some key → g'.load (err + 8#64) 4 = some (keep 32 seq) →
      g'.mapped = g.mapped → (∀ a, (∀ k, k < 12 → a ≠ err + BitVec.ofNat 64 k) → g'.byte a = g.byte a) → Told g g' err seq cur key

theorem Rec.word_now {g0 g : Ptx.Mem} {m : Ir.Mem} (R : Rec ρ g0) (h : MemRel g0 m g) (hl : m.live = ρ.live) :
    g.load (ρ.par 0) 8 = some (ρ.par 3) := by
  rw [← R.word]
  refine load_congr 8 h.mapped fun k hk => h.outside _ ?_
  unfold Cover; rw [hl]; exact R.apart k (by omega)

theorem Rec.seen_now {g0 g : Ptx.Mem} {m : Ir.Mem} (R : Rec ρ g0) (h : MemRel g0 m g) (hl : m.live = ρ.live) :
    g.load (ρ.par 0 + 8#64) 4 = some (ρ.par 2) := by
  rw [← R.seen]
  refine load_congr 4 h.mapped fun k hk => h.outside _ ?_
  have : ρ.par 0 + 8#64 + BitVec.ofNat 64 k = ρ.par 0 + BitVec.ofNat 64 (8 + k) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold Cover; rw [hl, this]; exact R.apart (8 + k) (by omega)

theorem cold_run {m : Ir.Mem} {g0 : Ptx.Mem} {b : BitVec 64} {pc code : Nat} (h : Lite c ρ s y) (hr : c.record y = true) (hp : y.pc = pc)
    (k : c.cold pc code = true) (hm : MemRel g0 m s.glob) (hl : m.live = ρ.live) (R : ρ.par 0 ≠ 0#64 → Rec ρ g0) (S : Shared e s b) :
    code < 2 ^ 24 ∧ ∃ u, Solo e s u ∧ Ptx.step e u = .exit u ∧
      Told s.glob u.glob (ρ.par 0) (ρ.par 1) (ρ.par 3) ((keyE code).eval ρ) ∧ u.shr.load b 4 = some 1#64 := by
  unfold Cx.cold at k
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  refine ⟨k.1, ?_⟩
  have k := k.2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Bool.and_eq_true, Prod.exists] at k
  obtain ⟨a1, y1, k1, y2, k2, a2, y3, k3, y4, k4, y5, k5, ⟨e1, e2⟩, e3⟩ := k
  unfold Cx.record at hr
  rw [Bool.and_eq_true] at hr
  have h0 : Lite c.free ρ s ⟨pc, [(c.err, .par 0), (c.seq, seqE)], [], []⟩ := by
    refine ⟨h.fn, h.fixed, h.holds.pc.trans hp, fun r x hx => ?_, fun a b hab => (by cases hab), fun a b hab => by cases hab⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact holds_reg h.holds hr.1
    · exact holds_reg h.holds hr.2
  obtain ⟨u1, p1, q1, w1⟩ := h0.branch (e := e) k1
  have hz : (E.eval ρ (.cmp .eq 64 (.par 0) (.k 0#64)) = 0#64) ↔ ρ.par 0 ≠ 0#64 := by
    show bit (keep 64 (ρ.par 0) == keep 64 0#64) = 0#64 ↔ _
    rw [keep_top (Nat.le_refl _), keep_top (Nat.le_refl _), bit_zero]
    simp
  by_cases he : ρ.par 0 = 0#64
  · rw [ite_eq_right (fun hc => hz.mp hc he)] at q1
    obtain ⟨u, p2, q2, w2, w3⟩ := q1.leave (e := e) e1 (S.same w1.locals w1.shr)
    exact ⟨u, p1.trans p2, q2, .none he (w2.trans w1.glob), w3⟩
  · rw [ite_eq_left (hz.mpr he)] at q1
    have R := R he
    have hw := R.word_now hm hl
    have hs := R.seen_now hm hl
    have a0 : ρ.par 0 + BitVec.ofNat 64 0 = ρ.par 0 := BitVec.add_zero _
    obtain ⟨u2, p2, q2, w2⟩ := q1.ldg (e := e) k2 (v := ρ.par 3) (keep_top (Nat.le_refl _) _) (by rw [a0]; exact R.aligned) (by
      rw [a0, w1.glob]; exact hw)
    obtain ⟨u3, p3, q3, w3⟩ := q2.branch (e := e) k3
    have w13 := w1.trans (w2.trans w3)
    have hk : (E.eval ρ (.cmp .ltU 64 curE (keyE code)) = 0#64) ↔ ((keyE code).eval ρ).toNat ≤ (ρ.par 3).toNat := by
      show bit ((keep 64 (ρ.par 3)).ult (keep 64 ((keyE code).eval ρ))) = 0#64 ↔ _
      rw [keep_top (Nat.le_refl _), keep_top (Nat.le_refl _), bit_zero]
      simp [BitVec.ult]
    by_cases hlt : ((keyE code).eval ρ).toNat ≤ (ρ.par 3).toNat
    · rw [ite_eq_left (hk.mpr hlt)] at q3
      generalize hkey : (keyE code).eval ρ = key at *
      have f8 := load_fits _ _ hw
      have f4 := load_fits _ _ hs
      have al4 : (ρ.par 0 + BitVec.ofNat 64 8).toNat % 4 = 0 := by
        have := R.aligned; have := R.room
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      obtain ⟨u4, p4, q4, w4⟩ := q3.stg (e := e) (g := s.glob.put (ρ.par 0 + 8#64) 4 (seqE.eval ρ)) k4 al4 (by
        rw [w13.glob]; unfold Ptx.Mem.store; exact ite_eq_left f4)
      have o4 : ∀ a, (∀ k, k < 4 → a ≠ ρ.par 0 + 8#64 + BitVec.ofNat 64 k) → u4.glob.byte a = s.glob.byte a := fun a ha => by
        rw [w4.glob]; exact Ptx.Mem.byte_put_other _ _ _ _ _ ha
      have m4 : u4.glob.mapped = s.glob.mapped := by rw [w4.glob]; exact Ptx.Mem.mapped_put _ _ _ _
      have l4 : u4.glob.load (ρ.par 0) 8 = some (ρ.par 3) := by
        rw [← hw]
        refine load_congr 8 m4 fun k hk => o4 _ fun j hj hc => ?_
        have h1 := congrArg BitVec.toNat hc
        have := R.room
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
        omega
      have hmin : (if (ρ.par 3).toNat ≤ key.toNat then ρ.par 3 else key) = key := by
        split
        · apply BitVec.eq_of_toNat_eq; omega
        · rfl
      obtain ⟨u5, p5, q5, w5⟩ := q4.least (e := e) (g := u4.glob.put (ρ.par 0) 8 key) k5 R.aligned l4 (by
        rw [hkey, hmin]; unfold Ptx.Mem.store; exact ite_eq_left (load_fits _ _ l4))
      obtain ⟨u6, p6, q6, w6, w7⟩ := q5.leave (e := e) e3 (S.same
        (w5.locals.trans (w4.locals.trans w13.locals)) (w5.shr.trans (w4.shr.trans w13.shr)))
      refine ⟨u6, p1.trans (p2.trans (p3.trans (p4.trans (p5.trans p6)))), q6, .said he hlt ?_ ?_ ?_ ?_, w7⟩
      · rw [w6, w5.glob]
        show (u4.glob.put (ρ.par 0) 8 key).load (ρ.par 0) 8 = _
        rw [Ptx.Mem.load_put _ _ _ _ (by decide) (load_fits _ _ l4)]
        exact congrArg some (keep_top (Nat.le_refl _) _)
      · rw [w6, w5.glob]
        have : (u4.glob.put (ρ.par 0) 8 key).load (ρ.par 0 + 8#64) 4 = u4.glob.load (ρ.par 0 + 8#64) 4 := by
          refine load_congr 4 (Ptx.Mem.mapped_put _ _ _ _) fun k hk => Ptx.Mem.byte_put_other _ _ _ _ _ fun j hj hc => ?_
          have h1 := congrArg BitVec.toNat hc
          have := R.room
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
          omega
        refine this.trans ?_
        rw [w4.glob]
        show (s.glob.put (ρ.par 0 + 8#64) 4 (seqE.eval ρ)).load _ 4 = _
        rw [Ptx.Mem.load_put _ _ _ _ (by decide) f4]
        exact congrArg some (keep_self 32 _)
      · rw [w6, w5.glob]
        exact (Ptx.Mem.mapped_put _ _ _ _).trans m4
      · intro a ha
        rw [w6, w5.glob]
        refine (Ptx.Mem.byte_put_other _ _ _ _ _ fun k hk => ha k (by omega)).trans (o4 a fun k hk => ?_)
        have h1 := ha (8 + k) (by omega)
        have : ρ.par 0 + 8#64 + BitVec.ofNat 64 k = ρ.par 0 + BitVec.ofNat 64 (8 + k) := by
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [this]; exact h1
    · rw [ite_eq_right (fun hc => hlt (hk.mp hc))] at q3
      obtain ⟨u, p4, q4, w4, w5⟩ := q3.leave (e := e) e2 (S.same w13.locals w13.shr)
      exact ⟨u, p1.trans (p2.trans (p3.trans p4)), q4, .late he (Nat.lt_of_not_le hlt) (w4.trans w13.glob), w5⟩

end PtxLeaf
