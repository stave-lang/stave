import A64Run.OutStep

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

section

variable {img : Mem} {u : Fn} {s0 : State} {mj M : Mem}

theorem lent_reads (hl : Lent img s0.sp u.sig.depth M mj) {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u (onMem s0 mj) ρ st m s)
    (x : BitVec 64) (b : BitVec 8) (hx : M x = some b) : s.mem x = some b := by
  have h1 := (hl.off x (by rw [hx]; rfl)).1
  have h2 := (hr.core ρ (Agree.refl _ _)).out x h1
  rw [h2]
  exact hl.sub x b hx

theorem commits_n (st : St) (l : List VI) : st.n ≤ (commits st l).1.n := by
  induction l generalizing st with
  | nil => exact Nat.le_refl _
  | cons v t ih => exact Nat.le_trans (commitSt_n st v) (ih _)

theorem Agree.le {n k : Nat} {ρ' ρ : Env} (h : Agree k ρ' ρ) (hn : n ≤ k) : Agree n ρ' ρ := fun i hi => h i (by omega)

theorem Agree.trans {n : Nat} {ρ'' ρ' ρ : Env} (h : Agree n ρ'' ρ') (h' : Agree n ρ' ρ) : Agree n ρ'' ρ :=
  fun i hi => (h i hi).trans (h' i hi)

def Moved (img : Mem) (u : Fn) (s0 : State) (free : Loose) (mj M : Mem) (ρ : Env) (st : St) (m : Mem) (l : List Move) (st' : St)
    (s' : State) : Prop :=
  ∃ ρ' M' mj' m', (∀ ans hp, runs l ⟨st.n, ρ, M, ans, m, hp⟩ = .ok ⟨st'.n, ρ', M', ans, m', hp⟩) ∧ Rel u (onMem s0 mj') ρ' st' m' s' ∧
    Lent img s0.sp u.sig.depth M' mj' ∧ ∀ W, Same W free M mj M' mj'

def Fails (M : Mem) (ρ : Env) (n : Nat) (l : List Move) : Prop :=
  ∀ ans z hp, ∃ pc, runs l ⟨n, ρ, M, ans, z, hp⟩ = .error (.outside pc)

theorem addr_same {st : St} {ρ : Env} {m : Mem} {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {mw : MemWidth} {addr : AddrMode}
    {a : E} {wb : Option (Reg × E)} (ho : outAddr st mw.scale addr = some (a, wb)) (ρ' : Env) (h : Agree st.n ρ' ρ) :
    ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb := by
  have h1 := (outAddr_ok (hr.core ρ' h) ho).1
  have h2 := (outAddr_ok (hr.core ρ (Agree.refl _ _)) ho).1
  rw [h1] at h2
  injection h2 with h2
  injection h2 with h3 h4
  exact ⟨h3, h4⟩

theorem pair_same {st : St} {ρ : Env} {m : Mem} {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {w : Width} {addr : PairAddrMode}
    {a : E} {wb : Option (Reg × E)} (ho : outPair st w addr = some (a, wb)) (ρ' : Env) (h : Agree st.n ρ' ρ) :
    ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb := by
  have h1 := (outPair_ok (hr.core ρ' h) ho).1
  have h2 := (outPair_ok (hr.core ρ (Agree.refl _ _)) ho).1
  rw [h1] at h2
  injection h2 with h2
  injection h2 with h3 h4
  exact ⟨h3, h4⟩

theorem load_one (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {st : St} {ρ : Env} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) {wb : Option (Reg × E)} {l : Pull} {a : E} {rt : Reg} (pc : Nat)
    (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5) (hs : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb) :
    (∃ x, l.raw s (ev64 ρ a) = some x ∧
      Moved img u s0 free mj M ρ st m ((commits st (wbVI wb)).2 ++ [.load pc l a]) (got (commits st (wbVI wb)).1 rt l.wd)
        ((applyWb s (wbVal ρ wb)).writeGpr rt l.wd x)) ∨
    Fails M ρ st.n ((commits st (wbVI wb)).2 ++ [.load pc l a]) := by
  obtain ⟨ρ1, h1, h2, h3⟩ := commits_ok hr hb fun ρ' h => (hs ρ' h).2
  have h4 := (hs ρ1 h3).1
  cases hg : l.get M (ev64 ρ1 a) with
  | none =>
    right
    intro ans z hp
    refine ⟨pc, ?_⟩
    rw [runs_append, h1]
    simp only [runs, Move.run, hg]
  | some v =>
    left
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    rw [h4] at h5
    refine ⟨x, h5, ρ1.set (commits st (wbVI wb)).1.n (Val.mk l.wd (of64 l.wd x)), M, mj, _, fun ans hp => ?_, got_ok h2 rt l.wd x, hl, fun _ => Same.refl _ _ _⟩
    rw [runs_append, h1]
    simp only [runs, Move.run, hg, h6]
    rfl

theorem load_two (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {st : St} {ρ : Env} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) {wb : Option (Reg × E)} {l : Pull} {a : E} {r1 r2 : Reg} (pc : Nat) (d : BitVec 64)
    (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5) (hs : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb) :
    (∃ x y, l.raw s (ev64 ρ a) = some x ∧ l.raw s (ev64 ρ a + d) = some y ∧
      Moved img u s0 free mj M ρ st m ((commits st (wbVI wb)).2 ++ [.load pc l a, .load pc l (plus a d)])
        (got (got (commits st (wbVI wb)).1 r1 l.wd) r2 l.wd)
        (((applyWb s (wbVal ρ wb)).writeGpr r1 l.wd x).writeGpr r2 l.wd y)) ∨
    Fails M ρ st.n ((commits st (wbVI wb)).2 ++ [.load pc l a, .load pc l (plus a d)]) := by
  obtain ⟨ρ1, h1, h2, h3⟩ := commits_ok hr hb fun ρ' h => (hs ρ' h).2
  have h4 := (hs ρ1 h3).1
  cases hg : l.get M (ev64 ρ1 a) with
  | none =>
    right
    intro ans z hp
    refine ⟨pc, ?_⟩
    rw [runs_append, h1]
    simp only [runs, Move.run, hg]
  | some v =>
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    rw [h4] at h5
    generalize hn : (commits st (wbVI wb)).1.n = n at *
    have h7 : Agree st.n (ρ1.set n (Val.mk l.wd v)) ρ := by
      have hle := commits_n st (wbVI wb)
      rw [hn] at hle
      exact ((Agree.set (Agree.refl _ _)).1.le hle).trans h3
    have h8 : ev64 (ρ1.set n (Val.mk l.wd v)) (plus a d) = (ev64 ρ a : BitVec 64) + d := by
      rw [plus_ev, (hs _ h7).1]
    cases hg2 : l.get M (ev64 (ρ1.set n (Val.mk l.wd v)) (plus a d)) with
    | none =>
      right
      intro ans z hp
      refine ⟨pc, ?_⟩
      rw [runs_append, h1]
      simp only [runs, Move.run, hg, hg2]
    | some v2 =>
      left
      obtain ⟨y, h9, h10⟩ := get_raw hg2 (lent_reads hl hr)
      rw [h8] at h9
      have g1 := got_ok h2 r1 l.wd x
      have g2 := got_ok g1 r2 l.wd y
      refine ⟨x, y, h5, h9, _, M, mj, _, fun ans hp => ?_, g2, hl, fun _ => Same.refl _ _ _⟩
      rw [runs_append, h1]
      simp only [runs, Move.run, hg, hg2, h6, h10, got, hn]

theorem gotD_ok {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (r : Reg) (x : BitVec 64) :
    Rel u s0 (ρ.set st.n (Val.mk .x x)) (gotD st r) m (putD s r x) := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
  obtain ⟨h1, h2⟩ := Agree.set hρ
  refine dreg_write (hr.core ρ' h1) r ?_ _
  show (x.setWidth 128).setWidth 64 = _
  rw [low_up]
  exact (var_ev (w := .x) h2).1

theorem load_oneD (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {st : St} {ρ : Env} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) {wb : Option (Reg × E)} {a : E} {rt : Reg} (pc : Nat)
    (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5) (hs : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb) :
    (∃ x, bits8.raw s (ev64 ρ a) = some x ∧
      Moved img u s0 free mj M ρ st m ((commits st (wbVI wb)).2 ++ [.load pc bits8 a]) (gotD (commits st (wbVI wb)).1 rt)
        (putD (applyWb s (wbVal ρ wb)) rt x)) ∨
    Fails M ρ st.n ((commits st (wbVI wb)).2 ++ [.load pc bits8 a]) := by
  obtain ⟨ρ1, h1, h2, h3⟩ := commits_ok hr hb fun ρ' h => (hs ρ' h).2
  have h4 := (hs ρ1 h3).1
  cases hg : bits8.get M (ev64 ρ1 a) with
  | none =>
    right
    intro ans z hp
    refine ⟨pc, ?_⟩
    rw [runs_append, h1]
    simp only [runs, Move.run, hg]
  | some v =>
    left
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    rw [h4] at h5
    refine ⟨x, h5, ρ1.set (commits st (wbVI wb)).1.n (Val.mk .x x), M, mj, _, fun ans hp => ?_, gotD_ok h2 rt x, hl, fun _ => Same.refl _ _ _⟩
    rw [runs_append, h1]
    simp only [runs, Move.run, hg, ← h6]
    rfl

theorem load_twoD (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {st : St} {ρ : Env} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) {wb : Option (Reg × E)} {a : E} {r1 r2 : Reg} (pc : Nat) (d : BitVec 64)
    (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5) (hs : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb) :
    (∃ x y, bits8.raw s (ev64 ρ a) = some x ∧ bits8.raw s (ev64 ρ a + d) = some y ∧
      Moved img u s0 free mj M ρ st m ((commits st (wbVI wb)).2 ++ [.load pc bits8 a, .load pc bits8 (plus a d)])
        (gotD (gotD (commits st (wbVI wb)).1 r1) r2)
        (putD (putD (applyWb s (wbVal ρ wb)) r1 x) r2 y)) ∨
    Fails M ρ st.n ((commits st (wbVI wb)).2 ++ [.load pc bits8 a, .load pc bits8 (plus a d)]) := by
  obtain ⟨ρ1, h1, h2, h3⟩ := commits_ok hr hb fun ρ' h => (hs ρ' h).2
  have h4 := (hs ρ1 h3).1
  cases hg : bits8.get M (ev64 ρ1 a) with
  | none =>
    right
    intro ans z hp
    refine ⟨pc, ?_⟩
    rw [runs_append, h1]
    simp only [runs, Move.run, hg]
  | some v =>
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    rw [h4] at h5
    generalize hn : (commits st (wbVI wb)).1.n = n at *
    have h7 : Agree st.n (ρ1.set n (Val.mk bits8.wd v)) ρ := by
      have hle := commits_n st (wbVI wb)
      rw [hn] at hle
      exact ((Agree.set (Agree.refl _ _)).1.le hle).trans h3
    have h8 : ev64 (ρ1.set n (Val.mk bits8.wd v)) (plus a d) = (ev64 ρ a : BitVec 64) + d := by
      rw [plus_ev, (hs _ h7).1]
    cases hg2 : bits8.get M (ev64 (ρ1.set n (Val.mk bits8.wd v)) (plus a d)) with
    | none =>
      right
      intro ans z hp
      refine ⟨pc, ?_⟩
      rw [runs_append, h1]
      simp only [runs, Move.run, hg, hg2]
    | some v2 =>
      left
      obtain ⟨y, h9, h10⟩ := get_raw hg2 (lent_reads hl hr)
      rw [h8] at h9
      have g1 := gotD_ok h2 r1 x
      have g2 := gotD_ok g1 r2 y
      refine ⟨x, y, h5, h9, _, M, mj, _, fun ans hp => ?_, g2, hl, fun _ => Same.refl _ _ _⟩
      subst h6 h10
      rw [runs_append, h1]
      simp only [runs, Move.run, hg, hg2, gotD, hn]
      rfl

theorem store_reg {st : St} {ρ : Env} {m : Mem} {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {rt : Reg} {w : Width} {v : E}
    (h : rvE w (rvOf st rt w) = some v) : zx w (v.ev ρ w) = s.readGpr rt w := by
  have h1 := rvE_ok h (rvOf_ok (hr.core ρ (Agree.refl _ _)).regs rt w)
  rw [← h1, readGpr_eq, of64_zx]

theorem checked (hl : Lent img s0.sp u.sig.depth M mj) {st : St} {ρ : Env} {m : Mem} {s : State} (hr : Rel u (onMem s0 mj) ρ st m s)
    {a : BitVec 64} {n : Nat} (h : ∀ i, i < n → (M (a + BitVec.ofNat 64 i)).isSome = true) : checkMapped s a n = true := by
  refine mapped_ok s a n fun i hi => ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h i hi)
  rw [lent_reads hl hr _ _ hb]
  rfl

theorem poke_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {st : St} {ρ : Env} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) (hp : noPage st = true) (hst : Spots img s0.pc st) {mw : MemWidth} {a v : BitVec 64} {M' : Mem} (h : push M mw a v = some M') :
    Rel u (onMem s0 (wr mj a mw.bytes v)) ρ st m (writeMem s mw a v) ∧ Lent img s0.sp u.sig.depth M' (wr mj a mw.bytes v) ∧
      (∀ W, Same W free M mj M' (wr mj a mw.bytes v)) ∧ World u (onMem s0 (wr mj a mw.bytes v)) := by
  obtain ⟨h1, _, h3⟩ := lent_push (W := fun _ => True) hl h free
  have h2 := fun W => (lent_push (W := W) hl h free).2.1
  have hc := hr.core ρ (Agree.refl _ _)
  refine ⟨rel_swap hw hl.code h1.code hst hr hp (same_writeMem s mw a v) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_), h1, h2,
    ⟨hw.spAl, fun x hx => (h2 fun _ => True).mapped x (hw.stack x hx), hw.depthLt, hw.depthAl, hw.zoneLe, hw.exact⟩⟩
  · rw [writeMem_all]
    refine wr_out fun i hi hh => ?_
    subst hh
    exact h3 i hi hx
  · rw [writeMem_all]
    unfold wr
    split
    · rfl
    · exact hc.out x hx
  · rw [writeMem_all]
    unfold wr at hx ⊢
    split
    · rfl
    · rename_i hh
      rw [ite_eq_right hh] at hx
      exact hc.mapped x hx

theorem mask_same (l : Pull) (s : State) (a : BitVec 64) : l.sg = false → l.raw s a = readMem s l.mw a := fun h => by
  unfold Pull.raw
  rw [h, ite_eq_right Bool.false_ne_true]

theorem movesOf_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {i : Instr} {st' : St} {l : List Move}
    (h : movesOf u.zone pc st i = some (st', l)) (hst : Spots img s0.pc st') (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s') ∨ Fails M ρ st.n l := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have rest (h : (match valX st i with
      | some v => some (commitSt st v)
      | none => (frameI u.zone.depth st i).map fun st' => (st', [])) = some (st', l)) :
      (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s') ∨ Fails M ρ st.n l := by
    left
    split at h
    · rename_i v hv
      have hval (ρ' : Env) (hρ : Agree st.n ρ' ρ) := valX_sound (hr.core ρ' hρ).regs (hr.core ρ' hρ).fl hv raw
      obtain ⟨nz, h1, h2⟩ := hval ρ (Agree.refl _ _)
      obtain ⟨ρ', g1, g2, g3⟩ := commitSt_ok (s' := wrt s v (v.r.ev ρ v.w) nz) (v := v) hr fun ρ' hρ => by
        obtain ⟨nz', h1', h2'⟩ := hval ρ' hρ
        refine ⟨nz', ?_, h2'⟩
        have h3 := h1.symm.trans h1'
        injection h3 with h3
        have h4 := congrArg (fun t : State => t.setPc s.pc) h3
        have h5 (x : BitVec v.w.bits) (z : Nzcv) : (done s v x z).setPc s.pc = wrt s v x z := by
          have : (wrt s v x z).pc = s.pc := write_pc _ _ _ _
          show { wrt s v x z with pc := s.pc } = _
          rw [← this]
        simp only [h5] at h4
        exact h4
      injection h with h
      have e1 : (commitSt st v).1 = st' := by rw [h]
      have e2 : (commitSt st v).2 = l := by rw [h]
      subst e1 e2
      exact ⟨_, h1, write_pc _ _ _ _, ρ', M, mj, _, fun ans hp => g1 M ans _ hp, g2, hl, fun _ => Same.refl _ _ _⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨st1, hf, h⟩ := h
      cases h
      obtain ⟨s', h1, h2, h3, h4⟩ := frameI_ok hf hr raw
      exact ⟨s', h1, h2, ρ, M, mj, _, fun ans hp => by rw [h4]; rfl, h3, hl, fun _ => Same.refl _ _ _⟩
  have wpc (b : Option (Reg × BitVec 64)) (r : Reg) (w : Width) (x : BitVec 64) : ((applyWb s b).writeGpr r w x).pc = s.pc :=
    (write_pc _ _ _ _).trans (applyWb_pc _ _)
  unfold movesOf at h
  split at h
  · rename_i mw rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      cases h
      obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
      rcases load_one (l := ⟨mw, false, mw.toWidth⟩) (rt := rt) hl free hr pc g2 (addr_same hr h1) with ⟨x, h2, h3⟩ | h2
      · exact .inl ⟨_, ldr_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) h2 raw, wpc _ _ _ _, h3⟩
      · exact .inr h2
  · rename_i mw wd rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      cases h
      obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
      rcases load_one (l := ⟨mw, true, wd⟩) (rt := rt) hl free hr pc g2 (addr_same hr h1) with ⟨x, h2, h3⟩ | h2
      · exact .inl ⟨_, ldrs_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) h2 raw, wpc _ _ _ _, h3⟩
      · exact .inr h2
  · rename_i w r1 r2 addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      cases h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq] at hcl
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      have hmw : (⟨pairW w, false, w⟩ : Pull) = ⟨mwOf w, false, w⟩ := by cases w <;> rfl
      rw [hmw]
      rcases load_two (l := ⟨mwOf w, false, w⟩) (r1 := r1) (r2 := r2) hl free hr pc (BitVec.ofNat 64 (bytesOf w)) g2 (pair_same hr h1) with
        ⟨x, y, h2, h3, h4⟩ | h2
      · exact .inl ⟨_, ldp_exec hcl.2 g1 (no_clash hcl.1.1 ρ) (no_clash hcl.1.2 ρ) h2 h3 raw, (write_pc _ _ _ _).trans (wpc _ _ _ _), h4⟩
      · exact .inr h2
  · rename_i mw rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, v, h2, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      split at h
      · rename_i hnp
        cases h
        obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
        obtain ⟨ρ1, k1, k2, k3⟩ := commits_ok hr g2 fun ρ' h => (addr_same hr h1 ρ' h).2
        have hval := store_reg hr h2
        cases hpu : push M mw (ev64 ρ a) (zx mw.toWidth (v.ev ρ mw.toWidth)) with
        | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hpu]⟩
        | some M' =>
          left
          have hmap := (push_some hpu).1
          obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl free k2 hnp hst hpu
          refine ⟨_, str_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) (checked hl hr hmap) raw, (writeMem_pc _ _ _ _).trans (applyWb_pc _ _),
            ρ1, M', _, m, fun ans hp => ?_, ?_, p2, p3⟩
          · simp only [runs, Move.run, hpu]
            exact k1 M' ans _ hp
          · rw [← hval]
            exact p1
      · cases h
  · rename_i w r1 r2 addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, v1, h2, v2, h3, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      split at h
      · rename_i hnp
        cases h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hcl
        obtain ⟨g1, g2⟩ := outPair_ok hcore h1
        obtain ⟨ρ1, k1, k2, k3⟩ := commits_ok hr g2 fun ρ' h => (pair_same hr h1 ρ' h).2
        have hval1 := store_reg hr h2
        have hval2 := store_reg hr h3
        have hmw : pairW w = mwOf w := by cases w <;> rfl
        have hpl : ev64 ρ (plus a (BitVec.ofNat 64 (bytesOf w))) = (ev64 ρ a : BitVec 64) + BitVec.ofNat 64 (bytesOf w) := plus_ev _ _ _
        rw [hmw]
        cases hpu : push M (mwOf w) (ev64 ρ a) (zx w (v1.ev ρ w)) with
        | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hpu]⟩
        | some M1 =>
          cases hpu2 : push M1 (mwOf w) (ev64 ρ (plus a (BitVec.ofNat 64 (bytesOf w)))) (zx w (v2.ev ρ w)) with
          | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hpu, hpu2]⟩
          | some M2 =>
            left
            have hmap := (push_some hpu).1
            obtain ⟨p1, p2, p3, p4⟩ := poke_ok hw hl free k2 hnp hst hpu
            obtain ⟨q1, q2, q3, _⟩ := poke_ok p4 p2 free p1 hnp hst hpu2
            have hmap2 := (push_some hpu2).1
            have hmap2 : ∀ i, i < (mwOf w).bytes → (M (ev64 ρ a + BitVec.ofNat 64 (bytesOf w) + BitVec.ofNat 64 i)).isSome = true := by
              intro i hi
              have := hmap2 i hi
              rw [(push_some hpu).2, wr_isSome (push_some hpu).1, hpl] at this
              exact this
            rw [mw_bytes] at hmap hmap2
            refine ⟨_, stp_exec g1 (no_clash hcl.1 ρ) (no_clash hcl.2 ρ) (checked hl hr hmap) (checked hl hr hmap2) raw,
              (writeMem_pc _ _ _ _).trans ((writeMem_pc _ _ _ _).trans (applyWb_pc _ _)), ρ1, M2, _, m, fun ans hp => ?_, ?_, q2, fun W => (p3 W).trans (q3 W) fun _ h => h⟩
            · simp only [runs, Move.run, hpu, hpu2]
              exact k1 M2 ans _ hp
            · rw [← hval1, ← hval2, ← hpl]
              exact q1
      · cases h
  · exact rest h

theorem know_ok {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (r : Reg) :
    Rel u s0 (ρ.set st.n (.x ((vreg s r).setWidth 64))) (gotD st r) m s := by
  refine ⟨fun ρ' hρ => ?_, hr.zone⟩
  obtain ⟨h1, h2⟩ := Agree.set hρ
  have h := hr.core ρ' h1
  refine h.of_same (regs_vec h.regs r fun _ => rfl) h.fl (h.vec.set (v := vreg s r) r (fun r' => ?_) ((var_ev (w := .x) h2).1)) h.sp h.spLe rfl rfl
  split
  · rename_i hk
    rw [BitVec.eq_of_toNat_eq hk]
  · rfl

theorem store_d {st : St} {ρ : Env} {m : Mem} {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {r : Reg} {v : E}
    (h : rvE .x (dRead st r) = some v) : zx .x (v.ev ρ .x) = getD64 s r := by
  have h1 := rvE_ok h (dRead_ok (rbase := fun _ => 0#64) (bt := bot u (onMem s0 mj)) (hr.core ρ (Agree.refl _ _)).vec r)
  rw [← h1]
  rfl

theorem movesD_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {d : DM} {st' : St} {l : List Move}
    (h : movesD pc st d = some (st', l)) (hst : Spots img s0.pc st') :
    (∃ s', execDM s d = some (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s') ∨ Fails M ρ st.n l := by
  have hcore := hr.core ρ (Agree.refl _ _)
  cases d with
  | ldr r addr =>
    simp only [movesD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    cases h
    obtain ⟨g1, g2⟩ := outAddr_ok (mw := .x) hcore h1
    rcases load_oneD (rt := r) hl free hr pc g2 (addr_same (mw := .x) hr h1) with ⟨x, h2, h3⟩ | h2
    · refine .inl ⟨putD (applyWb s (wbVal ρ wb)) r x, ?_, applyWb_pc _ _, h3⟩
      have h2 : readMem s .x (ev64 ρ a) = some x := h2
      simp only [execDM, g1, h2, Option.map_some]
    · exact .inr h2
  | ldp r1 r2 addr =>
    simp only [movesD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      cases h
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      rcases load_twoD (r1 := r1) (r2 := r2) hl free hr pc 8#64 g2 (pair_same hr h1) with ⟨x, y, h2, h3, h4⟩ | h2
      · refine .inl ⟨putD (putD (applyWb s (wbVal ρ wb)) r1 x) r2 y, ?_, applyWb_pc _ _, h4⟩
        have h2 : readMem s .x (ev64 ρ a) = some x := h2
        have h3 : readMem s .x (ev64 ρ a + 8#64) = some y := h3
        simp only [execDM, ite_eq_right hne, g1, h2, h3, Option.map_some, Option.bind_some]
      · exact .inr h2
  | str r addr =>
    simp only [movesD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, v, h2, h⟩ := h
    dsimp only at h
    split at h
    · rename_i hnp
      cases h
      obtain ⟨g1, g2⟩ := outAddr_ok (mw := .x) hcore h1
      obtain ⟨ρ1, k1, k2, k3⟩ := commits_ok hr g2 fun ρ' h => (addr_same (mw := .x) hr h1 ρ' h).2
      have hval := store_d hr h2
      cases hpu : push M .x (ev64 ρ a) (zx .x (v.ev ρ .x)) with
      | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hpu]⟩
      | some M' =>
        left
        have hmap := (push_some hpu).1
        obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl free k2 hnp hst hpu
        have hck : checkMapped s (ev64 ρ a) 8 = true := checked hl hr hmap
        refine ⟨writeMem (applyWb s (wbVal ρ wb)) .x (ev64 ρ a) (getD64 s r), ?_, (writeMem_pc _ _ _ _).trans (applyWb_pc _ _),
          ρ1, M', _, m, fun ans hp => ?_, ?_, p2, p3⟩
        · simp only [execDM, g1, hck, ite_true]
        · simp only [runs, Move.run, hpu]
          exact k1 M' ans _ hp
        · rw [← hval]
          exact p1
    · cases h
  | stp r1 r2 addr =>
    simp only [movesD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, v1, h2, v2, h3, h⟩ := h
    dsimp only at h
    split at h
    · rename_i hnp
      cases h
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      obtain ⟨ρ1, k1, k2, k3⟩ := commits_ok hr g2 fun ρ' h => (pair_same hr h1 ρ' h).2
      have hval1 := store_d hr h2
      have hval2 := store_d hr h3
      have hpl : ev64 ρ (plus a 8#64) = (ev64 ρ a : BitVec 64) + 8#64 := plus_ev _ _ _
      cases hpu : push M .x (ev64 ρ a) (zx .x (v1.ev ρ .x)) with
      | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hpu]⟩
      | some M1 =>
        cases hpu2 : push M1 .x (ev64 ρ (plus a 8#64)) (zx .x (v2.ev ρ .x)) with
        | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hpu, hpu2]⟩
        | some M2 =>
          left
          have hmap := (push_some hpu).1
          obtain ⟨p1, p2, p3, p4⟩ := poke_ok hw hl free k2 hnp hst hpu
          obtain ⟨q1, q2, q3, _⟩ := poke_ok p4 p2 free p1 hnp hst hpu2
          have hmap2 := (push_some hpu2).1
          have hmap2 : ∀ i, i < MemWidth.x.bytes → (M (ev64 ρ a + 8#64 + BitVec.ofNat 64 i)).isSome = true := by
            intro i hi
            have := hmap2 i hi
            rw [(push_some hpu).2, wr_isSome (push_some hpu).1, hpl] at this
            exact this
          have hck : checkMapped s (ev64 ρ a) 8 = true := checked hl hr hmap
          have hck2 : checkMapped s (ev64 ρ a + 8#64) 8 = true := checked hl hr hmap2
          refine ⟨writeMem (writeMem (applyWb s (wbVal ρ wb)) .x (ev64 ρ a) (getD64 s r1)) .x (ev64 ρ a + 8#64) (getD64 s r2), ?_,
            (writeMem_pc _ _ _ _).trans ((writeMem_pc _ _ _ _).trans (applyWb_pc _ _)), ρ1, M2, _, m, fun ans hp => ?_, ?_, q2, fun W => (p3 W).trans (q3 W) fun _ h => h⟩
          · simp only [execDM, g1, hck, hck2, Bool.and_true, ite_true]
          · simp only [runs, Move.run, hpu, hpu2]
            exact k1 M2 ans _ hp
          · rw [← hval1, ← hval2, ← hpl]
            exact q1
    · cases h

theorem movesF_ok (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem} {s : State}
    (hr : Rel u (onMem s0 mj) ρ st m s) {w : BitVec 32} {st' : St} {l : List Move} (h : movesF st w = some (st', l)) :
    ∃ s', (decodeFp w).bind (execFp s) = some (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s' := by
  unfold movesF at h
  split at h
  · cases h
  rename_i i hi
  rw [hi, Option.bind_some]
  have hcore := hr.core ρ (Agree.refl _ _)
  have mem (x : BitVec 64) (t : FDst) : (effF ρ s x t).mem = s.mem := by
    cases t with
    | g r => exact write_mem _ _ _ _
    | _ => rfl
  have cong {src : FSrc} {t : FDst} (hv : floatV (rdE st) (rdD st) (known st.fl) i = some (src, t)) {ρ' : Env}
      (hc : Core u ρ' (onMem s0 mj) st s) (x : BitVec 64) : effF ρ' s x t = effF ρ s x t := by
    refine effF_congr s x fun c k' ht => ?_
    subst ht
    obtain ⟨c', hc'⟩ := floatV_cc hv
    rw [known_ok hc.fl hc', known_ok hcore.fl hc']
  have fresh {src : FSrc} {t : FDst} (hv : floatV (rdE st) (rdD st) (known st.fl) i = some (src, t)) {v : Width}
      {x : BitVec v.bits} (hx : zx v x = src.ev ρ) :
      Rel u (onMem s0 mj) (ρ.set st.n (Val.mk v x)) (putF { st with n := st.n + 1 } (.var v st.n) t) m (effF ρ s (src.ev ρ) t) := by
    refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (mem _ _)⟩
    rw [putF_n] at hρ
    obtain ⟨hag, hn⟩ := Agree.set hρ
    have hc := hr.core ρ' hag
    rw [← cong hv hc]
    refine putF_ok hc _ _ ?_
    rw [← hx]
    exact var_ev hn
  split at h
  · cases h
  · rename_i e t hv
    split at h
    · rename_i ha
      cases h
      refine ⟨_, floatV_ok hcore hv, effF_pc _ _ _ _, ρ, M, mj, _, fun ans hp => by rw [putF_n]; rfl,
        ⟨fun ρ' hρ => ?_, hr.zone.of_mem (mem _ _)⟩, hl, fun _ => Same.refl _ _ _⟩
      rw [putF_n] at hρ
      have hc := hr.core ρ' hρ
      have h1 := floatV_ok hcore hv
      rw [floatV_ok hc hv] at h1
      have h2 : effF ρ' s (e.ev ρ' .x) t = effF ρ s (e.ev ρ .x) t := by
        have h3 := Option.some.inj h1
        have h4 : (advance (effF ρ' s (e.ev ρ' .x) t)).setPc s.pc = (advance (effF ρ s (e.ev ρ .x) t)).setPc s.pc :=
          congrArg (fun a => a.setPc s.pc) h3
        have h5 (a : State) (hp : a.pc = s.pc) : (advance a).setPc s.pc = a := by
          rw [← hp]
          rfl
        exact (h5 _ (effF_pc _ _ _ _)).symm.trans (h4.trans (h5 _ (effF_pc _ _ _ _)))
      show Core u ρ' (onMem s0 mj) _ (effF ρ s (e.ev ρ .x) t)
      rw [← h2]
      exact putF_ok hc st.n t (atom_ev ha _ rfl)
    · cases h
  · rename_i r t hv
    cases h
    exact ⟨_, floatV_ok hcore hv, effF_pc _ _ _ _, _, M, mj, _, fun ans hp => by rw [putF_n]; rfl, fresh hv (v := .x) rfl, hl, fun _ => Same.refl _ _ _⟩
  · rename_i v g as t hv
    cases h
    exact ⟨_, floatV_ok hcore hv, effF_pc _ _ _ _, _, M, mj, _, fun ans hp => by rw [putF_n]; rfl, fresh hv (v := v) rfl, hl, fun _ => Same.refl _ _ _⟩

end

end A64Run
