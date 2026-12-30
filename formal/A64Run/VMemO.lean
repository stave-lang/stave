import A64Run.OutRule
import A64Run.VMemI

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

section

variable {img : Mem} {u : Fn} {s0 : State} {mj M : Mem}

theorem outV_ok {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s) {addr : VAddr} {a : E} {wb : Option (Reg × E)}
    (ho : outV st addr = some (a, wb)) :
    addr.eval s = some (ev64 ρ a, wbVal ρ wb) ∧ ∀ b e, wb = some (b, e) → b ≠ 31#5 := by
  have base {b : Reg} {x : E} (hb : ¬ b = 31#5) (hx : rdE st b .x = some x) : baseOf s b = some (ev64 ρ x) := by
    unfold baseOf
    dsimp only
    rw [show (b == Reg.sp) = false from beq_eq_false_iff_ne.2 hb, Bool.false_and, ite_eq_right Bool.false_ne_true, read_base h hb hx]
  cases addr <;> simp only [outV] at ho <;> split at ho <;> try (cases ho; done)
  all_goals
    rename_i hb
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at ho
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, nofun⟩
    unfold VAddr.eval
    dsimp only
    rw [base hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e; exact hb⟩
    unfold VAddr.eval wbVal
    dsimp only
    rw [base hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e; exact hb⟩
    unfold VAddr.eval wbVal
    dsimp only
    rw [base hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, e, he, ho⟩ := ho
    cases ho
    refine ⟨?_, nofun⟩
    unfold VAddr.eval
    dsimp only
    rw [base hb hx, Option.map_some, ext_ok h.regs he]
    rfl

theorem outV_same {st : St} {ρ : Env} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) {addr : VAddr} {a : E} {wb : Option (Reg × E)}
    (ho : outV st addr = some (a, wb)) (ρ' : Env) (h : Agree st.n ρ' ρ) : ev64 ρ' a = ev64 ρ a ∧ wbVal ρ' wb = wbVal ρ wb := by
  have h1 := (outV_ok (hr.core ρ' h) ho).1
  have h2 := (outV_ok (hr.core ρ (Agree.refl _ _)) ho).1
  rw [h1] at h2
  injection h2 with h2
  injection h2 with h3 h4
  exact ⟨h3, h4⟩

theorem readMem_fit {s : State} {mw : MemWidth} {a x : BitVec 64} (h : readMem s mw a = some x) : zx mw.toWidth (of64 mw.toWidth x) = x := by
  cases mw with
  | x => exact BitVec.setWidth_eq x
  | w =>
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg (·.setWidth 64) (low_back v (by decide))
  | h =>
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h
    show ((v.setWidth 64).setWidth 32).setWidth 64 = v.setWidth 64
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  | b =>
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 h
    show ((v.setWidth 64).setWidth 32).setWidth 64 = v.setWidth 64
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega

theorem writeMem_zx (s : State) (mw : MemWidth) (a x : BitVec 64) : writeMem s mw a (zx mw.toWidth (of64 mw.toWidth x)) = writeMem s mw a x := by
  have h {n : Nat} (hn : n ≤ 32) : ((x.setWidth 32).setWidth 64).setWidth n = x.setWidth n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, show i < 32 by omega, show i < 64 by omega, decide_true, Bool.true_and]
  cases mw with
  | x => exact congrArg (writeMem s .x a) (BitVec.setWidth_eq x)
  | w => exact congrArg (s.writeU32 a) (h (by decide))
  | h => exact congrArg (s.writeU16 a) (h (by decide))
  | b => exact congrArg (s.writeU8 a) (h (by decide))

theorem loadMv_ok (hl : Lent img s0.sp u.sig.depth M mj) (pc : Nat) {m : Mem} (cs : List Chunk) :
    ∀ {st : St} {ρ : Env} {s : State} {a : E}, Rel u (onMem s0 mj) ρ st m s → (∀ ρ', Agree st.n ρ' ρ → ev64 ρ' a = ev64 ρ a) →
    (∃ s' ρ', loadC s (ev64 ρ a) cs = some s' ∧ s'.pc = s.pc ∧
      (∀ ans hp, runs (loadMv pc st a cs).2 ⟨st.n, ρ, M, ans, m, hp⟩ = .ok ⟨(loadMv pc st a cs).1.n, ρ', M, ans, m, hp⟩) ∧
      Rel u (onMem s0 mj) ρ' (loadMv pc st a cs).1 m s') ∨ Fails M ρ st.n (loadMv pc st a cs).2 := by
  induction cs with
  | nil => exact fun hr _ => .inl ⟨_, _, rfl, rfl, fun _ _ => rfl, hr⟩
  | cons c cs ih =>
    intro st ρ s a hr hs
    unfold loadMv
    dsimp only
    cases hg : (⟨c.mw, false, c.mw.toWidth⟩ : Pull).get M (ev64 ρ a) with
    | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hg]⟩
    | some v =>
      obtain ⟨x, h1, h2⟩ := get_raw hg (lent_reads hl hr)
      have h1 : readMem s c.mw (ev64 ρ a) = some x := h1
      have hr2 : Rel u (onMem s0 mj) (ρ.set st.n (Val.mk c.mw.toWidth v)) (setChunk st (st.n + 1) c (some (.var c.mw.toWidth st.n))) m (putC s c x) := by
        refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
        obtain ⟨g1, g2⟩ := Agree.set hρ
        refine setChunk_ok (hr.core ρ' g1) _ c fun e he => ?_
        cases he
        rw [← (var_ev g2).1, ← h2]
        exact (readMem_fit h1).symm
      have hag : Agree st.n (ρ.set st.n (Val.mk c.mw.toWidth v)) ρ := Agree.put _ _ _
      have he : ev64 (ρ.set st.n (Val.mk c.mw.toWidth v)) (plus a (BitVec.ofNat 64 c.mw.bytes)) = (ev64 ρ a : BitVec 64) + BitVec.ofNat 64 c.mw.bytes := by
        rw [plus_ev, hs _ hag]
      rcases ih hr2 (a := plus a (BitVec.ofNat 64 c.mw.bytes)) (fun ρ' hρ => by
        rw [he, plus_ev, hs ρ' ((hρ.le (Nat.le_succ _)).trans hag)]) with ⟨s', ρ', g1, g2, g3, g4⟩ | g1
      · refine .inl ⟨s', ρ', ?_, g2, fun ans hp => ?_, g4⟩
        · unfold loadC
          rw [h1, Option.bind_some, ← he]
          exact g1
        · simp only [runs, Move.run, hg]
          exact g3 ans hp
      · refine .inr fun ans z hp => ?_
        obtain ⟨pc', g2⟩ := g1 ans z hp
        refine ⟨pc', ?_⟩
        simp only [runs, Move.run, hg]
        exact g2

theorem storeMv_ok (free : Loose) (pc : Nat) {ρ : Env} {st : St} {s : State} (hv : VecOk ρ s0 st.regs s) {ρ1 : Env} {st1 : St} {m : Mem}
    (hp : noPage st1 = true) (hst : Spots img s0.pc st1) (cs : List Chunk) :
    ∀ {M mj : Mem} {s1 : State} {a : E} {l : List Move}, World u (onMem s0 mj) → Lent img s0.sp u.sig.depth M mj →
    Rel u (onMem s0 mj) ρ1 st1 m s1 → getC s1 = getC s → storeMv pc st a cs = some l →
    (∃ s' M' mj', storeC s1 (ev64 ρ a) cs = some s' ∧ s'.pc = s1.pc ∧
      (∀ n ans z hp tl, runs (l ++ tl) ⟨n, ρ, M, ans, z, hp⟩ = runs tl ⟨n, ρ, M', ans, z, hp⟩) ∧
      Rel u (onMem s0 mj') ρ1 st1 m s' ∧ Lent img s0.sp u.sig.depth M' mj' ∧ ∀ W, Same W free M mj M' mj') ∨
    ∀ n ans z hp tl, ∃ pc', runs (l ++ tl) ⟨n, ρ, M, ans, z, hp⟩ = .error (.outside pc') := by
  induction cs with
  | nil =>
    intro M mj s1 a l hw hl hr hg h
    cases h
    exact .inl ⟨s1, M, mj, rfl, rfl, fun _ _ _ _ _ => rfl, hr, hl, fun _ => Same.refl _ _ _⟩
  | cons c cs ih =>
    intro M mj s1 a l hw hl hr hg h
    simp only [storeMv, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, h1, l', h2, rfl⟩ := h
    have hval : zx c.mw.toWidth (v.ev ρ c.mw.toWidth) = zx c.mw.toWidth (of64 c.mw.toWidth (getC s1 c)) := by
      rw [hg, rvE_ok h1 (chunkRV_ok (rbase := fun _ => 0#64) (bt := 0#64) hv c)]
    cases hpu : push M c.mw (ev64 ρ a) (zx c.mw.toWidth (v.ev ρ c.mw.toWidth)) with
    | none => exact .inr fun n ans z hp tl => ⟨pc, by simp only [List.cons_append, runs, Move.run, hpu]⟩
    | some M1 =>
      have hck := checked hl hr (push_some hpu).1
      obtain ⟨p1, p2, p3, p4⟩ := poke_ok hw hl free hr hp hst hpu
      rw [show writeMem s1 c.mw (ev64 ρ a) (zx c.mw.toWidth (v.ev ρ c.mw.toWidth)) = writeMem s1 c.mw (ev64 ρ a) (getC s1 c) by
        rw [hval, writeMem_zx]] at p1
      rcases ih p4 p2 p1 ((getC_write _ _ _ _).trans hg) h2 with ⟨s', M', mj', g1, g2, g3, g4, g5, g6⟩ | g1
      · refine .inl ⟨s', M', mj', ?_, g2.trans (writeMem_pc _ _ _ _), fun n ans z hp tl => ?_, g4, g5, fun W => (p3 W).trans (g6 W) fun _ h => h⟩
        · unfold storeC
          rw [ite_eq_left hck, ← plus_ev]
          exact g1
        · simp only [List.cons_append, runs, Move.run, hpu]
          exact g3 n ans z hp tl
      · refine .inr fun n ans z hp tl => ?_
        obtain ⟨pc', g2⟩ := g1 n ans z hp tl
        refine ⟨pc', ?_⟩
        simp only [List.cons_append, runs, Move.run, hpu]
        exact g2

theorem movesM_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {v : VM} {st' : St} {l : List Move} (h : movesM pc st v = some (st', l)) (hsy : v.st = true → Spots img s0.pc st') :
    (∃ s', execVM s v = some (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s') ∨ Fails M ρ st.n l := by
  have hcore := hr.core ρ (Agree.refl _ _)
  simp only [movesM, Option.bind_eq_some_iff] at h
  obtain ⟨⟨a, wb⟩, h1, h⟩ := h
  dsimp only at h
  obtain ⟨g1, g2⟩ := outV_ok hcore h1
  obtain ⟨ρ1, k1, k2, k3⟩ := commits_ok hr g2 fun ρ' h => (outV_same hr h1 ρ' h).2
  unfold execVM
  rw [g1, Option.bind_some]
  dsimp only
  split at h
  · rename_i hst
    rw [ite_eq_left hst]
    split at h
    · rename_i hnp
      obtain ⟨l', h2, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      have hvr : getC (applyWb s (wbVal ρ wb)) = getC s := by
        have : (applyWb s (wbVal ρ wb)).vregs = s.vregs := by
          unfold applyWb
          split
          · unfold State.writeGprSp
            split <;> rfl
          · rfl
        funext c
        unfold getC vreg
        rw [this]
      rcases storeMv_ok free pc hcore.vec hnp (hsy hst) v.cs hw hl k2 hvr h2 with ⟨s', M', mj', e1, e2, e3, e4, e5, e6⟩ | e1
      · refine .inl ⟨s', by rw [e1]; rfl, e2.trans (applyWb_pc _ _), ρ1, M', mj', _, fun ans hp => ?_, e4, e5, e6⟩
        rw [e3]
        exact k1 M' ans _ hp
      · exact .inr fun ans z hp => e1 _ _ _ _ _
    · cases h
  · rename_i hst
    rw [ite_eq_right hst]
    cases h
    have h4 := (outV_same hr h1 ρ1 k3).1
    rcases loadMv_ok hl pc v.cs k2 (a := a) (fun ρ' hρ => by
      rw [h4]
      exact (outV_same hr h1 ρ' ((hρ.le (commits_n _ _)).trans k3)).1) with ⟨s', ρ', e1, e2, e3, e4⟩ | e1
    · rw [h4] at e1
      refine .inl ⟨s', by rw [e1]; rfl, e2.trans (applyWb_pc _ _), ρ', M, mj, _, fun ans hp => ?_, e4, hl, fun _ => Same.refl _ _ _⟩
      rw [runs_append, k1]
      exact e3 ans hp
    · refine .inr fun ans z hp => ?_
      obtain ⟨pc', e2⟩ := e1 ans z hp
      refine ⟨pc', ?_⟩
      rw [runs_append, k1]
      exact e2

theorem movesV_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {v : V} {st' : St} {l : List Move} (h : movesV pc st v = some (st', l)) (hsy : Spots img s0.pc st') :
    (∃ s', execV s v = some (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s') ∨ Fails M ρ st.n l := by
  unfold movesV at h
  split at h
  · rename_i rd x
    cases h
    refine .inl ⟨_, rfl, rfl, ρ, M, mj, _, fun ans hp => rfl, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, hl, fun _ => Same.refl _ _ _⟩
    have hc := hr.core ρ' hρ
    exact hc.of_same (regs_vec hc.regs rd fun _ => rfl) hc.fl (hc.vec.set rd (fun r => rfl) (lit128 _)) hc.sp hc.spLe rfl rfl
  · rename_i rd rn
    cases h
    exact .inl ⟨putQ s rd _, rfl, rfl, ρ, M, mj, _, fun ans hp => rfl, ⟨fun ρ' hρ => marked_ok (hr.core ρ' hρ) rd ⟨_, rfl⟩, hr.zone.of_mem rfl⟩,
      hl, fun _ => Same.refl _ _ _⟩
  · rw [Option.bind_eq_some_iff] at h
    obtain ⟨vm, h1, h2⟩ := h
    rcases movesM_ok hw hl free hr h2 (fun _ => hsy) with ⟨s', h3, h4⟩ | h3
    · exact .inl ⟨s', vmAll_ok h1 h3, h4⟩
    · exact .inr h3

end

end A64Run
