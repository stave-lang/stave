import A64Run.AtomO
import A64Run.VMemO

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem next1_fan {s t : State} {w : BitVec 32} {d : Fan} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = none) (hm : decodeDM w = none) (hv : decodeV w = none) (hf : decodeFp w = none) (hy : decodeAny w = none)
    (hr : relaxed w = none) (hi : fanOf w = some d) (he : execFan s d = some t) : runN 1 s = some t := by
  have h1 : step s = .unmodeled w s := by
    unfold step
    rw [hw]
    simp only [isAligned, beq_iff_eq.2 ha, Bool.not_true, Bool.false_eq_true, ite_false, hd]
  have hx : execX w s = none := by
    unfold execX
    rw [hm, hv, hf, hy]
    rfl
  have h : next1 s = some t := by
    unfold next1
    rw [h1]
    show execY w s = _
    unfold execY
    rw [hx, hm, hv, hf, hy, hr, hi]
    exact he
  show (next1 s).bind (runN 0) = _
  rw [h]
  rfl

theorem setQs_next (l : List (Reg × BitVec 128)) : ∀ s : State, setQs (advance s) l = advance (setQs s l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih => exact fun s => ih (putQ s p.1 p.2)

theorem setQs_pc (l : List (Reg × BitVec 128)) : ∀ s : State, (setQs s l).pc = s.pc := by
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih => exact fun s => ih (putQ s p.1 p.2)

theorem junkQ_n (rs : List Reg) : ∀ st : St, (junkQ st rs).n = st.n := by
  induction rs with
  | nil => exact fun _ => rfl
  | cons r rs ih => exact fun st => ih _

section

variable {img : Mem} {u : Fn} {s0 : State} {mj M : Mem}

theorem junkQ_ok (f : Reg → BitVec 128) (rs : List Reg) : ∀ {ρ : Env} {st : St} {m : Mem} {s : State}, Rel u s0 ρ st m s →
    Rel u s0 ρ (junkQ st rs) m (setQs s (rs.map fun r => (r, f r))) := by
  induction rs with
  | nil => exact fun h => h
  | cons r rs ih =>
    intro ρ st m s hr
    refine ih ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
    have hc := hr.core ρ' hρ
    exact hc.of_same (regs_vec hc.regs r fun _ => rfl) hc.fl (hc.vec.set r (fun _ => rfl) trivial) hc.sp hc.spLe rfl rfl

theorem movesS_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {d : Fan} {st' : St} {l : List Move} (h : movesS pc st d = some (st', l)) (hsy : Spots img s0.pc st') :
    (∃ s', execFan s d = some (advance s') ∧ s'.pc = s.pc ∧ Moved img u s0 free mj M ρ st m l st' s') ∨ Fails M ρ st.n l := by
  unfold movesS at h
  split at h
  · cases h
  rename_i hk
  obtain ⟨⟨st1, l1⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  have hsy1 : d.vm.st = true → Spots img s0.pc st1 := fun hv => by
    have hr : d.regs = [] := by simpa [hv] using hk
    cases h2
    rw [hr] at hsy
    exact hsy
  cases h2
  rcases movesM_ok hw hl free hr h1 hsy1 with ⟨s', e1, e2, ρ', M', mj', m', e3, e4, e5, e6⟩ | e1
  · refine .inl ⟨setQs s' (d.regs.map fun r => (r, d.val (advance s') r)), ?_, (setQs_pc _ _).trans e2, ρ', M', mj', m', fun ans hp => ?_,
      junkQ_ok _ _ e4, e5, e6⟩
    · unfold execFan
      rw [e1, Option.map_some, setQs_next]
    · rw [junkQ_n]
      exact e3 ans hp
  · exact .inr e1

end

end A64Run
