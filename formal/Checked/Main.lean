import Checked.Rows

/-! # Soundness of `checkFunc`

For a well-formed function body (`WF`), any call behaviour `C` and any entry state, every check
the witness lists as removable (`rm`) never fires, and every refuted check (`rf`) always fails
when reached. Entry rows (`ent`) never fire either when the pre rows hold of the entry state. -/

namespace Checked

theorem rows_ok {α β : Type} {key : α → Nat} {f : α → Option Nat → E β} :
    ∀ (rs : List α) (prev : Option Nat) (out : List β), Cx.rows key f rs prev = .ok out →
    ∀ r ∈ rs, ∃ p b, f r p = .ok b
  | [], _, _, _ => by simp
  | r :: rs, prev, out, h => by
    unfold Cx.rows at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, _⟩ := E.bind_ok h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨prev, b, hb⟩
    · exact rows_ok rs _ bs hbs x hx

theorem checkFunc_parts {M : Module} {w : FnWitness} {out : Checked} (h : checkFunc M w = .ok out) :
    ∃ cx, newCx M w = .ok cx ∧
      (∀ r ∈ w.rm, ∃ p j, cx.checkRow w r p = .ok j) ∧
      (∀ r ∈ w.rf, ∃ p, cx.checkRefuted w r p = .ok ()) ∧
      cx.summary w = .ok () ∧
      out.insts = w.rm.map (·.inst) ∧ out.refuted = w.rf.map (·.inst) ∧ out.entry = w.ent.map (·.inst) := by
  unfold checkFunc at h
  obtain ⟨cx, hcx, h⟩ := E.bind_ok h
  obtain ⟨js, hjs, h⟩ := E.bind_ok h
  obtain ⟨rfs, hrfs, h⟩ := E.bind_ok h
  obtain ⟨u, hs, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  cases h
  cases u
  refine ⟨cx, hcx, rows_ok _ _ _ hjs, ?_, hs, rfl, rfl, rfl⟩
  intro r hr
  obtain ⟨p, u, hp⟩ := rows_ok _ _ _ hrfs r hr
  cases u
  exact ⟨p, hp⟩

theorem cx_prog {M : Module} {w : FnWitness} {cx : Cx} (hok : CxOk M w cx) {fn : Fn} {bs : List Block}
    (hfn : M.fns[w.func]? = some fn) (hb : fn.body = some bs) : cx.prog = ⟨M, fn, bs⟩ := by
  have e1 : cx.fn = fn := by rw [hok.hfn] at hfn; cases hfn; rfl
  have e2 : cx.bs = bs := by have := hok.hbody; rw [e1, hb] at this; cases this; rfl
  unfold Cx.prog; rw [hok.hM, e1, e2]

/-- The context with assumed pre rows that `summary` checks entry rows in. -/
theorem cxOk_assume {M : Module} {w : FnWitness} {cx : Cx} (hok : CxOk M w cx) :
    CxOk M w { cx with assume := true } :=
  ⟨hok.hM, hok.hf, hok.hfn, hok.hbody, hok.hnb, hok.hpos, hok.hnv, hok.hfl, hok.hdefInst, hok.hdefBlk,
    hok.hinCount, hok.hinFrom, hok.hinThen, hok.hret, hok.reachS, hok.enc⟩

theorem preHolds_assume {cx : Cx} {w : FnWitness} {σ0 : Env} (h : PreHolds cx w σ0) :
    PreHolds { cx with assume := true } w σ0 := h

theorem summary_entry {cx : Cx} {w : FnWitness} (h : cx.summary w = .ok ()) :
    ∀ r ∈ w.ent, ∃ p j, ({ cx with assume := true } : Cx).checkRow w r p = .ok j := by
  unfold Cx.summary at h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨u', he, _⟩ := E.bind_ok h
  cases u'
  unfold Cx.checkEntry at he
  obtain ⟨xs, hxs, _⟩ := E.bind_ok he
  exact rows_ok _ _ _ hxs

section
variable {M : Module} {w : FnWitness} {out : Checked} {fn : Fn} {bs : List Block}

/-- **Main theorem.** An accepted witness's removable checks never fire and its refuted checks
always fail, on every run of a well-formed body, for any behaviour of the callees. -/
theorem checkFunc_sound (h : checkFunc M w = .ok out) (hfn : M.fns[w.func]? = some fn)
    (hb : fn.body = some bs) (hwf : WF bs) (C : CallRel) {args : List Val} {σ0 : Env}
    (h0 : Init ⟨M, fn, bs⟩ args σ0) :
    (∀ q ∈ out.insts, NeverFires ⟨M, fn, bs⟩ C σ0 q) ∧ (∀ q ∈ out.refuted, AlwaysFails ⟨M, fn, bs⟩ C σ0 q) := by
  obtain ⟨cx, hcx, hrm, hrf, _, hi, hr, _⟩ := checkFunc_parts h
  obtain ⟨hok, has⟩ := newCx_ok hcx
  have hP := cx_prog hok hfn hb
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  rw [← hP] at h0 ⊢
  have hpre : cx.assume = true → PreHolds cx w σ0 := by rw [has]; intro e; cases e
  refine ⟨?_, ?_⟩
  · rw [hi]
    intro q hq
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
    obtain ⟨p, j, hrow⟩ := hrm r hr'
    exact checkRow_sound hok hwf' hpre h0 hrow
  · rw [hr]
    intro q hq
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
    obtain ⟨p, hrow⟩ := hrf r hr'
    exact checkRefuted_sound hok hwf' hpre h0 hrow

/-- Entry rows: when the pre rows, as the checker reads them, hold of the entry state, the
listed requires-failure calls never run. -/
theorem checkFunc_entry_sound (h : checkFunc M w = .ok out) (hfn : M.fns[w.func]? = some fn)
    (hb : fn.body = some bs) (hwf : WF bs) (C : CallRel) {args : List Val} {σ0 : Env}
    (h0 : Init ⟨M, fn, bs⟩ args σ0) (hpre : ∀ cx, newCx M w = .ok cx → PreHolds cx w σ0) :
    ∀ q ∈ out.entry, NeverFires ⟨M, fn, bs⟩ C σ0 q := by
  obtain ⟨cx, hcx, _, _, hs, _, _, he⟩ := checkFunc_parts h
  obtain ⟨hok, _⟩ := newCx_ok hcx
  have hP := cx_prog hok hfn hb
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h0' : Init ({ cx with assume := true } : Cx).prog args σ0 := by
    rw [show ({ cx with assume := true } : Cx).prog = cx.prog from rfl, hP]; exact h0
  rw [he]
  intro q hq
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
  obtain ⟨p, j, hrow⟩ := summary_entry hs r hr'
  have := checkRow_sound (cxOk_assume hok) hwf' (fun _ => preHolds_assume (hpre cx hcx)) h0' (C := C) hrow
  rw [show ({ cx with assume := true } : Cx).prog = cx.prog from rfl, hP] at this
  exact this

end

end Checked
