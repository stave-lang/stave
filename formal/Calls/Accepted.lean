import Calls.Accept
import Calls.Together

open Checked Model W128

namespace Calls

theorem certOf_func {cs : List FnCert} {g : Nat} {c : FnCert} (h : certOf cs g = some c) : c.w.func = g := by
  have := List.find?_some h
  simpa using this

theorem directCall_inst {cx : Cx} {q g : Nat} {os : List Opnd} {r : Option Nat} (h : cx.directCall q = some (g, os, r)) :
    ∃ I, cx.instAt q = some I ∧ I.op = .call ∧ I.args = .func g :: os := by
  unfold Cx.directCall at h
  cases hi : cx.instAt q with
  | none => rw [hi] at h; cases h
  | some I =>
    rw [hi] at h
    simp only at h
    by_cases hop : (I.op != .call) = true
    · rw [iteT hop] at h; cases h
    rw [iteF hop] at h
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hop
    split at h
    · rename_i g' rest ha
      cases h
      exact ⟨I, rfl, hop, ha⟩
    · cases h

section
variable {M : Module} {cs : List FnCert} {w : FnWitness} {cx : Cx} {σ₀ : Env} {args : List Val}

theorem callMeets_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀)
    {C : CallRel} (h₀ : Init cx.prog args σ₀) {r : CpRow} {prev : Option Nat} {u : Unit}
    (h : callMeets M cs cx w r prev = .ok u) {b j : Nat} {I : Inst} {σ : Env}
    (hq : (flat cx.bs)[r.inst]? = some (b, j, I)) (hr : Reach cx.prog C σ₀ (.run b j σ)) :
    ∃ g rest, I.op = .call ∧ I.args = .func g :: rest ∧ (progAt M g).isSome ∧
      ∀ ys, evalArgs cx.fn σ rest = some ys → ∀ c, certOf cs g = some c → ∀ r ∈ c.full.pre, RowOn ys r := by
  have hfl : cx.fl[r.inst]? = some (b, j, I) := by rw [hok.hfl]; exact hq
  unfold callMeets at h
  obtain ⟨_, h⟩ := chk_ok h
  cases hd : cx.directCall r.inst with
  | none => rw [hd] at h; cases h
  | some t =>
    obtain ⟨g, os, res⟩ := t
    rw [hd, hfl] at h
    simp only at h
    obtain ⟨hs, h⟩ := chk_ok h
    simp only [Bool.and_eq_true] at hs
    obtain ⟨I', hI', hop, ha⟩ := directCall_inst hd
    have : cx.instAt r.inst = some I := by unfold Cx.instAt; rw [hfl]; rfl
    rw [this] at hI'; cases hI'
    refine ⟨g, os, hop, ha, hs.2, ?_⟩
    intro ys hys c hc
    rw [hc] at h
    simp only at h
    obtain ⟨hn, h⟩ := chk_ok h
    simp only [Bool.and_eq_true, beq_iff_eq] at hn
    obtain ⟨out, hm, _⟩ := E.bind_ok h
    have H := here_of hok hwf hpre h₀ hr (pt_inst hok hfl)
    refine rows_of_call (g := g) H.inv.typed hys ?_
    intro k hk
    obtain ⟨y, hy⟩ := mapM_ok hm k (List.mem_range.mpr (by omega))
    cases hcg : w.cg[r.rlo + k]? with
    | none => rw [hcg] at hy; cases hy
    | some cg =>
      rw [hcg] at hy
      simp only at hy
      obtain ⟨goal, hg, hp⟩ := E.bind_ok hy
      cases y
      exact ⟨goal, hg, proves_sound H hp⟩

theorem cxOk_full {c : FnCert} (h : CxOk M c.w cx) : CxOk M c.full cx :=
  ⟨h.hM, h.hf, h.hfn, h.hbody, h.hnb, h.hpos, h.hnv, h.hfl, h.hdefInst, h.hdefBlk,
    h.hinCount, h.hinFrom, h.hinThen, h.hret, h.reachS, h.enc⟩

theorem certPlan_parts {c : FnCert} {p : FnPlan} (h : certPlan M cs c = .ok p) :
    ∃ out cx es js, checkFunc M c.w = .ok out ∧ newCx M c.w = .ok cx ∧
      Cx.rows (·.inst) (fun r p => ({ cx with assume := true } : Cx).checkRow c.full r p) c.w.ent none = .ok es ∧
      Cx.rows (·.inst) (fun r p => ({ cx with assume := true } : Cx).checkRow c.full r p) c.inside none = .ok js ∧
      (∀ r ∈ c.calls, ∃ prev u, callMeets M cs cx c.full r prev = .ok u) ∧
      (∀ r ∈ c.insideCalls, ∃ prev u, callMeets M cs { cx with assume := true } c.full r prev = .ok u) ∧
      p = {
        checks := out.insts, jumps := out.jumps, calls := c.calls.map (·.inst),
        entryChecks := out.entry ++ c.inside.map (·.inst), entryJumps := (es ++ js).filterMap id,
        entryCalls := c.insideCalls.map (·.inst) } := by
  unfold certPlan at h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨out, hout, h⟩ := E.bind_ok h
  obtain ⟨cx, hcx, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  obtain ⟨es, hes, h⟩ := E.bind_ok h
  obtain ⟨js, hjs, h⟩ := E.bind_ok h
  obtain ⟨_, hc, h⟩ := E.bind_ok h
  obtain ⟨_, hi, h⟩ := E.bind_ok h
  cases h
  exact ⟨out, cx, es, js, hout, hcx, hes, hjs, rows_ok _ _ _ hc, rows_ok _ _ _ hi, rfl⟩

theorem taken_of_rows {fn : Fn} {bs : List Block} {w' : FnWitness} {rs : List CheckRow} {es : List (Option Nat)}
    (hok : CxOk M w' cx) (hP : cx.prog = ⟨M, fn, bs⟩) (hwf : WF bs) (hty : CondsTyped ⟨M, fn, bs⟩)
    (hpre : cx.assume = true → PreHolds cx w' σ₀) {C : CallRel} (h₀ : Init ⟨M, fn, bs⟩ args σ₀)
    (h : Cx.rows (·.inst) (fun r p => cx.checkRow w' r p) rs none = .ok es) :
    Taken ⟨M, fn, bs⟩ C σ₀ (es.filterMap id) := by
  intro p hp σ c t ta f fa hr ht
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp hp
  cases e
  obtain ⟨r, _, prev, hrow⟩ := rows_out _ _ _ h _ ho
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h₀' : Init cx.prog args σ₀ := by rw [hP]; exact h₀
  obtain ⟨c', t', ta', f', fa', ht', _, hnf⟩ := checkRow_jump hok hwf' hpre (C := C) h₀' hrow
  have hbs : cx.bs = bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]
  have hfn : cx.fn = fn := by rw [show cx.fn = cx.prog.fn from rfl, hP]
  rw [hbs] at ht' hnf
  rw [hfn, hP] at hnf
  have ht₂ : (blockAt bs p).term = .cbr c t ta f fa := ht
  rw [ht₂] at ht'; cases ht'
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (cond_defined (P := ⟨M, fn, bs⟩) hwf hty h₀ hr.reach ht)
  cases β with
  | true => exact hβ
  | false => exact absurd hβ (hnf σ hr.reach)

theorem quiet_of_rows {fn : Fn} {bs : List Block} {w' : FnWitness} {rs : List CheckRow} {es : List (Option Nat)}
    (hok : CxOk M w' cx) (hP : cx.prog = ⟨M, fn, bs⟩) (hwf : WF bs)
    (hpre : cx.assume = true → PreHolds cx w' σ₀) {C : CallRel} (h₀ : Init ⟨M, fn, bs⟩ args σ₀)
    (h : Cx.rows (·.inst) (fun r p => cx.checkRow w' r p) rs none = .ok es) :
    ∀ q ∈ rs.map (·.inst), Quiet ⟨M, fn, bs⟩ C σ₀ q := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨prev, o, hrow⟩ := rows_ok _ _ _ h r hr
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h₀' : Init cx.prog args σ₀ := by rw [hP]; exact h₀
  have := checkRow_sound hok hwf' hpre (C := C) h₀' hrow
  rw [hP] at this
  exact Quiet.of_neverFires this

theorem meet_of_rows {fn : Fn} {bs : List Block} {w' : FnWitness} {rs : List CpRow}
    (hok : CxOk M w' cx) (hP : cx.prog = ⟨M, fn, bs⟩) (hwf : WF bs)
    (hpre : cx.assume = true → PreHolds cx w' σ₀) {X : Nat → Pact} (hX : ∀ g, (X g).pre = (pactOf cs g).pre)
    (h₀ : Init ⟨M, fn, bs⟩ args σ₀) (h : ∀ r ∈ rs, ∃ prev u, callMeets M cs cx w' r prev = .ok u) :
    CallsMeet M X ⟨M, fn, bs⟩ σ₀ (rs.map (·.inst)) := by
  intro q hq b j I σ hfl hr
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
  obtain ⟨prev, u, hrow⟩ := h r hr'
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h₀' : Init cx.prog args σ₀ := by rw [hP]; exact h₀
  have hbs : cx.bs = bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]
  have hfn : cx.fn = fn := by rw [show cx.fn = cx.prog.fn from rfl, hP]
  have hrch : Reach cx.prog (Keeps X) σ₀ (.run b j σ) := by rw [hP]; exact hr.reach
  obtain ⟨g, rest, h1, h2, h3, h4⟩ := callMeets_sound hok hwf' hpre h₀' hrow (by rw [hbs]; exact hfl) hrch
  refine ⟨g, rest, h1, h2, h3, fun ys hys => ?_⟩
  rw [hX]
  unfold pactOf
  cases hc : certOf cs g with
  | none => trivial
  | some c =>
    intro r hr
    rw [rowOn_seen]
    exact h4 ys (by rw [hfn]; exact hys) c hc r hr

theorem planOk_of_accepted {M : Module} {cs : List FnCert} {pl : Plan} (h : Accepted M cs pl)
    (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) : PlanOk M (pactOf cs) pl := by
  intro g P hP
  have ⟨hw, hty⟩ := hwf g P hP
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have hg := h g
  cases hc : certOf cs g with
  | none =>
    rw [hc] at hg
    have hg' : pl g = {} := hg
    rw [hg']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ q hq; cases hq
    · intro _ _ _ p hq; cases hq
    · intro _ _ _ q hq; cases hq
    · intro _ _ _ _ q hq; cases hq
    · intro _ _ _ _ p hq; cases hq
    · intro _ _ _ _ q hq; cases hq
    · intro _ _ _ _ _; unfold pactOf; rw [hc]; trivial
  | some c =>
    rw [hc] at hg
    have hg' : certPlan M cs c = .ok (pl g) := hg
    obtain ⟨out, cx, es, js, hout, hcx, hes, hjs, hcalls, hinside, hpl⟩ := certPlan_parts hg'
    have hfunc := certOf_func hc
    have hf' : M.fns[c.w.func]? = some fn := by rw [hfunc]; exact hf
    have ⟨hok, has⟩ := newCx_ok hcx
    have hPr := cx_prog hok hf' hb
    have hokF := cxOk_full hok
    have hokA : CxOk M c.full { cx with assume := true } := cxOk_assume hokF
    have hPA : ({ cx with assume := true } : Cx).prog = ⟨M, fn, bs⟩ := hPr
    have hassume : ∀ σ₀, cx.assume = true → PreHolds cx c.full σ₀ := by intro _ e; rw [has] at e; cases e
    have hrows : ∀ args σ₀, Init ⟨M, fn, bs⟩ args σ₀ → (pactOf cs g).pre (args.map seen) →
        ({ cx with assume := true } : Cx).assume = true → PreHolds { cx with assume := true } c.full σ₀ := by
      intro args σ₀ h₀ hpre _
      refine preHolds_of_rows (cx := { cx with assume := true }) (args := args) ?_ ?_ ?_
      · show WF ({ cx with assume := true } : Cx).prog.bs; rw [hPA]; exact hw
      · rw [hPA]; exact h₀
      · unfold pactOf at hpre; rw [hc] at hpre
        exact fun r hr => (rowOn_seen args r).mp (hpre r hr)
    rw [hpl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro args σ₀ h₀ q hq
      exact Quiet.of_neverFires ((checkFunc_sound hout hf' hb hw _ h₀).1 q hq)
    · intro args σ₀ h₀
      apply Taken.of_jumpsTrue
      intro p hp σ d t ta f fa hr ht
      obtain ⟨c', t', ta', f', fa', ht', _, hnf⟩ := checkFunc_jumps hout hf' hb hw _ h₀ p hp
      have ht₂ : (blockAt bs p).term = .cbr d t ta f fa := ht
      rw [ht₂] at ht'; cases ht'
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp (cond_defined (P := ⟨M, fn, bs⟩) hw hty h₀ hr ht)
      cases β with
      | true => exact hβ
      | false => exact absurd hβ (hnf σ hr)
    · intro args σ₀ h₀
      exact meet_of_rows hokF hPr hw (hassume σ₀) (fun _ => rfl) h₀ hcalls
    · intro args σ₀ h₀ hpre q hq
      obtain ⟨cx', hcx', _, _, _, _, _, he⟩ := checkFunc_parts hout
      rcases List.mem_append.mp hq with hq | hq
      · rw [he] at hq
        exact quiet_of_rows hokA hPA hw (hrows args σ₀ h₀ hpre) h₀ hes q hq
      · exact quiet_of_rows hokA hPA hw (hrows args σ₀ h₀ hpre) h₀ hjs q hq
    · intro args σ₀ h₀ hpre p hp
      simp only [List.filterMap_append, List.mem_append] at hp
      rcases hp with hp | hp
      · exact taken_of_rows hokA hPA hw hty (hrows args σ₀ h₀ hpre) h₀ hes p hp
      · exact taken_of_rows hokA hPA hw hty (hrows args σ₀ h₀ hpre) h₀ hjs p hp
    · intro args σ₀ h₀ hpre
      exact meet_of_rows hokA hPA hw (hrows args σ₀ h₀ hpre) (fun _ => rfl) h₀ hinside
    · intro _ _ _ _ _; unfold pactOf; rw [hc]; trivial

theorem pactOf_post (cs : List FnCert) (g : Nat) (ys : List Val) (v : Option Val) : (pactOf cs g).post ys v := by
  unfold pactOf; split <;> trivial

theorem accepted_lockstep {M : Module} {cs : List FnCert} {pl : Plan} {F : Foreign} (h : Accepted M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length (apply M pl) F) (.run f₀ []) (.run f₀ []) :=
  removal_lockstep hc (planOk_of_accepted h hwf) (fun g _ _ _ _ => pactOf_post cs g _ _) h₀ hn

theorem accepted_same_results {M : Module} {cs : List FnCert} {pl : Plan} {F : Foreign} (h : Accepted M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (tr : List Event) :
    (∀ v, MReach M.fns.length M F (.run f₀ []) tr (.ret v []) ↔
      MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach M.fns.length M F (.run f₀ []) tr (.trap k) ↔
      MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.trap k)) :=
  removal_same_results hc (planOk_of_accepted h hwf) (fun g _ _ _ _ => pactOf_post cs g _ _) h₀ hn tr

theorem accepted_same_forever {M : Module} {cs : List FnCert} {pl : Plan} {F : Foreign} (h : Accepted M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Forever M.fns.length M F (.run f₀ []) ↔ Forever M.fns.length (apply M pl) F (.run f₀ []) :=
  removal_same_forever hc (planOk_of_accepted h hwf) (fun g _ _ _ _ => pactOf_post cs g _ _) h₀ hn

end

end Calls
