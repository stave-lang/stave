import Calls.Exact

open Checked Model W128

namespace Calls

theorem last_ret {P : Prog} {C : CallRel} {σ₀ : Env} {v : Option Val} (h : Reach P C σ₀ (.ret v)) :
    ∃ b σ o, Reach P C σ₀ (.run b (blockAt P.bs b).insts.length σ) ∧ (blockAt P.bs b).term = .ret o ∧
      evalRet P.fn σ o = some v := by
  cases h with
  | step hr hs =>
    cases hs with
    | inst _ _ _ hi => cases hi
    | br _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
    | cbrT _ _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
    | cbrF _ _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
    | sw _ _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
    | ret hB ht hv => exact ⟨_, _, _, by rw [blockAt_of hB]; exact hr, by rw [blockAt_of hB]; exact ht, hv⟩

section
variable {M : Module} {cs : List FnCert} {w : FnWitness} {cx : Cx} {σ₀ σ : Env} {args : List Val} {blk inst i : Nat}

theorem uniq_pred (hok : CxOk M w cx) {t p : Nat} (h0 : t ≠ 0) (hc : cx.inCount t = 1)
    (hpR : cx.reach p = true) (he : Edge cx.bs p t) : UniqPred cx.prog t p := by
  rw [hok.hinCount] at hc
  obtain ⟨u, fl, hL⟩ := inEdges_one hc
  have key : ∀ w', Reachable cx.bs w' → Edge cx.bs w' t → w' = u := by
    intro w' hw he'
    obtain ⟨fl', hfl'⟩ := mem_succs_iff.mp he'.2
    have hm : (w', fl') ∈ inEdges cx.bs cx.reach t := mem_inEdges.mpr ⟨he'.1, (hok.reachS w' hw).1, hfl'⟩
    rw [hL] at hm; simp at hm; exact hm.1
  have hpu : p = u := by
    obtain ⟨fl', hfl'⟩ := mem_succs_iff.mp he.2
    have hm : (p, fl') ∈ inEdges cx.bs cx.reach t := mem_inEdges.mpr ⟨he.1, hpR, hfl'⟩
    rw [hL] at hm; simp at hm; exact hm.1
  exact ⟨h0, he, fun w' hw he' => (key w' hw he').trans hpu.symm⟩

theorem out_ret (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) (hI : Inv cx.prog σ₀ blk i σ) (hret : cx.retOk = true →
      cx.retBits = 8 ∨ cx.retBits = 16 ∨ cx.retBits = 32 ∨ cx.retBits = 64) {o : Option Opnd}
    {v : Option Val} (hv : evalRet cx.fn σ o = some v) {tk ti : Nat} {p : ValOff}
    (h : cx.sumTerm false 0 [] o tk ti = .ok p) : nodeInt σ p.n + p.k.toInt = termWith args v tk ti := by
  by_cases hp : tk = TM_ZERO ∨ tk = TM_PARAM ∨ tk = TM_LENPARAM
  · have e : cx.sumTerm false 0 [] o tk ti = cx.sumTerm false 0 [] none tk ti := by
      rcases hp with rfl | rfl | rfl <;> rfl
    rw [e] at h
    have ⟨h1, h2⟩ := entry_term hwf h₀ (inv_init hwf h₀).typed h
    rw [entry_node hI (sumTerm_entry h), h1, h2, zero_toInt, Int.add_zero, termWith_term] <;>
      rcases hp with rfl | rfl | rfl <;> decide
  · simp only [not_or] at hp
    obtain ⟨r, rfl, hcase⟩ := sumTerm_result h hp.1 hp.2.1 hp.2.2
    unfold evalRet at hv
    simp only [Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rcases hcase with ⟨rfl, ⟨_, hr, ht⟩ | ⟨e, _⟩⟩ | ⟨rfl, u, rfl, rfl⟩
    · obtain ⟨z, rfl, hz, _⟩ := (tOp_spec (σ := σ) hI.typed (hret hr) ht).2.2 x hx
      simp [termWith, hz]
    · cases e
    · have hσ : σ u = some x := hx
      rw [nodeInt_len _ hσ, zero_toInt]; simp [termWith, TM_RESULT, TM_LENRESULT]

theorem ret_goal (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) (hI : Inv cx.prog σ₀ blk i σ) (hret : cx.retOk = true →
      cx.retBits = 8 ∨ cx.retBits = 16 ∨ cx.retBits = 32 ∨ cx.retBits = 64) {o : Option Opnd}
    {v : Option Val} (hv : evalRet cx.fn σ o = some v) {row : SumRow} {goal : Goal}
    (h : cx.sumGoal false 0 [] o row = .ok goal) (hG : GoalHolds σ goal) : RowOut args v row := by
  unfold Cx.sumGoal at h
  have h' : (do
      let a ← cx.sumTerm false 0 [] o row.ak row.ai
      let b ← cx.sumTerm false 0 [] o row.bk row.bi
      let w1 ← addSub row.w b.k false RJ_OVERFLOW
      let w2 ← addSub w1 a.k true RJ_OVERFLOW
      pure ⟨a.n, b.n, w2⟩ : E Goal) = .ok goal := h
  obtain ⟨a, ha, h'⟩ := E.bind_ok h'
  obtain ⟨b, hb, h'⟩ := E.bind_ok h'
  obtain ⟨w1, h1, h'⟩ := E.bind_ok h'
  obtain ⟨w2, h2, h'⟩ := E.bind_ok h'
  cases h'
  rw [goal_arith₂ h1 h2, out_ret hwf h₀ hI hret hv ha, out_ret hwf h₀ hI hret hv hb] at hG
  exact hG

theorem ret_width (hok : CxOk M w cx) (h : cx.retOk = true) :
    cx.retBits = 8 ∨ cx.retBits = 16 ∨ cx.retBits = 32 ∨ cx.retBits = 64 := by
  have hr := hok.hret
  cases hf : cx.fn.ret with
  | none => rw [hf] at hr; simp only [Prod.mk.injEq] at hr; rw [hr.1] at h; cases h
  | some t =>
    rw [hf] at hr
    simp only at hr
    have e1 : cx.retOk = (intOfTy M t).1 := by rw [← hr]
    have e2 : cx.retBits = (intOfTy M t).2.2 := by rw [← hr]
    rw [e2]; exact intOfTy_width (by rw [← e1]; exact h)

theorem postWith_rows {pf : Prover} {rets : List Nat} : ∀ {l : List (Nat × SumRow)}, postWith cx pf w rets l = .ok () →
    ∀ k row, (k, row) ∈ l → ∀ r ∈ rets, ∃ goal elo en, cx.sumGoal false 0 [] (cx.retOpnd r) row = .ok goal ∧
      pf goal elo en r END = .ok ()
  | [], _, _, _, hm, _, _ => by cases hm
  | _ :: rest, h, k, row, hm, r, hr => by
    unfold postWith at h
    obtain ⟨out, ho, h⟩ := E.bind_ok h
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hr
      have hz : (r, j) ∈ rets.zipIdx := by
        rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hj, e]
      obtain ⟨y, hy⟩ := mapM_ok ho (r, j) hz
      simp only at hy
      split at hy
      · rename_i pa _
        obtain ⟨_, hy⟩ := chk_ok hy
        obtain ⟨goal, hg, hy⟩ := E.bind_ok hy
        cases y
        exact ⟨goal, pa.elo, pa.en, hg, hy⟩
      · cases hy
    · exact postWith_rows h k row hm r hr

theorem ret_mem (hok : CxOk M w cx) {b : Nat} {o : Option Opnd} (hr : Reachable cx.bs b)
    (ht : (blockAt cx.bs b).term = .ret o) : b ∈ cx.retBlocks := by
  have ⟨h1, h2⟩ := hok.reachS b hr
  unfold Cx.retBlocks
  rw [List.mem_filter, List.mem_range]
  exact ⟨h2, by rw [h1, ht]; rfl⟩

theorem goal_of_exact (hok : CxOk M w cx) (hwf : WF cx.bs) (hf : cx.assume = false)
    (h₀ : Init cx.prog args σ₀) {clause ek half : Nat} (hex : ({ cx with assume := true } : Cx).exactEntry w clause ek half = .ok ())
    (hrows : ∀ r ∈ w.ent, ∃ prev o, checkWith { cx with assume := true } (proverIn cs { cx with assume := true } w) r prev = .ok o)
    {b : Nat} (hb : b ∈ cx.retBlocks) (hr : Reach cx.prog (Keeps (pactWith M cs)) σ₀ (.run b i σ))
    {row : Goal} (hrow : cx.preGoal w false 0 [] clause = .ok row) : GoalHolds σ₀ row := by
  unfold Cx.exactEntry at hex
  cases he : w.ent[ek]? with
  | none => rw [he] at hex; cases hex
  | some er =>
    rw [he] at hex
    simp only at hex
    obtain ⟨⟨blk, inst, goals, jump⟩, hrc, hex⟩ := E.bind_ok hex
    simp only at hex
    obtain ⟨hc1, hex⟩ := chk_ok hex
    obtain ⟨hc2, hex⟩ := chk_ok hex
    obtain ⟨hc3, hex⟩ := chk_ok hex
    obtain ⟨hc4, hex⟩ := chk_ok hex
    obtain ⟨⟨gw, cited⟩, hloop, hex⟩ := E.bind_ok hex
    simp only at hex
    have hc5 := chk_eq hex
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc1 hc3 hc5
    obtain ⟨hcited, hsum⟩ := hc5
    subst hcited
    obtain ⟨prev, o, hchk⟩ := hrows er (List.mem_of_getElem? he)
    obtain ⟨blk', inst', goals', hrc', hp0, hp1⟩ := checkWith_parts hchk
    rw [hrc] at hrc'; cases hrc'
    have hokA := cxOk_assume hok
    cases hct : ({ cx with assume := true } : Cx).contract er.inst with
    | none => rw [hct] at hc1; exact absurd rfl hc1.1.1.1
    | some pc =>
      obtain ⟨p, cond⟩ := pc
      rw [hct] at hc1 hc2
      obtain ⟨fb, j, I, _, _, _, hfb, t, ta, fa, hterm, htf⟩ := contract_spec hct
      have hterm' : (blockAt cx.bs p).term = .cbr cond t ta fb fa := hterm
      simp only [hterm'] at hc1 hc2
      rcases readCheck_cases hrc with ⟨_, _, _, _, _, _, _, hq, hop, _⟩ | ⟨cond', hct', rfl, _, hcg⟩
      · exfalso
        have := contract_spec hct
        obtain ⟨fb', j', I', hq', _⟩ := this
        rw [hq] at hq'; cases hq'
        unfold Cx.contract at hct
        rw [hq] at hct
        simp only at hct
        rw [iteT (by rw [hop]; rfl)] at hct; cases hct
      rw [hct] at hct'; cases hct'
      have hdom : Dom cx.bs t b := hok.enc t b (List.all_eq_true.mp hc2 b hb)
      obtain ⟨hpl, hpR⟩ : blk < cx.bs.length ∧ cx.reach blk = true := by
        rw [show cx.inFrom fb = _ from hok.hinFrom fb] at hfb
        cases hl : (inEdges cx.bs cx.reach fb).head? with
        | none => rw [hl] at hfb; cases hfb
        | some z =>
          rw [hl] at hfb; cases hfb
          have := mem_inEdges.mp (List.mem_of_mem_head? hl)
          exact ⟨this.1, this.2.1⟩
      have hu := uniq_pred hok hc1.1.1.1 hc1.1.2 hpR ⟨hpl, by rw [hterm']; simp [Term.succs]⟩
      obtain ⟨σ', hr', hcv⟩ := passed_branch (P := cx.prog) hwf h₀ hu hterm' htf hr hdom
      have H := here_of (inst := END) hok hwf (fun e => by rw [hf] at e; cases e) h₀ hr' (pt_end hok)
      have hG : GoalsHold σ' goals := (condGoals_iff H hcg (cond_avail hok hwf h₀ hr' hterm') hcv).mpr rfl
      have hreq : ∀ ei e, w.e[ei]? = some e → edgeIn cs { cx with assume := true } w ei blk END = .ok () →
          e.sk = SRC_REQUIRES → e.sa = clause → e.frm = row.a ∧ e.to = row.b ∧ e.w = row.w := by
        intro ei e he' hed hs hsa
        unfold edgeIn at hed
        rw [he'] at hed
        simp only at hed
        rw [iteF (by rw [hs]; decide)] at hed
        obtain ⟨g, hg, h1, h2, h3⟩ := requires_edge he' hs hed
        rw [hsa, hrow] at hg; cases hg
        exact ⟨h1, h2, h3⟩
      have hexa : ∀ ei e, w.e[ei]? = some e → edgeIn cs { cx with assume := true } w ei blk END = .ok () →
          ExactSource e.sk → nodeInt σ' e.frm - nodeInt σ' e.to = e.w.toInt := by
        intro ei e he' hed hs
        unfold edgeIn at hed
        rw [he'] at hed
        simp only at hed
        rw [iteF (by rcases hs with hs | hs | hs | hs <;> rw [hs] <;> decide)] at hed
        exact exact_edge H he' hs hed
      have hrow' : GoalHolds σ' row := by
        by_cases hh : half = 0
        · subst hh
          simp only [beq_self_eq_true, ↓reduceIte] at hloop hsum
          exact exact_goal hreq hexa hp0 hloop hsum hG.1
        · have hn : goals.n = 2 := by
            rcases hcg with ⟨_, _, e⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, e⟩⟩
            · rw [e] at hc3; simp only at hc3; omega
            · rw [e]
            · rw [e] at hc3; simp only at hc3; omega
            · rw [e] at hc3; simp only at hc3; omega
          rw [iteF (by simpa using hh), iteF (by simpa using hh)] at hloop
          rw [iteF (by simpa using hh)] at hsum
          exact exact_goal hreq hexa (hp1 hn) hloop hsum (hG.2 hn)
      have hpe := preGoal_entry hrow
      unfold GoalHolds at hrow' ⊢
      rw [← entry_node H.inv hpe.1, ← entry_node H.inv hpe.2]
      exact hrow'

theorem from_reach (hok : CxOk M w cx) {t u : Nat} (h : cx.inFrom t = some u) : u < cx.bs.length ∧ cx.reach u = true := by
  rw [hok.hinFrom] at h
  cases hl : (inEdges cx.bs cx.reach t).head? with
  | none => rw [hl] at h; cases h
  | some z =>
    rw [hl] at h; cases h
    have := mem_inEdges.mp (List.mem_of_mem_head? hl)
    exact ⟨this.1, this.2.1⟩

theorem surelyTrue_sound (hok : CxOk M w cx) (hwf : WF cx.bs) {C : CallRel} (h₀ : Init cx.prog args σ₀) {k b : Nat}
    (hk : surelyTrue cx k = true) (hb : b ∈ cx.retBlocks) (hr : Reach cx.prog C σ₀ (.run b i σ)) :
    args[k]? = some (.bool true) := by
  unfold surelyTrue at hk
  cases hp : (blockAt cx.bs 0).params[k]? with
  | none => rw [hp] at hk; cases hk
  | some p =>
    rw [hp] at hk
    simp only at hk
    obtain ⟨t, _, ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hk b hb)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨h0, hc⟩, he⟩, hm⟩ := ht
    cases hf : cx.inFrom t with
    | none => rw [hf] at hm; cases hm
    | some u =>
      rw [hf] at hm
      simp only at hm
      split at hm
      · rename_i q tt ta ff fa hterm
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hm
        obtain ⟨⟨rfl, rfl⟩, hne⟩ := hm
        have ⟨hu, hur⟩ := from_reach hok hf
        have hU := uniq_pred hok h0 hc hur ⟨hu, by rw [hterm]; simp [Term.succs]⟩
        obtain ⟨σ', hr', hcv⟩ := passed_branch (P := cx.prog) hwf h₀ hU hterm hne hr (hok.enc _ _ he)
        obtain ⟨x, hx, hσ⟩ := entry_param hwf h₀ hp
        have hent := (inv_reach (P := cx.prog) hwf h₀ hr').entry q (List.mem_of_getElem? hp)
        have hq : σ' q = some x := hent.trans hσ
        unfold condVal at hcv
        simp only [hq] at hcv
        split at hcv
        · rename_i b' e; cases e; cases hcv; exact hx
        · cases hcv
      · cases hm

theorem rowOn_of_goal (hwf : WF cx.bs) (h₀ : Init cx.prog args σ₀) {k : Nat} {goal : Goal} {row : SumRow}
    (hr : w.pre[k]? = some row) (h : cx.preGoal w false 0 [] k = .ok goal) (hG : GoalHolds σ₀ goal) : RowOn args row := by
  have hT : Typed cx.prog σ₀ := (inv_init hwf h₀).typed
  obtain ⟨row', a, b, hr', ha, hb, hiff⟩ := preGoal_row h
  rw [hr] at hr'; cases hr'
  have ⟨ea, za⟩ := entry_term hwf h₀ hT ha
  have ⟨eb, zb⟩ := entry_term hwf h₀ hT hb
  rw [hiff, ea, eb, za, zb, zero_toInt] at hG
  unfold RowOn
  omega

variable {fn : Fn} {bs : List Block} {C : CallRel}

theorem taken_with (hok : CxOk M w cx) (hP : cx.prog = ⟨M, fn, bs⟩) (hwf : WF bs) (hty : CondsTyped ⟨M, fn, bs⟩)
    (hpre : cx.assume = true → PreHolds cx w σ₀) (h₀ : Init ⟨M, fn, bs⟩ args σ₀) {pf : Prover} (hpf : Right cx C σ₀ pf)
    {rs : List CheckRow} {es : List (Option Nat)} (h : Cx.rows (·.inst) (checkWith cx pf) rs none = .ok es) :
    Taken ⟨M, fn, bs⟩ C σ₀ (es.filterMap id) := by
  intro p hp σ c t ta f fa hr ht
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp hp
  cases e
  obtain ⟨r, _, prev, hrow⟩ := rows_out _ _ _ h _ ho
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h₀' : Init cx.prog args σ₀ := by rw [hP]; exact h₀
  obtain ⟨c', t', ta', f', fa', _, ht', _, hnf⟩ := checkWith_cond hok hwf' hpre h₀' hpf hrow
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

theorem quiet_with (hok : CxOk M w cx) (hP : cx.prog = ⟨M, fn, bs⟩) (hwf : WF bs)
    (hpre : cx.assume = true → PreHolds cx w σ₀) (h₀ : Init ⟨M, fn, bs⟩ args σ₀) {pf : Prover} (hpf : Right cx C σ₀ pf)
    {rs : List CheckRow} {es : List (Option Nat)} (h : Cx.rows (·.inst) (checkWith cx pf) rs none = .ok es) :
    ∀ q ∈ rs.map (·.inst), Quiet ⟨M, fn, bs⟩ C σ₀ q := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨prev, o, hrow⟩ := rows_ok _ _ _ h r hr
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h₀' : Init cx.prog args σ₀ := by rw [hP]; exact h₀
  have := checkWith_sound hok hwf' hpre h₀' hpf hrow
  rw [hP] at this
  exact Quiet.of_neverFires this

theorem meet_with (hok : CxOk M w cx) (hP : cx.prog = ⟨M, fn, bs⟩) (hwf : WF bs) (h₀ : Init ⟨M, fn, bs⟩ args σ₀)
    {pf : Prover} (hpf : Right cx (Keeps (pactWith M cs)) σ₀ pf) {rs : List CpRow}
    (h : ∀ r ∈ rs, ∃ prev u, meetsWith cs cx pf w r prev = .ok u) :
    CallsMeet M (pactWith M cs) ⟨M, fn, bs⟩ σ₀ (rs.map (·.inst)) := by
  intro q hq b j I σ hfl hr
  obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hq
  obtain ⟨prev, u, hrow⟩ := h r hr'
  have hwf' : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]; exact hwf
  have h₀' : Init cx.prog args σ₀ := by rw [hP]; exact h₀
  have hbs : cx.bs = bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]
  have hfn : cx.fn = fn := by rw [show cx.fn = cx.prog.fn from rfl, hP]
  have hrch : Reach cx.prog (Keeps (pactWith M cs)) σ₀ (.run b j σ) := by rw [hP]; exact hr.reach
  obtain ⟨g, rest, h1, h2, h3, h4⟩ := meetsWith_sound hok hwf' h₀' hpf hrow (by rw [hbs]; exact hfl) hrch
  refine ⟨g, rest, h1, h2, h3, fun ys hys => ?_⟩
  unfold pactWith
  cases hc : certOf cs g with
  | none => trivial
  | some c =>
    intro r hr
    rw [rowOn_seen]
    exact h4 ys (by rw [hfn]; exact hys) c hc r hr

theorem certPlanWith_parts {c : FnCert} {p : FnPlan} (h : certPlanWith M cs c = .ok p) :
    ∃ cx rs es js, newCx M c.w = .ok cx ∧
      (∀ k, k < c.full.pre.length → ∃ g, cx.preGoal c.full false 0 [] k = .ok g) ∧
      Cx.rows (·.inst) (checkWith cx (proverIn cs cx c.w)) c.w.rm none = .ok rs ∧
      Cx.rows (·.inst) (checkWith { cx with assume := true } (proverIn cs { cx with assume := true } c.w)) c.w.ent none = .ok es ∧
      (∀ p ∈ Cx.entryRows c.w, ({ cx with assume := true } : Cx).exactEntry c.w p.1 p.2.entry p.2.half = .ok ()) ∧
      Cx.rows (·.inst) (checkWith { cx with assume := true } (proverIn cs { cx with assume := true } c.full)) c.inside none = .ok js ∧
      postWith cx (proverIn cs cx c.w) c.w cx.retBlocks (c.w.post.zipIdx.map (fun p => (p.2, p.1))) = .ok () ∧
      (∀ r ∈ c.calls, ∃ prev u, meetsWith cs cx (proverIn cs cx c.w) c.w r prev = .ok u) ∧
      (∀ r ∈ c.insideCalls, ∃ prev u, meetsWith cs { cx with assume := true } (proverIn cs { cx with assume := true } c.full) c.full r prev = .ok u) ∧
      p = {
        checks := c.w.rm.map (·.inst), jumps := rs.filterMap id, calls := c.calls.map (·.inst),
        entryChecks := c.w.ent.map (·.inst) ++ c.inside.map (·.inst), entryJumps := (es ++ js).filterMap id,
        entryCalls := c.insideCalls.map (·.inst) } := by
  unfold certPlanWith at h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨cx, hcx, h⟩ := E.bind_ok h
  obtain ⟨_, hpre, h⟩ := E.bind_ok h
  obtain ⟨rs, hrs, h⟩ := E.bind_ok h
  obtain ⟨es, hes, h⟩ := E.bind_ok h
  obtain ⟨_, hex, h⟩ := E.bind_ok h
  obtain ⟨js, hjs, h⟩ := E.bind_ok h
  obtain ⟨_, hpo, h⟩ := E.bind_ok h
  obtain ⟨_, hc, h⟩ := E.bind_ok h
  obtain ⟨_, hi, h⟩ := E.bind_ok h
  cases h
  exact ⟨cx, rs, es, js, hcx, fun k hk => mapM_ok hpre k (List.mem_range.mpr hk), hrs, hes,
    fun p hp => (mapM_ok hex p hp).elim (fun _ h => h), hjs, hpo, rows_ok _ _ _ hc, rows_ok _ _ _ hi, rfl⟩

theorem pre_full {c : FnCert} {k : Nat} {row : SumRow} (h : c.w.pre[k]? = some row) : c.full.pre[k]? = some row := by
  unfold FnCert.full
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem preGoal_full {c : FnCert} {k : Nat} (h : k < c.w.pre.length) :
    cx.preGoal c.full false 0 [] k = cx.preGoal c.w false 0 [] k := by
  unfold Cx.preGoal
  rw [pre_full (List.getElem?_eq_getElem h), List.getElem?_eq_getElem h]

theorem planOk_with {pl : Plan} (h : AcceptedWith M cs pl)
    (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) :
    PlanOk M (pactWith M cs) pl := by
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
    · intro _ _ _ _ _; unfold pactWith; rw [hc]; trivial
  | some c =>
    rw [hc, hP] at hg
    have hg' : certPlanWith M cs c = .ok (pl g) := hg
    obtain ⟨cx, rs, es, js, hcx, hpgs, hrs, hes, hex, hjs, hpo, hcalls, hinside, hpl⟩ := certPlanWith_parts hg'
    have hf' : M.fns[c.w.func]? = some fn := by rw [certOf_func hc]; exact hf
    have ⟨hok, has⟩ := newCx_ok hcx
    have hPr := cx_prog hok hf' hb
    have hokF := cxOk_full hok
    have hokA : CxOk M c.w { cx with assume := true } := cxOk_assume hok
    have hokFA : CxOk M c.full { cx with assume := true } := cxOk_assume hokF
    have hPA : ({ cx with assume := true } : Cx).prog = ⟨M, fn, bs⟩ := hPr
    have hwfx : WF cx.bs := by rw [show cx.bs = cx.prog.bs from rfl, hPr]; exact hw
    have no : ∀ {s : FnWitness} {σ₀ : Env}, cx.assume = true → PreHolds cx s σ₀ := by intro _ _ e; rw [has] at e; cases e
    have hxi : ∀ {args σ₀}, Init ⟨M, fn, bs⟩ args σ₀ → Init cx.prog args σ₀ := by intro _ _ h; rw [hPr]; exact h
    have hfull : ∀ {args σ₀}, Init ⟨M, fn, bs⟩ args σ₀ → (pactWith M cs g).pre (args.map seen) →
        ({ cx with assume := true } : Cx).assume = true → PreHolds { cx with assume := true } c.full σ₀ := by
      intro args σ₀ h₀ hpre _
      refine preHolds_of_rows (cx := { cx with assume := true }) (args := args) hwfx (hxi h₀) ?_
      unfold pactWith at hpre; rw [hc] at hpre
      exact fun r hr => (rowOn_seen args r).mp (hpre r hr)
    have hown : ∀ {args σ₀}, Init ⟨M, fn, bs⟩ args σ₀ → (pactWith M cs g).pre (args.map seen) →
        ({ cx with assume := true } : Cx).assume = true → PreHolds { cx with assume := true } c.w σ₀ := by
      intro args σ₀ h₀ hpre _
      refine preHolds_of_rows (cx := { cx with assume := true }) (args := args) hwfx (hxi h₀) ?_
      unfold pactWith at hpre; rw [hc] at hpre
      exact fun r hr => (rowOn_seen args r).mp (hpre r (List.mem_append_left _ hr))
    rw [hpl]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro args σ₀ h₀
      exact quiet_with hok hPr hw no h₀ (proverIn_right hok hwfx no (hxi h₀)) hrs
    · intro args σ₀ h₀
      exact taken_with hok hPr hw hty no h₀ (proverIn_right hok hwfx no (hxi h₀)) hrs
    · intro args σ₀ h₀
      exact meet_with hok hPr hw h₀ (proverIn_right hok hwfx no (hxi h₀)) hcalls
    · intro args σ₀ h₀ hpre q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact quiet_with hokA hPA hw (hown h₀ hpre) h₀ (proverIn_right hokA hwfx (hown h₀ hpre) (hxi h₀)) hes q hq
      · exact quiet_with hokFA hPA hw (hfull h₀ hpre) h₀ (proverIn_right hokFA hwfx (hfull h₀ hpre) (hxi h₀)) hjs q hq
    · intro args σ₀ h₀ hpre p hp
      simp only [List.filterMap_append, List.mem_append] at hp
      rcases hp with hp | hp
      · exact taken_with hokA hPA hw hty (hown h₀ hpre) h₀ (proverIn_right hokA hwfx (hown h₀ hpre) (hxi h₀)) hes p hp
      · exact taken_with hokFA hPA hw hty (hfull h₀ hpre) h₀ (proverIn_right hokFA hwfx (hfull h₀ hpre) (hxi h₀)) hjs p hp
    · intro args σ₀ h₀ hpre
      exact meet_with hokFA hPA hw h₀ (proverIn_right hokFA hwfx (hfull h₀ hpre) (hxi h₀)) hinside
    · intro args σ₀ v h₀ hr
      obtain ⟨b, σ, o, hrb, hterm, hv⟩ := last_ret hr.reach
      have hrb' : Reach cx.prog (Keeps (pactWith M cs)) σ₀ (.run b (blockAt cx.bs b).insts.length σ) := by
        rw [hPr, show cx.bs = cx.prog.bs from rfl, hPr]; exact hrb
      have hterm' : (blockAt cx.bs b).term = .ret o := by
        rw [show cx.bs = cx.prog.bs from rfl, hPr]; exact hterm
      have hv' : evalRet cx.fn σ o = some v := by rw [show cx.fn = cx.prog.fn from rfl, hPr]; exact hv
      have hI := inv_reach (P := cx.prog) hwfx (hxi h₀) hrb'
      have hmem := ret_mem hok hI.reach hterm'
      unfold pactWith
      rw [hc]
      refine ⟨fun r hr => ?_, fun r hr hk => ?_, fun k hk => ?_⟩
      · rw [rowOut_seen]
        obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp hr
        have hz : (k, r) ∈ c.w.post.zipIdx.map (fun p => (p.2, p.1)) := by
          rw [List.mem_map]
          exact ⟨(r, k), by rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hk, e], rfl⟩
        obtain ⟨goal, elo, en, hgoal, hpf⟩ := postWith_rows hpo k r hz b hmem
        unfold Cx.retOpnd at hgoal
        rw [hterm'] at hgoal
        exact ret_goal hwfx (hxi h₀) hI (ret_width hok) hv' hgoal
          (proverIn_right hok hwfx no (hxi h₀) _ _ _ _ hrb' (pt_end hok) _ _ _ hpf)
      · rw [rowOn_seen]
        obtain ⟨k, hlt, e⟩ := List.mem_iff_getElem.mp hr
        have hget : c.w.pre[k]? = some r := by rw [List.getElem?_eq_getElem hlt, e]
        obtain ⟨goal, hgoal⟩ := hpgs k (by unfold FnCert.full; rw [List.length_append]; omega)
        rw [preGoal_full hlt] at hgoal
        have hentry : (k, r) ∈ Cx.entryRows c.w := by
          unfold Cx.entryRows
          rw [List.mem_filter, List.mem_map]
          exact ⟨⟨(r, k), by rw [List.mk_mem_zipIdx_iff_getElem?]; exact hget, rfl⟩, hk⟩
        exact rowOn_of_goal hwfx (hxi h₀) hget hgoal
          (goal_of_exact hok hwfx has (hxi h₀) (hex _ hentry) (rows_ok _ _ _ hes) hmem hrb' hgoal)
      · rw [get_true]
        unfold asserted at hk
        rw [hcx] at hk
        exact surelyTrue_sound hok hwfx (hxi h₀) hk hmem hrb'

theorem accepted_with_lockstep {pl : Plan} {F : Foreign} (h : AcceptedWith M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) (hF : ForeignKeeps M (pactWith M cs) F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length (apply M pl) F) (.run f₀ []) (.run f₀ []) :=
  removal_lockstep hc (planOk_with h hwf) hF h₀ hn

theorem tested_with_lockstep {pl : Plan} (F : Foreign) (h : AcceptedWith M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M (tested (pactWith M cs) F))
      (GStep M.fns.length (apply M pl) (tested (pactWith M cs) F)) (.run f₀ []) (.run f₀ []) :=
  accepted_with_lockstep h hc hwf (tested_answers_keep M _ F) h₀ hn

theorem accepted_with_same_results {pl : Plan} {F : Foreign} (h : AcceptedWith M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) (hF : ForeignKeeps M (pactWith M cs) F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (tr : List Event) :
    (∀ v, MReach M.fns.length M F (.run f₀ []) tr (.ret v []) ↔
      MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach M.fns.length M F (.run f₀ []) tr (.trap k) ↔
      MReach M.fns.length (apply M pl) F (.run f₀ []) tr (.trap k)) :=
  removal_same_results hc (planOk_with h hwf) hF h₀ hn tr

theorem tested_with_same_results {pl : Plan} (F : Foreign) (h : AcceptedWith M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (tr : List Event) :
    (∀ v, MReach M.fns.length M (tested (pactWith M cs) F) (.run f₀ []) tr (.ret v []) ↔
      MReach M.fns.length (apply M pl) (tested (pactWith M cs) F) (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach M.fns.length M (tested (pactWith M cs) F) (.run f₀ []) tr (.trap k) ↔
      MReach M.fns.length (apply M pl) (tested (pactWith M cs) F) (.run f₀ []) tr (.trap k)) :=
  accepted_with_same_results h hc hwf (tested_answers_keep M _ F) h₀ hn tr

theorem accepted_with_same_forever {pl : Plan} {F : Foreign} (h : AcceptedWith M cs pl)
    (hc : Closed M) (hwf : ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) (hF : ForeignKeeps M (pactWith M cs) F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Forever M.fns.length M F (.run f₀ []) ↔ Forever M.fns.length (apply M pl) F (.run f₀ []) :=
  removal_same_forever hc (planOk_with h hwf) hF h₀ hn

end

end Calls
