import Checked.Proves

/-! # What a check row and a refuted row mean -/

namespace Checked

open W128

/-- The instruction at flat index `q` does nothing whenever it runs: a bounds check passes, and
an instruction in a block that is never reached never runs. -/
def NeverFires (P : Prog) (C : CallRel) (σ0 : Env) (q : Nat) : Prop :=
  ∀ b j I σ xs, (flat P.bs)[q]? = some (b, j, I) → Reach P C σ0 (.run b j σ) →
    evalArgs P.fn σ I.args = some xs → instSem P.M P.fn I xs = .unit

/-- The contract call at flat index `q` sits alone in block `fb`, the `else` target of the `cbr`
ending block `p`, and that condition is never true when the `cbr` runs: every step from it goes
to the call. -/
def AlwaysFails (P : Prog) (C : CallRel) (σ0 : Env) (q : Nat) : Prop :=
  ∀ fb j I, (flat P.bs)[q]? = some (fb, j, I) → ∃ p c t ta fa,
    (blockAt P.bs p).term = .cbr c t ta fb fa ∧ t ≠ fb ∧
    ∀ σ, Reach P C σ0 (.run p (blockAt P.bs p).insts.length σ) → condVal P.fn σ c ≠ some true

def GoalsHold (σ : Env) (gs : Goals) : Prop := GoalHolds σ gs.g0 ∧ (gs.n = 2 → GoalHolds σ gs.g1)

/-- The goals `readCheck` derives from a `cbr` condition. -/
def CondGoals (cx : Cx) (cond : Opnd) (goals : Goals) : Prop :=
  (∃ bv, cx.boolConst cond = some bv ∧
    goals = ⟨1, ⟨NZERO, NZERO, if bv then zero else neg1⟩, ⟨NZERO, NZERO, if bv then zero else neg1⟩⟩) ∨
  (∃ rel ox oy x y ut, cx.compare cond true = .ok (rel, ox, oy) ∧ cx.pair ox oy = .ok (x, y, ut) ∧
    ((rel = 4 ∧ ∃ g0 g1, leGoal x y zero = .ok g0 ∧ leGoal y x zero = .ok g1 ∧ goals = ⟨2, g0, g1⟩) ∨
     (rel = 5 ∧ ox = oy ∧ ∃ g, leGoal x y one = .ok g ∧ goals = ⟨1, g, g⟩) ∨
     (rel ≠ 4 ∧ rel ≠ 5 ∧ ∃ g, leGoal (if rel % 2 == 0 then x else y) (if rel % 2 == 0 then y else x)
        (if rel == 0 || rel == 3 then one else zero) = .ok g ∧ goals = ⟨1, g, g⟩)))

theorem le_goal_iff {σ : Env} {A B : ValOff} {s : W128} {g : Goal} (hg : leGoal A B s = .ok g) {za zb : Int}
    (ha : za = nodeInt σ A.n + A.k.toInt) (hb : zb = nodeInt σ B.n + B.k.toInt) :
    GoalHolds σ g ↔ za + s.toInt ≤ zb := by
  have ⟨e1, e2, e3⟩ := leGoal_spec hg
  unfold GoalHolds
  rw [e1, e2, e3]
  constructor <;> intro h <;> omega

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 σ : Env} {blk inst i : Nat}

theorem condGoals_iff (H : Here M w cx σ0 blk inst i σ) {cond : Opnd} {goals : Goals} (hc : CondGoals cx cond goals)
    (hav : ∀ v, cond = .val v → AvailV cx.prog v blk i) {β : Bool} (hβ : condVal cx.fn σ cond = some β) :
    GoalsHold σ goals ↔ β = true := by
  rcases hc with ⟨bv, hb, rfl⟩ | ⟨rel, ox, oy, x, y, ut, hcmp, hp, hg⟩
  · rw [boolConst_sound H hb hav hβ]
    unfold GoalsHold GoalHolds
    dsimp only
    rw [nodeInt_NZERO, Int.sub_self]
    cases bv
    · rw [iteF (show ¬ (false = true) by decide), neg1_toInt]; decide
    · rw [iteT rfl, zero_toInt]; decide
  · obtain ⟨hrel, _, vx, vy, hvx, hvy, hR⟩ := compare_sound H hcmp hav hβ
    obtain ⟨_, _, dx, dy, _⟩ := pair_spec H.inv.typed hp
    obtain ⟨a, rfl, ea, _⟩ := dx vx hvx
    obtain ⟨b, rfl, eb, _⟩ := dy vy hvy
    have hR' := hR a b rfl rfl
    have hβR : β = RelB rel a b := by cases β <;> simpa using hR'.symm
    rw [hβR]
    rcases hg with ⟨rfl, g0, g1, h0, h1, rfl⟩ | ⟨rfl, hxy, g, h0, rfl⟩ | ⟨h4, h5, g, h0, rfl⟩
    · unfold GoalsHold
      rw [le_goal_iff h0 ea eb, le_goal_iff h1 eb ea, zero_toInt]
      simp only [RelB, decide_eq_true_eq]
      constructor
      · intro ⟨p, q⟩; have := q trivial; omega
      · intro e; exact ⟨by omega, fun _ => by omega⟩
    · -- `x != x` of one operand: one value on both sides, so neither the goal nor the compare holds.
      have hab : a = b := by
        rw [hxy] at hvx
        have hv := hvx.symm.trans hvy
        simp only [Option.some.injEq, Val.int.injEq] at hv
        exact hv
      unfold GoalsHold
      have hne : ¬ ((1 : Nat) = 2) := by decide
      simp only [hne, false_implies, and_true]
      rw [le_goal_iff h0 ea eb, one_toInt]
      subst hab
      simp only [RelB]
      constructor
      · intro h; omega
      · intro h; simp at h
    · unfold GoalsHold
      have hne : ¬ ((1 : Nat) = 2) := by decide
      simp only [hne, false_implies, and_true]
      have : rel = 0 ∨ rel = 1 ∨ rel = 2 ∨ rel = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp only [Nat.zero_mod, Nat.one_mod, Nat.reduceMod,
        beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, Bool.or_true, Bool.or_false, Bool.false_eq_true] at h0 <;>
        first
        | rw [le_goal_iff h0 ea eb, one_toInt]; simp only [RelB, decide_eq_true_eq]; omega
        | rw [le_goal_iff h0 ea eb, zero_toInt]; simp only [RelB, decide_eq_true_eq]; omega
        | rw [le_goal_iff h0 eb ea, one_toInt]; simp only [RelB, decide_eq_true_eq]; omega
        | rw [le_goal_iff h0 eb ea, zero_toInt]; simp only [RelB, decide_eq_true_eq]; omega

theorem readCheck_cases {q blk inst : Nat} {goals : Goals} {jump : Option Nat}
    (h : cx.readCheck q = .ok (blk, inst, goals, jump)) :
    (∃ j I o0 o1 a b g, cx.fl[q]? = some (blk, j, I) ∧ I.op = .checkBounds ∧ I.args = [o0, o1] ∧
      cx.uOp o0 = .ok a ∧ cx.uOp o1 = .ok b ∧ leGoal a b one = .ok g ∧ inst = q ∧ goals = ⟨1, g, g⟩ ∧
      jump = none) ∨
    (∃ cond, cx.contract q = some (blk, cond) ∧ inst = END ∧ jump = some blk ∧ CondGoals cx cond goals) := by
  unfold Cx.readCheck at h
  cases hq : cx.fl[q]? with
  | none => rw [hq] at h; cases h
  | some e =>
    obtain ⟨bk, j, I⟩ := e
    rw [hq] at h
    simp only at h
    by_cases he : (!cx.encloses bk bk) = true
    · rw [iteT he] at h; cases h
    rw [iteF he] at h
    by_cases hb : (I.op == .checkBounds) = true
    · rw [iteT hb] at h
      match ha : I.args, h with
      | [o0, o1], h =>
        simp only at h
        obtain ⟨a, h1, h⟩ := E.bind_ok h
        obtain ⟨b, h2, h⟩ := E.bind_ok h
        obtain ⟨g, h3, h⟩ := E.bind_ok h
        cases h
        exact .inl ⟨j, I, o0, o1, a, b, g, rfl, by simpa using hb, ha, h1, h2, h3, rfl, rfl, rfl⟩
      | [], h | [_], h | _ :: _ :: _ :: _, h => simp only at h; cases h
    rw [iteF hb] at h
    cases hc : (if (I.op == .call) = true then cx.contract q else none) with
    | none => rw [hc] at h; cases h
    | some pc =>
      obtain ⟨p, cond⟩ := pc
      rw [hc] at h
      simp only at h
      have hct : cx.contract q = some (p, cond) := by
        by_cases e : (I.op == .call) = true
        · rw [iteT e] at hc; exact hc
        · rw [iteF e] at hc; cases hc
      cases hbc : cx.boolConst cond with
      | some bv =>
        rw [hbc] at h
        simp only at h
        cases h
        exact .inr ⟨cond, hct, rfl, rfl, .inl ⟨bv, hbc, rfl⟩⟩
      | none =>
        rw [hbc] at h
        simp only at h
        obtain ⟨⟨rel, ox, oy⟩, hcmp, h⟩ := E.bind_ok h
        simp only at h
        obtain ⟨⟨x, y, ut⟩, hp, h⟩ := E.bind_ok h
        simp only at h
        by_cases h4 : (rel == 4) = true
        · rw [iteT h4] at h
          obtain ⟨g0, e0, h⟩ := E.bind_ok h
          obtain ⟨g1, e1, h⟩ := E.bind_ok h
          cases h
          exact .inr ⟨cond, hct, rfl, rfl, .inr ⟨rel, ox, oy, x, y, ut, hcmp, hp,
            .inl ⟨by simpa using h4, g0, g1, e0, e1, rfl⟩⟩⟩
        rw [iteF h4] at h
        by_cases h5 : (rel == 5) = true
        · rw [iteT h5] at h
          by_cases hxy : (ox != oy) = true
          · rw [iteT hxy] at h; cases h
          rw [iteF hxy] at h
          obtain ⟨g, e0, h⟩ := E.bind_ok h
          cases h
          exact .inr ⟨cond, hct, rfl, rfl, .inr ⟨rel, ox, oy, x, y, ut, hcmp, hp,
            .inr (.inl ⟨by simpa using h5, by simpa using hxy, g, e0, rfl⟩)⟩⟩
        rw [iteF h5] at h
        obtain ⟨g, e0, h⟩ := E.bind_ok h
        cases h
        exact .inr ⟨cond, hct, rfl, rfl, .inr ⟨rel, ox, oy, x, y, ut, hcmp, hp,
          .inr (.inr ⟨by simpa using h4, by simpa using h5, g, e0, rfl⟩)⟩⟩

theorem contract_spec {q p : Nat} {cond : Opnd} (h : cx.contract q = some (p, cond)) :
    ∃ fb j I, cx.fl[q]? = some (fb, j, I) ∧ fb ≠ 0 ∧ cx.inCount fb = 1 ∧ cx.inFrom fb = some p ∧
      ∃ t ta fa, (blockAt cx.bs p).term = .cbr cond t ta fb fa ∧ t ≠ fb := by
  unfold Cx.contract at h
  cases hq : cx.fl[q]? with
  | none => rw [hq] at h; cases h
  | some e =>
    obtain ⟨fb, j, I⟩ := e
    rw [hq] at h
    simp only at h
    by_cases h1 : (I.op != .call) = true
    · rw [iteT h1] at h; cases h
    rw [iteF h1] at h
    split at h
    · split at h
      · rename_i gf _
        by_cases h2 : (!(gf.known.contractFailed && I.res.isNone && I.ty.isNone)) = true
        · rw [iteT h2] at h; cases h
        rw [iteF h2] at h
        by_cases h3 : (fb == 0 || decide (fb ≥ cx.nb) || j != 0 || (blockAt cx.bs fb).insts.length != 1 ||
            (blockAt cx.bs fb).term != .unreachable || !cx.reach fb || cx.inCount fb != 1 || cx.inThen fb) = true
        · rw [iteT h3] at h; cases h
        rw [iteF h3] at h
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
          not_or, Decidable.not_not] at h3
        cases hf : cx.inFrom fb with
        | none => rw [hf] at h; cases h
        | some p' =>
          rw [hf] at h
          simp only at h
          cases ht : (blockAt cx.bs p').term with
          | cbr c t ta f fa =>
            rw [ht] at h
            simp only at h
            by_cases h4 : (f == fb && t != fb) = true
            · rw [iteT h4] at h
              cases h
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h4
              obtain ⟨rfl, h4⟩ := h4
              exact ⟨f, j, I, rfl, h3.1.1.1.1.1.1.1, h3.1.2, hf, t, ta, fa, ht, h4⟩
            · rw [iteF h4] at h; cases h
          | _ => rw [ht] at h; simp only at h; cases h
      · cases h
    · cases h

theorem only_pred (hok : CxOk M w cx) {fb p : Nat} (hc : cx.inCount fb = 1) (hf : cx.inFrom fb = some p)
    {u : Nat} (hu : Reachable cx.bs u) (he : Edge cx.bs u fb) : u = p := by
  rw [hok.hinCount] at hc
  obtain ⟨u', fl, hL⟩ := inEdges_one hc
  rw [hok.hinFrom, hL] at hf
  cases hf
  obtain ⟨fl', hfl'⟩ := mem_succs_iff.mp he.2
  have hm : (u, fl') ∈ inEdges cx.bs cx.reach fb := mem_inEdges.mpr ⟨he.1, (hok.reachS u hu).1, hfl'⟩
  rw [hL] at hm
  simp at hm
  exact hm.1

theorem availV_term {P : Prog} (hwf : WF P.bs) {p v : Nat} (hp : Reachable P.bs p) (hpl : p < P.bs.length)
    (hu : Opnd.val v ∈ (blockAt P.bs p).term.opnds) : AvailV P v p (blockAt P.bs p).insts.length := by
  obtain ⟨s, hs, hdu⟩ := hwf.termUse p v hp hpl hu
  intro s' hs'
  rw [hwf.uniqueDef v s' s hs' hs]
  cases s <;> exact hdu

theorem lt_bs {bs : List Block} {b : Nat} {B : Block} (h : bs[b]? = some B) : b < bs.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- The block of a contract call is never entered when the condition is never false. -/
theorem fb_unreach (hok : CxOk M w cx) (hwf : WF cx.bs) {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0)
    {q p : Nat} {cond : Opnd} (hct : cx.contract q = some (p, cond))
    (hnf : ∀ σ, Reach cx.prog C σ0 (.run p (blockAt cx.bs p).insts.length σ) → condVal cx.fn σ cond ≠ some false)
    {fb j : Nat} {I : Inst} (hq : cx.fl[q]? = some (fb, j, I)) (i : Nat) (σ : Env) :
    ¬ Reach cx.prog C σ0 (.run fb i σ) := by
  obtain ⟨fb', j', I', hq', h0', hc, hf, t, ta, fa, ht, htf⟩ := contract_spec hct
  rw [hq] at hq'; cases hq'
  intro hr
  suffices ∀ s, Reach cx.prog C σ0 s → ∀ i σ, s = .run fb i σ → False from this _ hr i σ rfl
  intro s hs
  induction hs with
  | init => intro i σ e; cases e; exact h0' rfl
  | @step s s' hs hst ih =>
    intro i σ e
    subst e
    have hpred : ∀ b σ', Reach cx.prog C σ0 (.run b (blockAt cx.bs b).insts.length σ') → b < cx.bs.length →
        fb ∈ (blockAt cx.bs b).term.succs → b = p := fun b σ' hrb hbl hs =>
      only_pred hok hc hf (inv_reach hwf h0 hrb).reach ⟨hbl, hs⟩
    cases hst with
    | inst hB hI hx his =>
      obtain ⟨e, _, _⟩ := his.run_inv
      subst e
      exact ih _ _ rfl
    | br hB hterm hj =>
      obtain ⟨_, _, _, _, _, e⟩ := hj
      cases e
      have hBb : blockAt cx.bs _ = _ := blockAt_get hB
      have hbp := hpred _ _ (by rw [hBb]; exact hs) (lt_bs hB) (by rw [hBb, hterm]; simp [Term.succs])
      subst hbp
      rw [hBb, hterm] at ht; cases ht
    | cbrT hB hterm _ hj =>
      obtain ⟨_, _, _, _, _, e⟩ := hj
      cases e
      have hBb : blockAt cx.bs _ = _ := blockAt_get hB
      have hbp := hpred _ _ (by rw [hBb]; exact hs) (lt_bs hB) (by rw [hBb, hterm]; simp [Term.succs])
      subst hbp
      rw [hBb, hterm] at ht; cases ht; exact htf rfl
    | cbrF hB hterm hcv hj =>
      obtain ⟨_, _, _, _, _, e⟩ := hj
      cases e
      have hBb : blockAt cx.bs _ = _ := blockAt_get hB
      have hbp := hpred _ _ (by rw [hBb]; exact hs) (lt_bs hB) (by rw [hBb, hterm]; simp [Term.succs])
      subst hbp
      rw [hBb, hterm] at ht; cases ht
      exact hnf _ (by rw [hBb]; exact hs) hcv
    | sw hB hterm hmem hj =>
      obtain ⟨_, _, _, _, _, e⟩ := hj
      cases e
      have hBb : blockAt cx.bs _ = _ := blockAt_get hB
      have hbp := hpred _ _ (by rw [hBb]; exact hs) (lt_bs hB)
        (by rw [hBb, hterm]; simp only [Term.succs, List.mem_map]; exact ⟨_, hmem, rfl⟩)
      subst hbp
      rw [hBb, hterm] at ht; cases ht

theorem here_of (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ0) {C : CallRel}
    {args : List Val} (h0 : Init cx.prog args σ0) {b i : Nat} {σ : Env} (hr : Reach cx.prog C σ0 (.run b i σ))
    {inst : Nat} (hpt : ∀ q j I, cx.fl[q]? = some (b, j, I) → q < inst → j < i) : Here M w cx σ0 b inst i σ :=
  ⟨hok, hwf, inv_reach hwf h0 hr, hpt, hpre⟩

theorem cond_avail (_hok : CxOk M w cx) (hwf : WF cx.bs) {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0)
    {p : Nat} {σ : Env} (hr : Reach cx.prog C σ0 (.run p (blockAt cx.bs p).insts.length σ)) {cond : Opnd} {t : Nat}
    {ta : List Opnd} {fb : Nat} {fa : List Opnd} (ht : (blockAt cx.bs p).term = .cbr cond t ta fb fa) :
    ∀ v, cond = .val v → AvailV cx.prog v p (blockAt cx.bs p).insts.length := by
  intro v e
  have hI := inv_reach hwf h0 hr
  exact availV_term hwf hI.reach hI.blk (by show _ ∈ (blockAt cx.bs p).term.opnds; rw [ht, e]; simp [Term.opnds])

theorem pt_end (hok : CxOk M w cx) {p : Nat} :
    ∀ q j I, cx.fl[q]? = some (p, j, I) → q < END → j < (blockAt cx.bs p).insts.length := by
  intro q j I hq _
  exact (List.getElem?_eq_some_iff.mp (hok.fl_get hq).2.1).1

theorem pt_inst (hok : CxOk M w cx) {q b j : Nat} {I : Inst} (hq : cx.fl[q]? = some (b, j, I)) :
    ∀ q' j' I', cx.fl[q']? = some (b, j', I') → q' < q → j' < j := by
  intro q' j' I' hq' hlt
  have e1 := (hok.fl_get hq).2.2
  have e2 := (hok.fl_get hq').2.2
  omega

/-- A check row's goals hold at every reachable state of its point, so the check never fires. -/
theorem checkRow_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ0)
    {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0) {r : CheckRow} {prev jump : Option Nat}
    (h : cx.checkRow w r prev = .ok jump) : NeverFires cx.prog C σ0 r.inst := by
  unfold Cx.checkRow at h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨⟨blk, inst, goals, jmp⟩, hrc, h⟩ := E.bind_ok h
  simp only at h
  obtain ⟨u0, hp0, h⟩ := E.bind_ok h
  cases u0
  have hG : ∀ i σ, Here M w cx σ0 blk inst i σ → GoalsHold σ goals := by
    intro i σ H
    refine ⟨proves_sound H hp0, fun hn => ?_⟩
    rw [iteT (by simpa using hn)] at h
    obtain ⟨u1, hp1, _⟩ := E.bind_ok h
    cases u1
    exact proves_sound H hp1
  intro b j I σ xs hfl0 hr hxs
  have hfl : cx.fl[r.inst]? = some (b, j, I) := by rw [hok.hfl]; exact hfl0
  rcases readCheck_cases hrc with ⟨j', I', o0, o1, a, b', g, hq, hop, ha, hua, hub, hg, rfl, rfl, rfl⟩ |
    ⟨cond, hct, rfl, rfl, hcg⟩
  · rw [hq] at hfl; cases hfl
    have H := here_of hok hwf hpre h0 hr (pt_inst hok hq)
    have ⟨hgh, _⟩ := hG _ _ H
    have ⟨_, da⟩ := uOp_spec H.inv.typed hua
    have ⟨_, db⟩ := uOp_spec H.inv.typed hub
    have hxs' : evalArgs cx.fn σ [o0, o1] = some xs := by rw [← ha]; exact hxs
    obtain ⟨x0, x1, rfl, e0, e1⟩ := evalArgs_two hxs'
    obtain ⟨z0, rfl, ez0, l0, _⟩ := da x0 e0
    obtain ⟨z1, rfl, ez1, l1, _⟩ := db x1 e1
    have hlt := (le_goal_iff hg ez0 ez1).mp hgh
    rw [one_toInt] at hlt
    have hs : instSem cx.prog.M cx.prog.fn I [.int z0, .int z1] = _ := instSem_checkBounds hop
    rw [hs, ite_eq_left ⟨l0, by omega⟩]
  · exfalso
    refine fb_unreach hok hwf h0 hct ?_ hfl j σ hr
    intro σ' hr' hcv
    obtain ⟨_, _, _, _, _, _, _, t, ta, fa, ht, _⟩ := contract_spec hct
    have H := here_of hok hwf hpre h0 hr' (pt_end hok (p := blk))
    have := (condGoals_iff H hcg (cond_avail hok hwf h0 hr' ht) hcv).mp (hG _ _ H)
    cases this

/-- A refuted row's goal fails at every reachable state of its point. -/
theorem checkRefuted_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ0)
    {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0) {r : RfRow} {prev : Option Nat}
    (h : cx.checkRefuted w r prev = .ok ()) : AlwaysFails cx.prog C σ0 r.inst := by
  unfold Cx.checkRefuted at h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨⟨blk, inst, goals, jmp⟩, hrc, h1⟩ := E.bind_ok h
  simp only at h1
  obtain ⟨hj, h2⟩ := chk_ok h1
  obtain ⟨hhalf, h3⟩ := chk_ok h2
  intro fb j I hfl0
  have hfl : cx.fl[r.inst]? = some (fb, j, I) := by rw [hok.hfl]; exact hfl0
  rcases readCheck_cases hrc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨cond, hct, rfl, rfl, hcg⟩
  · cases hj
  obtain ⟨fb', j', I', hq', _, _, _, t, ta, fa, ht, htf⟩ := contract_spec hct
  rw [hfl] at hq'; cases hq'
  refine ⟨blk, cond, t, ta, fa, ht, htf, fun σ hr hcv => ?_⟩
  have H := here_of hok hwf hpre h0 hr (pt_end hok (p := blk))
  have hng := provesNot_sound H h3
  have hG := (condGoals_iff H hcg (cond_avail hok hwf h0 hr ht) hcv).mpr rfl
  simp only [decide_eq_true_eq] at hhalf
  by_cases e : (r.half == 0) = true
  · rw [iteT e] at hng; exact hng hG.1
  · rw [iteF e] at hng
    have h2 : goals.n = 2 := by
      have : r.half ≠ 0 := by simpa using e
      rcases hcg with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩⟩ <;>
        simp only at hhalf ⊢ <;> omega
    exact hng (hG.2 h2)

end

end Checked
