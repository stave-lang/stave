import Calls.Rules
import Calls.Whole

open Checked Model W128

namespace Calls

def ElemAt (M : Module) (f : Frame) (len : Nat) (i : Int) : Prop :=
  ∃ P B I, progAt M f.fn = some P ∧ P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧ I.op = .other ADDR_ELEM ∧
    evalArgs P.fn f.env I.args = some [.slice len, .int i]

def accessGoal (cx : Cx) (q : Nat) : E (Nat × Goal) :=
  match cx.fl[q]? with
  | some (blk, _, I) =>
    match I.args with
    | [.val s, o] => do
      let a ← cx.uOp o
      let g ← leGoal a ⟨nodeLen s, zero⟩ one
      pure (blk, g)
    | _ => .error RJ_GOAL
  | none => .error RJ_GOAL

def accessRow (cx : Cx) (w : FnWitness) (r : CheckRow) (prev : Option Nat) : E Unit := do
  chk (Cx.prevOk prev r.inst) RJ_GOAL
  let (blk, g) ← accessGoal cx r.inst
  cx.proves w g r.elo r.en blk r.inst

def ruled (cs : List FnCert) (g : Nat) : Bool :=
  match certOf cs g with
  | some c => !c.full.pre.isEmpty
  | none => false

def listed (n : Nat) (cs : List FnCert) (c : FnCert) (q : Nat) (I : Inst) : Bool :=
  match I.op, I.args with
  | .call, .func g :: _ => !ruled cs g || c.insideCalls.any (·.inst == q)
  | .call, _ => false
  | .other t, args => (t != ADDR_ELEM || c.inside.any (·.inst == q)) &&
      (t != CALL_IND || (match args with | .func g :: _ => decide (g < n) | _ => true))
  | _, _ => true

def auditFn (n : Nat) (M : Module) (cs : List FnCert) (c : FnCert) : E Unit := do
  let cx ← newCx M c.w
  let ax : Cx := { cx with assume := true }
  let _ ← Cx.rows (·.inst) (accessRow ax c.full) c.inside none
  let _ ← Cx.rows (·.inst) (callMeets M cs ax c.full) c.insideCalls none
  chk ((List.range cx.fl.length).all (fun q => match cx.fl[q]? with | some (_, _, I) => listed n cs c q I | none => true)) RJ_GOAL

def accepts (n : Nat) (M : Module) (cs : List FnCert) (c : FnCert) : Bool :=
  match auditFn n M cs c with
  | .ok _ => true
  | .error _ => false

def auditModule (n : Nat) (M : Module) (cs : List FnCert) : Bool :=
  moduleOk M && (List.range n).all (fun g => !ruled cs g) && M.fns.zipIdx.all (fun p => p.1.body.isNone ||
    (match certOf cs p.2 with | some c => accepts n M cs c | none => false))

section
variable {n : Nat} {M : Module} {cs : List FnCert} {w : FnWitness} {cx : Cx} {σ₀ : Env} {args : List Val}

theorem accessRow_sound (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ₀)
    {C : CallRel} (h₀ : Init cx.prog args σ₀) {r : CheckRow} {prev : Option Nat} {u : Unit}
    (h : accessRow cx w r prev = .ok u) {b j : Nat} {I : Inst} {σ : Env} (hq : (flat cx.bs)[r.inst]? = some (b, j, I))
    (hr : Reach cx.prog C σ₀ (.run b j σ)) {len : Nat} {i : Int}
    (hx : evalArgs cx.fn σ I.args = some [.slice len, .int i]) : 0 ≤ i ∧ i < len := by
  have hfl : cx.fl[r.inst]? = some (b, j, I) := by rw [hok.hfl]; exact hq
  unfold accessRow at h
  obtain ⟨_, h⟩ := chk_ok h
  obtain ⟨⟨blk, g⟩, hg, h⟩ := E.bind_ok h
  simp only at h
  unfold accessGoal at hg
  rw [hfl] at hg
  simp only at hg
  split at hg
  · rename_i s o ha
    obtain ⟨a, hua, hg⟩ := E.bind_ok hg
    obtain ⟨g', hle, hg⟩ := E.bind_ok hg
    cases hg
    have H := here_of hok hwf hpre h₀ hr (pt_inst hok hfl)
    cases u
    have hgh := proves_sound H h
    rw [ha] at hx
    obtain ⟨x0, x1, e, e0, e1⟩ := evalArgs_two hx
    cases e
    obtain ⟨z, hz, ez, l0, _⟩ := (uOp_spec H.inv.typed hua).2 _ e1
    cases hz
    have hσ : σ s = some (.slice len) := e0
    have hlt := (le_goal_iff (zb := (len : Int)) hle ez (by
      show (len : Int) = nodeInt σ (nodeLen s) + zero.toInt
      rw [nodeInt_len _ hσ, zero_toInt]; simp [lenOf])).mp hgh
    rw [one_toInt] at hlt
    exact ⟨l0, by omega⟩
  · cases hg

theorem auditFn_parts {c : FnCert} (h : accepts n M cs c = true) :
    ∃ cx, newCx M c.w = .ok cx ∧ (∀ r ∈ c.inside, ∃ prev u, accessRow { cx with assume := true } c.full r prev = .ok u) ∧
      (∀ r ∈ c.insideCalls, ∃ prev u, callMeets M cs { cx with assume := true } c.full r prev = .ok u) ∧
      ∀ q b j I, cx.fl[q]? = some (b, j, I) → listed n cs c q I = true := by
  unfold accepts at h
  split at h
  · rename_i u hu
    unfold auditFn at hu
    obtain ⟨cx, hcx, hu⟩ := E.bind_ok hu
    obtain ⟨_, ha, hu⟩ := E.bind_ok hu
    obtain ⟨_, hc, hu⟩ := E.bind_ok hu
    have hl := List.all_eq_true.mp (chk_eq hu)
    refine ⟨cx, hcx, rows_ok _ _ _ ha, rows_ok _ _ _ hc, fun q b j I hq => ?_⟩
    have := hl q (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1)
    rw [hq] at this
    exact this
  · cases h

theorem auditModule_parts (h : auditModule n M cs = true) :
    (Closed M ∧ ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P) ∧ (∀ g, g < n → ruled cs g = false) ∧
      ∀ g P, progAt M g = some P → ∃ c, certOf cs g = some c ∧ accepts n M cs c = true := by
  unfold auditModule at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  refine ⟨moduleOk_sound h.1.1, h.1.2, fun g P hP => ?_⟩
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have := h.2 (fn, g) (by rw [List.mk_mem_zipIdx_iff_getElem?]; exact hf)
  rw [show fn.body.isNone = false by rw [hb]; rfl, Bool.false_or] at this
  split at this
  · rename_i c hc; exact ⟨c, hc, this⟩
  · cases this

theorem free_of_unruled {g : Nat} (h : ruled cs g = false) (ys : List Val) : (pactOf cs g).pre ys := by
  unfold pactOf
  unfold ruled at h
  cases hc : certOf cs g with
  | none => trivial
  | some c =>
    rw [hc] at h
    simp only [Bool.not_eq_false', List.isEmpty_iff] at h
    intro r hr
    rw [h] at hr; cases hr

theorem flatFrom_mem : ∀ {bs : List Block} {k b j : Nat} {B : Block} {I : Inst}, bs[b]? = some B → B.insts[j]? = some I →
    (k + b, j, I) ∈ flatFrom k bs
  | [], _, _, _, _, _, h, _ => by simp at h
  | A :: bs, k, b, j, B, I, h, hI => by
    unfold flatFrom
    cases b with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(I, j), ?_, rfl⟩)
      rw [List.mk_mem_zipIdx_iff_getElem?]; exact hI
    | succ b =>
      rw [List.getElem?_cons_succ] at h
      have := flatFrom_mem (k := k + 1) h hI
      rw [show k + 1 + b = k + (b + 1) by omega] at this
      exact List.mem_append_right _ this

theorem flat_of {bs : List Block} {b j : Nat} {B : Block} {I : Inst} (hB : bs[b]? = some B) (hI : B.insts[j]? = some I) :
    ∃ q : Nat, (flat bs)[q]? = some (b, j, I) := by
  have hm : (b, j, I) ∈ flat bs := by
    have := flatFrom_mem (k := 0) hB hI
    rw [Nat.zero_add] at this; exact this
  obtain ⟨q, hq, e⟩ := List.mem_iff_getElem.mp hm
  exact ⟨q, by rw [List.getElem?_eq_getElem hq, e]⟩

theorem rows_for (h : auditModule n M cs = true) {g : Nat} {P : Prog} (hP : progAt M g = some P) (h₀ : Init P args σ₀)
    (hpre : (pactOf cs g).pre (args.map seen)) : ∃ c cx, certOf cs g = some c ∧ CxOk M c.full cx ∧ cx.prog = P ∧
      WF cx.bs ∧ (cx.assume = true → PreHolds cx c.full σ₀) ∧
      (∀ r ∈ c.inside, ∃ prev u, accessRow cx c.full r prev = .ok u) ∧
      (∀ r ∈ c.insideCalls, ∃ prev u, callMeets M cs cx c.full r prev = .ok u) ∧
      ∀ q b j I, cx.fl[q]? = some (b, j, I) → listed n cs c q I = true := by
  have ⟨⟨_, hwf⟩, _, hcert⟩ := auditModule_parts h
  obtain ⟨c, hc, hacc⟩ := hcert g P hP
  obtain ⟨cx, hcx, h1, h2, h3⟩ := auditFn_parts hacc
  have ⟨hw, _⟩ := hwf g P hP
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have ⟨hok, _⟩ := newCx_ok hcx
  have hPr := cx_prog hok (by rw [certOf_func hc]; exact hf) hb
  have hPA : ({ cx with assume := true } : Cx).prog = ⟨M, fn, bs⟩ := hPr
  have hw' : WF ({ cx with assume := true } : Cx).bs := by
    show WF ({ cx with assume := true } : Cx).prog.bs; rw [hPA]; exact hw
  refine ⟨c, { cx with assume := true }, hc, cxOk_assume (cxOk_full hok), hPA, hw', fun _ => ?_, h1, h2, h3⟩
  refine preHolds_of_rows hw' (args := args) (by rw [hPA]; exact h₀) ?_
  unfold pactOf at hpre; rw [hc] at hpre
  exact fun r hr => (rowOn_seen args r).mp (hpre r hr)

theorem audited_of_module (h : auditModule n M cs = true) : Audited n M (pactOf cs) := by
  have ⟨_, hfree, _⟩ := auditModule_parts h
  refine ⟨fun g hg args => free_of_unruled (hfree g hg) args, ?_, fun g _ args _ v _ _ _ _ => pactOf_post cs g _ _⟩
  intro g P args σ₀ b j σ k ys hP h₀ hpre hr hcall
  obtain ⟨c, cx, _, hok, rfl, hw, hrows, _, hcalls, hl⟩ := rows_for h hP h₀ hpre
  obtain ⟨B, I, xs, hB, hI, hx, hs⟩ := hcall
  have ⟨hop, e, _⟩ := instSem_call_inv hs
  subst e
  obtain ⟨q, hq⟩ := flat_of (bs := cx.bs) hB hI
  have hq' : cx.fl[q]? = some (b, j, I) := by rw [hok.hfl]; exact hq
  have hlist := hl q b j I hq'
  cases ha : I.args with
  | nil => rw [ha] at hx; have := evalArgs_nil hx; cases this
  | cons o rest =>
    unfold listed at hlist
    rw [hop, ha] at hlist
    rw [ha] at hx
    obtain ⟨x, zs, e, h1, h2⟩ := evalArgs_cons hx
    cases e
    cases o with
    | func g' =>
      cases h1
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at hlist
      rcases hlist with hu | hm
      · exact free_of_unruled hu _
      · obtain ⟨r, hr', e⟩ := List.any_eq_true.mp hm
        rw [beq_iff_eq] at e
        obtain ⟨prev, u, hrow⟩ := hcalls r hr'
        obtain ⟨g₁, rest₁, _, ha₁, _, hrule⟩ := callMeets_sound hok hw hrows h₀ hrow (by rw [e]; exact hq) hr.reach
        rw [ha] at ha₁; cases ha₁
        unfold pactOf
        cases hc : certOf cs k with
        | none => trivial
        | some c' =>
          intro r hr
          rw [rowOn_seen]
          exact hrule ys h2 c' hc r hr
    | val _ => cases hlist
    | const _ => cases hlist
    | str _ => cases hlist
    | type => cases hlist

theorem values_of_module (h : auditModule n M cs = true) : ValuesNamed n M := by
  intro g P b B I k rest hP hB hI hop ha
  have ⟨_, _, hcert⟩ := auditModule_parts h
  obtain ⟨c, hc, hacc⟩ := hcert g P hP
  obtain ⟨cx, hcx, _, _, hl⟩ := auditFn_parts hacc
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have ⟨hok, _⟩ := newCx_ok hcx
  have hPr := cx_prog hok (by rw [certOf_func hc]; exact hf) hb
  have hbs : cx.bs = bs := by rw [show cx.bs = cx.prog.bs from rfl, hPr]
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hI
  obtain ⟨q, hq⟩ := flat_of (bs := cx.bs) (b := b) (j := j) (B := B) (I := I) (by rw [hbs]; exact hB)
    (by rw [List.getElem?_eq_getElem hj, e])
  have := hl q b j I (by rw [hok.hfl]; exact hq)
  unfold listed at this
  rw [hop, ha] at this
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

theorem audited_access_stays_in_bounds (h : auditModule n M cs = true) {F : Foreign} {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hg : g < n) (hn : NamedConf n (.run f₀ [])) {tr : List Event} {f : Frame} {fs : List Frame}
    (hr : Runs (GStep n M F) (.run f₀ []) tr (.run f fs)) {len : Nat} {i : Int} (ha : ElemAt M f len i) :
    0 ≤ i ∧ i < len := by
  have ⟨_, hfree, _⟩ := auditModule_parts h
  obtain ⟨args, ⟨P, σ₀, hP, hi, hpre, hx⟩, _⟩ := audited_rules_hold_everywhere (audited_of_module h) (values_of_module h)
    (F := F) (fun g _ _ _ _ => pactOf_post cs g _ _) h₀ (free_of_unruled (hfree g hg) _) hn hr
  obtain ⟨c, cx, _, hok, rfl, hw, hrows, hacc, _, hl⟩ := rows_for h hP hi hpre
  obtain ⟨Q, B, I, hQ, hB, hI, hop, hargs⟩ := ha
  rw [hP] at hQ; cases hQ
  obtain ⟨q, hq⟩ := flat_of (bs := cx.bs) hB hI
  have hlist := hl q _ _ I (by rw [hok.hfl]; exact hq)
  unfold listed at hlist
  rw [hop] at hlist
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hlist
  obtain ⟨r, hr', e⟩ := List.any_eq_true.mp hlist.1
  rw [beq_iff_eq] at e
  obtain ⟨prev, u, hrow⟩ := hacc r hr'
  exact accessRow_sound hok hw hrows hi hrow (by rw [e]; exact hq) hx.reach hargs

end

end Calls
