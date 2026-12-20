import Checked.WF

/-!
# The run invariant

Along every run of a well-formed body, at a point `(b, i)`:

- every instruction whose position is available at the point (earlier in the block, or in a
  block strictly dominating it) still relates its operands and result as its op says
  (`PostFact`), in the current environment;
- every block `t` dominating the point that is entered only from one `cbr` keeps the outcome
  of that `cbr`'s condition;
- the entry params keep their arguments, which satisfy `Frozen`, and every bound value has its
  name's type.

The proof is that a step rebinds only values whose definitions no available fact mentions.
-/

namespace Checked

variable (P : Prog)

def AvailI (d j b i : Nat) : Prop := (d = b ∧ j < i) ∨ (d ≠ b ∧ Dom P.bs d b)

/-- Instruction `I` did not trap and its result is what its op computes from its operands. -/
def PostFact (I : Inst) (σ : Env) : Prop :=
  ∃ xs, evalArgs P.fn σ I.args = some xs ∧
    match instSem P.M P.fn I xs with
    | .val x => ∃ r, I.res = some r ∧ σ r = some x
    | .trap _ => False
    | .stuck => False
    | _ => True

/-- `u` is the only reachable predecessor of `t`, and `t` is not the entry. -/
def UniqPred (t u : Nat) : Prop := t ≠ 0 ∧ Edge P.bs u t ∧ ∀ w, Reachable P.bs w → Edge P.bs w t → w = u

def Typed (σ : Env) : Prop := ∀ v x, σ v = some x → BindOk P v x

structure Inv (σ0 : Env) (b i : Nat) (σ : Env) : Prop where
  reach : Reachable P.bs b
  blk : b < P.bs.length
  typed : Typed P σ
  entry : ∀ v, v ∈ (blockAt P.bs 0).params → σ v = σ0 v
  frozen : ∀ v x, v ∈ (blockAt P.bs 0).params → σ0 v = some x → Frozen P v x
  inst : ∀ d j I, d < P.bs.length → (blockAt P.bs d).insts[j]? = some I → AvailI P d j b i → PostFact P I σ
  branch : ∀ t u c tt ta ff fa, UniqPred P t u → (blockAt P.bs u).term = .cbr c tt ta ff fa → tt ≠ ff →
    Dom P.bs t b → (t = tt → condVal P.fn σ c = some true) ∧ (t = ff → condVal P.fn σ c = some false)

variable {P}

/-! ## Frame lemmas -/

theorem evalO_frame {fn : Fn} {σ σ' : Env} {o : Opnd} (h : ∀ v, o = .val v → σ' v = σ v) :
    evalO fn σ' o = evalO fn σ o := by
  cases o <;> simp [evalO]
  exact h _ rfl

theorem evalArgs_frame {fn : Fn} {σ σ' : Env} {os : List Opnd} (h : ∀ v, Opnd.val v ∈ os → σ' v = σ v) :
    evalArgs fn σ' os = evalArgs fn σ os := by
  unfold evalArgs
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [List.mapM_cons]
    rw [evalO_frame (fun v e => h v (by simp [e])), ih (fun v hv => h v (by simp [hv]))]

theorem condVal_frame {fn : Fn} {σ σ' : Env} {c : Opnd} (h : ∀ v, c = .val v → σ' v = σ v) :
    condVal fn σ' c = condVal fn σ c := by
  cases c <;> simp [condVal, evalO]
  rw [h _ rfl]

theorem PostFact.frame {I : Inst} {σ σ' : Env} (h1 : ∀ v, Opnd.val v ∈ I.args → σ' v = σ v)
    (h2 : ∀ r, I.res = some r → σ' r = σ r) (h : PostFact P I σ) : PostFact P I σ' := by
  obtain ⟨xs, hx, hm⟩ := h
  refine ⟨xs, by rw [evalArgs_frame h1]; exact hx, ?_⟩
  revert hm
  cases instSem P.M P.fn I xs <;> simp
  intro r hr hσ
  exact ⟨r, hr, by rw [h2 r hr]; exact hσ⟩

theorem bindAll_notin {ps : List Nat} {xs : List Val} {σ : Env} {v : Nat} (h : v ∉ ps) :
    bindAll ps xs σ v = σ v := by
  induction ps generalizing xs σ with
  | nil => cases xs <;> rfl
  | cons p ps ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [bindAll]
      simp at h
      rw [ih h.2, upd_other _ _ h.1]

theorem bindAll_some {ps : List Nat} {xs : List Val} {σ : Env} {v : Nat} {x : Val}
    (h : bindAll ps xs σ v = some x) : σ v = some x ∨ ∃ i : Nat, ps[i]? = some v ∧ xs[i]? = some x := by
  induction ps generalizing xs σ with
  | nil => cases xs <;> exact .inl h
  | cons p ps ih =>
    cases xs with
    | nil => exact .inl h
    | cons y xs =>
      simp only [bindAll] at h
      rcases ih h with h1 | ⟨i, h1, h2⟩
      · by_cases e : v = p
        · subst e; simp at h1; subst h1; exact .inr ⟨0, rfl, rfl⟩
        · rw [upd_other _ _ e] at h1; exact .inl h1
      · exact .inr ⟨i + 1, by simpa using h1, by simpa using h2⟩

theorem ParamsOk.tail {ps : List Nat} {xs : List Val} {p : Nat} {x : Val} (h : ParamsOk P (p :: ps) (x :: xs)) :
    BindOk P p x ∧ ParamsOk P ps xs := by
  obtain ⟨hl, hb⟩ := h
  refine ⟨hb 0 p x rfl rfl, by simpa using hl, fun i q y h1 h2 => hb (i + 1) q y (by simpa using h1) (by simpa using h2)⟩

theorem Typed.upd {σ : Env} {r : Nat} {x : Val} (h : Typed P σ) (hb : BindOk P r x) :
    Typed P (Checked.upd σ r (some x)) := by
  intro v y hv
  by_cases e : v = r
  · subst e; simp at hv; subst hv; exact hb
  · rw [upd_other _ _ e] at hv; exact h v y hv

theorem Typed.bindAll {σ : Env} {ps : List Nat} {xs : List Val} (h : Typed P σ) (hp : ParamsOk P ps xs) :
    Typed P (Checked.bindAll ps xs σ) := by
  induction ps generalizing xs σ with
  | nil => cases xs <;> exact h
  | cons p ps ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      have ⟨hb, ht⟩ := hp.tail
      exact ih (h.upd hb) ht

/-! ## Steps -/

theorem blockAt_of {bs : List Block} {b : Nat} {B : Block} (h : bs[b]? = some B) : blockAt bs b = B := by
  simp [blockAt, h]

theorem lt_of_get {bs : List Block} {b : Nat} {B : Block} (h : bs[b]? = some B) : b < bs.length := by
  rcases Nat.lt_or_ge b bs.length with hl | hl
  · exact hl
  · simp [List.getElem?_eq_none hl] at h

theorem IStep.run_inv {C : CallRel} {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {b' i' : Nat} {σ' : Env}
    (h : IStep P C b i σ I xs (.run b' i' σ')) :
    b' = b ∧ i' = i + 1 ∧
    ((I.res = Option.none ∧ σ' = σ ∧ (instSem P.M P.fn I xs = .unit ∨ instSem P.M P.fn I xs = .any ∨
        ∃ g ys, instSem P.M P.fn I xs = .call g ys)) ∨
     (∃ r x, I.res = some r ∧ BindOk P r x ∧ σ' = upd σ r (some x) ∧
        (instSem P.M P.fn I xs = .val x ∨ instSem P.M P.fn I xs = .any ∨ ∃ g ys, instSem P.M P.fn I xs = .call g ys))) := by
  cases h with
  | val hs hr hb => exact ⟨rfl, rfl, .inr ⟨_, _, hr, hb, rfl, .inl hs⟩⟩
  | unit hs hr => exact ⟨rfl, rfl, .inl ⟨hr, rfl, .inl hs⟩⟩
  | anyVal hs hr hb => exact ⟨rfl, rfl, .inr ⟨_, _, hr, hb, rfl, .inr (.inl hs)⟩⟩
  | anyUnit hs hr => exact ⟨rfl, rfl, .inl ⟨hr, rfl, .inr (.inl hs)⟩⟩
  | callVal hs _ hr hb => exact ⟨rfl, rfl, .inr ⟨_, _, hr, hb, rfl, .inr (.inr ⟨_, _, hs⟩)⟩⟩
  | callUnit hs _ hr => exact ⟨rfl, rfl, .inl ⟨hr, rfl, .inr (.inr ⟨_, _, hs⟩)⟩⟩

/-- After an instruction step, the instruction's own fact holds. -/
theorem IStep.post {C : CallRel} {b i : Nat} {σ : Env} {I : Inst} {xs : List Val} {b' i' : Nat} {σ' : Env}
    (h : IStep P C b i σ I xs (.run b' i' σ')) (hx : evalArgs P.fn σ I.args = some xs)
    (hop : ∀ v, Opnd.val v ∈ I.args → σ' v = σ v) : PostFact P I σ' := by
  refine ⟨xs, by rw [evalArgs_frame hop]; exact hx, ?_⟩
  obtain ⟨-, -, h⟩ := h.run_inv
  rcases h with ⟨_, _, h | h | ⟨g, ys, h⟩⟩ | ⟨r, x, hr, _, hσ, h | h | ⟨g, ys, h⟩⟩ <;> simp [h]
  exact ⟨r, hr, by rw [hσ]; simp⟩

/-! ## Who mentions what -/

theorem AvailI.reachable {d j b i : Nat} (h : AvailI P d j b i) (hb : Reachable P.bs b) : Reachable P.bs d := by
  rcases h with ⟨e, _⟩ | ⟨_, hd⟩
  · exact e ▸ hb
  · exact hd.reachable hb

def Site.blk : Site → Nat
  | .param b _ => b
  | .inst b _ => b

theorem DomUse.dom {bs : List Block} {s : Site} {b i : Nat} (h : DomUse bs s b i) : Dom bs s.blk b := by
  cases s with
  | param d j => exact h
  | inst d j =>
    rcases h with ⟨e, _⟩ | ⟨_, h⟩
    · subst e; exact Dom.refl _
    · exact h

theorem UniqPred.reach_pred {t u : Nat} (h : UniqPred P t u) (ht : Reachable P.bs t) : Reachable P.bs u := by
  obtain ⟨p, hp⟩ := ht
  cases hp with
  | start => exact absurd rfl h.1
  | @step w _ r hr he => exact (h.2.2 w ⟨r, hr⟩ he) ▸ ⟨r, hr⟩

/-- The condition of the `cbr` into `t` is defined in a block strictly dominating `t`. -/
theorem cond_site {t u : Nat} {c : Opnd} {tt ff : Nat} {ta fa : List Opnd} {v : Nat} {s : Site}
    (hwf : WF P.bs) (hu : UniqPred P t u) (hterm : (blockAt P.bs u).term = .cbr c tt ta ff fa)
    (ht : Reachable P.bs t) (hc : c = .val v) (hs : IsDef P.bs v s) :
    Dom P.bs s.blk t ∧ s.blk ≠ t := by
  have hur := hu.reach_pred ht
  obtain ⟨s', hs', hd⟩ := hwf.termUse u v hur hu.2.1.1 (by rw [hterm, hc]; simp [Term.opnds])
  have := hwf.uniqueDef v s s' hs hs'
  subst this
  exact sdom_of_pred hu.1 hu.2.2 ht hd.dom

/-- An available instruction neither uses nor defines the result of the instruction at the
point. -/
theorem avail_not_mention {b i d j : Nat} {I I' : Inst} {r : Nat} (hwf : WF P.bs) (hb : Reachable P.bs b)
    (hbl : b < P.bs.length) (hI : (blockAt P.bs b).insts[i]? = some I) (hr : I.res = some r)
    (hdl : d < P.bs.length) (hI' : (blockAt P.bs d).insts[j]? = some I') (ha : AvailI P d j b i) :
    (∀ v, Opnd.val v ∈ I'.args → v ≠ r) ∧ (∀ v, I'.res = some v → v ≠ r) := by
  have hdef : IsDef P.bs r (.inst b i) := ⟨hbl, I, hI, hr⟩
  constructor
  · intro v hv e; subst e
    obtain ⟨s, hs, hd⟩ := hwf.instUse d j I' v (ha.reachable hb) hdl hI' hv
    have := hwf.uniqueDef v s _ hs hdef
    subst this
    rcases ha with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;> rcases hd with ⟨e2, h2⟩ | ⟨e2, h2⟩
    · omega
    · exact e2 e1.symm
    · exact e1 e2.symm
    · exact e1 (Dom.antisymm (h1.reachable hb) h1 h2)
  · intro v hv e; subst e
    have := hwf.uniqueDef v (.inst d j) _ ⟨hdl, I', hI', hv⟩ hdef
    cases this
    rcases ha with ⟨_, h⟩ | ⟨e, _⟩
    · omega
    · exact e rfl

theorem mem_params_def {bs : List Block} {b v : Nat} (hb : b < bs.length) (h : v ∈ (blockAt bs b).params) :
    ∃ k, IsDef bs v (.param b k) := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨k, hb, by rw [List.getElem?_eq_getElem hk, e]⟩

theorem get_lt {l : List Inst} {j : Nat} {I : Inst} (h : l[j]? = some I) : j < l.length := by
  rcases Nat.lt_or_ge j l.length with hl | hl
  · exact hl
  · simp [List.getElem?_eq_none hl] at h

/-! ## The invariant holds along every run -/

theorem inv_init (hwf : WF P.bs) {args : List Val} {σ0 : Env} (h : Init P args σ0) : Inv P σ0 0 0 σ0 := by
  obtain ⟨B0, hB0, hp, hfz, hσ⟩ := h
  refine ⟨Reachable.zero hwf.nonempty, lt_of_get hB0, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · rw [hσ]; exact Typed.bindAll (fun v x h => by simp at h) hp
  · intro v x _ hx
    rw [hσ] at hx
    rcases bindAll_some hx with h1 | ⟨k, h1, h2⟩
    · cases h1
    · exact hfz k v x h1 h2
  · intro d j I _ _ ha
    rcases ha with ⟨_, h⟩ | ⟨e, h⟩
    · omega
    · exact absurd (Dom.zero h) e
  · intro t u c tt ta ff fa hu _ _ hd
    exact absurd (Dom.zero hd) hu.1

theorem inv_jump (hwf : WF P.bs) {σ0 σ : Env} {b t : Nat} {B' : Block} {xs : List Val}
    (hI : Inv P σ0 b (blockAt P.bs b).insts.length σ) (he : t ∈ (blockAt P.bs b).term.succs)
    (hB' : P.bs[t]? = some B') (hp : ParamsOk P B'.params xs)
    (hcbr : ∀ c tt ta ff fa, (blockAt P.bs b).term = .cbr c tt ta ff fa → tt ≠ ff →
      (t = tt → condVal P.fn σ c = some true) ∧ (t = ff → condVal P.fn σ c = some false)) :
    Inv P σ0 t 0 (bindAll B'.params xs σ) := by
  have hedge : Edge P.bs b t := ⟨hI.blk, he⟩
  have htr : Reachable P.bs t := hI.reach.step hedge
  have htl : t < P.bs.length := lt_of_get hB'
  have hbt := blockAt_of hB'
  have ht0 : t ≠ 0 := fun e => hwf.noEntryPred b hI.blk (e ▸ he)
  -- a value bound here is a param of `t`
  have hpar : ∀ v, v ∈ B'.params → ∃ k, IsDef P.bs v (.param t k) := fun v hv =>
    mem_params_def htl (by rw [hbt]; exact hv)
  refine ⟨htr, htl, hI.typed.bindAll hp, ?_, hI.frozen, ?_, ?_⟩
  · intro v hv
    have : v ∉ B'.params := by
      intro hm
      obtain ⟨k, hk⟩ := hpar v hm
      obtain ⟨k', hk'⟩ := mem_params_def (List.length_pos_iff.mpr hwf.nonempty) hv
      have := hwf.uniqueDef v _ _ hk hk'
      cases this; exact ht0 rfl
    rw [bindAll_notin this]; exact hI.entry v hv
  · intro d j I hd hI' ha
    rcases ha with ⟨_, h⟩ | ⟨hne, hdom⟩
    · omega
    · have hdb : Dom P.bs d b := hdom.edge hne hedge
      have hdr : Reachable P.bs d := hdom.reachable htr
      have ha' : AvailI P d j b (blockAt P.bs b).insts.length := by
        by_cases e : d = b
        · subst e; exact .inl ⟨rfl, get_lt hI'⟩
        · exact .inr ⟨e, hdb⟩
      refine (hI.inst d j I hd hI' ha').frame ?_ ?_
      · intro v hv
        apply bindAll_notin
        intro hm
        obtain ⟨k, hk⟩ := hpar v hm
        obtain ⟨s, hs, hu⟩ := hwf.instUse d j I v hdr hd hI' hv
        have := hwf.uniqueDef v _ _ hs hk
        subst this
        exact hne (Dom.antisymm hdr hdom hu)
      · intro v hv
        apply bindAll_notin
        intro hm
        obtain ⟨k, hk⟩ := hpar v hm
        have := hwf.uniqueDef v (.inst d j) _ ⟨hd, I, hI', hv⟩ hk
        cases this
  · intro t' u c tt ta ff fa hu hterm hne hdom
    have ht'r : Reachable P.bs t' := hdom.reachable htr
    have hframe : condVal P.fn (bindAll B'.params xs σ) c = condVal P.fn σ c := by
      apply condVal_frame
      intro v hc
      apply bindAll_notin
      intro hm
      obtain ⟨k, hk⟩ := hpar v hm
      have ⟨h1, h2⟩ := cond_site hwf hu hterm ht'r hc hk
      exact h2 (Dom.antisymm (h1.reachable ht'r) h1 hdom)
    rw [hframe]
    by_cases e : t' = t
    · subst e
      have : u = b := (hu.2.2 b hI.reach hedge).symm
      subst this
      exact hcbr c tt ta ff fa hterm hne
    · exact hI.branch t' u c tt ta ff fa hu hterm hne (hdom.edge e hedge)

theorem inv_step (hwf : WF P.bs) {C : CallRel} {σ0 : Env} {b i : Nat} {σ : Env} {b' i' : Nat} {σ' : Env}
    (hI : Inv P σ0 b i σ) (hs : Step P C (.run b i σ) (.run b' i' σ')) : Inv P σ0 b' i' σ' := by
  cases hs with
  | @inst b i σ B I xs _ hB hIi hx hst =>
    obtain ⟨e1, e2, hcase⟩ := hst.run_inv
    rw [e1, e2]
    have hbB := blockAt_of hB
    have hIb : (blockAt P.bs b).insts[i]? = some I := by rw [hbB]; exact hIi
    rcases hcase with ⟨hr, e3, _⟩ | ⟨r, x, hr, hbx, e3, _⟩
    · rw [e3]
      refine ⟨hI.reach, hI.blk, hI.typed, hI.entry, hI.frozen, ?_, hI.branch⟩
      intro d j I' hd hI' ha
      rcases ha with ⟨rfl, hj⟩ | h
      · by_cases hji : j = i
        · subst hji
          rw [hIb] at hI'; cases hI'
          have := hst.post hx (fun _ _ => by rw [e3])
          rwa [e3] at this
        · exact hI.inst d j I' hd hI' (.inl ⟨rfl, by omega⟩)
      · exact hI.inst d j I' hd hI' (.inr h)
    · rw [e3]
      have hdef : IsDef P.bs r (.inst b i) := ⟨hI.blk, I, hIb, hr⟩
      have hnr : ∀ v, v ≠ r → upd σ r (some x) v = σ v := fun v e => upd_other _ _ e
      refine ⟨hI.reach, hI.blk, hI.typed.upd hbx, ?_, hI.frozen, ?_, ?_⟩
      · intro v hv
        have : v ≠ r := by
          intro e; subst e
          obtain ⟨k, hk⟩ := mem_params_def (List.length_pos_iff.mpr hwf.nonempty) hv
          have := hwf.uniqueDef v _ _ hdef hk
          cases this
        rw [hnr v this]; exact hI.entry v hv
      · intro d j I' hd hI' ha
        by_cases hpos : d = b ∧ j = i
        · obtain ⟨e1, e2⟩ := hpos
          rw [e1, e2, hIb] at hI'; cases hI'
          have := hst.post hx
          rw [e3] at this
          apply this
          intro v hv
          rw [← e3, e3]
          apply hnr
          intro e; subst e
          obtain ⟨s, hs, hu⟩ := hwf.instUse b i I v hI.reach hI.blk hIb hv
          have := hwf.uniqueDef v _ _ hs hdef
          subst this
          rcases hu with ⟨_, h⟩ | ⟨h, _⟩
          · omega
          · exact h rfl
        · have ha' : AvailI P d j b i := by
            rcases ha with ⟨e, hj⟩ | h
            · exact .inl ⟨e, by subst e; omega⟩
            · exact .inr h
          have ⟨h1, h2⟩ := avail_not_mention hwf hI.reach hI.blk hIb hr hd hI' ha'
          exact (hI.inst d j I' hd hI' ha').frame (fun v hv => hnr v (h1 v hv)) (fun v hv => hnr v (h2 v hv))
      · intro t u c tt ta ff fa hu hterm hne hdom
        have htr : Reachable P.bs t := hdom.reachable hI.reach
        have hframe : condVal P.fn (upd σ r (some x)) c = condVal P.fn σ c := by
          apply condVal_frame
          intro v hc
          apply hnr
          intro e; subst e
          have ⟨h1, h2⟩ := cond_site hwf hu hterm htr hc hdef
          exact h2 (Dom.antisymm (h1.reachable htr) h1 hdom)
        rw [hframe]
        exact hI.branch t u c tt ta ff fa hu hterm hne hdom
  | @br b σ B t as _ hB hterm hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hB
    refine inv_jump hwf (by rw [hbB]; exact hI) (by rw [hbB, hterm]; simp [Term.succs]) hB' hp ?_
    intro c tt ta ff fa h; rw [hbB, hterm] at h; cases h
  | @cbrT b σ B c t ta f fa _ hB hterm hc hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hB
    refine inv_jump hwf (by rw [hbB]; exact hI) (by rw [hbB, hterm]; simp [Term.succs]) hB' hp ?_
    intro c' tt ta' ff fa' h hne
    rw [hbB, hterm] at h; cases h
    exact ⟨fun _ => hc, fun e => absurd e hne⟩
  | @cbrF b σ B c t ta f fa _ hB hterm hc hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hB
    refine inv_jump hwf (by rw [hbB]; exact hI) (by rw [hbB, hterm]; simp [Term.succs]) hB' hp ?_
    intro c' tt ta' ff fa' h hne
    rw [hbB, hterm] at h; cases h
    exact ⟨fun e => absurd e.symm hne, fun _ => hc⟩
  | @sw b σ B sc ts t as _ hB hterm hmem hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hB
    refine inv_jump hwf (by rw [hbB]; exact hI) (by rw [hbB, hterm]; simp [Term.succs]; exact ⟨_, hmem⟩) hB' hp ?_
    intro c tt ta ff fa h; rw [hbB, hterm] at h; cases h

theorem Step.from_run {C : CallRel} {s s' : St} (h : Step P C s s') : ∃ b i σ, s = .run b i σ := by
  cases h <;> exact ⟨_, _, _, rfl⟩

/-- The invariant at every reachable point of a well-formed body. -/
theorem inv_reach (hwf : WF P.bs) {C : CallRel} {args : List Val} {σ0 : Env} (h0 : Init P args σ0)
    {b i : Nat} {σ : Env} (h : Reach P C σ0 (.run b i σ)) : Inv P σ0 b i σ := by
  suffices ∀ s, Reach P C σ0 s → ∀ b i σ, s = .run b i σ → Inv P σ0 b i σ from this _ h b i σ rfl
  intro s hs
  induction hs with
  | init => intro b i σ e; cases e; exact inv_init hwf h0
  | @step s s' _ hst ih =>
    intro b i σ e; subst e
    obtain ⟨b0, i0, σ1, rfl⟩ := hst.from_run
    exact inv_step hwf (ih b0 i0 σ1 rfl) hst

end Checked
