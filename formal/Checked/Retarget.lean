import Checked.Delete

/-! # Retargeting a removed contract's `cbr`

For a removed contract, the compiler replaces the `cbr c ok fb` that guards the failure block by
`br ok` (the `jumps` list). Every reachable state at such a `cbr` has the condition `true`: it is
never `false` (the checker's proof) and never undefined, because the value it reads is bound
whenever its definition is available (`Bound`) and has type `bool` (`CondsTyped`, the IR
verifier's typing of `cbr`). So the rewrite keeps every reachable state (`checkFunc_retarget`). -/

namespace Checked

/-! ## Values whose definition is available are bound -/

/-- Every value whose definition is available at `(b, i)` is bound. -/
def Bound (P : Prog) (b i : Nat) (σ : Env) : Prop :=
  ∀ v s, IsDef P.bs v s → DomUse P.bs s b i → (σ v).isSome

section
variable {P : Prog}

theorem upd_isSome {σ : Env} {r v : Nat} {x : Val} (h : (σ v).isSome) : (upd σ r (some x) v).isSome := by
  by_cases e : v = r
  · subst e; simp
  · rw [upd_other _ _ e]; exact h

theorem bindAll_isSome {ps : List Nat} {xs : List Val} {σ : Env} {v : Nat} (h : (σ v).isSome) :
    (bindAll ps xs σ v).isSome := by
  induction ps generalizing xs σ with
  | nil => cases xs <;> exact h
  | cons p ps ih =>
    cases xs with
    | nil => exact h
    | cons x xs => exact ih (upd_isSome h)

theorem bindAll_mem {ps : List Nat} {xs : List Val} {σ : Env} {v : Nat} (hl : ps.length = xs.length)
    (hv : v ∈ ps) : (bindAll ps xs σ v).isSome := by
  induction ps generalizing xs σ with
  | nil => simp at hv
  | cons p ps ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [bindAll]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact bindAll_isSome (by simp)
      · exact ih (by simpa using hl) hv

theorem mem_of_get {l : List Nat} {k v : Nat} (h : l[k]? = some v) : v ∈ l := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.mp h
  exact e ▸ List.getElem_mem hk

theorem bound_init {args : List Val} {σ0 : Env} (h : Init P args σ0) : Bound P 0 0 σ0 := by
  obtain ⟨B0, hB0, hp, _, rfl⟩ := h
  intro v s hs hu
  cases s with
  | param d k =>
    have hd : d = 0 := Dom.zero hu
    subst hd
    obtain ⟨_, hk⟩ := hs
    rw [blockAt_of hB0] at hk
    exact bindAll_mem hp.1 (mem_of_get hk)
  | inst d j =>
    rcases hu with ⟨_, h⟩ | ⟨e, h⟩
    · omega
    · exact absurd (Dom.zero h) e

theorem bound_jump {b t : Nat} {σ : Env} {B' : Block} {xs : List Val}
    (hB : Bound P b (blockAt P.bs b).insts.length σ) (hbl : b < P.bs.length) (he : t ∈ (blockAt P.bs b).term.succs)
    (hB' : P.bs[t]? = some B') (hp : ParamsOk P B'.params xs) : Bound P t 0 (bindAll B'.params xs σ) := by
  have hedge : Edge P.bs b t := ⟨hbl, he⟩
  intro v s hs hu
  cases s with
  | param d k =>
    by_cases e : d = t
    · subst e
      obtain ⟨_, hk⟩ := hs
      rw [blockAt_of hB'] at hk
      exact bindAll_mem hp.1 (mem_of_get hk)
    · exact bindAll_isSome (hB v _ hs (Dom.edge hu e hedge))
  | inst d j =>
    rcases hu with ⟨_, h⟩ | ⟨e, h⟩
    · omega
    · apply bindAll_isSome
      apply hB v _ hs
      have hdb := Dom.edge h e hedge
      by_cases e2 : d = b
      · subst e2
        obtain ⟨_, I, hI, _⟩ := hs
        exact .inl ⟨rfl, get_lt hI⟩
      · exact .inr ⟨e2, hdb⟩

theorem bound_step {C : CallRel} {b i : Nat} {σ : Env} {b' i' : Nat} {σ' : Env} (hB : Bound P b i σ)
    (hs : Step P C (.run b i σ) (.run b' i' σ')) : Bound P b' i' σ' := by
  cases hs with
  | @inst b i σ B I xs _ hBb hIi hx hst =>
    obtain ⟨e1, e2, hcase⟩ := hst.run_inv
    rw [e1, e2]
    have hIb : (blockAt P.bs b).insts[i]? = some I := by rw [blockAt_of hBb]; exact hIi
    -- an available site at `(b, i + 1)` is available at `(b, i)` or is instruction `i` itself
    have hold : ∀ v s, IsDef P.bs v s → DomUse P.bs s b (i + 1) → s ≠ .inst b i → DomUse P.bs s b i := by
      intro v s _ hu hne
      cases s with
      | param d k => exact hu
      | inst d j =>
        rcases hu with ⟨e, hj⟩ | h
        · subst e
          have : j ≠ i := fun e => hne (by rw [e])
          exact .inl ⟨rfl, by omega⟩
        · exact .inr h
    intro v s hs hu
    rcases hcase with ⟨hr, e3, _⟩ | ⟨r, x, hr, _, e3, _⟩
    · rw [e3]
      apply hB v s hs (hold v s hs hu ?_)
      intro e; subst e
      obtain ⟨_, I', hI', hres⟩ := hs
      rw [hIb] at hI'; cases hI'; rw [hr] at hres; cases hres
    · rw [e3]
      by_cases e : s = .inst b i
      · subst e
        obtain ⟨_, I', hI', hres⟩ := hs
        rw [hIb] at hI'; cases hI'; rw [hr] at hres; cases hres
        simp
      · exact upd_isSome (hB v s hs (hold v s hs hu e))
  | @br b σ B t as _ hBb hterm hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hBb
    exact bound_jump (by rw [hbB]; exact hB) (lt_of_get hBb) (by rw [hbB, hterm]; simp [Term.succs]) hB' hp
  | @cbrT b σ B c t ta f fa _ hBb hterm _ hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hBb
    exact bound_jump (by rw [hbB]; exact hB) (lt_of_get hBb) (by rw [hbB, hterm]; simp [Term.succs]) hB' hp
  | @cbrF b σ B c t ta f fa _ hBb hterm _ hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hBb
    exact bound_jump (by rw [hbB]; exact hB) (lt_of_get hBb) (by rw [hbB, hterm]; simp [Term.succs]) hB' hp
  | @sw b σ B sc ts t as _ hBb hterm hmem hj =>
    obtain ⟨B', xs, hB', _, hp, he⟩ := hj
    cases he
    have hbB := blockAt_of hBb
    exact bound_jump (by rw [hbB]; exact hB) (lt_of_get hBb)
      (by rw [hbB, hterm]; simp [Term.succs]; exact ⟨_, hmem⟩) hB' hp

theorem bound_reach {C : CallRel} {args : List Val} {σ0 : Env} (h0 : Init P args σ0) {b i : Nat} {σ : Env}
    (h : Reach P C σ0 (.run b i σ)) : Bound P b i σ := by
  suffices ∀ s, Reach P C σ0 s → ∀ b i σ, s = .run b i σ → Bound P b i σ from this _ h b i σ rfl
  intro s hs
  induction hs with
  | init => intro b i σ e; cases e; exact bound_init h0
  | @step s s' _ hst ih =>
    intro b i σ e; subst e
    obtain ⟨b0, i0, σ1, rfl⟩ := hst.from_run
    exact bound_step (ih b0 i0 σ1 rfl) hst

/-! ## `cbr` conditions are defined -/

/-- A `cbr` condition the IR verifier accepts: a `bool` value, or the constant `0` or `1`. -/
def condTyped (P : Prog) : Opnd → Bool
  | .val v => isBoolTy P.M P.fn v
  | c => (condVal P.fn (fun _ => none) c).isSome

def CondsTyped (P : Prog) : Prop :=
  ∀ b c t ta f fa, (blockAt P.bs b).term = .cbr c t ta f fa → condTyped P c = true

theorem condsTyped_of (h : (List.range P.bs.length).all (fun b =>
    match (blockAt P.bs b).term with
    | .cbr c _ _ _ _ => condTyped P c
    | _ => true) = true) : CondsTyped P := by
  intro b c t ta f fa ht
  by_cases hb : b < P.bs.length
  · have := List.all_eq_true.mp h b (List.mem_range.mpr hb)
    rw [ht] at this; exact this
  · simp [blockAt, List.getElem?_eq_none (Nat.le_of_not_lt hb)] at ht

theorem cond_defined (hwf : WF P.bs) (hty : CondsTyped P) {C : CallRel} {args : List Val} {σ0 : Env}
    (h0 : Init P args σ0) {p : Nat} {σ : Env} {c : Opnd} {t f : Nat} {ta fa : List Opnd}
    (hr : Reach P C σ0 (.run p (blockAt P.bs p).insts.length σ)) (ht : (blockAt P.bs p).term = .cbr c t ta f fa) :
    (condVal P.fn σ c).isSome := by
  have hI := inv_reach hwf h0 hr
  have hc := hty p c t ta f fa ht
  cases c with
  | val v =>
    obtain ⟨s, hs, hu⟩ := hwf.termUse p v hI.reach hI.blk (by rw [ht]; simp [Term.opnds])
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (bound_reach h0 hr v s hs hu)
    obtain ⟨ty, hty', hok⟩ := hI.typed v x hx
    simp only [condTyped, isBoolTy, hty'] at hc
    cases hrow : P.M.types[ty]? with
    | none => rw [hrow] at hc; simp at hc
    | some r =>
      rw [hrow] at hc
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hc
      unfold ValOk at hok
      rw [hrow] at hok
      simp only at hok
      rw [iteF (by rw [hc]; decide), iteT hc] at hok
      obtain ⟨β, rfl⟩ := hok
      simp [condVal, hx]
  | const k => simpa [condTyped, condVal, evalO] using hc
  | str n => simp [condTyped, condVal] at hc
  | func g => simp [condTyped, condVal] at hc
  | type => simp [condTyped, condVal] at hc

end

/-! ## The jump blocks of an accepted witness -/

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 : Env}

/-- A check row with a jump block `p`: `p` ends in a `cbr` whose condition is never `false`. -/
theorem checkRow_jump (hok : CxOk M w cx) (hwf : WF cx.bs) (hpre : cx.assume = true → PreHolds cx w σ0)
    {C : CallRel} {args : List Val} (h0 : Init cx.prog args σ0) {r : CheckRow} {prev : Option Nat} {p : Nat}
    (h : cx.checkRow w r prev = .ok (some p)) :
    ∃ c t ta f fa, (blockAt cx.bs p).term = .cbr c t ta f fa ∧ t ≠ f ∧
      ∀ σ, Reach cx.prog C σ0 (.run p (blockAt cx.bs p).insts.length σ) → condVal cx.fn σ c ≠ some false := by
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
  have hj : jmp = some p := by
    by_cases hn : (goals.n == 2) = true
    · rw [iteT hn] at h; obtain ⟨_, _, hj⟩ := E.bind_ok h; cases hj; rfl
    · rw [iteF hn] at h; obtain ⟨_, _, hj⟩ := E.bind_ok h; cases hj; rfl
  subst hj
  rcases readCheck_cases hrc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ | ⟨cond, hct, rfl, e, hcg⟩
  · cases hn
  · cases e
    obtain ⟨fb, j, I, _, _, _, _, t, ta, fa, ht, htf⟩ := contract_spec hct
    refine ⟨cond, t, ta, fb, fa, ht, htf, fun σ hr hcv => ?_⟩
    have H := here_of hok hwf hpre h0 hr (pt_end hok (p := p))
    have := (condGoals_iff H hcg (cond_avail hok hwf h0 hr ht) hcv).mp (hG _ _ H)
    cases this

end

theorem rows_out {α β : Type} {key : α → Nat} {f : α → Option Nat → E β} :
    ∀ (rs : List α) (prev : Option Nat) (out : List β), Cx.rows key f rs prev = .ok out →
    ∀ y ∈ out, ∃ r ∈ rs, ∃ p, f r p = .ok y
  | [], _, out, h => by unfold Cx.rows at h; cases h; simp
  | r :: rs, prev, out, h => by
    unfold Cx.rows at h
    obtain ⟨b, hb, h⟩ := E.bind_ok h
    obtain ⟨bs, hbs, h⟩ := E.bind_ok h
    cases h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨r, List.mem_cons_self .., prev, hb⟩
    · obtain ⟨r', hr', p, hp⟩ := rows_out rs _ bs hbs y hy
      exact ⟨r', List.mem_cons_of_mem _ hr', p, hp⟩

section
variable {M : Module} {w : FnWitness} {out : Checked} {fn : Fn} {bs : List Block}

theorem checkFunc_jrows (h : checkFunc M w = .ok out) : ∃ cx js, newCx M w = .ok cx ∧
    Cx.rows (·.inst) (fun r prev => cx.checkRow w r prev) w.rm none = .ok js ∧ out.jumps = js.filterMap id := by
  unfold checkFunc at h
  obtain ⟨cx, hcx, h⟩ := E.bind_ok h
  obtain ⟨js, hjs, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  obtain ⟨_, _, h⟩ := E.bind_ok h
  cases h
  exact ⟨cx, js, hcx, hjs, rfl⟩

/-- Every jump block of an accepted witness ends in a `cbr` whose condition is never `false`. -/
theorem checkFunc_jumps (h : checkFunc M w = .ok out) (hfn : M.fns[w.func]? = some fn) (hb : fn.body = some bs)
    (hwf : WF bs) (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨M, fn, bs⟩ args σ0) :
    ∀ p ∈ out.jumps, ∃ c t ta f fa, (blockAt bs p).term = .cbr c t ta f fa ∧ t ≠ f ∧
      ∀ σ, Reach ⟨M, fn, bs⟩ C σ0 (.run p (blockAt bs p).insts.length σ) → condVal fn σ c ≠ some false := by
  obtain ⟨cx, js, hcx, hjs, hj⟩ := checkFunc_jrows h
  obtain ⟨hok, has⟩ := newCx_ok hcx
  have hP := cx_prog hok hfn hb
  have hbs : cx.bs = bs := by rw [show cx.bs = cx.prog.bs from rfl, hP]
  have hfn' : cx.fn = fn := by rw [show cx.fn = cx.prog.fn from rfl, hP]
  have hwf' : WF cx.bs := by rw [hbs]; exact hwf
  have hpre : cx.assume = true → PreHolds cx w σ0 := by rw [has]; intro e; cases e
  rw [← hP] at h0
  rw [hj]
  intro p hp
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.mp hp
  cases e
  obtain ⟨r, _, prev, hrow⟩ := rows_out _ _ _ hjs _ ho
  have := checkRow_jump hok hwf' hpre h0 (C := C) hrow
  rw [hbs, hfn', hP] at this
  exact this

end

/-! ## The rewrite -/

/-- `cbr c t ta f fa` becomes `br t ta`. -/
def brOf (B : Block) : Block :=
  match B.term with
  | .cbr _ t ta _ _ => { B with term := .br t ta }
  | _ => B

def retBlock (J : List Nat) (b : Nat) (B : Block) : Block := if b ∈ J then brOf B else B

def retargetP (P : Prog) (J : List Nat) : Prog := { P with bs := P.bs.mapIdx (retBlock J) }

section
variable {P : Prog} {J : List Nat} {C : CallRel} {σ0 : Env}

theorem ret_get {b : Nat} : (retargetP P J).bs[b]? = (P.bs[b]?).map (retBlock J b) := List.getElem?_mapIdx

theorem retBlock_insts {b : Nat} {B : Block} : (retBlock J b B).insts = B.insts := by
  unfold retBlock brOf; split
  · split <;> rfl
  · rfl

theorem retBlock_params {b : Nat} {B : Block} : (retBlock J b B).params = B.params := by
  unfold retBlock brOf; split
  · split <;> rfl
  · rfl

theorem retBlock_term {b : Nat} {B : Block} : (retBlock J b B).term = B.term ∨
    (b ∈ J ∧ ∃ c t ta f fa, B.term = .cbr c t ta f fa ∧ (retBlock J b B).term = .br t ta) := by
  unfold retBlock
  by_cases hb : b ∈ J
  · rw [iteT hb]
    unfold brOf
    split
    · rename_i c t ta f fa e
      exact .inr ⟨hb, c, t, ta, f, fa, e, rfl⟩
    · exact .inl rfl
  · rw [iteF hb]; exact .inl rfl

theorem jump_ret {σ : Env} {t : Nat} {as : List Opnd} {s : St} (h : Jump P σ t as s) : Jump (retargetP P J) σ t as s := by
  obtain ⟨B, xs, hB, hx, hp, rfl⟩ := h
  refine ⟨retBlock J t B, xs, by rw [ret_get, hB]; rfl, by rw [retBlock_params]; exact hx, ?_, ?_⟩
  · rw [retBlock_params]; exact paramsOk_move rfl rfl hp
  · rw [retBlock_params]

theorem jump_unret {σ : Env} {t : Nat} {as : List Opnd} {s : St} (h : Jump (retargetP P J) σ t as s) : Jump P σ t as s := by
  obtain ⟨B', xs, hB', hx, hp, rfl⟩ := h
  rw [ret_get] at hB'
  cases hB : P.bs[t]? with
  | none => rw [hB] at hB'; cases hB'
  | some B =>
    rw [hB] at hB'; cases hB'
    refine ⟨B, xs, hB, by rw [← retBlock_params (J := J) (b := t)]; exact hx, ?_, by rw [retBlock_params]⟩
    rw [← retBlock_params (J := J) (b := t)]; exact paramsOk_move rfl rfl hp

/-- At every reachable state at the end of a block of `J` that ends in a `cbr`, the condition
is `true`. -/
def JumpsTrue (P : Prog) (C : CallRel) (σ0 : Env) (J : List Nat) : Prop :=
  ∀ p ∈ J, ∀ σ c t ta f fa, Reach P C σ0 (.run p (blockAt P.bs p).insts.length σ) →
    (blockAt P.bs p).term = .cbr c t ta f fa → condVal P.fn σ c = some true

theorem step_ret (hJ : JumpsTrue P C σ0 J) {s s' : St} (hr : Reach P C σ0 s) :
    Step P C s s' ↔ Step (retargetP P J) C s s' := by
  have hgB : ∀ {b B}, P.bs[b]? = some B → (retargetP P J).bs[b]? = some (retBlock J b B) := by
    intro b B hB; rw [ret_get, hB]; rfl
  -- a terminator step of `P` at block `b`, read off the retargeted block
  have hterm : ∀ {b σ B}, P.bs[b]? = some B → Reach P C σ0 (.run b B.insts.length σ) →
      ∀ c t ta f fa, B.term = .cbr c t ta f fa → b ∈ J → condVal P.fn σ c = some true := by
    intro b σ B hB hrb c t ta f fa ht hbJ
    have hbB := blockAt_of hB
    exact hJ b hbJ σ c t ta f fa (by rw [hbB]; exact hrb) (by rw [hbB]; exact ht)
  constructor
  · intro h
    cases h with
    | inst hB hI hx his =>
      exact .inst (hgB hB) (by rw [retBlock_insts]; exact hI) hx (IStep.move (P := P) (P' := retargetP P J) rfl rfl his)
    | @br b σ B t as _ hB ht hj =>
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, c, _, _, _, _, e, _⟩
      · have := Step.br (C := C) (hgB hB) (by rw [e]; exact ht) (jump_ret hj); rw [retBlock_insts] at this; exact this
      · rw [ht] at e; cases e
    | @cbrT b σ B c t ta f fa _ hB ht hc hj =>
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, c', t', ta', f', fa', e, e'⟩
      · have := Step.cbrT (C := C) (hgB hB) (by rw [e]; exact ht) hc (jump_ret hj); rw [retBlock_insts] at this
        exact this
      · rw [ht] at e; cases e
        have := Step.br (C := C) (hgB hB) e' (jump_ret hj); rw [retBlock_insts] at this; exact this
    | @cbrF b σ B c t ta f fa _ hB ht hc hj =>
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨hbJ, c', t', ta', f', fa', e, _⟩
      · have := Step.cbrF (C := C) (hgB hB) (by rw [e]; exact ht) hc (jump_ret hj); rw [retBlock_insts] at this
        exact this
      · have := hterm hB hr c t ta f fa ht hbJ
        rw [hc] at this; cases this
    | @sw b σ B sc ts t as _ hB ht hm hj =>
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, c, _, _, _, _, e, _⟩
      · have := Step.sw (C := C) (hgB hB) (by rw [e]; exact ht) hm (jump_ret hj); rw [retBlock_insts] at this
        exact this
      · rw [ht] at e; cases e
    | @ret b σ B o v hB ht he =>
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, c, _, _, _, _, e, _⟩
      · have := Step.ret (C := C) (hgB hB) (by rw [e]; exact ht) he; rw [retBlock_insts] at this; exact this
      · rw [ht] at e; cases e
  · intro h
    have hback : ∀ {b B'}, (retargetP P J).bs[b]? = some B' → ∃ B, P.bs[b]? = some B ∧ B' = retBlock J b B := by
      intro b B' hB'
      rw [ret_get] at hB'
      cases hB : P.bs[b]? with
      | none => rw [hB] at hB'; cases hB'
      | some B => rw [hB] at hB'; cases hB'; exact ⟨B, rfl, rfl⟩
    cases h with
    | inst hB' hI hx his =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      exact .inst hB (by rw [← retBlock_insts (J := J)]; exact hI) hx (IStep.move (P := retargetP P J) (P' := P) rfl rfl his)
    | @br b σ B' t as _ hB' ht hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [retBlock_insts]
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨hbJ, c, t', ta', f, fa, e, e'⟩
      · exact .br hB (by rw [← e]; exact ht) (jump_unret hj)
      · rw [e'] at ht; cases ht
        have hr' : Reach P C σ0 (.run b B.insts.length σ) := by rw [retBlock_insts] at hr; exact hr
        exact .cbrT hB e (hterm hB hr' _ _ _ _ _ e hbJ) (jump_unret hj)
    | @cbrT b σ B' c t ta f fa _ hB' ht hc hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [retBlock_insts]
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
      · exact .cbrT hB (by rw [← e]; exact ht) hc (jump_unret hj)
      · rw [e'] at ht; cases ht
    | @cbrF b σ B' c t ta f fa _ hB' ht hc hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [retBlock_insts]
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
      · exact .cbrF hB (by rw [← e]; exact ht) hc (jump_unret hj)
      · rw [e'] at ht; cases ht
    | @sw b σ B' sc ts t as _ hB' ht hm hj =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [retBlock_insts]
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
      · exact .sw hB (by rw [← e]; exact ht) hm (jump_unret hj)
      · rw [e'] at ht; cases ht
    | @ret b σ B' o v hB' ht he =>
      obtain ⟨B, hB, rfl⟩ := hback hB'
      rw [retBlock_insts]
      rcases retBlock_term (J := J) (b := b) (B := B) with e | ⟨_, _, _, _, _, _, _, e'⟩
      · exact .ret hB (by rw [← e]; exact ht) he
      · rw [e'] at ht; cases ht

theorem reach_ret (hJ : JumpsTrue P C σ0 J) (s : St) : Reach P C σ0 s ↔ Reach (retargetP P J) C σ0 s := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | step hs hst ih => exact .step ih ((step_ret hJ hs).mp hst)
  · intro h
    induction h with
    | init => exact .init
    | step _ hst ih => exact .step ih ((step_ret hJ ih).mpr hst)

end

theorem del_blockAt {P : Prog} {Q : List Nat} {b : Nat} :
    (blockAt (deleteP P Q).bs b).term = (blockAt P.bs b).term ∧
    (blockAt (deleteP P Q).bs b).insts.length = (blockAt P.bs b).insts.length := by
  unfold blockAt
  rw [del_get]
  cases P.bs[b]? with
  | none => exact ⟨rfl, rfl⟩
  | some B => exact ⟨rfl, del_len⟩

/-- **Retargeting theorem.** For an accepted witness of a well-formed body whose `cbr`
conditions are typed, deleting the removable checks and turning each jump block's `cbr` into a
`br` to its `then` target keeps every reachable state, return and trap, for every entry state
and callee behaviour. -/
theorem checkFunc_retarget {M : Module} {w : FnWitness} {out : Checked} {fn : Fn} {bs : List Block}
    (h : checkFunc M w = .ok out) (hfn : M.fns[w.func]? = some fn) (hb : fn.body = some bs) (hwf : WF bs)
    (hty : CondsTyped ⟨M, fn, bs⟩) (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨M, fn, bs⟩ args σ0)
    (s : St) :
    Reach ⟨M, fn, bs⟩ C σ0 s ↔ Reach (retargetP (deleteP ⟨M, fn, bs⟩ out.insts) out.jumps) C σ0 s := by
  have hdel := checkFunc_delete h hfn hb hwf C h0
  refine (hdel s).trans (reach_ret ?_ s)
  intro p hp σ c t ta f fa hr ht
  have ⟨et, el⟩ := del_blockAt (P := ⟨M, fn, bs⟩) (Q := out.insts) (b := p)
  rw [el] at hr
  rw [et] at ht
  have hr' := (hdel _).mpr hr
  obtain ⟨c', t', ta', f', fa', ht', _, hnf⟩ := checkFunc_jumps h hfn hb hwf C h0 p hp
  rw [ht] at ht'; cases ht'
  have hd := cond_defined (P := ⟨M, fn, bs⟩) hwf hty h0 hr' ht
  obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hd
  cases β with
  | true => exact hβ
  | false => exact absurd hβ (hnf σ hr')

end Checked
