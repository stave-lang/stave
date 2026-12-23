import Calls.Audit
import Calls.Run

open Checked Model

namespace Calls

def namedOpnd (n : Nat) : Opnd → Prop
  | .func h => h < n
  | _ => True

def NamesOk (n : Nat) (M : Module) : Prop :=
  ∀ (g : Nat) (P : Prog) (b : Nat) (B : Block), progAt M g = some P → P.bs[b]? = some B →
    (∀ I ∈ B.insts, ∀ o ∈ (if I.op = .call then I.args.drop 1 else I.args), namedOpnd n o) ∧ ∀ o ∈ B.term.opnds, namedOpnd n o

def Unknown (M : Module) (c : Conf) : Prop :=
  ∃ f fs P B I xs, c = .run f fs ∧ progAt M f.fn = some P ∧ P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧
    evalArgs P.fn f.env I.args = some xs ∧ instSem P.M P.fn I xs = .any

def Answered (e : Option Event) : Prop := ∃ g ys v, e = some ⟨g, ys, .ret v⟩

section
variable {n : Nat} {M : Module} {fn : Fn} {σ : Env}

theorem named_eval (hn : EnvNamed n σ) {o : Opnd} (ho : namedOpnd n o) {x : Val} (h : evalO fn σ o = some x) : Named n x := by
  intro g e; subst e
  cases o with
  | val v => exact hn v _ h g rfl
  | func h' => simp only [evalO, Option.some.injEq, Val.fn.injEq] at h; subst h; exact ho
  | const c => simp only [evalO] at h; split at h <;> cases h
  | str _ => cases h
  | type => cases h

theorem named_args (hn : EnvNamed n σ) : ∀ {os : List Opnd} {xs : List Val}, (∀ o ∈ os, namedOpnd n o) →
    evalArgs fn σ os = some xs → ∀ x ∈ xs, Named n x
  | [], xs, _, h => by have := evalArgs_nil h; subst this; intro x hx; cases hx
  | o :: os, xs, ho, h => by
    obtain ⟨x, ys, rfl, h1, h2⟩ := evalArgs_cons h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact named_eval hn (ho o (List.mem_cons_self ..)) h1
    · exact named_args hn (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) h2 y hy

theorem named_jumpArgs (hn : EnvNamed n σ) : ∀ {ps : List Nat} {os : List Opnd} {xs : List Val},
    (∀ o ∈ os, namedOpnd n o) → jumpArgs M fn σ ps os = some xs → ∀ x ∈ xs, Named n x
  | [], [], xs, _, h => by unfold jumpArgs at h; cases h; intro x hx; cases hx
  | [], _ :: _, _, _, h => by unfold jumpArgs at h; cases h
  | _ :: _, [], _, _, h => by unfold jumpArgs at h; cases h
  | p :: ps, o :: os, xs, ho, h => by
    unfold jumpArgs at h
    split at h
    · rename_i x ys h1 h2
      cases h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · unfold jumpArg at h1
        split at h1
        · split at h1
          · intro g e; subst e
            simp only [Option.map_eq_some_iff] at h1
            obtain ⟨_, _, e⟩ := h1; cases e
          · exact named_eval hn (ho _ (List.mem_cons_self ..)) h1
        · exact named_eval hn (ho _ (List.mem_cons_self ..)) h1
      · exact named_jumpArgs hn (fun o' h' => ho o' (List.mem_cons_of_mem _ h')) h2 y hy
    · cases h

theorem known_value_is_no_name {I : Inst} {xs : List Val} {x : Val} (h : instSem M fn I xs = .val x) : Named n x := by
  intro g e; subst e
  unfold instSem at h
  obtain ⟨op, args, res, ty⟩ := I
  simp only at h
  split at h <;> (repeat' split at h) <;> cases h

theorem named_seen {x y : Val} (h : seen x = seen y) (hy : Named n y) : Named n x := by
  intro g e; subst e
  cases y <;> cases h
  exact hy g rfl

theorem named_list {xs ys : List Val} (h : xs.map seen = ys.map seen) (hy : ∀ y ∈ ys, Named n y) : ∀ x ∈ xs, Named n x := by
  intro x hx
  have hm : seen x ∈ ys.map seen := by rw [← h]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, hy', e⟩ := List.mem_map.mp hm
  exact named_seen e.symm (hy y hy')

theorem named_init_env {P : Prog} {args : List Val} {σ₀ : Env} (h : Init P args σ₀) (ha : ∀ x ∈ args, Named n x) :
    EnvNamed n σ₀ := by
  obtain ⟨B, _, _, _, rfl⟩ := h
  exact envNamed_bindAll (fun _ _ h => by cases h) ha

theorem named_jump {P : Prog} {t : Nat} {as : List Opnd} {s : St} (hn : EnvNamed n σ) (ha : ∀ o ∈ as, namedOpnd n o)
    (h : Jump P σ t as s) : ∃ b σ', s = .run b 0 σ' ∧ EnvNamed n σ' := by
  obtain ⟨B, xs, _, hx, _, rfl⟩ := h
  exact ⟨_, _, rfl, envNamed_bindAll hn (named_jumpArgs hn ha hx)⟩

theorem named_enter {g : Nat} {ys : List Val} {f : Frame} (h : Enter M g ys f) (hy : ∀ y ∈ ys, Named n y) : EnvNamed n f.env := by
  obtain ⟨_, _, _, ha, hi, _⟩ := h
  exact named_init_env hi (named_list ha hy)

theorem named_resume {P : Prog} {f f' : Frame} {v : Option Val} (h : Resume P f v f') (hf : EnvNamed n f.env)
    (hv : ∀ x, v = some x → Named n x) : EnvNamed n f'.env := by
  obtain ⟨_, I, _, _, hm⟩ := h
  cases hr : I.res with
  | none => rw [hr] at hm; simp only at hm; subst hm; exact hf
  | some r =>
    rw [hr] at hm; simp only at hm
    obtain ⟨x, e, _, rfl⟩ := hm
    exact envNamed_upd hf (named_seen (seen_seen x) (hv x e))

theorem a_known_step_keeps_names (hN : NamesOk n M) {F : Foreign} {c d : Conf} {e : Option Event} (ha : AllNamed n c)
    (hs : Go M F c e d) (hu : ¬ Unknown M c) (hans : ¬ Answered e) : AllNamed n d := by
  have stay : ∀ {f fs P B I xs}, c = .run f fs → progAt M f.fn = some P → P.bs[f.blk]? = some B → B.insts[f.ix]? = some I →
      evalArgs P.fn f.env I.args = some xs → instSem P.M P.fn I xs = .any → AllNamed n d :=
    fun h1 h2 h3 h4 h5 h6 => absurd ⟨_, _, _, _, _, _, h1, h2, h3, h4, h5, h6⟩ hu
  cases hs with
  | plain _ hm =>
    cases hm with
    | @inner P f fs s hP hc hxs =>
      obtain ⟨hf, hfs⟩ := ha
      have hstep := hxs.1
      clear hxs
      obtain ⟨g, b, i, σ⟩ := f
      cases hstep with
      | @inst _ _ _ B I xs _ hB hI hx hi =>
        cases hi with
        | val h1 _ _ => exact ⟨envNamed_upd hf (known_value_is_no_name h1), hfs⟩
        | unit => exact ⟨hf, hfs⟩
        | trap => trivial
        | anyVal h1 => exact stay rfl hP hB hI hx h1
        | anyUnit => exact ⟨hf, hfs⟩
        | anyTrap => trivial
        | callVal h1 => exact absurd ⟨B, I, xs, hB, hI, hx, h1⟩ (hc _ _)
        | callUnit => exact ⟨hf, hfs⟩
        | callTrap => trivial
      | br hB ht hj =>
        have ho := (hN g P b _ hP hB).2
        rw [ht] at ho
        obtain ⟨_, _, rfl, h⟩ := named_jump hf (fun o h => ho o (by simp [Term.opnds]; exact h)) hj
        exact ⟨h, hfs⟩
      | cbrT hB ht _ hj =>
        have ho := (hN g P b _ hP hB).2
        rw [ht] at ho
        obtain ⟨_, _, rfl, h⟩ := named_jump hf (fun o h => ho o (by simp [Term.opnds]; simp [h])) hj
        exact ⟨h, hfs⟩
      | cbrF hB ht _ hj =>
        have ho := (hN g P b _ hP hB).2
        rw [ht] at ho
        obtain ⟨_, _, rfl, h⟩ := named_jump hf (fun o h => ho o (by simp [Term.opnds]; simp [h])) hj
        exact ⟨h, hfs⟩
      | @sw _ _ B sc ts t as _ hB ht hm hj =>
        have ho := (hN g P b _ hP hB).2
        rw [ht] at ho
        obtain ⟨_, _, rfl, h⟩ := named_jump hf (fun o h => ho o (by simp [Term.opnds]; exact .inr ⟨_, _, hm, h⟩)) hj
        exact ⟨h, hfs⟩
      | @ret _ _ B o v hB ht hv =>
        have ho := (hN g P b _ hP hB).2
        rw [ht] at ho
        refine ⟨?_, hfs⟩
        intro x e; subst e
        cases o with
        | none => cases hv
        | some o =>
          simp only [evalRet, Option.map_eq_some_iff, Option.some.injEq] at hv
          obtain ⟨y, hy, rfl⟩ := hv
          exact named_eval hf (ho o (by simp [Term.opnds])) hy
    | @enter P f fs g ys f' hP hc h₁ =>
      obtain ⟨B, I, xs, hB, hI, hx, hs⟩ := hc
      have ⟨hop, e, _⟩ := instSem_call_inv hs
      subst e
      have ho := (hN _ P _ B hP hB).1 I (List.mem_of_getElem? hI)
      rw [ite_eq_left hop] at ho
      cases hargs : I.args with
      | nil => rw [hargs] at hx; have := evalArgs_nil hx; cases this
      | cons o rest =>
        rw [hargs] at hx ho
        obtain ⟨_, _, e, _, h2⟩ := evalArgs_cons hx
        cases e
        refine ⟨named_enter h₁ (named_args ha.1 (by simpa using ho) h2), ?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact ha.1
        · exact ha.2 k hk
    | foreign => exact absurd ⟨_, _, _, rfl⟩ hans
    | foreignTrap => trivial
    | back hP h₂ =>
      exact ⟨named_resume h₂ (ha.2 _ (List.mem_cons_self ..)) ha.1, fun k hk => ha.2 k (List.mem_cons_of_mem _ hk)⟩
  | enter hP hv _ =>
    obtain ⟨B, I, zs, hB, hI, hop, hx, _⟩ := hv
    exact stay rfl hP hB hI hx (instSem_other hop)
  | foreign => exact absurd ⟨_, _, _, rfl⟩ hans
  | foreignTrap => trivial

def SourceNames (M : Module) : Prop :=
  ∀ (g : Nat) (P : Prog) (b : Nat) (B : Block), progAt M g = some P → P.bs[b]? = some B →
    (∀ I ∈ B.insts, ∀ o ∈ I.args, namedOpnd M.fns.length o) ∧ ∀ o ∈ B.term.opnds, namedOpnd M.fns.length o

theorem progAt_either {pl : Plan} {g' : Nat} {P' : Prog} (h : progAt (apply M pl) g' = some P') :
    ∃ g fn bs, M.fns[g]? = some fn ∧ fn.body = some bs ∧ P' = newProg M pl fn bs g g' := by
  have hlt := progAt_lt h
  have hl : (apply M pl).fns.length = M.fns.length + M.fns.length := by
    show (M.fns.mapIdx _ ++ M.fns.mapIdx _).length = _
    rw [List.length_append, List.length_mapIdx, List.length_mapIdx]
  rw [hl] at hlt
  have key : ∃ g, g < M.fns.length ∧ (g' = g ∨ g' = M.fns.length + g) := by
    rcases Nat.lt_or_ge g' M.fns.length with h | h
    · exact ⟨g', h, .inl rfl⟩
    · exact ⟨g' - M.fns.length, by omega, .inr (by omega)⟩
  obtain ⟨g, hg, hs⟩ := key
  cases hP : progAt M g with
  | none => rw [(progAt_new_none hg hs).mpr hP] at h; cases h
  | some P =>
    obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
    rw [progAt_new hf hb hs] at h
    cases h
    exact ⟨g, fn, bs, hf, hb, rfl⟩

theorem rewriting_keeps_names (h : SourceNames M) (pl : Plan) : NamesOk M.fns.length (apply M pl) := by
  intro g' P' b B' hP' hB'
  obtain ⟨g, fn, bs, hf, hb, rfl⟩ := progAt_either hP'
  obtain ⟨B, hB, rfl⟩ := new_back hB'
  have ⟨hi, ht⟩ := h g _ b B (progAt_of hf hb) hB
  constructor
  · intro I' hI'
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hI'
    obtain ⟨I, hI, rfl⟩ := new_inst_back (by rw [List.getElem?_eq_getElem hj, e])
    have hargs := hi I (List.mem_of_getElem? hI)
    have hsub : ∀ J : Inst, (J.args = I.args ∨ ∃ k rest, J.op = .call ∧ I.args = k :: rest ∧ J.args.drop 1 = rest) →
        ∀ o ∈ (if J.op = .call then J.args.drop 1 else J.args), namedOpnd M.fns.length o := by
      intro J hJ o ho
      rcases hJ with e | ⟨k, rest, hop, e, e'⟩
      · refine hargs o ?_
        rw [e] at ho
        split at ho
        · exact List.mem_of_mem_drop ho
        · exact ho
      · rw [ite_eq_left hop, e'] at ho
        exact hargs o (by rw [e]; exact List.mem_cons_of_mem _ ho)
    refine hsub _ ?_
    generalize hq : (siteLists (pl g) g g').2.2 = qs
    generalize hc : (siteLists (pl g) g g').1 = cs
    unfold swapInst
    simp only
    by_cases h1 : delSite bs cs b j = true
    · rw [ite_eq_left h1, toUnchecked_nop]
      left
      split <;> rfl
    · rw [ite_eq_right h1]
      split
      · by_cases hop : I.op = .call
        · cases ha : I.args with
          | nil => left; unfold toUnchecked; rw [hop, ha]; exact ha
          | cons k rest =>
            cases k with
            | func k =>
              right
              rw [toUnchecked_call hop ha]
              exact ⟨_, rest, hop, rfl, rfl⟩
            | val _ => left; unfold toUnchecked; rw [hop, ha]; exact ha
            | const _ => left; unfold toUnchecked; rw [hop, ha]; exact ha
            | str _ => left; unfold toUnchecked; rw [hop, ha]; exact ha
            | type => left; unfold toUnchecked; rw [hop, ha]; exact ha
        · left; rw [toUnchecked_other hop]
      · exact .inl rfl
  · intro o ho
    rcases swapBlock_term (n := M.fns.length) (cs := (siteLists (pl g) g g').1) (js := (siteLists (pl g) g g').2.1)
      (qs := (siteLists (pl g) g g').2.2) (bs₀ := bs) (b := b) (B := B) with e | ⟨_, c, t, ta, f, fa, e, e'⟩
    · rw [e] at ho; exact ht o ho
    · rw [e'] at ho
      exact ht o (by rw [e]; simp only [Term.opnds] at ho ⊢; exact List.mem_cons_of_mem _ (List.mem_append_left _ ho))

theorem every_state_is_named {F : Foreign} {c₀ c : Conf} {tr : List Event} (h₀ : AllNamed n c₀)
    (hr : Runs (GStep n M F) c₀ tr c) : AllNamed n c := by
  induction hr with
  | init => exact h₀
  | @step _ c e d _ hs ih =>
    obtain ⟨hm, hd⟩ := hs
    have top : ∀ {f fs f'}, c = .run f fs → d = .run f' (f :: fs) → AllNamed n d := by
      intro f fs f' e1 e2
      subst e1 e2
      refine ⟨hd, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ih.1
      · exact ih.2 k hk
    cases hm with
    | plain _ hm =>
      cases hm with
      | @inner _ f fs s =>
        cases s with
        | run b i σ => exact ⟨hd, ih.2⟩
        | ret v => exact ⟨hd, ih.2⟩
        | trap k => trivial
      | enter => exact top rfl rfl
      | foreign => exact ⟨hd, ih.2⟩
      | foreignTrap => trivial
      | back => exact ⟨hd, fun k hk => ih.2 k (List.mem_cons_of_mem _ hk)⟩
    | enter => exact top rfl rfl
    | foreign => exact ⟨hd, ih.2⟩
    | foreignTrap => trivial

theorem only_the_unknown_can_name_an_unchecked_copy (h : SourceNames M) (pl : Plan) {F : Foreign} {c₀ c d : Conf}
    {tr : List Event} {e : Option Event} (h₀ : AllNamed M.fns.length c₀)
    (hr : Runs (GStep M.fns.length (apply M pl) F) c₀ tr c) (hs : Go (apply M pl) F c e d)
    (hcut : ¬ GStep M.fns.length (apply M pl) F c e d) : Unknown (apply M pl) c ∨ Answered e := by
  by_cases hu : Unknown (apply M pl) c
  · exact .inl hu
  · by_cases hans : Answered e
    · exact .inr hans
    · exact absurd ⟨hs, (a_known_step_keeps_names (rewriting_keeps_names h pl) (every_state_is_named h₀ hr) hs hu hans).conf⟩ hcut

def sourceNamesB (M : Module) : Bool :=
  let ok : Opnd → Bool := fun o => match o with
    | .func h => decide (h < M.fns.length)
    | _ => true
  M.fns.all (fun fn => match fn.body with
    | some bs => bs.all (fun B => B.insts.all (fun I => I.args.all ok) && B.term.opnds.all ok)
    | none => true)

theorem sourceNames_of (h : sourceNamesB M = true) : SourceNames M := by
  intro g P b B hP hB
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have h1 := List.all_eq_true.mp h fn (List.mem_of_getElem? hf)
  rw [hb] at h1
  have h2 := List.all_eq_true.mp h1 B (List.mem_of_getElem? hB)
  rw [Bool.and_eq_true] at h2
  have conv : ∀ o, (match o with | .func h => decide (h < M.fns.length) | _ => true) = true → namedOpnd M.fns.length o := by
    intro o ho
    cases o with
    | func h => exact of_decide_eq_true (p := h < M.fns.length) ho
    | _ => trivial
  constructor
  · intro I hI o ho
    exact conv o (List.all_eq_true.mp (List.all_eq_true.mp h2.1 I hI) o ho)
  · intro o ho
    exact conv o (List.all_eq_true.mp h2.2 o ho)

theorem deep_source_names : SourceNames deepModule := sourceNames_of (by decide)

end

end Calls
