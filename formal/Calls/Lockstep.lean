import Calls.Step
import Calls.Value

open Checked Model

namespace Calls

section Applied

variable {M : Module} {X : Nat → Pact} {pl : Plan}

theorem progAt_some {g : Nat} {P : Prog} (h : progAt M g = some P) :
    ∃ fn bs, M.fns[g]? = some fn ∧ fn.body = some bs ∧ P = ⟨M, fn, bs⟩ := by
  unfold progAt at h
  cases hf : M.fns[g]? with
  | none => rw [hf] at h; cases h
  | some fn =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    cases hb : fn.body with
    | none => rw [hb] at h; cases h
    | some bs => rw [hb] at h; cases h; exact ⟨fn, bs, rfl, hb, rfl⟩

theorem progAt_of {g : Nat} {fn : Fn} {bs : List Block} (hf : M.fns[g]? = some fn) (hb : fn.body = some bs) :
    progAt M g = some ⟨M, fn, bs⟩ := by
  unfold progAt; rw [hf]; simp [hb]

theorem progAt_lt {g : Nat} {P : Prog} (h : progAt M g = some P) : g < M.fns.length := by
  obtain ⟨fn, _, hf, _⟩ := progAt_some h
  exact (List.getElem?_eq_some_iff.mp hf).1

abbrev table (M : Module) (pl : Plan) : List Fn := (apply M pl).fns

theorem table_checked {g : Nat} (hg : g < M.fns.length) :
    (table M pl)[g]? = (M.fns[g]?).map (checkedCopy M (pl g)) := by
  show (M.fns.mapIdx _ ++ M.fns.mapIdx _)[g]? = _
  rw [List.getElem?_append_left (by rw [List.length_mapIdx]; exact hg), List.getElem?_mapIdx]

theorem table_unchecked {g : Nat} :
    (table M pl)[M.fns.length + g]? = (M.fns[g]?).map (uncheckedCopy M (pl g)) := by
  show (M.fns.mapIdx _ ++ M.fns.mapIdx _)[M.fns.length + g]? = _
  rw [List.getElem?_append_right (by rw [List.length_mapIdx]; omega), List.length_mapIdx,
    Nat.add_sub_cancel_left, List.getElem?_mapIdx]

theorem table_ok : Table M (table M pl) := by
  constructor
  · intro g hg
    rw [table_checked hg]
    cases M.fns[g]? <;> rfl
  · intro g _
    rw [table_unchecked]
    cases M.fns[g]? <;> rfl

def siteLists (p : FnPlan) (g g' : Nat) : List Nat × List Nat × List Nat :=
  if g' = g then (p.checks, p.jumps, p.calls)
  else (p.checks ++ p.entryChecks, p.jumps ++ p.entryJumps, p.calls ++ p.entryCalls)

def newBody (M : Module) (pl : Plan) (fn : Fn) (bs : List Block) (g g' : Nat) : List Block :=
  let l := siteLists (pl g) g g'
  rewrite M.fns.length ⟨M, fn, bs⟩ l.1 l.2.1 l.2.2

def newProg (M : Module) (pl : Plan) (fn : Fn) (bs : List Block) (g g' : Nat) : Prog :=
  let l := siteLists (pl g) g g'
  New M (table M pl) fn (some (newBody M pl fn bs g g')) bs l.1 l.2.1 l.2.2

theorem siteLists_checked {p : FnPlan} {g : Nat} : siteLists p g g = (p.checks, p.jumps, p.calls) := ite_eq_left rfl

theorem siteLists_unchecked {p : FnPlan} {g n : Nat} (h : 0 < n) :
    siteLists p g (n + g) = (p.checks ++ p.entryChecks, p.jumps ++ p.entryJumps, p.calls ++ p.entryCalls) :=
  ite_eq_right (by omega)

theorem progAt_new {g g' : Nat} {fn : Fn} {bs : List Block} (hf : M.fns[g]? = some fn) (hb : fn.body = some bs)
    (hs : g' = g ∨ g' = M.fns.length + g) : progAt (apply M pl) g' = some (newProg M pl fn bs g g') := by
  have hg : g < M.fns.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold progAt
  rcases hs with rfl | rfl
  · rw [show (apply M pl).fns = table M pl from rfl, table_checked hg, hf]
    simp only [Option.map_some, Option.bind_some, checkedCopy, hb]
    simp [newProg, newBody, siteLists_checked, New, copyOf, table, apply]
  · have hn : 0 < M.fns.length := by omega
    rw [show (apply M pl).fns = table M pl from rfl, table_unchecked, hf]
    simp only [Option.map_some, Option.bind_some, uncheckedCopy, hb]
    simp only [newProg, newBody, siteLists_unchecked hn, New, copyOf, table, apply]

theorem progAt_new_none {g g' : Nat} (hg : g < M.fns.length) (hs : g' = g ∨ g' = M.fns.length + g) :
    progAt (apply M pl) g' = none ↔ progAt M g = none := by
  have hget : ∃ fn, M.fns[g]? = some fn := ⟨_, List.getElem?_eq_getElem hg⟩
  obtain ⟨fn, hf⟩ := hget
  cases hb : fn.body with
  | some bs =>
    rw [progAt_new hf hb hs, progAt_of hf hb]; simp
  | none =>
    have h1 : progAt M g = none := by unfold progAt; rw [hf]; simp [hb]
    have h2 : progAt (apply M pl) g' = none := by
      unfold progAt
      rcases hs with rfl | rfl
      · rw [show (apply M pl).fns = table M pl from rfl, table_checked hg, hf]; simp [checkedCopy, hb]
      · rw [show (apply M pl).fns = table M pl from rfl, table_unchecked, hf]; simp [uncheckedCopy, hb]
    simp [h1, h2]

theorem fit_new (hp : PlanOk M X pl) {g g' : Nat} {fn : Fn} {bs : List Block} (hf : M.fns[g]? = some fn)
    (hb : fn.body = some bs) {args : List Val} {σ₀ : Env} (h₀ : Init ⟨M, fn, bs⟩ args σ₀)
    (hs : g' = g ∨ (g' = M.fns.length + g ∧ (X g).pre (args.map seen))) :
    Fit M X ⟨M, fn, bs⟩ σ₀ (siteLists (pl g) g g').1 (siteLists (pl g) g g').2.1 (siteLists (pl g) g g').2.2 := by
  have hok := hp g _ (progAt_of hf hb)
  have hg : g < M.fns.length := (List.getElem?_eq_some_iff.mp hf).1
  rcases hs with rfl | ⟨rfl, hpre⟩
  · rw [siteLists_checked]
    exact ⟨hok.checks args σ₀ h₀, hok.jumps args σ₀ h₀, hok.calls args σ₀ h₀⟩
  · rw [siteLists_unchecked (show 0 < M.fns.length by omega)]
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hok.checks args σ₀ h₀ q hq
      · exact hok.entryChecks args σ₀ h₀ hpre q hq
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hok.jumps args σ₀ h₀ q hq
      · exact hok.entryJumps args σ₀ h₀ hpre q hq
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hok.calls args σ₀ h₀ q hq
      · exact hok.entryCalls args σ₀ h₀ hpre q hq

end Applied

section Relation

def Good (M : Module) (X : Nat → Pact) (f f' : Frame) (args : List Val) : Prop :=
  ∃ P σ₀, progAt M f.fn = some P ∧ Init P args σ₀ ∧ XReach P (Keeps X) σ₀ (.run f.blk f.ix f.env) ∧
    SameFrame M.fns.length f f' ∧ (f'.fn = M.fns.length + f.fn → (X f.fn).pre (args.map seen))

def Linked (M : Module) (X : Nat → Pact) (g₀ : Nat) (ys₀ : List Val) : Nat → List Val → List Frame → List Frame → Prop
  | g, ys, [], [] => g = g₀ ∧ ys.map seen = ys₀.map seen
  | g, ys, f :: fs, f' :: fs' => ∃ P args zs, progAt M f.fn = some P ∧ SentAt P f g zs ∧ zs.map seen = ys.map seen ∧
      Good M X f f' args ∧ Linked M X g₀ ys₀ f.fn args fs fs'
  | _, _, _, _ => False

def Rel (M : Module) (X : Nat → Pact) (g₀ : Nat) (ys₀ : List Val) : Conf → Conf → Prop
  | .run f fs, .run f' fs' => ∃ args, Good M X f f' args ∧ Linked M X g₀ ys₀ f.fn args fs fs'
  | .ret v fs, .ret v' fs' => v' = v ∧ ∃ g ys, (X g).post (ys.map seen) (v.map seen) ∧ Linked M X g₀ ys₀ g ys fs fs'
  | .trap k, .trap k' => k = k'
  | _, _ => False

variable {M : Module} {X : Nat → Pact} {pl : Plan} {F : Foreign} {g₀ : Nat} {ys₀ : List Val}

theorem Linked.same : ∀ {g : Nat} {ys : List Val} {fs fs' : List Frame}, Linked M X g₀ ys₀ g ys fs fs' →
    SameStack M.fns.length fs fs'
  | _, _, [], [], _ => trivial
  | _, _, _ :: _, _ :: _, ⟨_, _, _, _, _, _, hg, hl⟩ => by
    obtain ⟨_, _, _, _, _, hs, _⟩ := hg
    exact ⟨hs, hl.same⟩
  | _, _, [], _ :: _, h => h.elim
  | _, _, _ :: _, [], h => h.elim

theorem Rel.same {c c' : Conf} (h : Rel M X g₀ ys₀ c c') : SameConf M.fns.length c c' := by
  cases c <;> cases c' <;> first
    | exact h.elim
    | skip
  · obtain ⟨args, ⟨_, _, _, _, _, hs, _⟩, hl⟩ := h
    exact ⟨hs, hl.same⟩
  · obtain ⟨e, _, _, _, hl⟩ := h
    exact ⟨e.symm, hl.same⟩
  · exact h

theorem sameFrame_inj {n : Nat} {f₁ f₂ f' : Frame} (h₁ : SameFrame n f₁ f') (h₂ : SameFrame n f₂ f') : f₁ = f₂ := by
  obtain ⟨a₁, b₁, c₁, d₁⟩ := f₁
  obtain ⟨a₂, b₂, c₂, d₂⟩ := f₂
  obtain ⟨hl, hf, hb, hi, he⟩ := h₁
  obtain ⟨hl', hf', hb', hi', he'⟩ := h₂
  simp only at *
  have : a₁ = a₂ := by omega
  subst this
  rw [← hb, ← hi, ← he, ← hb', ← hi', ← he']

theorem sameStack_inj {n : Nat} : ∀ {s₁ s₂ s' : List Frame}, SameStack n s₁ s' → SameStack n s₂ s' → s₁ = s₂
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h₁, k₁⟩, ⟨h₂, k₂⟩ => by rw [sameFrame_inj h₁ h₂, sameStack_inj k₁ k₂]
  | [], _ :: _, [], _, h => h.elim
  | [], _ :: _, _ :: _, h, _ => h.elim
  | _ :: _, [], [], h, _ => h.elim
  | _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], h, _ => h.elim
  | [], [], _ :: _, h, _ => h.elim

theorem sameConf_inj {n : Nat} {c₁ c₂ c' : Conf} (h₁ : SameConf n c₁ c') (h₂ : SameConf n c₂ c') : c₁ = c₂ := by
  cases c' with
  | run f' fs' =>
    cases c₁ <;> first | exact h₁.elim | skip
    cases c₂ <;> first | exact h₂.elim | skip
    rw [sameFrame_inj h₁.1 h₂.1, sameStack_inj h₁.2 h₂.2]
  | ret v fs' =>
    cases c₁ <;> first | exact h₁.elim | skip
    cases c₂ <;> first | exact h₂.elim | skip
    rw [h₁.1, h₂.1, sameStack_inj h₁.2 h₂.2]
  | trap k =>
    cases c₁ <;> first | exact h₁.elim | skip
    cases c₂ <;> first | exact h₂.elim | skip
    rw [show _ = k from h₁, show _ = k from h₂]

theorem sameConf_named {n : Nat} {c c' : Conf} (h : SameConf n c c') : NamedConf n c ↔ NamedConf n c' := by
  cases c <;> cases c' <;> first
    | exact h.elim
    | skip
  · obtain ⟨⟨_, _, _, _, he⟩, _⟩ := h
    simp only [NamedConf, he]
  · simp only [NamedConf, h.1]
  · exact Iff.rfl

theorem named_init {c₀ c : Conf} {n : Nat} {tr : List Event} (h : NamedConf n c₀) (hr : MReach n M F c₀ tr c) :
    NamedConf n c := by
  cases hr with
  | init => exact h
  | step _ hs => exact hs.2

theorem seen_opt (v : Option Val) : (v.map seen).map seen = v.map seen := by
  cases v with
  | none => rfl
  | some x => simp [seen_seen]

theorem back_step {P : Prog} {σ₀ : Env} {f f₂ : Frame} {g : Nat} {zs : List Val} {v : Option Val}
    (hr : XReach P (Keeps X) σ₀ (.run f.blk f.ix f.env)) (hc : SentAt P f g zs)
    (hpost : (X g).post (zs.map seen) (v.map seen)) (h : Resume P f v f₂) :
    XReach P (Keeps X) σ₀ (.run f₂.blk f₂.ix f₂.env) ∧ f₂.fn = f.fn := by
  obtain ⟨B', I', hB', hI', hm⟩ := h
  have hstep : ∃ xs, evalArgs P.fn f.env I'.args = some xs ∧
      (∀ n t x y, I'.op = .other n → wordOp n t x y = none) ∧
      ((∃ ys, instSem P.M P.fn I' xs = .call g ys ∧ ys = zs) ∨ instSem P.M P.fn I' xs = .any) := by
    rcases hc with ⟨B, I, xs, hB, hI, hx, hs⟩ | ⟨B, I, ws, hB, hI, hop, hx, _⟩
    · rw [hB] at hB'; cases hB'
      rw [hI] at hI'; cases hI'
      exact ⟨xs, hx, (by rw [(instSem_call_inv hs).1]; intro _ _ _ _ e; cases e), .inl ⟨zs, hs, rfl⟩⟩
    · rw [hB] at hB'; cases hB'
      rw [hI] at hI'; cases hI'
      exact ⟨_, hx, (by rw [hop]; intro n t x y e; cases e; rfl), .inr (instSem_other hop)⟩
  obtain ⟨xs, hx, hword, hs⟩ := hstep
  have hex : ∀ s, Exact P (.run f.blk f.ix f.env) s := by
    intro s b i σ B₁ I₁ n x y t r d e hB₁ hI₁ hop₁ _ _ _ hd
    cases e
    rw [hB'] at hB₁; cases hB₁
    rw [hI'] at hI₁; cases hI₁
    rw [hword n t x y hop₁] at hd; cases hd
  cases hr' : I'.res with
  | none =>
    rw [hr'] at hm
    simp only at hm
    subst hm
    rcases hs with ⟨_, hs, rfl⟩ | hs
    · exact ⟨.step hr ⟨.inst hB' hI' hx (.callUnit (o := v) hs hpost hr'), hex _⟩, rfl⟩
    · exact ⟨.step hr ⟨.inst hB' hI' hx (.anyUnit hs hr'), hex _⟩, rfl⟩
  | some r =>
    rw [hr'] at hm
    simp only at hm
    obtain ⟨x, rfl, hb, rfl⟩ := hm
    rcases hs with ⟨_, hs, rfl⟩ | hs
    · refine ⟨.step hr ⟨.inst hB' hI' hx (.callVal hs ?_ hr' hb), hex _⟩, rfl⟩
      show (X g).post (_ : List Val) ((some (seen x)).map seen)
      have := seen_opt (some x)
      simp only [Option.map_some] at this hpost ⊢
      rw [this]; exact hpost
    · exact ⟨.step hr ⟨.inst hB' hI' hx (.anyVal hs hr' hb), hex _⟩, rfl⟩

end Relation

end Calls
