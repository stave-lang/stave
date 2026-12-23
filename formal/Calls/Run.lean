import Calls.Fine

open Checked Model

namespace Calls

def valOkB (M : Module) (t : Nat) (x : Val) : Bool :=
  match M.types[t]? with
  | none => false
  | some r =>
    if r.tag = TK_INT then (match x with | .int z => decide (inR (decide (r.a = 1), W128.intWidth r.b) z) | _ => false)
    else if r.tag = TK_BOOL then (match x with | .bool _ => true | _ => false)
    else if r.tag = TK_SLICE ∨ r.tag = TK_STR ∨ (r.tag = TK_REF ∧ sliceLike M r.b) then
      (match x with | .slice _ => true | _ => false)
    else true

theorem valOkB_sound {M : Module} {t : Nat} {x : Val} (h : valOkB M t x = true) : ValOk M t x := by
  unfold valOkB at h
  unfold ValOk
  split at h
  · cases h
  · rename_i r hr
    rw [hr]
    simp only
    split at h
    · rename_i h1; rw [iteT h1]
      split at h
      · exact ⟨_, rfl, of_decide_eq_true h⟩
      · cases h
    · rename_i h1; rw [iteF h1]
      split at h
      · rename_i h2; rw [iteT h2]
        split at h
        · exact ⟨_, rfl⟩
        · cases h
      · rename_i h2; rw [iteF h2]
        split at h
        · rename_i h3; rw [iteT h3]
          split at h
          · exact ⟨_, rfl⟩
          · cases h
        · rename_i h3; rw [iteF h3]; trivial

def namedB (n : Nat) : Val → Bool
  | .fn g => decide (g < n)
  | _ => true

theorem namedB_sound {n : Nat} {x : Val} (h : namedB n x = true) : Named n x := by
  intro g e; subst e; simpa [namedB] using h

def namedOptB (n : Nat) : Option Val → Bool
  | some x => namedB n x
  | none => true

def bindOkB (n : Nat) (P : Prog) (v : Nat) (x : Val) : Bool :=
  namedB n x && (match P.fn.valTy[v]? with | some t => valOkB P.M t x | none => false)

theorem bindOkB_sound {n : Nat} {P : Prog} {v : Nat} {x : Val} (h : bindOkB n P v x = true) :
    BindOk P v x ∧ Named n x := by
  unfold bindOkB at h
  rw [Bool.and_eq_true] at h
  refine ⟨?_, namedB_sound h.1⟩
  have h2 := h.2
  split at h2
  · rename_i t ht; exact ⟨t, ht, valOkB_sound h2⟩
  · cases h2

def paramsOkB (n : Nat) (P : Prog) : List Nat → List Val → Bool
  | [], [] => true
  | p :: ps, x :: xs => bindOkB n P p x && paramsOkB n P ps xs
  | _, _ => false

theorem paramsOkB_sound {n : Nat} {P : Prog} : ∀ {ps : List Nat} {xs : List Val}, paramsOkB n P ps xs = true →
    ParamsOk P ps xs ∧ ∀ x ∈ xs, Named n x
  | [], [], _ => ⟨Examples.paramsOk_nil, by simp⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | p :: ps, x :: xs, h => by
    unfold paramsOkB at h
    rw [Bool.and_eq_true] at h
    have ⟨h1, h2⟩ := bindOkB_sound h.1
    have ⟨h3, h4⟩ := paramsOkB_sound h.2
    exact ⟨Examples.paramsOk_cons h1 h3, fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h2
      · exact h4 y hy⟩

def frozenB (P : Prog) (p : Nat) (x : Val) : Bool :=
  match P.fn.valTy[p]? with
  | some t => !decide (FrozenRef P.M t) || (match x with | .sref _ => true | _ => false)
  | none => true

theorem frozenB_sound {P : Prog} {p : Nat} {x : Val} (h : frozenB P p x = true) : Frozen P p x := by
  intro t ht hf
  unfold frozenB at h
  rw [ht] at h
  simp only [hf, decide_true, Bool.not_true, Bool.false_or] at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

def frozenAllB (P : Prog) : List Nat → List Val → Bool
  | p :: ps, x :: xs => frozenB P p x && frozenAllB P ps xs
  | _, _ => true

theorem frozenAllB_sound {P : Prog} : ∀ {ps : List Nat} {xs : List Val}, frozenAllB P ps xs = true →
    ∀ (i p : Nat) (x : Val), ps[i]? = some p → xs[i]? = some x → Frozen P p x
  | [], _, _ => by intro i p x h; simp at h
  | _ :: _, [], _ => by intro i p x _ h; simp at h
  | p :: ps, x :: xs, h => by
    unfold frozenAllB at h
    rw [Bool.and_eq_true] at h
    intro i q y hq hy
    cases i with
    | zero => simp at hq hy; subst hq hy; exact frozenB_sound h.1
    | succ i =>
      rw [List.getElem?_cons_succ] at hq hy
      exact frozenAllB_sound h.2 i q y hq hy

def start (n : Nat) (M : Module) (g : Nat) (args : List Val) : Option Frame :=
  match progAt M g with
  | none => none
  | some P =>
    match P.bs[0]? with
    | none => none
    | some B =>
      if paramsOkB n P B.params args && frozenAllB P B.params args then
        some ⟨g, 0, 0, bindAll B.params args (fun _ => none)⟩
      else none

def EnvNamed (n : Nat) (σ : Env) : Prop := ∀ v x, σ v = some x → Named n x

theorem envNamed_upd {n : Nat} {σ : Env} {r : Nat} {x : Val} (h : EnvNamed n σ) (hx : Named n x) :
    EnvNamed n (upd σ r (some x)) := by
  intro v y hv
  by_cases e : v = r
  · subst e; simp at hv; subst hv; exact hx
  · rw [upd_other _ _ e] at hv; exact h v y hv

theorem envNamed_bindAll {n : Nat} {ps : List Nat} {xs : List Val} {σ : Env} (h : EnvNamed n σ)
    (hx : ∀ x ∈ xs, Named n x) : EnvNamed n (bindAll ps xs σ) := by
  intro v x hv
  rcases bindAll_some hv with h1 | ⟨i, _, h2⟩
  · exact h v x h1
  · exact hx x (List.mem_of_getElem? h2)

theorem start_sound {n : Nat} {M : Module} {g : Nat} {args : List Val} {f : Frame} (h : start n M g args = some f) :
    Enter M g args f ∧ EnvNamed n f.env := by
  unfold start at h
  cases hP : progAt M g with
  | none => rw [hP] at h; cases h
  | some P =>
    rw [hP] at h
    simp only at h
    cases hB : P.bs[0]? with
    | none => rw [hB] at h; cases h
    | some B =>
      rw [hB] at h
      simp only at h
      split at h
      · rename_i hc
        cases h
        rw [Bool.and_eq_true] at hc
        have ⟨h1, h2⟩ := paramsOkB_sound hc.1
        exact ⟨⟨P, args, hP, rfl, ⟨B, hB, h1, frozenAllB_sound hc.2, rfl⟩, rfl, rfl, rfl⟩,
          envNamed_bindAll (fun _ _ h => by cases h) h2⟩
      · cases h

def goto (n : Nat) (P : Prog) (f : Frame) (below : List Frame) (t : Nat) (as : List Opnd) : Option Conf :=
  match P.bs[t]? with
  | none => none
  | some B =>
    match jumpArgs P.M P.fn f.env B.params as with
    | none => none
    | some xs => if paramsOkB n P B.params xs then some (.run ⟨f.fn, t, 0, bindAll B.params xs f.env⟩ below) else none

def advance (n : Nat) (M : Module) : Conf → Option Conf
  | .trap _ => none
  | .ret _ [] => none
  | .ret v (f :: below) =>
    match progAt M f.fn with
    | none => none
    | some P =>
      match (P.bs[f.blk]?).bind (fun B => B.insts[f.ix]?) with
      | none => none
      | some I =>
        match I.res, v with
        | none, _ => some (.run { f with ix := f.ix + 1 } below)
        | some r, some x =>
          if bindOkB n P r (seen x) then some (.run { f with ix := f.ix + 1, env := upd f.env r (some (seen x)) } below)
          else none
        | some _, none => none
  | .run f below =>
    match progAt M f.fn with
    | none => none
    | some P =>
      match P.bs[f.blk]? with
      | none => none
      | some B =>
        match B.insts[f.ix]? with
        | some I =>
          match evalArgs P.fn f.env I.args with
          | none => none
          | some xs =>
            match instSem P.M P.fn I xs, I.res with
            | .val x, some r => if bindOkB n P r x then some (.run { f with ix := f.ix + 1, env := upd f.env r (some x) } below) else none
            | .unit, none => some (.run { f with ix := f.ix + 1 } below)
            | .trap k, _ => some (.trap k)
            | .call g ys, _ => (start n M g ys).map (fun f' => .run f' (f :: below))
            | _, _ => none
        | none =>
          if f.ix = B.insts.length then
            match B.term with
            | .br t as => goto n P f below t as
            | .cbr c t ta e ea =>
              match condVal P.fn f.env c with
              | some true => goto n P f below t ta
              | some false => goto n P f below e ea
              | none => none
            | .ret o =>
              match evalRet P.fn f.env o with
              | some v => if namedOptB n v then some (.ret v below) else none
              | none => none
            | _ => none
          else none

def AllNamed (n : Nat) : Conf → Prop
  | .run f fs => EnvNamed n f.env ∧ ∀ f ∈ fs, EnvNamed n f.env
  | .ret v fs => (∀ x, v = some x → Named n x) ∧ ∀ f ∈ fs, EnvNamed n f.env
  | .trap _ => True

theorem AllNamed.conf {n : Nat} {c : Conf} (h : AllNamed n c) : NamedConf n c := by
  cases c with
  | run f fs => exact h.1
  | ret v fs => exact h.1
  | trap k => trivial

theorem goto_sound {n : Nat} {P : Prog} {f : Frame} {below : List Frame} {t : Nat} {as : List Opnd} {c : Conf}
    (h : goto n P f below t as = some c) (hn : EnvNamed n f.env) :
    ∃ s, Jump P f.env t as s ∧ c = put f.fn below s ∧ ∃ f', c = .run f' below ∧ EnvNamed n f'.env := by
  unfold goto at h
  cases hB : P.bs[t]? with
  | none => rw [hB] at h; cases h
  | some B =>
    rw [hB] at h
    simp only at h
    cases hx : jumpArgs P.M P.fn f.env B.params as with
    | none => rw [hx] at h; cases h
    | some xs =>
      rw [hx] at h
      simp only at h
      split at h
      · rename_i hp
        cases h
        have ⟨h1, h2⟩ := paramsOkB_sound hp
        exact ⟨_, ⟨B, xs, hB, hx, h1, rfl⟩, rfl, _, rfl, envNamed_bindAll hn h2⟩
      · cases h

theorem exact_term {P : Prog} {b i : Nat} {σ : Env} {B : Block} {s : St} (hB : P.bs[b]? = some B)
    (hI : B.insts[i]? = none) : Exact P (.run b i σ) s := by
  intro b' i' σ' B' I n x y t r d e hB' hI' _ _ _ _ _
  cases e
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'

theorem exact_inst {P : Prog} {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val} {s : St}
    (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I) (hs : instSem P.M P.fn I xs ≠ .any) : Exact P (.run b i σ) s := by
  intro b' i' σ' B' I' n x y t r d e hB' hI' hop _ _ _ _
  cases e
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  exact absurd (instSem_other hop) hs

theorem noCall_term {P : Prog} {f : Frame} {B : Block} (hB : P.bs[f.blk]? = some B) (hI : B.insts[f.ix]? = none) :
    ∀ g ys, ¬ CallAt P f g ys := by
  intro g ys ⟨B', I, xs, hB', hI', _⟩
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'

theorem noCall_inst {P : Prog} {f : Frame} {B : Block} {I : Inst} {xs : List Val} (hB : P.bs[f.blk]? = some B)
    (hI : B.insts[f.ix]? = some I) (hx : evalArgs P.fn f.env I.args = some xs)
    (hs : ∀ g ys, instSem P.M P.fn I xs ≠ .call g ys) : ∀ g ys, ¬ CallAt P f g ys := by
  intro g ys ⟨B', I', xs', hB', hI', hx', hs'⟩
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  rw [hx] at hx'; cases hx'
  exact hs g ys hs'

theorem advance_sound {n : Nat} {M : Module} {F : Foreign} {c c' : Conf} (h : advance n M c = some c')
    (hn : AllNamed n c) : Move M F c none c' ∧ AllNamed n c' := by
  cases c with
  | trap k => cases h
  | ret v fs =>
    cases fs with
    | nil => cases h
    | cons f below =>
      unfold advance at h
      simp only at h
      cases hP : progAt M f.fn with
      | none => rw [hP] at h; cases h
      | some P =>
        rw [hP] at h
        simp only at h
        cases hB : P.bs[f.blk]? with
        | none => rw [hB] at h; cases h
        | some B =>
          rw [hB] at h
          simp only [Option.bind_some] at h
          cases hI : B.insts[f.ix]? with
          | none => rw [hI] at h; cases h
          | some I =>
            rw [hI] at h
            simp only at h
            cases hr : I.res with
            | none =>
              rw [hr] at h; cases h
              exact ⟨.back hP ⟨B, I, hB, hI, by rw [hr]⟩, hn.2 f (List.mem_cons_self ..),
                fun g hg => hn.2 g (List.mem_cons_of_mem _ hg)⟩
            | some r =>
              rw [hr] at h
              cases v with
              | none => cases h
              | some x =>
                simp only at h
                split at h
                · rename_i hb
                  cases h
                  have ⟨h1, h2⟩ := bindOkB_sound hb
                  exact ⟨.back hP ⟨B, I, hB, hI, by rw [hr]; exact ⟨x, rfl, h1, rfl⟩⟩,
                    envNamed_upd (hn.2 f (List.mem_cons_self ..)) h2, fun g hg => hn.2 g (List.mem_cons_of_mem _ hg)⟩
                · cases h
  | run f below =>
    unfold advance at h
    simp only at h
    cases hP : progAt M f.fn with
    | none => rw [hP] at h; cases h
    | some P =>
      rw [hP] at h
      simp only at h
      cases hB : P.bs[f.blk]? with
      | none => rw [hB] at h; cases h
      | some B =>
        rw [hB] at h
        simp only at h
        cases hI : B.insts[f.ix]? with
        | some I =>
          rw [hI] at h
          simp only at h
          cases hx : evalArgs P.fn f.env I.args with
          | none => rw [hx] at h; cases h
          | some xs =>
            rw [hx] at h
            simp only at h
            split at h
            · rename_i x r hs hr
              split at h
              · rename_i hb
                cases h
                have ⟨h1, h2⟩ := bindOkB_sound hb
                exact ⟨.inner (s := .run f.blk (f.ix + 1) (upd f.env r (some x))) hP
                  (noCall_inst hB hI hx (by rw [hs]; intro _ _ e; cases e))
                  ⟨.inst hB hI hx (.val hs hr h1), exact_inst hB hI (by rw [hs]; intro e; cases e)⟩,
                  envNamed_upd hn.1 h2, hn.2⟩
              · cases h
            · rename_i hs hr
              cases h
              exact ⟨.inner (s := .run f.blk (f.ix + 1) f.env) hP (noCall_inst hB hI hx (by rw [hs]; intro _ _ e; cases e))
                ⟨.inst hB hI hx (.unit hs hr), exact_inst hB hI (by rw [hs]; intro e; cases e)⟩, hn.1, hn.2⟩
            · rename_i _ k hs
              cases h
              exact ⟨.inner (s := .trap k) hP (noCall_inst hB hI hx (by rw [hs]; intro _ _ e; cases e))
                ⟨.inst hB hI hx (.trap hs), exact_inst hB hI (by rw [hs]; intro e; cases e)⟩, trivial⟩
            · rename_i _ g ys hs
              cases hst : start n M g ys with
              | none => rw [hst] at h; cases h
              | some f' =>
                rw [hst] at h; cases h
                have ⟨h1, h2⟩ := start_sound hst
                refine ⟨.enter hP ⟨B, I, xs, hB, hI, hx, hs⟩ h1, h2, ?_⟩
                intro g' hg'
                rcases List.mem_cons.mp hg' with rfl | hg'
                · exact hn.1
                · exact hn.2 g' hg'
            · cases h
        | none =>
          rw [hI] at h
          simp only at h
          split at h
          · rename_i hl
            have hnc := noCall_term hB hI
            have hex : ∀ s, Exact P (.run f.blk f.ix f.env) s := fun s => exact_term hB hI
            have move : ∀ s, Step P noCall (.run f.blk B.insts.length f.env) s → Move M F (.run f below) none (put f.fn below s) :=
              fun s hs => .inner hP hnc ⟨by rw [hl]; exact hs, hex s⟩
            have jump : ∀ t as, goto n P f below t as = some c' →
                (∀ s, Jump P f.env t as s → Step P noCall (.run f.blk B.insts.length f.env) s) →
                Move M F (.run f below) none c' ∧ AllNamed n c' := by
              intro t as hg hs
              obtain ⟨s, hj, rfl, f', e, hf'⟩ := goto_sound hg hn.1
              refine ⟨move s (hs s hj), ?_⟩
              rw [e]; exact ⟨hf', hn.2⟩
            split at h
            · rename_i t as ht
              exact jump _ _ h (fun s hj => .br hB ht hj)
            · rename_i c t ta e ea ht
              split at h
              · rename_i hc; exact jump _ _ h (fun s hj => .cbrT hB ht hc hj)
              · rename_i hc; exact jump _ _ h (fun s hj => .cbrF hB ht hc hj)
              · cases h
            · rename_i o ht
              split at h
              · rename_i v hv
                split at h
                · rename_i hb
                  cases h
                  refine ⟨move (.ret v) (.ret hB ht hv), ?_, hn.2⟩
                  intro x e; subst e; exact namedB_sound hb
                · cases h
              · cases h
            · cases h
          · cases h

def advances (n : Nat) (M : Module) : Nat → Conf → Option Conf
  | 0, c => some c
  | k + 1, c => (advance n M c).bind (advances n M k)

theorem advances_sound {n : Nat} {M : Module} {F : Foreign} {c₀ : Conf} : ∀ {k : Nat} {c c' : Conf},
    MReach n M F c₀ [] c → AllNamed n c → advances n M k c = some c' → MReach n M F c₀ [] c'
  | 0, c, c', hr, _, h => by cases h; exact hr
  | k + 1, c, c', hr, hn, h => by
    unfold advances at h
    cases ha : advance n M c with
    | none => rw [ha] at h; cases h
    | some d =>
      rw [ha] at h
      have ⟨hm, hd⟩ := advance_sound (F := F) ha hn
      exact advances_sound (.step hr ⟨hm, hd.conf⟩) hd h

def finish (n : Nat) (M : Module) (g : Nat) (args : List Val) (k : Nat) : Option Conf :=
  (start n M g args).bind (fun f => advances n M k (.run f []))

theorem finish_sound {n : Nat} {M : Module} {F : Foreign} {g : Nat} {args : List Val} {k : Nat} {c : Conf}
    (h : finish n M g args k = some c) :
    ∃ f₀, Enter M g args f₀ ∧ NamedConf n (.run f₀ []) ∧ MReach n M F (.run f₀ []) [] c := by
  unfold finish at h
  cases hs : start n M g args with
  | none => rw [hs] at h; cases h
  | some f₀ =>
    rw [hs] at h
    have ⟨h1, h2⟩ := start_sound hs
    have hn : AllNamed n (.run f₀ []) := ⟨h2, fun _ h => by cases h⟩
    exact ⟨f₀, h1, hn.conf, advances_sound .init hn h⟩

end Calls
