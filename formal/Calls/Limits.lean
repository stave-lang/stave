import Calls.Found

open Checked Model

namespace Calls.Examples

def maybeBody (o : Op) : List Block := [
  ⟨[0, 1], [⟨.other 999, [], some 2, none⟩], .cbr (.val 2) 1 [] 2 []⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 3, none⟩, ⟨o, [.val 1, .val 3], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def maybeFn (o : Op) : Fn :=
  { params := [3, 0], ret := none, valTy := [3, 0, 1, 0], consts := [], body := some (maybeBody o), known := .none }

def maybeModule : Module := { fns := [maybeFn .checkBounds], types := Checked.Examples.tys, cell := some 9 }

def dropIt : Plan
  | 0 => { checks := [2] }
  | _ => {}

theorem the_check_is_gone : ((apply maybeModule dropIt).fns[0]?).bind (fun f => f.body) = some (maybeBody .nop) := by decide

section
variable {M : Module} {F : Foreign} {o : Op} {P : Prog}

theorem maybe_op (hP : P.bs = maybeBody o) {f : Frame} {B : Block} {I : Inst} (hB : P.bs[f.blk]? = some B)
    (hI : B.insts[f.ix]? = some I) : I.op = .other 999 ∨ I.op = .sliceLen ∨ I.op = o := by
  rw [hP] at hB
  match hb : f.blk, hB with
  | 0, hB =>
    cases hB
    match hi : f.ix, hI with
    | 0, hI => cases hI; exact .inl rfl
    | n + 1, hI => simp at hI
  | 1, hB =>
    cases hB
    match hi : f.ix, hI with
    | 0, hI => cases hI; exact .inr (.inl rfl)
    | 1, hI => cases hI; exact .inr (.inr rfl)
    | n + 2, hI => simp at hI
  | 2, hB => cases hB; simp at hI
  | n + 3, hB => simp [maybeBody] at hB

theorem maybe_no_call (ho : o ≠ .call) (hP : P.bs = maybeBody o) (f : Frame) (g : Nat) (ys : List Val) :
    ¬ CallAt P f g ys := by
  intro ⟨B, I, xs, hB, hI, _, hs⟩
  have hop := (instSem_call_inv hs).1
  rcases maybe_op hP hB hI with h | h | h <;> rw [hop] at h
  · cases h
  · cases h
  · exact ho h.symm

theorem maybe_no_value (ho : o ≠ .other CALL_IND) (hP : P.bs = maybeBody o) (f : Frame) (g : Nat) (ys : List Val) :
    ¬ ValueCallAt P f g ys := by
  intro ⟨B, I, _, hB, hI, hop, _⟩
  rcases maybe_op hP hB hI with h | h | h <;> rw [hop] at h
  · cases h
  · cases h
  · exact ho h.symm

def Tame : Conf → Prop
  | .run f fs => fs = [] ∧ f.fn = 0
  | .ret v fs => fs = [] ∧ v = none
  | .trap _ => True

theorem maybe_ret (hP : P.bs = maybeBody o) {b i : Nat} {σ : Env} {v : Option Val} (h : Step P noCall (.run b i σ) (.ret v)) :
    v = none := by
  cases h with
  | inst _ _ _ hi => cases hi
  | br _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
  | cbrT _ _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
  | cbrF _ _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
  | sw _ _ _ hj => obtain ⟨_, _, _, _, _, e⟩ := hj; cases e
  | @ret _ _ B o' _ hB ht hv =>
    rw [hP] at hB
    have : B.term = .ret none ∨ ∃ c t ta f fa, B.term = .cbr c t ta f fa := by
      match b, hB with
      | 0, hB => cases hB; exact .inr ⟨_, _, _, _, _, rfl⟩
      | 1, hB => cases hB; exact .inl rfl
      | 2, hB => cases hB; exact .inl rfl
      | n + 3, hB => simp [maybeBody] at hB
    rcases this with e | ⟨_, _, _, _, _, e⟩
    · rw [e] at ht; cases ht; cases hv; rfl
    · rw [e] at ht; cases ht

theorem tame_runs (ho : o ≠ .call) (h0 : progAt M 0 = some P) (hP : P.bs = maybeBody o) {n : Nat} {f₀ : Frame}
    (hf : f₀.fn = 0) {tr : List Event} {c : Conf} (h : MReach n M F (.run f₀ []) tr c) : tr = [] ∧ Tame c := by
  induction h with
  | init => exact ⟨rfl, rfl, hf⟩
  | step _ hs ih =>
    obtain ⟨rfl, hT⟩ := ih
    obtain ⟨hm, _⟩ := hs
    cases hm with
    | @inner P' f below s hP' hn hx =>
      obtain ⟨rfl, hfn⟩ := hT
      rw [hfn, h0] at hP'; cases hP'
      refine ⟨rfl, ?_⟩
      cases s with
      | run b i σ => exact ⟨rfl, hfn⟩
      | trap k => trivial
      | ret v => exact ⟨rfl, maybe_ret hP hx.1⟩
    | enter hP' hc _ => obtain ⟨_, hfn⟩ := hT; rw [hfn, h0] at hP'; cases hP'; exact absurd hc (maybe_no_call ho hP _ _ _)
    | foreign hP' hc _ _ _ => obtain ⟨_, hfn⟩ := hT; rw [hfn, h0] at hP'; cases hP'; exact absurd hc (maybe_no_call ho hP _ _ _)
    | foreignTrap hP' hc _ _ => obtain ⟨_, hfn⟩ := hT; rw [hfn, h0] at hP'; cases hP'; exact absurd hc (maybe_no_call ho hP _ _ _)
    | back => obtain ⟨h, _⟩ := hT; cases h

theorem maybe_choose (hPM : P.M.types = Checked.Examples.tys) (hPf : P.fn.valTy = [3, 0, 1, 0]) (hP : P.bs = maybeBody o)
    (h0 : progAt M 0 = some P) (ho : o ≠ .call) {σ : Env} (hn : NamedConf 1 (.run ⟨0, 0, 0, σ⟩ [])) (b : Bool) :
    MStep 1 M F (.run ⟨0, 0, 0, σ⟩ []) none (.run ⟨0, 0, 1, upd σ 2 (some (.bool b))⟩ []) := by
  have hB : P.bs[0]? = some ⟨[0, 1], [⟨.other 999, [], some 2, none⟩], .cbr (.val 2) 1 [] 2 []⟩ := by rw [hP]; rfl
  have hbind : BindOk P 2 (.bool b) := by
    refine ⟨1, by rw [hPf]; rfl, ?_⟩
    unfold ValOk; rw [hPM]; exact ⟨b, rfl⟩
  refine ⟨.inner (s := .run 0 1 (upd σ 2 (some (.bool b)))) h0 (maybe_no_call ho hP _)
    ⟨.inst hB rfl rfl (.anyVal rfl rfl hbind), ?_⟩, envNamed_upd (hn : EnvNamed 1 σ) (by intro g e; cases e)⟩
  intro b' i' σ' B' I n x y t r d e hB' hI' hop hx' _ _ _
  cases e
  rw [hB] at hB'; cases hB'; cases hI'; cases hx'

theorem maybe_branch (hP : P.bs = maybeBody o) (h0 : progAt M 0 = some P) (ho : o ≠ .call) {σ : Env}
    (hn : NamedConf 1 (.run ⟨0, 0, 1, σ⟩ [])) {b : Bool} (hσ : σ 2 = some (.bool b)) :
    MStep 1 M F (.run ⟨0, 0, 1, σ⟩ []) none (.run ⟨0, if b then 1 else 2, 0, σ⟩ []) := by
  have hB : P.bs[0]? = some ⟨[0, 1], [⟨.other 999, [], some 2, none⟩], .cbr (.val 2) 1 [] 2 []⟩ := by rw [hP]; rfl
  have hB1 : P.bs[1]? = some ⟨[], [⟨.sliceLen, [.val 0], some 3, none⟩, ⟨o, [.val 1, .val 3], none, none⟩], .ret none⟩ := by
    rw [hP]; rfl
  have hB2 : P.bs[2]? = some ⟨[], [], .ret none⟩ := by rw [hP]; rfl
  refine ⟨.inner (s := .run (if b then 1 else 2) 0 σ) h0 (maybe_no_call ho hP _) ⟨?_, exact_term hB rfl⟩, hn⟩
  cases b with
  | true => exact .cbrT hB rfl (by simp [condVal, hσ]) ⟨_, [], hB1, rfl, Checked.Examples.paramsOk_nil, rfl⟩
  | false => exact .cbrF hB rfl (by simp [condVal, hσ]) ⟨_, [], hB2, rfl, Checked.Examples.paramsOk_nil, rfl⟩

theorem maybe_outcomes (hPM : P.M.types = Checked.Examples.tys) (hPf : P.fn.valTy = [3, 0, 1, 0]) (hP : P.bs = maybeBody o)
    (h0 : progAt M 0 = some P) (ho : o ≠ .call) {f₀ : Frame} (hf : f₀.fn = 0) (hb : f₀.blk = 0) (hi : f₀.ix = 0)
    (hn : NamedConf 1 (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach 1 M F (.run f₀ []) tr (.ret v []) ↔ tr = [] ∧ v = none) ∧
    (∀ k, MReach 1 M F (.run f₀ []) tr (.trap k) ↔ tr = []) := by
  obtain ⟨g, b, i, σ⟩ := f₀
  cases hf; cases hb; cases hi
  refine ⟨fun v => ⟨fun h => ?_, fun ⟨e1, e2⟩ => ?_⟩, fun k => ⟨fun h => ?_, fun e => ?_⟩⟩
  · have ⟨h1, h2⟩ := tame_runs ho h0 hP rfl h; exact ⟨h1, h2.2⟩
  · subst e1 e2
    have s1 := maybe_choose (F := F) hPM hPf hP h0 ho hn false
    have s2 := maybe_branch (F := F) hP h0 ho s1.2 (b := false) (by simp)
    have hB2 : P.bs[2]? = some ⟨[], [], .ret none⟩ := by rw [hP]; rfl
    exact .step (.step (.step .init s1) s2) ⟨.inner (s := .ret none) h0 (maybe_no_call ho hP _)
      ⟨.ret hB2 rfl rfl, exact_term hB2 rfl⟩, by intro x e; cases e⟩
  · exact (tame_runs ho h0 hP rfl h).1
  · subst e
    have hB : P.bs[0]? = some ⟨[0, 1], [⟨.other 999, [], some 2, none⟩], .cbr (.val 2) 1 [] 2 []⟩ := by rw [hP]; rfl
    refine .step (tr := []) (e := none) .init ⟨.inner (s := .trap k) h0 (maybe_no_call ho hP _)
      ⟨.inst hB rfl rfl (.anyTrap rfl), ?_⟩, trivial⟩
    intro b' i' σ' B' I n x y t r d e hB' hI' hop hx' _ _ _
    cases e
    rw [hB] at hB'; cases hB'; cases hI'; cases hx'

end

theorem equal_results_can_hide_a_lost_check (F : Foreign) {ys : List Val} {f₀ : Frame} (h₀ : Enter maybeModule 0 ys f₀)
    (hn : NamedConf 1 (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach 1 maybeModule F (.run f₀ []) tr (.ret v []) ↔
      MReach 1 (apply maybeModule dropIt) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach 1 maybeModule F (.run f₀ []) tr (.trap k) ↔
      MReach 1 (apply maybeModule dropIt) F (.run f₀ []) tr (.trap k)) := by
  obtain ⟨P, _, _, _, _, h1, h2, h3⟩ := h₀
  have ⟨a, b⟩ := maybe_outcomes (M := maybeModule) (F := F) (o := .checkBounds)
    (P := ⟨maybeModule, maybeFn .checkBounds, maybeBody .checkBounds⟩) rfl rfl rfl rfl (by decide) h1 h2 h3 hn tr
  have ⟨c, d⟩ := maybe_outcomes (M := apply maybeModule dropIt) (F := F) (o := .nop)
    (P := ⟨apply maybeModule dropIt, maybeFn .nop, maybeBody .nop⟩) rfl rfl rfl rfl (by decide) h1 h2 h3 hn tr
  exact ⟨fun v => (a v).trans (c v).symm, fun k => (b k).trans (d k).symm⟩

def failing : Env := upd (upd shortEnv 2 (some (.bool true))) 3 (some (.int 3))

theorem maybe_plain {c d : Conf} {e : Option Event} (h : MStep 1 maybeModule silent c e d) :
    (∃ f, c = .run f [] ∧ f.fn = 0) → GStep 1 maybeModule silent c e d := by
  rintro ⟨f, rfl, hf⟩
  refine ⟨.plain ?_ h.1, h.2⟩
  intro f' fs P g ys e hP
  cases e
  rw [hf] at hP
  cases hP
  exact maybe_no_value (o := .checkBounds) (by decide) rfl _ g ys

theorem maybe_reaches_the_check : ∃ f₀, Enter maybeModule 0 [.slice 3, .int 10] f₀ ∧ NamedConf 1 (.run f₀ []) ∧
    Runs (GStep 1 maybeModule silent) (.run f₀ []) [] (.run ⟨0, 1, 1, failing⟩ []) := by
  have ⟨h₀, hn⟩ := start_sound (n := 1) (M := maybeModule) (g := 0) (args := [.slice 3, .int 10]) (f := ⟨0, 0, 0, shortEnv⟩) rfl
  have s1 := maybe_choose (M := maybeModule) (F := silent) (o := .checkBounds)
    (P := ⟨maybeModule, maybeFn .checkBounds, maybeBody .checkBounds⟩) rfl rfl rfl rfl (by decide) (σ := shortEnv) hn true
  have s2 := maybe_branch (M := maybeModule) (F := silent) (o := .checkBounds)
    (P := ⟨maybeModule, maybeFn .checkBounds, maybeBody .checkBounds⟩) rfl rfl (by decide) s1.2 (b := true) (by simp)
  have ⟨m3, a3⟩ := advance_sound (F := silent) (n := 1) (M := maybeModule)
    (c := .run ⟨0, 1, 0, upd shortEnv 2 (some (.bool true))⟩ []) (c' := .run ⟨0, 1, 1, failing⟩ []) rfl
    ⟨s2.2, fun _ h => by cases h⟩
  exact ⟨_, h₀, hn, .step (tr := []) (e := none) (.step (tr := []) (e := none) (.step (tr := []) (e := none) .init
    (maybe_plain s1 ⟨_, rfl, rfl⟩)) (maybe_plain s2 ⟨_, rfl, rfl⟩)) (maybe_plain ⟨m3, a3.conf⟩ ⟨_, rfl, rfl⟩)⟩

theorem the_check_fails : FailsAt maybeModule (.run ⟨0, 1, 1, failing⟩ []) .bounds :=
  ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lockstep_sees_the_lost_check : ∃ f₀, Enter maybeModule 0 [.slice 3, .int 10] f₀ ∧ NamedConf 1 (.run f₀ []) ∧
    ¬ Lockstep 1 (GStep 1 maybeModule silent) (GStep 1 (apply maybeModule dropIt) silent) (.run f₀ []) (.run f₀ []) := by
  obtain ⟨f₀, h₀, hn, hr⟩ := maybe_reaches_the_check
  refine ⟨f₀, h₀, hn, fun hl => ?_⟩
  obtain ⟨c', hr', hs, hstop⟩ := no_failing_check_is_lost hl hr the_check_fails
  have ha := hstop.2
  clear hr' hstop
  cases c' <;> first | exact hs.elim | skip
  rename_i f' fs'
  obtain ⟨⟨_, hf, hb, hi, he⟩, hfs⟩ := hs
  cases fs' with
  | cons => exact hfs.elim
  | nil =>
    obtain ⟨g', b', i', σ'⟩ := f'
    simp only at hf hb hi he
    subst hb hi he
    have ⟨P, hP, hbs⟩ : ∃ P, progAt (apply maybeModule dropIt) g' = some P ∧ P.bs = maybeBody .nop := by
      rcases hf with rfl | rfl <;> exact ⟨_, rfl, rfl⟩
    have hB : P.bs[1]? = some ⟨[], [⟨.sliceLen, [.val 0], some 3, none⟩, ⟨.nop, [.val 1, .val 3], none, none⟩], .ret none⟩ := by
      rw [hbs]; rfl
    have hx : evalArgs P.fn failing [.val 1, .val 3] = some [.int 10, .int 3] := rfl
    have := ha none (.run ⟨g', 1, 2, failing⟩ []) ⟨.plain (by
        intro f fs P' g ys e hP'
        cases e
        rw [hP] at hP'; cases hP'
        exact maybe_no_value (o := .nop) (by decide) hbs _ g ys)
      (.inner (s := .run 1 2 failing) hP (maybe_no_call (o := .nop) (by decide) hbs _)
        ⟨.inst hB rfl hx (.unit rfl rfl), exact_inst (xs := [.int 10, .int 3]) hB rfl (by intro e; cases e)⟩),
      envNamed_upd (envNamed_upd (start_sound (n := 1) (M := maybeModule) (g := 0) (args := [.slice 3, .int 10])
        (f := ⟨0, 0, 0, shortEnv⟩) rfl).2 (by intro g e; cases e)) (by intro g e; cases e)⟩
    cases this

end Calls.Examples
