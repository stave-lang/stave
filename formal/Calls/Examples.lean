import Calls.Run

open Checked Model

namespace Calls.Examples

def silent : Foreign := fun _ _ _ => False

def isAnswer : Option Conf → Bool
  | some (.ret none []) => true
  | _ => false

theorem isAnswer_spec {o : Option Conf} (h : isAnswer o = true) : o = some (.ret none []) := by
  match o, h with
  | some (.ret none []), _ => rfl

def isBoundsTrap : Option Conf → Bool
  | some (.trap .bounds) => true
  | _ => false

theorem isBoundsTrap_spec {o : Option Conf} (h : isBoundsTrap o = true) : o = some (.trap .bounds) := by
  match o, h with
  | some (.trap .bounds), _ => rfl

def runsIn (g : Nat) : Option Conf → Bool
  | some (.run f _) => f.fn == g
  | _ => false

theorem runsIn_spec {g : Nat} {o : Option Conf} (h : runsIn g o = true) : ∃ f fs, o = some (.run f fs) ∧ f.fn = g := by
  match o, h with
  | some (.run f fs), h => exact ⟨f, fs, rfl, by simpa [runsIn] using h⟩

theorem deep_run_inside : ∃ f₀, Enter deepModule 2 [.slice 10, .int 3] f₀ ∧ NamedConf 3 (.run f₀ []) ∧
    MReach 3 deepModule silent (.run f₀ []) [] (.ret none []) :=
  finish_sound (k := 12) (isAnswer_spec (by decide))

theorem deep_run_outside : ∃ f₀, Enter deepModule 2 [.slice 3, .int 10] f₀ ∧ NamedConf 3 (.run f₀ []) ∧
    MReach 3 deepModule silent (.run f₀ []) [] (.ret none []) :=
  finish_sound (k := 4) (isAnswer_spec (by decide))

theorem deep_run_reaches_unchecked_leaf : ∃ f₀ f fs, NamedConf 3 (.run f₀ []) ∧
    MReach 3 (apply deepModule deepPlan) silent (.run f₀ []) [] (.run f fs) ∧ f.fn = 3 := by
  obtain ⟨f, fs, h, hf⟩ := runsIn_spec
    (show runsIn 3 (finish 3 (apply deepModule deepPlan) 2 [.slice 10, .int 3] 5) = true by decide)
  obtain ⟨f₀, _, hn, hr⟩ := finish_sound (F := silent) h
  exact ⟨f₀, f, fs, hn, hr, hf⟩

theorem checked_leaf_still_traps : ∃ f₀, NamedConf 3 (.run f₀ []) ∧
    MReach 3 (apply deepModule deepPlan) silent (.run f₀ []) [] (.trap .bounds) := by
  obtain ⟨f₀, _, hn, hr⟩ := finish_sound (F := silent) (isBoundsTrap_spec
    (show isBoundsTrap (finish 3 (apply deepModule deepPlan) 0 [.slice 3, .int 10] 2) = true by decide))
  exact ⟨f₀, hn, hr⟩

def wrongPlan : Plan
  | 0 => { checks := [1] }
  | _ => {}

theorem silent_keeps (M : Module) (X : Nat → Pact) : ForeignKeeps M X silent := fun _ _ _ _ h => h.elim

theorem start_start {n : Nat} {M : Module} {pl : Plan} {g : Nat} {args : List Val} {f f' : Frame}
    (h : start n M g args = some f) (h' : start n (apply M pl) g args = some f') : f' = f := by
  unfold start at h h'
  cases hP : progAt M g with
  | none => rw [hP] at h; cases h
  | some P =>
    obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
    rw [progAt_new hf hb (.inl rfl)] at h'
    rw [hP] at h
    simp only at h h'
    cases hB : bs[0]? with
    | none => rw [hB] at h; cases h
    | some B =>
      rw [hB] at h
      rw [show (newProg M pl fn bs g g).bs[0]? = _ from new_get hB] at h'
      simp only [swapBlock_params] at h h'
      split at h <;> split at h' <;> first | (cases h; cases h'; rfl) | (cases h; done) | (cases h'; done)

theorem wrong_plan_loses_a_trap : ∃ f₀, Enter deepModule 0 [.slice 3, .int 10] f₀ ∧ NamedConf 3 (.run f₀ []) ∧
    MReach 3 deepModule silent (.run f₀ []) [] (.trap .bounds) ∧
    MReach 3 (apply deepModule wrongPlan) silent (.run f₀ []) [] (.ret none []) := by
  have ha : finish 3 deepModule 0 [.slice 3, .int 10] 2 = some (.trap .bounds) := isBoundsTrap_spec (by decide)
  have hb : finish 3 (apply deepModule wrongPlan) 0 [.slice 3, .int 10] 3 = some (.ret none []) := isAnswer_spec (by decide)
  unfold finish at ha hb
  cases hs : start 3 deepModule 0 [.slice 3, .int 10] with
  | none => rw [hs] at ha; cases ha
  | some f₀ =>
    cases hs' : start 3 (apply deepModule wrongPlan) 0 [.slice 3, .int 10] with
    | none => rw [hs'] at hb; cases hb
    | some f₁ =>
      have e := start_start hs hs'
      subst e
      rw [hs] at ha; rw [hs'] at hb
      have ⟨h1, h2⟩ := start_sound hs
      have hn : AllNamed 3 (.run f₁ []) := ⟨h2, fun _ h => by cases h⟩
      exact ⟨f₁, h1, hn.conf, advances_sound .init hn ha, advances_sound .init hn hb⟩

def shortEnv : Env := bindAll [0, 1] [.slice 3, .int 10] (fun _ => none)

def leafProg : Prog :=
  ⟨deepModule, { params := [3, 0], ret := none, valTy := [3, 0, 0], consts := [], body := some leafBody, known := .none }, leafBody⟩

theorem wrong_plan_never_justified (X : Nat → Pact) : ¬ PlanOk deepModule X wrongPlan := by
  intro hp
  have hP : progAt deepModule 0 = some leafProg := rfl
  have h₀ : Init leafProg [.slice 3, .int 10] shortEnv :=
    ⟨_, rfl, (paramsOkB_sound (n := 3) (by decide)).1, frozenAllB_sound (by decide), rfl⟩
  have hq := (hp 0 _ hP).checks _ _ h₀ 1 (by decide)
  have hr : XReach leafProg (Keeps X) shortEnv (.run 0 1 (upd shortEnv 2 (some (.int 3)))) :=
    .step .init ⟨.inst rfl rfl (xs := [.slice 3]) rfl
      (.val (x := .int 3) rfl rfl (bindOkB_sound (n := 3) (by decide)).1), exact_inst (xs := [.slice 3]) rfl rfl (by intro h; cases h)⟩
  have hu := hq 0 1 _ _ [.int 10, .int 3] rfl hr rfl
  cases hu

theorem reading_the_row_in_the_checked_copy_is_refused :
    certPlan deepModule deepCerts { middleCert with calls := middleCert.insideCalls, insideCalls := [] } = .error RJ_SOURCE :=
  planErr_spec (by decide)

theorem a_stronger_edge_than_the_source_is_refused :
    certPlan deepModule deepCerts
      { topCert with w := { topCert.w with e := topCert.w.e.map (fun e => { e with w := W128.neg1 }) } } = .error RJ_EDGE :=
  planErr_spec (by decide)

theorem a_missing_row_is_refused : certPlan deepModule deepCerts { leafCert with inferred := [] } = .error RJ_SOURCE :=
  planErr_spec (by decide)

theorem an_inner_check_is_not_removed_everywhere :
    certPlan deepModule deepCerts { leafCert with w := { leafCert.w with rm := leafCert.inside }, inside := [] } = .error RJ_SOURCE :=
  planErr_spec (by decide)

def spinBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩], .cbr (.val 3) 1 [] 2 []⟩,
  ⟨[], [⟨.checkBounds, [.val 1, .val 2], none, none⟩], .br 3 []⟩,
  ⟨[], [], .ret none⟩,
  ⟨[], [], .br 3 []⟩]

def spinModule : Module := {
  fns := [{ params := [3, 0], ret := none, valTy := [3, 0, 0, 1], consts := [], body := some spinBody, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def spinPlan : Plan
  | 0 => { checks := [2] }
  | _ => {}

def spinCerts : List FnCert := [{
  w := { bare 0 [0, 0, 0, 1] [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_BRANCH, 1, 0, 1⟩] [] with
    rm := [⟨2, 0, 0, 1, 0, 0⟩] } }]

theorem spin_accepted : Accepted spinModule spinCerts spinPlan := by
  intro g
  match g with
  | 0 => exact planEq_spec (by decide)
  | g + 1 => rfl

theorem spin_check_is_gone : ((apply spinModule spinPlan).fns[0]?).bind (fun f => f.body.map
    (fun bs => (blockAt bs 1).insts.map (·.op))) = some [.nop] := by decide

theorem forever_step {n : Nat} {M : Module} {F : Foreign} {c d : Conf} {e : Option Event} (h : MStep n M F c e d)
    (hd : Forever n M F d) : Forever n M F c := by
  obtain ⟨s, h0, hs⟩ := hd
  refine ⟨fun i => match i with | 0 => c | i + 1 => s i, rfl, fun i => ?_⟩
  cases i with
  | zero => exact ⟨e, by show MStep n M F c e (s 0); rw [h0]; exact h⟩
  | succ i => exact hs i

theorem forever_fixed {n : Nat} {M : Module} {F : Foreign} {c : Conf} {e : Option Event} (h : MStep n M F c e c) :
    Forever n M F c := ⟨fun _ => c, rfl, fun _ => ⟨e, h⟩⟩

theorem spin_runs_forever : ∃ f₀, Enter spinModule 0 [.slice 10, .int 3] f₀ ∧ NamedConf 1 (.run f₀ []) ∧
    Forever 1 spinModule silent (.run f₀ []) ∧ Forever 1 (apply spinModule spinPlan) silent (.run f₀ []) := by
  have ⟨h₀, hn⟩ := start_sound (n := 1) (M := spinModule) (g := 0) (args := [.slice 10, .int 3]) rfl
  have a₀ : AllNamed 1 (.run _ []) := ⟨hn, fun _ h => by cases h⟩
  have one : ∀ {c d : Conf}, advance 1 spinModule c = some d → AllNamed 1 c →
      MStep 1 spinModule silent c none d ∧ AllNamed 1 d := fun h ha =>
    have ⟨hm, hd⟩ := advance_sound h ha
    ⟨⟨hm, hd.conf⟩, hd⟩
  have ⟨s₁, a₁⟩ := one rfl a₀
  have ⟨s₂, a₂⟩ := one rfl a₁
  have ⟨s₃, a₃⟩ := one rfl a₂
  have ⟨s₄, a₄⟩ := one rfl a₃
  have ⟨s₅, a₅⟩ := one rfl a₄
  have ⟨s₆, _⟩ := one rfl a₅
  have h : Forever 1 spinModule silent (.run _ []) :=
    forever_step s₁ (forever_step s₂ (forever_step s₃ (forever_step s₄ (forever_step s₅ (forever_fixed s₆)))))
  exact ⟨_, h₀, a₀.conf, h, (accepted_same_forever spin_accepted (closed_of (by decide)) (wellFormed_of (by decide))
    h₀ a₀.conf).mp h⟩

end Calls.Examples
