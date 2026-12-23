import Calls.EnsuresPlan
import Calls.Examples

open Checked Model

namespace Calls.Examples

def lastBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩], .cbr (.val 3) 1 [] 4 []⟩,
  ⟨[], [⟨.add, [.val 1, .const 0], some 7, none⟩, ⟨.lt, [.val 7, .val 2], some 5, none⟩], .cbr (.val 5) 2 [] 3 []⟩,
  ⟨[], [⟨.add, [.val 1, .const 0], some 4, none⟩, ⟨.call, [.func 0, .val 0, .val 4], some 6, none⟩], .ret (some (.val 6))⟩,
  ⟨[], [], .ret (some (.val 1))⟩,
  ⟨[], [⟨.call, [.func 2], none, none⟩], .unreachable⟩]

def topOfLast : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.call, [.func 0, .val 0, .val 1], some 3, none⟩,
    ⟨.checkBounds, [.val 1, .val 2], none, none⟩, ⟨.call, [.func 1, .val 0, .val 1], some 4, none⟩,
    ⟨.checkBounds, [.val 4, .val 2], none, none⟩, ⟨.checkBounds, [.val 3, .val 2], none, none⟩], .ret (some (.val 4))⟩]

def lastModule : Module := {
  fns := [
    { params := [3, 0], ret := some 0, valTy := [3, 0, 0, 1, 0, 1, 0, 0], consts := [.int W128.one], body := some lastBody,
      known := .none },
    { params := [3, 0], ret := some 0, valTy := [], consts := [], body := none, known := .none },
    { params := [], ret := none, valTy := [], consts := [], body := none, known := .requiresFailed },
    { params := [3, 0], ret := some 0, valTy := [3, 0, 0, 0, 0], consts := [], body := some topOfLast, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def lastPlan : Plan
  | 0 => { calls := [5], entryChecks := [6], entryJumps := [0] }
  | 3 => { checks := [2, 4, 5] }
  | _ => {}

def writtenRow : SumRow := { indexRow with entry := 0 }

def lessEdge (v t : Nat) : WEdge := ⟨ND_VAL, v, 0, ND_VAL, 2, 0, W128.neg1, SRC_BRANCH, t, 0, 1⟩

def countEdge : WEdge := ⟨ND_VAL, 2, 0, ND_LEN, 0, 0, W128.zero, SRC_SLICE_LEN, 0, 0, 1⟩

def argEdge : WEdge := ⟨ND_VAL, 1, 0, ND_LEN, 0, 0, W128.neg1, SRC_ARG, 1, 0, 1⟩

def lastCert : FnCert := {
  w := { bare 0 [0, 0, 1, 1, 0]
      [requiresEdge, lengthEdge 2 0, ⟨ND_VAL, 6, 0, ND_LEN, 0, 0, W128.neg1, SRC_ENSURES, 5, 0, 1⟩, lessEdge 1 1, countEdge,
        ⟨ND_VAL, 4, 0, ND_VAL, 1, 0, W128.one, SRC_ARITH, 4, 0, 1⟩, ⟨ND_VAL, 1, 0, ND_VAL, 7, 0, W128.neg1, SRC_ARITH, 2, 0, 1⟩,
        lessEdge 7 2, countEdge] [⟨5, 4⟩] with
    pre := [writtenRow]
    ent := [⟨6, 0, 0, 2, 0, 0⟩]
    post := [⟨TM_RESULT, 0, TM_LENPARAM, 0, W128.neg1, NONE, 0⟩]
    pa := [⟨0, 2, 2, 1⟩, ⟨0, 3, 3, 2⟩] }
  calls := [⟨5, 0, 0, 1⟩] }

def importCert : FnCert := {
  w := { bare 1 [] [] [] with post := [⟨TM_RESULT, 0, TM_PARAM, 1, W128.zero, NONE, 0⟩] } }

def userCert : FnCert := {
  w := { bare 3 [0] [argEdge, lengthEdge 2 0, ⟨ND_VAL, 4, 0, ND_VAL, 1, 0, W128.zero, SRC_ENSURES, 3, 0, 1⟩, argEdge,
      lengthEdge 2 0, ⟨ND_VAL, 3, 0, ND_LEN, 0, 0, W128.neg1, SRC_ENSURES, 1, 0, 1⟩, lengthEdge 2 0] [] with
    rm := [⟨2, 0, 0, 2, 0, 0⟩, ⟨4, 0, 2, 3, 0, 0⟩, ⟨5, 0, 5, 2, 0, 0⟩] } }

def lastCerts : List FnCert := [lastCert, importCert, userCert]

theorem last_accepted : AcceptedWith lastModule lastCerts lastPlan := by
  intro g
  match g with
  | 0 => exact planEq_spec (by decide)
  | 1 => rfl
  | 2 => rfl
  | 3 => exact planEq_spec (by decide)
  | g + 4 => rfl

theorem last_unchecked_copy : ((apply lastModule lastPlan).fns[4]?).bind (fun f => f.body.map
    (fun bs => ((blockAt bs 0).term, (blockAt bs 4).insts.map (·.op), (blockAt bs 2).insts.map (·.args)))) =
    some (.br 1 [], [.nop], [[.val 1, .const 0], [.func 4, .val 0, .val 4]]) := by decide

theorem last_checked_copy_keeps_its_test : ((apply lastModule lastPlan).fns[0]?).bind (fun f => f.body.map
    (fun bs => ((blockAt bs 0).term, (blockAt bs 4).insts.map (·.op), (blockAt bs 2).insts.map (·.args)))) =
    some (.cbr (.val 3) 1 [] 4 [], [.call], [[.val 1, .const 0], [.func 4, .val 0, .val 4]]) := by decide

theorem user_of_last_has_no_check : ((apply lastModule lastPlan).fns[3]?).bind (fun f => f.body.map
    (fun bs => bs.map (fun B => B.insts.map (·.op)))) = some [[.sliceLen, .call, .nop, .call, .nop, .nop]] := by decide

theorem last_closed : Closed lastModule := closed_of (by decide)

theorem last_wellFormed : ∀ g P, progAt lastModule g = some P → WF P.bs ∧ CondsTyped P := wellFormed_of (by decide)

theorem last_same_results (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter lastModule g ys f₀)
    (hn : NamedConf 4 (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach 4 lastModule (tested (pactWith lastModule lastCerts) F) (.run f₀ []) tr (.ret v []) ↔
      MReach 4 (apply lastModule lastPlan) (tested (pactWith lastModule lastCerts) F) (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach 4 lastModule (tested (pactWith lastModule lastCerts) F) (.run f₀ []) tr (.trap k) ↔
      MReach 4 (apply lastModule lastPlan) (tested (pactWith lastModule lastCerts) F) (.run f₀ []) tr (.trap k)) :=
  tested_with_same_results F last_accepted last_closed last_wellFormed h₀ hn tr

def isInt (z : Int) : Option Conf → Bool
  | some (.ret (some (.int y)) []) => y == z
  | _ => false

theorem isInt_spec {z : Int} {o : Option Conf} (h : isInt z o = true) : o = some (.ret (some (.int z)) []) := by
  match o, h with
  | some (.ret (some (.int y)) []), h => simp only [isInt, beq_iff_eq] at h; rw [h]

def isContractTrap : Option Conf → Bool
  | some (.trap .contract) => true
  | _ => false

theorem isContractTrap_spec {o : Option Conf} (h : isContractTrap o = true) : o = some (.trap .contract) := by
  match o, h with
  | some (.trap .contract), _ => rfl

theorem last_run : ∃ f₀, Enter lastModule 0 [.slice 5, .int 2] f₀ ∧ NamedConf 4 (.run f₀ []) ∧
    MReach 4 lastModule (tested (pactWith lastModule lastCerts) silent) (.run f₀ []) [] (.ret (some (.int 4)) []) :=
  finish_sound (k := 27) (isInt_spec (by decide))

theorem last_run_refused : ∃ f₀, Enter lastModule 0 [.slice 5, .int 9] f₀ ∧ NamedConf 4 (.run f₀ []) ∧
    MReach 4 lastModule (tested (pactWith lastModule lastCerts) silent) (.run f₀ []) [] (.trap .contract) :=
  finish_sound (k := 4) (isContractTrap_spec (by decide))

theorem a_fact_cited_before_the_call_is_refused : certPlanWith lastModule lastCerts
    { userCert with w := { userCert.w with
      rm := [⟨2, 0, 5, 2, 0, 0⟩], e := userCert.w.e.map (fun e => { e with sa := if e.sk == SRC_ENSURES then 3 else e.sa }) } } =
    .error RJ_REGION := planErr_spec (by decide)

theorem a_stronger_ensures_is_refused : certPlanWith lastModule lastCerts
    { lastCert with w := { lastCert.w with post := [⟨TM_RESULT, 0, TM_LENPARAM, 0, W128.negRaw ⟨0, 2⟩, NONE, 0⟩] } } =
    .error RJ_WEAK := planErr_spec (by decide)

theorem an_ensures_nobody_states_is_refused :
    certPlanWith lastModule [{ lastCert with w := { lastCert.w with post := [], pa := [] } }, importCert, userCert] userCert =
      .error RJ_SOURCE := planErr_spec (by decide)

theorem a_requires_that_is_not_tested_is_refused :
    certPlanWith lastModule [{ lastCert with w := { lastCert.w with pre := [indexRow] } }, importCert, userCert] userCert =
      .error RJ_SOURCE := planErr_spec (by decide)

theorem reply_sound {n : Nat} {M : Module} {F : Foreign} {f : Frame} {below : List Frame} {P : Prog} {g : Nat}
    {ys : List Val} {v : Option Val} {c : Conf} (hP : progAt M f.fn = some P) (hc : CallAt P f g ys)
    (hg : progAt M g = none) (hF : F g ys (.ret v)) (hn : AllNamed n (.run f below)) (hv : ∀ x, v = some x → Named n x)
    (h : advance n M (.ret v (f :: below)) = some c) :
    Move M F (.run f below) (some ⟨g, ys, .ret v⟩) c ∧ AllNamed n c := by
  have ha : AllNamed n (.ret v (f :: below)) := by
    refine ⟨hv, fun f' hf' => ?_⟩
    rcases List.mem_cons.mp hf' with e | hf'
    · rw [e]; exact hn.1
    · exact hn.2 f' hf'
  obtain ⟨hm, hn'⟩ := advance_sound (F := F) h ha
  refine ⟨?_, hn'⟩
  cases hm with
  | back hP' hr => rw [hP] at hP'; cases hP'; exact .foreign hP hc hg hF hr

theorem advances_after {n : Nat} {M : Module} {F : Foreign} {c₀ : Conf} {tr : List Event} : ∀ {k : Nat} {c c' : Conf},
    MReach n M F c₀ tr c → AllNamed n c → advances n M k c = some c' → MReach n M F c₀ tr c'
  | 0, c, c', hr, _, h => by cases h; exact hr
  | k + 1, c, c', hr, hn, h => by
    unfold advances at h
    cases ha : advance n M c with
    | none => rw [ha] at h; cases h
    | some d =>
      rw [ha] at h
      have ⟨hm, hd⟩ := advance_sound (F := F) ha hn
      have hs := MReach.step hr ⟨hm, hd.conf⟩
      simp only [Option.toList_none, List.append_nil] at hs
      exact advances_after hs hd h

def liarBody : List Block := [
  ⟨[0], [⟨.sliceLen, [.val 0], some 1, none⟩, ⟨.call, [.func 1, .val 0], some 2, none⟩,
    ⟨.checkBounds, [.val 2, .val 1], none, none⟩], .ret none⟩]

def liarModule : Module := {
  fns := [
    { params := [3], ret := none, valTy := [3, 0, 0], consts := [], body := some liarBody, known := .none },
    { params := [3], ret := some 0, valTy := [], consts := [], body := none, known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def liarCerts : List FnCert := [
  { w := { bare 0 [0] [⟨ND_VAL, 2, 0, ND_LEN, 0, 0, W128.neg1, SRC_ENSURES, 1, 0, 1⟩, lengthEdge 1 0] [] with
      rm := [⟨2, 0, 0, 2, 0, 0⟩] } },
  { w := { bare 1 [] [] [] with post := [⟨TM_RESULT, 0, TM_LENPARAM, 0, W128.neg1, NONE, 0⟩] } }]

def liarPlan : Plan
  | 0 => { checks := [2] }
  | _ => {}

theorem liar_accepted : AcceptedWith liarModule liarCerts liarPlan := by
  intro g
  match g with
  | 0 => exact planEq_spec (by decide)
  | 1 => rfl
  | g + 2 => rfl

def liar : Foreign := fun _ _ a => a = .ret (some (.int 10))

def liarFrame (i : Nat) (σ : Env) : Frame := ⟨0, 0, i, σ⟩

def liarEnv : Env := bindAll [0] [.slice 3] (fun _ => none)

def liarEnv₁ : Env := upd liarEnv 1 (some (.int 3))

theorem an_untested_promise_loses_a_trap : ∃ f₀ tr, Enter liarModule 0 [.slice 3] f₀ ∧ NamedConf 2 (.run f₀ []) ∧
    MReach 2 liarModule liar (.run f₀ []) tr (.trap .bounds) ∧
    MReach 2 (apply liarModule liarPlan) liar (.run f₀ []) tr (.ret none []) := by
  have ⟨h₀, hn⟩ := start_sound (n := 2) (M := liarModule) (g := 0) (args := [.slice 3]) rfl
  have a₀ : AllNamed 2 (.run _ []) := ⟨hn, fun _ h => by cases h⟩
  have hv : ∀ x, some (Val.int 10) = some x → Named 2 x := by intro x e g hx; cases e; cases hx
  refine ⟨_, [⟨1, [.slice 3], .ret (some (.int 10))⟩], h₀, a₀.conf, ?_, ?_⟩
  · have ⟨m₁, a₁⟩ := advance_sound (F := liar) (M := liarModule) (c' := .run (liarFrame 1 liarEnv₁) []) rfl a₀
    have ⟨m₂, a₂⟩ := reply_sound (F := liar) (M := liarModule) (g := 1) (ys := [.slice 3]) (v := some (.int 10))
      (c := .run (liarFrame 2 (upd liarEnv₁ 2 (some (.int 10)))) []) rfl ⟨_, _, _, rfl, rfl, rfl, rfl⟩ rfl rfl a₁ hv rfl
    exact advances_after (k := 1) (MReach.step (MReach.step .init ⟨m₁, a₁.conf⟩) ⟨m₂, a₂.conf⟩) a₂ rfl
  · have ⟨m₁, a₁⟩ := advance_sound (F := liar) (M := apply liarModule liarPlan) (c' := .run (liarFrame 1 liarEnv₁) []) rfl a₀
    have ⟨m₂, a₂⟩ := reply_sound (F := liar) (M := apply liarModule liarPlan) (g := 1) (ys := [.slice 3])
      (v := some (.int 10)) (c := .run (liarFrame 2 (upd liarEnv₁ 2 (some (.int 10)))) []) rfl ⟨_, _, _, rfl, rfl, rfl, rfl⟩
      rfl rfl a₁ hv rfl
    exact advances_after (k := 2) (MReach.step (MReach.step .init ⟨m₁, a₁.conf⟩) ⟨m₂, a₂.conf⟩) a₂ rfl

theorem liar_breaks_its_promise : ¬ ForeignKeeps liarModule (pactWith liarModule liarCerts) liar := by
  intro h
  have := (h 1 [.slice 3] (some (.int 10)) rfl rfl).1 _ (List.mem_singleton.mpr rfl)
  revert this
  show ¬ (_ ≤ _)
  decide

end Calls.Examples
