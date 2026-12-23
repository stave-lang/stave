import Calls.Infer

open Checked Model W128

namespace Calls

def siteOk (dm : Nat → Nat → Bool) : Site → Nat → Nat → Bool
  | .param d _, b, _ => dm d b
  | .inst d j, b, i => (d == b && decide (j < i)) || (d != b && dm d b)

def useBy (dm : Nat → Nat → Bool) (bs : List Block) (b i : Nat) : Opnd → Bool
  | .val v => (allSites bs).any (fun s => defAt bs s == some v && siteOk dm s b i)
  | _ => true

def wfBy (dm : Nat → Nat → Bool) (live : Nat → Bool) (bs : List Block) : Bool :=
  !bs.isEmpty && (List.range bs.length).all (fun u => !(blockAt bs u).term.succs.contains 0) &&
  (allSites bs).all (fun s1 => (allSites bs).all (fun s2 =>
    defAt bs s1 == none || defAt bs s1 != defAt bs s2 || s1 == s2)) &&
  (List.range bs.length).all (fun b => !live b ||
    ((List.range (blockAt bs b).insts.length).all (fun i =>
      match (blockAt bs b).insts[i]? with
      | some I => I.args.all (useBy dm bs b i)
      | none => true) &&
    (blockAt bs b).term.opnds.all (useBy dm bs b (blockAt bs b).insts.length)))

theorem useBy_val {dm : Nat → Nat → Bool} {bs : List Block} (hdm : ∀ a b, dm a b = true → Dom bs a b) {b i v : Nat}
    (h : useBy dm bs b i (.val v) = true) : ∃ s, IsDef bs v s ∧ DomUse bs s b i := by
  simp only [useBy, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s, _, h1, h2⟩ := h
  refine ⟨s, isDef_iff.mpr h1, ?_⟩
  cases s with
  | param d j => exact hdm _ _ h2
  | inst d j =>
    simp only [siteOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h2
    rcases h2 with h2 | h2
    · exact .inl h2
    · exact .inr ⟨h2.1, hdm _ _ h2.2⟩

theorem wf_of_wfBy {dm : Nat → Nat → Bool} {live : Nat → Bool} {bs : List Block}
    (hdm : ∀ a b, dm a b = true → Dom bs a b) (hl : ∀ b, Reachable bs b → live b = true) (h : wfBy dm live bs = true) :
    WF bs := by
  simp only [wfBy, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hne, hent⟩, huniq⟩, huse⟩ := h
  have huse' : ∀ b, Reachable bs b → b < bs.length → _ := fun b hr hb => by
    have := huse b hb
    rw [hl b hr] at this
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
    exact this
  refine ⟨hne, ?_, ?_, ?_, ?_⟩
  · intro u hu hm
    have := hent u hu
    simp at this
    exact this hm
  · intro v s1 s2 h1 h2
    have e1 := isDef_iff.mp h1
    have e2 := isDef_iff.mp h2
    have := huniq s1 (mem_allSites e1) s2 (mem_allSites e2)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    rcases this with (h | h) | h
    · rw [e1] at h; cases h
    · exact absurd (e1.trans e2.symm) h
    · exact h
  · intro b i I v hr hb hI hv
    have := (huse' b hr hb).1 i (get_lt' hI)
    rw [hI] at this
    simp only [List.all_eq_true] at this
    exact useBy_val hdm (this _ hv)
  · intro b v hr hb hv
    exact useBy_val hdm ((huse' b hr hb).2 _ hv)

def fnOkB (M : Module) (g : Nat) (fn : Fn) : Bool :=
  match fn.body with
  | none => true
  | some bs =>
    (match newCx M (bare g (domOf bs) [] []) with
      | .ok cx => wfBy cx.encloses cx.reach bs
      | .error _ => false) &&
    (List.range bs.length).all (fun b => match (blockAt bs b).term with
      | .cbr c _ _ _ _ => condTyped ⟨M, fn, bs⟩ c
      | _ => true)

def moduleOk (M : Module) : Bool := closedB M && M.fns.zipIdx.all (fun p => fnOkB M p.2 p.1)

theorem moduleOk_sound {M : Module} (h : moduleOk M = true) :
    Closed M ∧ ∀ g P, progAt M g = some P → WF P.bs ∧ CondsTyped P := by
  unfold moduleOk at h
  rw [Bool.and_eq_true] at h
  refine ⟨closed_of h.1, fun g P hP => ?_⟩
  obtain ⟨fn, bs, hf, hb, rfl⟩ := progAt_some hP
  have h1 := List.all_eq_true.mp h.2 (fn, g) (by rw [List.mk_mem_zipIdx_iff_getElem?]; exact hf)
  unfold fnOkB at h1
  simp only [hb] at h1
  rw [Bool.and_eq_true] at h1
  refine ⟨?_, condsTyped_of h1.2⟩
  cases hc : newCx M (bare g (domOf bs) [] []) with
  | error e => rw [hc] at h1; exact absurd h1.1 (by simp)
  | ok cx =>
    rw [hc] at h1
    have ⟨hok, _⟩ := newCx_ok hc
    have hbs : cx.bs = bs := by
      have h2 := hok.hfn
      have h3 := hok.hbody
      rw [show (bare g (domOf bs) [] []).func = g from rfl, hf] at h2
      cases h2
      rw [hb] at h3; cases h3; rfl
    exact wf_of_wfBy (by rw [← hbs]; exact hok.enc) (fun b hr => (hok.reachS b (by rw [hbs]; exact hr)).1) h1.1

def dropChecks (M : Module) (rounds : Nat) : Module := if moduleOk M then optimize M rounds else M

theorem dropChecks_lockstep (M : Module) (rounds : Nat) (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Lockstep M.fns.length (GStep M.fns.length M F) (GStep M.fns.length (dropChecks M rounds) F) (.run f₀ []) (.run f₀ []) := by
  unfold dropChecks
  by_cases h : moduleOk M = true
  · rw [ite_eq_left h]
    have ⟨h1, h2⟩ := moduleOk_sound h
    exact optimize_lockstep rounds h1 h2 h₀ hn
  · rw [ite_eq_right h]; exact lockstep_with_itself h₀

theorem dropChecks_loses_no_failing_check (M : Module) (rounds : Nat) (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) {tr : List Event} {c : Conf} {k : StaveCore.Trap}
    (hr : Runs (GStep M.fns.length M F) (.run f₀ []) tr c) (hk : FailsAt M c k) :
    ∃ c', Runs (GStep M.fns.length (dropChecks M rounds) F) (.run f₀ []) tr c' ∧ SameConf M.fns.length c c' ∧
      MustTrap (GStep M.fns.length (dropChecks M rounds) F) c' k :=
  no_failing_check_is_lost (dropChecks_lockstep M rounds F h₀ hn) hr hk

theorem dropChecks_same_results (M : Module) (rounds : Nat) (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) (tr : List Event) :
    (∀ v, MReach M.fns.length M F (.run f₀ []) tr (.ret v []) ↔
      MReach M.fns.length (dropChecks M rounds) F (.run f₀ []) tr (.ret v [])) ∧
    (∀ k, MReach M.fns.length M F (.run f₀ []) tr (.trap k) ↔
      MReach M.fns.length (dropChecks M rounds) F (.run f₀ []) tr (.trap k)) := by
  unfold dropChecks
  by_cases h : moduleOk M = true
  · rw [ite_eq_left h]
    have ⟨h1, h2⟩ := moduleOk_sound h
    exact optimize_same_results rounds h1 h2 h₀ hn tr
  · rw [ite_eq_right h]; exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem dropChecks_same_forever (M : Module) (rounds : Nat) (F : Foreign) {g : Nat} {ys : List Val} {f₀ : Frame}
    (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) :
    Forever M.fns.length M F (.run f₀ []) ↔ Forever M.fns.length (dropChecks M rounds) F (.run f₀ []) := by
  unfold dropChecks
  by_cases h : moduleOk M = true
  · rw [ite_eq_left h]
    have ⟨h1, h2⟩ := moduleOk_sound h
    exact optimize_same_forever rounds h1 h2 h₀ hn
  · rw [ite_eq_right h]

theorem planOf_none {M : Module} {cs : List FnCert} {n g : Nat} (h : cs.all (fun c => decide (c.w.func < n)) = true)
    (hg : n ≤ g) : planOf M cs g = {} := by
  unfold planOf
  cases hc : certOf cs g with
  | none => rfl
  | some c =>
    exfalso
    have h1 := List.all_eq_true.mp h c (List.mem_of_find?_eq_some hc)
    have h2 := certOf_func hc
    simp only [decide_eq_true_eq] at h1
    omega

theorem deep_plan_found : planOf deepModule (infer deepModule 2) = deepPlan := by
  funext g
  match g with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | g + 3 => exact planOf_none (n := 3) (by decide +kernel) (by omega)

theorem deep_found_whole : dropChecks deepModule 2 = apply deepModule deepPlan := by
  unfold dropChecks
  rw [ite_eq_left (by decide +kernel)]
  unfold optimize
  rw [deep_plan_found]

def pairBody : List Block := [
  ⟨[0, 1], [⟨.call, [.func 0, .val 0, .val 1], none, none⟩, ⟨.add, [.val 1, .const 0], some 2, none⟩,
    ⟨.call, [.func 0, .val 0, .val 2], none, none⟩], .ret none⟩]

def walkBody : List Block := [
  ⟨[0], [⟨.sliceLen, [.val 0], some 1, none⟩], .br 1 [.const 1]⟩,
  ⟨[2], [⟨.lt, [.val 2, .val 1], some 3, none⟩], .cbr (.val 3) 2 [] 4 []⟩,
  ⟨[], [⟨.add, [.val 2, .const 0], some 4, none⟩, ⟨.lt, [.val 4, .val 1], some 5, none⟩], .cbr (.val 5) 3 [] 4 []⟩,
  ⟨[], [⟨.call, [.func 1, .val 0, .val 2], none, none⟩], .br 1 [.val 4]⟩,
  ⟨[], [], .ret none⟩]

def walkModule : Module := {
  fns := [
    { params := [3, 0], ret := none, valTy := [3, 0, 0], consts := [], body := some leafBody, known := .none },
    { params := [3, 0], ret := none, valTy := [3, 0, 0], consts := [.int one], body := some pairBody, known := .none },
    { params := [3], ret := none, valTy := [3, 0, 0, 1, 0, 1], consts := [.int one, .int zero], body := some walkBody,
      known := .none }],
  types := Checked.Examples.tys,
  cell := some 9 }

def walkPlan : Plan
  | 0 => { entryChecks := [1] }
  | 1 => { entryCalls := [0, 2] }
  | 2 => { calls := [4] }
  | _ => {}

theorem walk_plan_found : planOf walkModule (infer walkModule 2) = walkPlan := by
  funext g
  match g with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | g + 3 => exact planOf_none (n := 3) (by decide +kernel) (by omega)

theorem walk_found_whole : dropChecks walkModule 2 = apply walkModule walkPlan := by
  unfold dropChecks
  rw [ite_eq_left (by decide +kernel)]
  unfold optimize
  rw [walk_plan_found]

theorem walk_leaf_has_no_check : ((dropChecks walkModule 2).fns[3]?).bind (fun f => f.body.map
    (fun bs => bs.map (fun B => B.insts.map (·.op)))) = some [[.sliceLen, .nop]] := by
  rw [walk_found_whole]; decide

theorem a_refused_certificate_costs_the_plan_not_the_program (M : Module) (cs : List FnCert)
    (h : cs.all (passes M cs) = false) : settle M cs = [] := by
  unfold settle; rw [h]; rfl

end Calls
