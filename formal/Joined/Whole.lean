import Joined.Strip
import Joined.Certified
import Joined.Example

open Checked Model Calls Linear

namespace Joined

section
variable {S : Type} {M : Module} {X T : Nat → Pact} {H : Host S} {Inv : S → Prop}

structure Sound (M : Module) (T : Nat → Pact) (Inv : S → Prop) (c : Conf) (s : S) : Prop where
  named : NamedConf M.fns.length c
  keeps : Keeping M T c
  good : Inv s ∨ ∃ k, c = .trap k

theorem sound_step (hc : Closed M) (hT : Vetted M.fns.length M T) (hH : Proved M T X H Inv) {c : Conf} {s : S}
    (h : Sound M T Inv c s) {e : Option Event} {j : Joint S} (hs : JStep M.fns.length M H (.live c s) e j) :
    ∃ d s', j = .live d s' ∧ Sound M T Inv d s' := by
  have hinv : ∀ {F : Foreign} {e : Option Event} {d : Conf}, GStep M.fns.length M F c e d → Inv s := by
    intro F e d hs
    rcases h.good with g | ⟨k, rfl⟩
    · exact g
    · exact absurd hs trap_stays
  cases hs with
  | @quiet _ d _ hs =>
    have hs' := gstep_swap (G := Allowed T X) hs (fun _ _ _ e => by cases e)
    exact ⟨d, s, rfl, hs.2, keeping_go hT allowed_right h.keeps h.named hs'.1, .inl (hinv hs)⟩
  | @host _ d _ s' g ys a hs ha =>
    have hask := go_asks hs.1
    have hout := asked_outer hc h.named hask
    have hneed := asked_need hT h.keeps h.named hask
    have hal : Allowed T X g ys a := fun v e => by subst e; exact hH.told _ _ _ _ _ hout (hinv hs) hneed ha
    have hs' := gstep_swap (G := Allowed T X) hs (fun _ _ _ e => by cases e; exact hal)
    exact ⟨d, s', rfl, hs.2, keeping_go hT allowed_right h.keeps h.named hs'.1,
      next_good hs (fun v e => by subst e; exact hH.kept _ _ _ _ _ hout (hinv hs) hneed ha)⟩
  | @breaks _ _ g ys ha hb =>
    have hi : Inv s := by
      rcases h.good with g | ⟨k, rfl⟩
      · exact g
      · obtain ⟨_, _, _, e, _⟩ := ha; cases e
    exact absurd hb (hH.safe _ _ _ (asked_outer hc h.named ha) hi (asked_need hT h.keeps h.named ha))

theorem sound_runs (hc : Closed M) (hT : Vetted M.fns.length M T) (hH : Proved M T X H Inv) {g : Nat} {ys : List Val}
    {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ [])) (hpre : (T g).pre (ys.map seen))
    {s₀ : S} (hi : Inv s₀) {tr : List Event} {j : Joint S} (hr : JRuns M.fns.length M H (.live (.run f₀ []) s₀) tr j) :
    ∃ c s, j = .live c s ∧ Sound M T Inv c s := by
  induction hr with
  | init => exact ⟨_, _, rfl, hn, keeping_start h₀ hpre, .inl hi⟩
  | step _ hs ih => obtain ⟨c, s, rfl, h⟩ := ih; exact sound_step hc hT hH h hs

end

section
variable {S : Type} {M : Module} {book : Nat → Option (Prog × Cert)} {H : Host S} {Inv : S → Prop} {X : Nat → Pact}

theorem strip_asks (h : ∀ g P, progAt M g = some P → Cleared book .full g P) {c : Conf} (hk : Keeping M (pactsOf book) c)
    {g : Nat} {ys : List Val} : Asks M c g ys ↔ Asks (stripped M book) c g ys := by
  have hgo : ∀ {A B : Module}, Doors A B → AlikeTop A B c → Asks A c g ys → Asks B c g ys := by
    rintro A B hd ha ⟨P, f, fs, rfl, hP, hs, hn⟩
    obtain ⟨Q, Q', h1, h2, h3, h4, _, _⟩ := ha.both
    rw [h1] at hP; cases hP
    exact ⟨Q', f, fs, rfl, h2, hs.imp (h3 g ys).mp (h4 g ys).mp, (hd.none g).mp hn⟩
  have ha := conf_alike h hk
  exact ⟨hgo strip_doors ha, hgo strip_doors.symm ha.symm⟩

theorem strip_joint_step (h : ∀ g P, progAt M g = some P → Cleared book .full g P) {c : Conf}
    (hk : Keeping M (pactsOf book) c) {n : Nat} {s : S} {e : Option Event} {j : Joint S} :
    JStep n M H (.live c s) e j ↔ JStep n (stripped M book) H (.live c s) e j := by
  constructor
  · intro hs
    cases hs with
    | quiet hs => exact .quiet ((strip_steps h hk).mp hs)
    | host hs ha => exact .host ((strip_steps h hk).mp hs) ha
    | breaks ha hb => exact .breaks ((strip_asks h hk).mp ha) hb
  · intro hs
    cases hs with
    | quiet hs => exact .quiet ((strip_steps h hk).mpr hs)
    | host hs ha => exact .host ((strip_steps h hk).mpr hs) ha
    | breaks ha hb => exact .breaks ((strip_asks h hk).mpr ha) hb

theorem stripped_program_runs_the_same (hc : Closed M) (h : ∀ g P, progAt M g = some P → Cleared book .full g P)
    (hH : Proved M (pactsOf book) X H Inv) {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀)
    (hn : NamedConf M.fns.length (.run f₀ [])) (hpre : (pactsOf book g).pre (ys.map seen)) {s₀ : S} (hi : Inv s₀)
    (tr : List Event) (j : Joint S) :
    JRuns M.fns.length M H (.live (.run f₀ []) s₀) tr j ↔
      JRuns M.fns.length (stripped M book) H (.live (.run f₀ []) s₀) tr j := by
  have hT := book_vetted h (n := M.fns.length)
  constructor
  · intro hr
    induction hr with
    | init => exact .init
    | step hr hs ih =>
      obtain ⟨c, s, rfl, hk⟩ := sound_runs hc hT hH h₀ hn hpre hi hr
      exact .step ih ((strip_joint_step h hk.keeps).mp hs)
  · intro hr
    induction hr with
    | init => exact .init
    | step _ hs ih =>
      obtain ⟨c, s, rfl, hk⟩ := sound_runs hc hT hH h₀ hn hpre hi ih
      exact .step ih ((strip_joint_step h hk.keeps).mpr hs)

theorem stripped_program_keeps_bounds_and_memory {size : Nat → Nat} {desk : Nat → List Val → Option Call} (hc : Closed M)
    (h : ∀ g P, progAt M g = some P → Cleared book .full g P) (hS : Served M (pactsOf book) X size desk) {g : Nat}
    {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hn : NamedConf M.fns.length (.run f₀ []))
    (hpre : (pactsOf book g).pre (ys.map seen)) {start : Heap} (hi : Good size start) {tr : List Event} {j : Joint Heap}
    (hr : JRuns M.fns.length (stripped M book) (serve desk) (.live (.run f₀ []) start) tr j) :
    JRuns M.fns.length M (serve desk) (.live (.run f₀ []) start) tr j ∧
      ∃ c w, j = .live c w ∧ (Good size w ∨ ∃ k, c = .trap k) ∧
        ∀ k zs, Asks (stripped M book) c k zs → ∃ a, desk k (zs.map seen) = some a ∧ a.Need size := by
  have hH := heap_proved hS
  have hT := book_vetted h (n := M.fns.length)
  have hr' := (stripped_program_runs_the_same hc h hH h₀ hn hpre hi tr j).mpr hr
  obtain ⟨c, w, rfl, hk⟩ := sound_runs hc hT hH h₀ hn hpre hi hr'
  refine ⟨hr', c, w, rfl, hk.good, fun k zs ha => ?_⟩
  have ha' := (strip_asks h hk.keeps).mpr ha
  exact hS.needs k _ (asked_outer hc hk.named ha') (asked_need hT hk.keeps hk.named ha')

end

section
variable {params valTy : List Nat} {consts : List Const} {bs : List Checked.Block} {c : Cert}

theorem single_cleared
    (ha : (acceptAt .full (Linear.progOf params valTy consts bs)
      (promisesOf (single (Linear.progOf params valTy consts bs) c)) c).val = true)
    (hl : listsNeeds (Linear.progOf params valTy consts bs) (promisesOf (single (Linear.progOf params valTy consts bs) c)) c = true)
    (hc : namesCallees (Linear.progOf params valTy consts bs) = true) (g : Nat) (P : Prog)
    (hP : progAt (Linear.progOf params valTy consts bs).M g = some P) :
    Cleared (single (Linear.progOf params valTy consts bs) c) .full g P := by
  cases g with
  | zero => cases hP; exact ⟨c, rfl, ha, hl, hc⟩
  | succ g => simp [progAt, Linear.progOf] at hP

theorem single_strip_runs (hc : c.pre = [])
    (h : ∀ g P, progAt (Linear.progOf params valTy consts bs).M g = some P →
      Cleared (single (Linear.progOf params valTy consts bs) c) .full g P)
    {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter (Linear.progOf params valTy consts bs).M 0 ys f₀)
    (hn : NamedConf 1 (.run f₀ [])) (tr : List Event) (d : Conf) :
    Runs (GStep 1 (Linear.progOf params valTy consts bs).M F) (.run f₀ []) tr d ↔
      Runs (GStep 1 (stripped (Linear.progOf params valTy consts bs).M (single (Linear.progOf params valTy consts bs) c)) F)
        (.run f₀ []) tr d := by
  refine strip_runs h (fun g ys v hg _ => ?_) h₀ ?_ hn tr d
  · cases g with
    | zero => cases hg
    | succ g => trivial
  · rw [pactsOf_some (P := Linear.progOf params valTy consts bs) (c := c) rfl]
    intro r hr
    rw [hc] at hr
    cases hr

end

theorem find_strips_in_whole_programs {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter findProg.M 0 ys f₀)
    (hn : NamedConf 1 (.run f₀ [])) (tr : List Event) (d : Conf) :
    Runs (GStep 1 findProg.M F) (.run f₀ []) tr d ↔ Runs (GStep 1 (stripped findProg.M (single findProg findCert)) F) (.run f₀ []) tr d :=
  single_strip_runs find_accepted.2.1 (single_cleared (by decide) (by decide) (by decide)) h₀ hn tr d

theorem part_strips_in_whole_programs {F : Foreign} {ys : List Val} {f₀ : Frame} (h₀ : Enter partProg.M 0 ys f₀)
    (hn : NamedConf 1 (.run f₀ [])) (tr : List Event) (d : Conf) :
    Runs (GStep 1 partProg.M F) (.run f₀ []) tr d ↔ Runs (GStep 1 (stripped partProg.M (single partProg partCert)) F) (.run f₀ []) tr d :=
  single_strip_runs part_accepted.2.1 (single_cleared (by decide) (by decide) (by decide)) h₀ hn tr d

theorem find_starts : Enter findProg.M 0 [.slice 1, .int 0] ⟨0, 0, 0, findEntry⟩ ∧ NamedConf 1 (.run ⟨0, 0, 0, findEntry⟩ []) := by
  refine ⟨⟨findProg, [.slice 1, .int 0], rfl, rfl, find_init, rfl, rfl, rfl⟩, ?_⟩
  exact feed_named (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact slice_named
    · exact num_named)

theorem find_loses_its_tests :
    ((progAt findProg.M 0).map (fun P : Prog => Linear.tested P.bs)) = some [(2, 0), (2, 1), (2, 2), (2, 4), (4, 0)] ∧
    ((progAt (stripped findProg.M (single findProg findCert)) 0).map (fun P : Prog => Linear.tested P.bs)) = some [(2, 1)] := by decide

end Joined
