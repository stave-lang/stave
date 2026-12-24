import Core.Handles

namespace Core.Handles

def exits (b : Body) : Prop := b = .left

theorem exits_kernel : Kernel exits := fun _ h => h

def one (r : Rec) (ts : List Tok) : World := ⟨1, set (fun _ => nothing) 0 r, set (fun _ => []) 0 ts⟩

theorem one_rec {r : Rec} {ts : List Tok} : (one r ts).recs 0 = r := rfl

theorem one_eq {m : Nat} {r : Rec} {ts : List Tok} {w : World} (h0 : w.made = m) (h1 : m = 1) (h2 : ∀ n, w.recs n = (one r ts).recs n) (h3 : ∀ n, w.toks n = (one r ts).toks n) :
    w = one r ts := by
  obtain ⟨a, b, c⟩ := w
  subst h0
  cases h1
  have e2 : b = (one r ts).recs := funext h2
  have e3 : c = (one r ts).toks := funext h3
  subst e2 e3
  rfl

theorem one_call {clears : Body → Prop} {r : Rec} {ts us : List Tok} (a : Api) (h : apply (one r ts).toks a = some (set (one r ts).toks 0 us)) (hr : a.ready (one r ts))
    (r' : Rec) (h1 : a.does (one r ts).recs = set (one r ts).recs 0 r') (h2 : a.more 1 = 1) : Step clears (one r ts) [a] a.touches (one r' us) := by
  have := Step.call (clears := clears) h hr
  rwa [h1, show (one r ts).made = 1 from rfl, h2, show (one r ts).recs = set (fun _ => nothing) 0 r from rfl, show (one r ts).toks = set (fun _ => []) 0 ts from rfl,
    set_twice, set_twice] at this

def queuedRec (runs : Nat) : Rec := ⟨true, 0, true, .none, runs, 0⟩

def runningRec (word : Nat) (b : Body) (runs : Nat) : Rec := ⟨true, word, false, b, runs, 0⟩

theorem made_queued {clears : Body → Prop} : Steps clears begun [.make 0, .begin 0 .kept, .intoRaw 0] (one (queuedRec 0) [.number]) := by
  have h1 : Step clears begun [.make 0] none (one ⟨true, 0, false, .none, 0, 0⟩ [.idle]) := .call (a := .make 0) rfl rfl
  have h2 := one_call (clears := clears) (r := ⟨true, 0, false, .none, 0, 0⟩) (ts := [.idle]) (us := [.handle]) (.begin 0 .kept) rfl ⟨rfl, rfl⟩ (queuedRec 0) rfl rfl
  have h3 := one_call (clears := clears) (r := queuedRec 0) (ts := [.handle]) (us := [.number]) (.intoRaw 0) rfl trivial (queuedRec 0) (set_id _ _).symm rfl
  exact .step (.step (.step .refl h1) h2) h3

theorem made_running {clears : Body → Prop} : Steps clears begun [.make 0, .begin 0 (.ran 7), .intoRaw 0] (one (runningRec 7 .start 0) [.number]) := by
  have h1 : Step clears begun [.make 0] none (one ⟨true, 0, false, .none, 0, 0⟩ [.idle]) := .call (a := .make 0) rfl rfl
  have h2 := one_call (clears := clears) (r := ⟨true, 0, false, .none, 0, 0⟩) (ts := [.idle]) (us := [.handle]) (.begin 0 (.ran 7)) rfl ⟨rfl, rfl, by decide⟩ (runningRec 7 .start 0) rfl rfl
  have h3 := one_call (clears := clears) (r := runningRec 7 .start 0) (ts := [.handle]) (us := [.number]) (.intoRaw 0) rfl trivial (runningRec 7 .start 0) (set_id _ _).symm rfl
  exact .step (.step (.step .refl h1) h2) h3

theorem still {r : Rec} {ts : List Tok} : (one r ts).recs = set (one r ts).recs 0 r := (set_id (one r ts).recs 0).symm

theorem join_queued {clears : Body → Prop} (rest : List Tok) (runs : Nat) (hr : rest = [] ∨ rest = [.number]) :
    Steps clears (one (queuedRec runs) (.number :: rest)) (join 0) (one { queuedRec (runs + 1) with mapped := false, frees := 1 } rest) := by
  have h1 := one_call (clears := clears) (r := queuedRec runs) (ts := .number :: rest) (us := .handle :: rest) (.fromRaw 0) (by rcases hr with rfl | rfl <;> rfl) trivial _ still rfl
  have h2 := one_call (clears := clears) (r := queuedRec runs) (ts := .handle :: rest) (us := .ask :: rest) (.ask 0) (by rcases hr with rfl | rfl <;> rfl) trivial _ still rfl
  have h3 := one_call (clears := clears) (r := queuedRec runs) (ts := .ask :: rest) (us := .poll :: rest) (.look 0) (by rcases hr with rfl | rfl <;> rfl) trivial (queuedRec (runs + 1)) rfl rfl
  have h4 := one_call (clears := clears) (r := queuedRec (runs + 1)) (ts := .poll :: rest) (us := .idle :: rest) (.poll 0) (by rcases hr with rfl | rfl <;> rfl) rfl _ still rfl
  have h5 := one_call (clears := clears) (r := queuedRec (runs + 1)) (ts := .idle :: rest) (us := rest) (.free 0) (by rcases hr with rfl | rfl <;> rfl) trivial
    { queuedRec (runs + 1) with mapped := false, frees := 1 } rfl rfl
  exact .step (.step (.step (.step (.step .refl h1) h2) h3) h4) h5

theorem a_join_by_the_rules : ∃ w v, Steps exits begun [.make 0, .begin 0 .kept, .intoRaw 0] w ∧ Steps exits w (join 0) v ∧ (v.recs 0).frees = 1 ∧ (v.recs 0).runs = 1 :=
  ⟨_, _, made_queued, join_queued [] 0 (.inl rfl), rfl, rfl⟩

def copied (w : World) (n : Nat) : World := { w with toks := set w.toks n (.number :: w.toks n) }

theorem copied_one {r : Rec} : copied (one r [.number]) 0 = one r [.number, .number] := by simp [copied, one, set_twice, set_same]

theorem a_second_join_reads_a_record_that_is_gone : ∃ w v u, Steps exits begun [.make 0, .begin 0 .kept, .intoRaw 0] w ∧ Steps exits (copied w 0) (join 0) v ∧
    Steps exits v [.fromRaw 0, .ask 0] u ∧ (u.recs 0).mapped = false ∧ ∃ t, Step exits u [.look 0] (some 0) t := by
  have h1 := one_call (clears := exits) (r := { queuedRec 1 with mapped := false, frees := 1 }) (ts := [.number]) (us := [.handle]) (.fromRaw 0) rfl trivial _ still rfl
  have h2 := one_call (clears := exits) (r := { queuedRec 1 with mapped := false, frees := 1 }) (ts := [.handle]) (us := [.ask]) (.ask 0) rfl trivial _ still rfl
  exact ⟨_, _, _, made_queued, by rw [copied_one]; exact join_queued [.number] 0 (.inr rfl), .step (.step .refl h1) h2, rfl, _, .call (a := .look 0) rfl trivial⟩

theorem two_handles_of_one_number_run_the_fn_twice : ∃ w v, Steps exits begun [.make 0, .begin 0 .kept, .intoRaw 0] w ∧
    Steps exits (copied w 0) [.fromRaw 0, .fromRaw 0, .ask 0, .look 0, .ask 0, .look 0] v ∧ (v.recs 0).runs = 2 := by
  have h1 := one_call (clears := exits) (r := queuedRec 0) (ts := [.number, .number]) (us := [.handle, .number]) (.fromRaw 0) rfl trivial _ still rfl
  have h2 := one_call (clears := exits) (r := queuedRec 0) (ts := [.handle, .number]) (us := [.handle, .handle]) (.fromRaw 0) rfl trivial _ still rfl
  have h3 := one_call (clears := exits) (r := queuedRec 0) (ts := [.handle, .handle]) (us := [.ask, .handle]) (.ask 0) rfl trivial _ still rfl
  have h4 := one_call (clears := exits) (r := queuedRec 0) (ts := [.ask, .handle]) (us := [.poll, .handle]) (.look 0) rfl trivial (queuedRec 1) rfl rfl
  have h5 := one_call (clears := exits) (r := queuedRec 1) (ts := [.poll, .handle]) (us := [.ask, .poll]) (.ask 0) rfl trivial _ still rfl
  have h6 := one_call (clears := exits) (r := queuedRec 1) (ts := [.ask, .poll]) (us := [.poll, .poll]) (.look 0) rfl trivial (queuedRec 2) rfl rfl
  have run := Steps.step (.step (.step (.step (.step (.step .refl h1) h2) h3) h4) h5) h6
  exact ⟨_, _, made_queued, by rw [copied_one]; exact run, rfl⟩

theorem two_handles_of_one_number_free_the_record_twice : ∃ w v, Steps exits begun [.make 0, .begin 0 .kept, .intoRaw 0] w ∧
    Steps exits (copied w 0) (join 0 ++ join 0) v ∧ (v.recs 0).frees = 2 := by
  let r : Rec := { queuedRec 1 with mapped := false, frees := 1 }
  let r2 : Rec := { queuedRec 2 with mapped := false, frees := 1 }
  have h1 := one_call (clears := exits) (r := r) (ts := [.number]) (us := [.handle]) (.fromRaw 0) rfl trivial _ still rfl
  have h2 := one_call (clears := exits) (r := r) (ts := [.handle]) (us := [.ask]) (.ask 0) rfl trivial _ still rfl
  have h3 := one_call (clears := exits) (r := r) (ts := [.ask]) (us := [.poll]) (.look 0) rfl trivial r2 rfl rfl
  have h4 := one_call (clears := exits) (r := r2) (ts := [.poll]) (us := [.idle]) (.poll 0) rfl rfl _ still rfl
  have h5 := one_call (clears := exits) (r := r2) (ts := [.idle]) (us := []) (.free 0) rfl trivial { r2 with frees := 2 } rfl rfl
  exact ⟨_, _, made_queued, by rw [copied_one]; exact steps_append (join_queued [.number] 0 (.inr rfl)) (.step (.step (.step (.step (.step .refl h1) h2) h3) h4) h5), rfl⟩

def unwaited (w : World) (n : Nat) : World := { w with toks := set w.toks n [.idle] }

theorem a_free_before_the_word_is_0_takes_the_record_from_its_thread : ∃ w v u, Steps exits begun [.make 0, .begin 0 (.ran 7), .intoRaw 0] w ∧
    Steps exits (unwaited w 0) [.free 0] v ∧ (v.recs 0).word = 7 ∧ (v.recs 0).mapped = false ∧ Step exits v [] (some 0) u ∧ (u.recs 0).runs = 1 := by
  have e : unwaited (one (runningRec 7 .start 0) [.number]) 0 = one (runningRec 7 .start 0) [.idle] := by simp [unwaited, one, set_twice]
  have h1 := one_call (clears := exits) (r := runningRec 7 .start 0) (ts := [.idle]) (us := []) (.free 0) rfl trivial { runningRec 7 .start 0 with mapped := false, frees := 1 } rfl rfl
  exact ⟨_, _, _, made_running, by rw [e]; exact .step .refl h1, rfl, rfl, .enter (n := 0) rfl, rfl⟩

def early (b : Body) : Prop := b = .left ∨ b = .run

theorem a_kernel_that_clears_early_takes_the_record_from_its_thread : ¬ Kernel early ∧ ∃ w v, Steps early begun [.make 0, .begin 0 (.ran 7), .intoRaw 0] w ∧
    Steps early w (join 0) v ∧ (v.recs 0).mapped = false ∧ Step early v [] (some 0) v := by
  refine ⟨fun h => by simpa using h .run (.inr rfl), ?_⟩
  have h0 : Step early (one (runningRec 7 .start 0) [.number]) [] (some 0) (one (runningRec 7 .run 1) [.number]) := by
    have := Step.enter (clears := early) (w := one (runningRec 7 .start 0) [.number]) (n := 0) rfl
    rwa [show ({ one (runningRec 7 .start 0) [.number] with recs := _ } : World) = one (runningRec 7 .run 1) [.number] by simp [one, set_twice, set_same, runningRec]] at this
  have h1 : Step early (one (runningRec 7 .run 1) [.number]) [] (some 0) (one (runningRec 0 .run 1) [.number]) := by
    have := Step.clear (clears := early) (w := one (runningRec 7 .run 1) [.number]) (n := 0) (.inr rfl) (by decide)
    rwa [show ({ one (runningRec 7 .run 1) [.number] with recs := _ } : World) = one (runningRec 0 .run 1) [.number] by simp [one, set_twice, set_same, runningRec]] at this
  have h2 := one_call (clears := early) (r := runningRec 0 .run 1) (ts := [.number]) (us := [.handle]) (.fromRaw 0) rfl trivial _ still rfl
  have h3 := one_call (clears := early) (r := runningRec 0 .run 1) (ts := [.handle]) (us := [.ask]) (.ask 0) rfl trivial _ still rfl
  have h4 := one_call (clears := early) (r := runningRec 0 .run 1) (ts := [.ask]) (us := [.poll]) (.look 0) rfl trivial _ still rfl
  have h5 := one_call (clears := early) (r := runningRec 0 .run 1) (ts := [.poll]) (us := [.idle]) (.poll 0) rfl rfl _ still rfl
  have h6 := one_call (clears := early) (r := runningRec 0 .run 1) (ts := [.idle]) (us := []) (.free 0) rfl trivial { runningRec 0 .run 1 with mapped := false, frees := 1 } rfl rfl
  exact ⟨_, _, made_running, h0.quiet (h1.quiet (.step (.step (.step (.step (.step .refl h2) h3) h4) h5) h6)), rfl, .use (.inr rfl)⟩

theorem a_join_before_the_id_is_there_takes_the_record_from_its_thread : ∃ v u,
    Steps exits (one (runningRec 0 .start 0) [.number]) (join 0) v ∧ (v.recs 0).mapped = false ∧
      Step exits v [] (some 0) u ∧ (u.recs 0).runs = 1 := by
  have h1 := one_call (clears := exits) (r := runningRec 0 .start 0) (ts := [.number]) (us := [.handle]) (.fromRaw 0) rfl trivial _ still rfl
  have h2 := one_call (clears := exits) (r := runningRec 0 .start 0) (ts := [.handle]) (us := [.ask]) (.ask 0) rfl trivial _ still rfl
  have h3 := one_call (clears := exits) (r := runningRec 0 .start 0) (ts := [.ask]) (us := [.poll]) (.look 0) rfl trivial _ still rfl
  have h4 := one_call (clears := exits) (r := runningRec 0 .start 0) (ts := [.poll]) (us := [.idle]) (.poll 0) rfl rfl _ still rfl
  have h5 := one_call (clears := exits) (r := runningRec 0 .start 0) (ts := [.idle]) (us := []) (.free 0) rfl trivial { runningRec 0 .start 0 with mapped := false, frees := 1 } rfl rfl
  exact ⟨_, _, .step (.step (.step (.step (.step .refl h1) h2) h3) h4) h5, rfl, .enter (n := 0) rfl, rfl⟩

theorem the_id_is_there_by_the_rule_of_the_step {w : World} {n id : Nat} (h : (Api.begin n (.ran id)).ready w) :
    id ≠ 0 ∧ ((Api.begin n (.ran id)).does w.recs n).word = id := ⟨h.2.2, by simp [Api.does, set]⟩

end Core.Handles
