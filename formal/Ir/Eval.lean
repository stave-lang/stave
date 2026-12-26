import Ir.Run
set_option autoImplicit false

namespace Ir

abbrev Respond := Ask → List Val → Mem → Option (List UInt8 × List UInt8 × Mem)

inductive EvalRes
  | fin (tr : List Event) (e : End)
  | ask (tr : List Event) (o : Ask) (args : List Val) (m : Mem)
  | noChoice (tr : List Event) (s : State)
  | outOfFuel (tr : List Event) (s : State)

def evalAcc (F : Fixed) (M : Module) (choose : Nat → Choice) (resp : Nat → Respond) :
    Nat → Nat → State → List Event → EvalRes
  | 0, _, s, rev => .outOfFuel rev.reverse s
  | n + 1, k, s, rev =>
    match step F M (choose k) s with
    | .next s' => evalAcc F M choose resp n (k + 1) s' rev
    | .ask o as resume =>
      match resp k o as s.mem with
      | some (r, seen, m') =>
        evalAcc F M choose resp n (k + 1) (resume r m') (⟨o, as, r, seen⟩ :: rev)
      | none => .ask rev.reverse o as s.mem
    | .fin e => .fin rev.reverse e
    | .noChoice => .noChoice rev.reverse s

def eval (F : Fixed) (M : Module) (choose : Nat → Choice) (resp : Nat → Respond)
    (fuel : Nat) (s : State) : EvalRes :=
  evalAcc F M choose resp fuel 0 s []

def evalWith (F : Fixed) (M : Module) (c : Choice) (resp : Respond)
    (fuel : Nat) (s : State) : EvalRes :=
  eval F M (fun _ => c) (fun _ => resp) fuel s

def evalPure (F : Fixed) (M : Module) (c : Choice) (fuel : Nat) (s : State) : EvalRes :=
  eval F M (fun _ => c) (fun _ _ _ _ => none) fuel s

def RespOk (W : World) (resp : Nat → Respond) : Prop :=
  ∀ k o as m r seen m', resp k o as m = some (r, seen, m') → W.outside o as m r seen m'

private def shiftC (choose : Nat → Choice) (n : Nat) : Nat → Choice := fun k => choose (k + n)
private def shiftR (resp : Nat → Respond) (n : Nat) : Nat → Respond := fun k => resp (k + n)

private theorem shiftC_add (choose : Nat → Choice) (k d : Nat) :
    shiftC (shiftC choose k) d = shiftC choose (d + k) := by
  funext j; simp only [shiftC]; congr 1; omega

private theorem shiftR_add (resp : Nat → Respond) (k d : Nat) :
    shiftR (shiftR resp k) d = shiftR resp (d + k) := by
  funext j; simp only [shiftR]; congr 1; omega

private theorem evalAcc_shift {F : Fixed} {M : Module} (choose : Nat → Choice) (resp : Nat → Respond) :
    ∀ (n k : Nat) (s : State) (rev : List Event),
      evalAcc F M choose resp n k s rev = evalAcc F M (shiftC choose k) (shiftR resp k) n 0 s rev
  | 0, _, _, _ => rfl
  | n + 1, k, s, rev => by
    simp only [evalAcc, shiftC, shiftR, Nat.zero_add]
    cases step F M (choose k) s with
    | next s' =>
      dsimp only
      have ih1 := evalAcc_shift (F := F) (M := M) choose resp n (k + 1) s' rev
      have ih2 := evalAcc_shift (F := F) (M := M) (shiftC choose k) (shiftR resp k) n 1 s' rev
      rw [ih1, ih2, shiftC_add, shiftR_add, Nat.add_comm 1 k]
    | ask o as resume =>
      dsimp only
      cases resp k o as s.mem with
      | none => rfl
      | some p =>
        obtain ⟨r, seen, m'⟩ := p
        dsimp only
        have ih1 := evalAcc_shift (F := F) (M := M) choose resp n (k + 1) (resume r m') (⟨o, as, r, seen⟩ :: rev)
        have ih2 := evalAcc_shift (F := F) (M := M) (shiftC choose k) (shiftR resp k) n 1 (resume r m') (⟨o, as, r, seen⟩ :: rev)
        rw [ih1, ih2, shiftC_add, shiftR_add, Nat.add_comm 1 k]
    | fin _ => rfl
    | noChoice => rfl

theorem evalAcc_fin_sound {W : World} {M : Module} :
    ∀ {n k : Nat} {choose : Nat → Choice} {resp : Nat → Respond} {s : State} {rev tr : List Event} {e : End},
      RespOk W resp → evalAcc W.toFixed M choose resp n k s rev = .fin tr e →
      ∃ tr0, tr = rev.reverse ++ tr0 ∧ Ends W M s tr0 e
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, k, choose, resp, s, rev, tr, e, hr, h => by
    unfold evalAcc at h
    cases hs : step W.toFixed M (choose k) s with
    | next s' =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨tr0, htr, s1, c1, r1, f1⟩ := evalAcc_fin_sound hr h
      exact ⟨tr0, htr, s1, c1, by simpa using Runs.more (.silent hs) r1, f1⟩
    | ask o as resume =>
      rw [hs] at h
      dsimp only at h
      cases hq : resp k o as s.mem with
      | none => rw [hq] at h; cases h
      | some p =>
        obtain ⟨r, seen, m'⟩ := p
        rw [hq] at h
        dsimp only at h
        obtain ⟨tr0, htr, s1, c1, r1, f1⟩ := evalAcc_fin_sound hr h
        refine ⟨⟨o, as, r, seen⟩ :: tr0, ?_, s1, c1, ?_, f1⟩
        · simp [htr, List.reverse_cons, List.append_assoc]
        · exact .more (.outside hs (hr k o as s.mem r seen m' hq)) r1
    | fin e' =>
      rw [hs] at h
      dsimp only at h
      cases h
      exact ⟨[], by simp, s, choose k, .here s, hs⟩
    | noChoice => rw [hs] at h; cases h

theorem evalAcc_ask_sound {W : World} {M : Module} :
    ∀ {n k : Nat} {choose : Nat → Choice} {resp : Nat → Respond} {s : State} {rev tr : List Event}
      {o : Ask} {as : List Val} {m : Mem},
      RespOk W resp → evalAcc W.toFixed M choose resp n k s rev = .ask tr o as m →
      ∃ tr0, tr = rev.reverse ++ tr0 ∧ Asks W M s tr0 o as m
  | 0, _, _, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, k, choose, resp, s, rev, tr, o, as, m, hr, h => by
    unfold evalAcc at h
    cases hs : step W.toFixed M (choose k) s with
    | next s' =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨tr0, htr, s1, c1, q1, r1, f1, hm1⟩ := evalAcc_ask_sound hr h
      exact ⟨tr0, htr, s1, c1, q1, by simpa using Runs.more (.silent hs) r1, f1, hm1⟩
    | ask o' as' resume =>
      rw [hs] at h
      dsimp only at h
      cases hq : resp k o' as' s.mem with
      | none =>
        rw [hq] at h
        dsimp only at h
        cases h
        exact ⟨[], by simp, s, choose k, resume, .here s, hs, rfl⟩
      | some p =>
        obtain ⟨r, seen, m'⟩ := p
        rw [hq] at h
        dsimp only at h
        obtain ⟨tr0, htr, s1, c1, q1, r1, f1, hm1⟩ := evalAcc_ask_sound hr h
        refine ⟨⟨o', as', r, seen⟩ :: tr0, ?_, s1, c1, q1, ?_, f1, hm1⟩
        · simp [htr, List.reverse_cons, List.append_assoc]
        · exact .more (.outside hs (hr k o' as' s.mem r seen m' hq)) r1
    | fin _ => rw [hs] at h; cases h
    | noChoice => rw [hs] at h; cases h

theorem evalAcc_outOfFuel_sound {W : World} {M : Module} :
    ∀ {n k : Nat} {choose : Nat → Choice} {resp : Nat → Respond} {s s' : State} {rev tr : List Event},
      RespOk W resp → evalAcc W.toFixed M choose resp n k s rev = .outOfFuel tr s' →
      ∃ tr0, tr = rev.reverse ++ tr0 ∧ Runs W M s tr0 s'
  | 0, _, _, _, _, _, _, _, _, h => by cases h; exact ⟨[], by simp, .here _⟩
  | n + 1, k, choose, resp, s, s', rev, tr, hr, h => by
    unfold evalAcc at h
    cases hs : step W.toFixed M (choose k) s with
    | next s1 =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨tr0, htr, r1⟩ := evalAcc_outOfFuel_sound hr h
      exact ⟨tr0, htr, by simpa using Runs.more (.silent hs) r1⟩
    | ask o as resume =>
      rw [hs] at h
      dsimp only at h
      cases hq : resp k o as s.mem with
      | none => rw [hq] at h; cases h
      | some p =>
        obtain ⟨r, seen, m'⟩ := p
        rw [hq] at h
        dsimp only at h
        obtain ⟨tr0, htr, r1⟩ := evalAcc_outOfFuel_sound hr h
        refine ⟨⟨o, as, r, seen⟩ :: tr0, ?_, .more (.outside hs (hr k o as s.mem r seen m' hq)) r1⟩
        simp [htr, List.reverse_cons, List.append_assoc]
    | fin _ => rw [hs] at h; cases h
    | noChoice => rw [hs] at h; cases h

theorem evalAcc_noChoice_sound {W : World} {M : Module} :
    ∀ {n k : Nat} {choose : Nat → Choice} {resp : Nat → Respond} {s s' : State} {rev tr : List Event},
      RespOk W resp → evalAcc W.toFixed M choose resp n k s rev = .noChoice tr s' →
      ∃ tr0 c, tr = rev.reverse ++ tr0 ∧ Runs W M s tr0 s' ∧ step W.toFixed M c s' = .noChoice
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, k, choose, resp, s, s', rev, tr, hr, h => by
    unfold evalAcc at h
    cases hs : step W.toFixed M (choose k) s with
    | next s1 =>
      rw [hs] at h
      dsimp only at h
      obtain ⟨tr0, c, htr, r1, hnc⟩ := evalAcc_noChoice_sound hr h
      exact ⟨tr0, c, htr, by simpa using Runs.more (.silent hs) r1, hnc⟩
    | ask o as resume =>
      rw [hs] at h
      dsimp only at h
      cases hq : resp k o as s.mem with
      | none => rw [hq] at h; cases h
      | some p =>
        obtain ⟨r, seen, m'⟩ := p
        rw [hq] at h
        dsimp only at h
        obtain ⟨tr0, c, htr, r1, hnc⟩ := evalAcc_noChoice_sound hr h
        refine ⟨⟨o, as, r, seen⟩ :: tr0, c, ?_, .more (.outside hs (hr k o as s.mem r seen m' hq)) r1, hnc⟩
        simp [htr, List.reverse_cons, List.append_assoc]
    | fin _ => rw [hs] at h; cases h
    | noChoice =>
      rw [hs] at h
      dsimp only at h
      cases h
      exact ⟨[], choose k, by simp, .here s, hs⟩

theorem eval_fin_sound {W : World} {M : Module} {choose : Nat → Choice} {resp : Nat → Respond}
    {fuel : Nat} {s : State} {tr : List Event} {e : End}
    (hr : RespOk W resp) (h : eval W.toFixed M choose resp fuel s = .fin tr e) :
    Ends W M s tr e := by
  obtain ⟨tr0, htr, he⟩ := evalAcc_fin_sound hr h
  simpa [htr] using he

theorem eval_ask_sound {W : World} {M : Module} {choose : Nat → Choice} {resp : Nat → Respond}
    {fuel : Nat} {s : State} {tr : List Event} {o : Ask} {as : List Val} {m : Mem}
    (hr : RespOk W resp) (h : eval W.toFixed M choose resp fuel s = .ask tr o as m) :
    Asks W M s tr o as m := by
  obtain ⟨tr0, htr, ha⟩ := evalAcc_ask_sound hr h
  simpa [htr] using ha

theorem eval_outOfFuel_sound {W : World} {M : Module} {choose : Nat → Choice} {resp : Nat → Respond}
    {fuel : Nat} {s s' : State} {tr : List Event}
    (hr : RespOk W resp) (h : eval W.toFixed M choose resp fuel s = .outOfFuel tr s') :
    Runs W M s tr s' := by
  obtain ⟨tr0, htr, hrun⟩ := evalAcc_outOfFuel_sound hr h
  simpa [htr] using hrun

theorem eval_noChoice_sound {W : World} {M : Module} {choose : Nat → Choice} {resp : Nat → Respond}
    {fuel : Nat} {s s' : State} {tr : List Event}
    (hr : RespOk W resp) (h : eval W.toFixed M choose resp fuel s = .noChoice tr s') :
    ∃ c, Runs W M s tr s' ∧ step W.toFixed M c s' = .noChoice := by
  obtain ⟨tr0, c, htr, hrun, hnc⟩ := evalAcc_noChoice_sound hr h
  exact ⟨c, by simpa [htr] using hrun, hnc⟩

private def consC (c : Choice) (cs : Nat → Choice) : Nat → Choice
  | 0 => c
  | k + 1 => cs k

private def consR (r : Respond) (rs : Nat → Respond) : Nat → Respond
  | 0 => r
  | k + 1 => rs k

private theorem evalAcc_runs_complete {W : World} {M : Module} {s s' : State} {tr : List Event}
    (h : Runs W M s tr s') :
    ∀ rev, ∃ choose resp fuel, RespOk W resp ∧
      evalAcc W.toFixed M choose resp fuel 0 s rev = .outOfFuel (rev.reverse ++ tr) s' := by
  induction h with
  | here s =>
    intro rev
    refine ⟨fun _ => ⟨false, [], fun _ => 0⟩, fun _ _ _ _ => none, 0, ?_, by simp [evalAcc]⟩
    intro _ _ _ _ _ _ _ h
    cases h
  | @more s tr1 s1 tr2 s2 hstep hrest ih =>
    intro rev
    cases hstep with
    | @silent c _ _ hs =>
      obtain ⟨ch, rp, n, hrp, he⟩ := ih rev
      refine ⟨consC c ch, consR (fun _ _ _ => none) rp, n + 1, ?_, ?_⟩
      · intro k o as m r seen m' hq
        cases k with
        | zero => cases hq
        | succ k => exact hrp k o as m r seen m' hq
      · simp only [evalAcc, consC, hs]
        rw [evalAcc_shift]
        have hc : shiftC (consC c ch) 1 = ch := rfl
        have hrr : shiftR (consR (fun _ _ _ => none) rp) 1 = rp := rfl
        rw [hc, hrr, he]
        simp
    | @outside c _ o as resume r seen m' hs hout =>
      obtain ⟨ch, rp, n, hrp, he⟩ := ih (⟨o, as, r, seen⟩ :: rev)
      let r0 : Respond := fun o' as' m'' =>
        @ite _ (o' = o ∧ as' = as ∧ m'' = s.mem) (Classical.propDecidable _) (some (r, seen, m')) none
      refine ⟨consC c ch, consR r0 rp, n + 1, ?_, ?_⟩
      · intro k o' as' m'' r' seen' m''' hq
        cases k with
        | zero =>
          simp only [consR, r0] at hq
          split at hq
          · rename_i heq
            cases hq
            obtain ⟨rfl, rfl, rfl⟩ := heq
            exact hout
          · cases hq
        | succ k => exact hrp k o' as' m'' r' seen' m''' hq
      · have hr0 : r0 o as s.mem = some (r, seen, m') := by simp [r0]
        simp only [evalAcc, consC, consR, hs, hr0]
        rw [evalAcc_shift]
        have hc : shiftC (consC c ch) 1 = ch := rfl
        have hrr : shiftR (consR r0 rp) 1 = rp := rfl
        rw [hc, hrr, he]
        simp [List.reverse_cons, List.append_assoc]

private theorem evalAcc_prefix_complete {W : World} {M : Module} {s s' : State} {tr : List Event}
    (h : Runs W M s tr s') (chLast : Choice) (respLast : Respond)
    (hrLast : ∀ o as m r seen m', respLast o as m = some (r, seen, m') → W.outside o as m r seen m')
    (res : List Event → EvalRes)
    (hstep : ∀ rev, evalAcc W.toFixed M (fun _ => chLast) (fun _ => respLast) 1 0 s' rev = res rev)
    (hres : ∀ rev e, res (e :: rev) = match res rev with
      | .fin tr' end_ => .fin (tr' ++ [e]) end_
      | .ask tr' o as m => .ask (tr' ++ [e]) o as m
      | .noChoice tr' st => .noChoice (tr' ++ [e]) st
      | .outOfFuel tr' st => .outOfFuel (tr' ++ [e]) st) :
    ∀ rev, ∃ choose resp fuel, RespOk W resp ∧
      evalAcc W.toFixed M choose resp fuel 0 s rev =
        match res rev with
        | .fin tr' end_ => .fin (tr' ++ tr) end_
        | .ask tr' o as m => .ask (tr' ++ tr) o as m
        | .noChoice tr' st => .noChoice (tr' ++ tr) st
        | .outOfFuel tr' st => .outOfFuel (tr' ++ tr) st := by
  induction h with
  | here _ =>
    intro rev
    refine ⟨fun _ => chLast, fun _ => respLast, 1, fun _ => hrLast, ?_⟩
    rw [hstep rev]
    cases res rev <;> simp
  | @more s tr1 s1 tr2 s2 hs hrest ih =>
    intro rev
    cases hs with
    | @silent c _ _ hs =>
      obtain ⟨ch, rp, n, hrp, he⟩ := ih hstep rev
      refine ⟨consC c ch, consR (fun _ _ _ => none) rp, n + 1, ?_, ?_⟩
      · intro k o as m r seen m' hq
        cases k with
        | zero => cases hq
        | succ k => exact hrp k o as m r seen m' hq
      · simp only [evalAcc, consC, hs]
        rw [evalAcc_shift]
        have hc : shiftC (consC c ch) 1 = ch := rfl
        have hrr : shiftR (consR (fun _ _ _ => none) rp) 1 = rp := rfl
        rw [hc, hrr, he]
        cases res rev <;> simp
    | @outside c _ o as resume r seen m' hs hout =>
      obtain ⟨ch, rp, n, hrp, he⟩ := ih hstep (⟨o, as, r, seen⟩ :: rev)
      let r0 : Respond := fun o' as' m'' =>
        @ite _ (o' = o ∧ as' = as ∧ m'' = s.mem) (Classical.propDecidable _) (some (r, seen, m')) none
      refine ⟨consC c ch, consR r0 rp, n + 1, ?_, ?_⟩
      · intro k o' as' m'' r' seen' m''' hq
        cases k with
        | zero =>
          simp only [consR, r0] at hq
          split at hq
          · rename_i heq
            cases hq
            obtain ⟨rfl, rfl, rfl⟩ := heq
            exact hout
          · cases hq
        | succ k => exact hrp k o' as' m'' r' seen' m''' hq
      · have hr0 : r0 o as s.mem = some (r, seen, m') := by simp [r0]
        simp only [evalAcc, consC, consR, hs, hr0]
        rw [evalAcc_shift]
        have hc : shiftC (consC c ch) 1 = ch := rfl
        have hrr : shiftR (consR r0 rp) 1 = rp := rfl
        rw [hc, hrr, he, hres rev ⟨o, as, r, seen⟩]
        cases res rev <;> simp [List.append_assoc]

theorem eval_runs_complete {W : World} {M : Module} {s s' : State} {tr : List Event}
    (h : Runs W M s tr s') :
    ∃ choose resp fuel, RespOk W resp ∧ eval W.toFixed M choose resp fuel s = .outOfFuel tr s' := by
  obtain ⟨choose, resp, fuel, hr, he⟩ := evalAcc_runs_complete h []
  exact ⟨choose, resp, fuel, hr, by simpa [eval] using he⟩

theorem eval_fin_complete {W : World} {M : Module} {s : State} {tr : List Event} {e : End}
    (h : Ends W M s tr e) :
    ∃ choose resp fuel, RespOk W resp ∧ eval W.toFixed M choose resp fuel s = .fin tr e := by
  obtain ⟨s', c, hr, hs⟩ := h
  obtain ⟨choose, resp, fuel, hok, he⟩ := evalAcc_prefix_complete hr c (fun _ _ _ => none)
    (fun _ _ _ _ _ _ h => by cases h)
    (fun rev => .fin rev.reverse e)
    (fun rev => by simp [evalAcc, hs])
    (fun rev ev => by simp [List.reverse_cons])
    []
  exact ⟨choose, resp, fuel, hok, by simpa [eval] using he⟩

theorem eval_ask_complete {W : World} {M : Module} {s : State} {tr : List Event}
    {o : Ask} {as : List Val} {m : Mem}
    (h : Asks W M s tr o as m) :
    ∃ choose resp fuel, RespOk W resp ∧ eval W.toFixed M choose resp fuel s = .ask tr o as m := by
  obtain ⟨s', c, resume, hr, hs, hm⟩ := h
  obtain ⟨choose, resp, fuel, hok, he⟩ := evalAcc_prefix_complete hr c (fun _ _ _ => none)
    (fun _ _ _ _ _ _ h => by cases h)
    (fun rev => .ask rev.reverse o as m)
    (fun rev => by simp [evalAcc, hs, hm])
    (fun rev ev => by simp [List.reverse_cons])
    []
  exact ⟨choose, resp, fuel, hok, by simpa [eval] using he⟩

theorem eval_noChoice_complete {W : World} {M : Module} {s s' : State} {tr : List Event} {c : Choice}
    (hr : Runs W M s tr s') (hnc : step W.toFixed M c s' = .noChoice) :
    ∃ choose resp fuel, RespOk W resp ∧ eval W.toFixed M choose resp fuel s = .noChoice tr s' := by
  obtain ⟨choose, resp, fuel, hok, he⟩ := evalAcc_prefix_complete hr c (fun _ _ _ => none)
    (fun _ _ _ _ _ _ h => by cases h)
    (fun rev => .noChoice rev.reverse s')
    (fun rev => by simp [evalAcc, hnc])
    (fun rev ev => by simp [List.reverse_cons])
    []
  exact ⟨choose, resp, fuel, hok, by simpa [eval] using he⟩

private theorem evalAcc_mono {F : Fixed} {M : Module} {choose : Nat → Choice} {resp : Nat → Respond} :
    ∀ {n n' k : Nat} {s : State} {rev : List Event}, n ≤ n' →
      (∀ tr s', evalAcc F M choose resp n k s rev ≠ .outOfFuel tr s') →
      evalAcc F M choose resp n' k s rev = evalAcc F M choose resp n k s rev
  | 0, _, _, _, _, _, hne => absurd rfl (hne _ _)
  | n + 1, 0, _, _, _, hle, _ => absurd hle (by omega)
  | n + 1, n' + 1, k, s, rev, hle, hne => by
    unfold evalAcc at hne ⊢
    cases hs : step F M (choose k) s with
    | next s' =>
      dsimp only
      exact evalAcc_mono (by omega) fun tr s'' => by
        have := hne tr s''; rw [hs] at this; exact this
    | ask o as resume =>
      dsimp only
      cases hq : resp k o as s.mem with
      | none => rfl
      | some p =>
        obtain ⟨r, seen, m'⟩ := p
        dsimp only
        exact evalAcc_mono (by omega) fun tr s'' => by
          have := hne tr s''; rw [hs] at this; dsimp only at this; rw [hq] at this; exact this
    | fin _ => rfl
    | noChoice => rfl

theorem eval_mono {F : Fixed} {M : Module} {choose : Nat → Choice} {resp : Nat → Respond}
    {n n' : Nat} {s : State} (hle : n ≤ n')
    (hne : ∀ tr s', eval F M choose resp n s ≠ .outOfFuel tr s') :
    eval F M choose resp n' s = eval F M choose resp n s :=
  evalAcc_mono hle hne

end Ir
