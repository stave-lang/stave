import Calls.Rewrite

open Checked Model

namespace Calls

structure Fit (M : Module) (X : Nat → Pact) (P : Prog) (σ₀ : Env) (cs js qs : List Nat) : Prop where
  quiet : ∀ q ∈ cs, Quiet P (Keeps X) σ₀ q
  taken : Taken P (Keeps X) σ₀ js
  meet : CallsMeet M X P σ₀ qs

structure Table (M : Module) (fs : List Fn) : Prop where
  same : ∀ g, g < M.fns.length → (fs[g]?).map (·.known) = (M.fns[g]?).map (·.known)
  shifted : ∀ g, g < M.fns.length → (fs[M.fns.length + g]?).map (·.known) = (M.fns[g]?).map (·.known)

def Sends (M : Module) (X : Nat → Pact) (g g' : Nat) (ys : List Val) : Prop :=
  g < M.fns.length ∧ (g' = g ∨ (g' = M.fns.length + g ∧ (progAt M g).isSome ∧ (X g).pre (ys.map seen)))

theorem Sends.either {M : Module} {X : Nat → Pact} {g g' : Nat} {ys : List Val} (h : Sends M X g g' ys) :
    g' = g ∨ g' = M.fns.length + g := h.2.imp id And.left

def SemMatch (M : Module) (X : Nat → Pact) (r r' : R) : Prop :=
  ((∀ g ys, r ≠ .call g ys) ∧ r' = r) ∨ ∃ g g' ys, r = .call g ys ∧ r' = .call g' ys ∧ Sends M X g g' ys

theorem SemMatch.of_not_call {M : Module} {X : Nat → Pact} {r r' : R} (h : SemMatch M X r r')
    (hn : ∀ g ys, r ≠ .call g ys) : r' = r := by
  rcases h with ⟨_, h⟩ | ⟨g, _, ys, h, _⟩
  · exact h
  · exact absurd h (hn g ys)

theorem SemMatch.back_not_call {M : Module} {X : Nat → Pact} {r r' : R} (h : SemMatch M X r r')
    (hn : ∀ g ys, r' ≠ .call g ys) : ∀ g ys, r ≠ .call g ys := by
  rcases h with ⟨h, _⟩ | ⟨_, g', ys, _, h, _⟩
  · exact h
  · exact absurd h (hn g' ys)

section
variable {M : Module} {X : Nat → Pact} {fn : Fn} {bs : List Block} {fs : List Fn} {body : Option (List Block)}
  {cs js qs : List Nat} {σ₀ σ : Env} {b j : Nat} {B : Block} {I : Inst}

theorem swap_cases (hf : Fit M X ⟨M, fn, bs⟩ σ₀ cs js qs) (hr : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b j σ))
    (hB : bs[b]? = some B) (hI : B.insts[j]? = some I) :
    swapInst M.fns.length bs cs qs b j I = I ∨
    (swapInst M.fns.length bs cs qs b j I = nopOf I ∧ ∀ xs, evalArgs fn σ I.args = some xs → instSem M fn I xs = .unit) ∨
    (∃ g rest, I.op = .call ∧ I.args = .func g :: rest ∧
      swapInst M.fns.length bs cs qs b j I = { I with args := .func (M.fns.length + g) :: rest } ∧
      (progAt M g).isSome ∧ ∀ ys, evalArgs fn σ rest = some ys → (X g).pre (ys.map seen)) := by
  unfold swapInst
  by_cases h1 : delSite bs cs b j = true
  · right; left
    refine ⟨?_, ?_⟩
    · simp [h1, toUnchecked_nop]
    · intro xs hx
      obtain ⟨q, hq, hfl⟩ := delSite_flat (P := ⟨M, fn, bs⟩) hB hI h1
      exact hf.quiet q hq b j I σ xs hfl hr hx
  · by_cases h2 : delSite bs qs b j = true
    · right; right
      obtain ⟨q, hq, hfl⟩ := delSite_flat (P := ⟨M, fn, bs⟩) hB hI h2
      obtain ⟨g, rest, hop, hargs, hs, hpre⟩ := hf.meet q hq b j I σ hfl hr
      refine ⟨g, rest, hop, hargs, ?_, hs, hpre⟩
      simp [h1, h2, toUnchecked_call hop hargs]
    · left; simp [h1, h2]

theorem head_named (hn : ∀ v x, σ v = some x → Named M.fns.length x)
    (hc : ∀ h rest, I.args = .func h :: rest → h < M.fns.length) {g : Nat} {ys : List Val}
    (hx : evalArgs fn σ I.args = some (.fn g :: ys)) : g < M.fns.length := by
  cases ha : I.args with
  | nil => rw [ha] at hx; have := evalArgs_nil hx; cases this
  | cons o rest =>
    rw [ha] at hx
    obtain ⟨x, zs, e, h1, _⟩ := evalArgs_cons hx
    cases e
    cases o with
    | val v => exact hn v _ h1 g rfl
    | func h => simp only [evalO, Option.some.injEq, Val.fn.injEq] at h1; subst h1; exact hc h rest ha
    | const c =>
      simp only [evalO] at h1
      split at h1 <;> cases h1
    | str _ => cases h1
    | type => cases h1

theorem call_known {g g' : Nat} {ys : List Val} (hop : I.op = .call) {I' : Inst} (hop' : I'.op = .call)
    (hk : (fs[g']?).map (·.known) = (M.fns[g]?).map (·.known)) (hs : Sends M X g g' ys) :
    SemMatch M X (instSem M fn I (.fn g :: ys)) (instSem { M with fns := fs } { fn with body := body } I' (.fn g' :: ys)) := by
  rw [instSem_call_fn hop, instSem_call_fn hop']
  have hlt := hs.1
  cases h1 : M.fns[g]? with
  | none => rw [List.getElem?_eq_none_iff] at h1; omega
  | some gf =>
    show SemMatch M X _ (match fs[g']? with | some gf => _ | none => _)
    rw [h1] at hk
    cases h2 : fs[g']? with
    | none => rw [h2] at hk; cases hk
    | some gf' =>
      rw [h2] at hk
      simp only [Option.map_some, Option.some.injEq] at hk
      simp only [hk]
      cases hc : gf.known.contractFailed with
      | true => exact .inl ⟨fun _ _ e => (by simp at e), rfl⟩
      | false => exact .inr ⟨g, g', ys, by simp, by simp, hs⟩

theorem inst_match (ht : Table M fs) (hf : Fit M X ⟨M, fn, bs⟩ σ₀ cs js qs)
    (hr : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b j σ)) (hn : ∀ v x, σ v = some x → Named M.fns.length x)
    (hB : bs[b]? = some B) (hI : B.insts[j]? = some I) (hc : ∀ h rest, I.args = .func h :: rest → h < M.fns.length)
    {xs : List Val} (hx : evalArgs fn σ I.args = some xs) :
    ∃ xs', evalArgs fn σ (swapInst M.fns.length bs cs qs b j I).args = some xs' ∧
      SemMatch M X (instSem M fn I xs)
        (instSem { M with fns := fs } { fn with body := body } (swapInst M.fns.length bs cs qs b j I) xs') := by
  rcases swap_cases hf hr hB hI with e | ⟨e, hu⟩ | ⟨g, rest, hop, hargs, e, hs, hpre⟩
  · rw [e]
    refine ⟨xs, hx, ?_⟩
    by_cases hop : I.op = .call
    · by_cases hh : ∃ g ys, xs = .fn g :: ys
      · obtain ⟨g, ys, rfl⟩ := hh
        have hg := head_named hn hc hx
        exact call_known hop hop (ht.same g hg) ⟨hg, .inl rfl⟩
      · have hh' : ∀ g ys, xs ≠ .fn g :: ys := fun g ys e => hh ⟨g, ys, e⟩
        rw [instSem_call_other hop hh', instSem_call_other hop hh']
        exact .inl ⟨fun _ _ e => (by cases e), rfl⟩
    · exact .inl ⟨fun g ys e => hop (instSem_call_inv e).1, copy_instSem hop⟩
  · rw [e, hu xs hx]
    exact ⟨xs, hx, .inl ⟨fun _ _ e => (by cases e), instSem_nopOf _ _ _ _⟩⟩
  · rw [e]
    rw [hargs] at hx
    obtain ⟨x, ys, rfl, h1, h2⟩ := evalArgs_cons hx
    cases h1
    have hg := hc g rest hargs
    refine ⟨.fn (M.fns.length + g) :: ys, ?_, ?_⟩
    · unfold evalArgs at h2 ⊢
      rw [List.mapM_cons, h2]; rfl
    · exact call_known hop (I' := { I with args := .func (M.fns.length + g) :: rest }) hop (ht.shifted g hg)
        ⟨hg, .inr ⟨rfl, hs, hpre ys h2⟩⟩

theorem args_back (hf : Fit M X ⟨M, fn, bs⟩ σ₀ cs js qs) (hr : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b j σ))
    (hB : bs[b]? = some B) (hI : B.insts[j]? = some I) {xs' : List Val}
    (hx : evalArgs fn σ (swapInst M.fns.length bs cs qs b j I).args = some xs') :
    ∃ xs, evalArgs fn σ I.args = some xs := by
  rcases swap_cases hf hr hB hI with e | ⟨e, _⟩ | ⟨g, rest, _, hargs, e, _⟩
  · rw [e] at hx; exact ⟨xs', hx⟩
  · rw [e] at hx; exact ⟨xs', hx⟩
  · rw [e] at hx
    obtain ⟨_, ys, _, _, h2⟩ := evalArgs_cons hx
    refine ⟨.fn g :: ys, ?_⟩
    unfold evalArgs at h2 ⊢
    rw [hargs, List.mapM_cons, h2]; rfl

theorem inst_match_back (ht : Table M fs) (hf : Fit M X ⟨M, fn, bs⟩ σ₀ cs js qs)
    (hr : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b j σ)) (hn : ∀ v x, σ v = some x → Named M.fns.length x)
    (hB : bs[b]? = some B) (hI : B.insts[j]? = some I) (hc : ∀ h rest, I.args = .func h :: rest → h < M.fns.length)
    {xs' : List Val} (hx : evalArgs fn σ (swapInst M.fns.length bs cs qs b j I).args = some xs') :
    ∃ xs, evalArgs fn σ I.args = some xs ∧
      SemMatch M X (instSem M fn I xs)
        (instSem { M with fns := fs } { fn with body := body } (swapInst M.fns.length bs cs qs b j I) xs') := by
  obtain ⟨xs, h1⟩ := args_back hf hr hB hI hx
  obtain ⟨zs, h2, h3⟩ := inst_match (body := body) ht hf hr hn hB hI hc h1
  rw [hx] at h2; cases h2
  exact ⟨xs, h1, h3⟩

theorem swap_other (hf : Fit M X ⟨M, fn, bs⟩ σ₀ cs js qs) (hr : XReach ⟨M, fn, bs⟩ (Keeps X) σ₀ (.run b j σ))
    (hB : bs[b]? = some B) (hI : B.insts[j]? = some I) {xs : List Val} (hx : evalArgs fn σ I.args = some xs) {t : Nat}
    (h : I.op = .other t ∨ (swapInst M.fns.length bs cs qs b j I).op = .other t) :
    swapInst M.fns.length bs cs qs b j I = I := by
  rcases swap_cases hf hr hB hI with e | ⟨e, hu⟩ | ⟨g, rest, hop, _, e, _⟩
  · exact e
  · rcases h with h | h
    · have := hu xs hx; rw [instSem_other h] at this; cases this
    · rw [e] at h; cases h
  · rcases h with h | h
    · rw [hop] at h; cases h
    · rw [e] at h; rw [hop] at h; cases h

end

end Calls
