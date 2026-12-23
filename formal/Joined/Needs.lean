import Calls
import Linear

open Checked Model Calls Linear

namespace Joined

theorem xreach_mono {P : Prog} {C D : CallRel} {σ₀ : Env} {s : St} (h : ∀ g ys v, C g ys v → D g ys v)
    (hr : XReach P C σ₀ s) : XReach P D σ₀ s := by
  induction hr with
  | init => exact .init
  | step _ hs ih =>
    refine .step ih ⟨?_, hs.2⟩
    cases hs.1 with
    | inst hB hI hx hst =>
      refine .inst hB hI hx ?_
      cases hst with
      | val h1 h2 h3 => exact .val h1 h2 h3
      | unit h1 h2 => exact .unit h1 h2
      | trap h1 => exact .trap h1
      | anyVal h1 h2 h3 => exact .anyVal h1 h2 h3
      | anyUnit h1 h2 => exact .anyUnit h1 h2
      | anyTrap h1 => exact .anyTrap h1
      | callVal h1 h2 h3 h4 => exact .callVal h1 (h _ _ _ h2) h3 h4
      | callUnit h1 h2 h3 => exact .callUnit h1 (h _ _ _ h2) h3
      | callTrap h1 => exact .callTrap h1
    | br hB ht hj => exact .br hB ht hj
    | cbrT hB ht hc hj => exact .cbrT hB ht hc hj
    | cbrF hB ht hc hj => exact .cbrF hB ht hc hj
    | sw hB ht hm hj => exact .sw hB ht hm hj
    | ret hB ht hv => exact .ret hB ht hv

def meet (A B : Nat → Pact) : Nat → Pact := fun g =>
  { pre := fun ys => (A g).pre ys ∧ (B g).pre ys, post := fun ys v => (A g).post ys v ∧ (B g).post ys v }

theorem vetted_meet {n : Nat} {M : Module} {A B : Nat → Pact} (hA : Vetted n M A) (hB : Vetted n M B) :
    Vetted n M (meet A B) where
  calls := fun g P args σ₀ b j σ h ys hP h₀ hpre hr hn hs =>
    ⟨hA.calls g P args σ₀ b j σ h ys hP h₀ hpre.1 (xreach_mono (fun _ _ _ h => h.1) hr) hn hs,
      hB.calls g P args σ₀ b j σ h ys hP h₀ hpre.2 (xreach_mono (fun _ _ _ h => h.2) hr) hn hs⟩
  post := fun g P args σ₀ v hP h₀ hpre hr =>
    ⟨hA.post g P args σ₀ v hP h₀ hpre.1 (xreach_mono (fun _ _ _ h => h.1) hr),
      hB.post g P args σ₀ v hP h₀ hpre.2 (xreach_mono (fun _ _ _ h => h.2) hr)⟩

section
variable {m : Level} {P : Prog} {S : Promises} {c : Cert} {C : CallRel}

def listsNeeds (P : Prog) (S : Promises) (c : Cert) : Bool :=
  (flat P.bs).all (fun s => match s.2.2.op, s.2.2.args with
    | .call, .func g :: _ => decide ((S g).needs = []) ||
        (((c.blocks[s.1]?).map (·.proved)).getD []).any (fun k => decide (k.place = s.2.1))
    | .other t, _ => decide (t ≠ CALL_IND)
    | _, _ => true)

theorem needs_met (hC : Promised S C) {args : List Val} {σ₀ : Env} (h : (acceptAt m P S c).val = true)
    (hl : listsNeeds P S c = true) (h₀ : Init P args σ₀) (hpre : RowsHold σ₀ c.pre) {b j : Nat} {B : Block} {I : Inst}
    {σ : Env} (hB : P.bs[b]? = some B) (hI : B.insts[j]? = some I) (hr : LReach m P C σ₀ (.run b j σ)) {g : Nat}
    {rest : List Opnd} {ys : List Val} (hop : I.op = .call) (hargs : I.args = .func g :: rest)
    (hys : evalArgs P.fn σ rest = some ys) : Asked S g ys := by
  have hthis := List.all_eq_true.mp hl _ (mem_flat hB hI)
  simp only [hop, hargs, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hthis
  rcases hthis with hn | ⟨s, hs, e⟩
  · intro r hr; rw [hn] at hr; cases hr
  · subst e
    have ha := accepted h
    have hg := good_reach hC ha h₀ hpre hr
    cases hk : c.blocks[b]? with
    | none => rw [hk] at hs; cases hs
    | some k =>
      rw [hk] at hs
      have hV := viewsOf_get (m := m) (S := S) hB hk
      exact (stepOk_sound (ha.steps b _ hV s hs) (by rw [(before_all hV hB).2]; exact hI) hg.typed
        (hg.facts hC ha hV (Nat.le_refl _))).asked g rest ys hop hargs hys

end

theorem no_value_call {P : Prog} {f : Frame} {g : Nat} {ys : List Val} (h : ∀ s ∈ flat P.bs, s.2.2.op ≠ .other CALL_IND) :
    ¬ ValueCallAt P f g ys := fun ⟨_, _, _, hB, hI, hop, _⟩ => h _ (mem_flat hB hI) hop

theorem call_shape {P : Prog} {f : Frame} {g : Nat} {ys : List Val} (h : CallAt P f g ys) :
    ∃ B I rest, P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧ I.op = .call ∧
      evalArgs P.fn f.env I.args = some (.fn g :: ys) ∧ I.args.tail = rest := by
  obtain ⟨B, I, xs, hB, hI, hx, hs⟩ := h
  obtain ⟨hop, rfl, _⟩ := instSem_call_inv hs
  exact ⟨B, I, _, hB, hI, hop, hx, rfl⟩

def namesCallees (P : Prog) : Bool := (flat P.bs).all (fun s => match s.2.2.op, s.2.2.args with
  | .call, .func _ :: _ => true
  | .call, _ => false
  | _, _ => true)

theorem call_named {P : Prog} (hn : namesCallees P = true) {f : Frame} {g : Nat} {ys : List Val} (h : CallAt P f g ys) :
    ∃ B I rest, P.bs[f.blk]? = some B ∧ B.insts[f.ix]? = some I ∧ I.op = .call ∧ I.args = .func g :: rest ∧
      evalArgs P.fn f.env rest = some ys := by
  obtain ⟨B, I, _, hB, hI, hop, hx, _⟩ := call_shape h
  have := List.all_eq_true.mp hn _ (mem_flat hB hI)
  simp only [hop] at this
  split at this
  · rename_i k rest _ ha
    obtain ⟨x, ws, e, h1, h2⟩ := evalArgs_cons (by rw [ha] at hx; exact hx)
    cases e
    simp only [evalO, Option.some.injEq, Val.fn.injEq] at h1
    subst h1
    exact ⟨B, I, rest, hB, hI, hop, ha, h2⟩
  · cases this
  · rename_i hno _; exact (hno rfl).elim

def Cleared (book : Nat → Option (Prog × Cert)) (m : Level) (g : Nat) (P : Prog) : Prop :=
  ∃ c, book g = some (P, c) ∧ (acceptAt m P (promisesOf book) c).val = true ∧
    listsNeeds P (promisesOf book) c = true ∧ namesCallees P = true

theorem pactsOf_some {book : Nat → Option (Prog × Cert)} {g : Nat} {P : Prog} {c : Cert} (h : book g = some (P, c)) :
    pactsOf book g = c.contract P := by unfold pactsOf; rw [h]

theorem book_vetted {n : Nat} {M : Module} {m : Level} {book : Nat → Option (Prog × Cert)}
    (h : ∀ g P, progAt M g = some P → Cleared book m g P) : Vetted n M (pactsOf book) where
  calls := fun g P args σ₀ b j σ k ys hP h₀ hpre hr _ hs => by
    obtain ⟨c, hb, hacc, hl, hc⟩ := h g P hP
    rw [pactsOf_some hb] at hpre
    rcases hs with hs | hs
    · obtain ⟨B, I, rest, hB, hI, hop, hargs, hys⟩ := call_named hc hs
      have hA := book_agreed book
      exact hA.demanded k ys (needs_met hA.promised hacc hl h₀ ((pre_rows (accepted hacc) h₀).mp hpre) hB hI
        (lreach_of hr) hop hargs hys)
    · refine absurd hs (no_value_call (fun s hs e => ?_))
      have := List.all_eq_true.mp hl s hs
      simp [e] at this
  post := fun g P args σ₀ v hP h₀ _ hr => by
    obtain ⟨c, hb, hacc, _, _⟩ := h g P hP
    rw [pactsOf_some hb]
    exact contract_post hacc (book_agreed book) h₀ (lreach_of hr)

def Paired (size : Nat → Nat) (ys : List Val) (p : Nat × Nat) : Prop :=
  ∃ h : Nat, ys[p.1]? = some (.int h) ∧ ys[p.2]? = some (.slice (size h))

def hands (size : Nat → Nat) (pairs : Nat → List (Nat × Nat)) : Nat → Pact := fun g =>
  { pre := fun ys => ∀ p ∈ pairs g, Paired size ys p }

def still (P : Prog) (v : Nat) : Bool :=
  (flat P.bs).all (fun s => decide (s.2.2.res ≠ some v)) && P.bs.zipIdx.all (fun B => decide (B.2 = 0) || !B.1.params.contains v)

def carries (pairs : Nat → List (Nat × Nat)) (g : Nat) (P : Prog) : Bool :=
  decide ((blockAt P.bs 0).params.Nodup) && (edgesOf P.bs).all (fun e => decide (e.target ≠ 0)) &&
  (flat P.bs).all (fun s => match s.2.2.op, s.2.2.args with
    | .call, .func k :: rest => (pairs k).all (fun p => (pairs g).any (fun q =>
        match (blockAt P.bs 0).params[q.1]?, (blockAt P.bs 0).params[q.2]? with
        | some u, some v => still P u && still P v && decide (rest[p.1]? = some (.val u)) && decide (rest[p.2]? = some (.val v))
        | _, _ => false))
    | .call, _ => false
    | .other t, _ => decide (t ≠ CALL_IND)
    | _, _ => true)

theorem still_kept {P : Prog} {C : CallRel} {σ₀ σ : Env} {b i v : Nat} (hv : still P v = true)
    (hne : ∀ e ∈ edgesOf P.bs, e.target ≠ 0) (hr : XReach P C σ₀ (.run b i σ)) : σ v = σ₀ v := by
  simp only [still, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hv
  suffices ∀ s, XReach P C σ₀ s → ∀ b i σ, s = .run b i σ → σ v = σ₀ v from this _ hr b i σ rfl
  intro s hs
  induction hs with
  | init => intro b i σ e; cases e; rfl
  | @step s s' _ hst ih =>
    intro b i σ e; subst e
    obtain ⟨b0, i0, σ1, rfl⟩ := hst.1.from_run
    rw [← ih b0 i0 σ1 rfl]
    rcases run_step hst.1 with ⟨B, I, hB, hI, h⟩ | ⟨B, e, hB, he, hj⟩
    · exact h v (fun r hr e => hv.1 _ (mem_flat hB hI) (by rw [e]; exact hr))
    · obtain ⟨B', xs, hB', _, _, hst⟩ := hj
      cases hst
      refine bindAll_notin (fun hm => ?_)
      rcases hv.2 (B', e.target) (List.mk_mem_zipIdx_iff_getElem?.mpr hB') with h | h
      · exact hne e (mem_edgesOf hB he) h
      · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_eq_mem, decide_eq_false_iff_not] at h
        exact h hm

theorem seen_slice {x : Val} {n : Nat} (h : seen x = .slice n) : x = .slice n := by cases x <;> first | exact h | cases h

theorem carried_vetted {n : Nat} {M : Module} {size : Nat → Nat} {pairs : Nat → List (Nat × Nat)}
    (h : ∀ g P, progAt M g = some P → carries pairs g P = true) : Vetted n M (hands size pairs) where
  calls := fun g P args σ₀ b j σ k ys hP h₀ hpre hr _ hs => by
    have hc := h g P hP
    simp only [carries, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hnd, hne⟩, hall⟩ := hc
    have hne' : ∀ e ∈ edgesOf P.bs, e.target ≠ 0 := by simpa using hne
    rw [List.all_eq_true] at hall
    rcases hs with hs | hs
    · obtain ⟨B, I, _, hB, hI, hop, hx, _⟩ := call_shape hs
      have hsite := hall _ (mem_flat hB hI)
      simp only [hop] at hsite
      split at hsite
      · rename_i k' rest _ ha
        obtain ⟨x, ws, e, h1, h2⟩ := evalArgs_cons (by rw [ha] at hx; exact hx)
        cases e
        simp only [evalO, Option.some.injEq, Val.fn.injEq] at h1
        subst h1
        intro p hp
        have := List.all_eq_true.mp hsite p hp
        obtain ⟨q, hq, hm⟩ := List.any_eq_true.mp this
        split at hm
        · rename_i u v hu hv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          obtain ⟨⟨⟨hsu, hsv⟩, hru⟩, hrv⟩ := hm
          obtain ⟨z, hz1, hz2⟩ := hpre q hq
          obtain ⟨B0, hB0, hpo, _, rfl⟩ := h₀
          rw [blockAt_of hB0] at hu hv hnd
          have bound : ∀ {i w : Nat} {x : Val}, B0.params[i]? = some w → args[i]? = some x →
              bindAll B0.params args (fun _ => none) w = some x := fun h1 h2 =>
            bindAll_at h1 h2 (fun j hj => (hnd.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1).mp (hj.trans h1.symm))
          rw [List.getElem?_map, Option.map_eq_some_iff] at hz1 hz2
          obtain ⟨x1, hx1, e1⟩ := hz1
          obtain ⟨x2, hx2, e2⟩ := hz2
          rw [seen_int e1] at hx1
          rw [seen_slice e2] at hx2
          obtain ⟨y1, hy1, ey1⟩ := evalArgs_get h2 hru
          obtain ⟨y2, hy2, ey2⟩ := evalArgs_get h2 hrv
          have g1 : y1 = .int z := by
            have : σ u = some y1 := ey1
            rw [still_kept hsu hne' hr, bound hu hx1] at this; exact (Option.some.inj this).symm
          have g2 : y2 = .slice (size z) := by
            have : σ v = some y2 := ey2
            rw [still_kept hsv hne' hr, bound hv hx2] at this; exact (Option.some.inj this).symm
          exact ⟨z, by rw [List.getElem?_map, hy1, g1]; rfl, by rw [List.getElem?_map, hy2, g2]; rfl⟩
        · cases hm
      · cases hsite
      · rename_i e; cases e
      · rename_i hno _ _; exact (hno rfl).elim
    · refine absurd hs (no_value_call (fun s hs e => ?_))
      have := hall s hs
      simp [e] at this
  post := fun _ _ _ _ _ _ _ _ _ => trivial

end Joined
