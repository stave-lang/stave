import Checked.WF

/-!
# A test for `WF` that `decide` evaluates

`wf0` accepts a body in which block 0 has no predecessor, every value has one definition, and
every use is defined earlier in its own block, by a param of its own block, or in block 0. Block
0 dominates every block and a block dominates itself, so such a body is `WF` (`wf_of_wf0`).
-/

namespace Checked

/-- The value defined at a site. -/
def defAt (bs : List Block) : Site → Option Nat
  | .param b j => if b < bs.length then (blockAt bs b).params[j]? else none
  | .inst b i => if b < bs.length then ((blockAt bs b).insts[i]?).bind (·.res) else none

def allSites (bs : List Block) : List Site :=
  (List.range bs.length).flatMap (fun b =>
    (List.range (blockAt bs b).params.length).map (Site.param b) ++
    (List.range (blockAt bs b).insts.length).map (Site.inst b))

def localDom : Site → Nat → Nat → Bool
  | .param d _, b, _ => d == b || d == 0
  | .inst d j, b, i => (d == b && decide (j < i)) || (d == 0 && b != 0)

def useOk (bs : List Block) (b i : Nat) : Opnd → Bool
  | .val v => (allSites bs).any (fun s => defAt bs s == some v && localDom s b i)
  | _ => true

/-- Every value has one definition, and every use is local (`localDom`). -/
def wfRest (bs : List Block) : Bool :=
  (allSites bs).all (fun s1 => (allSites bs).all (fun s2 =>
    defAt bs s1 == none || defAt bs s1 != defAt bs s2 || s1 == s2)) &&
  (List.range bs.length).all (fun b =>
    (List.range (blockAt bs b).insts.length).all (fun i =>
      match (blockAt bs b).insts[i]? with
      | some I => I.args.all (useOk bs b i)
      | none => true) &&
    (blockAt bs b).term.opnds.all (useOk bs b (blockAt bs b).insts.length))

def wf0 (bs : List Block) : Bool :=
  !bs.isEmpty && (List.range bs.length).all (fun u => !(blockAt bs u).term.succs.contains 0) && wfRest bs

section
variable {bs : List Block}

theorem isDef_iff {v : Nat} {s : Site} : IsDef bs v s ↔ defAt bs s = some v := by
  cases s with
  | param b j =>
    simp only [IsDef, defAt]
    by_cases hb : b < bs.length
    · simp [hb]
    · simp [hb]
  | inst b i =>
    simp only [IsDef, defAt]
    by_cases hb : b < bs.length
    · simp only [hb, true_and, ↓reduceIte]
      cases (blockAt bs b).insts[i]? <;> simp
    · simp [hb]

theorem get_lt' {α : Type} {l : List α} {j : Nat} {x : α} (h : l[j]? = some x) : j < l.length := by
  rcases Nat.lt_or_ge j l.length with hl | hl
  · exact hl
  · simp [List.getElem?_eq_none hl] at h

theorem mem_allSites {s : Site} {v : Nat} (h : defAt bs s = some v) : s ∈ allSites bs := by
  unfold allSites
  rw [List.mem_flatMap]
  cases s with
  | param b j =>
    simp only [defAt] at h
    by_cases hb : b < bs.length
    · rw [iteT hb] at h
      exact ⟨b, List.mem_range.mpr hb, List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (get_lt' h), rfl⟩)⟩
    · rw [iteF hb] at h; cases h
  | inst b i =>
    simp only [defAt] at h
    by_cases hb : b < bs.length
    · rw [iteT hb] at h
      cases hI : (blockAt bs b).insts[i]? with
      | none => rw [hI] at h; cases h
      | some I =>
        exact ⟨b, List.mem_range.mpr hb,
          List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (get_lt' hI), rfl⟩)⟩
    · rw [iteF hb] at h; cases h

theorem PathTo.zero_mem {b : Nat} {p : List Nat} (h : PathTo bs b p) : 0 ∈ p := by
  induction h with
  | start => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Dom.of_zero (b : Nat) : Dom bs 0 b := fun _ h => h.zero_mem

theorem localDom_domUse {s : Site} {b i : Nat} (h : localDom s b i = true) : DomUse bs s b i := by
  cases s with
  | param d j =>
    simp only [localDom, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact Dom.refl _
    · exact Dom.of_zero _
  | inst d j =>
    simp only [localDom, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact .inl ⟨rfl, h⟩
    · exact .inr ⟨fun e => h e.symm, Dom.of_zero _⟩

theorem useOk_val {b i v : Nat} (h : useOk bs b i (.val v) = true) : ∃ s, IsDef bs v s ∧ DomUse bs s b i := by
  simp only [useOk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨s, _, h1, h2⟩ := h
  exact ⟨s, isDef_iff.mpr h1, localDom_domUse h2⟩

/-- The fields of `WF` other than `nonempty` and `noEntryPred`. -/
theorem wfRest_spec (h : wfRest bs = true) :
    (∀ v s1 s2, IsDef bs v s1 → IsDef bs v s2 → s1 = s2) ∧
    (∀ b i I v, Reachable bs b → b < bs.length → (blockAt bs b).insts[i]? = some I →
      Opnd.val v ∈ I.args → ∃ s, IsDef bs v s ∧ DomUse bs s b i) ∧
    (∀ b v, Reachable bs b → b < bs.length → Opnd.val v ∈ (blockAt bs b).term.opnds →
      ∃ s, IsDef bs v s ∧ DomUse bs s b (blockAt bs b).insts.length) := by
  simp only [wfRest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨huniq, huse⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro v s1 s2 h1 h2
    have e1 := isDef_iff.mp h1
    have e2 := isDef_iff.mp h2
    have := huniq s1 (mem_allSites e1) s2 (mem_allSites e2)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    rcases this with (h | h) | h
    · rw [e1] at h; cases h
    · exact absurd (e1.trans e2.symm) h
    · exact h
  · intro b i I v _ hb hI hv
    have := (huse b hb).1 i (get_lt' hI)
    rw [hI] at this
    simp only [List.all_eq_true] at this
    exact useOk_val (this _ hv)
  · intro b v _ hb hv
    exact useOk_val ((huse b hb).2 _ hv)

theorem wf_of_wf0 (h : wf0 bs = true) : WF bs := by
  simp only [wf0, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨hne, hent⟩, hrest⟩ := h
  have ⟨h1, h2, h3⟩ := wfRest_spec hrest
  refine ⟨hne, ?_, h1, h2, h3⟩
  intro u hu hm
  have := hent u hu
  simp at this
  exact this hm

end

end Checked
