import Threads.ParFor

open Model

namespace Threads

section Tables

structure Cut where
  out : Region
  cut : Nat → Nat

def Cut.part (c : Cut) (k : Nat) : Region := ⟨c.out.block, c.out.off + c.cut k, c.cut (k + 1) - c.cut k, c.out.tag⟩

structure Parts (m : Mem) (n : Nat) (cuts : List Cut) (seen : Part) (body : Nat → Thread) : Prop where
  ready : ∀ c ∈ cuts, c.out.Ready m
  shown : ∀ r ∈ seen, r.Shown m
  apart : cuts.Pairwise (fun c d => c.out.apart d.out)
  aside : ∀ c ∈ cuts, ∀ r ∈ seen, c.out.apart r
  ascending : ∀ c ∈ cuts, ∀ i, i < n → c.cut i ≤ c.cut (i + 1)
  inside : ∀ c ∈ cuts, c.cut n ≤ c.out.len
  stays : ∀ k, k < n → Stays ⟨cuts.map (·.part k), seen⟩ (body k) m.valAt

theorem ascending_up {n : Nat} {cut : Nat → Nat} (h : ∀ i, i < n → cut i ≤ cut (i + 1)) {j : Nat} : ∀ d, j + d ≤ n → cut j ≤ cut (j + d)
  | 0, _ => Nat.le_refl _
  | d + 1, hd => Nat.le_trans (ascending_up h d (by omega)) (h (j + d) (by omega))

theorem ascending_apart {n j k : Nat} {c : Cut} (h : ∀ i, i < n → c.cut i ≤ c.cut (i + 1)) (hjk : j < k) (hk : k < n) :
    (c.part j).apart (c.part k) := by
  have h1 := ascending_up h (j := j + 1) (k - (j + 1)) (by omega)
  rw [show j + 1 + (k - (j + 1)) = k by omega] at h1
  have h2 := h j (by omega)
  exact apart_of (.inr (.inl (by show c.out.off + c.cut j + (c.cut (j + 1) - c.cut j) ≤ c.out.off + c.cut k; omega)))

theorem Cut.part_holds {n k : Nat} {c : Cut} (h : ∀ i, i < n → c.cut i ≤ c.cut (i + 1)) (hin : c.cut n ≤ c.out.len) (hk : k < n)
    {b o : Nat} (hh : (c.part k).holds b o) : c.out.holds b o := by
  obtain ⟨h1, h2, h3⟩ := hh
  have h2' : c.out.off + c.cut k ≤ o := h2
  have h3' : o < c.out.off + c.cut k + (c.cut (k + 1) - c.cut k) := h3
  have h4 := ascending_up h (j := k + 1) (n - (k + 1)) (by omega)
  rw [show k + 1 + (n - (k + 1)) = n by omega] at h4
  have h5 := h k hk
  exact ⟨h1, by omega, by omega⟩

theorem Parts.bodies {m : Mem} {n : Nat} {cuts : List Cut} {seen : Part} {body : Nat → Thread} (h : Parts m n cuts seen body) :
    Bodies m 0 n body (fun k => ⟨cuts.map (·.part k), seen⟩) := by
  have hwide : ∀ {k : Nat} {r : Region}, k < n → r ∈ cuts.map (·.part k) → ∃ c ∈ cuts, r = c.part k ∧ ∀ b o, r.holds b o → c.out.holds b o := by
    intro k r hk hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact ⟨c, hc, rfl, fun b o hh => Cut.part_holds (h.ascending c hc) (h.inside c hc) hk hh⟩
  have hsame : ∀ {c d : Cut}, c ∈ cuts → d ∈ cuts → c = d ∨ c.out.apart d.out := by
    intro c d hc hd
    obtain ⟨i, hi⟩ := at_of_mem hc
    obtain ⟨j, hj⟩ := at_of_mem hd
    obtain ⟨li, ei⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨lj, ej⟩ := List.getElem?_eq_some_iff.mp hj
    have hp := List.pairwise_iff_getElem.mp h.apart
    rcases Nat.lt_trichotomy i j with g | g | g
    · have := hp i j li lj g
      rw [ei, ej] at this; exact .inr this
    · subst g; rw [hi] at hj; exact .inl (Option.some.inj hj)
    · have := hp j i lj li g
      rw [ei, ej] at this; exact .inr this.symm
  refine ⟨fun k _ hk => h.stays k hk, ?_, fun _ _ _ r hr => h.shown r hr, ?_, ?_, ?_⟩
  · intro k _ hk r hr b o hh
    obtain ⟨c, hc, rfl, hw⟩ := hwide hk hr
    exact h.ready c hc b o (hw b o hh)
  · intro k _ hk
    show (cuts.map (·.part k)).Pairwise Region.apart
    rw [List.pairwise_map]
    refine h.apart.imp_of_mem (fun hc hd hcd b o h1 h2 => ?_)
    exact hcd b o (Cut.part_holds (h.ascending _ hc) (h.inside _ hc) hk h1) (Cut.part_holds (h.ascending _ hd) (h.inside _ hd) hk h2)
  · intro j k _ hjk hk r hr s hs b o h1 h2
    obtain ⟨c, hc, rfl, hw⟩ := hwide (Nat.lt_trans hjk hk) hr
    obtain ⟨d, hd, rfl, hw'⟩ := hwide hk hs
    rcases hsame hc hd with rfl | ha
    · exact ascending_apart (h.ascending c hc) hjk hk b o h1 h2
    · exact ha b o (hw b o h1) (hw' b o h2)
  · intro j k _ hj _ _ r hr s hs b o h1 h2
    obtain ⟨c, hc, rfl, hw⟩ := hwide hj hr
    exact h.aside c hc s hs b o (hw b o h1) h2

theorem parts_never_race {n ch workers : Nat} {cuts : List Cut} {seen : Part} {body : Nat → Thread} {m : Mem} {s : PState Thread Mem}
    (h : Parts m n cuts seen body) (hn : 0 < n) (hc : 0 < ch) (hr : PSteps 0 n ch body (.start m workers) s) :
    ¬ PRacy s.workers := par_for_never_races h.bodies hn hc hr

theorem parts_never_fail {n ch workers : Nat} {cuts : List Cut} {seen : Part} {body : Nat → Thread} {m : Mem} {s : PState Thread Mem}
    (h : Parts m n cuts seen body) (hn : 0 < n) (hc : 0 < ch) (hr : PSteps 0 n ch body (.start m workers) s) {i : Nat}
    {w : Worker Thread} (hw : s.workers[i]? = some w) (hs : w ≠ .stopped) :
    ∃ s', PStep 0 n ch body s s' ∧ ∀ j, j ≠ i → s'.workers[j]? = s.workers[j]? := par_for_never_fails h.bodies hn hc hr hw hs

theorem parts_are_the_loop {n ch workers : Nat} {cuts : List Cut} {seen : Part} {body : Nat → Thread} {m : Mem} {s : PState Thread Mem}
    (h : Parts m n cuts seen body) (hn : 0 < n) (hc : 0 < ch) (hw : 0 < workers) (hr : PSteps 0 n ch body (.start m workers) s)
    (ho : s.over) : s.state.valAt = sequential body (indices 0 n) m.valAt := par_for_is_the_loop h.bodies hn hc hw hr ho

structure Scatter (m : Mem) (n : Nat) (out at_ vals : Region) (idx val : Nat → Nat) : Prop where
  ready : out.Ready m
  table : at_.Shown m
  shown : vals.Shown m
  aside : out.apart at_
  beside : out.apart vals
  places : ∀ k, k < n → k < at_.len ∧ m.valAt at_.block (at_.off + k) = some (idx k)
  values : ∀ k, k < n → k < vals.len ∧ m.valAt vals.block (vals.off + k) = some (val k)
  inside : ∀ k, k < n → idx k < out.len
  distinct : ∀ j k, j < k → k < n → idx j ≠ idx k

def scatterBody (out at_ vals : Region) (k : Nat) : Thread :=
  .read ⟨at_.block, at_.off + k, at_.tag⟩ fun j =>
    .read ⟨vals.block, vals.off + k, vals.tag⟩ fun v => .write ⟨out.block, out.off + j, out.tag⟩ v .done

theorem Scatter.bodies {m : Mem} {n : Nat} {out at_ vals : Region} {idx val : Nat → Nat} (h : Scatter m n out at_ vals idx val) :
    Bodies m 0 n (scatterBody out at_ vals) (fun k => ⟨[⟨out.block, out.off + idx k, 1, out.tag⟩], [at_, vals]⟩) := by
  have hwide : ∀ {k : Nat} {r : Region}, k < n → r ∈ [Region.mk out.block (out.off + idx k) 1 out.tag] →
      r = ⟨out.block, out.off + idx k, 1, out.tag⟩ ∧ ∀ b o, r.holds b o → out.holds b o := by
    intro k r hk hr
    refine ⟨List.mem_singleton.mp hr, fun b o hh => ?_⟩
    rw [List.mem_singleton.mp hr] at hh
    obtain ⟨h1, h2, h3⟩ := hh
    have h2' : out.off + idx k ≤ o := h2
    have h3' : o < out.off + idx k + 1 := h3
    have := h.inside k hk
    exact ⟨h1, by omega, by omega⟩
  refine ⟨?_, ?_, ?_, fun _ _ _ => List.pairwise_singleton _ _, ?_, ?_⟩
  · intro k _ hk
    refine ⟨.inr ⟨at_, List.mem_cons_self, rfl, rfl, Nat.le_add_right _ _, ?_⟩, _, (h.places k hk).2,
      .inr ⟨vals, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, Nat.le_add_right _ _, ?_⟩, _, (h.values k hk).2,
      ⟨_, List.mem_cons_self, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, trivial⟩
    · have := (h.places k hk).1; show at_.off + k < _; omega
    · have := (h.values k hk).1; show vals.off + k < _; omega
  · intro k _ hk r hr b o hh
    obtain ⟨rfl, hw⟩ := hwide hk hr
    exact h.ready b o (hw b o hh)
  · intro k _ _ r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.table
    · rw [List.mem_singleton.mp hr]; exact h.shown
  · intro j k _ hjk hk r hr s hs
    rw [List.mem_singleton.mp hr, List.mem_singleton.mp hs]
    have := h.distinct j k hjk hk
    refine apart_of (.inr ?_)
    show out.off + idx j + 1 ≤ out.off + idx k ∨ out.off + idx k + 1 ≤ out.off + idx j
    omega
  · intro j k _ hj _ _ r hr s hs b o h1 h2
    have h1 := (hwide hj hr).2 b o h1
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h.aside b o h1 h2
    · rw [List.mem_singleton.mp hs] at h2; exact h.beside b o h1 h2

theorem scatter_never_races {n ch workers : Nat} {out at_ vals : Region} {idx val : Nat → Nat} {m : Mem} {s : PState Thread Mem}
    (h : Scatter m n out at_ vals idx val) (hn : 0 < n) (hc : 0 < ch)
    (hr : PSteps 0 n ch (scatterBody out at_ vals) (.start m workers) s) : ¬ PRacy s.workers :=
  par_for_never_races h.bodies hn hc hr

theorem scatter_result {n ch workers : Nat} {out at_ vals : Region} {idx val : Nat → Nat} {m : Mem} {s : PState Thread Mem}
    (h : Scatter m n out at_ vals idx val) (hn : 0 < n) (hc : 0 < ch) (hw : 0 < workers)
    (hr : PSteps 0 n ch (scatterBody out at_ vals) (.start m workers) s) (ho : s.over) :
    (∀ k, k < n → s.state.valAt out.block (out.off + idx k) = some (val k)) ∧
      ∀ b o, (∀ k, k < n → ¬ (b = out.block ∧ o = out.off + idx k)) → s.state.valAt b o = m.valAt b o := by
  obtain ⟨h1, h2⟩ := par_for_result h.bodies hn hc hw hr ho
  refine ⟨fun k hk => ?_, fun b o hx => h2 b o (fun k _ hk hh => hx k hk ?_)⟩
  · rw [h1 k (Nat.zero_le _) hk out.block (out.off + idx k) ⟨_, List.mem_cons_self, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩]
    simp [scatterBody, solo, (h.places k hk).2, (h.values k hk).2, put]
  · obtain ⟨r, hr, hh⟩ := hh
    rw [List.mem_singleton.mp hr] at hh
    obtain ⟨h3, h4, h5⟩ := hh
    have h4' : out.off + idx k ≤ o := h4
    have h5' : o < out.off + idx k + 1 := h5
    exact ⟨h3.symm, by omega⟩

def badCut : Cut := ⟨⟨0, 0, 5, []⟩, fun
  | 0 => 0
  | 1 => 5
  | 2 => 0
  | _ => 5⟩

theorem not_ascending_overlaps : ¬ (badCut.part 0).apart (badCut.part 2) :=
  fun h => h 0 0 (by decide) (by decide)

end Tables

end Threads
