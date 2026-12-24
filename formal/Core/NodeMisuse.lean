import Core.Node

namespace Core.Node

variable {K V C : Type}

def openSlot (p : Flat K V C) (i : Nat) : Run (Flat K V C) := do
  let keys ← shiftUp MAX p.keys i p.len
  let vals ← shiftUp MAX p.vals i p.len
  let kids ← shiftUp (MAX + 1) p.kids (i + 1) (p.len + 1)
  .ok { p with len := p.len + 1, keys, vals, kids }

def putBare (n : Flat K V C) (i : Nat) (k : K) (v : V) : Run (Flat K V C) := do
  touch n
  let keys ← shiftUp MAX n.keys i n.len
  let vals ← shiftUp MAX n.vals i n.len
  let keys ← into MAX keys i k
  let vals ← into MAX vals i v
  .ok { n with len := n.len + 1, keys, vals }

theorem Flat.Is.filled {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) {i : Nat} (hi : i < n.len) : (n.keys i).isSome := by
  rw [h.keys]; rw [h.len] at hi
  simp [slots, hi]

theorem an_opened_node_counts_an_empty_slot {p : Flat K V C} {es : List (K × V)} {cs : List C} (h : p.Is es cs) (hl : p.leaf = false)
    (i : Nat) (hi : i ≤ es.length) (hr : es.length < MAX) :
    ∃ p', openSlot p i = .ok p' ∧ i < p'.len ∧ p'.keys i = none ∧ ∀ es' cs', ¬ p'.Is es' cs' := by
  have hcs := tall_inner h hl
  have a := shiftUp_ok (room := MAX) (i := i) es.length (a := slots (es.map (·.1))) hi hr (by simp [slots])
    (fun j _ h => by simp [slots, h])
  have b := shiftUp_ok (room := MAX) (i := i) es.length (a := slots (es.map (·.2))) hi hr (by simp [slots])
    (fun j _ h => by simp [slots, h])
  have c := shiftUp_ok (room := MAX + 1) (i := i + 1) (es.length + 1) (a := slots cs) (by omega) (by omega) (by simp [slots, hcs])
    (fun j _ h => by simp [slots, hcs, h])
  unfold openSlot
  rw [h.keys, h.vals, h.kids, h.len]
  goes [a, b, c]
  refine ⟨_, rfl, by simp only; omega, by simp, fun es' cs' g => ?_⟩
  have := g.filled (i := i) (by simp only; omega)
  simp at this

def one : Flat Nat Nat Nat := ⟨1, false, true, slots [10], slots [20], slots [1, 2]⟩

theorem one_is : one.Is [(10, 20)] [1, 2] := ⟨rfl, by decide, rfl, rfl, rfl, rfl, .inl rfl⟩

theorem open_alone_breaks : ¬ ∀ (p : Flat Nat Nat Nat) es cs (i : Nat), p.Is es cs → p.leaf = false → i ≤ es.length → es.length < MAX →
    ∃ p' x, openSlot p i = .ok p' ∧ setVal p' i 0 = .ok x := by
  intro h
  obtain ⟨p', x, h1, h2⟩ := h one _ _ 0 one_is rfl (by decide) (by decide)
  obtain ⟨p'', h3, h4, _, _⟩ := an_opened_node_counts_an_empty_slot one_is rfl 0 (by decide) (by decide)
  have hv : openSlot one 0 = .ok p' → (setVal p' 0 0).isOk = false := by
    intro e
    have : (openSlot one 0 >>= fun p => setVal p 0 0) = setVal p' 0 0 := by rw [e]; rfl
    rw [← this]
    rfl
  have := hv h1
  rw [h2] at this
  cases this

theorem put_without_the_test_passes_the_end : ¬ ∀ (n : Flat Nat Nat Nat) es (i k v : Nat), n.Is es [] → n.leaf = true → n.own = true → i ≤ es.length →
    ∃ n', putBare n i k v = .ok n' := by
  intro h
  obtain ⟨n', h1⟩ := h ⟨11, true, true, slots (List.range 11), slots (List.range 11), bare⟩ ((List.range 11).map fun k => (k, k)) 11 0 0
    ⟨by simp, by simp [MAX], by simp [List.map_map, Function.comp_def], by simp [List.map_map, Function.comp_def], slots_nil.symm, rfl, .inl rfl⟩ rfl rfl (by simp)
  have : putBare ⟨11, true, true, slots (List.range 11), slots (List.range 11), bare⟩ 11 0 0 = (.error .undefined : Run (Flat Nat Nat Nat)) := by rfl
  rw [this] at h1
  cases h1

theorem merge_must_forget_the_right_node {p l r : Flat K V C} {es ls rs : List (K × V)} {cs ks js : List C} (h : p.Is es cs) (g : l.Is ls ks)
    (f : r.Is rs js) (i : Nat) (hc : (p.leaf = false ∧ i < es.length) ∧ l.leaf = r.leaf ∧ l.own = true ∧ r.own = true ∧ ls.length + rs.length < MAX) (hr : rs ≠ []) :
    ∃ c p' l' r', merge p l r i = .ok (c, p', l', r') ∧ ∀ es' cs', ¬ { r' with len := r.len }.Is es' cs' := by
  have := merge_ok h g f i
  rw [dite_eq_left hc] at this
  obtain ⟨c, p', l', r', h1, _, _, _, h5, _⟩ := this
  refine ⟨c, p', l', r', h1, fun es' cs' q => ?_⟩
  have := q.filled (i := 0) (by simp only [f.len]; exact List.length_pos_iff.mpr hr)
  rw [show ({ r' with len := r.len } : Flat K V C).keys = r'.keys from rfl, h5.keys] at this
  cases this

theorem shared_is : (shared : Flat K V C).Is [] [] :=
  ⟨rfl, Nat.zero_le _, slots_nil.symm, slots_nil.symm, slots_nil.symm, rfl, .inr ⟨rfl, rfl⟩⟩

theorem put_into_the_shared_empty_node_traps (k : K) (v : V) : put (shared : Flat K V C) 0 k v = .error .trap := rfl

theorem without_the_test_the_shared_empty_node_is_written (k : K) (v : V) : putBare (shared : Flat K V C) 0 k v = .error .undefined := rfl

def raiseBare (top : Flat K V C) (old : C) : Run (Flat K V C) := do
  test (top.leaf = false ∧ top.len = 0)
  touch top
  let kids ← into (MAX + 1) top.kids 0 old
  .ok { top with kids }

def hollow : Flat Nat Nat Nat := ⟨0, false, true, bare, bare, slots [7]⟩

theorem hollow_is : hollow.Is [] [7] := ⟨rfl, by decide, slots_nil.symm, slots_nil.symm, rfl, rfl, .inl rfl⟩

theorem raise_under_a_node_with_a_child_traps : raise hollow 5 = .error .trap := rfl

theorem without_the_test_raise_writes_over_a_child : raiseBare hollow 5 = .error .undefined := rfl

def parent : Flat Nat Nat Nat := ⟨0, false, true, bare, bare, slots [1]⟩

theorem parent_is : parent.Is [] [1] := ⟨rfl, by decide, slots_nil.symm, slots_nil.symm, rfl, rfl, .inl rfl⟩

theorem split_into_a_node_with_a_child_traps : splitKid parent one hollow 0 0 9 = .error .trap := rfl

theorem without_the_test_split_writes_over_a_child : kidsOver false one.kids hollow.kids 1 1 = .error .undefined := rfl

end Core.Node
