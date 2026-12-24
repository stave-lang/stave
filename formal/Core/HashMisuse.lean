import Core.HashCut

namespace Core.Hash

abbrev Small := Tab Nat Nat

def add (t : Small) (k h : Nat) : Except Fault Small := do let (_, t) ← insert t k (10 * k) h (same k) true; return t

def addAll : List (Nat × Nat) → Small → Except Fault Small
  | [], t => .ok t
  | (k, h) :: ks, t => do addAll ks (← add t k h)

def blindAdd (t : Small) (k h : Nat) : Except Fault Small := do
  let (_, i) ← probe t h (same k) t.size h
  store t i h (k, 10 * k)

def blindAll : List (Nat × Nat) → Small → Except Fault Small
  | [], t => .ok t
  | (k, h) :: ks, t => do blindAll ks (← blindAdd t k h)

def crowd : List (Nat × Nat) := [(1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8)]

def packed : Small := ⟨true, 7, fun i => if i = 0 then 8 else i, fun i => some (if i = 0 then (8, 80) else (i, 10 * i)), 8⟩

theorem without_the_test_of_the_load_the_table_fills : ∃ t, blindAll crowd (fresh 8) = .ok t ∧ t.mask = packed.mask ∧
    (∀ i, i ≤ 7 → t.hash i = packed.hash i ∧ t.entry i = packed.entry i) ∧ t.len = 8 := ⟨_, rfl, rfl, by decide, rfl⟩

theorem the_probe_of_a_full_table_never_ends : ∀ f n, probe packed 9 (same 9) f n = .error .endless
  | 0, _ => rfl
  | f + 1, n => by
    have h : ∀ i, i < 8 → packed.hash i ≠ 0 ∧ packed.hash i ≠ 9 := by decide
    have h := h (n % packed.size) (Nat.mod_lt _ (by decide))
    simp only [probe, h.1, h.2, ite_false]
    exact the_probe_of_a_full_table_never_ends f (n + 1)

theorem with_the_test_the_same_keys_leave_room : ∃ t, addAll crowd empty = .ok t ∧ t.mask = 15 ∧ get t 9 (same 9) = .ok none ∧ get t 8 (same 8) = .ok (some 80) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

def onlyClear (t : Small) (k h : Nat) : Except Fault Small := do
  let (_, i) ← probe t h (same k) t.size h
  let (_, t) ← t.take i
  let t ← t.mark i 0
  return { t with len := t.len - 1 }

def drop (t : Small) (k h : Nat) : Except Fault Small := do let (_, t) ← remove t h (same k); return t

theorem a_remove_that_only_clears_loses_a_key : ∃ t u w, addAll [(1, 8), (2, 16)] empty = .ok t ∧ get t 16 (same 2) = .ok (some 20) ∧
    onlyClear t 1 8 = .ok u ∧ get u 16 (same 2) = .ok none ∧ u.entry 1 = some (2, 20) ∧ drop t 1 8 = .ok w ∧ get w 16 (same 2) = .ok (some 20) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def closeBy (move : Nat → Nat → Nat → Nat → Bool) : Nat → Small → Nat → Nat → Except Fault Small
  | 0, _, _, _ => .error .endless
  | f + 1, t, hole, n =>
    if t.hash (n % t.size) = 0 then .ok t
    else if move t.size (t.hash (n % t.size)) hole n = true then do
      let (e, u) ← t.take (n % t.size)
      let u ← u.put hole e
      let u ← u.mark hole (t.hash (n % t.size))
      let u ← u.mark (n % t.size) 0
      closeBy move f u (n % t.size) (n + 1)
    else closeBy move f t hole (n + 1)

def dropBy (move : Nat → Nat → Nat → Nat → Bool) (t : Small) (k h : Nat) : Except Fault Small := do
  let (_, i) ← probe t h (same k) t.size h
  let u ← onlyClear t k h
  closeBy move u.size u i (i + 1)

theorem closeBy_dist : ∀ (f : Nat) (t : Small) (hole n : Nat), closeBy (fun N h hole n => decide (dist N h hole < dist N h n)) f t hole n = close f t hole n
  | 0, _, _, _ => rfl
  | f + 1, t, hole, n => by simp only [closeBy, close, closeBy_dist f, decide_eq_true_eq]

def always (_ _ _ _ : Nat) : Bool := true

theorem a_gap_closed_without_the_test_loses_a_key : ∃ t u w, addAll [(1, 8), (2, 1)] empty = .ok t ∧ get t 1 (same 2) = .ok (some 20) ∧
    dropBy always t 1 8 = .ok u ∧ get u 1 (same 2) = .ok none ∧ u.entry 0 = some (2, 20) ∧ drop t 1 8 = .ok w ∧ get w 1 (same 2) = .ok (some 20) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def straight (N h hole n : Nat) : Bool := decide (h % N ≤ hole ∧ hole < n % N)

theorem a_test_that_forgets_the_wrap_loses_a_key : ∃ t u w, addAll [(1, 7), (2, 15)] empty = .ok t ∧ t.entry 0 = some (2, 20) ∧
    dropBy straight t 1 7 = .ok u ∧ get u 15 (same 2) = .ok none ∧ u.entry 0 = some (2, 20) ∧ drop t 1 7 = .ok w ∧ get w 15 (same 2) = .ok (some 20) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem a_cut_after_the_hash_leaves_a_slot_without_an_entry : ∃ t u, addAll [(1, 1)] empty = .ok t ∧ t.mark 2 2 = .ok u ∧
    get u 2 (same 2) = .error .undefined ∧ ∃ w, t.put 2 (2, 20) = .ok w ∧ get w 2 (same 2) = .ok none :=
  ⟨_, _, rfl, rfl, rfl, _, rfl, rfl⟩

theorem hash_first_is_not_sound : ¬ ∀ (t u : Small) (i h : Nat), Good t → t.own = true → i ≤ t.mask → t.hash i = 0 → h ≠ 0 → t.mark i h = .ok u → Sound u := by
  intro g
  obtain ⟨e, he⟩ := (g (fresh (2 ^ 3)) _ 2 2 (good_fresh (Nat.le_refl _)) rfl (by decide) rfl (by decide) rfl).full 2 (by decide) (by decide)
  cases he

theorem a_cut_between_the_read_and_the_zero_moves_an_entry_out_twice : ∃ t u, addAll [(1, 1)] empty = .ok t ∧
    t.take 1 = .ok ((1, 10), u) ∧ u.hash 1 = 1 ∧ remove u 1 (same 1) = .error .undefined ∧ clear u = .error .undefined ∧
    ∃ w e, t.mark 1 0 = .ok w ∧ clear w = .ok ([], e) := ⟨_, _, rfl, rfl, rfl, rfl, rfl, _, _, rfl, rfl⟩

theorem without_the_test_the_empty_map_is_written : blindAdd empty 1 1 = .error .undefined ∧ ∃ t, add empty 1 1 = .ok t ∧ t.own = true :=
  ⟨rfl, _, rfl, rfl⟩

def written : Small := { empty with hash := fun _ => 1, len := 1 }

theorem another_empty_map_then_shows_an_entry_that_is_not_there : get written 1 (same 1) = .error .undefined := rfl

theorem and_its_probe_for_another_key_never_ends : ∀ f n, probe written 2 (same 2) f n = .error .endless
  | 0, _ => rfl
  | f + 1, n => by
    simp only [probe, show ∀ i, written.hash i = 1 from fun _ => rfl, Nat.reduceEqDiff, ite_false]
    exact and_its_probe_for_another_key_never_ends f (n + 1)

theorem a_second_entry_over_the_first_is_refused : ∃ t, addAll [(1, 1)] empty = .ok t ∧ store t 1 9 (9, 90) = .error .undefined := ⟨_, rfl, rfl⟩

def seven : Small := ⟨true, 7, fun i => if i < 7 then i + 1 else 0, fun i => some (i + 1, 0), 0⟩

theorem seven_is_sound : Sound seven := ⟨fun i _ _ => ⟨_, rfl⟩, ⟨7, by decide, rfl⟩⟩

theorem a_sound_table_can_be_filled : ∃ t, insert seven 8 0 8 (same 8) true = .ok (some none, t) ∧
    (∀ i, i ≤ 7 → t.hash i ≠ 0) ∧ get t 9 (same 9) = .error .endless := ⟨_, rfl, by decide, rfl⟩

end Core.Hash
