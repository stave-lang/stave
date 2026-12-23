import Buffers.Ops

open Model

namespace Buffers

theorem push_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (x : Nat) :
    Act.Ensures (push b x) w (fun b' w' => b'.Holds w'.mem (xs ++ [x]) ∧ w'.gone = w.gone)
      (fun w' => w'.gone = w.gone) :=
  Act.ensures_mono (push_full h x) (fun _ _ ⟨h1, _, h2⟩ => ⟨h1, h2⟩) (fun _ h => h.2)

theorem pop_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) :
    Act.Ensures (pop b) w (fun r w' => r.1 = xs.getLast? ∧ r.2.Holds w'.mem xs.dropLast ∧ w'.gone = w.gone) :=
  Act.ensures_mono (pop_full h) (fun _ _ ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩) (fun _ _ => trivial)

theorem truncate_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (n : Nat) :
    Act.Ensures (truncate b n) w
      (fun b' w' => b'.Holds w'.mem (xs.take n) ∧ w'.gone = w.gone ++ (xs.drop n).reverse)
      (fun w' => ∃ k, w'.gone = w.gone ++ ((xs.drop n).reverse).take k) :=
  Act.ensures_mono (truncate_full h n) (fun _ _ ⟨h1, _, _, _, h2⟩ => ⟨h1, h2⟩)
    (fun _ ⟨_, k, h, _⟩ => ⟨k, h⟩)

theorem truncate_stop_holds {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (n : Nat) :
    Act.Ensures (truncate b n) w (fun _ _ => True) (fun w' => ∃ k, w'.gone = w.gone ++ ((xs.drop n).reverse).take k ∧
      Buf.Holds w'.mem { b with len := b.len - k } (xs.take n ++ (((xs.drop n).reverse).drop k).reverse)) :=
  Act.ensures_mono (truncate_full h n) (fun _ _ _ => trivial) (fun _ h => h.2)

theorem count_split (n a : Nat) (xs : List Nat) : (xs.take n).count a + (xs.drop n).count a = xs.count a := by
  rw [← List.count_append, List.take_append_drop]

theorem perm_set {xs : List Nat} {i : Nat} (hi : i < xs.length) (x : Nat) : (xs[i] :: xs.set i x).Perm (xs ++ [x]) := by
  rw [List.perm_iff_count]
  intro a
  have h1 := List.count_set (a := x) (b := a) hi
  have h2 : (if xs[i] == a then 1 else 0) ≤ xs.count a := by
    split
    · rename_i h
      exact List.count_pos_iff.mpr (by rw [← eq_of_beq h]; exact List.getElem_mem hi)
    · exact Nat.zero_le _
  simp only [List.count_cons, List.count_append, List.count_nil, h1]
  omega

theorem perm_swapRemove {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    (xs[i] :: (xs.set i (xs[xs.length - 1]'(by omega))).take (xs.length - 1)).Perm xs := by
  have hlast : xs.length - 1 < xs.length := by omega
  have h1 := List.set_set_perm hi hlast
  refine List.Perm.trans ?_ h1
  have h2 : (xs.set i xs[xs.length - 1]).set (xs.length - 1) xs[i] =
      (xs.set i xs[xs.length - 1]).take (xs.length - 1) ++ [xs[i]] := by
    rw [List.set_eq_take_append_cons_drop]
    simp only [List.length_set, hlast, ite_true]
    rw [List.drop_eq_nil_of_le (by simp only [List.length_set]; omega)]
  rw [h2]
  exact List.perm_append_comm (l₁ := [xs[i]])

theorem once_none {pre xs ys : List Nat} : ∃ rest, (pre ++ rest).Perm (pre ++ xs ++ ys) :=
  ⟨xs ++ ys, by simp⟩

theorem once_take {pre zs post : List Nat} {all : List Nat} (h : all.Perm (zs ++ post)) (k : Nat) :
    ∃ rest, ((pre ++ zs.take k) ++ rest).Perm (pre ++ all) := by
  refine ⟨zs.drop k ++ post, ?_⟩
  rw [List.append_assoc, ← List.append_assoc (zs.take k), List.take_append_drop]
  exact h.symm.append_left pre

theorem step_full {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (o : Op) :
    Act.Ensures (step b o) w
      (fun r w' => ∃ ys, r.2.Holds w'.mem ys ∧ (w'.gone ++ r.1 ++ ys).Perm (w.gone ++ xs ++ given [o]) ∧
        Frame w b w' r.2)
      (fun w' => AtMostOnce (w.gone ++ xs ++ given [o]) w' ∧ Others w b w') := by
  have hsame : ∀ w' : World, w'.mem = w.mem → Others w b w' := fun w' e _ _ _ _ _ => by rw [e]
  cases o with
  | push x =>
    refine Act.ensures_bind (Act.ensures_mono (push_full h x) (fun _ _ h => h) ?_) ?_
    · rintro w' ⟨h1, h2⟩
      exact ⟨by unfold AtMostOnce; rw [h2]; exact once_none, hsame _ h1⟩
    · rintro b' w' ⟨h1, h2, h3⟩
      exact ⟨_, h1, by rw [h3]; simp [given], h2⟩
  | pop =>
    refine Act.ensures_bind (Act.ensures_mono (pop_full h) (fun _ _ h => h) (fun _ h => h.elim)) ?_
    rintro ⟨r, b'⟩ w' ⟨h1, h2, h3, h4⟩
    refine ⟨_, h2, ?_, h3⟩
    simp only at h1
    rw [h4, h1]
    rcases Decidable.em (xs = []) with e | e
    · subst e; simp [given]
    · obtain ⟨ys, v, rfl⟩ := split_last e
      simp only [List.getLast?_concat, Option.toList_some, List.dropLast_concat, given, List.append_nil, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  | truncate n =>
    refine Act.ensures_bind (Act.ensures_mono (truncate_full h n) (fun _ _ h => h) ?_) ?_
    · rintro w' ⟨h1, k, h2, _⟩
      refine ⟨?_, h1⟩
      unfold AtMostOnce
      rw [h2, List.append_assoc]
      refine once_take (post := xs.take n) ?_ k
      rw [List.perm_iff_count]; intro a
      simp only [given, List.append_nil, List.count_append, List.count_reverse]
      have := count_split n a xs; omega
    · rintro b' w' ⟨h1, _, _, h2, h3⟩
      refine ⟨_, h1, ?_, h2⟩
      rw [h3, List.perm_iff_count]; intro a
      simp only [given, List.append_nil, List.count_append, List.count_reverse]
      have := count_split n a xs; omega
  | reserve n =>
    refine Act.ensures_bind (Act.ensures_mono (reserve_ok h n) (fun _ _ h => h) ?_) ?_
    · rintro w' ⟨h1, h2⟩
      exact ⟨by unfold AtMostOnce; rw [h2]; exact once_none, hsame _ h1⟩
    · rintro b' w' ⟨h1, _, _, h2, h3, _⟩
      exact ⟨_, h1, by rw [h3]; simp [given], h2⟩
  | get i =>
    refine Act.ensures_bind (Act.ensures_mono (get_full h i) (fun _ _ h => h) ?_) ?_
    · rintro w' ⟨_, rfl⟩
      exact ⟨once_none, hsame _ rfl⟩
    · rintro b' w' ⟨_, h1, h2, h3⟩
      exact ⟨_, h1, by rw [h3]; simp [given], h2⟩
  | set i x =>
    refine Act.ensures_bind (Act.ensures_mono (set_full h i x) (fun _ _ h => h) ?_) ?_
    · rintro w' ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      unfold AtMostOnce
      rcases h2 with h2 | ⟨hi, h2⟩
      · rw [h2]; exact once_none
      · refine ⟨xs.set i x, ?_⟩
        rw [h2]
        simpa [given] using (perm_set hi x).append_left w.gone
    · rintro _ w' ⟨hi, h1, h2, h3⟩
      refine ⟨_, h1, ?_, h2⟩
      rw [h3]
      simpa [given] using (perm_set hi x).append_left w.gone
  | swap i j =>
    refine Act.ensures_bind (Act.ensures_mono (swap_full h i j) (fun _ _ h => h) ?_) ?_
    · rintro w' rfl
      exact ⟨once_none, hsame _ rfl⟩
    · rintro _ w' ⟨hi, hj, h1, h2, h3⟩
      refine ⟨_, h1, ?_, h2⟩
      rw [h3]
      simpa [given] using (List.set_set_perm hi hj).append_left w.gone
  | swapRemove i =>
    refine Act.ensures_bind (Act.ensures_mono (swapRemove_full h i) (fun _ _ h => h) ?_) ?_
    · rintro w' rfl
      exact ⟨once_none, hsame _ rfl⟩
    · rintro ⟨r, b'⟩ w' ⟨hi, h0, h1, h2, h3⟩
      refine ⟨_, h1, ?_, h2⟩
      simp only at h0
      rw [h3, h0]
      simpa [given] using (perm_swapRemove hi).append_left w.gone

theorem step_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (o : Op) :
    Act.Ensures (step b o) w
      (fun r w' => ∃ ys, r.2.Holds w'.mem ys ∧ (w'.gone ++ r.1 ++ ys).Perm (w.gone ++ xs ++ given [o]))
      (AtMostOnce (w.gone ++ xs ++ given [o])) :=
  Act.ensures_mono (step_full h o) (fun _ _ ⟨ys, h1, h2, _⟩ => ⟨ys, h1, h2⟩) (fun _ h => h.1)

def effect (xs : List Nat) : Op → Option (List Nat × List Nat × List Nat)
  | .push x => some (xs ++ [x], [], [])
  | .pop => some (xs.dropLast, xs.getLast?.toList, [])
  | .truncate n => some (xs.take n, [], (xs.drop n).reverse)
  | .reserve _ => some (xs, [], [])
  | .get i => if i < xs.length then some (xs, [], []) else none
  | .set i x => (xs[i]?).map (fun old => (xs.set i x, [], [old]))
  | .swap i j =>
    match xs[i]?, xs[j]? with
    | some x, some y => some ((xs.set i y).set j x, [], [])
    | _, _ => none
  | .swapRemove i =>
    match xs[i]?, xs[xs.length - 1]? with
    | some x, some z => some ((xs.set i z).take (xs.length - 1), [x], [])
    | _, _ => none

theorem step_exact {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (o : Op) :
    Act.Ensures (step b o) w (fun r w' => ∃ ys ds, effect xs o = some (ys, r.1, ds) ∧ r.2.Holds w'.mem ys ∧
      w'.gone = w.gone ++ ds) := by
  cases o with
  | push x =>
    refine Act.ensures_bind (Act.ensures_mono (push_full h x) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun b' w' ⟨h1, _, h2⟩ => ⟨_, [], rfl, h1, by rw [h2]; simp⟩
  | pop =>
    refine Act.ensures_bind (Act.ensures_mono (pop_full h) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun r w' ⟨h1, h2, _, h3⟩ => ⟨_, [], by simp only [effect]; rw [← h1], h2, by rw [h3]; simp⟩
  | truncate n =>
    refine Act.ensures_bind (Act.ensures_mono (truncate_full h n) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun b' w' ⟨h1, _, _, _, h2⟩ => ⟨_, _, rfl, h1, h2⟩
  | reserve n =>
    refine Act.ensures_bind (Act.ensures_mono (reserve_ok h n) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun b' w' ⟨h1, _, _, _, h2, _⟩ => ⟨_, [], rfl, h1, by rw [h2]; simp⟩
  | get i =>
    refine Act.ensures_bind (Act.ensures_mono (get_full h i) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun v w' ⟨h1, h2, _, h3⟩ => ⟨_, [], by simp only [effect, (List.getElem?_eq_some_iff.mp h1).1, ite_true], h2,
      by rw [h3]; simp⟩
  | set i x =>
    refine Act.ensures_bind (Act.ensures_mono (set_full h i x) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun _ w' ⟨hi, h1, _, h2⟩ => ⟨_, [xs[i]], by simp [effect, hi], h1, h2⟩
  | swap i j =>
    refine Act.ensures_bind (Act.ensures_mono (swap_full h i j) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun _ w' ⟨hi, hj, h1, _, h2⟩ => ⟨_, [], by simp [effect, hi, hj], h1, by rw [h2]; simp⟩
  | swapRemove i =>
    refine Act.ensures_bind (Act.ensures_mono (swapRemove_full h i) (fun _ _ h => h) (fun _ _ => trivial)) ?_
    exact fun r w' ⟨hi, h0, h1, _, h2⟩ => ⟨_, [], by
      simp [effect, hi, h0, List.getElem?_eq_getElem (show xs.length - 1 < xs.length by omega)], h1, by rw [h2]; simp⟩

theorem step_keeps_others {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (o : Op) {B i : Nat}
    (hB : B < w.mem.blocks.length) (hne : 0 < b.cap → B ≠ b.ptr.block) (hq : Spared w B) :
    Act.Ensures (step b o) w (fun _ w' => w'.mem.slotAt B i = w.mem.slotAt B i)
      (fun w' => w'.mem.slotAt B i = w.mem.slotAt B i) :=
  Act.ensures_mono (step_full h o) (fun _ _ ⟨_, _, _, h1⟩ => h1.other B i hB (fun hm => hne hm.1 hm.2) hq)
    (fun _ h1 => h1.2 B i hB (fun hm => hne hm.1 hm.2) hq)

theorem given_cons (o : Op) (os : List Op) : given (o :: os) = given [o] ++ given os := by
  cases o <;> simp [given]

theorem script_full : ∀ (ops : List Op) {w : World} {b : Buf} {xs : List Nat}, b.Holds w.mem xs →
    Act.Ensures (script b ops) w
      (fun r w' => ∃ ys, r.2.Holds w'.mem ys ∧ (w'.gone ++ r.1 ++ ys).Perm (w.gone ++ xs ++ given ops) ∧
        Frame w b w' r.2)
      (fun w' => AtMostOnce (w.gone ++ xs ++ given ops) w' ∧ Others w b w')
  | [], w, b, xs, h => ⟨xs, h, by simp [given], Frame.refl _ _⟩
  | o :: os, w, b, xs, h => by
    unfold script
    refine Act.ensures_bind (Act.ensures_mono (step_full h o) (fun _ _ h => h) ?_) ?_
    · rintro w' ⟨⟨rest, h1⟩, h2⟩
      exact ⟨⟨rest ++ given os, by rw [given_cons, ← List.append_assoc, ← List.append_assoc]; exact h1.append_right _⟩, h2⟩
    · rintro ⟨r, b₁⟩ w₁ ⟨ys, h1, h2, h3⟩
      refine Act.ensures_bind (Act.ensures_mono (script_full os h1) (fun _ _ h => h) ?_) ?_
      · rintro w' ⟨⟨rest, h4⟩, h5⟩
        refine ⟨⟨r ++ rest, ?_⟩, Others.trans h3 h5⟩
        rw [List.perm_iff_count] at h2 h4 ⊢
        intro a
        have h2 := h2 a
        have h4 := h4 a
        rw [given_cons]
        simp only [List.count_append] at h2 h4 ⊢
        omega
      · rintro ⟨rs, b₂⟩ w₂ ⟨zs, h4, h5, h6⟩
        refine ⟨zs, h4, ?_, Frame.trans h3 h6⟩
        rw [List.perm_iff_count] at h2 h5 ⊢
        intro a
        have h2 := h2 a
        have h5 := h5 a
        rw [given_cons]
        simp only [List.count_append] at h2 h5 ⊢
        omega

theorem script_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (ops : List Op) :
    Act.Ensures (script b ops) w
      (fun r w' => ∃ ys, r.2.Holds w'.mem ys ∧ (w'.gone ++ r.1 ++ ys).Perm (w.gone ++ xs ++ given ops))
      (AtMostOnce (w.gone ++ xs ++ given ops)) :=
  Act.ensures_mono (script_full ops h) (fun _ _ ⟨ys, h1, h2, _⟩ => ⟨ys, h1, h2⟩) (fun _ h => h.1)

theorem fresh_holds (m : Mem) : Buf.fresh.Holds m [] :=
  ⟨⟨Nat.le_refl _, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.lt_irrefl _)⟩, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem life_full (w : World) (ops : List Op) :
    Act.Ensures (life ops) w
      (fun out w' => (w'.gone ++ out).Perm (w.gone ++ given ops) ∧ Frame w Buf.fresh w' Buf.fresh)
      (fun w' => AtMostOnce (w.gone ++ given ops) w' ∧ Others w Buf.fresh w') := by
  unfold life
  refine Act.ensures_bind (Act.ensures_mono (script_full ops (fresh_holds w.mem)) (fun _ _ h => h) (by simp)) ?_
  rintro ⟨out, b⟩ w₁ ⟨ys, h1, h2, h3⟩
  refine Act.ensures_bind (Act.ensures_mono (dropBuf_full h1) (fun _ _ h => h) ?_) ?_
  · rintro w' ⟨h4, k, h5⟩
    refine ⟨⟨ys.reverse.drop k ++ out, ?_⟩, Others.trans h3 h4⟩
    rw [h5, List.perm_iff_count]
    rw [List.perm_iff_count] at h2
    intro a
    have h2 := h2 a
    have h6 := count_split k a ys.reverse
    simp only [List.count_append, List.count_reverse, List.count_nil] at h2 h6 ⊢
    omega
  · rintro _ w₂ ⟨h4, h5⟩
    refine ⟨?_, Frame.trans h3 ⟨h4.size, h4.ask, h4.fresh, fun h => absurd h (Nat.lt_irrefl _), h4.other, fun B hB _ =>
      h4.gone B hB (fun hm => Nat.lt_irrefl _ hm.1)⟩⟩
    rw [h5, List.perm_iff_count]
    rw [List.perm_iff_count] at h2
    intro a
    have h2 := h2 a
    simp only [List.count_append, List.count_reverse, List.count_nil] at h2 ⊢
    omega

theorem life_ok (w : World) (ops : List Op) :
    Act.Ensures (life ops) w (fun out w' => (w'.gone ++ out).Perm (w.gone ++ given ops))
      (AtMostOnce (w.gone ++ given ops)) :=
  Act.ensures_mono (life_full w ops) (fun _ _ h => h.1) (fun _ h => h.1)

theorem life_ends (w : World) (ops : List Op) :
    Act.Ensures (life ops) w (fun _ w' => ∀ B, w.mem.blocks.length ≤ B → alive w'.mem B = false) :=
  Act.ensures_mono (life_full w ops) (fun _ _ h B hB => h.2.gone B (.inr (alive_past hB)) (fun hm => Nat.lt_irrefl _ hm.1))
    (fun _ _ => trivial)

theorem life_frees (w : World) (ops : List Op) :
    Act.Ensures (life ops) w (fun _ w' => ∀ B i, w.mem.blocks.length ≤ B → w'.mem.slotAt B i = none) :=
  Act.ensures_mono (life_ends w ops) (fun _ _ h B _ hB => slotAt_dead (h B hB)) (fun _ _ => trivial)

theorem life_keeps_others (w : World) (ops : List Op) {B : Nat} (hB : B < w.mem.blocks.length) (hq : Spared w B)
    (i : Nat) : Act.Ensures (life ops) w (fun _ w' => w'.mem.slotAt B i = w.mem.slotAt B i)
      (fun w' => w'.mem.slotAt B i = w.mem.slotAt B i) :=
  Act.ensures_mono (life_full w ops) (fun _ _ h => h.2.other B i hB (fun hm => Nat.lt_irrefl _ hm.1) hq)
    (fun _ h => h.2 B i hB (fun hm => Nat.lt_irrefl _ hm.1) hq)

theorem drop_reaches_others : ∃ (w : World) (ops : List Op) (B i : Nat), B < w.mem.blocks.length ∧
    Act.Ensures (life ops) w (fun _ w' => w.mem.valAt B i = some 5 ∧ w'.mem.valAt B i = some 9) (fun _ => False) :=
  ⟨{ mem := ⟨[⟨true, [⟨some 5, [([0], .active)]⟩]⟩], 1⟩,
     ask := fun t _ _ => { writes := if t = 1 then [(⟨0, 0, [0]⟩, 11)] else [] } }, [.push 1, .truncate 0], 0, 0,
    by decide, ⟨by decide +kernel, by decide +kernel⟩⟩

theorem drop_frees_others : ∃ (w : World) (ops : List Op) (B : Nat), alive w.mem B = true ∧
    Act.Ensures (life ops) w (fun _ w' => alive w'.mem B = false) (fun _ => False) :=
  ⟨{ mem := ⟨[⟨true, [⟨some 5, [([0], .active)]⟩]⟩], 1⟩,
     ask := fun t _ _ => { writes := if t = 1 then [(⟨0, 0, [0]⟩, 0)] else [] } }, [.push 1, .truncate 0], 0,
    by decide, show _ = _ by decide +kernel⟩

theorem script_fresh {w : World} {b : Buf} {xs : List Nat} (hf : w.mem.Fresh) (h : b.Holds w.mem xs) (ops : List Op) :
    Act.Ensures (script b ops) w (fun r w' => w'.mem.Fresh ∧ ∃ ys, r.2.Holds w'.mem ys) :=
  Act.ensures_mono (script_full ops h) (fun _ _ ⟨ys, h1, _, h2⟩ => ⟨h2.fresh hf, ys, h1⟩) (fun _ _ => trivial)

end Buffers
