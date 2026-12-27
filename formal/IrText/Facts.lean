import IrText.Texts
set_option autoImplicit false

namespace Ir.Read

def wordCode (s : String) : Nat := s.toByteArray.data.toList.foldl (fun a b => a * 256 + b.toNat) 1

def apartCodes : Nat → List Nat → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, k :: ks => ks.all (fun x => !x.beq k) && (apartCodes n (ks.filter (Nat.blt · k)) && apartCodes n (ks.filter (Nat.blt k)))

theorem nodup_halves {p q : Nat → Bool} : ∀ {l : List Nat}, (∀ x ∈ l, p x = true ∨ q x = true) → (l.filter p).Nodup →
    (l.filter q).Nodup → l.Nodup
  | [], _, _, _ => .nil
  | x :: l, h, hp, hq => by
    have rest : ∀ r : Nat → Bool, ((x :: l).filter r).Nodup → (l.filter r).Nodup := by
      intro r hr
      rw [List.filter_cons] at hr
      split at hr
      · exact (List.pairwise_cons.mp hr).2
      · exact hr
    have new : ∀ r : Nat → Bool, r x = true → ((x :: l).filter r).Nodup → ∀ y ∈ l, x ≠ y := by
      intro r hx hr y hy he
      rw [List.filter_cons_of_pos hx] at hr
      exact (List.pairwise_cons.mp hr).1 y (List.mem_filter.mpr ⟨hy, he ▸ hx⟩) he
    refine List.pairwise_cons.mpr ⟨?_, nodup_halves (fun y hy => h y (List.mem_cons_of_mem _ hy)) (rest p hp) (rest q hq)⟩
    exact (h x List.mem_cons_self).elim (fun hx => new p hx hp) (fun hx => new q hx hq)

theorem all_other {k x : Nat} : ∀ {l : List Nat}, l.all (fun x => !x.beq k) = true → x ∈ l → k ≠ x
  | _ :: _, h, .head _ => fun he => by
    have : (!x.beq k) = true := (Bool.and_eq_true_iff.mp h).1
    rw [← he, Nat.beq_refl] at this
    cases this
  | _, h, .tail _ hx => all_other (Bool.and_eq_true_iff.mp h).2 hx

theorem apartCodes_nodup : ∀ {n : Nat} {l : List Nat}, apartCodes n l = true → l.Nodup
  | _, [], _ => .nil
  | n + 1, k :: ks, h => by
    unfold apartCodes at h
    have h2 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    have hk : ∀ x ∈ ks, k ≠ x := fun _ => all_other (Bool.and_eq_true_iff.mp h).1
    refine List.pairwise_cons.mpr ⟨hk, nodup_halves (fun x hx => ?_) (apartCodes_nodup h2.1) (apartCodes_nodup h2.2)⟩
    exact (Nat.lt_or_gt_of_ne (hk x hx)).elim (fun h => .inr (Nat.blt_eq.mpr h)) (fun h => .inl (Nat.blt_eq.mpr h))

theorem map_mem {α β : Type} (f : α → β) {a : α} : ∀ {l : List α}, a ∈ l → f a ∈ l.map f
  | _, .head _ => .head _
  | _, .tail _ h => .tail _ (map_mem f h)

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => .nil
  | _ :: _, h => List.pairwise_cons.mpr
    ⟨fun _ hy he => (List.pairwise_cons.mp h).1 _ (map_mem f hy) (congrArg f he), nodup_of_map f (List.pairwise_cons.mp h).2⟩

set_option maxRecDepth 100000 in
theorem vocabulary_apart : apartCodes 64 ((vocabulary.map (·.1)).map wordCode) = true := by decide +kernel

theorem vocabulary_nodup : (vocabulary.map (·.1)).Nodup := nodup_of_map wordCode (apartCodes_nodup vocabulary_apart)

theorem one_ok {S : Shared} {t : Nat} {b : ByteArray} {e : Entry} {x : Numbers × Module} (h : one S t b e = .ok x) :
    x.2.tab = S.tab ∧ x.2.fns.size = S.size ∧ print x.1 x.2 = b ∧ x.2.flaw = none := by
  unfold one at h
  simp only at h
  split at h
  · cases h
  · split at h
    · rename_i hc
      split at h
      · rename_i hf
        cases h
        exact ⟨rfl, hc.1, hc.2, hf⟩
      · cases h
    · cases h

theorem all_ok {S : Shared} : ∀ {es : List (ByteArray × Entry)} {t : Nat} {xs : List (Numbers × Module)}, all S t es = .ok xs →
    (∀ x ∈ xs, x.2.tab = S.tab ∧ x.2.fns.size = S.size ∧ x.2.flaw = none) ∧ xs.map (fun x => print x.1 x.2) = es.map (·.1)
  | [], _, _, h => by cases h; simp
  | (b, e) :: es, t, xs, h => by
    unfold all at h
    split at h
    · cases h
    · rename_i x h1
      split at h
      · rename_i ys h2
        cases h
        have a := one_ok h1
        have b := all_ok h2
        refine ⟨?_, by simp [a.2.2.1, b.2]⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨a.1, a.2.1, a.2.2.2⟩
        · exact b.1 y hy
      · cases h

theorem tops_text : ∀ {ts : List ByteArray} {k : Nat} {xs : List (ByteArray × Top)}, tops k ts = .ok xs → xs.map (·.1) = ts
  | [], _, _, h => by cases h; rfl
  | b :: bs, k, xs, h => by
    unfold tops at h
    split at h
    · cases h
    · split at h
      · rename_i h2
        cases h
        simp [tops_text h2]
      · cases h

theorem share_text : ∀ {xs : List (ByteArray × Top)} {k : Nat} {p q : Pool} {es : List (ByteArray × Entry)},
    share k p xs = .ok (q, es) → es.map (·.1) = xs.map (·.1)
  | [], _, _, _, _, h => by cases h; rfl
  | (b, a) :: xs, k, p, q, es, h => by
    unfold share at h
    split at h
    · cases h
    · split at h
      · rename_i h2
        cases h
        simp [share_text h2]
      · cases h

theorem numbered_ok {ts : List ByteArray} {xs : List (Numbers × Module)} (h : numbered ts = .ok xs) :
    (∃ T n, ∀ x ∈ xs, x.2.tab = T ∧ x.2.fns.size = n ∧ x.2.flaw = none) ∧ xs.map (fun x => print x.1 x.2) = ts := by
  unfold numbered at h
  split at h
  · cases h
  · rename_i h1
    cases h
    have := tops_text h1
    simp only [List.map_nil] at this
    exact ⟨⟨⟨"", false, ⟨#[], #[], #[]⟩, [], #[], #[], #[], none, none, none⟩, 0, by simp⟩, by simp [this]⟩
  · rename_i b a as h1
    split at h
    · split at h
      · split at h
        · cases h
        · rename_i p es h2
          have a := all_ok h
          have c := share_text h2
          have d := tops_text h1
          exact ⟨⟨_, _, a.1⟩, by rw [a.2, c, d]⟩
      · cases h
    · cases h

theorem texts_numbered {ts : List ByteArray} {Ms : List Module} (h : texts ts = .ok Ms) :
    ∃ xs, numbered ts = .ok xs ∧ Ms = xs.map (·.2) := by
  unfold texts at h
  split at h
  · rename_i xs h1
    cases h
    exact ⟨xs, h1, rfl⟩
  · cases h

theorem texts_same {ts : List ByteArray} {Ms : List Module} (h : texts ts = .ok Ms) {A B : Module} (ha : A ∈ Ms)
    (hb : B ∈ Ms) : A.tab = B.tab ∧ A.fns.size = B.fns.size := by
  obtain ⟨xs, h1, rfl⟩ := texts_numbered h
  obtain ⟨⟨T, n, h2⟩, _⟩ := numbered_ok h1
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  exact ⟨(h2 x hx).1.trans (h2 y hy).1.symm, (h2 x hx).2.1.trans (h2 y hy).2.1.symm⟩

theorem texts_flawless {ts : List ByteArray} {Ms : List Module} (h : texts ts = .ok Ms) {M : Module} (hm : M ∈ Ms) :
    M.flaw = none := by
  obtain ⟨xs, h1, rfl⟩ := texts_numbered h
  obtain ⟨⟨T, n, h2⟩, _⟩ := numbered_ok h1
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
  exact (h2 x hx).2.2

theorem texts_print {ts : List ByteArray} {Ms : List Module} (h : texts ts = .ok Ms) :
    ∃ Ns : List Numbers, Ns.length = Ms.length ∧ List.zipWith print Ns Ms = ts := by
  obtain ⟨xs, h1, rfl⟩ := texts_numbered h
  refine ⟨xs.map (·.1), by simp, ?_⟩
  rw [← (numbered_ok h1).2, List.zipWith_map_left, List.zipWith_map_right, List.zipWith_self]

theorem texts_length {ts : List ByteArray} {Ms : List Module} (h : texts ts = .ok Ms) : Ms.length = ts.length := by
  obtain ⟨xs, h1, rfl⟩ := texts_numbered h
  rw [← (numbered_ok h1).2]
  simp

end Ir.Read
