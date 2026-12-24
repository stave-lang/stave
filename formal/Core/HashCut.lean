import Core.Hash

namespace Core.Hash

variable {K V : Type}

theorem close_loose : ∀ (r f : Nat) {t : Tab K V} {hole n : Nat}, t.own = true → (∀ i, i ≤ t.mask → t.hash i ≠ 0 → ∃ e, t.entry i = some e) →
    hole ≤ t.mask → t.hash hole = 0 → t.hash ((n + r) % t.size) = 0 → (n + r) % t.size ≠ hole → r < f →
    ∃ u, close f t hole n = .ok u ∧ Same t u ∧ ∀ i, i ≤ u.mask → u.hash i ≠ 0 → ∃ e, u.entry i = some e := by
  intro r
  induction r with
  | zero =>
    intro f t hole n _ hf _ _ h0 _ hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Nat.add_zero] at h0
    exact ⟨t, by simp only [close, h0, ite_true], .refl t, hf⟩
  | succ r ih =>
    intro f t hole n ho hf hh hb hz hne hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hz' : n + 1 + r = n + (r + 1) := by omega
    by_cases h0 : t.hash (n % t.size) = 0
    · exact ⟨t, by simp only [close, h0, ite_true], .refl t, hf⟩
    · have hp : n % t.size ≤ t.mask := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
      have hnh : n % t.size ≠ hole := fun h => h0 (h ▸ hb)
      by_cases hd : dist t.size (t.hash (n % t.size)) hole < dist t.size (t.hash (n % t.size)) n
      · obtain ⟨e, he⟩ := hf _ hp h0
        have hs := shift_same hh hp hb h0 he
        have hc : close (f + 1) t hole n = close f (t.shift hole (n % t.size) e) (n % t.size) (n + 1) := by
          simp only [close, hd, h0, ite_false, ite_true, Tab.take, Tab.put, Tab.mark, ho, hp, he, hh, hb, true_and, true_or, bind, Except.bind, Tab.shift, shifted]
        have hf' : ∀ i, i ≤ t.mask → (t.shift hole (n % t.size) e).hash i ≠ 0 → ∃ e', (t.shift hole (n % t.size) e).entry i = some e' := by
          intro i hi h
          simp only [Tab.shift, shifted, set] at h ⊢
          by_cases h1 : i = hole
          · exact ⟨e, by simp only [h1, ite_true]⟩
          · by_cases h2 : i = n % t.size
            · exact absurd (ite_eq_left h2) h
            · simp only [h1, h2, ite_false] at h ⊢; exact hf i hi h
        have hq : (n + (r + 1)) % t.size ≠ n % t.size := fun h => h0 (h ▸ hz)
        obtain ⟨u, u1, u2, u3⟩ := ih f (t := t.shift hole (n % t.size) e) (hole := n % t.size) (n := n + 1) ho hf' hp (set_same _ _ _)
          (by show shifted t.hash hole (n % t.size) ((n + 1 + r) % t.size) = 0
              rw [hz']; unfold shifted; rw [set_other _ hq, set_other _ hne]; exact hz)
          (by show (n + 1 + r) % t.size ≠ _; rw [hz']; exact hq) (by omega)
        exact ⟨u, hc.trans u1, hs.trans u2, u3⟩
      · obtain ⟨u, u1, u2⟩ := ih f (t := t) (hole := hole) (n := n + 1) ho hf hh hb (by rw [hz']; exact hz) (by rw [hz']; exact hne) (by omega)
        exact ⟨u, (by simp only [close, h0, hd, ite_false] : close (f + 1) t hole n = close f t hole (n + 1)).trans u1, u2⟩

theorem look_loose {t : Tab K V} (g : Loose t) (h : Nat) (is : Nat → K → Bool) : ∃ b i, probe t h is t.size h = .ok (b, i) ∧ i ≤ t.mask ∧
    (b = true → t.hash i ≠ 0 ∧ ∃ e, t.entry i = some e) ∧ (b = false → t.hash i = 0) := by
  obtain ⟨b, d, h1, _, s⟩ := probe_ends g.sound h is h
  refine ⟨b, _, h1, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)), fun hb => ?_, s.empty⟩
  obtain ⟨a1, _, e, a3, _⟩ := s.found hb
  exact ⟨a1, e, a3⟩

theorem with_loose {t : Tab K V} (g : Loose t) {i h : Nat} (hi : i ≤ t.mask) (h0 : t.hash i = 0) (hh : h ≠ 0) (hl : t.len < t.capacity) (e : K × V) :
    Loose (t.with i h e) := by
  refine ⟨g.shape, fun j hj h1 => ?_, ?_, hl⟩
  · by_cases hj' : j = i
    · exact ⟨e, by simp [Tab.with, set, hj']⟩
    · simp only [Tab.with, set, hj', ite_false] at h1 ⊢; exact g.full j hj h1
  · have h2 := cnt_set (H := t.hash) h (i := i) (n := t.size) (Nat.lt_succ_of_le hi)
    rw [ite_eq_left h0, ite_eq_right hh] at h2
    have := g.count
    show cnt (set t.hash i h) t.size ≤ t.len + 1
    omega

theorem get_loose {t : Tab K V} (g : Loose t) (h : Nat) (is : Nat → K → Bool) : ∃ r, get t h is = .ok r := by
  unfold get
  by_cases h0 : t.len = 0
  · exact ⟨_, ite_eq_left h0⟩
  · obtain ⟨b, i, h1, _, h3, _⟩ := look_loose g h is
    rw [ite_eq_right h0]
    cases b with
    | false => exact ⟨none, by simp [h1, bind, Except.bind, pure, Except.pure]⟩
    | true =>
      obtain ⟨_, e, he⟩ := h3 rfl
      exact ⟨some e.2, by simp [h1, bind, Except.bind, pure, Except.pure, he]⟩

theorem rehash_loose {t : Tab K V} (g : Loose t) {b : Nat} (hb : 3 ≤ b) (hl : t.len ≤ maxLoad (2 ^ b)) :
    ∃ o s, rehash t (2 ^ b) = .ok (o, s) ∧ Loose s ∧ s.len = t.len ∧ s.capacity = maxLoad (2 ^ b) ∧ ∀ i, i ≤ t.mask → t.hash i ≠ 0 → o.entry i = none := by
  have hc : ∀ s : Tab K V, s.mask = 2 ^ b - 1 → s.capacity = maxLoad (2 ^ b) := fun s hs => by
    rw [← (cap_is_load (K := K) (V := V) hb).1]; simp only [Tab.capacity, hs, fresh]
  have fr := (good_fresh (K := K) (V := V) hb).loose
  unfold rehash
  by_cases h0 : t.mask = 0
  · have hn : t.len = 0 := by have := g.room; simp only [Tab.capacity, h0] at this; omega
    refine ⟨_, _, ite_eq_left h0, ⟨fr.shape, fr.full, Nat.le_trans fr.count (Nat.zero_le _), ?_⟩, rfl, hc _ rfl, fun i hi h1 => absurd (g.none_shown hn hi) h1⟩
    show t.len ≤ _
    rw [hn]; exact Nat.zero_le _
  · obtain ⟨s, r1, r2, _, _, r5, r6, _, _⟩ := refill_ok g hb hl t.size (Nat.le_refl _)
    refine ⟨t.left t.size, { s with len := t.len }, ?_, ⟨r2.shape, r2.full, ?_, ?_⟩, rfl, hc _ r6, fun i hi h1 => ?_⟩
    · rw [ite_eq_right h0]
      simp only [r1, bind, Except.bind, pure, Except.pure]
    · show cnt s.hash s.size ≤ t.len
      rw [r2.count, r5]; exact g.count
    · show t.len ≤ s.capacity
      rw [hc _ r6]; exact hl
    · simp only [Tab.left]
      exact ite_eq_left ⟨Nat.lt_succ_of_le hi, h1⟩

theorem reserve_loose {t : Tab K V} (g : Loose t) (n : Nat) (room : Bool) : ∃ ok u, reserve t n room = .ok (ok, u) ∧ Loose u ∧ u.len = t.len ∧
    (ok = true → t.len + n ≤ u.capacity) := by
  unfold reserve
  by_cases h : t.len + n ≤ t.capacity
  · exact ⟨true, t, ite_eq_left h, g, rfl, fun _ => h⟩
  · rw [ite_eq_right h]
    cases room with
    | false => exact ⟨false, t, rfl, g, rfl, fun h => by cases h⟩
    | true =>
      obtain ⟨b, b1, b2, b3⟩ := next_ok g (t.len + n)
      obtain ⟨o, s, s1, s2, s3, s4, _⟩ := rehash_loose g b1 (by omega)
      exact ⟨true, s, by simp only [ite_true, b2, s1, bind, Except.bind, pure, Except.pure], s2, s3, fun _ => by rw [s4]; exact b3⟩

theorem insert_loose {t : Tab K V} (g : Loose t) (k : K) (v : V) {h : Nat} (hh : h ≠ 0) (is : Nat → K → Bool) (room : Bool) :
    ∃ r u, insert t k v h is room = .ok (r, u) ∧ Loose u := by
  obtain ⟨b, i, h1, h2, h3, h4⟩ := look_loose g h is
  unfold insert
  cases b with
  | true =>
    obtain ⟨h0, ⟨k₀, old⟩, he⟩ := h3 rfl
    have ht : t.trade i v = .ok (old, t.paid i (k₀, v)) := by
      unfold Tab.trade; rw [ite_eq_left ⟨g.owned h2 h0, h2⟩, he]; rfl
    refine ⟨_, t.paid i (k₀, v), by simp only [h1, bind, Except.bind, ite_true, ht, pure, Except.pure]; rfl, g.shape, fun j hj h5 => ?_, g.count, g.room⟩
    simp only [Tab.paid, set]
    split
    · exact ⟨_, rfl⟩
    · exact g.full j hj h5
  | false =>
    by_cases hf : t.capacity ≤ t.len
    · obtain ⟨ok, u, r1, r2, r3, r4⟩ := reserve_loose g 1 room
      cases ok with
      | false => exact ⟨none, u, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, hf, ite_true, r1, pure, Except.pure], r2⟩
      | true =>
        obtain ⟨p, p1, p2, p3, _⟩ := seek_ends r2.sound.free h
        have hl : u.len < u.capacity := by have := r4 rfl; omega
        exact ⟨some none, _, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, hf, ite_true, r1, p1, store_is (r2.owned_of_room hl) p2 p3, pure, Except.pure],
          with_loose r2 p2 p3 hh hl (k, v)⟩
    · have hl : t.len < t.capacity := by omega
      exact ⟨some none, _, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, hf, store_is (g.owned_of_room hl) h2 (h4 rfl), pure, Except.pure],
        with_loose g h2 (h4 rfl) hh hl (k, v)⟩

theorem remove_loose {t : Tab K V} (g : Loose t) (h : Nat) (is : Nat → K → Bool) : ∃ r u, remove t h is = .ok (r, u) ∧ Loose u := by
  unfold remove
  by_cases hl : t.len = 0
  · exact ⟨none, t, ite_eq_left hl, g⟩
  · rw [ite_eq_right hl]
    obtain ⟨b, i, h1, h2, h3, _⟩ := look_loose g h is
    cases b with
    | false => exact ⟨none, t, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, pure, Except.pure], g⟩
    | true =>
      obtain ⟨h0, e, he⟩ := h3 rfl
      have ho := g.owned h2 h0
      obtain ⟨j, j1, j2⟩ := g.sound.free
      have hji : j ≠ i := by rintro rfl; exact h0 j2
      obtain ⟨r, r1, r2⟩ := walk_to (Nat.lt_succ_of_le j1) (i + 1)
      have hf : ∀ j, j ≤ (t.without i).mask → (t.without i).hash j ≠ 0 → ∃ e, (t.without i).entry j = some e := by
        intro j hj h5
        simp only [Tab.without, set] at h5 ⊢
        by_cases hji : j = i
        · exact absurd (ite_eq_left hji) h5
        · simp only [hji, ite_false] at h5 ⊢; exact g.full j hj h5
      obtain ⟨u, u1, u2, u3⟩ := close_loose r (t.without i).size (t := t.without i) (hole := i) (n := i + 1) ho hf h2 (set_same _ _ _)
        (by show set t.hash i 0 ((i + 1 + r) % t.size) = 0; rw [r2, set_other _ hji]; exact j2) (by show (i + 1 + r) % t.size ≠ i; rw [r2]; exact hji) r1
      have hc := cnt_set (H := t.hash) 0 (i := i) (n := t.size) (Nat.lt_succ_of_le h2)
      rw [ite_eq_right h0, ite_eq_left rfl] at hc
      have a : u.own = t.own := u2.own
      have b : u.mask = t.mask := u2.mask
      have c : u.len = t.len - 1 := u2.len
      have g1 := g.count
      have g2 := g.room
      refine ⟨some e, u, ?_, ⟨by rw [a, b]; exact g.shape, u3, ?_, by simp only [Tab.capacity, b] at g2 ⊢; omega⟩⟩
      · simp only [h1, bind, Except.bind, ite_true, Tab.take, Tab.mark, ho, h2, he, true_and, pure, Except.pure]
        have hu : close (t.without i).size (t.without i) i (i + 1) = .ok u := u1
        simp only [Tab.without, ho] at hu
        rw [hu]
      · rw [u2.cnt, c]
        show cnt (set t.hash i 0) t.size ≤ _
        omega

theorem swept_loose {t : Tab K V} (g : Loose t) (i : Nat) : Loose (t.swept i) := by
  refine ⟨g.shape, fun j hj h => ?_, Nat.le_trans ?_ g.count, g.room⟩
  · simp only [Tab.swept] at h ⊢
    by_cases hi : j < i
    · exact absurd (ite_eq_left hi) h
    · simp only [hi, false_and, ite_false] at h ⊢; exact g.full j hj h
  · show cnt (t.swept i).hash t.size ≤ cnt t.hash t.size
    generalize t.size = n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [cnt]
      have : (t.swept i).hash n = if n < i then 0 else t.hash n := rfl
      rw [this]
      by_cases h1 : n < i
      · simp only [h1, ite_true]; omega
      · simp only [h1, ite_false]; omega

theorem clear_loose {t : Tab K V} (g : Loose t) : ∃ out u, clear t = .ok (out, u) ∧ Loose u := by
  unfold clear
  by_cases h0 : t.len = 0
  · exact ⟨[], t, ite_eq_left h0, g⟩
  · obtain ⟨out, s1, _⟩ := sweep_ok g t.size (Nat.le_refl _)
    have hz : ∀ i, i ≤ t.mask → (t.swept t.size).hash i = 0 := fun i hi => ite_eq_left (Nat.lt_succ_of_le hi)
    exact ⟨out, { t.swept t.size with len := 0 }, by rw [ite_eq_right h0]; simp only [s1, bind, Except.bind, pure, Except.pure],
      g.shape, (swept_loose g t.size).full, Nat.le_of_eq (cnt_zero.mpr fun i hi => hz i (Nat.le_of_lt_succ hi)), Nat.zero_le _⟩

theorem op_loose {t : Tab K V} (g : Loose t) (o : Op K V) : ∃ r u, o.run t = .ok (r, u) ∧ Loose u := by
  cases o with
  | insert k v h is room =>
    obtain ⟨r, u, h1, h2⟩ := insert_loose g k v (norm_ne h) is room
    cases r with
    | none => exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2⟩
    | some r => exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2⟩
  | remove h is =>
    obtain ⟨r, u, h1, h2⟩ := remove_loose g (norm h) is
    exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2⟩
  | get h is =>
    obtain ⟨r, h1⟩ := get_loose g (norm h) is
    exact ⟨_, t, by simp only [Op.run, h1, bind, Except.bind]; rfl, g⟩
  | reserve n room =>
    obtain ⟨ok, u, h1, h2, _⟩ := reserve_loose g n room
    exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2⟩
  | clear =>
    obtain ⟨out, u, h1, h2⟩ := clear_loose g
    exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2⟩

theorem all_loose : ∀ (os : List (Op K V)) {t : Tab K V}, Loose t → ∃ rs u, runAll os t = .ok (rs, u) ∧ Loose u
  | [], t, g => ⟨[], t, rfl, g⟩
  | o :: os, t, g => by
    obtain ⟨r, u, h1, h2⟩ := op_loose g o
    obtain ⟨rs, w, h4, h5⟩ := all_loose os h2
    exact ⟨r :: rs, w, by simp only [runAll, h1, h4, bind, Except.bind, pure, Except.pure], h5⟩

theorem a_map_can_be_used_after_a_drop_that_ends_its_clear {os : List (Op K V)} {rs : List (Reply K V)} {t : Tab K V} (h : runAll os empty = .ok (rs, t))
    {i : Nat} (hi : i ≤ t.size) : ∃ out u, sweep i t = .ok (out, u) ∧ ∀ qs : List (Op K V), ∃ ss w, runAll qs u = .ok (ss, w) ∧ Loose w := by
  obtain ⟨_, _, h1, g, _⟩ := any_run_is_defined_and_ends os
  rw [h] at h1; cases h1
  obtain ⟨out, s1, _⟩ := sweep_ok g.loose i hi
  exact ⟨out, _, s1, fun qs => all_loose qs (swept_loose g.loose i)⟩

def Tab.wiped (t : Tab K V) (i : Nat) : Tab K V := { t with hash := fun j => if j < i then 0 else t.hash j }

def wipe : Nat → Tab K V → Except Fault (Tab K V)
  | 0, t => .ok t
  | i + 1, t => do
    let t ← wipe i t
    if t.hash i = 0 then return t else t.mark i 0

theorem wipe_ok {t : Tab K V} (g : Loose t) : ∀ i, i ≤ t.size → wipe i t = .ok (t.wiped i)
  | 0, _ => by simp [wipe, Tab.wiped]
  | i + 1, hi => by
    have hm : i ≤ t.mask := by have : i + 1 ≤ t.mask + 1 := hi; omega
    have hs : (t.wiped i).hash i = t.hash i := ite_eq_right (Nat.lt_irrefl i)
    have key : ∀ j, (t.wiped (i + 1)).hash j = if j = i then 0 else (t.wiped i).hash j := fun j => by
      simp only [Tab.wiped]
      by_cases hj : j = i
      · subst hj; simp
      · simp only [hj, ite_false, show j < i + 1 ↔ j < i by omega]
    simp only [wipe, wipe_ok g i (by omega), bind, Except.bind, hs]
    by_cases h0 : t.hash i = 0
    · rw [ite_eq_left h0]
      refine congrArg (fun H => Except.ok (Tab.mk t.own t.mask H t.entry t.len)) (funext fun j => ?_)
      show (t.wiped i).hash j = (t.wiped (i + 1)).hash j
      rw [key]
      by_cases hj : j = i
      · subst hj; rw [ite_eq_left rfl, hs, h0]
      · rw [ite_eq_right hj]
    · rw [ite_eq_right h0]
      unfold Tab.mark
      rw [ite_eq_left ⟨g.owned hm h0, hm⟩]
      exact congrArg (fun H => Except.ok (Tab.mk t.own t.mask H t.entry t.len)) (funext fun j => (key j).symm)

theorem a_clear_that_leaves_plain_entries_behind_is_whole {t : Tab K V} (g : Loose t) : ∃ u, wipe t.size t = .ok u ∧ Good { u with len := 0 } := by
  have hz : ∀ i, i ≤ t.mask → (t.wiped t.size).hash i = 0 := fun i hi => ite_eq_left (Nat.lt_succ_of_le hi)
  exact ⟨_, wipe_ok g _ (Nat.le_refl _), g.shape, fun i hi h => absurd (hz i hi) h, fun i hi h => absurd (hz i hi) h,
    cnt_zero.mpr fun i hi => hz i (Nat.le_of_lt_succ hi), Nat.zero_le _⟩

end Core.Hash
