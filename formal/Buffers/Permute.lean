import Buffers.Ops

open Model

namespace Buffers

def marks (n : Nat) : List Nat → List Nat → Bool
  | [], _ => true
  | p :: ps, seen => !(n ≤ p || seen.contains p) && marks n ps (p :: seen)

def isPerm (n : Nat) (perm : List Nat) : Bool := perm.length == n && marks n perm []

def cycle (b : Buf) (perm : List Nat) (s first : Nat) : Nat → List Nat → Nat → Act (List Nat)
  | 0, _, _ => Act.trap
  | f + 1, todo, j =>
    if perm.getD j 0 = s then do
      Act.write (b.ptr.add j) first
      return todo
    else do
      let v ← Act.take (b.ptr.add (perm.getD j 0))
      Act.write (b.ptr.add j) v
      cycle b perm s first f (todo.erase (perm.getD j 0)) (perm.getD j 0)

def cycles (b : Buf) (perm : List Nat) : List Nat → List Nat → Act Unit
  | [], _ => pure ()
  | s :: ss, todo =>
    if s ∈ todo then do
      let first ← Act.take (b.ptr.add s)
      let todo ← cycle b perm s first b.len (todo.erase s) s
      cycles b perm ss todo
    else cycles b perm ss todo

def permute (b : Buf) (perm : List Nat) : Act Unit := do
  Act.guard (isPerm b.len perm = true)
  cycles b perm (List.range b.len) (List.range b.len)

theorem marks_spec {n : Nat} : ∀ (ps seen : List Nat), marks n ps seen = true →
    ps.Nodup ∧ (∀ p ∈ ps, p < n) ∧ ∀ p ∈ ps, p ∉ seen
  | [], _, _ => ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | p :: ps, seen, h => by
    simp only [marks, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      List.contains_eq_mem] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨g1, g2, g3⟩ := marks_spec ps (p :: seen) h3
    refine ⟨List.nodup_cons.mpr ⟨fun hp => g3 p hp List.mem_cons_self, g1⟩, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with e | hq
      · omega
      · exact g2 q hq
    · intro q hq
      rcases List.mem_cons.mp hq with e | hq
      · rw [e]; exact h2
      · exact fun hs => g3 q hq (List.mem_cons_of_mem _ hs)

theorem marks_of {n : Nat} : ∀ (ps seen : List Nat), ps.Nodup → (∀ p ∈ ps, p < n) → (∀ p ∈ ps, p ∉ seen) →
    marks n ps seen = true
  | [], _, _, _, _ => rfl
  | p :: ps, seen, h1, h2, h3 => by
    obtain ⟨g1, g2⟩ := List.nodup_cons.mp h1
    simp only [marks, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      List.contains_eq_mem]
    refine ⟨⟨by have := h2 p List.mem_cons_self; omega, h3 p List.mem_cons_self⟩, marks_of ps _ g2
      (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) (fun q hq hm => ?_)⟩
    rcases List.mem_cons.mp hm with e | hm
    · exact g1 (e ▸ hq)
    · exact h3 q (List.mem_cons_of_mem _ hq) hm

theorem full_range : ∀ (n : Nat) {ps : List Nat}, ps.Nodup → (∀ p ∈ ps, p < n) →
    ps.length ≤ n ∧ (ps.length = n → ∀ i, i < n → i ∈ ps)
  | 0, ps, _, h => by
    have : ps = [] := List.eq_nil_iff_forall_not_mem.mpr (fun p hp => absurd (h p hp) (Nat.not_lt_zero _))
    subst this; exact ⟨Nat.le_refl _, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, ps, hd, h => by
    by_cases hn : n ∈ ps
    · have hl := List.length_erase_of_mem hn
      have hpos := List.length_pos_of_mem hn
      obtain ⟨g1, g2⟩ := full_range n (hd.erase n) (fun p hp => by
        have := (hd.mem_erase_iff.mp hp); have := h p this.2; omega)
      refine ⟨by omega, fun he i hi => ?_⟩
      by_cases hin : i = n
      · rw [hin]; exact hn
      · exact List.mem_of_mem_erase (g2 (by omega) i (by omega))
    · obtain ⟨g1, _⟩ := full_range n hd (fun p hp => by
        have := h p hp
        have : p ≠ n := fun e => hn (e ▸ hp)
        omega)
      exact ⟨by omega, fun he => by omega⟩

theorem isPerm_perm {n : Nat} {perm : List Nat} (h : isPerm n perm = true) : perm.Perm (List.range n) := by
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, _⟩ := marks_spec perm [] h.2
  have h3 := (full_range n h1 h2).2 h.1
  refine (List.perm_ext_iff_of_nodup h1 List.nodup_range).mpr (fun i => ?_)
  rw [List.mem_range]
  exact ⟨h2 i, h3 i⟩

theorem isPerm_iff {n : Nat} {perm : List Nat} : isPerm n perm = true ↔ perm.Perm (List.range n) := by
  refine ⟨isPerm_perm, fun h => ?_⟩
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq]
  exact ⟨by rw [h.length_eq, List.length_range], marks_of perm [] (h.nodup_iff.mpr List.nodup_range)
    (fun p hp => List.mem_range.mp (h.mem_iff.mp hp)) (fun _ _ => List.not_mem_nil)⟩

structure Shuffle (n : Nat) (p : Nat → Nat) : Prop where
  lt : ∀ i, i < n → p i < n
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  onto : ∀ k, k < n → ∃ i, i < n ∧ p i = k

theorem perm_shuffle {n : Nat} {perm : List Nat} (h : isPerm n perm = true) : Shuffle n (fun i => perm.getD i 0) := by
  have hpr := isPerm_perm h
  simp only [isPerm, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2, _⟩ := marks_spec perm [] h.2
  refine ⟨fun i hi => ?_, fun i j hi hj he => ?_, fun k hk => ?_⟩
  · have : i < perm.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
    exact h2 _ (List.getElem_mem this)
  · have hi' : i < perm.length := by omega
    have hj' : j < perm.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
      Option.getD_some] at he
    exact h1.getElem_inj.mp he
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hpr.mem_iff.mpr (List.mem_range.mpr hk))
    exact ⟨i, by omega, by simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]⟩

structure Outer (m : Mem) (b : Buf) (xs : List Nat) (p : Nat → Nat) (todo : List Nat) : Prop where
  room : b.Room m
  len : b.len = xs.length
  nodup : todo.Nodup
  small : ∀ i ∈ todo, i < b.len
  old : ∀ i ∈ todo, m.valAt b.ptr.block i = xs[i]?
  new : ∀ i, i < b.len → i ∉ todo → m.valAt b.ptr.block i = xs[p i]?
  closed : ∀ i, i < b.len → (i ∈ todo ↔ p i ∈ todo)

structure Inner (m : Mem) (b : Buf) (xs : List Nat) (p : Nat → Nat) (s : Nat) (todo : List Nat) (j : Nat) : Prop where
  room : b.Room m
  len : b.len = xs.length
  nodup : todo.Nodup
  small : ∀ i ∈ todo, i < b.len
  start : s < b.len ∧ s ∉ todo
  hole : j < b.len ∧ j ∉ todo
  old : ∀ i ∈ todo, m.valAt b.ptr.block i = xs[i]?
  new : ∀ i, i < b.len → i ∉ todo → i ≠ j → m.valAt b.ptr.block i = xs[p i]?
  after : ∀ i, i < b.len → i ∉ todo → i ≠ j → p i ∉ todo
  before : ∀ k, k < b.len → k ∉ todo → k ≠ s → ∃ i, i < b.len ∧ i ∉ todo ∧ i ≠ j ∧ p i = k

theorem cycle_ok {b : Buf} {xs perm : List Nat} {s : Nat} (hs : s < xs.length)
    (hp : Shuffle b.len (fun i => perm.getD i 0)) : ∀ (f : Nat) {todo : List Nat} {j : Nat} {w : World},
    Inner w.mem b xs (fun i => perm.getD i 0) s todo j → todo.length < f →
    ∃ todo' m', cycle b perm s xs[s] f todo j w = .ok todo' { w with mem := m' } ∧
      Outer m' b xs (fun i => perm.getD i 0) todo' ∧ (∀ i ∈ todo', i ∈ todo) ∧ Frame w b { w with mem := m' } b
  | 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, todo, j, w, h, hf => by
    have hc := h.room.len
    have hjc : j < b.cap := by have := h.hole.1; omega
    unfold cycle
    by_cases hk : perm.getD j 0 = s
    · rw [ite_eq_left hk]
      obtain ⟨m₁, e₁, r₁, t₁, v₁⟩ := act_write (w := w) h.room hjc xs[s]
      refine ⟨todo, m₁, by rw [act_bind_ok e₁]; rfl, ⟨r₁, h.len, h.nodup, h.small, fun i hi => ?_, fun i hi hn => ?_,
        fun i hi => ⟨fun hi' => Classical.byContradiction (fun hn => ?_), fun hi' => Classical.byContradiction (fun hn => ?_)⟩⟩,
        fun _ hi => hi, Frame.only rfl rfl hjc t₁⟩
      · rw [t₁.val (.inr (fun e => h.hole.2 (e ▸ hi)))]; exact h.old i hi
      · by_cases hij : i = j
        · subst hij; simp only [hk]; rw [v₁, List.getElem?_eq_getElem hs]
        · rw [t₁.val (.inr hij)]; exact h.new i hi hn hij
      · by_cases hps : perm.getD i 0 = s
        · exact h.hole.2 (hp.inj i j hi h.hole.1 (hps.trans hk.symm) ▸ hi')
        · obtain ⟨i', h1, h2, _, h4⟩ := h.before _ (hp.lt i hi) hn hps
          exact h2 (hp.inj i' i h1 hi h4 ▸ hi')
      · by_cases hij : i = j
        · subst hij; simp only [hk] at hi'; exact h.start.2 hi'
        · exact h.after i hi hn hij hi'
    · rw [ite_eq_right hk]
      generalize hkk : perm.getD j 0 = k at hk
      have hkl : k < b.len := by rw [← hkk]; exact hp.lt j h.hole.1
      have hkt : k ∈ todo := Classical.byContradiction (fun hn => by
        obtain ⟨i, h1, _, h3, h4⟩ := h.before k hkl hn hk
        exact h3 (hp.inj i j h1 h.hole.1 (h4.trans hkk.symm)))
      have hkj : k ≠ j := fun e => h.hole.2 (e ▸ hkt)
      have hkx : k < xs.length := by rw [← h.len]; exact hkl
      obtain ⟨m₁, e₁, r₁, t₁, _⟩ := act_take (w := w) h.room (by omega : k < b.cap)
        ((h.old k hkt).trans (List.getElem?_eq_getElem hkx))
      obtain ⟨m₂, e₂, r₂, t₂, v₂⟩ := act_write (w := { w with mem := m₁ }) r₁ hjc xs[k]
      have hsame : ∀ i, i ≠ k → i ≠ j → m₂.valAt b.ptr.block i = w.mem.valAt b.ptr.block i := fun i h1 h2 => by
        rw [t₂.val (.inr h2), t₁.val (.inr h1)]
      have hmem : ∀ i, i ∈ todo.erase k ↔ i ≠ k ∧ i ∈ todo := fun i => h.nodup.mem_erase_iff
      have hinner : Inner m₂ b xs (fun i => perm.getD i 0) s (todo.erase k) k := by
        refine ⟨r₂, h.len, h.nodup.erase k, fun i hi => h.small i ((hmem i).mp hi).2,
          ⟨h.start.1, fun hm => h.start.2 ((hmem s).mp hm).2⟩, ⟨hkl, fun hm => ((hmem k).mp hm).1 rfl⟩, ?_, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨h1, h2⟩ := (hmem i).mp hi
          rw [hsame i h1 (fun e => h.hole.2 (e ▸ h2))]; exact h.old i h2
        · intro i hi hn hik
          have hni : i ∉ todo := fun hm => hn ((hmem i).mpr ⟨hik, hm⟩)
          by_cases hij : i = j
          · subst hij; simp only [hkk]; rw [v₂, List.getElem?_eq_getElem hkx]
          · rw [hsame i hik hij]; exact h.new i hi hni hij
        · intro i hi hn hik hm
          have hni : i ∉ todo := fun hm => hn ((hmem i).mpr ⟨hik, hm⟩)
          have hm := (hmem _).mp hm
          by_cases hij : i = j
          · subst hij; exact hm.1 hkk
          · exact h.after i hi hni hij hm.2
        · intro q hq hn hqs
          by_cases hqk : q = k
          · exact ⟨j, h.hole.1, fun hm => h.hole.2 ((hmem j).mp hm).2, fun e => hkj e.symm, by rw [hqk]; exact hkk⟩
          · obtain ⟨i, h1, h2, _, h4⟩ := h.before q hq (fun hm => hn ((hmem q).mpr ⟨hqk, hm⟩)) hqs
            exact ⟨i, h1, fun hm => h2 ((hmem i).mp hm).2, fun e => h2 (e ▸ hkt), h4⟩
      have hlen := List.length_erase_of_mem hkt
      have hpos := List.length_pos_of_mem hkt
      obtain ⟨todo', m₃, e₃, h₃, s₃, f₃⟩ := cycle_ok hs hp f (w := { w with mem := m₂ }) hinner (by omega)
      refine ⟨todo', m₃, by rw [act_bind_ok e₁, act_bind_ok e₂, e₃], h₃, fun i hi => ((hmem i).mp (s₃ i hi)).2,
        Frame.trans (Frame.only (b' := b) rfl rfl (by omega) t₁) (Frame.trans (Frame.only (b' := b) rfl rfl hjc t₂) f₃)⟩

theorem cycles_ok {b : Buf} {xs perm : List Nat} (hp : Shuffle b.len (fun i => perm.getD i 0)) :
    ∀ (ss : List Nat) {todo : List Nat} {w : World}, (∀ i ∈ ss, i < b.len) → (∀ i ∈ todo, i ∈ ss) →
    Outer w.mem b xs (fun i => perm.getD i 0) todo →
    ∃ m', cycles b perm ss todo w = .ok () { w with mem := m' } ∧ Outer m' b xs (fun i => perm.getD i 0) [] ∧
      Frame w b { w with mem := m' } b
  | [], todo, w, _, ht, h => by
    have : todo = [] := List.eq_nil_iff_forall_not_mem.mpr (fun i hi => absurd (ht i hi) List.not_mem_nil)
    subst this
    exact ⟨w.mem, rfl, h, Frame.refl _ _⟩
  | s :: ss, todo, w, hs, ht, h => by
    have hsub : ∀ {todo' : List Nat}, s ∉ todo' → (∀ i ∈ todo', i ∈ todo) → ∀ i ∈ todo', i ∈ ss := fun hn hsb i hi =>
      (List.mem_cons.mp (ht i (hsb i hi))).resolve_left (fun e => hn (e ▸ hi))
    unfold cycles
    by_cases hst : s ∈ todo
    · rw [ite_eq_left hst]
      have hsl := h.small s hst
      have hsx : s < xs.length := by rw [← h.len]; exact hsl
      have hc := h.room.len
      obtain ⟨m₁, e₁, r₁, t₁, _⟩ := act_take (w := w) h.room (by omega : s < b.cap)
        ((h.old s hst).trans (List.getElem?_eq_getElem hsx))
      have hmem : ∀ i, i ∈ todo.erase s ↔ i ≠ s ∧ i ∈ todo := fun i => h.nodup.mem_erase_iff
      have hns : s ∉ todo.erase s := fun hm => ((hmem s).mp hm).1 rfl
      have hinner : Inner m₁ b xs (fun i => perm.getD i 0) s (todo.erase s) s := by
        refine ⟨r₁, h.len, h.nodup.erase s, fun i hi => h.small i ((hmem i).mp hi).2, ⟨hsl, hns⟩, ⟨hsl, hns⟩, ?_, ?_, ?_, ?_⟩
        · intro i hi
          obtain ⟨h1, h2⟩ := (hmem i).mp hi
          rw [t₁.val (.inr h1)]; exact h.old i h2
        · intro i hi hn his
          rw [t₁.val (.inr his)]; exact h.new i hi (fun hm => hn ((hmem i).mpr ⟨his, hm⟩))
        · intro i hi hn his hm
          exact hn ((hmem i).mpr ⟨his, (h.closed i hi).mpr ((hmem _).mp hm).2⟩)
        · intro k hk hn hks
          have hnk : k ∉ todo := fun hm => hn ((hmem k).mpr ⟨hks, hm⟩)
          obtain ⟨i, hi, he⟩ := hp.onto k hk
          have hni : i ∉ todo := fun hm => hnk (he ▸ (h.closed i hi).mp hm)
          exact ⟨i, hi, fun hm => hni ((hmem i).mp hm).2, fun e => hni (e ▸ hst), he⟩
      have hlen := List.length_erase_of_mem hst
      have hpos := List.length_pos_of_mem hst
      have hle := (full_range b.len h.nodup h.small).1
      obtain ⟨todo', m₂, e₂, h₂, s₂, f₂⟩ := cycle_ok hsx hp b.len (w := { w with mem := m₁ }) hinner (by omega)
      obtain ⟨m₃, e₃, h₃, f₃⟩ := cycles_ok hp ss (w := { w with mem := m₂ }) (fun i hi => hs i (List.mem_cons_of_mem _ hi))
        (hsub (fun hm => hns (s₂ s hm)) (fun i hi => ((hmem i).mp (s₂ i hi)).2)) h₂
      exact ⟨m₃, by rw [act_bind_ok e₁, act_bind_ok e₂, e₃], h₃,
        Frame.trans (Frame.only (b' := b) rfl rfl (by omega) t₁) (Frame.trans f₂ f₃)⟩
    · rw [ite_eq_right hst]
      exact cycles_ok hp ss (fun i hi => hs i (List.mem_cons_of_mem _ hi)) (hsub hst (fun _ h => h)) h

theorem permute_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (perm : List Nat) :
    Act.Ensures (permute b perm) w
      (fun _ w' => perm.Perm (List.range xs.length) ∧ ∃ ys, b.Holds w'.mem ys ∧ ys.Perm xs ∧
        (∀ i, i < xs.length → ys[i]? = xs[perm.getD i 0]?) ∧ Frame w b w' b ∧ w'.gone = w.gone)
      (fun w' => w' = w ∧ ¬ perm.Perm (List.range xs.length)) := by
  have hl := h.len
  unfold permute
  refine Act.ensures_bind (R := fun _ w' => isPerm b.len perm = true ∧ w = w')
    (Act.ensures_guard (fun hi => ⟨hi, rfl⟩) (fun hn => ⟨rfl, fun hpr => hn ?_⟩)) ?_
  · rw [hl]; exact isPerm_iff.mpr hpr
  · rintro _ _ ⟨hi, rfl⟩
    have hpr := isPerm_perm hi
    have hsh := perm_shuffle hi
    obtain ⟨m', e, h', f'⟩ := cycles_ok (xs := xs) hsh (List.range b.len) (todo := List.range b.len) (w := w)
      (fun i hi => List.mem_range.mp hi) (fun _ h => h)
      ⟨h.room, hl, List.nodup_range, fun i hi => List.mem_range.mp hi, fun i hi => h.elems i (List.mem_range.mp hi),
        fun i hi hn => absurd (List.mem_range.mpr hi) hn, fun i hi =>
          ⟨fun _ => List.mem_range.mpr (hsh.lt i hi), fun _ => List.mem_range.mpr hi⟩⟩
    have hplen : perm.length = xs.length := by have := hpr.length_eq; simpa [hl] using this
    have hget : ∀ i, i < xs.length → (perm.map (fun k => xs.getD k 0))[i]? = xs[perm.getD i 0]? := fun i hi => by
      have h2 := hsh.lt i (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < perm.length by omega),
        Option.getD_some] at h2
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < perm.length by omega), Option.map_some,
        List.getD_eq_getElem?_getD, Option.getD_some, List.getElem?_eq_getElem (show perm[i] < xs.length by omega)]
    refine ensures_of_ok e ⟨by rw [← hl]; exact hpr, perm.map (fun k => xs.getD k 0), ⟨h'.room, by simp [hplen, hl],
      fun i hi => ?_⟩, ?_, hget, f', rfl⟩
    · rw [hget i (by omega)]; exact h'.new i hi List.not_mem_nil
    · refine (hpr.map _).trans (List.Perm.of_eq ?_)
      refine List.ext_getElem? (fun i => ?_)
      by_cases hi : i < xs.length
      · simp [hl, hi]
      · rw [List.getElem?_eq_none (by simp [hl]; omega), List.getElem?_eq_none (by omega)]

end Buffers
