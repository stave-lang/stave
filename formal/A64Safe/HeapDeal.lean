import A64Safe.HeapOk
import A64Safe.KnowEnd

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Heap

open A64 A64Run A64Safe

variable {E1 : Env1} {L A : Nat} {N : Blocks1} {M z : Mem} {H : HeapB} {Z : List (BitVec 64)} {ρ : Env} {D : Deal} {vs : List Got}

def Held (M : Mem) (a : BitVec 64) (n : Nat) : Prop := ∀ i, i < n → (M (a + BitVec.ofNat 64 i)).isSome = true

def Away (E1 : Env1) (L : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ t b, E1.T t b → E1.rk b < L → ∀ c, c ∈ (shapeAt E1.S t).cells → ∀ i, i < n → ∀ j, j < c.2.bytes → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 c.1 + BitVec.ofNat 64 j

theorem away_less {L' : Nat} {a : BitVec 64} {n : Nat} (h : Away E1 L a n) (hl : L' ≤ L) : Away E1 L' a n :=
  fun t b h1 h2 => h t b h1 (Nat.lt_of_lt_of_le h2 hl)

theorem away_disj (hf : Fixed E1) {a r b : BitVec 64} {n m t : Nat} (h : (a - r).toNat + n ≤ m) (hd : Disj r m b (shapeAt E1.S t).size) {c : Nat × Cell}
    (hc : c ∈ (shapeAt E1.S t).cells) : ∀ i, i < n → ∀ j, j < c.2.bytes → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 c.1 + BitVec.ofNat 64 j := by
  intro i hi j hj he
  obtain ⟨h1, h2⟩ := tidy_cell (hf.tidy t) hc
  have h3 := hd _ (in_span h hi)
  rw [he, cell_in hj h2 h1] at h3
  omega

theorem askP_mono {p : Span} {k k' : BitVec 64 → Nat → Prop} (h : ∀ a n, 0 < n → k a n → k' a n) (hq : AskP vs [] p k) : AskP vs [] p k' := by
  unfold AskP at hq ⊢
  split at hq
  · exact whenP_iff.2 fun ht => nullP_iff.2 fun h0 h1 => h _ _ h1 (nullP_iff.1 (whenP_iff.1 hq ht) h0 h1)
  · trivial
  · exact hq

theorem askP_and {p : Span} {k k' : BitVec 64 → Nat → Prop} (h : AskP vs [] p k) (h' : AskP vs [] p k') : AskP vs [] p fun a n => k a n ∧ k' a n := by
  unfold AskP at h h' ⊢
  split at h
  · rename_i a ha
    rw [ha] at h'
    exact whenP_iff.2 fun ht => nullP_iff.2 fun h0 h1 => ⟨nullP_iff.1 (whenP_iff.1 h ht) h0 h1, nullP_iff.1 (whenP_iff.1 h' ht) h0 h1⟩
  · trivial
  · exact h

theorem away_note (hf : Fixed E1) (hg : Good E1 L A N M H) {a : BitVec 64} {n : Nat} {nt : Note} (h : AtP E1 A N Z ρ n a nt)
    (hn : ∀ t b c, nt = .obj t b c → clearP (shapeAt E1.S t).cells (a - refAt E1 Z ρ b).toNat n True)
    (ha : ∀ t b u null chain cs, nt ≠ .any t b u null chain cs) : Away E1 L a n := by
  intro u b h1 h2 c h3
  cases nt with
  | buf i => exact away_disj hf h (hf.buf i u b h1) h3
  | far t i e => exact away_disj hf (far_use h.2).2 (hf.far t _ u b h.1.1 h1 i) h3
  | new e =>
    obtain ⟨m, h4, h5⟩ := h
    exact away_disj hf h5 (hg.off _ _ h4 u b h1 (Nat.lt_of_lt_of_le h2 hg.le)) h3
  | any t e _ _ _ _ => exact absurd rfl (ha _ _ _ _ _ _)
  | obj t e c' =>
    by_cases hb : t = u ∧ refAt E1 Z ρ e = b
    · obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨_, h4⟩ := clear_use (hn _ _ _ rfl)
      obtain ⟨h6, h7⟩ := tidy_cell (hf.tidy t) h3
      intro i hi j hj he
      have h8 := congrArg (fun x => (x - refAt E1 Z ρ e).toNat) he
      simp only [cell_in hj h7 h6] at h8
      rw [sub_shift, BitVec.toNat_add, BitVec.toNat_ofNat] at h8
      have h9 := h.2
      have h10 := h4 c h3
      rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h8
      omega
    · exact away_disj hf h.2 ((hf.apart t _ u b h.1.1 h1).resolve_left hb) h3

theorem away_drop (hf : Fixed E1) {L' : Nat} {a : BitVec 64} {n t : Nat} {b : Ref} {c : Option Nat} (h : AtP E1 A N Z ρ n a (.obj t b c))
    (hl : L' ≤ E1.rk (refAt E1 Z ρ b)) : Away E1 L' a n := by
  intro u e h1 h2 c' h3
  refine away_disj hf h.2 ((hf.apart t _ u e h.1.1 h1).resolve_left fun hb => ?_) h3
  rw [hb.2] at hl
  omega

theorem spans_use (hf : Fixed E1) (hg : Good E1 L A N M H) {k : List (Note × Keep) → Nat → Prop} : ∀ (l : List Span) {hs : List (Note × Keep)} {L0 : Nat},
    L0 ≤ L → SpansH E1 A N Z ρ vs k l hs L0 →
    ∃ hs' L', k hs' L' ∧ L' ≤ L0 ∧ (∀ p, p ∈ l → AskP vs [] p (Held M)) ∧ ∀ p, p ∈ l → p.wr = true → AskP vs [] p (Away E1 L') := by
  intro l
  induction l with
  | nil => exact fun {hs L0} _ h => ⟨hs, L0, h, Nat.le_refl _, fun p hp => (nomatch hp), fun p hp => (nomatch hp)⟩
  | cons p t ih =>
    intro hs L0 hl h
    cases hs with
    | nil => exact h.elim
    | cons nt hs =>
      obtain ⟨nt, how⟩ := nt
      obtain ⟨h1, h2⟩ := h
      have h3 : AskP vs [] p (Held M) := askP_mono (fun a n _ h => at_mapped hg h) h1
      cases hw : p.wr with
      | false =>
        rw [hw] at h2
        obtain ⟨hs', L', a1, a2, a3, a4⟩ := ih hl h2
        refine ⟨hs', L', a1, a2, fun q hq => ?_, fun q hq h => ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact h3
          · exact a3 q hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · rw [hw] at h; cases h
          · exact a4 q hq h
      | true =>
        rw [hw] at h2
        dsimp only at h2
        have key : ∃ L1, L1 ≤ L0 ∧ SpansH E1 A N Z ρ vs k t hs L1 ∧ AskP vs [] p (Away E1 L1) := by
          cases how with
          | put => cases nt <;> exact h2.elim
          | safe =>
            cases nt with
            | any _ _ _ _ _ _ => exact h2.elim
            | buf i => exact ⟨L0, Nat.le_refl _, h2, askP_mono (fun a n _ h => away_less (away_note hf hg h (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)) hl) h1⟩
            | far t i e => exact ⟨L0, Nat.le_refl _, h2, askP_mono (fun a n _ h => away_less (away_note hf hg h (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)) hl) h1⟩
            | new e => exact ⟨L0, Nat.le_refl _, h2, askP_mono (fun a n _ h => away_less (away_note hf hg h (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)) hl) h1⟩
            | obj t e c => exact ⟨L0, Nat.le_refl _, h2.2, askP_mono (fun a n _ h => away_less (away_note hf hg h.1 (fun _ _ _ h' => by cases h'; exact h.2) (fun _ _ _ _ _ _ h => by cases h)) hl) (askP_and h1 h2.1)⟩
          | drop =>
            cases nt with
            | any _ _ _ _ _ _ => exact h2.elim
            | buf i => exact h2.elim
            | far t i e => exact h2.elim
            | new e => exact h2.elim
            | obj t e c => exact ⟨min L0 (E1.rk (refAt E1 Z ρ e)), Nat.min_le_left _ _, h2 _ (by omega) (by omega) (by omega),
                askP_mono (fun a n _ h => away_drop hf h (Nat.min_le_right _ _)) h1⟩
        obtain ⟨L1, b1, b2, b3⟩ := key
        obtain ⟨hs', L', a1, a2, a3, a4⟩ := ih (Nat.le_trans b1 hl) b2
        refine ⟨hs', L', a1, Nat.le_trans a2 b1, fun q hq => ?_, fun q hq h => ?_⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact h3
          · exact a3 q hq
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact askP_mono (fun a n _ h => away_less h a2) b3
          · exact a4 q hq h

theorem wipe_next {p : Span} {k : Nat → Prop} {nt : Note} {how : Keep} (h : wipeP E1 L Z ρ vs p k nt how) : ∃ L1, k L1 := by
  cases how with
  | put => cases nt <;> exact h.elim
  | safe => cases nt with
    | any _ _ _ _ _ _ => exact h.elim
    | buf i => exact ⟨L, h⟩
    | far t i e => exact ⟨L, h⟩
    | new e => exact ⟨L, h⟩
    | obj t e c => exact ⟨L, h.2⟩
  | drop => cases nt with
    | any _ _ _ _ _ _ => exact h.elim
    | buf i => exact h.elim
    | far t i e => exact h.elim
    | new e => exact h.elim
    | obj t e c => exact ⟨min L (E1.rk (refAt E1 Z ρ e)), h _ (by omega) (by omega) (by omega)⟩

theorem spans_at {k : List (Note × Keep) → Nat → Prop} : ∀ (l : List Span) {hs : List (Note × Keep)} {L0 : Nat}, SpansH E1 A N Z ρ vs k l hs L0 →
    ∀ (i : Nat) (p : Span) (nt : Note) (how : Keep), l[i]? = some p → hs[i]? = some (nt, how) → AskP vs [] p fun a n => AtP E1 A N Z ρ n a nt := by
  intro l
  induction l with
  | nil =>
    intro hs L0 _ i p nt how h1 _
    simp at h1
  | cons q t ih =>
    intro hs L0 h i p nt how h1 h2
    cases hs with
    | nil => exact h.elim
    | cons c hs =>
      obtain ⟨nt', how'⟩ := c
      obtain ⟨h3, h4⟩ := h
      cases i with
      | zero =>
        have h1 : some q = some p := h1
        have h2 : some (nt', how') = some (nt, how) := h2
        cases h1
        cases h2
        exact h3
      | succ i =>
        have key : ∃ L1, SpansH E1 A N Z ρ vs k t hs L1 := by
          cases hw : q.wr with
          | false => rw [hw] at h4; exact ⟨L0, h4⟩
          | true => rw [hw] at h4; exact wipe_next h4
        obtain ⟨L1, h5⟩ := key
        exact ih h5 i p nt how h1 h2

theorem disj_pair {a b r q : BitVec 64} {n m k l : Nat} (hd : Disj r k q l) (h1 : (a - r).toNat + n ≤ k) (h2 : (b - q).toNat + m ≤ l) (hn : 0 < n) (hm : 0 < m) :
    m ≤ (a - b).toNat ∧ n ≤ (b - a).toNat := by
  have le (x y c : BitVec 64) : (x - c).toNat ≤ (x - y).toNat + (y - c).toNat := by
    have h : x - c = (x - y) + (y - c) := by bv_omega
    rw [h, BitVec.toNat_add]
    exact Nat.mod_le _ _
  constructor
  · refine Nat.le_of_not_lt fun h => hd a (by omega) ?_
    have := le a b q
    omega
  · refine Nat.le_of_not_lt fun h => hd b ?_ (by omega)
    have := le b a r
    omega

theorem flip_disj {a b : BitVec 64} {x y : Nat} (h : Disj a x b y) : Disj b y a x := fun c h1 h2 => h c h2 h1

theorem parted_ok (hf : Fixed E1) (hg : Good E1 L A N M H) {a b : BitVec 64} {n m : Nat} {nt nt' : Note} (hp : parted nt nt' = true) (hn : 0 < n) (hm : 0 < m)
    (h : AtP E1 A N Z ρ n a nt) (h' : AtP E1 A N Z ρ m b nt') : m ≤ (a - b).toNat ∧ n ≤ (b - a).toNat := by
  have no {p : Prop} (h : false = true) : p := nomatch h
  cases nt with
  | any _ _ _ _ _ _ => cases nt' <;> exact no hp
  | buf i => cases nt' with
    | buf _ => exact no hp
    | far _ _ _ => exact no hp
    | any _ _ _ _ _ _ => exact no hp
    | new e => obtain ⟨k, h1, h2⟩ := h'; exact disj_pair (flip_disj (hg.nbuf _ _ h1 i)) h h2 hn hm
    | obj t e c => exact disj_pair (hf.buf i t _ h'.1.1) h h'.2 hn hm
  | new e =>
    obtain ⟨k, h1, h2⟩ := h
    cases nt' with
    | new _ => exact no hp
    | any _ _ _ _ _ _ => exact no hp
    | buf i => exact disj_pair (hg.nbuf _ _ h1 i) h2 h' hn hm
    | obj t e c => exact disj_pair (hg.off _ _ h1 t _ h'.1.1 h'.1.2) h2 h'.2 hn hm
    | far t i e => exact disj_pair (hg.nfar _ _ h1 t _ h'.1.1 h'.1.2 i (far_use h'.2).1) h2 (far_use h'.2).2 hn hm
  | far t i e => cases nt' with
    | buf _ => exact no hp
    | far _ _ _ => exact no hp
    | any _ _ _ _ _ _ => exact no hp
    | new e => obtain ⟨k, h1, h2⟩ := h'; exact disj_pair (flip_disj (hg.nfar _ _ h1 t _ h.1.1 h.1.2 i (far_use h.2).1)) (far_use h.2).2 h2 hn hm
    | obj u e c => exact disj_pair (hf.far t _ u _ h.1.1 h'.1.1 i) (far_use h.2).2 h'.2 hn hm
  | obj t e c => cases nt' with
    | any _ _ _ _ _ _ => exact no hp
    | buf i => exact disj_pair (flip_disj (hf.buf i t _ h.1.1)) h.2 h' hn hm
    | new e => obtain ⟨k, h1, h2⟩ := h'; exact disj_pair (flip_disj (hg.off _ _ h1 t _ h.1.1 h.1.2)) h.2 h2 hn hm
    | far u i e => exact disj_pair (flip_disj (hf.far u _ t _ h'.1.1 h.1.1 i)) h.2 (far_use h'.2).2 hn hm
    | obj u e' c' => exact disj_pair ((hf.apart t _ u _ h.1.1 h'.1.1).resolve_left fun x => absurd x.1 (bne_iff_ne.1 (show (t != u) = true from hp))) h.2 h'.2 hn hm

theorem apart_clear (hf : Fixed E1) (hg : Good E1 L A N M H) {ps : List Span} {hs : List (Note × Keep)}
    (hq : ∀ (i : Nat) (p : Span) (nt : Note) (how : Keep), ps[i]? = some p → hs[i]? = some (nt, how) → AskP vs [] p fun a n => AtP E1 A N Z ρ n a nt) :
    ∀ l : List (Nat × Nat), ApartH vs ps hs l → ClearP vs [] ps l
  | [], _ => trivial
  | (i, j) :: t, h => by
    refine ⟨?_, apart_clear hf hg hq t h.2⟩
    have h1 := h.1
    cases hp : partedAt hs i j with
    | false => rw [hp] at h1; exact h1
    | true =>
      unfold partedAt at hp
      split at hp
      · rename_i nt how nt' how' e1 e2
        split
        · rename_i p q e3 e4
          split
          · exact askP_mono (fun a n hn h2 => askP_mono (fun b m hm h3 => parted_ok hf hg hp hn hm h2 h3) (hq j q nt' how' e4 e2)) (hq i p nt how e3 e1)
          · trivial
        · trivial
      · cases hp

theorem lent_use (hk : Knows M z vs [] D) : ∀ (l : List Span), (∀ p, p ∈ l → p ∈ D.spans) → (∀ p, p ∈ l → AskP vs [] p (Held M)) →
    (l.all fun p => p.ok M z vs && p.lentOk M z vs) = true := by
  intro l hm h
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk.span (hm p hp)
  rw [Bool.and_eq_true]
  refine ⟨h1, ?_⟩
  unfold Span.lentOk
  cases ha : p.asks M z vs with
  | false => rfl
  | true =>
    rw [Bool.not_true, Bool.false_or]
    rcases asks_use hk (hm p hp) ha (h p hp) with ⟨n, o, h6⟩ | ⟨a, h6, h7⟩
    · rw [h6]
    · rw [h6]
      dsimp only
      rw [Bool.and_eq_true, Bool.or_eq_true]
      constructor
      · cases hz : p.zero with
        | false => exact .inl rfl
        | true => exact nomatch (h5 hz).2.1
      · rcases Nat.eq_zero_or_pos (p.len M z vs) with h0 | h0
        · rw [h0]; rfl
        · exact (allIn_iff _ _).2 (h7 h0)

theorem hit_use (hk : Knows M z vs [] D) {r x : BitVec 64} {K : BitVec 64 → Nat → Prop} (h : ∀ p, p ∈ D.spans → p.wr = true → AskP vs [] p K)
    (hx : (D.writes M z vs r).any (lentHit x) = true) : ∃ a n, K a n ∧ (x - a).toNat < n := by
  rw [List.any_eq_true] at hx
  obtain ⟨w, h1, h2⟩ := hx
  unfold Deal.writes at h1
  rw [List.mem_filterMap] at h1
  obtain ⟨q, h3, h4⟩ := h1
  unfold Span.write at h4
  split at h4
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    dsimp only at h4
    rcases asks_use hk h3 hc.2 (h q h3 hc.1) with ⟨n, o, h6⟩ | ⟨a, h6, h7⟩
    · rw [h6] at h4; cases h4; cases h2
    · rw [h6] at h4
      cases h4
      have h8 : (x - (a + q.from_ M z vs)).toNat < q.len M z vs := Nat.le_of_ble_eq_true h2
      exact ⟨_, _, h7 (by omega), h8⟩
  · cases h4

theorem good_map {L' : Nat} {M' : Mem} (hg : Good E1 L A N M H) (h : ∀ x, (M x).isSome = true → (M' x).isSome = true) (hl : L' ≤ L)
    (hc : ∀ t b, E1.T t b → E1.rk b < L' → ∀ p, p ∈ (shapeAt E1.S t).cells → CellP E1 M' b p) : Good E1 L' A N M' H where
  bufs i x hx := h x (hg.bufs i x hx)
  objs t b h1 h2 x hx := h x (hg.objs t b h1 h2 x hx)
  fars t b h1 h2 i h3 x hx := h x (hg.fars t b h1 h2 i h3 x hx)
  news b n h1 x hx := h x (hg.news b n h1 x hx)
  off := hg.off
  cells := hc
  le := Nat.le_trans hl hg.le
  blk := hg.blk
  two := hg.two
  nbuf := hg.nbuf
  nfar := hg.nfar
  heap := hg.heap

theorem cell_same {M' : Mem} {b : BitVec 64} {p : Nat × Cell} (h : ∀ j, j < p.2.bytes → M (b + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) = M' (b + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (hc : CellP E1 M b p) : CellP E1 M' b p := by
  obtain ⟨o, c⟩ := p
  cases c with
  | link u null chain g =>
    obtain ⟨x, h1, h2⟩ := hc
    exact ⟨x, (read_congr (mw := .x) h).symm.trans h1, h2⟩
  | val mw' j => exact (read_congr h).symm.trans hc

def noted (D : Deal) (M z : Mem) (vs : List Got) (a : Answer) : Mem := fun x =>
  (M x).map fun b => if D.tidy && !(D.writes M z vs a.r).any (lentHit x) then b else a.m x

theorem noted_some {a : Answer} {x : BitVec 64} : (noted D M z vs a x).isSome = (M x).isSome := Option.isSome_map

theorem noted_same (ht : D.tidy = true) {a : Answer} {x : BitVec 64} (h : (D.writes M z vs a.r).any (lentHit x) = false) : noted D M z vs a x = M x := by
  unfold noted
  rw [ht, h]
  cases M x <;> rfl

theorem noted_good (hg : Good E1 L A N M H) (hk : Knows M z vs [] D) {L' : Nat} (hl : L' ≤ L)
    (h : ∀ p, p ∈ D.spans → p.wr = true → AskP vs [] p (Away E1 L')) (a : Answer) : Good E1 (if D.tidy then L' else 0) A N (noted D M z vs a) H := by
  refine good_map hg (fun x hx => noted_some.trans hx) (by split <;> omega) fun t b h1 h2 p h3 => ?_
  split at h2
  · rename_i ht
    refine cell_same (fun j hj => (noted_same ht ?_).symm) (hg.cells t b h1 (Nat.lt_of_lt_of_le h2 hl) p h3)
    rw [← Bool.not_eq_true]
    intro hx
    obtain ⟨c, n, h4, h5⟩ := hit_use hk h hx
    have h6 := h4 t b h1 h2 p h3 _ h5 j hj
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h6
    exact h6 (by rw [BitVec.add_comm, BitVec.sub_add_cancel])
  · exact absurd h2 (Nat.not_lt_zero _)

theorem block_filter {p q : BitVec 64} (h : ¬ q = p) : blockOf (H.filter fun b => b.1 != p) q = blockOf H q := by
  unfold blockOf
  congr 1
  induction H with
  | nil => rfl
  | cons c t ih =>
    rw [List.filter_cons]
    cases hc : (c.1 != p) with
    | true =>
      rw [ite_eq_left rfl, List.find?_cons, List.find?_cons, ih]
    | false =>
      have h1 : c.1 = p := by simpa using hc
      rw [List.find?_cons, show (c.1 == q) = false from beq_eq_false_iff_ne.2 fun h2 => h (h2.symm.trans h1)]
      exact ih

def without (M : Mem) (p : BitVec 64) (m : Nat) : Mem := fun x => if (x - p).toNat < m then none else M x

theorem without_mapped {p q : BitVec 64} {n m k : Nat} (h : Mapped M q n) (hd : Disj q n p k) (hm : m ≤ k) : Mapped (without M p m) q n := fun x hx => by
  unfold without
  rw [ite_eq_right (fun h1 => hd x hx (Nat.lt_of_lt_of_le h1 hm))]
  exact h x hx

theorem self_in (b : BitVec 64) {n : Nat} (h : 0 < n) : (b - b).toNat < n := by
  rw [BitVec.sub_self]
  exact h

theorem free_obj (hf : Fixed E1) (hg : Good E1 L A N M H) {t m : Nat} {p : BitVec 64} (ht : E1.T t p) (hr : E1.rk p < A) (hm : m ≤ (shapeAt E1.S t).size)
    {L' : Nat} (hl : L' ≤ L) (hl' : L' ≤ E1.rk p) : Good E1 L' (E1.rk p) (fun b n => 0 < n ∧ N b n) (without M p m) (H.filter fun b => b.1 != p) := by
  have ne {u : Nat} {b : BitVec 64} (h1 : E1.T u b) (h2 : E1.rk b < E1.rk p) : Disj b (shapeAt E1.S u).size p (shapeAt E1.S t).size :=
    (hf.apart u b t p h1 ht).resolve_left fun h => by rw [h.2] at h2; omega
  have pos : 0 < (shapeAt E1.S t).size := by
    have := hf.tidy t
    unfold tidyShape at this
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at this
    exact this.1.1.1
  have nb {b : BitVec 64} {n : Nat} (h1 : 0 < n) (h2 : N b n) : ¬ b = p := fun h => hg.off b n h2 t p ht hr p (by rw [h]; exact self_in p h1) (self_in p pos)
  refine ⟨fun i => without_mapped (hg.bufs i) (hf.buf i t p ht) hm, fun u b h1 h2 => without_mapped (hg.objs u b h1 (by omega)) (ne h1 h2) hm,
    fun u b h1 h2 i h3 => without_mapped (hg.fars u b h1 (by omega) i h3) (hf.far u b t p h1 ht i) hm,
    fun b n h1 => without_mapped (hg.news b n h1.2) (hg.off b n h1.2 t p ht hr) hm, fun b n h1 u c h2 h3 => hg.off b n h1.2 u c h2 (by omega), fun u b h1 h2 c h3 => ?_, hl',
    fun b n h1 => ?_, fun b n c k h1 h2 => hg.two b n c k h1.2 h2.2, fun b n h1 => hg.nbuf b n h1.2, fun b n h1 u c h2 h3 => hg.nfar b n h1.2 u c h2 (by omega), fun u b h1 h2 h3 => ?_⟩
  · refine cell_same (fun j hj => ?_) (hg.cells u b h1 (by omega) c h3)
    obtain ⟨h4, h5⟩ := tidy_cell (hf.tidy u) h3
    unfold without
    rw [ite_eq_right fun h6 => ne h1 (by omega) _ (by rw [cell_in hj h5 h4]; omega) (Nat.lt_of_lt_of_le h6 hm)]
  · rw [block_filter (nb h1.1 h1.2)]
    exact hg.blk b n h1.2
  · rw [block_filter fun h => by rw [h] at h2; omega]
    exact hg.heap u b h1 (by omega) h3

theorem no_heap {S : List Shape} (h : noHeap S = true) (t : Nat) : (shapeAt S t).heap = false := by
  unfold shapeAt
  rw [List.getD_eq_getElem?_getD]
  cases hs : S[t]? with
  | none => rfl
  | some s =>
    have := List.all_eq_true.1 h s (List.mem_of_getElem? hs)
    rw [Option.getD_some]
    cases hh : s.heap with
    | false => rfl
    | true => rw [hh] at this; cases this

theorem free_new (hf : Fixed E1) (hg : Good E1 L A N M H) {n m : Nat} {p : BitVec 64} (hn : N p n) (h0 : 0 < n ∨ noHeap E1.S = true) (hm : m ≤ n) :
    Good E1 L A (fun b k => ¬ b = p ∧ N b k) (without M p m) (H.filter fun b => b.1 != p) := by
  have flip {a b : BitVec 64} {x y : Nat} (h : Disj a x b y) : Disj b y a x := fun c h1 h2 => h c h2 h1
  have no {b : BitVec 64} {k : Nat} (h : ¬ b = p) (hb : N b k) : Disj b k p n := (hg.two b k p n hb hn).resolve_left fun h1 => h h1.1
  have ob {u : Nat} {b : BitVec 64} (h1 : E1.T u b) (h2 : E1.rk b < A) : Disj b (shapeAt E1.S u).size p n := flip (hg.off p n hn u b h1 h2)
  refine ⟨fun i => without_mapped (hg.bufs i) (flip (hg.nbuf p n hn i)) hm, fun u b h1 h2 => without_mapped (hg.objs u b h1 h2) (ob h1 h2) hm,
    fun u b h1 h2 i h3 => without_mapped (hg.fars u b h1 h2 i h3) (flip (hg.nfar p n hn u b h1 h2 i h3)) hm,
    fun b k h1 => without_mapped (hg.news b k h1.2) (no h1.1 h1.2) hm, fun b k h1 => hg.off b k h1.2, fun u b h1 h2 c h3 => ?_, hg.le,
    fun b k h1 => ?_, fun b k c j h1 h2 => hg.two b k c j h1.2 h2.2, fun b k h1 => hg.nbuf b k h1.2, fun b k h1 => hg.nfar b k h1.2, fun u b h1 h2 h3 => ?_⟩
  · refine cell_same (fun j hj => ?_) (hg.cells u b h1 h2 c h3)
    obtain ⟨h4, h5⟩ := tidy_cell (hf.tidy u) h3
    unfold without
    rw [ite_eq_right fun h6 => ob h1 (Nat.lt_of_lt_of_le h2 hg.le) _ (by rw [cell_in hj h5 h4]; omega) (Nat.lt_of_lt_of_le h6 hm)]
  · rw [block_filter h1.1]
    exact hg.blk b k h1.2
  · rw [block_filter fun h => ?_]
    · exact hg.heap u b h1 h2 h3
    · refine ob h1 h2 p ?_ (self_in p (h0.resolve_right fun h4 => by rw [no_heap h4] at h3; cases h3))
      rw [h]
      have := hf.tidy u
      unfold tidyShape at this
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at this
      exact self_in p this.1.1.1

def within (M : Mem) (v : BitVec 64) (s : Nat) (m : BitVec 64 → BitVec 8) : Mem := fun x => if (x - v).toNat < s then some (m x) else M x

theorem block_cons {v q : BitVec 64} {s : Nat} (h : ¬ q = v) : blockOf ((v, s) :: H) q = blockOf H q := by
  unfold blockOf
  rw [List.find?_cons, show (((v, s) : BitVec 64 × Nat).1 == q) = false from beq_eq_false_iff_ne.2 fun h2 => h h2.symm]

theorem block_head {v : BitVec 64} {s : Nat} : blockOf ((v, s) :: H) v = some s := by
  unfold blockOf
  rw [List.find?_cons, show (((v, s) : BitVec 64 × Nat).1 == v) = true from beq_self_eq_true v]
  rfl

theorem fresh_good (hf : Fixed E1) (hg : Good E1 L A N M H) {v : BitVec 64} {s : Nat} {m : BitVec 64 → BitVec 8} (h0 : ¬ v = 0#64)
    (hs : ∀ x : BitVec 64, (x - v).toNat < s → M x = none) :
    Good E1 L A (fun b n => (b = v ∧ n = s) ∨ (0 < n ∧ N b n)) (within M v s m) ((v, s) :: H) := by
  have grow {p : BitVec 64} {n : Nat} (h : Mapped M p n) : Mapped (within M v s m) p n := fun x hx => by
    unfold within
    split
    · rfl
    · exact h x hx
  have apart {p : BitVec 64} {n : Nat} (h : Mapped M p n) : Disj v s p n := fun x h1 h2 => by
    have := h x h2
    rw [hs x h1] at this
    cases this
  have flip {a b : BitVec 64} {x y : Nat} (h : Disj a x b y) : Disj b y a x := fun c h1 h2 => h c h2 h1
  have small {b : BitVec 64} {n : Nat} (h : Mapped M b n) (h1 : 0 < n) (hb : b = v) : s = 0 := by
    rcases Nat.eq_zero_or_pos s with h2 | h2
    · exact h2
    · exact absurd (self_in v h2) fun h3 => apart h v h3 (by rw [hb]; exact self_in v h1)
  have old {b : BitVec 64} {n : Nat} (h : Mapped M b n) (h1 : 0 < n) (h2 : ∃ k, k ≤ n ∧ blockOf H b = some k) : ∃ k, k ≤ n ∧ blockOf ((v, s) :: H) b = some k := by
    by_cases hb : b = v
    · refine ⟨s, ?_, by rw [hb]; exact block_head⟩
      rw [small h h1 hb]
      exact Nat.zero_le _
    · rw [block_cons hb]
      exact h2
  refine ⟨fun i => grow (hg.bufs i), fun u b h1 h2 => grow (hg.objs u b h1 h2), fun u b h1 h2 i h3 => grow (hg.fars u b h1 h2 i h3), fun b n h1 => ?_, fun b n h1 u c h2 h3 => ?_,
    fun u b h1 h2 c h3 => ?_, hg.le, fun b n h1 => ?_, fun b n c k h1 h2 => ?_, fun b n h1 i => ?_, fun b n h1 u c h2 h3 i h4 => ?_, fun u b h1 h2 h3 => ?_⟩
  · rcases h1 with ⟨rfl, rfl⟩ | h1
    · intro x hx
      unfold within
      rw [ite_eq_left hx]
      rfl
    · exact grow (hg.news b n h1.2)
  · rcases h1 with ⟨rfl, rfl⟩ | h1
    · exact apart (hg.objs u c h2 h3)
    · exact hg.off b n h1.2 u c h2 h3
  · refine cell_same (fun j hj => ?_) (hg.cells u b h1 h2 c h3)
    obtain ⟨h4, h5⟩ := tidy_cell (hf.tidy u) h3
    unfold within
    rw [ite_eq_right fun h6 => apart (hg.objs u b h1 (Nat.lt_of_lt_of_le h2 hg.le)) _ h6 (by rw [cell_in hj h5 h4]; omega)]
  · rcases h1 with ⟨rfl, rfl⟩ | h1
    · exact ⟨h0, n, Nat.le_refl _, block_head⟩
    · exact ⟨(hg.blk b n h1.2).1, old (hg.news b n h1.2) h1.1 (hg.blk b n h1.2).2⟩
  · rcases h1 with ⟨rfl, rfl⟩ | h1 <;> rcases h2 with ⟨rfl, rfl⟩ | h2
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (apart (hg.news c k h2.2))
    · exact .inr (flip (apart (hg.news b n h1.2)))
    · exact hg.two b n c k h1.2 h2.2
  · rcases h1 with ⟨rfl, rfl⟩ | h1
    · exact apart (hg.bufs i)
    · exact hg.nbuf b n h1.2 i
  · rcases h1 with ⟨rfl, rfl⟩ | h1
    · exact apart (hg.fars u c h2 h3 i h4)
    · exact hg.nfar b n h1.2 u c h2 h3 i h4
  · have := hf.tidy u
    unfold tidyShape at this
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff] at this
    exact old (hg.objs u b h1 h2) this.1.1.1 (hg.heap u b h1 h2 h3)

theorem back_fresh {s : Size} (hb : D.back = .fresh s) (hk : Knows M z vs [] D) : s.ev M z vs 0 = sizeN vs [] s ∧ s.ok M z vs = true := by
  have h4 := hk.fit
  simp only [fitD, Bool.and_eq_true] at h4
  have mem (r : Nat) (hr : r ∈ D.back.strs) : r ∈ ([] : List (Nat × Nat)).map Prod.fst := hk.all r (mem_once _ _ (List.mem_append_left _ hr))
  rw [hb] at h4 mem
  exact (sizeN_ok hk.str mem h4.1).symm

theorem lend_eq {a : Answer} : D.lend M z H vs a = fun x => if inBlock (D.given M z vs a.r) x then some (a.m x) else if inBlock (D.freed H vs a.r) x then none else noted D M z vs a x := rfl

theorem deal_h (hf : Fixed E1) {hs : List (Note × Keep)} {n pc g up : Nat} {as : List Given} {ans : List Answer}
    {k : BitVec 64 → BitVec 64 → Nat → Nat → Blocks1 → List (Note × Keep) → Prop} (hg : Good E1 L A N M H)
    (h : DealH E1 L A N Z ρ D (as.map (Given.ev ρ)) hs k) :
    (∃ e, (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, H⟩ = .error e ∧ (e = .inner ∨ e = .asked ∨ (e = .gone pc ∧ D.gone = true))) ∨
      ∃ v d M' u z' H' L' A' N' hs', (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, H⟩ = .ok ⟨n + 2, (ρ.set n (.x v)).set (n + 1) (.x d), M', u, z', H'⟩ ∧
        k v d L' A' N' hs' ∧ Good E1 L' A' N' M' H' := by
  generalize hvs : as.map (Given.ev ρ) = vs at h
  unfold DealH at h
  split at h
  case h_2 => exact h.elim
  rename_i hfit hstrs hcells
  have hall : D.all M z vs = some vs := by
    unfold Deal.all
    rw [hcells]
    show some (vs ++ []) = _
    rw [List.append_nil]
  cases hown : D.ownOk M z vs with
  | false => exact .inl ⟨.inner, by simp only [Move.run, hvs, hall, hown, Bool.false_eq_true, ite_false], .inl rfl⟩
  | true =>
    have hk : Knows M z vs [] D := ⟨fun i hi => (by cases hi), fun r hr => (by rw [hstrs] at hr; cases hr), hfit⟩
    obtain ⟨hs', L', h1, h2, h3, h4⟩ := spans_use hf hg D.spans (Nat.le_refl _) h
    obtain ⟨h5, h6⟩ := h1
    have h5 := apart_clear hf hg (spans_at D.spans h) D.apart h5
    have hneed : D.back.ok M z vs = true := by
      have h4 := hk.fit
      simp only [fitD, Bool.and_eq_true] at h4
      have mem (r : Nat) (hr : r ∈ D.back.strs) : r ∈ ([] : List (Nat × Nat)).map Prod.fst := hk.all r (mem_once _ _ (List.mem_append_left _ hr))
      unfold Back.ok
      cases hb : D.back with
      | any => rfl
      | same i => rfl
      | between w s s' =>
        rw [hb] at h4 mem
        have h4 : (fitS vs s && fitS vs s') = true := h4.1
        rw [Bool.and_eq_true] at h4
        show (s.ok M z vs && s'.ok M z vs) = true
        rw [Bool.and_eq_true]
        exact ⟨(sizeN_ok hk.str (fun r hr => mem r (List.mem_append_left _ hr)) h4.1).1, (sizeN_ok hk.str (fun r hr => mem r (List.mem_append_right _ hr)) h4.2).1⟩
      | is w s | upTo w s | signed w s | inside i s | into i s | fresh s =>
        rw [hb] at h4 mem
        exact (sizeN_ok hk.str mem h4.1).1
    have hlent (hfr : D.freesOk H vs = true) : D.lentOk M z H vs = true := by
      unfold Deal.lentOk Deal.needOk
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨⟨hneed, lent_use hk _ (fun _ h => h) h3⟩, hfr⟩, A64Safe.clear_use hk _ h5⟩
    have step (hfr : D.freesOk H vs = true)
        (next : ∀ a : Answer, D.gone = false → D.back.said M z vs a.r = true → ∃ L2 A2 N2 hs2, k a.r a.d L2 A2 N2 hs2 ∧ Good E1 L2 A2 N2 (D.lend M z H vs a) (D.heap M z H vs a)) :
        (∃ e, (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, H⟩ = .error e ∧ (e = .inner ∨ e = .asked ∨ (e = .gone pc ∧ D.gone = true))) ∨
          ∃ v d M' u z' H' L' A' N' hs', (Move.deal pc g D up as).run ⟨n, ρ, M, ans, z, H⟩ = .ok ⟨n + 2, (ρ.set n (.x v)).set (n + 1) (.x d), M', u, z', H'⟩ ∧
            k v d L' A' N' hs' ∧ Good E1 L' A' N' M' H' := by
      have hl := hlent hfr
      cases hgo : D.gone with
      | true => exact .inl ⟨.gone pc, by simp only [Move.run, hvs, hall, hown, hl, hgo, ite_true], .inr (.inr ⟨rfl, rfl⟩)⟩
      | false =>
        cases ans with
        | nil => exact .inl ⟨.asked, by simp only [Move.run, hvs, hall, hown, hl, hgo, Bool.false_eq_true, ite_true, ite_false], .inr (.inl rfl)⟩
        | cons a u =>
          cases hsd : D.back.said M z vs a.r with
          | false => exact .inl ⟨.asked, by simp only [Move.run, hvs, hall, hown, hl, hgo, hsd, Bool.false_eq_true, ite_true, ite_false], .inr (.inl rfl)⟩
          | true =>
            obtain ⟨L2, A2, N2, hs2, h7, h8⟩ := next a hgo hsd
            exact .inr ⟨a.r, a.d, D.lend M z H vs a, u, D.own M z vs up a, D.heap M z H vs a, L2, A2, N2, hs2,
              by simp only [Move.run, hvs, hall, hown, hl, hgo, hsd, Bool.false_eq_true, ite_true, ite_false], h7, h8⟩
    have hn (a : Answer) := noted_good hg hk h2 h4 a
    have tail {L1 A1 : Nat} {N1 : Blocks1} {hs1 : List (Note × Keep)} (hgo : D.gone = false) (a : Answer) (hsd : D.back.said M z vs a.r = true) {M1 : Mem} {H1 : HeapB}
        (hm : D.lend M z H vs a = fun x => if inBlock (D.given M z vs a.r) x then some (a.m x) else M1 x)
        (hh : D.heap M z H vs a = match D.given M z vs a.r with | some b => b :: H1 | none => H1)
        (hdom : D.frees = none → ∀ x, M x = none → M1 x = none)
        (hq : match D.gone with
          | true => True
          | false => match D.tidy with
            | true => BackH D vs N1 fun v d N => k v d L1 A1 N hs1
            | false => BackH D vs N1 fun v d N => k v d 0 A1 N hs1)
        (hG : Good E1 (if D.tidy then L1 else 0) A1 N1 M1 H1) :
        ∃ L2 A2 N2 hs2, k a.r a.d L2 A2 N2 hs2 ∧ Good E1 L2 A2 N2 (D.lend M z H vs a) (D.heap M z H vs a) := by
      rw [hgo] at hq
      have hq : BackH D vs N1 fun v d N => k v d (if D.tidy then L1 else 0) A1 N hs1 := by
        cases ht : D.tidy <;> rw [ht] at hq <;> exact hq
      rw [hm, hh]
      have plain (hb : ∀ s, D.back ≠ .fresh s) : ∃ L2 A2 N2 hs2, k a.r a.d L2 A2 N2 hs2 ∧
          Good E1 L2 A2 N2 (fun x => if inBlock (D.given M z vs a.r) x then some (a.m x) else M1 x) (match D.given M z vs a.r with | some b => b :: H1 | none => H1) := by
        have hgi : D.given M z vs a.r = none := by
          unfold Deal.given
          split
          · rename_i s hs
            exact absurd hs (hb s)
          · rfl
        rw [hgi]
        refine ⟨_, _, N1, hs1, back_use hk ?_ hsd, hG⟩
        have hq' := hq
        unfold BackH at hq'
        split at hq'
        · rename_i s hs
          exact absurd hs (hb s)
        · exact hq' a.r a.d
      cases hb : D.back with
      | fresh s =>
        unfold BackH at hq
        rw [hb] at hq
        dsimp only at hq
        split at hq
        · exact hq.elim
        · rename_i hfr
          obtain ⟨hev, _⟩ := back_fresh hb hk
          unfold Back.said at hsd
          rw [hb] at hsd
          dsimp only at hsd
          by_cases h0 : a.r = 0#64
          · have hgi : D.given M z vs a.r = none := by
              unfold Deal.given
              rw [hb]
              exact ite_eq_left (beq_iff_eq.2 h0)
            rw [hgi]
            exact ⟨_, _, N1, _, hq a.r a.d N1 (fun _ _ _ h => h) (fun h => absurd h0 h) (fun h => absurd h0 h)
              (fun b n h1 _ _ h2 => (hG.blk b n h1).1 (h2.trans h0)), hG⟩
          · have hgi : D.given M z vs a.r = some (a.r, sizeN vs [] s) := by
              unfold Deal.given
              rw [hb, ← hev]
              exact ite_eq_right (fun h => h0 (beq_iff_eq.1 h))
            rw [hgi]
            rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hsd
            obtain ⟨h7, h8⟩ := hsd.resolve_left h0
            rw [hev] at h7 h8
            have h9 : ∀ x : BitVec 64, (x - a.r).toNat < sizeN vs [] s → M1 x = none := fun x hx => by
              refine hdom hfr x ?_
              have := (noneIn_iff _ _).1 h8 _ hx
              rwa [← add_of_sub] at this
            have h10 := fresh_good hf hG (m := a.m) h0 h9
            refine ⟨_, _, fun b n => (b = a.r ∧ n = sizeN vs [] s) ∨ (0 < n ∧ N1 b n), hs1, hq a.r a.d _ (fun b n h1 h2 => .inr ⟨h1, h2⟩) (fun _ => .inl ⟨rfl, rfl⟩) (fun _ => Nat.le_of_ble_eq_true h7) (fun b n h1 h2 h3 h4 => ?_), ?_⟩
            · have h11 := hG.news b n h1 b (self_in b h2)
              rw [h4, h9 a.r (self_in a.r h3)] at h11
              cases h11
            · have h12 : (fun x => if inBlock (some (a.r, sizeN vs [] s)) x = true then some (a.m x) else M1 x) = within M1 a.r (sizeN vs [] s) a.m := by
                funext x
                unfold inBlock within
                by_cases hx : (x - a.r).toNat < sizeN vs [] s
                · rw [ite_eq_left hx, ite_eq_left (show Nat.blt _ _ = true from Nat.ble_eq_true_of_le hx)]
                · rw [ite_eq_right hx]
                  exact ite_eq_right fun h => hx (Nat.le_of_ble_eq_true h)
              rw [h12]
              exact h10
      | any => exact plain fun s h => by rw [hb] at h; cases h
      | same i => exact plain fun s h => by rw [hb] at h; cases h
      | is w s => exact plain fun s h => by rw [hb] at h; cases h
      | upTo w s => exact plain fun s h => by rw [hb] at h; cases h
      | between w s s' => exact plain fun s h => by rw [hb] at h; cases h
      | signed w s => exact plain fun s h => by rw [hb] at h; cases h
      | inside i s => exact plain fun s h => by rw [hb] at h; cases h
      | into i s => exact plain fun s h => by rw [hb] at h; cases h
    have nofree (a : Answer) (h : D.freed H vs a.r = none) (hd : D.frees = none ∨ True) : D.lend M z H vs a = (fun x => if inBlock (D.given M z vs a.r) x then some (a.m x) else noted D M z vs a x) ∧
        D.heap M z H vs a = (match D.given M z vs a.r with | some b => b :: H | none => H) := by
      refine ⟨?_, ?_⟩
      · rw [lend_eq]
        funext x
        rw [h]
        rfl
      · unfold Deal.heap
        rw [h]
        cases D.given M z vs a.r <;> rfl
    have dom (a : Answer) : ∀ x, M x = none → noted D M z vs a x = none := fun x hx => by unfold noted; rw [hx]; rfl
    unfold FreeH at h6
    split at h6
    · rename_i hfr
      refine step (by unfold Deal.freesOk; rw [hfr]) fun a hgo hsd => ?_
      obtain ⟨h7, h8⟩ := nofree a (by unfold Deal.freed; rw [hfr]) (.inl hfr)
      exact tail hgo a hsd h7 h8 (fun _ => dom a) h6 (hn a)
    · rename_i i hfr
      have nofresh (hgo : D.gone = false) {N1 : Blocks1} {k1 k2 : BitVec 64 → BitVec 64 → Blocks1 → Prop} (hq : match D.tidy with | true => BackH D vs N1 k1 | false => BackH D vs N1 k2) :
          ∀ s, D.back ≠ .fresh s := fun s hb => by
        have key {k : BitVec 64 → BitVec 64 → Blocks1 → Prop} (h : BackH D vs N1 k) : False := by
          unfold BackH at h
          rw [hb] at h
          dsimp only at h
          rw [hfr] at h
          exact h
        cases ht : D.tidy <;> rw [ht] at hq <;> exact key hq
      have frd (a : Answer) (p : BitVec 64) (hp : argAt vs i = .val (.x p)) (hb : ∀ s, D.back ≠ .fresh s) :
          D.freed H vs a.r = if p == 0#64 then none else (blockOf H p).map fun n => (p, n) := by
        unfold Deal.freed
        rw [hfr]
        dsimp only
        rw [hp]
        cases hb' : D.back with
        | fresh s => exact absurd hb' (hb s)
        | any => rfl
        | same i => rfl
        | is w s => rfl
        | upTo w s => rfl
        | between w s s' => rfl
        | signed w s => rfl
        | inside i s => rfl
        | into i s => rfl
      have gone_mem (a : Answer) {p : BitVec 64} {m : Nat} (h : D.freed H vs a.r = some (p, m)) (hb : ∀ s, D.back ≠ .fresh s) :
          D.lend M z H vs a = (fun x => if inBlock (D.given M z vs a.r) x then some (a.m x) else without (noted D M z vs a) p m x) ∧
          D.heap M z H vs a = (match D.given M z vs a.r with | some b => b :: (H.filter fun b => b.1 != p) | none => (H.filter fun b => b.1 != p)) := by
        refine ⟨?_, ?_⟩
        · rw [lend_eq]
          funext x
          rw [h]
          unfold inBlock without
          dsimp only
          congr 1
          by_cases hx : (x - p).toNat < m
          · rw [ite_eq_left hx, ite_eq_left (show Nat.blt _ _ = true from Nat.ble_eq_true_of_le hx)]
          · rw [ite_eq_right hx]
            exact ite_eq_right fun h => hx (Nat.le_of_ble_eq_true h)
        · unfold Deal.heap
          rw [h]
          cases D.given M z vs a.r <;> rfl
      split at h6
      · rename_i t b c how hs1 p hp
        obtain ⟨⟨h7, h8⟩, h9⟩ := h6
        by_cases h0 : p = 0#64
        · refine step (by unfold Deal.freesOk; rw [hfr]; dsimp only; rw [hp]; dsimp only; rw [h0]; rfl) fun a hgo hsd => ?_
          have h10 := h9 (min L' (E1.rk p)) (by omega) (by omega) (by omega) N (fun _ _ _ h => h)
          have hz : E1.rk p = 0 := by rw [h0]; exact hf.zero
          have hb := nofresh hgo (by rw [hgo] at h10; exact h10)
          obtain ⟨h11, h12⟩ := nofree a (by rw [frd a p hp hb, h0]; rfl) (.inr trivial)
          refine tail hgo a hsd h11 h12 (fun _ => dom a) h10 ?_
          have h13 := hn a
          refine ⟨h13.bufs, fun t b _ h => ?_, fun t b _ h => ?_, h13.news, fun b n h1 t c _ h => ?_, fun t b _ h => ?_, ?_, h13.blk, h13.two, h13.nbuf, fun b n _ t c _ h => ?_, fun t b _ h => ?_⟩
          · omega
          · omega
          · omega
          · split at h <;> omega
          · split <;> omega
          · omega
          · omega
        · obtain ⟨h10, h11⟩ := h8 h0
          obtain ⟨m, h12, h13⟩ := hg.heap t p h10 h11 h7
          refine step (by unfold Deal.freesOk; rw [hfr]; dsimp only; rw [hp]; dsimp only; rw [h13]; exact Bool.or_true _) fun a hgo hsd => ?_
          have h14 := h9 (min L' (E1.rk p)) (by omega) (by omega) (by omega) (fun b n => 0 < n ∧ N b n) (fun _ _ h1 h2 => ⟨h1, h2⟩)
          have hb := nofresh hgo (by rw [hgo] at h14; exact h14)
          obtain ⟨h15, h16⟩ := gone_mem a (p := p) (m := m) (by rw [frd a p hp hb, h13, ite_eq_right fun h => h0 (beq_iff_eq.1 h)]; rfl) hb
          refine tail hgo a hsd h15 h16 (fun h => by rw [hfr] at h; cases h) h14 ?_
          exact free_obj hf (hn a) h10 h11 h12 (by split <;> omega) (by split <;> omega)
      · rename_i b how hs1 p hp
        obtain ⟨h8, h9⟩ := h6
        by_cases h0 : p = 0#64
        · refine step (by unfold Deal.freesOk; rw [hfr]; dsimp only; rw [hp]; dsimp only; rw [h0]; rfl) fun a hgo hsd => ?_
          have h10 := h9 N (fun _ _ _ h => h)
          have hb := nofresh hgo (by rw [hgo] at h10; exact h10)
          obtain ⟨h11, h12⟩ := nofree a (by rw [frd a p hp hb, h0]; rfl) (.inr trivial)
          exact tail hgo a hsd h11 h12 (fun _ => dom a) h10 (hn a)
        · have h8' : ∃ n, N p n ∧ (0 < n ∨ noHeap E1.S = true) := by
            cases hh : noHeap E1.S with
            | true =>
              rw [hh] at h8
              obtain ⟨n, h⟩ := h8 h0
              exact ⟨n, h, .inr rfl⟩
            | false =>
              rw [hh] at h8
              obtain ⟨n, h, h'⟩ := h8 h0
              exact ⟨n, h, .inl h'⟩
          obtain ⟨n, h10, h11⟩ := h8'
          obtain ⟨_, m, h12, h13⟩ := hg.blk p n h10
          refine step (by unfold Deal.freesOk; rw [hfr]; dsimp only; rw [hp]; dsimp only; rw [h13]; exact Bool.or_true _) fun a hgo hsd => ?_
          have h14 := h9 (fun b n => ¬ b = p ∧ N b n) (fun _ _ h1 h2 => ⟨h1, h2⟩)
          have hb := nofresh hgo (by rw [hgo] at h14; exact h14)
          obtain ⟨h15, h16⟩ := gone_mem a (p := p) (m := m) (by rw [frd a p hp hb, h13, ite_eq_right fun h => h0 (beq_iff_eq.1 h)]; rfl) hb
          exact tail hgo a hsd h15 h16 (fun h => by rw [hfr] at h; cases h) h14 (free_new hf (hn a) h10 h11 h12)
      · exact h6.elim

end A64Safe.Heap
