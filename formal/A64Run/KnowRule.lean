import A64Run.OutStep

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

structure Within (n : Nat) (M z m : Mem) (b : BitVec 64) : Prop where
  lent : ∀ x v, M x = some v → m x = some v
  own : ∀ o v, z o = some v → m (b + o) = some v
  room : ∀ o : BitVec 64, o.toNat < n → (m (b + o)).isSome = true

inductive GotAt (n : Nat) (b : BitVec 64) : Got → Got → Prop
  | val (v : Val) : GotAt n b (.val v) (.val v)
  | own (o : BitVec 64) : GotAt n b (.own n o) (.val (.x (b + o)))

theorem strIn_in {M m : Mem} {d : BitVec 64} (h : ∀ x v, M x = some v → m (d + x) = some v) :
    ∀ (k : Nat) (a : BitVec 64) (n : Nat), strIn M k a = some n → strIn m k (d + a) = some n := by
  intro k
  induction k with
  | zero => exact fun a n h => by cases h
  | succ k ih =>
    intro a n hs
    unfold strIn at hs ⊢
    split at hs
    · cases hs
    · rename_i v hv
      rw [h a v hv]
      dsimp only
      split at hs
      · rename_i h0
        rw [ite_eq_left h0]
        exact hs
      · rename_i h0
        rw [ite_eq_right h0]
        rw [Option.map_eq_some_iff] at hs ⊢
        obtain ⟨j, h1, h2⟩ := hs
        exact ⟨j, by rw [BitVec.add_assoc]; exact ih _ _ h1, h2⟩

theorem strIn_le {M : Mem} : ∀ (k : Nat) (a : BitVec 64) (n : Nat), strIn M k a = some n → n ≤ k := by
  intro k
  induction k with
  | zero => exact fun a n h => by cases h
  | succ k ih =>
    intro a n hs
    unfold strIn at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs; omega
      · rw [Option.map_eq_some_iff] at hs
        obtain ⟨j, h1, h2⟩ := hs
        have := ih _ _ h1
        omega

theorem strIn_back {M m : Mem} {d : BitVec 64} (h : ∀ x v, M x = some v → m (d + x) = some v) :
    ∀ (k l : Nat) (a : BitVec 64) (n : Nat), strIn m k (d + a) = some n → n ≤ l → allIn M l a = true → strIn M k a = some n := by
  intro k
  induction k with
  | zero => exact fun l a n h => by cases h
  | succ k ih =>
    intro l a n hs hl ha
    unfold strIn at hs ⊢
    split at hs
    · cases hs
    · rename_i v hv
      cases l with
      | zero =>
        split at hs
        · cases hs; omega
        · rw [Option.map_eq_some_iff] at hs
          obtain ⟨j, _, h2⟩ := hs
          omega
      | succ l =>
        unfold allIn at ha
        rw [Bool.and_eq_true] at ha
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ha.1
        have hv1 := h a u hu
        rw [hv] at hv1
        cases hv1
        rw [hu]
        dsimp only
        split at hs
        · rename_i h0
          rw [ite_eq_left h0]
          exact hs
        · rename_i h0
          rw [ite_eq_right h0]
          rw [Option.map_eq_some_iff] at hs ⊢
          obtain ⟨j, h1, h2⟩ := hs
          exact ⟨j, ih l _ _ (by rw [← BitVec.add_assoc]; exact h1) (by omega) ha.2, h2⟩

theorem text_same {M m : Mem} {d a : BitVec 64} (h : ∀ x v, M x = some v → m (d + x) = some v) (n : Nat)
    (ha : allIn M (Nat.min n ((strIn M (2 ^ 64) a).getD (2 ^ 64))) a = true) :
    Nat.min n ((strIn m (2 ^ 64) (d + a)).getD (2 ^ 64)) = Nat.min n ((strIn M (2 ^ 64) a).getD (2 ^ 64)) := by
  cases hM : strIn M (2 ^ 64) a with
  | some k => rw [strIn_in h _ _ _ hM]
  | none =>
    cases hm : strIn m (2 ^ 64) (d + a) with
    | none => rfl
    | some k =>
      rw [hM] at ha
      have h1 := strIn_le _ _ _ hm
      have h2 : ¬ k ≤ Nat.min n (2 ^ 64) := fun hk => by
        rw [strIn_back h _ _ _ _ hm hk ha] at hM
        cases hM
      show min n k = min n (2 ^ 64)
      have h2 : ¬ k ≤ min n (2 ^ 64) := h2
      omega

theorem allIn_iff {M : Mem} : ∀ (k : Nat) (a : BitVec 64), allIn M k a = true ↔ ∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true := by
  intro k
  induction k with
  | zero => exact fun a => ⟨fun _ i hi => by omega, fun _ => rfl⟩
  | succ k ih =>
    intro a
    unfold allIn
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1
      | succ i =>
        have := h2 i (by omega)
        rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
          rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, Nat.add_comm]] at this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      · rw [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
          rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, Nat.add_comm]]
        exact h _ (by omega)

theorem noneIn_iff {M : Mem} : ∀ (k : Nat) (a : BitVec 64), noneIn M k a = true ↔ ∀ i, i < k → M (a + BitVec.ofNat 64 i) = none := by
  intro k
  induction k with
  | zero => exact fun a => ⟨fun _ i hi => by omega, fun _ => rfl⟩
  | succ k ih =>
    intro a
    unfold noneIn
    rw [Bool.and_eq_true, ih, Option.isNone_iff_eq_none]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      cases i with
      | zero => rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1
      | succ i =>
        have := h2 i (by omega)
        rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
          rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, Nat.add_comm]] at this
    · intro h
      refine ⟨?_, fun i hi => ?_⟩
      · have := h 0 (by omega)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      · rw [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
          rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, Nat.add_comm]]
        exact h _ (by omega)

theorem allIn_at {M : Mem} {k : Nat} {a x : BitVec 64} (h : allIn M k a = true) (hx : (x - a).toNat < k) : (M x).isSome = true := by
  have := (allIn_iff k a).1 h _ hx
  rwa [← add_of_sub x a] at this

section

variable {n : Nat} {M z m : Mem} {b : BitVec 64} {vs vs' : List Got}

theorem size_in (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (r : BitVec 64) (s : Size) (h : s.ok M z vs = true) :
    s.ok m noMem vs' = true ∧ s.ev m noMem vs' r = s.ev M z vs r := by
  induction s with
  | lit _ => exact ⟨rfl, rfl⟩
  | ret => exact ⟨rfl, rfl⟩
  | arg i =>
    have h1 := hv i
    simp only [Size.ok, Size.ev] at h ⊢
    generalize argAt vs i = g at h h1
    generalize argAt vs' i = g' at h1
    cases h1 with
    | val v => exact ⟨rfl, rfl⟩
    | own o => cases h
  | sarg i =>
    have h1 := hv i
    simp only [Size.ok, Size.ev] at h ⊢
    generalize argAt vs i = g at h h1
    generalize argAt vs' i = g' at h1
    cases h1 with
    | val v => exact ⟨rfl, rfl⟩
    | own o => cases h
  | str i =>
    have h1 := hv i
    simp only [Size.ok, Size.ev] at h ⊢
    generalize argAt vs i = g at h h1
    generalize argAt vs' i = g' at h1
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have h2 : g'.str m noMem = some k := by
      cases h1 with
      | val v =>
        cases v with
        | w v => cases hk
        | x a =>
          have := strIn_in (d := 0#64) (fun x v h => by rw [BitVec.zero_add]; exact hw.lent x v h) _ _ _ hk
          rwa [BitVec.zero_add] at this
      | own o => exact strIn_in hw.own _ _ _ hk
    rw [h2, hk]
    exact ⟨rfl, rfl⟩
  | add s t ihs iht =>
    simp only [Size.ok, Size.ev, Bool.and_eq_true] at h ⊢
    rw [(ihs h.1).2, (iht h.2).2]
    exact ⟨⟨(ihs h.1).1, (iht h.2).1⟩, rfl⟩
  | mul s t ihs iht =>
    simp only [Size.ok, Size.ev, Bool.and_eq_true] at h ⊢
    rw [(ihs h.1).2, (iht h.2).2]
    exact ⟨⟨(ihs h.1).1, (iht h.2).1⟩, rfl⟩
  | sub s t ihs iht =>
    simp only [Size.ok, Size.ev, Bool.and_eq_true] at h ⊢
    rw [(ihs h.1).2, (iht h.2).2]
    exact ⟨⟨(ihs h.1).1, (iht h.2).1⟩, rfl⟩
  | min s t ihs iht =>
    simp only [Size.ok, Size.ev, Bool.and_eq_true] at h ⊢
    rw [(ihs h.1).2, (iht h.2).2]
    exact ⟨⟨(ihs h.1).1, (iht h.2).1⟩, rfl⟩

theorem test_in (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (t : Test) (h : t.ok M z vs = true) :
    t.ok m noMem vs' = true ∧ t.ev m noMem vs' = t.ev M z vs := by
  induction t with
  | tt => exact ⟨rfl, rfl⟩
  | eq s t =>
    simp only [Test.ok, Test.ev, Bool.and_eq_true] at h ⊢
    rw [(size_in hw hv 0 s h.1).2, (size_in hw hv 0 t h.2).2]
    exact ⟨⟨(size_in hw hv 0 s h.1).1, (size_in hw hv 0 t h.2).1⟩, rfl⟩
  | lt s t =>
    simp only [Test.ok, Test.ev, Bool.and_eq_true] at h ⊢
    rw [(size_in hw hv 0 s h.1).2, (size_in hw hv 0 t h.2).2]
    exact ⟨⟨(size_in hw hv 0 s h.1).1, (size_in hw hv 0 t h.2).1⟩, rfl⟩
  | not t ih =>
    simp only [Test.ok, Test.ev] at h ⊢
    rw [(ih h).2]
    exact ⟨(ih h).1, rfl⟩
  | and s t ihs iht =>
    simp only [Test.ok, Test.ev, Bool.and_eq_true] at h ⊢
    rw [(ihs h.1).2, (iht h.2).2]
    exact ⟨⟨(ihs h.1).1, (iht h.2).1⟩, rfl⟩
  | or s t ihs iht =>
    simp only [Test.ok, Test.ev, Bool.and_eq_true] at h ⊢
    rw [(ihs h.1).2, (iht h.2).2]
    exact ⟨⟨(ihs h.1).1, (iht h.2).1⟩, rfl⟩

theorem span_ok {p : Span} (h : p.ok M z vs = true) :
    p.off.ok M z vs = true ∧ p.size.ok M z vs = true ∧ p.when_.ok M z vs = true ∧ ∀ f, p.fill = some f → f.ok M z vs = true := by
  unfold Span.ok at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun f hf => ?_⟩
  rw [hf] at h4
  exact h4

theorem span_in (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) {p : Span} (h : p.ok M z vs = true) :
    p.ok m noMem vs' = true ∧ (p.till = false → p.len m noMem vs' = p.len M z vs) ∧ p.from_ m noMem vs' = p.from_ M z vs ∧
      (p.asks m noMem vs' = true → p.asks M z vs = true) := by
  obtain ⟨h1, h2, h3, h4⟩ := span_ok h
  have g1 := size_in hw hv 0 _ h1
  have g2 := size_in hw hv 0 _ h2
  have g3 := test_in hw hv _ h3
  refine ⟨?_, fun ht => (by unfold Span.len; rw [ht]; exact g2.2), by unfold Span.from_; rw [g1.2], fun ha => ?_⟩
  · unfold Span.ok
    rw [g1.1, g2.1, g3.1]
    cases hf : p.fill with
    | none => rfl
    | some f => exact (size_in hw hv 0 f (h4 f hf)).1
  · unfold Span.asks at ha ⊢
    rw [Bool.and_eq_true, g3.2] at ha
    rw [Bool.and_eq_true]
    refine ⟨ha.1, ?_⟩
    have h5 := hv p.at_
    generalize argAt vs p.at_ = g at h5
    generalize argAt vs' p.at_ = g' at h5 ha
    cases h5 with
    | val v => exact ha.2
    | own o => simp [Got.isNull]

theorem len_in (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) {p : Span} (h : p.ok M z vs = true)
    (ha : p.asks M z vs = true) (hl : p.lentOk M z vs = true) (ho : p.ownOk M z vs = true) : p.len m noMem vs' = p.len M z vs := by
  obtain ⟨_, g2, g3, _⟩ := span_in hw hv h
  cases ht : p.till with
  | false => exact g2 ht
  | true =>
    have hwr : p.wr = false := by
      unfold Span.till at ht
      rw [Bool.and_eq_true, Bool.not_eq_true'] at ht
      exact ht.2
    unfold Span.lentOk at hl
    unfold Span.ownOk at ho
    rw [ha] at hl ho
    unfold Span.len at hl ho ⊢
    rw [ht] at hl ho ⊢
    rw [hwr] at ho
    dsimp only at hl ho ⊢
    rw [(size_in hw hv 0 _ (span_ok h).2.1).2, g3]
    simp only [Bool.not_true, Bool.false_or] at hl ho
    have h5 := hv p.at_
    generalize argAt vs p.at_ = g at h5 hl ho
    generalize argAt vs' p.at_ = g' at h5
    cases h5 with
    | val v =>
      cases v with
      | w v => rfl
      | x a =>
        dsimp only [Got.text] at hl ⊢
        rw [Bool.and_eq_true] at hl
        have := text_same (d := 0#64) (fun x v h => by rw [BitVec.zero_add]; exact hw.lent x v h) _ hl.2
        rwa [BitVec.zero_add] at this
    | own o =>
      dsimp only [Got.text] at ho ⊢
      rw [Bool.and_eq_true] at ho
      have := text_same hw.own _ ho.2
      rwa [← BitVec.add_assoc] at this

theorem need_in {D : Deal} (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true)
    (ho : D.ownOk M z vs = true) : D.needOk m noMem vs' = true := by
  unfold Deal.needOk at h ⊢
  unfold Deal.ownOk at ho
  simp only [Bool.and_eq_true, List.all_eq_true] at h ho ⊢
  refine ⟨?_, fun p hp => ?_⟩
  · have h1 := h.1
    unfold Back.ok at h1 ⊢
    cases hb : D.back with
    | any => rfl
    | same i => rfl
    | is w s => rw [hb] at h1; exact (size_in hw hv 0 s h1).1
    | upTo w s => rw [hb] at h1; exact (size_in hw hv 0 s h1).1
    | between w s s' =>
      rw [hb] at h1
      dsimp only at h1 ⊢
      rw [Bool.and_eq_true] at h1 ⊢
      exact ⟨(size_in hw hv 0 s h1.1).1, (size_in hw hv 0 s' h1.2).1⟩
    | signed w s => rw [hb] at h1; exact (size_in hw hv 0 s h1).1
    | inside i s => rw [hb] at h1; exact (size_in hw hv 0 s h1).1
    | into i s => rw [hb] at h1; exact (size_in hw hv 0 s h1).1
    | fresh s => rw [hb] at h1; exact (size_in hw hv 0 s h1).1
  · obtain ⟨h1, h2⟩ := h.2 p hp
    have h3 := ho.1.1 p hp
    obtain ⟨g1, g2, g3, g4⟩ := span_in hw hv h1
    refine ⟨g1, ?_⟩
    cases ha : p.asks m noMem vs' with
    | false => unfold Span.lentOk; rw [ha]; rfl
    | true =>
      have g5 := len_in hw hv h1 (g4 ha) h2 h3
      unfold Span.lentOk Span.ownOk at *
      rw [g5, g3, ha]
      rw [g4 ha] at h2 h3
      simp only [Bool.not_true, Bool.false_or] at h2 h3 ⊢
      have h5 := hv p.at_
      generalize argAt vs p.at_ = g at h5 h2 h3
      generalize argAt vs' p.at_ = g' at h5
      cases h5 with
      | val v =>
        cases v with
        | w v => cases h2
        | x a =>
          simp only [Bool.and_eq_true, Bool.or_eq_true] at h2 ⊢
          refine ⟨h2.1.imp id fun h => ?_, (allIn_iff _ _).2 fun i hi => ?_⟩
          · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
            have := strIn_in (d := 0#64) (fun x v h => by rw [BitVec.zero_add]; exact hw.lent x v h) _ _ _ hk
            rw [BitVec.zero_add] at this
            rw [this]; rfl
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((allIn_iff _ _).1 h2.2 i hi)
            rw [hw.lent _ _ hv]; rfl
      | own o =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h3 ⊢
        refine ⟨h3.1.1.imp id fun h => ?_, (allIn_iff _ _).2 fun i hi => ?_⟩
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
          have := strIn_in hw.own _ _ _ hk
          rw [BitVec.add_assoc, this]; rfl
        · have h6 := Nat.le_of_ble_eq_true h3.1.2
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc o]
          refine hw.room _ ?_
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have := Nat.mod_le ((o + p.from_ M z vs).toNat + i % 2 ^ 64) (2 ^ 64)
          have := Nat.mod_le i (2 ^ 64)
          omega

theorem sub_shift (b x y : BitVec 64) : b + x - (b + y) = x - y := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  have := x.isLt
  have := y.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem clear_mix {a o f g : BitVec 64} {k l : Nat} (hn : n < 2 ^ 64) (hf : ∀ o : BitVec 64, o.toNat < n → M (b + o) = none)
    (h : ∀ i, i < k → (M (a + f + BitVec.ofNat 64 i)).isSome = true) (ho : (o + g).toNat + l ≤ n) :
    clear (a + f) k (b + o + g) l = true ∧ clear (b + o + g) l (a + f) k = true := by
  have key : k = 0 ∨ l = 0 ∨ (l ≤ (a + f - (b + o + g)).toNat ∧ k ≤ (b + o + g - (a + f)).toNat) := by
    by_cases hk : k = 0
    · exact .inl hk
    · by_cases hl : l = 0
      · exact .inr (.inl hl)
      · refine .inr (.inr ⟨Nat.le_of_not_lt fun h1 => ?_, Nat.le_of_not_lt fun h1 => ?_⟩)
        · have h2 := h 0 (Nat.pos_of_ne_zero hk)
          have h3 := hf (o + g + (a + f - (b + o + g))) (by rw [BitVec.toNat_add]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
          rw [show b + (o + g + (a + f - (b + o + g))) = a + f + BitVec.ofNat 64 0 by bv_omega] at h3
          rw [h3] at h2
          cases h2
        · have h2 := h _ h1
          have h3 := hf (o + g) (by omega)
          rw [show b + (o + g) = a + f + BitVec.ofNat 64 (b + o + g - (a + f)).toNat by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at h3
          rw [h3] at h2
          cases h2
  unfold clear
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rcases key with h1 | h1 | h1
    · exact .inl (.inl h1)
    · exact .inl (.inr h1)
    · exact .inr ⟨Nat.ble_eq_true_of_le h1.1, Nat.ble_eq_true_of_le h1.2⟩
  · rcases key with h1 | h1 | h1
    · exact .inl (.inr h1)
    · exact .inl (.inl h1)
    · exact .inr ⟨Nat.ble_eq_true_of_le h1.2, Nat.ble_eq_true_of_le h1.1⟩

theorem pair_in {p q : Span} (hw : Within n M z m b) (hn : n < 2 ^ 64) (hf : ∀ o : BitVec 64, o.toNat < n → M (b + o) = none)
    (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (hp : p.ok M z vs = true) (hq : q.ok M z vs = true)
    (lp : p.lentOk M z vs = true) (lq : q.lentOk M z vs = true) (op : p.ownOk M z vs = true) (oq : q.ownOk M z vs = true)
    (h1 : pairOk M z vs false p q = true) (h2 : pairOk M z vs true p q = true) : pairOk m noMem vs' false p q = true := by
  obtain ⟨_, _, a3, a4⟩ := span_in hw hv hp
  obtain ⟨_, _, b3, b4⟩ := span_in hw hv hq
  unfold pairOk at h1 h2 ⊢
  rw [a3, b3]
  cases ha : p.asks m noMem vs' with
  | false => rfl
  | true =>
    cases hb : q.asks m noMem vs' with
    | false => rfl
    | true =>
      rw [len_in hw hv hp (a4 ha) lp op, len_in hw hv hq (b4 hb) lq oq]
      unfold Span.lentOk at lp lq
      unfold Span.ownOk at op oq
      rw [a4 ha, b4 hb] at h1 h2
      rw [a4 ha] at lp op
      rw [b4 hb] at lq oq
      simp only [Bool.not_true, Bool.false_or, Bool.and_self, Bool.not_false, Bool.true_or] at h1 h2 lp lq op oq ⊢
      have h5 := hv p.at_
      have h6 := hv q.at_
      generalize argAt vs p.at_ = g at *
      generalize argAt vs' p.at_ = g' at *
      generalize argAt vs q.at_ = e at *
      generalize argAt vs' q.at_ = e' at *
      cases h5 with
      | val v =>
        cases h6 with
        | val w => exact h1
        | own o =>
          cases v with
          | w v => rfl
          | x a =>
            simp only [Bool.and_eq_true] at lp oq
            have h7 := (allIn_iff _ _).1 lp.2
            have h8 := Nat.le_of_ble_eq_true oq.1.2
            exact clear_mix hn hf h7 h8 |>.1
      | own o =>
        cases h6 with
        | val w =>
          cases w with
          | w v => rfl
          | x a =>
            simp only [Bool.and_eq_true] at lq op
            have h7 := (allIn_iff _ _).1 lq.2
            have h8 := Nat.le_of_ble_eq_true op.1.2
            exact clear_mix hn hf h7 h8 |>.2
        | own o' =>
          unfold clear at h2 ⊢
          dsimp only at h2 ⊢
          rwa [BitVec.add_assoc b o, BitVec.add_assoc b o', sub_shift, sub_shift]

theorem apart_in {D : Deal} (hw : Within n M z m b) (hn : n < 2 ^ 64) (hf : ∀ o : BitVec 64, o.toNat < n → M (b + o) = none)
    (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true) (ho : D.ownOk M z vs = true) (ha : D.apartOk M z vs = true) :
    D.apartOk m noMem vs' = true := by
  unfold Deal.needOk at h
  unfold Deal.ownOk at ho
  unfold Deal.apartOk at ha ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ho ha ⊢
  intro ij hij
  have h1 := ha ij hij
  have h2 := ho.2 ij hij
  cases hp : D.spans[ij.1]? with
  | none => rfl
  | some p =>
    cases hq : D.spans[ij.2]? with
    | none => rfl
    | some q =>
      rw [hp, hq] at h1 h2
      have mp := List.mem_of_getElem? hp
      have mq := List.mem_of_getElem? hq
      exact pair_in hw hn hf hv (h.2 p mp).1 (h.2 q mq).1 (h.2 p mp).2 (h.2 q mq).2 (ho.1.1 p mp) (ho.1.1 q mq) h1 h2

theorem back_ok_ev {D : Deal} (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true)
    {r : BitVec 64} (hs : D.back.fits m noMem vs' r = true) (hn : ∀ x, inBlock (D.given M z vs r) x = true → M x = none) : D.back.said M z vs r = true := by
  unfold Deal.needOk at h
  rw [Bool.and_eq_true] at h
  have h1 := h.1
  unfold Back.ok at h1
  unfold Back.fits at hs
  unfold Back.said at hs ⊢
  cases hb : D.back with
  | any => rfl
  | same i =>
    rw [hb] at hs
    have h5 := hv i
    dsimp only at hs ⊢
    generalize argAt vs i = g at h5
    generalize argAt vs' i = g' at h5 hs
    cases h5 with
    | val v => exact hs
    | own o => rfl
  | is w s =>
    rw [hb] at h1 hs
    dsimp only at hs ⊢
    rwa [(size_in hw hv 0 s h1).2] at hs
  | upTo w s =>
    rw [hb] at h1 hs
    dsimp only at hs ⊢
    rwa [(size_in hw hv 0 s h1).2] at hs
  | between w s s' =>
    rw [hb] at h1 hs
    dsimp only at h1 hs ⊢
    rw [Bool.and_eq_true] at h1
    rwa [(size_in hw hv 0 s h1.1).2, (size_in hw hv 0 s' h1.2).2] at hs
  | signed w s =>
    rw [hb] at h1 hs
    dsimp only at hs ⊢
    rwa [(size_in hw hv 0 s h1).2] at hs
  | inside i s =>
    rw [hb] at h1 hs
    dsimp only at hs ⊢
    rw [(size_in hw hv 0 s h1).2] at hs
    have h5 := hv i
    generalize argAt vs i = g at h5
    generalize argAt vs' i = g' at h5 hs
    cases h5 with
    | val v => exact hs
    | own o => simp
  | into i s =>
    rw [hb] at h1 hs
    dsimp only at hs ⊢
    rw [(size_in hw hv 0 s h1).2] at hs
    have h5 := hv i
    generalize argAt vs i = g at h5
    generalize argAt vs' i = g' at h5 hs
    cases h5 with
    | val v => exact hs
    | own o => rfl
  | fresh s =>
    rw [hb] at h1 hs
    dsimp only at hs ⊢
    rw [(size_in hw hv 0 s h1).2] at hs
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hs ⊢
    by_cases h0 : (r == 0#64) = true
    · exact .inl h0
    · refine .inr ⟨hs.resolve_left h0, (noneIn_iff _ _).2 fun i hi => hn _ ?_⟩
      unfold Deal.given
      rw [hb]
      dsimp only
      rw [ite_eq_right h0]
      refine Nat.ble_eq_true_of_le ?_
      show (r + BitVec.ofNat 64 i - r).toNat < _
      rw [sub_self_add, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem given_in {D : Deal} (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true)
    (r : BitVec 64) : D.given m noMem vs' r = D.given M z vs r := by
  unfold Deal.needOk at h
  rw [Bool.and_eq_true] at h
  have h1 := h.1
  unfold Back.ok at h1
  unfold Deal.given
  cases hb : D.back with
  | fresh s =>
    rw [hb] at h1
    dsimp only
    rw [(size_in hw hv 0 s h1).2]
  | _ => rfl

theorem wrote_in {D : Deal} (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true)
    {r r' x : BitVec 64} (hx : (D.spans.filterMap fun p => p.write m noMem vs' r').any (lentHit x) = true) :
    (D.spans.filterMap fun p => p.write M z vs r).any (lentHit x) = true ∨ ∃ o, x = b + o ∧ (D.spans.filterMap fun p => p.write M z vs r).any (ownHit o) = true := by
  unfold Deal.needOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  simp only [List.any_eq_true, List.mem_filterMap] at hx
  obtain ⟨w, ⟨p, hp, h1⟩, h2⟩ := hx
  obtain ⟨g1, g2, g3, g4⟩ := span_in hw hv (h.2 p hp).1
  unfold Span.write at h1
  split at h1
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    dsimp only at h1
    have h5 := hv p.at_
    have mem (w' : Got × Nat × Nat) (hw' : p.write M z vs r = some w') : w' ∈ D.spans.filterMap fun p => p.write M z vs r :=
      List.mem_filterMap.2 ⟨p, hp, hw'⟩
    have hwr : (p.wr && p.asks M z vs) = true := by rw [hc.1, g4 hc.2]; rfl
    rw [g2 (by unfold Span.till; rw [hc.1, Bool.not_true, Bool.and_false]), g3] at h1
    generalize hg : argAt vs p.at_ = g at h5
    generalize argAt vs' p.at_ = g' at h5 h1
    cases h5 with
    | val v =>
      cases v with
      | w v => cases h1
      | x a =>
        cases h1
        refine .inl (List.any_eq_true.2 ⟨(.val (.x (a + p.from_ M z vs)), p.len M z vs, match p.fill with | some f => f.ev M z vs r | none => p.len M z vs), mem _ (by unfold Span.write; rw [ite_eq_left hwr]; dsimp only; rw [hg]; try rfl), h2⟩)
    | own o =>
      cases h1
      refine .inr ⟨x - b, by rw [BitVec.add_comm, BitVec.sub_add_cancel],
        List.any_eq_true.2 ⟨(.own n (o + p.from_ M z vs), p.len M z vs, match p.fill with | some f => f.ev M z vs r | none => p.len M z vs), mem _ (by unfold Span.write; rw [ite_eq_left hwr]; dsimp only; rw [hg]; try rfl), ?_⟩⟩
      unfold lentHit at h2
      unfold ownHit
      dsimp only at h2 ⊢
      rwa [show x - (b + o + p.from_ M z vs) = x - b - (o + p.from_ M z vs) by
        simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]] at h2
  · cases h1

theorem write_in {D : Deal} (hw : Within n M z m b) (hv : ∀ i, GotAt n b (argAt vs i) (argAt vs' i)) (h : D.needOk M z vs = true)
    {r r' x : BitVec 64} (hx : (D.writes m noMem vs' r').any (lentHit x) = true) :
    (D.writes M z vs r).any (lentHit x) = true ∨ ∃ o, x = b + o ∧ (D.writes M z vs r).any (ownHit o) = true := by
  unfold Deal.writes at hx ⊢
  exact wrote_in hw hv h hx

theorem lentHit_in {D : Deal} (h : D.needOk M z vs = true) {r x : BitVec 64} (hx : (D.writes M z vs r).any (lentHit x) = true) :
    (M x).isSome = true := by
  unfold Deal.needOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  unfold Deal.writes at hx
  simp only [List.any_eq_true, List.mem_filterMap] at hx
  obtain ⟨w, ⟨p, hp, h1⟩, h2⟩ := hx
  have h3 := (h.2 p hp).2
  unfold Span.write at h1
  split at h1
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    dsimp only at h1
    unfold Span.lentOk at h3
    rw [hc.2] at h3
    simp only [Bool.not_true, Bool.false_or] at h3
    split at h1
    · rename_i a ha
      cases h1
      rw [ha] at h3
      dsimp only at h3
      rw [Bool.and_eq_true] at h3
      exact allIn_at h3.2 (Nat.le_of_ble_eq_true h2)
    · cases h1; cases h2
    · cases h1
  · cases h1

theorem ownHit_in {D : Deal} (h : D.ownOk M z vs = true) {r x : BitVec 64} (hv : ∀ i m o, argAt vs i = .own m o → m = n)
    {w : Got × Nat × Nat} (hw : w ∈ D.writes M z vs r) (hx : ownHit x w = true) : x.toNat < n := by
  unfold Deal.ownOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  unfold Deal.writes at hw
  simp only [List.mem_filterMap] at hw
  obtain ⟨p, hp, h1⟩ := hw
  have h3 := h.1.1 p hp
  unfold Span.write at h1
  split at h1
  · rename_i hc
    rw [Bool.and_eq_true] at hc
    dsimp only at h1
    unfold Span.ownOk at h3
    rw [hc.2] at h3
    simp only [Bool.not_true, Bool.false_or] at h3
    split at h1
    · cases h1; cases hx
    · rename_i k o ha
      cases h1
      rw [ha] at h3
      dsimp only at h3
      simp only [Bool.and_eq_true] at h3
      have h4 := Nat.le_of_ble_eq_true h3.1.2
      have h5 : (x - (o + p.from_ M z vs)).toNat < p.len M z vs := Nat.le_of_ble_eq_true hx
      have h6 := hv _ _ _ ha
      have h7 := congrArg BitVec.toNat (add_of_sub x (o + p.from_ M z vs))
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h7
      have := Nat.mod_le ((o + p.from_ M z vs).toNat + (x - (o + p.from_ M z vs)).toNat % 2 ^ 64) (2 ^ 64)
      have := Nat.mod_le (x - (o + p.from_ M z vs)).toNat (2 ^ 64)
      omega
    · cases h1
  · cases h1

end

end A64Run
