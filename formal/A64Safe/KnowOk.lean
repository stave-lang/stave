import A64Safe.KnowVc

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

section

variable {M z : Mem} {vs : List Got} {js : List (Nat × Nat)} {D : Deal}

theorem covers_in {B : Bufs} (hc : Covers B M) {k : Nat} {a : BitVec 64} (h : InBufs k a B) : allIn M k a = true := by
  rw [allIn_iff]
  intro i hi
  induction B with
  | nil => cases h
  | cons b t ih =>
    rcases h with h | h
    · refine hc b List.mem_cons_self _ ?_
      have h1 : a + BitVec.ofNat 64 i - b.1 = (a - b.1) + BitVec.ofNat 64 i := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)]
      rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h2 := Nat.mod_le ((a - b.1).toNat + i % 2 ^ 64) (2 ^ 64)
      have h3 := Nat.mod_le i (2 ^ 64)
      omega
    · exact ih (fun b' hb => hc b' (List.mem_cons_of_mem _ hb)) h

theorem strIn_find : ∀ (k f : Nat) (a : BitVec 64), k < f → (∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true) →
    M (a + BitVec.ofNat 64 k) = some 0#8 → ∃ j, strIn M f a = some j ∧ 0 < j ∧ j ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro f a hf _ h0
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    refine ⟨1, ?_, by omega, by omega⟩
    unfold strIn
    rw [h0]
    rfl
  | succ k ih =>
    intro f a hf hs h0
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have h1 := hs 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h1
    unfold strIn
    rw [hb]
    dsimp only
    split
    · exact ⟨1, rfl, by omega, by omega⟩
    · have hsh (i : Nat) : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, Nat.add_comm]
      obtain ⟨j, h2, h3, h4⟩ := ih f (a + 1#64) (by omega) (fun i hi => by rw [hsh]; exact hs (i + 1) (by omega)) (by rw [hsh]; exact h0)
      exact ⟨j + 1, by rw [h2]; rfl, by omega, by omega⟩

theorem zero_find {p : BitVec 64 × Nat} {a : BitVec 64} (h1 : p.2 ≤ 2 ^ 64) (h2 : ∀ x : BitVec 64, (x - p.1).toNat < p.2 → (M x).isSome = true)
    (h3 : 0 < p.2 → M (p.1 + BitVec.ofNat 64 (p.2 - 1)) = some 0#8) (ha : (a - p.1).toNat < p.2) :
    ∃ j, strIn M (2 ^ 64) a = some j ∧ 0 < j ∧ (a - p.1).toNat + j ≤ p.2 := by
  have hx (i : Nat) (hi : (a - p.1).toNat + i < p.2) : a + BitVec.ofNat 64 i - p.1 = BitVec.ofNat 64 ((a - p.1).toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    have := a.isLt
    have := p.1.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  obtain ⟨j, h4, h5, h6⟩ := strIn_find (M := M) (p.2 - 1 - (a - p.1).toNat) (2 ^ 64) a (by omega) (fun i hi => h2 _ (by
    rw [hx i (by omega), BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega))) (by
    have := h3 (by omega)
    rw [← this]
    congr 1
    have h7 := hx (p.2 - 1 - (a - p.1).toNat) (by omega)
    rw [show (a - p.1).toNat + (p.2 - 1 - (a - p.1).toNat) = p.2 - 1 by omega] at h7
    rw [← h7]
    generalize a + BitVec.ofNat 64 (p.2 - 1 - (a - p.1).toNat) = y
    rw [BitVec.add_comm, BitVec.sub_add_cancel])
  exact ⟨j, h4, h5, by omega⟩

theorem zeros_find {Z : Zeros} (hZ : ZerosHold Z M) {a : BitVec 64} (h : InZeros a Z) :
    ∃ j, strIn M (2 ^ 64) a = some j ∧ 0 < j ∧ ToZero a j Z := by
  have h1 : ∃ j, strIn M (2 ^ 64) a = some j ∧ 0 < j := by
    induction Z with
    | nil => cases h
    | cons p t ih =>
      rcases h with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ p List.mem_cons_self
        obtain ⟨j, h4, h5, _⟩ := zero_find h1 h2 h3 h
        exact ⟨j, h4, h5⟩
      · exact ih (fun p hp => hZ p (List.mem_cons_of_mem _ hp)) h
  obtain ⟨j, h2, h3⟩ := h1
  refine ⟨j, h2, h3, ?_⟩
  clear h
  induction Z with
  | nil => exact True.intro
  | cons p t ih =>
    refine ⟨fun h => ?_, ih fun p hp => hZ p (List.mem_cons_of_mem _ hp)⟩
    obtain ⟨h4, h5, h6⟩ := hZ p List.mem_cons_self
    obtain ⟨j', h7, _, h8⟩ := zero_find h4 h5 h6 h
    rw [h2] at h7
    cases h7
    exact h8

theorem strOf_cons (i k j : Nat) (js : List (Nat × Nat)) : strOf ((k, j) :: js) i = if k = i then j else strOf js i := by
  rw [strOf]
  by_cases h : k = i
  · rw [h, Nat.beq_refl, ite_eq_left rfl]
  · rw [ite_eq_right h, show Nat.beq k i = false from Bool.eq_false_iff.2 fun hc => h (Nat.eq_of_beq_eq_true hc)]

theorem strIn_pos {a : BitVec 64} : ∀ (f j : Nat), strIn M f a = some j → 0 < j := by
  intro f
  cases f with
  | zero => exact fun _ h => by cases h
  | succ f =>
    intro j h
    unfold strIn at h
    split at h
    · cases h
    · split at h
      · cases h; omega
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        omega

theorem toZero_out {a : BitVec 64} {j : Nat} : ∀ {Z : Zeros}, ¬ InZeros a Z → ToZero a j Z
  | [], _ => True.intro
  | _ :: _, h => ⟨fun h1 => (h (.inl h1)).elim, toZero_out fun h1 => h (.inr h1)⟩

theorem text_find {Z : Zeros} (hZ : ZerosHold Z M) (a : BitVec 64) : ToZero a ((strIn M (2 ^ 64) a).getD (2 ^ 64)) Z := by
  by_cases h : InZeros a Z
  · obtain ⟨j, h1, _, h3⟩ := zeros_find hZ h
    rw [h1]
    exact h3
  · exact toZero_out h

theorem text_pos (g : Got) (d : BitVec 64) : 0 < g.text M z d := by
  have key (N : Mem) (a : BitVec 64) : 0 < (strIn N (2 ^ 64) a).getD (2 ^ 64) := by
    have h1 := strIn_pos (M := N) (a := a) (2 ^ 64)
    generalize strIn N (2 ^ 64) a = r at h1
    cases r with
    | none => exact Nat.two_pow_pos 64
    | some j => exact h1 j rfl
  cases g with
  | val v => cases v with
    | w v => exact Nat.two_pow_pos 64
    | x a => exact key _ _
  | own n o => exact key _ _

theorem strs_use {Z : Zeros} (hZ : ZerosHold Z M) {k : List (Nat × Nat) → Prop} : ∀ (is : List Nat) (js : List (Nat × Nat)),
    (∀ i, i ∈ is → ownStr z vs i = true) → (∀ i, i ∈ (js.map Prod.fst) → strAt M z vs i = some (strOf js i)) → StrsP Z vs is js k →
    ∃ js', k js' ∧ (∀ i, i ∈ (js'.map Prod.fst) → strAt M z vs i = some (strOf js' i)) ∧ (∀ i, i ∈ is ∨ i ∈ js.map Prod.fst → i ∈ js'.map Prod.fst) := by
  intro is
  induction is with
  | nil => exact fun js _ hj h => ⟨js, h, hj, fun i hi => hi.resolve_left (by simp)⟩
  | cons i t ih =>
    intro js ho hj h
    unfold StrsP at h
    have step (j : Nat) (h1 : strAt M z vs i = some j) (h2 : StrsP Z vs t ((i, j) :: js) k) :
        ∃ js', k js' ∧ (∀ i, i ∈ (js'.map Prod.fst) → strAt M z vs i = some (strOf js' i)) ∧
          (∀ r, r ∈ i :: t ∨ r ∈ js.map Prod.fst → r ∈ js'.map Prod.fst) := by
      obtain ⟨js', a1, a2, a3⟩ := ih ((i, j) :: js) (fun r hr => ho r (List.mem_cons_of_mem _ hr)) (fun r hr => by
        rw [strOf_cons]
        by_cases he : i = r
        · rw [ite_eq_left he, ← he]; exact h1
        · rw [ite_eq_right he]
          rcases List.mem_cons.1 hr with hr | hr
          · exact absurd hr.symm he
          · exact hj r hr) h2
      refine ⟨js', a1, a2, fun r hr => a3 r ?_⟩
      rcases hr with hr | hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact .inr List.mem_cons_self
        · exact .inl hr
      · exact .inr (List.mem_cons_of_mem _ hr)
    split at h
    · rename_i hlow
      split at h
      · rename_i a ha
        obtain ⟨j, h1, h2, h3⟩ := zeros_find hZ h.1
        exact step j (by rw [strAt_low hlow, ha]; exact h1) (h.2 j h2 h3)
      · rename_i n o ha
        have h1 := ho i List.mem_cons_self
        unfold ownStr at h1
        rw [ha] at h1
        obtain ⟨j, hj'⟩ := Option.isSome_iff_exists.1 h1
        exact step j (by rw [strAt_low hlow, ha]; exact hj') (h j (strIn_pos _ _ hj'))
      · cases h
    · rename_i hlow
      have hat : strAt M z vs i = some ((argAt vs (i - soft)).text M z 0#64) := by
        unfold strAt
        rw [hlow]
      split at h
      · rename_i a ha
        refine step _ hat (h _ (text_pos _ _) ?_)
        rw [ha, Got.text, BitVec.add_zero]
        exact text_find hZ a
      · exact step _ hat (h _ (text_pos _ _))

theorem read_use {B : Bufs} (hc : Covers B M) (hk : Knows M z vs js D) : ∀ (l : List Span), (∀ p, p ∈ l → p ∈ D.spans) → ReadP B vs js l →
    (l.all fun p => p.ok M z vs && p.lentOk M z vs) = true := by
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons p t ih =>
    intro hm h
    rw [List.all_cons, Bool.and_eq_true, Bool.and_eq_true]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hk.span (hm p List.mem_cons_self)
    refine ⟨⟨h1, ?_⟩, ih (fun q hq => hm q (List.mem_cons_of_mem _ hq)) h.2⟩
    unfold Span.lentOk
    cases ha : p.asks M z vs with
    | false => rfl
    | true =>
      rw [Bool.not_true, Bool.false_or]
      rcases asks_use hk (hm p List.mem_cons_self) ha h.1 with ⟨n, o, h6⟩ | ⟨a, h6, h7⟩
      · rw [h6]
      · rw [h6]
        dsimp only
        rw [Bool.and_eq_true, Bool.or_eq_true]
        constructor
        · cases hz : p.zero with
          | false => exact .inl rfl
          | true =>
            right
            obtain ⟨h8, h9, hlow⟩ := h5 hz
            have h10 := hk.str _ h9
            rw [strAt_low hlow, h6] at h10
            have h10 : strIn M (2 ^ 64) a = some _ := h10
            rw [h3, h8]
            show (strIn M (2 ^ 64) (a + 0#64)).isSome = true
            rw [BitVec.add_zero, h10]
            rfl
        · rcases Nat.eq_zero_or_pos (p.len M z vs) with h0 | h0
          · rw [h0]; rfl
          · exact covers_in hc (h7 h0)

theorem clear_use (hk : Knows M z vs js D) : ∀ (l : List (Nat × Nat)), ClearP vs js D.spans l →
    (l.all fun (i, j) => match D.spans[i]?, D.spans[j]? with
      | some p, some q => pairOk M z vs false p q
      | _, _ => true) = true := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons x t ih =>
    obtain ⟨i, j⟩ := x
    intro h
    rw [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih h.2⟩
    have h := h.1
    dsimp only at h ⊢
    cases hp : D.spans[i]? with
    | none => rfl
    | some p =>
      cases hq : D.spans[j]? with
      | none => rfl
      | some q =>
        rw [hp, hq] at h
        dsimp only at h ⊢
        unfold pairOk
        cases ha : p.asks M z vs with
        | false => rfl
        | true =>
          cases hb : q.asks M z vs with
          | false => rfl
          | true =>
            rw [Bool.and_self, Bool.not_true, Bool.false_or]
            split
            · rename_i a b h1 h2
              rw [h1, h2] at h
              dsimp only at h
              rw [Bool.false_or]
              unfold clear
              rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
              rcases Nat.eq_zero_or_pos (p.len M z vs) with h3 | h3
              · exact .inl (.inl h3)
              · rcases Nat.eq_zero_or_pos (q.len M z vs) with h4 | h4
                · exact .inl (.inr h4)
                · right
                  rcases asks_use hk (List.mem_of_getElem? hp) ha h with ⟨n, o, h6⟩ | ⟨a', h6, h7⟩
                  · rw [h1] at h6; cases h6
                  · rw [h1] at h6
                    cases h6
                    rcases asks_use hk (List.mem_of_getElem? hq) hb (h7 h3) with ⟨n, o, h6⟩ | ⟨b', h6, h8⟩
                    · rw [h2] at h6; cases h6
                    · rw [h2] at h6
                      cases h6
                      have h9 := h8 h4
                      exact ⟨Nat.ble_eq_true_of_le h9.1, Nat.ble_eq_true_of_le h9.2⟩
            · rfl
            · rfl

theorem free_use (h : FreeP D vs) (hp : HeapB) (r : BitVec 64) : D.freesOk hp vs = true ∧ D.freed hp vs r = none := by
  unfold FreeP at h
  unfold Deal.freesOk Deal.freed
  split at h
  · rename_i hf; rw [hf]; exact ⟨rfl, rfl⟩
  · rename_i i hf
    rw [hf]
    dsimp only
    split at h
    · rename_i a ha
      rw [ha]
      subst h
      refine ⟨rfl, ?_⟩
      cases D.back <;> rfl
    · cases h

theorem lentOk_by {B : Bufs} (hc : Covers B M) (hk : Knows M z vs js D) (h1 : ReadP B vs js D.spans) (h2 : ClearP vs js D.spans D.apart)
    (hp : HeapB) (h3 : D.freesOk hp vs = true) : D.lentOk M z hp vs = true := by
  unfold Deal.lentOk Deal.needOk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨?_, read_use hc hk _ (fun _ h => h) h1⟩, h3⟩, clear_use hk _ h2⟩
  have h4 := hk.fit
  simp only [fitD, Bool.and_eq_true] at h4
  have mem (r : Nat) (hr : r ∈ D.back.strs) : r ∈ js.map Prod.fst := hk.all r (mem_once _ _ (List.mem_append_left _ hr))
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

theorem lentOk_of {B : Bufs} (hc : Covers B M) (hk : Knows M z vs js D) (h1 : ReadP B vs js D.spans) (h2 : ClearP vs js D.spans D.apart)
    (h3 : FreeP D vs) (hp : HeapB) : D.lentOk M z hp vs = true :=
  lentOk_by hc hk h1 h2 hp (free_use h3 hp 0#64).1

theorem signed_nat (w : Width) (x : BitVec w.bits) (n : Nat) (h1 : -1 ≤ x.toInt) (h2 : x.toInt ≤ (n : Int)) {k : Prop} (h : SignedP w x.toNat n k) : k := by
  cases w with
  | w =>
    refine h ?_
    have := x.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h1 h2
    have h3 : x.toNat < 4294967296 := x.isLt
    split at h1 <;> split at h2 <;> simp only [Width.bits] at * <;> omega
  | x =>
    refine h ?_
    rw [BitVec.toInt_eq_toNat_cond] at h1 h2
    have h3 : x.toNat < 18446744073709551616 := x.isLt
    split at h1 <;> split at h2 <;> simp only [Width.bits] at * <;> omega

theorem back_use (hk : Knows M z vs js D) {v : BitVec 64} {k : Prop} (h : BackP vs js v k D.back) (hs : D.back.said M z vs v = true) : k := by
  have h4 := hk.fit
  simp only [fitD, Bool.and_eq_true] at h4
  have mem (r : Nat) (hr : r ∈ D.back.strs) : r ∈ js.map Prod.fst := hk.all r (mem_once _ _ (List.mem_append_left _ hr))
  unfold Back.said at hs
  unfold BackP at h
  cases hb : D.back with
  | any => rw [hb] at h; exact h
  | fresh s => rw [hb] at h; exact h
  | same i =>
    rw [hb] at h hs
    dsimp only at h hs
    cases ha : argAt vs i with
    | own n o => rw [ha] at h; exact h
    | val a =>
      rw [ha] at h hs
      cases a with
      | w a => exact h (beq_iff_eq.1 hs)
      | x a => exact h (beq_iff_eq.1 hs)
  | is w s =>
    rw [hb] at h hs h4 mem
    dsimp only at h hs
    rw [(sizeN_ok hk.str mem h4.1).2] at hs
    exact h (beq_iff_eq.1 hs)
  | upTo w s =>
    rw [hb] at h hs h4 mem
    dsimp only at h hs
    rw [(sizeN_ok hk.str mem h4.1).2] at hs
    exact h (Nat.le_of_ble_eq_true hs)
  | between w s s' =>
    rw [hb] at h hs h4 mem
    have h4 : (fitS vs s && fitS vs s') = true := h4.1
    rw [Bool.and_eq_true] at h4
    dsimp only at h hs
    rw [(sizeN_ok hk.str (fun r hr => mem r (List.mem_append_left _ hr)) h4.1).2, (sizeN_ok hk.str (fun r hr => mem r (List.mem_append_right _ hr)) h4.2).2, Bool.and_eq_true] at hs
    exact h (Nat.not_lt.2 (Nat.le_of_ble_eq_true hs.1)) (Nat.le_of_ble_eq_true hs.2)
  | signed w s =>
    rw [hb] at h hs h4 mem
    dsimp only at h hs
    rw [(sizeN_ok hk.str mem h4.1).2, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hs
    exact signed_nat w _ _ hs.1 hs.2 h
  | inside i s =>
    rw [hb] at h hs h4 mem
    dsimp only at h hs
    cases ha : argAt vs i with
    | own n o => rw [ha] at h; exact h
    | val a =>
      rw [ha] at h hs
      cases a with
      | w a => exact h
      | x a =>
        dsimp only at hs
        rw [(sizeN_ok hk.str mem h4.1).2, Bool.or_eq_true, beq_iff_eq] at hs
        exact h (hs.imp id fun h => Nat.le_of_ble_eq_true h)
  | into i s =>
    rw [hb] at h hs h4 mem
    dsimp only at h hs
    cases ha : argAt vs i with
    | own n o => rw [ha] at h; exact h
    | val a =>
      rw [ha] at h hs
      cases a with
      | w a => exact h
      | x a =>
        dsimp only at hs
        rw [(sizeN_ok hk.str mem h4.1).2] at hs
        exact h (Nat.le_of_ble_eq_true hs)

theorem keep_out {F : Fields} {Z : Zeros} (hk : Knows M z vs js D) {r x : BitVec 64} : ∀ (l : List Span), (∀ p, p ∈ l → p ∈ D.spans) → KeepP vs js F Z l →
    (l.filterMap fun p => p.write M z vs r).any (lentHit x) = true →
    ∃ a n, KeepP.KeepF a n F ∧ OffZero n a Z ∧ (x - a).toNat < n := by
  intro l
  induction l with
  | nil => exact fun _ _ h => by cases h
  | cons p t ih =>
    intro hm h hx
    rw [List.any_eq_true] at hx
    obtain ⟨w, h1, h2⟩ := hx
    rw [List.mem_filterMap] at h1
    obtain ⟨q, h3, h4⟩ := h1
    rcases List.mem_cons.1 h3 with rfl | h3
    · have h := h.1
      unfold Span.write at h4
      split at h4
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        rw [hc.1] at h
        dsimp only at h h4
        rcases asks_use hk (hm q List.mem_cons_self) hc.2 h with ⟨n, o, h6⟩ | ⟨a, h6, h7⟩
        · rw [h6] at h4; cases h4; cases h2
        · rw [h6] at h4
          cases h4
          have h8 : (x - (a + q.from_ M z vs)).toNat < q.len M z vs := Nat.le_of_ble_eq_true h2
          obtain ⟨h9, h10⟩ := h7 (by omega)
          exact ⟨_, _, h9, h10, h8⟩
      · cases h4
    · exact ih (fun p hp => hm p (List.mem_cons_of_mem _ hp)) h.2 (List.any_eq_true.2 ⟨w, List.mem_filterMap.2 ⟨q, h3, h4⟩, h2⟩)

theorem lend_covers {B : Bufs} (hc : Covers B M) (hf : ∀ hp r, D.freed hp vs r = none) (hp : HeapB) (a : Answer) : Covers B (D.lend M z hp vs a) := by
  intro b hb x hx
  unfold Deal.lend
  split
  · rfl
  · rw [hf hp a.r]
    simp only [inBlock, Bool.false_eq_true, ite_false, Option.isSome_map]
    exact hc b hb x hx

theorem lend_same {a : Answer} (hs : D.back.said M z vs a.r = true) (hf : ∀ hp r, D.freed hp vs r = none) (ht : D.tidy = true) {hp : HeapB} {x : BitVec 64} {b : BitVec 8}
    (hx : M x = some b) (hn : (D.writes M z vs a.r).any (lentHit x) = false) : D.lend M z hp vs a x = some b := by
  unfold Deal.lend
  have h1 : inBlock (D.given M z vs a.r) x = false := by
    rw [← Bool.not_eq_true]
    intro h
    unfold Deal.given at h
    split at h
    · rename_i s hb
      rw [hb] at hs
      unfold Back.said at hs
      dsimp only at hs
      split at h
      · cases h
      · rename_i h0
        rw [Bool.or_eq_true, Bool.and_eq_true] at hs
        rcases hs with hs | hs
        · exact h0 hs
        · have h2 := (noneIn_iff _ _).1 hs.2 _ (Nat.le_of_ble_eq_true h)
          rw [← add_of_sub, hx] at h2
          cases h2
    · cases h
  rw [h1, hf hp a.r, hx, ht, hn]
  rfl

theorem dword_eq {M' : Mem} {p : BitVec 64} (h : ∀ x : BitVec 64, (x - p).toNat < 8 → M' x = M x) : dwordAt M' p = dwordAt M p := by
  have byte (j : Nat) (hj : j < 8) : M' (p + BitVec.ofNat 64 j) = M (p + BitVec.ofNat 64 j) :=
    h _ (by rw [sub_self_add, BitVec.toNat_ofNat]; omega)
  have b0 : M' p = M p := by
    have := byte 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have b1 := byte 1 (by decide)
  have b2 := byte 2 (by decide)
  have b3 := byte 3 (by decide)
  have b4 := byte 4 (by decide)
  have b5 := byte 5 (by decide)
  have b6 := byte 6 (by decide)
  have b7 := byte 7 (by decide)
  have e5 : p + 4#64 + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : p + 4#64 + 2#64 = p + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : p + 4#64 + 3#64 = p + 7#64 := by rw [BitVec.add_assoc]; rfl
  simp only [dwordAt, State.readU64, State.readU32, e5, e6, e7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem dword_some {p v : BitVec 64} (h : dwordAt M p = some v) : ∀ x : BitVec 64, (x - p).toNat < 8 → (M x).isSome = true := by
  intro x hx
  simp only [dwordAt, State.readU64, State.readU32, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨lo, ⟨b0, h0, b1, h1, b2, h2, b3, h3, _⟩, hi, ⟨b4, h4, b5, h5, b6, h6, b7, h7, _⟩, _⟩ := h
  have e5 : p + 4#64 + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : p + 4#64 + 2#64 = p + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : p + 4#64 + 3#64 = p + 7#64 := by rw [BitVec.add_assoc]; rfl
  rw [e5] at h5
  rw [e6] at h6
  rw [e7] at h7
  have hh := add_of_sub x p
  have h0 : M (p + BitVec.ofNat 64 0) = some b0 := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0
  generalize (x - p).toNat = k at hx hh
  rw [hh]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h0]; rfl
  · exact Option.isSome_iff_exists.2 ⟨_, h1⟩
  · exact Option.isSome_iff_exists.2 ⟨_, h2⟩
  · exact Option.isSome_iff_exists.2 ⟨_, h3⟩
  · exact Option.isSome_iff_exists.2 ⟨_, h4⟩
  · exact Option.isSome_iff_exists.2 ⟨_, h5⟩
  · exact Option.isSome_iff_exists.2 ⟨_, h6⟩
  · exact Option.isSome_iff_exists.2 ⟨_, h7⟩

theorem keepF_at {a : BitVec 64} {n : Nat} : ∀ {F : Fields}, KeepP.KeepF a n F → ∀ p, p ∈ F → 8 ≤ (a - p.1).toNat ∧ n ≤ (p.1 - a).toNat := by
  intro F
  induction F with
  | nil => exact fun _ p hp => by cases hp
  | cons f t ih =>
    intro h p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem offZ_at {a : BitVec 64} {n : Nat} : ∀ {Z : Zeros}, OffZero n a Z → ∀ p, p ∈ Z → 0 < p.2 → n ≤ (p.1 + BitVec.ofNat 64 (p.2 - 1) - a).toNat := by
  intro Z
  induction Z with
  | nil => exact fun _ p hp => by cases hp
  | cons f t ih =>
    intro h p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem lend_keeps {F : Fields} {Z : Zeros} (hk : Knows M z vs js D) {a : Answer} (hs : D.back.said M z vs a.r = true)
    (hf : ∀ hp r, D.freed hp vs r = none) (h : TidyP D vs js F Z) (hF : FieldsHold F M) (hZ : ZerosHold Z M) (hp : HeapB) :
    FieldsHold F (D.lend M z hp vs a) ∧ ZerosHold Z (D.lend M z hp vs a) := by
  have main (ht : D.tidy = true) (h : KeepP vs js F Z D.spans) :
      FieldsHold F (D.lend M z hp vs a) ∧ ZerosHold Z (D.lend M z hp vs a) := by
    have hdom (x : BitVec 64) (hx : (M x).isSome = true) : (D.lend M z hp vs a x).isSome = true := by
      unfold Deal.lend
      split
      · rfl
      · rw [hf hp a.r]
        simpa only [inBlock, Bool.false_eq_true, ite_false, Option.isSome_map] using hx
    refine ⟨fun p hpF => ?_, fun p hpZ => ⟨(hZ p hpZ).1, fun x hx => hdom x ((hZ p hpZ).2.1 x hx), fun h0 => ?_⟩⟩
    · have h1 := hF p hpF
      rw [← h1]
      refine dword_eq fun x hx => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (dword_some h1 x hx)
      rw [hb]
      refine lend_same hs hf ht hb (Bool.eq_false_iff.2 fun hc => ?_)
      obtain ⟨a', n, h2, _, h3⟩ := keep_out hk D.spans (fun _ h => h) h hc
      have h4 := keepF_at h2 p hpF
      bv_omega
    · have h1 := (hZ p hpZ).2.2 h0
      refine lend_same hs hf ht h1 (Bool.eq_false_iff.2 fun hc => ?_)
      obtain ⟨a', n, _, h2, h3⟩ := keep_out hk D.spans (fun _ h => h) h hc
      have h4 := offZ_at h2 p hpZ h0
      omega
  unfold TidyP at h
  split at h
  · exact ⟨fun p hp => (by cases hp), fun p hp => (by cases hp)⟩
  · split at h
    · rename_i ht
      exact main ht h
    · cases h

theorem zeroEq_use {Z : Zeros} (hZ : ZerosHold Z M) {a : BitVec 64} {b : BitVec 8} (hb : M a = some b) {w : Nat} {v : BitVec w}
    (hv : b = 0#8 → v = 0#w) : ZeroEq a v Z := by
  induction Z with
  | nil => exact True.intro
  | cons p t ih =>
    refine ⟨fun h => hv ?_, ih fun p hp => hZ p (List.mem_cons_of_mem _ hp)⟩
    have h1 := (hZ p List.mem_cons_self).2.2 (by omega)
    have h2 : p.1 + BitVec.ofNat 64 (p.2 - 1) = a := by
      rw [show p.2 - 1 = (a - p.1).toNat by omega]
      exact (add_of_sub a p.1).symm
    rw [h2, hb] at h1
    exact Option.some.inj h1

theorem loadZero_use {Z : Zeros} (hZ : ZerosHold Z M) {l : Pull} {a : BitVec 64} {w : Width} {v : BitVec w.bits} {k : Prop}
    (hv : (l.raw { State.empty with mem := M } a).map (of64 w) = some v) (h : LoadZeroP Z l a v k) : k := by
  unfold LoadZeroP at h
  split at h
  · exact h
  · rename_i hl
    refine h ?_
    obtain ⟨mw, sg, wd⟩ := l
    dsimp only at hl
    subst hl
    cases hM : M a with
    | none =>
      cases sg <;> simp [Pull.raw, readMem, readMemSigned, State.readU8, hM] at hv
    | some b =>
      refine zeroEq_use hZ hM fun hb => ?_
      subst hb
      cases sg <;> simp only [Pull.raw, Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, State.readU8, hM, Option.map_some, Option.some.injEq] at hv <;>
        rw [← hv] <;> cases w <;> cases wd <;> rfl
  · exact h

theorem storeZero_use {Z : Zeros} (hZ : ZerosHold Z M) {mw : MemWidth} {a v : BitVec 64} {k : Prop}
    (hm : ∀ i, i < mw.bytes → (M (a + BitVec.ofNat 64 i)).isSome = true) (h : StoreZeroP Z mw.bytes a k) : k ∧ ZerosHold Z (wr M a mw.bytes v) := by
  unfold StoreZeroP at h
  split at h
  · exact ⟨h, fun p hp => by cases hp⟩
  · refine ⟨h.2, fun p hp => ⟨(hZ p hp).1, fun x hx => by rw [wr_isSome hm]; exact (hZ p hp).2.1 x hx, fun h0 => ?_⟩⟩
    have h1 := offZ_at h.1 p hp h0
    unfold wr
    rw [ite_eq_right (by omega)]
    exact (hZ p hp).2.2 h0

end

end A64Safe
