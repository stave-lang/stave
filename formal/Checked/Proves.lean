import Checked.Spans

/-! # `proves`: a chain of true edges implies its goal

Each edge `e` states `[from] - [to] ≤ w`. `proves` adds the edges times their multipliers into
`sum` (exactly, overflow is rejected) and the linear form `L = Σ m·[from] - m·[to] + [b] - [a]`
into a term list. `runsOk` checks that every node's coefficients sum to zero modulo `2^128`; the
coefficient bound makes that exact, so `L = 0` and `[a] - [b] ≤ sum ≤ w`. -/

namespace Checked

open W128

def lin (σ : Env) : List CTerm → Int
  | [] => 0
  | t :: ts => t.c.toInt * nodeInt σ t.n + lin σ ts

def absSum : List CTerm → Int
  | [] => 0
  | t :: ts => (t.c.toInt.natAbs : Int) + absSum ts

def csum : List CTerm → Int
  | [] => 0
  | t :: ts => t.c.toInt + csum ts

theorem lin_cons (σ : Env) (t : CTerm) (ts : List CTerm) : lin σ (t :: ts) = t.c.toInt * nodeInt σ t.n + lin σ ts := by
  rw [lin]
theorem lin_nil (σ : Env) : lin σ [] = 0 := by rw [lin]
theorem lin_append (σ : Env) : ∀ a b : List CTerm, lin σ (a ++ b) = lin σ a + lin σ b
  | [], b => by rw [List.nil_append, lin, Int.zero_add]
  | t :: a, b => by rw [List.cons_append, lin, lin, lin_append σ a b, Int.add_assoc]
theorem lin_two (σ : Env) (a b : CTerm) :
    lin σ [a, b] = a.c.toInt * nodeInt σ a.n + b.c.toInt * nodeInt σ b.n := by
  rw [lin, lin, lin, Int.add_zero]
theorem absSum_cons (t : CTerm) (ts : List CTerm) : absSum (t :: ts) = (t.c.toInt.natAbs : Int) + absSum ts := by
  rw [absSum]
theorem absSum_nil : absSum [] = 0 := by rw [absSum]
theorem absSum_append : ∀ a b : List CTerm, absSum (a ++ b) = absSum a + absSum b
  | [], b => by rw [List.nil_append, absSum, Int.zero_add]
  | t :: a, b => by rw [List.cons_append, absSum, absSum, absSum_append a b, Int.add_assoc]
theorem absSum_two (a b : CTerm) : absSum [a, b] = (a.c.toInt.natAbs : Int) + (b.c.toInt.natAbs : Int) := by
  rw [absSum, absSum, absSum, Int.add_zero]
theorem absSum_nonneg : ∀ ts : List CTerm, 0 ≤ absSum ts
  | [] => by rw [absSum]; exact Int.le_refl 0
  | t :: ts => by rw [absSum_cons]; have := absSum_nonneg ts; omega
theorem csum_cons (t : CTerm) (ts : List CTerm) : csum (t :: ts) = t.c.toInt + csum ts := by rw [csum]

theorem csum_le_abs : ∀ ts : List CTerm, csum ts ≤ absSum ts ∧ -absSum ts ≤ csum ts
  | [] => by rw [csum, absSum]; omega
  | t :: ts => by
    rw [csum_cons, absSum_cons]
    have := csum_le_abs ts
    rcases Int.natAbs_eq t.c.toInt with e | e <;> omega

/-! ## Permutation by insertion sort -/

theorem insertT_sums (σ : Env) (t : CTerm) : ∀ l : List CTerm,
    lin σ (insertT t l) = lin σ (t :: l) ∧ absSum (insertT t l) = absSum (t :: l)
  | [] => by unfold insertT; exact ⟨rfl, rfl⟩
  | u :: us => by
    unfold insertT
    split
    · exact ⟨rfl, rfl⟩
    · have ih := insertT_sums σ t us
      rw [lin_cons, absSum_cons] at ih
      rw [lin_cons, lin_cons, lin_cons, absSum_cons, absSum_cons, absSum_cons]
      generalize t.c.toInt * nodeInt σ t.n = x at *
      generalize u.c.toInt * nodeInt σ u.n = y at *
      omega

theorem sortTerms_sums (σ : Env) : ∀ l : List CTerm, lin σ (sortTerms l) = lin σ l ∧ absSum (sortTerms l) = absSum l
  | [] => ⟨rfl, rfl⟩
  | t :: ts => by
    unfold sortTerms
    have h1 := insertT_sums σ t (sortTerms ts)
    have h2 := sortTerms_sums σ ts
    rw [lin_cons, absSum_cons] at h1 ⊢
    generalize t.c.toInt * nodeInt σ t.n = x at *
    omega

/-! ## Runs cancel -/

def Cong (x y : Int) : Prop := ∃ k : Int, x = y + 2 ^ 128 * k

theorem addRaw_cong (a b : W128) : Cong (addRaw a b).toInt (a.toInt + b.toInt) := by
  have h := Int.dvd_of_emod_eq_zero (addRaw_mod a b)
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by omega⟩

theorem cong_zero {x : Int} (h : Cong 0 x) (hb : -(2 ^ 127 : Int) < x ∧ x < 2 ^ 127) : x = 0 := by
  obtain ⟨k, hk⟩ := h
  omega

theorem takeRun_spec (n : Node) : ∀ (ts : List CTerm) (acc : W128),
    ∃ pre, ts = pre ++ (takeRun n acc ts).2 ∧ (∀ t ∈ pre, t.n = n) ∧
      Cong (takeRun n acc ts).1.toInt (acc.toInt + csum pre)
  | [], acc => ⟨[], rfl, by simp, ⟨0, by rw [csum]; unfold takeRun; dsimp only; omega⟩⟩
  | t :: ts, acc => by
    unfold takeRun
    by_cases e : (t.n == n) = true
    · rw [iteT e]
      obtain ⟨pre, h1, h2, ⟨k, hk⟩⟩ := takeRun_spec n ts (addRaw acc t.c)
      obtain ⟨k', hk'⟩ := addRaw_cong acc t.c
      refine ⟨t :: pre, congrArg (t :: ·) h1, ?_, ⟨k + k', ?_⟩⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simpa using e
        · exact h2 x hx
      · rw [hk, hk', csum_cons]
        generalize (takeRun n (addRaw acc t.c) ts).1.toInt = r at *
        rw [Int.mul_add]; omega
    · rw [iteF e]
      exact ⟨[], rfl, by simp, ⟨0, by rw [csum]; dsimp only; omega⟩⟩

theorem lin_run (σ : Env) (n : Node) : ∀ pre : List CTerm, (∀ t ∈ pre, t.n = n) →
    lin σ pre = csum pre * nodeInt σ n
  | [], _ => by rw [lin, csum, Int.zero_mul]
  | t :: ts, h => by
    rw [lin_cons, csum_cons, lin_run σ n ts (fun x hx => h x (List.mem_cons_of_mem _ hx)),
      h t (List.mem_cons_self), Int.add_mul]

theorem runsOk_lin (σ : Env) : ∀ (f : Nat) (ts : List CTerm), runsOk f ts = true → absSum ts < 2 ^ 127 → lin σ ts = 0
  | _, [], _, _ => rfl
  | 0, _ :: _, h, _ => by unfold runsOk at h; cases h
  | f + 1, t :: ts, h, hb => by
    unfold runsOk at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨pre, hts, hpre, hc⟩ := takeRun_spec t.n ts (addRaw zero t.c)
    generalize takeRun t.n (addRaw zero t.c) ts = r at hts hc h1 h2
    have hrest := runsOk_lin σ f r.2 h2 (by
      have := absSum_nonneg pre; have := absSum_nonneg [t]
      rw [hts, absSum_cons, absSum_append] at hb; omega)
    rw [hts, lin_cons, lin_append, hrest, lin_run σ t.n pre hpre]
    have hS : (t.c.toInt + csum pre) * nodeInt σ t.n = 0 := by
      rcases h1 with hz | hz
      · rw [nodeInt_zeroK σ hz, Int.mul_zero]
      · rw [hz, zero_toInt] at hc
        obtain ⟨k0, hk0⟩ := addRaw_cong zero t.c
        rw [zero_toInt] at hk0
        have hc' : Cong 0 (t.c.toInt + csum pre) := by
          obtain ⟨k, hk⟩ := hc
          exact ⟨k + k0, by rw [hk0] at hk; rw [Int.mul_add]; omega⟩
        have ⟨l1, l2⟩ := csum_le_abs pre
        rw [hts, absSum_cons, absSum_append] at hb
        have := absSum_nonneg r.2
        rw [cong_zero hc' (by omega), Int.zero_mul]
    rw [Int.add_mul] at hS
    generalize t.c.toInt * nodeInt σ t.n = x at *
    generalize csum pre * nodeInt σ t.n = y at *
    omega

/-! ## The edge loop -/

theorem small_toInt {m : Nat} (hm : m ≤ MAX_MUL) : (⟨0, UInt64.ofNat m⟩ : W128).toInt = m := by
  unfold MAX_MUL at hm
  have e : (UInt64.ofNat m).toNat = m := by rw [UInt64.toNat_ofNat']; omega
  unfold toInt toNat
  simp only [UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add, e]
  rw [ite_eq_left (by omega)]

theorem small_neg_toInt {m : Nat} (hm : m ≤ MAX_MUL) : (negRaw ⟨0, UInt64.ofNat m⟩).toInt = -(m : Int) := by
  rw [negRaw_exact _ (by rw [small_toInt hm]; omega), small_toInt hm]

theorem has_mem {st : List Triple} {f t : Node} {w : W128} (h : has st f t w = true) : (f, t, w) ∈ st := by
  unfold has at h
  obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  rw [← e1, ← e2, ← e3]; exact hx

theorem loop_abs {A A' : Int} {m M n : Nat} (h : A' ≤ A + ((m : Int) + m) + 2 * M * n) (hm : m ≤ M) :
    A' ≤ A + 2 * M * ((n + 1 : Nat) : Int) := by
  rw [Int.natCast_add, Int.mul_add]
  generalize 2 * (M : Int) * n = P at *
  omega

theorem edge_arith {F T W L S L' S' m : Int} (h : F - T ≤ W) (hm : 0 ≤ m)
    (hL : L' = L + (m * F + -m * T)) (hS : S' = S + W * m) : L' - S' ≤ L - S := by
  have h1 := Int.mul_le_mul_of_nonneg_left h hm
  rw [Int.mul_sub] at h1
  rw [hL, hS, Int.neg_mul, Int.mul_comm W m]
  generalize m * F = a at *
  generalize m * T = b at *
  generalize m * W = c at *
  omega

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 σ : Env} {blk inst i : Nat}

theorem edge_sound (H : Here M w cx σ0 blk inst i σ) {ei : Nat} {e : WEdge} (he : w.e[ei]? = some e)
    (h : cx.edge w ei blk inst = .ok ()) : nodeInt σ e.frm - nodeInt σ e.to ≤ e.w.toInt := by
  unfold Cx.edge at h
  rw [he] at h
  simp only at h
  by_cases hs : e.sk > SRC_ARG
  · rw [ite_eq_left hs] at h; cases h
  rw [ite_eq_right hs] at h
  obtain ⟨st, hst, h⟩ := E.bind_ok h
  have ht := stated_sound H hst _ (has_mem (chk_eq h))
  unfold TripleHolds at ht
  exact ht

theorem provesLoop_sound (H : Here M w cx σ0 blk inst i σ) :
    ∀ (eis : List Nat) (sum : W128) (ts : List CTerm) (sum' : W128) (ts' : List CTerm),
    cx.provesLoop w blk inst eis sum ts = .ok (sum', ts') →
    lin σ ts' - sum'.toInt ≤ lin σ ts - sum.toInt ∧ absSum ts' ≤ absSum ts + 2 * MAX_MUL * eis.length
  | [], sum, ts, sum', ts', h => by
    unfold Cx.provesLoop at h; cases h; simp
  | ei :: rest, sum, ts, sum', ts', h => by
    unfold Cx.provesLoop at h
    cases he : w.e[ei]? with
    | none => rw [he] at h; cases h
    | some e =>
      rw [he] at h
      simp only at h
      obtain ⟨hm, h⟩ := chk_ok h
      obtain ⟨mw, hmw, h⟩ := E.bind_ok h
      obtain ⟨s, hs, h⟩ := E.bind_ok h
      obtain ⟨u, hed, h⟩ := E.bind_ok h
      cases u
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hm
      have hm2 := hm.2
      have hmul : e.mul < 2 ^ 64 := by unfold MAX_MUL at hm2; omega
      have hmw' := mulU32_ok hmul hmw
      have hs' := addSub_ok hs
      simp only [Bool.false_eq_true, ↓reduceIte] at hs'
      have hedge := edge_sound H he hed
      have ih := provesLoop_sound H rest s _ sum' ts' h
      rw [lin_append, lin_two, absSum_append, absSum_two] at ih
      dsimp only at ih
      rw [small_toInt hm2, small_neg_toInt hm2] at ih
      have step := edge_arith (L := lin σ ts) (S := sum.toInt)
        (L' := lin σ ts + ((e.mul : Int) * nodeInt σ e.frm + -(e.mul : Int) * nodeInt σ e.to)) (S' := s.toInt)
        hedge (Int.natCast_nonneg e.mul) rfl (by rw [hs', hmw'])
      have a1 : ((-(e.mul : Int)).natAbs : Int) = e.mul := by omega
      have a2 : (((e.mul : Int)).natAbs : Int) = e.mul := by omega
      rw [a1, a2] at ih
      rw [List.length_cons]
      exact ⟨Int.le_trans ih.1 step, loop_abs ih.2 hm2⟩

theorem goal_arith {σ : Env} {g : Goal} {L S : Int} (hL : L - S ≤ 0) (hS : S ≤ g.w.toInt)
    (h0 : L + (neg1.toInt * nodeInt σ g.a + one.toInt * nodeInt σ g.b) = 0) : GoalHolds σ g := by
  unfold GoalHolds
  rw [neg1_toInt, one_toInt] at h0
  omega

/-- `proves` accepts only goals that hold at the point. -/
theorem proves_sound (H : Here M w cx σ0 blk inst i σ) {g : Goal} {elo en : Nat}
    (h : cx.proves w g elo en blk inst = .ok ()) : GoalHolds σ g := by
  unfold Cx.proves at h
  obtain ⟨hc, h⟩ := chk_ok h
  obtain ⟨⟨sum, ts⟩, hl, h⟩ := E.bind_ok h
  obtain ⟨hr, h⟩ := chk_ok h
  have hw := chk_eq h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have ⟨l1, l2⟩ := provesLoop_sound H _ zero [] sum ts hl
  rw [List.length_range'] at l2
  have ⟨s1, s2⟩ := sortTerms_sums σ (ts ++ [⟨g.a, neg1⟩, ⟨g.b, one⟩])
  have habs : absSum (sortTerms (ts ++ [⟨g.a, neg1⟩, ⟨g.b, one⟩])) < 2 ^ 127 := by
    rw [s2, absSum_append, absSum_two]
    dsimp only
    rw [neg1_toInt, one_toInt]
    rw [absSum_nil] at l2
    have := hc.2
    unfold MAX_MUL at l2
    have e1 : ((-1 : Int).natAbs : Int) = 1 := rfl
    have e2 : ((1 : Int).natAbs : Int) = 1 := rfl
    rw [e1, e2]
    generalize absSum ts = A at *
    omega
  have hz := runsOk_lin σ _ _ hr habs
  rw [s1, lin_append, lin_two] at hz
  dsimp only at hz
  rw [lin_nil, zero_toInt] at l1
  have hsw : sum.toInt ≤ g.w.toInt := (lt_false_iff _ _).mp (by simpa using hw)
  exact goal_arith (by omega) hsw hz

theorem min_toInt {a : W128} (h : ¬(a.hi = TOP ∧ a.lo = 0)) : a.toInt ≠ -(2 ^ 127 : Int) := by
  intro e
  apply h
  have : a = ⟨TOP, 0⟩ := eq_of_toInt (by rw [e]; decide)
  subst this; exact ⟨rfl, rfl⟩

/-- `provesNot` accepts only goals that fail at the point. -/
theorem provesNot_sound (H : Here M w cx σ0 blk inst i σ) {g : Goal} {elo en why : Nat}
    (h : cx.provesNot w g elo en blk inst why = .ok ()) : ¬ GoalHolds σ g := by
  unfold Cx.provesNot at h
  obtain ⟨hc, h⟩ := chk_ok h
  obtain ⟨wneg, hwn, h⟩ := E.bind_ok h
  have hg := proves_sound H h
  have hn := addSub_ok hwn
  simp only [↓reduceIte] at hn
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hc
  have hmin : g.w.toInt ≠ -(2 ^ 127 : Int) := min_toInt (by
    intro ⟨e1, e2⟩; rcases hc with c | c <;> exact c (by assumption))
  rw [negRaw_exact _ hmin, one_toInt] at hn
  unfold GoalHolds at hg ⊢
  simp only at hg
  omega

end

end Checked
