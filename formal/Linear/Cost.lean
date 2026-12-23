import Linear.Sound

open Checked Model

namespace Linear

theorem sum_le {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

theorem sum_scale {α : Type} (l : List α) (f : α → Nat) (k : Nat) : (l.map (fun a => k * f a)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_zipWith {α β γ : Type} {l : List α} {m : List β} {w : α → β → γ} {f : γ → Nat} {g : α → Nat} {h : β → Nat}
    (hw : ∀ a b, f (w a b) ≤ g a + h b) : ((List.zipWith w l m).map f).sum ≤ (l.map g).sum + (m.map h).sum := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons]
      have := ih (m := m)
      have := hw a b
      omega

theorem sum_zip {α β : Type} {l : List α} {m : List β} (h : β → Nat) :
    ((l.zip m).map (fun p => h p.2)).sum ≤ (m.map h).sum := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp
    | cons b m =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      have := ih (m := m)
      omega

theorem const_sum {α : Type} (l : List α) (k : Nat) : (l.map (fun _ => k)).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_add]; omega

theorem sum_index {α : Type} (l : List α) (k : Nat) (f : α → Nat) :
    ((l.zipIdx k).map (fun p => f p.1)).sum = (l.map f).sum := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih => simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih]

theorem and_cost {a b : Timed Bool} {x y : Nat} (ha : a.cost ≤ x) (hb : a.val = true → b.cost ≤ y) :
    (Timed.and a b).cost ≤ x + y := by
  unfold Timed.and
  simp only
  split
  · rename_i h; have := hb h; omega
  · omega

theorem of_cost (b : Bool) (n : Nat) : (Timed.of b n).cost ≤ n := Nat.le_refl n

theorem each_cost {α : Type} {l : List α} {f : α → Timed Bool} {g : α → Nat} (h : ∀ a ∈ l, (f a).cost + 1 ≤ g a) :
    (Timed.each l f).cost ≤ (l.map g).sum + 1 := by
  have := sum_le h
  simp only [Timed.each]; omega

def Narrow (n : Nat) (rs : List Row) : Prop := ∀ r ∈ rs, r.terms.length ≤ n

theorem usesSize_le {facts : List Row} (h : Narrow WIDTH facts) (uses : List Use) :
    usesSize facts uses ≤ 17 * uses.length := by
  induction uses with
  | nil => simp [usesSize]
  | cons u us ih =>
    have e : usesSize facts (u :: us) =
        1 + ((facts[u.fact]?).map (fun r => r.terms.length)).getD 0 + usesSize facts us := by simp [usesSize]
    rw [e, List.length_cons]
    cases hu : facts[u.fact]? with
    | none => simp only [Option.map_none, Option.getD_none]; omega
    | some r =>
      have := h r (List.mem_of_getElem? hu)
      simp only [WIDTH] at this
      simp only [Option.map_some, Option.getD_some]; omega

theorem prove_narrow {facts : List Row} (h : Narrow WIDTH facts) (uses : List Use) {goal : Row}
    (hg : goal.terms.length ≤ WIDTH) : (prove facts uses goal).cost ≤ 289 * uses.length + 561 := by
  have h1 := prove_work facts uses goal
  have h2 := usesSize_le h uses
  simp only [WIDTH] at hg
  omega

theorem prove_short {facts : List Row} (h : Narrow WIDTH facts) (uses : List Use) {goal : Row}
    (hg : goal.terms.length ≤ 3) : (prove facts uses goal).cost ≤ 289 * uses.length + 119 := by
  have h1 := prove_work facts uses goal
  have h2 := usesSize_le h uses
  omega

theorem substWith_length {f : Node → Option Affine} (hf : ∀ n a, f n = some a → a.terms.length ≤ 1) {ts : Lin}
    {a : Affine} (h : substWith f ts = some a) : a.terms.length ≤ ts.length := by
  induction ts generalizing a with
  | nil => simp only [substWith, Option.some.injEq] at h; subst h; simp [number]
  | cons t ts ih =>
    obtain ⟨c, n⟩ := t
    simp only [substWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h1 := hf n x hx
    have h2 := ih hy
    simp only [Affine.plus, Affine.times, Lin.times, List.length_append, List.length_map, List.length_cons]
    omega

theorem proveThrough_cost {facts rows : List Row} {f : Node → Option Affine} {proofs : List (List Use)}
    (hfacts : Narrow WIDTH facts) (hf : ∀ n a, f n = some a → a.terms.length ≤ 1) :
    (proveThrough facts f rows proofs).cost ≤ 579 * proofsSize proofs + 2 := by
  unfold proveThrough
  refine Nat.le_trans (and_cost (of_cost _ 1) (fun _ => each_cost (g := fun p : Row × List Use => 579 * (p.2.length + 1)) ?_)) ?_
  · intro ⟨r, us⟩ hp
    simp only
    split
    · rename_i g hg
      have hgl : g.terms.length ≤ WIDTH := by
        split at hg
        · rename_i hr
          simp only [Row.through, Option.map_eq_some_iff] at hg
          obtain ⟨a, ha, rfl⟩ := hg
          exact Nat.le_trans (substWith_length hf ha) hr
        · cases hg
      have := and_cost (of_cost true (WIDTH + 1)) (fun _ => prove_narrow hfacts us hgl)
      simp only [WIDTH] at *
      omega
    · exact Nat.le_trans (Nat.succ_le_succ (of_cost false (WIDTH + 1))) (by simp only [WIDTH]; omega)
  · have h1 := sum_zip (l := rows) (m := proofs) (fun us => 579 * (us.length + 1))
    rw [sum_scale] at h1
    simp only [proofsSize]
    simp only [sum_scale] at *
    omega

theorem proveAll_cost {facts goals : List Row} {proofs : List (List Use)} (hfacts : Narrow WIDTH facts)
    (hgoals : Narrow WIDTH goals) : (proveAll facts goals proofs).cost ≤ 579 * proofsSize proofs + 2 := by
  unfold proveAll
  refine Nat.le_trans (and_cost (of_cost _ 1) (fun _ => each_cost (g := fun p : Row × List Use => 579 * (p.2.length + 1)) ?_)) ?_
  · intro ⟨r, us⟩ hp
    have := prove_narrow hfacts us (hgoals r (List.of_mem_zip hp).1)
    simp only; omega
  · have h1 := sum_zip (l := goals) (m := proofs) (fun us => 579 * (us.length + 1))
    rw [sum_scale] at h1
    simp only [proofsSize]
    simp only [sum_scale] at *
    omega

section
variable {m : Level} {P : Prog} {S : Promises}

theorem intOpnd_length {o : Opnd} {a : Affine} (h : intOpnd P o = some a) : a.terms.length ≤ 1 := by
  cases o with
  | val v => simp only [intOpnd, Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp [one]
  | const c => simp only [intOpnd] at h; split at h <;> cases h; simp [number]
  | str => cases h
  | func => cases h
  | type => cases h

theorem natOpnd_length {o : Opnd} {a : Affine} (h : natOpnd P o = some a) : a.terms.length ≤ 1 := by
  unfold natOpnd at h
  split at h
  · split at h
    · exact intOpnd_length h
    · cases h
  · cases h

theorem atMost_length (a b : Affine) (w : Int) : (atMost a b w).terms.length = a.terms.length + b.terms.length := by
  simp [atMost, Lin.times]

theorem arith_length {I : Inst} {e : Affine} (h : arith P I = some e) : e.terms.length ≤ 2 := by
  unfold arith at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := intOpnd_length ha
    have h2 := intOpnd_length hb
    split at h
    · cases h; simp only [Affine.plus, List.length_append]; omega
    · split at h
      · cases h; simp only [Affine.minus, Affine.plus, Affine.times, Lin.times, List.length_append, List.length_map]; omega
      · split at h
        · split at h
          · cases h; simp only [Affine.times, Lin.times, List.length_map]; omega
          · split at h
            · cases h; simp only [Affine.times, Lin.times, List.length_map]; omega
            · cases h
        · cases h
  · cases h

theorem copied_length {I : Inst} {t : Bool × Nat} {e : Affine} (h : copied P I t = some e) : e.terms.length ≤ 1 := by
  unfold copied at h
  split at h
  · split at h
    · cases h; simp [one]
    · cases h; simp [number]
    · cases h
  · split at h
    · split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        split at h
        · exact intOpnd_length h
        · cases h
      · cases h
    · cases h

theorem bitRows_narrow {I : Inst} {bits r : Nat} {rows : List Row} (h : bitRows m P I bits (one (nodeVal r)) = some rows) :
    Narrow 3 rows := by
  unfold bitRows at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := natOpnd_length ha
    have h2 := natOpnd_length hb
    have h3 : (one (nodeVal r)).terms.length = 1 := rfl
    intro row hrow
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
         first
           | (rcases hrow with rfl | rfl <;>
              simp only [atMost_length, Affine.minus, Affine.plus, Affine.times, Lin.times, List.length_append,
                List.length_map] <;> omega)
           | (subst hrow
              simp only [atMost_length]; omega))
  · cases h

theorem equal_narrow {a b : Affine} {n : Nat} (h : a.terms.length + b.terms.length ≤ n) : Narrow n (equal a b) := by
  intro r hr
  simp only [equal, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rw [atMost_length] <;> omega

theorem exactlyTwo_narrow {rs : List Row} {n : Nat} (h : Narrow n rs) : Narrow n (exactlyTwo rs) := by
  match rs with
  | [] => intro r hr; simp [exactlyTwo, TRUE] at hr; subst hr; simp
  | [s] =>
    intro r hr; simp only [exactlyTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h _ (by simp)
    · simp [TRUE]
  | s :: t :: _ =>
    intro r hr; simp only [exactlyTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact h _ (by simp)

theorem nil_narrow {n : Nat} : Narrow n [] := fun _ h => by cases h

theorem passed_length {n : Node} {b : Bool} {o : Opnd} {a : Affine} (h : passed P n b o = some a) : a.terms.length ≤ 1 := by
  unfold passed at h
  split at h
  · cases h; simp [one]
  · split at h <;> cases h; simp [number]
  · split at h
    · exact intOpnd_length h
    · cases h
  · cases h

theorem wrapped_length {I : Inst} {e : Affine} (h : wrapped m P I = some e) : e.terms.length ≤ 2 := by
  unfold wrapped at h
  split at h
  · split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, h⟩ := h
      have h1 := intOpnd_length ha
      have h2 := intOpnd_length hb
      split at h
      · cases h; simp only [Affine.plus, List.length_append]; omega
      · split at h
        · cases h; simp only [Affine.minus, Affine.plus, Affine.times, Lin.times, List.length_append, List.length_map]; omega
        · cases h
    · cases h
  · cases h

theorem fitGoals_narrow {t : Bool × Nat} {e : Affine} (h : e.terms.length ≤ 2) : Narrow WIDTH (fitGoals t e) := by
  intro r hr
  simp only [fitGoals, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rw [atMost_length] <;> simp only [number, List.length_nil, WIDTH] <;> omega

theorem onArgs_length {ps : List Nat} {args : List Opnd} {n : Node} {a : Affine} (h : onArgs P ps args n = some a) :
    a.terms.length ≤ 1 := by
  unfold onArgs at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    exact passed_length h
  · cases h

theorem callRows_narrow (I : Inst) : Narrow 3 (callRows P S I) := by
  unfold callRows
  split
  · split
    · intro r hr
      obtain ⟨s, _, h⟩ := List.mem_filterMap.mp hr
      split at h
      · rename_i hs
        simp only [Row.through, Option.map_eq_some_iff] at h
        obtain ⟨a, ha, rfl⟩ := h
        refine Nat.le_trans (substWith_length (fun n b hb => ?_) ha) hs.1
        unfold onCall at hb
        split at hb
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb; simp [one]
        · exact onArgs_length hb
      · cases h
    · exact nil_narrow
  · exact nil_narrow

theorem instRows_narrow (shown : Bool) (I : Inst) : Narrow 3 (instRows m P S shown I) := by
  apply exactlyTwo_narrow
  split
  · split
    · exact callRows_narrow I
    · exact nil_narrow
  split
  · rename_i r _
    split
    · rename_i he
      have := wrapped_length he
      exact equal_narrow (by simp only [one, List.length_singleton]; omega)
    unfold resultRows
    split
    · split
      · rename_i y _
        cases hn : natOpnd P y with
        | none => exact nil_narrow
        | some n =>
          have := natOpnd_length hn
          simp only [Option.map_some, Option.getD_some]
          exact equal_narrow (by simp only [one, List.length_singleton]; omega)
      · exact nil_narrow
    · split
      · exact nil_narrow
      · split
        · rename_i he
          have := arith_length he
          exact equal_narrow (by simp only [one, List.length_singleton]; omega)
        · rename_i he
          have := copied_length he
          exact equal_narrow (by simp only [one, List.length_singleton]; omega)
        · split
          · exact nil_narrow
          · cases hb : bitRows m P I _ (one (nodeVal r)) with
            | none => exact nil_narrow
            | some rows => exact bitRows_narrow hb
  · unfold passedRows
    split
    · split
      · rename_i i n hi hn
        have h1 := natOpnd_length hi
        have h2 := natOpnd_length hn
        split
        · intro r hr
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          subst hr; rw [atMost_length]; omega
        · exact nil_narrow
      · exact nil_narrow
    · exact nil_narrow

theorem rangeRows_narrow (n : Node) : Narrow 1 (rangeRows P n) := by
  apply exactlyTwo_narrow
  split
  · split
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [atMost_length, number, one]
    · exact nil_narrow
  · split
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; simp [atMost_length, number, one]
    · exact nil_narrow

theorem rowsWhen_narrow {I : Inst} {holds : Bool} {rows : List Row} (h : rowsWhen P I holds = some rows) :
    Narrow 2 rows := by
  unfold rowsWhen at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, h⟩ := h
    have h1 := intOpnd_length ha
    have h2 := intOpnd_length hb
    split at h <;> first
      | (cases h; done)
      | (cases h
         first
           | (exact equal_narrow (by omega))
           | (intro r hr
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              subst hr; rw [atMost_length]; omega))
  · cases h

theorem condRows_narrow {ix : Index} {b : Nat} {V : View} {o : Opnd} {holds : Bool} {rows : List Row}
    (h : condRows P ix b V o holds = some rows) : Narrow 2 rows := by
  simp only [condRows, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  exact rowsWhen_narrow h

theorem Narrow.mono {n m : Nat} {rs : List Row} (h : Narrow n rs) (hm : n ≤ m) : Narrow m rs :=
  fun r hr => Nat.le_trans (h r hr) hm

theorem rowsSize_two {n : Nat} {rs : List Row} (h : Narrow n rs) : rowsSize rs ≤ (n + 1) * rs.length := by
  induction rs with
  | nil => simp [rowsSize]
  | cons r rs ih =>
    have h1 := h r (by simp)
    have h2 := ih (fun s hs => h s (by simp [hs]))
    simp only [rowsSize, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one] at *
    omega

theorem rowsSize_append (a b : List Row) : rowsSize (a ++ b) = rowsSize a + rowsSize b := by
  simp [rowsSize]

theorem rowsSize_flatMap {α : Type} {l : List α} {f : α → List Row} {k : Nat} (h : ∀ a, rowsSize (f a) ≤ k) :
    rowsSize (l.flatMap f) ≤ k * l.length := by
  induction l with
  | nil => simp [rowsSize]
  | cons a l ih =>
    have := h a
    rw [List.flatMap_cons, rowsSize_append, List.length_cons, Nat.mul_add]; omega

theorem own_size (B : Block) (k : BlockCert) :
    rowsSize (ownRows m P S B k) ≤ rowsSize k.inv + 4 * k.typed.length + 8 * B.insts.length := by
  simp only [ownRows, rowsSize_append]
  have h1 := rowsSize_flatMap (l := k.typed) (f := rangeRows P) (k := 4) (fun n => by
    have := rowsSize_two (rangeRows_narrow (P := P) n)
    rw [show (rangeRows P n).length = 2 from exactlyTwo_length _] at this; omega)
  have h2 := rowsSize_flatMap (l := B.insts.zipIdx) (f := fun p => instRows m P S (k.shown p.2) p.1) (k := 8) (fun p => by
    have := rowsSize_two (instRows_narrow (m := m) (P := P) (S := S) (k.shown p.2) p.1)
    rw [show (instRows m P S (k.shown p.2) p.1).length = 2 from exactlyTwo_length _] at this; omega)
  rw [List.length_zipIdx] at h2
  omega

theorem flat_length (bs : List Block) (k : Nat) : (flatFrom k bs).length = (bs.map (fun B => B.insts.length)).sum := by
  induction bs generalizing k with
  | nil => rfl
  | cons B bs ih => simp only [flatFrom, List.length_append, List.length_map, List.length_zipIdx, ih, List.map_cons, List.sum_cons]

theorem paramSites_length (bs : List Block) : (paramSites bs).length = (bs.map (fun B => B.params.length)).sum := by
  simp only [paramSites, List.length_flatMap, List.length_map, List.length_zipIdx]
  exact sum_index bs 0 (fun B => B.params.length)

end

theorem rowOk_cost (names : Nat → Bool) (r : Row) : (rowOk names r).cost ≤ 2 * (r.terms.length + 1) := by
  unfold rowOk
  refine Nat.le_trans (and_cost (of_cost _ 1) (fun _ => each_cost (g := fun _ => 2) (fun t _ => ?_))) ?_
  · exact Nat.succ_le_succ (of_cost _ 1)
  · rw [const_sum]; omega

theorem rows_cost {rs : List Row} (names : Nat → Bool) : (Timed.each rs (rowOk names)).cost ≤ 3 * rowsSize rs + 1 := by
  refine Nat.le_trans (each_cost (g := fun r => 3 * (r.terms.length + 1)) (fun r _ => ?_)) ?_
  · have := rowOk_cost names r; omega
  · rw [sum_scale]; exact Nat.le_refl _

section
variable {m : Level} {P : Prog} {S : Promises} {c : Cert}

structure Slim (m : Level) (P : Prog) (S : Promises) (c : Cert) : Prop where
  inv : ∀ (b : Nat) V, (viewsOf m P S c)[b]? = some V → Narrow WIDTH V.inv
  facts : ∀ (b : Nat) V, (viewsOf m P S c)[b]? = some V → Narrow WIDTH V.facts

theorem slim_of {ix : Index} (h : (Timed.each (viewsOf m P S c).zipIdx (fun V => blockOk ix V.2 V.1)).val = true) : Slim m P S c := by
  have hinv : ∀ (b : Nat) V, (viewsOf m P S c)[b]? = some V → Narrow WIDTH V.inv := by
    intro b V hV r hr
    have := each_val.mp h (V, b) (List.mem_zipIdx_iff_getElem?.mpr hV)
    simp only [blockOk, and_val, each_val] at this
    exact (rowOk_val (this.1 r hr)).1
  have hown : ∀ (d : Nat) B k, P.bs[d]? = some B → c.blocks[d]? = some k → Narrow WIDTH (ownRows m P S B k) := by
    intro d B k hB hk r hr
    have h1 := hinv d _ (viewsOf_get hB hk)
    simp only [ownRows, List.mem_append, List.mem_flatMap] at hr
    rcases hr with (hr | ⟨n, _, hr⟩) | ⟨p, _, hr⟩
    · exact h1 r hr
    · exact (rangeRows_narrow n).mono (by simp [WIDTH]) r hr
    · exact (instRows_narrow _ p.1).mono (by simp [WIDTH]) r hr
  refine ⟨hinv, fun b V hV r hr => ?_⟩
  obtain ⟨B, k, hB, hk, rfl⟩ := viewsOf_some hV
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨d, _, B', k', hB', hk', hr⟩ := mem_above hr
    exact hown d B' k' hB' hk' r hr
  · exact hown b B k hB hk r hr

theorem take_narrow {n k : Nat} {rs : List Row} (h : Narrow n rs) : Narrow n (rs.take k) :=
  fun r hr => h r (List.mem_of_mem_take hr)

theorem scalingOf_short {V : View} {j : Nat} {s : ProductStep} {r : Scaling} (h : scalingOf P V j s = some r) :
    r.lower.terms.length ≤ 3 ∧ r.upper.terms.length ≤ 3 := by
  simp only [scalingOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨p, _, q, _, ⟨a, d, w⟩, _, factor, hf, rfl⟩ := h
  have := natOpnd_length hf
  simp only [atMost_length, Affine.plus, Affine.times, Lin.times, one, number, List.length_append, List.length_map,
    List.length_singleton, List.length_nil]
  omega

theorem edgeOk_cost (hs : Slim m P S c) (ix : Index) (e : Edge) (k : EdgeCert) :
    (edgeOk P ix (viewsOf m P S c) e k).cost + 1 ≤ 579 * (proofsSize k.proofs + k.products.length + 1) := by
  unfold edgeOk
  refine Nat.le_trans (Nat.succ_le_succ (and_cost (y := 579 * proofsSize k.proofs + 9 * k.products.length + 25) (of_cost _ 1) (fun _ => ?_))) (by omega)
  split
  · rename_i V T hV hT
    have hz := sum_zip (l := T.carried) (m := k.products) (fun _ => 9)
    rw [const_sum k.products] at hz
    refine Nat.le_trans (and_cost (of_cost _ 2) (fun _ => and_cost (of_cost _ 20) (fun _ => and_cost
      (each_cost (g := fun p : Product × Nat => 9) (fun _ _ => Nat.succ_le_succ (of_cost _ 8)))
      (fun _ => proveThrough_cost ?_ ?_)))) (by omega)
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hs.facts _ V hV r hr
      · split at hr
        · rename_i o holds _
          cases hrows : condRows P ix e.src V o holds with
          | none => rw [hrows] at hr; simp at hr
          | some rows =>
            rw [hrows] at hr
            exact (condRows_narrow hrows).mono (by simp [WIDTH]) r hr
        · simp at hr
    · intro n a h
      unfold onEdge at h
      split at h
      · cases h; simp [one]
      · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
        exact passed_length h
  · exact Nat.le_trans (of_cost _ 1) (by omega)

theorem checkOk_cost (hs : Slim m P S c) (k : CheckCert) :
    (checkOk P (flat P.bs) (viewsOf m P S c) k).cost + 1 ≤
      289 * (k.below.length + k.nonneg.length + (k.steps.map (fun s => s.uses.length + 1)).sum + 1) := by
  unfold checkOk
  split
  · rename_i b j x n _ _ _
    split
    · rename_i V i len hV hi hn
      have h1 := intOpnd_length hi
      have h2 := intOpnd_length hn
      have hw : Narrow WIDTH (V.before j) := take_narrow (hs.facts _ V hV)
      have hall : Narrow WIDTH (V.before j ++ k.steps.map (fun s => ((scalingOf P V j s).map (·.upper)).getD TRUE)) := by
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hw r hr
        · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
          cases hsc : scalingOf P V j s with
          | none => simp [TRUE]
          | some r => exact Nat.le_trans (scalingOf_short hsc).2 (by simp [WIDTH])
      have h3 := and_cost (each_cost (l := k.steps) (g := fun s => 289 * (s.uses.length + 1))
          (f := fun s => match scalingOf P V j s with
            | some r => .of true 8 andThen prove (V.before j) s.uses r.lower
            | none => .of false 8) (fun s _ => by
          split
          · rename_i r hr
            have := and_cost (of_cost true 8) (fun _ => prove_short hw s.uses (scalingOf_short hr).1)
            omega
          · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 8)) (by omega)))
        (fun _ => and_cost (b := if (natOpnd P x).isSome then Timed.of true 1
          else prove (V.before j) k.nonneg (atMost (number 0) i 0))
        (prove_short (goal := atMost i len (-1)) hall k.below (by rw [atMost_length]; omega))
        (y := 289 * k.nonneg.length + 119) (fun _ => by
          split
          · exact Nat.le_trans (of_cost _ 1) (by omega)
          · exact prove_short (goal := atMost (number 0) i 0) hw k.nonneg
              (by rw [atMost_length]; simp only [number, List.length_nil]; omega)))
      rw [sum_scale] at h3
      exact Nat.le_trans (Nat.succ_le_succ h3) (by omega)
    · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)
  · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)

theorem branchOk_cost (hs : Slim m P S c) (ix : Index) (holds : Bool) (k : Nat × List (List Use)) :
    (branchOk P ix (viewsOf m P S c) holds k).cost + 1 ≤ 579 * (proofsSize k.2 + 1) := by
  unfold branchOk
  split
  · rename_i V hV
    split
    · split
      · rename_i goals hg
        have := and_cost (of_cost true 20) (fun _ => proveAll_cost (proofs := k.2) (hs.facts _ V hV)
          ((condRows_narrow hg).mono (by simp [WIDTH])))
        omega
      · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 20)) (by omega)
    · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)
  · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)

theorem fitOk_cost (hs : Slim m P S c) (k : FitCert) :
    (fitOk P (flat P.bs) (viewsOf m P S c) k).cost + 1 ≤ 289 * (k.below.length + k.above.length + 1) := by
  unfold fitOk
  split
  · rename_i b j I _
    split
    · rename_i V t e hV _ he
      have h1 := arith_length he
      have hw : Narrow WIDTH (V.before j) := take_narrow (hs.facts _ V hV)
      have h3 := and_cost
        (prove_short (goal := atMost (number (W128.loZ t.1 t.2)) e 0) hw k.below
          (by rw [atMost_length]; simp only [number, List.length_nil]; omega))
        (fun _ => prove_short (goal := atMost e (number (W128.hiZ t.1 t.2)) 0) hw k.above
          (by rw [atMost_length]; simp only [number, List.length_nil]; omega))
      exact Nat.le_trans (Nat.succ_le_succ h3) (by omega)
    · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)
  · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)

theorem postOk_cost (hs : Slim m P S c) (ix : Index) (edges : List Edge) :
    (postOk P ix edges (viewsOf m P S c) c).cost ≤
      3 * rowsSize c.post + c.edges.length + P.bs.length + 579 * (c.rets.map (fun k => proofsSize k.proofs + k.products.length + 1)).sum + 4 := by
  unfold postOk
  simp only
  split
  · exact Nat.le_trans (of_cost _ 1) (by omega)
  · refine Nat.le_trans (and_cost (rows_cost _) (fun _ => and_cost (of_cost _ _) (fun _ => and_cost (of_cost _ _)
      (fun _ => each_cost (g := fun p : (Nat × Option Opnd) × EdgeCert => 579 * (proofsSize p.2.proofs + p.2.products.length + 1)) ?_)))) ?_
    · intro ⟨⟨b, o⟩, k⟩ _
      simp only
      split
      · rename_i V hV
        have := and_cost (of_cost (decide (k.src = b)) 1) (fun _ =>
          proveThrough_cost (f := onReturn P o) (rows := c.post) (proofs := k.proofs) (hs.facts _ V hV) (fun n a h => by
            unfold onReturn at h
            split at h
            · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
              exact passed_length h
            · cases h; simp [one]))
        omega
      · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)
    · have h1 := sum_zip (l := retsOf P.bs) (m := c.rets) (fun k => 579 * (proofsSize k.proofs + k.products.length + 1))
      rw [sum_scale] at h1
      simp only [sum_scale] at *
      omega

theorem stepOk_cost (hs : Slim m P S c) {b : Nat} {V : View} (hV : (viewsOf m P S c)[b]? = some V) (s : StepCert) :
    (stepOk m P S V s).cost + 1 ≤ 579 * (proofsSize s.proofs + 1) := by
  have hw : Narrow WIDTH (V.before s.place) := take_narrow (hs.facts _ V hV)
  unfold stepOk
  split
  · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)
  · split
    · split
      · rename_i g args _
        have := and_cost (of_cost true 1) (fun _ => proveThrough_cost (f := onArgs P (S g).params args) (rows := (S g).needs)
          (proofs := s.proofs) hw (fun _ _ => onArgs_length))
        omega
      · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 1)) (by omega)
    · split
      · rename_i e t he _
        have := and_cost (of_cost true 4) (fun _ => proveAll_cost (goals := fitGoals t e) (proofs := s.proofs) hw
          (fitGoals_narrow (wrapped_length he)))
        omega
      · exact Nat.le_trans (Nat.succ_le_succ (of_cost _ 4)) (by omega)

theorem steps_cost (hs : Slim m P S c) :
    (Timed.each (viewsOf m P S c) (fun V => .each V.proved (stepOk m P S V))).cost ≤
      (c.blocks.map (fun k => 579 * (k.proved.map (fun s => proofsSize s.proofs + 1)).sum + 2)).sum + 1 := by
  refine Nat.le_trans (each_cost (g := fun V => 579 * (V.proved.map (fun s => proofsSize s.proofs + 1)).sum + 2)
    (fun V hV => ?_)) ?_
  · obtain ⟨b, hb⟩ := List.mem_iff_getElem?.mp hV
    have := each_cost (l := V.proved) (f := stepOk m P S V) (g := fun s => 579 * (proofsSize s.proofs + 1))
      (fun s _ => stepOk_cost hs hb s)
    rw [sum_scale] at this
    omega
  · refine Nat.succ_le_succ ?_
    simp only [viewsOf, List.map_map]
    have h1 := sum_index (P.bs.zip c.blocks) 0
      (fun p => 579 * (p.2.proved.map (fun s => proofsSize s.proofs + 1)).sum + 2)
    refine Nat.le_trans (Nat.le_of_eq (Eq.trans ?_ h1))
      (sum_zip (fun k : BlockCert => 579 * (k.proved.map (fun s => proofsSize s.proofs + 1)).sum + 2))
    rfl

theorem nests_cost (ix : Index) : (Timed.each c.blocks.zipIdx (fun k => nestOk P ix c k.2 k.1)).cost ≤ 3 * c.blocks.length + 1 := by
  refine Nat.le_trans (each_cost (g := fun _ => 3) (fun k _ => ?_)) (by rw [const_sum, List.length_zipIdx]; omega)
  unfold nestOk
  split
  · exact Nat.succ_le_succ (Nat.le_succ_of_le (of_cost _ 1))
  · exact Nat.succ_le_succ (of_cost _ 2)

theorem callsOk_cost (sites : List (Nat × Nat × Inst)) (views : List View) :
    (Timed.each c.calls (callOk P sites views)).cost ≤ 5 * c.calls.length + 1 := by
  refine Nat.le_trans (each_cost (g := fun _ => 5) (fun _ _ => Nat.succ_le_succ (of_cost _ 4))) ?_
  rw [const_sum]; omega

theorem buildCost_le : buildCost m P S c ≤
    (P.bs.map (fun B => 28 * B.insts.length + B.params.length + 1)).sum
      + (c.blocks.map (fun k => 2 * rowsSize k.inv + 4 * k.typed.length + 4 * k.products.length)).sum + 1 := by
  unfold buildCost
  refine Nat.succ_le_succ ?_
  have := sum_zipWith (l := P.bs) (m := c.blocks) (f := id)
    (w := fun B k => rowsSize (ownRows m P S B k) + (ownProducts P B k).length + closedCost B k + B.insts.length + B.params.length + 1)
    (g := fun B => 28 * B.insts.length + B.params.length + 1)
    (h := fun k => 2 * rowsSize k.inv + 4 * k.typed.length + 4 * k.products.length) (fun B k => by
      have := own_size (m := m) (P := P) (S := S) B k
      simp only [id, ownProducts, closedCost, WIDTH, List.length_append, List.length_map]
      omega)
  simpa using this

theorem indexOk_cost (ix : Index) : (indexOk P ix).cost ≤
    18 * (P.bs.map (fun B => B.insts.length)).sum + 2 * (P.bs.map (fun B => B.params.length)).sum + 2 := by
  unfold indexOk
  refine Nat.le_trans (and_cost (each_cost (g := fun _ => 18) (fun _ _ => Nat.succ_le_succ (of_cost _ 17)))
    (fun _ => each_cost (g := fun _ => 2) (fun _ _ => Nat.succ_le_succ (of_cost _ 1)))) ?_
  rw [const_sum, const_sum, paramSites_length, show (flat P.bs).length = _ from flat_length P.bs 0]
  omega

theorem blocksOk_cost (ix : Index) : (Timed.each (viewsOf m P S c).zipIdx (fun V => blockOk ix V.2 V.1)).cost ≤
    4 * (c.blocks.map (fun k => rowsSize k.inv + k.products.length + 1)).sum + 1 := by
  refine Nat.le_trans (each_cost (g := fun V => 4 * (rowsSize V.1.inv + V.1.carried.length + 1)) (fun V _ => ?_)) ?_
  · have h := and_cost (rows_cost (rs := V.1.inv) (ix.kept V.2 0)) (fun _ => each_cost (l := V.1.carried)
      (f := fun p => .of (decide (V.2 ≠ 0) && ix.kept V.2 0 p.res && ix.kept V.2 0 p.left && ix.kept V.2 0 p.right) 3)
      (g := fun _ => 4) (fun _ _ => Nat.succ_le_succ (of_cost _ 3)))
    rw [const_sum] at h
    exact Nat.le_trans (Nat.succ_le_succ h) (by omega)
  · rw [sum_index (viewsOf m P S c) 0 (fun V => 4 * (rowsSize V.inv + V.carried.length + 1)), sum_scale]
    have h1 := sum_index (P.bs.zip c.blocks) 0 (fun p => rowsSize p.2.inv + p.2.products.length + 1)
    have h2 : ((viewsOf m P S c).map (fun V => rowsSize V.inv + V.carried.length + 1)).sum ≤
        (c.blocks.map (fun k => rowsSize k.inv + k.products.length + 1)).sum := by
      simp only [viewsOf, List.map_map]
      refine Nat.le_trans (Nat.le_of_eq (Eq.trans ?_ h1)) (sum_zip (fun k : BlockCert => rowsSize k.inv + k.products.length + 1))
      rfl
    omega

theorem sum_split {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem length_sum {α : Type} (l : List α) : l.length = (l.map (fun _ => 1)).sum := by
  rw [const_sum]; omega

theorem acceptAt_cost (m : Level) (P : Prog) (S : Promises) (c : Cert) :
    (acceptAt m P S c).cost ≤ 1000 * (c.size + ((P.bs.map (fun B => B.insts.length + B.params.length + 1)).sum)) := by
  unfold acceptAt
  simp only
  refine Nat.le_trans (and_cost (Nat.le_trans (of_cost _ _) (buildCost_le (m := m) (P := P) (S := S) (c := c))) (fun _ =>
      and_cost (indexOk_cost _) (fun _ =>
      and_cost (nests_cost (P := P) (c := c) _) (fun _ =>
      and_cost (blocksOk_cost (m := m) (P := P) (S := S) (c := c) _) (fun hs =>
      and_cost (steps_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs)) (fun _ =>
      and_cost (of_cost _ _) (fun _ =>
      and_cost (Nat.le_trans (each_cost (fun e _ => edgeOk_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs) _ e.1 e.2))
        (Nat.succ_le_succ (sum_zip (fun k : EdgeCert => 579 * (proofsSize k.proofs + k.products.length + 1))))) (fun _ =>
      and_cost (each_cost (fun k _ => checkOk_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs) k)) (fun _ =>
      and_cost (each_cost (fun k _ => branchOk_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs) _ _ k)) (fun _ =>
      and_cost (each_cost (fun k _ => branchOk_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs) _ _ k)) (fun _ =>
      and_cost (each_cost (fun k _ => fitOk_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs) k)) (fun _ =>
      and_cost (callsOk_cost _ _) (fun _ =>
        postOk_cost (m := m) (P := P) (S := S) (c := c) (slim_of hs) _ _))))))))))))) ?_
  have e1 := length_sum P.bs
  have e2 := length_sum c.edges
  have e4 := length_sum c.blocks
  have e3 : c.edges.length ≤ (c.edges.map (fun E => proofsSize E.proofs + E.products.length + 1)).sum := by
    rw [length_sum]; exact sum_le (fun _ _ => by omega)
  simp only [sum_scale, sum_split, const_sum, Cert.size] at *
  omega

theorem accept_cost (P : Prog) (c : Cert) :
    (accept P c).cost ≤ 1000 * (c.size + ((P.bs.map (fun B => B.insts.length + B.params.length + 1)).sum)) :=
  acceptAt_cost .plain P noPromises c

end

end Linear
