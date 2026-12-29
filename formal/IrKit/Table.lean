import IrKit.Rule
set_option autoImplicit false

namespace Ir

def Tm.atom : Tm → Bool
  | .name _ | .int _ | .bool _ | .word _ | .cst _ => true
  | _ => false

def Tm.passes (F : Fixed) (T : Tables) (φ : Nat → Val) : Tm → Prop
  | .app op ty tys as => ∃ v, got F T op ty tys (Tm.evals F T φ as) = .val v
  | _ => True

def mixKey (h x : Nat) : Nat := (h * 1000003 + x) % 2305843009213693951

def Tm.key : Tm → Nat
  | .name v => mixKey 1 v
  | .int z => mixKey 2 z.natAbs
  | .bool b => if b then 3 else 4
  | .word a => mixKey 5 a.toNat
  | .cst _ => 6
  | .app op _ _ as => mixKey (Tm.keys as) (op.ctorIdx + 8)
  | .elem b i s => mixKey (mixKey b.key i.key) s
  | .off b n => mixKey b.key n
where
  Tm.keys : List Tm → Nat
    | [] => 7
    | a :: as => mixKey (Tm.keys as) a.key

structure Tab where
  nodes : Array Tm := #[]
  index : Std.TreeMap Nat (List Nat) := ∅
  passed : Std.TreeMap Nat Bool := ∅
  truth : Std.TreeMap Nat Bool := ∅
  ints : Std.TreeMap Nat (List (Int × Bool)) := ∅

namespace Tab

variable (F : Fixed) (T : Tables)

def size (tab : Tab) : Nat := tab.nodes.size

structure Fit (tab : Tab) (φ : Nat → Val) : Prop where
  bound : ∀ (i : Nat) (t : Tm), tab.nodes[i]? = some t → t.upto (i + 1) = true
  node : ∀ (i : Nat) (t : Tm), tab.nodes[i]? = some t → t.eval F T φ = φ i
  passed : ∀ (i : Nat) (b : Bool), tab.passed[i]? = some b → ∃ t, tab.nodes[i]? = some t ∧ t.passes F T φ
  truth : ∀ (i : Nat) (b : Bool), tab.truth[i]? = some b → i < tab.size ∧ (φ i).isTrue = b
  ints : ∀ (i : Nat) (l : List (Int × Bool)), tab.ints[i]? = some l → i < tab.size ∧ ∀ p ∈ l, decide ((φ i).toInt = p.1) = p.2

def Agree (n : Nat) (φ ψ : Nat → Val) : Prop := ∀ i < n, φ i = ψ i

variable {F T} {tab : Tab} {φ ψ : Nat → Val}

theorem Agree.trans {n k : Nat} {χ : Nat → Val} (h : Agree n φ ψ) (l : Agree k ψ χ) (hk : n ≤ k) : Agree n φ χ :=
  fun i hi => (h i hi).trans (l i (Nat.lt_of_lt_of_le hi hk))

mutual
theorem upto_mono {n k : Nat} (h : n ≤ k) : ∀ t : Tm, t.upto n = true → t.upto k = true
  | .name v, l => by simp only [Tm.upto, decide_eq_true_eq] at l ⊢; omega
  | .int _, _ | .bool _, _ | .word _, _ | .cst _, _ => rfl
  | .app _ _ _ as, l => uptos_mono h as l
  | .elem b i _, l => by
    simp only [Tm.upto, Bool.and_eq_true] at l ⊢; exact ⟨upto_mono h b l.1, upto_mono h i l.2⟩
  | .off b _, l => upto_mono h b l
theorem uptos_mono {n k : Nat} (h : n ≤ k) : ∀ as : List Tm, Tm.uptos n as = true → Tm.uptos k as = true
  | [], _ => rfl
  | a :: as, l => by
    simp only [Tm.uptos, Bool.and_eq_true] at l ⊢; exact ⟨upto_mono h a l.1, uptos_mono h as l.2⟩
end

theorem uptos_iff {n : Nat} {as : List Tm} : Tm.uptos n as = true ↔ ∀ a ∈ as, a.upto n = true := by
  induction as with
  | nil => simp [Tm.uptos]
  | cons a as ih => simp [Tm.uptos, ih]

theorem passes_congr {n : Nat} (h : Agree n φ ψ) {t : Tm} (ht : t.upto n = true) :
    t.passes F T φ → t.passes F T ψ := by
  cases t <;> first | exact id | skip
  intro ⟨v, hv⟩
  exact ⟨v, by rw [← Tm.evals_congr h _ ht]; exact hv⟩

def push (tab : Tab) (t : Tm) : Tab :=
  { tab with nodes := tab.nodes.push t, index := tab.index.insert t.key (tab.size :: tab.index.getD t.key []) }

theorem push_size (t : Tm) : (tab.push t).size = tab.size + 1 := by simp [push, size]

theorem push_node {t u : Tm} {i : Nat} (h : (tab.push t).nodes[i]? = some u) :
    (i < tab.size ∧ tab.nodes[i]? = some u) ∨ (i = tab.size ∧ u = t) := by
  simp only [push, Array.getElem?_push] at h
  split at h
  · rename_i e; cases h; exact .inr ⟨e, rfl⟩
  · exact .inl ⟨(Array.getElem?_eq_some_iff.mp h).1, h⟩

theorem push_old {t : Tm} {i : Nat} (h : i < tab.size) : (tab.push t).nodes[i]? = tab.nodes[i]? := by
  simp only [push, Array.getElem?_push]; rw [ite_eq_right (by simp only [size] at h; omega)]

theorem Fit.push (h : Fit F T tab φ) {t : Tm} (ht : t.upto (tab.size + 1) = true) (hp : Agree tab.size φ ψ)
    (hv : t.eval F T ψ = ψ tab.size) : Fit F T (tab.push t) ψ where
  bound i u hu := by
    rcases push_node hu with ⟨_, h'⟩ | ⟨rfl, rfl⟩
    · exact h.bound i u h'
    · exact ht
  node i u hu := by
    rcases push_node hu with ⟨hi, h'⟩ | ⟨rfl, rfl⟩
    · rw [← hp i hi, ← h.node i u h']
      exact (Tm.eval_congr hp u (upto_mono hi u (h.bound i u h'))).symm
    · exact hv
  passed i b hb := by
    obtain ⟨u, h1, h2⟩ := h.passed i b hb
    have hi : i < tab.size := (Array.getElem?_eq_some_iff.mp h1).1
    exact ⟨u, by rw [push_old hi]; exact h1, passes_congr hp (upto_mono hi u (h.bound i u h1)) h2⟩
  truth i b hb := by
    obtain ⟨h1, h2⟩ := h.truth i b hb
    exact ⟨by rw [push_size]; omega, hp i h1 ▸ h2⟩
  ints i l hl := by
    obtain ⟨h1, h2⟩ := h.ints i l hl
    exact ⟨by rw [push_size]; omega, hp i h1 ▸ h2⟩

def set (φ : Nat → Val) (n : Nat) (v : Val) : Nat → Val := fun i => if i = n then v else φ i

theorem set_agree (n : Nat) (v : Val) : Agree n φ (set φ n v) := fun i hi => by
  simp only [set]; rw [ite_eq_right (by omega)]

theorem set_at (n : Nat) (v : Val) : set φ n v n = v := by simp [set]

structure Grown (F : Fixed) (T : Tables) (tab : Tab) (φ : Nat → Val) (tab' : Tab) (a : Tm) (v : Val) (ψ : Nat → Val) : Prop where
  fit : Fit F T tab' ψ
  agree : Agree tab.size φ ψ
  size : tab.size ≤ tab'.size
  upto : a.upto tab'.size = true
  eval : a.eval F T ψ = v

def free (tab : Tab) : Tab × Tm := (tab.push (.name tab.size), .name tab.size)

theorem free_spec (h : Fit F T tab φ) (v : Val) : ∃ ψ, Grown F T tab φ tab.free.1 tab.free.2 v ψ :=
  ⟨set φ tab.size v, h.push (by simp [Tm.upto]) (set_agree _ _) rfl, set_agree _ _, by simp [free, push_size],
    by simp [free, push_size, Tm.upto], by simp [free, Tm.eval, set_at]⟩

def look (tab : Tab) (t : Tm) : Option Nat :=
  (tab.index.getD t.key []).find? fun j => match tab.nodes[j]? with | some u => t.same u | none => false

theorem look_spec {t : Tm} {j : Nat} (h : tab.look t = some j) : tab.nodes[j]? = some t := by
  have := List.find?_some h
  split at this
  · rename_i u hu; rw [hu, Tm.same_eq this]
  · cases this

def intern (tab : Tab) (t : Tm) : Tab × Tm :=
  if t.atom then (tab, t) else match tab.look t with
    | some j => (tab, .name j)
    | none => (tab.push t, .name tab.size)

theorem intern_spec (h : Fit F T tab φ) {t : Tm} (ht : t.upto tab.size = true) :
    ∃ ψ, Grown F T tab φ (tab.intern t).1 (tab.intern t).2 (t.eval F T φ) ψ := by
  unfold intern
  split
  · exact ⟨φ, h, fun _ _ => rfl, Nat.le_refl _, ht, rfl⟩
  · split
    · rename_i j hj
      have hj := look_spec hj
      exact ⟨φ, h, fun _ _ => rfl, Nat.le_refl _, decide_eq_true (Array.getElem?_eq_some_iff.mp hj).1,
        (h.node j t hj).symm⟩
    · have ag := set_agree (φ := φ) tab.size (t.eval F T φ)
      refine ⟨set φ tab.size (t.eval F T φ), h.push (upto_mono (Nat.le_succ _) t ht) ag ?_, ag, by simp [push_size],
        by simp [push_size, Tm.upto], by simp [Tm.eval, set_at]⟩
      rw [set_at]; exact (Tm.eval_congr ag t ht).symm

theorem intern_node {t : Tm} (ha : t.atom = false) : ∃ j, (tab.intern t).2 = .name j ∧ (tab.intern t).1.nodes[j]? = some t := by
  unfold intern
  rw [ite_eq_right (by rw [ha]; exact Bool.false_ne_true)]
  split
  · rename_i j hj; exact ⟨j, rfl, look_spec hj⟩
  · exact ⟨tab.size, rfl, by simp [push, size]⟩

mutual
def put (tab : Tab) : Tm → Tab × Tm
  | .app op ty tys as => let r := puts tab as; r.1.intern (.app op ty tys r.2)
  | .elem b i s => let r := put tab b; let q := put r.1 i; q.1.intern (.elem r.2 q.2 s)
  | .off b n => let r := put tab b; r.1.intern (.off r.2 n)
  | t => (tab, t)
def puts (tab : Tab) : List Tm → Tab × List Tm
  | [] => (tab, [])
  | a :: as => let r := put tab a; let q := puts r.1 as; (q.1, r.2 :: q.2)
end

structure Growns (F : Fixed) (T : Tables) (tab : Tab) (φ : Nat → Val) (tab' : Tab) (as : List Tm) (vs : List Val) (ψ : Nat → Val) :
    Prop where
  fit : Fit F T tab' ψ
  agree : Agree tab.size φ ψ
  size : tab.size ≤ tab'.size
  uptos : Tm.uptos tab'.size as = true
  evals : Tm.evals F T ψ as = vs

mutual
theorem put_spec : ∀ (t : Tm) {tab : Tab} {φ : Nat → Val}, Fit F T tab φ → t.upto tab.size = true →
    ∃ ψ, Grown F T tab φ (put tab t).1 (put tab t).2 (t.eval F T φ) ψ
  | .name _, _, φ, h, ht | .int _, _, φ, h, ht | .bool _, _, φ, h, ht | .word _, _, φ, h, ht | .cst _, _, φ, h, ht =>
    ⟨φ, h, fun _ _ => rfl, Nat.le_refl _, ht, rfl⟩
  | .app op ty tys as, tab, φ, h, ht => by
    obtain ⟨ψ, h1⟩ := puts_spec as h ht
    obtain ⟨χ, h2⟩ := intern_spec h1.fit (t := .app op ty tys (puts tab as).2) h1.uptos
    exact ⟨χ, h2.fit, h1.agree.trans h2.agree h1.size, Nat.le_trans h1.size h2.size, h2.upto,
      h2.eval.trans (by simp only [Tm.eval, h1.evals])⟩
  | .elem b i s, tab, φ, h, ht => by
    simp only [Tm.upto, Bool.and_eq_true] at ht
    obtain ⟨ψ, h1⟩ := put_spec b h ht.1
    obtain ⟨χ, h2⟩ := put_spec i h1.fit (upto_mono h1.size i ht.2)
    obtain ⟨ω, h3⟩ := intern_spec h2.fit (t := .elem (put tab b).2 (put (put tab b).1 i).2 s)
      (by simp only [Tm.upto, Bool.and_eq_true]; exact ⟨upto_mono h2.size _ h1.upto, h2.upto⟩)
    refine ⟨ω, h3.fit, (h1.agree.trans h2.agree h1.size).trans h3.agree (Nat.le_trans h1.size h2.size),
      Nat.le_trans h1.size (Nat.le_trans h2.size h3.size), h3.upto, h3.eval.trans ?_⟩
    simp only [Tm.eval, h2.eval, ← Tm.eval_congr h2.agree _ h1.upto, h1.eval, ← Tm.eval_congr h1.agree i ht.2]
  | .off b n, tab, φ, h, ht => by
    obtain ⟨ψ, h1⟩ := put_spec b h ht
    obtain ⟨χ, h2⟩ := intern_spec h1.fit (t := .off (put tab b).2 n) h1.upto
    exact ⟨χ, h2.fit, h1.agree.trans h2.agree h1.size, Nat.le_trans h1.size h2.size, h2.upto,
      h2.eval.trans (by simp only [Tm.eval, h1.eval])⟩
theorem puts_spec : ∀ (as : List Tm) {tab : Tab} {φ : Nat → Val}, Fit F T tab φ → Tm.uptos tab.size as = true →
    ∃ ψ, Growns F T tab φ (puts tab as).1 (puts tab as).2 (Tm.evals F T φ as) ψ
  | [], _, φ, h, _ => ⟨φ, h, fun _ _ => rfl, Nat.le_refl _, rfl, rfl⟩
  | a :: as, tab, φ, h, ht => by
    simp only [Tm.uptos, Bool.and_eq_true] at ht
    obtain ⟨ψ, h1⟩ := put_spec a h ht.1
    obtain ⟨χ, h2⟩ := puts_spec as h1.fit (uptos_mono h1.size as ht.2)
    refine ⟨χ, h2.fit, h1.agree.trans h2.agree h1.size, Nat.le_trans h1.size h2.size, ?_, ?_⟩
    · simp only [puts, Tm.uptos, Bool.and_eq_true]; exact ⟨upto_mono h2.size _ h1.upto, h2.uptos⟩
    · simp only [puts, Tm.evals, h2.evals, ← Tm.eval_congr h2.agree _ h1.upto, h1.eval, ← Tm.evals_congr h1.agree as ht.2]
end

mutual
def peel (tab : Tab) : Tm → Tm
  | .name i => (tab.nodes[i]?).getD (.name i)
  | .app op ty tys as => .app op ty tys (peels tab as)
  | .elem b i s => .elem (peel tab b) (peel tab i) s
  | .off b n => .off (peel tab b) n
  | t => t
def peels (tab : Tab) : List Tm → List Tm
  | [] => []
  | a :: as => peel tab a :: peels tab as
end

mutual
theorem peel_eval (h : Fit F T tab φ) : ∀ t : Tm, (peel tab t).eval F T φ = t.eval F T φ
  | .name i => by
    unfold peel
    cases e : tab.nodes[i]? with
    | none => rfl
    | some t => exact h.node i t e
  | .int _ | .bool _ | .word _ | .cst _ => rfl
  | .app _ _ _ as => by simp only [peel, Tm.eval, peels_eval h as]
  | .elem b i _ => by simp only [peel, Tm.eval, peel_eval h b, peel_eval h i]
  | .off b _ => by simp only [peel, Tm.eval, peel_eval h b]
theorem peels_eval (h : Fit F T tab φ) : ∀ as : List Tm, Tm.evals F T φ (peels tab as) = Tm.evals F T φ as
  | [] => rfl
  | a :: as => by simp only [peels, Tm.evals, peel_eval h a, peels_eval h as]
end

mutual
theorem peel_upto (h : Fit F T tab φ) : ∀ t : Tm, t.upto tab.size = true → (peel tab t).upto tab.size = true
  | .name i, l => by
    unfold peel
    cases e : tab.nodes[i]? with
    | none => exact l
    | some t => exact upto_mono (Array.getElem?_eq_some_iff.mp e).1 t (h.bound i t e)
  | .int _, _ | .bool _, _ | .word _, _ | .cst _, _ => rfl
  | .app _ _ _ as, l => peels_upto h as l
  | .elem b i _, l => by
    simp only [peel, Tm.upto, Bool.and_eq_true] at l ⊢; exact ⟨peel_upto h b l.1, peel_upto h i l.2⟩
  | .off b _, l => peel_upto h b l
theorem peels_upto (h : Fit F T tab φ) : ∀ as : List Tm, Tm.uptos tab.size as = true → Tm.uptos tab.size (peels tab as) = true
  | [], _ => rfl
  | a :: as, l => by
    simp only [peels, Tm.uptos, Bool.and_eq_true] at l ⊢; exact ⟨peel_upto h a l.1, peels_upto h as l.2⟩
end

def peek (tab : Tab) : Nat → List Tm → List Tm
  | 0, as => as
  | n + 1, as => peek tab n (peels tab as)

theorem peek_spec (h : Fit F T tab φ) : ∀ (n : Nat) (as : List Tm), Tm.uptos tab.size as = true →
    Tm.evals F T φ (peek tab n as) = Tm.evals F T φ as ∧ Tm.uptos tab.size (peek tab n as) = true
  | 0, _, l => ⟨rfl, l⟩
  | n + 1, as, l => by
    obtain ⟨h1, h2⟩ := peek_spec h n (peels tab as) (peels_upto h as l)
    exact ⟨h1.trans (peels_eval h as), h2⟩

def pass (tab : Tab) (i : Nat) : Tab := { tab with passed := tab.passed.insert i true }

theorem Fit.pass (h : Fit F T tab φ) {i : Nat} {t : Tm} (hi : tab.nodes[i]? = some t) (ht : t.passes F T φ) :
    Fit F T (tab.pass i) φ where
  bound := h.bound
  node := h.node
  passed j b hb := by
    simp only [Tab.pass, Std.TreeMap.getElem?_insert] at hb
    split at hb
    · rename_i e; cases Nat.compare_eq_eq.mp e; exact ⟨t, hi, ht⟩
    · exact h.passed j b hb
  truth := h.truth
  ints := h.ints

def know (tab : Tab) (i : Nat) (b : Bool) : Tab := { tab with truth := tab.truth.insert i b }

theorem Fit.know (h : Fit F T tab φ) {i : Nat} {b : Bool} (hi : i < tab.size) (ht : (φ i).isTrue = b) :
    Fit F T (tab.know i b) φ where
  bound := h.bound
  node := h.node
  passed := h.passed
  truth j c hc := by
    simp only [Tab.know, Std.TreeMap.getElem?_insert] at hc
    split at hc
    · rename_i e; cases Nat.compare_eq_eq.mp e; cases hc; exact ⟨hi, ht⟩
    · exact h.truth j c hc
  ints := h.ints

def test (tab : Tab) (i : Nat) (z : Int) (b : Bool) : Tab := { tab with ints := tab.ints.insert i ((z, b) :: tab.ints.getD i []) }

theorem Fit.test (h : Fit F T tab φ) {i : Nat} {z : Int} {b : Bool} (hi : i < tab.size) (ht : decide ((φ i).toInt = z) = b) :
    Fit F T (tab.test i z b) φ where
  bound := h.bound
  node := h.node
  passed := h.passed
  truth := h.truth
  ints j l hl := by
    simp only [Tab.test, Std.TreeMap.getElem?_insert] at hl
    split at hl
    · rename_i e
      cases Nat.compare_eq_eq.mp e
      cases hl
      refine ⟨hi, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ht
      · rw [Std.TreeMap.getD_eq_getD_getElem?] at hp
        cases e : tab.ints[i]? with
        | none => rw [e] at hp; cases hp
        | some l => rw [e] at hp; exact (h.ints i l e).2 p hp
    · exact h.ints j l hl

def caseOf (l : List (Int × Bool)) (cs : List (Int × Target)) (d : Target) : Option Target :=
  match l.find? (·.2) with
  | some p => some (((cs.find? (·.1 == p.1)).map (·.2)).getD d)
  | none => if cs.all fun c => l.contains (c.1, false) then some d else none

theorem caseOf_spec {l : List (Int × Bool)} {cs : List (Int × Target)} {d t : Target} {z : Int}
    (h : ∀ p ∈ l, decide (z = p.1) = p.2) (k : caseOf l cs d = some t) : ((cs.find? (·.1 == z)).map (·.2)).getD d = t := by
  unfold caseOf at k
  split at k
  · rename_i p hp
    have h1 := h p (List.mem_of_find?_eq_some hp)
    rw [List.find?_some hp, decide_eq_true_eq] at h1
    cases k; rw [h1]
  · split at k
    · rename_i ha
      cases k
      have : cs.find? (·.1 == z) = none := by
        rw [List.find?_eq_none]
        intro c hc e
        have := h _ (List.contains_iff_mem.mp (List.all_eq_true.mp ha c hc))
        simp only [decide_eq_false_iff_not] at this
        exact this (eq_of_beq e).symm
      rw [this]; rfl
    · cases k

theorem Fit.empty : Fit F T {} φ :=
  ⟨by simp, by simp, fun i b h => by simp at h, fun i b h => by simp at h, fun i b h => by simp at h⟩

def truthOf (tab : Tab) : Tm → Option Bool
  | .name i => tab.truth[i]?
  | .bool b => some b
  | .int z => some (z != 0)
  | _ => none

theorem truthOf_spec (h : Fit F T tab φ) {t : Tm} {b : Bool} (k : tab.truthOf t = some b) : (t.eval F T φ).isTrue = b := by
  unfold truthOf at k
  split at k
  · exact (h.truth _ _ k).2
  · cases k; rfl
  · cases k; rfl
  · cases k

def oblige (tab : Tab) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Tab :=
  let r := tab.intern (.app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as)
  match r.2 with
  | .name j => r.1.pass j
  | _ => r.1

theorem oblige_spec (h : Fit F T tab φ) {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm} {v : Option Val}
    (ha : Tm.uptos tab.size as = true) (hv : got F T op ty tys (Tm.evals F T φ as) = .val v) :
    ∃ ψ, Fit F T (tab.oblige (T := T) op ty tys as) ψ ∧ Agree tab.size φ ψ ∧ tab.size ≤ (tab.oblige (T := T) op ty tys as).size := by
  have hu : (Tm.app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as).upto tab.size = true := ha
  obtain ⟨ψ, h1⟩ := intern_spec h hu
  obtain ⟨j, h2, h3⟩ := intern_node (tab := tab) (t := .app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as) rfl
  unfold oblige
  simp only [h2]
  exact ⟨ψ, h1.fit.pass h3 ⟨v, by rw [← Tm.evals_congr h1.agree as ha, got_slim]; exact hv⟩, h1.agree, h1.size⟩

def seen (tab : Tab) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Bool :=
  match tab.look (.app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as) with
  | some j => tab.passed.contains j
  | none => false

theorem seen_spec (h : Fit F T tab φ) {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm}
    (hs : tab.seen (T := T) op ty tys as = true) : ∃ v, got F T op ty tys (Tm.evals F T φ as) = .val v := by
  unfold seen at hs
  split at hs
  · rename_i j hj
    rw [Std.TreeMap.contains_eq_isSome_getElem?] at hs
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨t, h1, h2⟩ := h.passed j b hb
    rw [look_spec hj] at h1
    cases h1
    obtain ⟨v, hv⟩ := h2
    exact ⟨v, by rw [got_slim] at hv; exact hv⟩
  · cases hs

def choose (T : Tables) (tab : Tab) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .select, [c, a, b] => if T.types.plain .select ty tys then (tab.truthOf c).map fun t => if t then a else b else none
  | _, _ => none

theorem choose_spec (h : Fit F T tab φ) {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm} {t : Tm} {v : Val}
    (ha : Tm.uptos tab.size as = true) (hv : got F T op ty tys (Tm.evals F T φ as) = .val (some v))
    (hc : choose T tab op ty tys as = some t) : t.upto tab.size = true ∧ t.eval F T φ = v := by
  unfold choose at hc
  split at hc
  · rename_i c a b
    split at hc
    · rename_i hp
      simp only [Option.map_eq_some_iff] at hc
      obtain ⟨w, hw, rfl⟩ := hc
      have ht := truthOf_spec h hw
      rw [got_plain hp rfl] at hv
      simp only [runScalar, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, ht, Got.val.injEq, Option.some.injEq] at hv
      simp only [Tm.uptos, Bool.and_eq_true] at ha
      cases w with
      | false => exact ⟨ha.2.2.1, hv⟩
      | true => exact ⟨ha.2.1, hv⟩
    · cases hc
  · cases hc

def node (rs : List Rule) (depth : Nat) (tab : Tab) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm)
    (typed : Bool) : Tab × Tm :=
  let raw := tab.intern (.app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as)
  match choose T tab op ty tys as with
  | some t => (tab, t)
  | none => match if typed then rewrite rs T op ty tys (tab.peek depth as) else none with
    | some t => if t.upto tab.size then tab.put t else raw
    | none => raw

theorem node_spec {rs : List Rule} {depth : Nat} (h : Fit F T tab φ) {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Tm} {typed : Bool} {v : Val} (ha : Tm.uptos tab.size as = true)
    (ht : typed = true → Typed T tys (Tm.evals F T φ as)) (hv : got F T op ty tys (Tm.evals F T φ as) = .val (some v)) :
    ∃ ψ, Grown F T tab φ (tab.node (T := T) rs depth op ty tys as typed).1 (tab.node (T := T) rs depth op ty tys as typed).2 v ψ := by
  have raw : ∃ ψ, Grown F T tab φ (tab.intern (.app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as)).1
      (tab.intern (.app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as)).2 v ψ := by
    obtain ⟨ψ, h1⟩ := intern_spec h (t := .app op (slim T.types op ty tys).1 (slim T.types op ty tys).2 as) ha
    refine ⟨ψ, h1.fit, h1.agree, h1.size, h1.upto, h1.eval.trans ?_⟩
    simp only [Tm.eval, got_slim, hv, Got.out]
  unfold node
  dsimp only
  split
  · rename_i t e
    obtain ⟨h1, h2⟩ := choose_spec h ha hv e
    exact ⟨φ, h, fun _ _ => rfl, Nat.le_refl _, h1, h2⟩
  · split
    · rename_i t e
      split
      · rename_i hu
        split at e
        · rename_i htt
          obtain ⟨p1, _⟩ := peek_spec h depth as ha
          have := rewrite_sound (F := F) (φ := φ) (by rw [p1]; exact ht htt) e
          rw [p1, hv] at this
          cases this
          exact put_spec t h hu
        · cases e
      · exact raw
    · exact raw

def Vouched (φ : Nat → Val) (own : Nat → Option IT) : Prop := ∀ i t, own i = some t → t.fits (φ i).toInt = true

structure _root_.Ir.Sure where
  run : Tables → Tab → (Nat → Option IT) → Op → Option Ty → List (Option Ty) → List Tm → Bool
  sound : ∀ {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val} {own : Nat → Option IT} {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Tm}, Fit F T tab φ → Vouched φ own → Tm.uptos tab.size as = true → Typed T tys (Tm.evals F T φ as) →
    run T tab own op ty tys as = true →
    ∃ v, got F T op ty tys (Tm.evals F T φ as) = .val v

def _root_.Ir.Sure.certain : Sure where
  run T _ _ op _ tys as := Ir.certain T op tys as
  sound _ _ _ ht h := by obtain ⟨v, hv⟩ := certain_sound h ht; exact ⟨some v, hv⟩

theorem got_bounds {a b : Int} (h : a < b) (F : Fixed) (T : Tables) (ty : Option Ty) (tys : List (Option Ty)) :
    got F T .checkBounds ty tys [.int a, .int b] = .val none := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .checkBounds ty tys [.int a, .int b] =
      if a < b then Act.val none ⟨∅, [], 0⟩ else .trap .bounds := rfl
  unfold got
  rw [e, ite_eq_left h]

def _root_.Ir.Sure.bounds : Sure where
  run _ _ _ op _ _ as := match op, as with | .checkBounds, [.int a, .int b] => decide (a < b) | _, _ => false
  sound _ _ _ _ h := by
    split at h
    · exact ⟨none, got_bounds (of_decide_eq_true h) _ _ _ _⟩
    · cases h

def _root_.Ir.baseSures : List Sure := [Sure.certain, Sure.bounds]

def clear (rs : List Rule) (ss : List Sure) (depth : Nat) (tab : Tab) (own : Nat → Option IT) (op : Op) (ty : Option Ty)
    (tys : List (Option Ty)) (as : List Tm) (typed : Bool) : Bool :=
  typed && (ss.any (·.run T tab own op ty tys as) || (rewrite rs T op ty tys (tab.peek depth as)).isSome)

theorem clear_spec {rs : List Rule} {ss : List Sure} {depth : Nat} {own : Nat → Option IT} (h : Fit F T tab φ) (hw : Vouched φ own) {op : Op}
    {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm} {typed : Bool} (ha : Tm.uptos tab.size as = true)
    (ht : typed = true → Typed T tys (Tm.evals F T φ as)) (hc : tab.clear (T := T) rs ss depth own op ty tys as typed = true) :
    ∃ v, got F T op ty tys (Tm.evals F T φ as) = .val v := by
  unfold clear at hc
  rw [Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨h1, h2 | h2⟩ := hc
  · obtain ⟨s, _, hs⟩ := List.any_eq_true.mp h2
    exact s.sound h hw ha (ht h1) hs
  · obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp h2
    obtain ⟨p1, _⟩ := peek_spec h depth as ha
    have := rewrite_sound (F := F) (φ := φ) (by rw [p1]; exact ht h1) e
    rw [p1] at this
    exact ⟨_, this⟩

end Tab
end Ir
