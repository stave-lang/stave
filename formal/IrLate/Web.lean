import IrLate.Bind
set_option autoImplicit false

namespace Ir.Late

open Elide

def spot (v : Vid) : Nat := 3 * v + 1
def lenSpot (v : Vid) : Nat := 3 * v + 2

def readAt (e : Env) (p : Nat) : Int :=
  if p % 3 = 1 then (e.val (p / 3)).toInt else if p % 3 = 2 then reading true (e.val (p / 3)) else 0

inductive Link where
  | le (a b : Nat) (k : Int)
  | gap (r x y : Nat) (c : Int)
  | ne (a b : Nat) (k : Int)
  | mul (r x : Nat) (c : Int)
  | turn (r x : Nat) (c m : Int)
  | area (r x y : Nat)
deriving DecidableEq, Repr

def Link.Says (e : Env) : Link → Prop
  | .le a b k => readAt e a + k ≤ readAt e b
  | .gap r x y c => readAt e r = readAt e x - readAt e y + c
  | .ne a b k => readAt e a + k ≠ readAt e b
  | .mul r x c => 0 ≤ c ∧ readAt e r = readAt e x * c
  | .turn r x c m => readAt e r = readAt e x + c ∨ readAt e r = readAt e x + c - m
  | .area r x y => readAt e r = readAt e x * readAt e y

def Link.spots : Link → List Nat
  | .le a b _ => [a, b]
  | .gap r x y _ => [r, x, y]
  | .ne a b _ => [a, b]
  | .mul r x _ => [r, x]
  | .turn r x _ _ => [r, x]
  | .area r x y => [r, x, y]

abbrev Ends := Std.TreeMap Nat Int

structure Rim where
  lo : Ends := ∅
  hi : Ends := ∅

structure Rim.Says (R : Rim) (e : Env) : Prop where
  lo : ∀ p z, R.lo[p]? = some z → z ≤ readAt e p
  hi : ∀ p z, R.hi[p]? = some z → readAt e p ≤ z

def Rim.raise (R : Rim) (p : Nat) : Option Int → Rim
  | none => R
  | some z => match R.lo[p]? with
    | some y => if y < z then { R with lo := R.lo.insert p z } else R
    | none => { R with lo := R.lo.insert p z }

def Rim.lower (R : Rim) (p : Nat) : Option Int → Rim
  | none => R
  | some z => match R.hi[p]? with
    | some y => if z < y then { R with hi := R.hi.insert p z } else R
    | none => { R with hi := R.hi.insert p z }

def plus (x y : Option Int) (c : Int) : Option Int := match x, y with
  | some x, some y => some (x + y + c)
  | _, _ => none
def minus (x y : Option Int) (c : Int) : Option Int := match x, y with
  | some x, some y => some (x - y + c)
  | _, _ => none

def Rim.nudge (R : Rim) (a b : Nat) (k : Int) : Rim :=
  match R.lo[b]?, R.hi[b]? with
  | some l, some h => if l = h then
      let R := if R.lo[a]? = some (l - k) then R.raise a (some (l - k + 1)) else R
      if R.hi[a]? = some (l - k) then R.lower a (some (l - k - 1)) else R
    else R
  | _, _ => R

def below? (x y : Option Int) (c : Int) : Bool := match x, y with
  | some x, some y => decide (x < y + c)
  | _, _ => false

def Rim.shift (R : Rim) (r x : Nat) (c : Int) : Rim :=
  let R := (R.raise r (R.lo[x]?.map (· + c))).lower r (R.hi[x]?.map (· + c))
  (R.raise x (R.lo[r]?.map (· - c))).lower x (R.hi[r]?.map (· - c))

def Rim.step (R : Rim) : Link → Rim
  | .le a b k => (R.raise b (R.lo[a]?.map (· + k))).lower a (R.hi[b]?.map (· - k))
  | .gap r x y c =>
    let R := (R.raise r (minus R.lo[x]? R.hi[y]? c)).lower r (minus R.hi[x]? R.lo[y]? c)
    let R := (R.raise x (plus R.lo[r]? R.lo[y]? (-c))).lower x (plus R.hi[r]? R.hi[y]? (-c))
    (R.raise y (minus R.lo[x]? R.hi[r]? c)).lower y (minus R.hi[x]? R.lo[r]? c)
  | .ne a b k => (R.nudge a b k).nudge b a (-k)
  | .mul r x c => if 0 ≤ c then (R.raise r (R.lo[x]?.map (· * c))).lower r (R.hi[x]?.map (· * c)) else R
  | .turn r x c m => if below? R.hi[r]? R.lo[x]? c then R.shift r x (c - m) else if below? R.hi[x]? R.lo[r]? (m - c) then R.shift r x c else R
  | .area r x y => match R.lo[x]?, R.lo[y]?, R.hi[x]?, R.hi[y]? with
    | some a, some b, some c, some d => if 0 ≤ a ∧ 0 ≤ b then (R.raise r (some (a * b))).lower r (some (c * d)) else R
    | _, _, _, _ => R

def Rim.begin (S : Vid → Option Box) (firm : Bool) (R : Rim) (p : Nat) : Rim :=
  if p % 3 = 1 then match S (p / 3) with
    | some b => if firm then (R.raise p (some b.1)).lower p (some b.2) else (R.raise p (some (min 0 b.1))).lower p (some (max 0 b.2))
    | none => R
  else if p % 3 = 2 then (R.raise p (some 0)).lower p (some (2 ^ 64 - 1))
  else (R.raise p (some 0)).lower p (some 0)

def rounds : Nat := 4

def Rim.run (fs : List Link) : Nat → Rim → Rim
  | 0, R => R
  | n + 1, R => Rim.run fs n (fs.foldl Rim.step R)

def rimOf (S : Vid → Option Box) (fs : List Link) (ps as : List Nat) : Rim :=
  Rim.run fs rounds ((as ++ fs.flatMap Link.spots).foldl (Rim.begin S false) (ps.foldl (Rim.begin S true) {}))

def Rim.broken (R : Rim) (ps : List Nat) : Bool := ps.any fun p => match R.lo[p]?, R.hi[p]? with
  | some l, some h => decide (h < l)
  | _, _ => false

def grow (D : Ends) (p : Nat) : Option Int → Ends
  | none => D
  | some z => match D[p]? with
    | some y => if y < z then D.insert p z else D
    | none => D.insert p z

def slide (D : Ends) (r x : Nat) (c : Int) : Ends :=
  let D := grow D r (D[x]?.map (· + c))
  grow D x (D[r]?.map (· - c))

def spread1 (R : Rim) (a : Nat) (D : Ends) : Link → Ends
  | .le u v k => grow D v (D[u]?.map (· + k))
  | .gap r x y c =>
    let D := grow D x (plus D[r]? R.lo[y]? (-c))
    let D := grow D r (minus D[x]? R.hi[y]? c)
    let D := grow D x (plus D[y]? R.lo[r]? (-c))
    grow D y (minus D[x]? R.hi[r]? c)
  | .ne u v k =>
    if u = a then (if D[v]? = some k then D.insert v (k + 1) else D)
    else if v = a then (if D[u]? = some (-k) then D.insert u (-k + 1) else D) else D
  | .mul _ _ _ | .area _ _ _ => D
  | .turn r x c m => if below? R.hi[r]? R.lo[x]? c then slide D r x (c - m) else if below? R.hi[x]? R.lo[r]? (m - c) then slide D r x c else D

def reach (R : Rim) (fs : List Link) (a : Nat) : Nat → Ends → Ends
  | 0, D => D
  | n + 1, D => reach R fs a n (fs.foldl (spread1 R a) D)

def Leads (D : Ends) (e : Env) (a : Nat) : Prop := ∀ p k, D[p]? = some k → readAt e a + k ≤ readAt e p

structure Look where
  rim : Rim
  broken : Bool
  from_ : List (Nat × Ends)

def look (S : Vid → Option Box) (fs : List Link) (ps as : List Nat) : Look :=
  let R := rimOf S fs ps as
  let l := as.map fun a => (a, reach R fs a rounds ((∅ : Ends).insert a 0))
  ⟨R, R.broken (as ++ ps ++ fs.flatMap Link.spots) || l.any fun q => (match q.2[q.1]? with | some d => decide (0 < d) | none => false), l⟩

def steep (fs : List Link) : List Nat := 0 :: (fs.filterMap fun l => match l with | .le a _ k => if 0 < k then some a else none | _ => none).eraseDups

def Look.gives (L : Look) (a b : Nat) (k : Int) : Bool :=
  L.broken || (match L.rim.hi[a]?, L.rim.lo[b]? with | some h, some l => decide (h + k ≤ l) | _, _ => false) ||
    L.from_.any fun q => q.1 == a && match q.2[b]? with | some d => decide (k ≤ d) | none => false

def Look.box (L : Look) (p : Nat) : Option Box := match L.rim.lo[p]?, L.rim.hi[p]? with
  | some l, some h => some (l, h)
  | _, _ => none

section
variable {e : Env}

theorem ends_insert (D : Ends) (p q : Nat) (z : Int) : (D.insert p z)[q]? = if p = q then some z else D[q]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : p = q
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.compare_eq_eq.mp e)]

theorem raise_ok {R : Rim} (h : R.Says e) {p : Nat} {o : Option Int} (k : ∀ z, o = some z → z ≤ readAt e p) : (R.raise p o).Says e := by
  have put : ∀ z, z ≤ readAt e p → ({ R with lo := R.lo.insert p z } : Rim).Says e := fun z hz => ⟨fun q y hq => by
    dsimp only at hq
    rw [ends_insert] at hq
    split at hq
    · rename_i e0; subst e0; cases hq; exact hz
    · exact h.lo q y hq, h.hi⟩
  unfold Rim.raise
  split
  · exact h
  · split
    · split
      · exact put _ (k _ rfl)
      · exact h
    · exact put _ (k _ rfl)

theorem lower_ok {R : Rim} (h : R.Says e) {p : Nat} {o : Option Int} (k : ∀ z, o = some z → readAt e p ≤ z) : (R.lower p o).Says e := by
  have put : ∀ z, readAt e p ≤ z → ({ R with hi := R.hi.insert p z } : Rim).Says e := fun z hz => ⟨h.lo, fun q y hq => by
    dsimp only at hq
    rw [ends_insert] at hq
    split at hq
    · rename_i e0; subst e0; cases hq; exact hz
    · exact h.hi q y hq⟩
  unfold Rim.lower
  split
  · exact h
  · split
    · split
      · exact put _ (k _ rfl)
      · exact h
    · exact put _ (k _ rfl)

theorem plus_eq {x y : Option Int} {c z : Int} (h : plus x y c = some z) : ∃ a b, x = some a ∧ y = some b ∧ z = a + b + c := by
  unfold plus at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem minus_eq {x y : Option Int} {c z : Int} (h : minus x y c = some z) : ∃ a b, x = some a ∧ y = some b ∧ z = a - b + c := by
  unfold minus at h
  split at h
  · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases h

theorem nudge_ok {R : Rim} (h : R.Says e) {a b : Nat} {k : Int} (ne : readAt e a + k ≠ readAt e b) : (R.nudge a b k).Says e := by
  unfold Rim.nudge
  split
  · rename_i l u hl hu
    split
    · rename_i same
      subst same
      have b1 := h.lo b _ hl
      have b2 := h.hi b _ hu
      dsimp only
      have h1 : (if R.lo[a]? = some (l - k) then R.raise a (some (l - k + 1)) else R).Says e := by
        split
        · rename_i ha
          have := h.lo a _ ha
          exact raise_ok h fun z hz => by cases hz; omega
        · exact h
      generalize (if R.lo[a]? = some (l - k) then R.raise a (some (l - k + 1)) else R) = R1 at h1 ⊢
      split
      · rename_i ha
        have := h1.hi a _ ha
        exact lower_ok h1 fun z hz => by cases hz; omega
      · exact h1
    · exact h
  · exact h

theorem below_lt {x y : Option Int} {c a b : Int} (h : below? x y c = true) (hx : ∀ z, x = some z → a ≤ z) (hy : ∀ z, y = some z → z ≤ b) : a < b + c := by
  unfold below? at h
  split at h
  · have := of_decide_eq_true h; have := hx _ rfl; have := hy _ rfl; omega
  · cases h

theorem shift_ok {R : Rim} (h : R.Says e) {r x : Nat} {c : Int} (k : readAt e r = readAt e x + c) : (R.shift r x c).Says e := by
  unfold Rim.shift
  dsimp only
  have h1 : ((R.raise r (R.lo[x]?.map (· + c))).lower r (R.hi[x]?.map (· + c))).Says e := by
    refine lower_ok (raise_ok h fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
    · have := h.lo x y hy; omega
    · have := h.hi x y hy; omega
  generalize (R.raise r (R.lo[x]?.map (· + c))).lower r (R.hi[x]?.map (· + c)) = R1 at h1 ⊢
  refine lower_ok (raise_ok h1 fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
  · have := h1.lo r y hy; omega
  · have := h1.hi r y hy; omega

theorem turn_is {R : Rim} (h : R.Says e) {r x : Nat} {c m : Int} (hf : readAt e r = readAt e x + c ∨ readAt e r = readAt e x + c - m) :
    (below? R.hi[r]? R.lo[x]? c = true → readAt e r = readAt e x + (c - m)) ∧ (below? R.hi[x]? R.lo[r]? (m - c) = true → readAt e r = readAt e x + c) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have := below_lt k (h.hi r) (h.lo x); omega
  · have := below_lt k (h.hi x) (h.lo r); omega

theorem step_ok {R : Rim} (h : R.Says e) {f : Link} (hf : f.Says e) : (R.step f).Says e := by
  cases f with
  | le a b k =>
    have hf : readAt e a + k ≤ readAt e b := hf
    refine lower_ok (raise_ok h fun z hz => ?_) fun z hz => ?_
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
      have := h.lo a y hy; omega
    · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
      have := h.hi b y hy; omega
  | gap r x y c =>
    have hf : readAt e r = readAt e x - readAt e y + c := hf
    unfold Rim.step
    dsimp only
    have h1 : ((R.raise r (minus R.lo[x]? R.hi[y]? c)).lower r (minus R.hi[x]? R.lo[y]? c)).Says e := by
      refine lower_ok (raise_ok h fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨p, q, hp, hq, rfl⟩ := minus_eq hz
      · have := h.lo x p hp; have := h.hi y q hq; omega
      · have := h.hi x p hp; have := h.lo y q hq; omega
    generalize (R.raise r (minus R.lo[x]? R.hi[y]? c)).lower r (minus R.hi[x]? R.lo[y]? c) = R1 at h1 ⊢
    have h2 : ((R1.raise x (plus R1.lo[r]? R1.lo[y]? (-c))).lower x (plus R1.hi[r]? R1.hi[y]? (-c))).Says e := by
      refine lower_ok (raise_ok h1 fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨p, q, hp, hq, rfl⟩ := plus_eq hz
      · have := h1.lo r p hp; have := h1.lo y q hq; omega
      · have := h1.hi r p hp; have := h1.hi y q hq; omega
    generalize (R1.raise x (plus R1.lo[r]? R1.lo[y]? (-c))).lower x (plus R1.hi[r]? R1.hi[y]? (-c)) = R2 at h2 ⊢
    refine lower_ok (raise_ok h2 fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨p, q, hp, hq, rfl⟩ := minus_eq hz
    · have := h2.lo x p hp; have := h2.hi r q hq; omega
    · have := h2.hi x p hp; have := h2.lo r q hq; omega
  | ne a b k =>
    have hf : readAt e a + k ≠ readAt e b := hf
    exact nudge_ok (nudge_ok h hf) (by omega)
  | mul r x c =>
    obtain ⟨c0, hf⟩ : 0 ≤ c ∧ readAt e r = readAt e x * c := hf
    simp only [Rim.step]
    rw [ite_eq_left c0]
    refine lower_ok (raise_ok h fun z hz => ?_) fun z hz => ?_ <;> obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
    · rw [hf]; exact Int.mul_le_mul_of_nonneg_right (h.lo x y hy) c0
    · rw [hf]; exact Int.mul_le_mul_of_nonneg_right (h.hi x y hy) c0
  | area r x y =>
    have hf : readAt e r = readAt e x * readAt e y := hf
    simp only [Rim.step]
    split
    · rename_i a b c d ha hb hc hd
      split
      · rename_i z
        have k := product (a := (a, c)) (b := (b, d)) ⟨h.lo x a ha, h.hi x c hc⟩ ⟨h.lo y b hb, h.hi y d hd⟩ z
        rw [← hf] at k
        exact lower_ok (raise_ok h fun _ hz => by cases hz; exact k.1) fun _ hz => by cases hz; exact k.2
      · exact h
    · exact h
  | turn r x c m =>
    have t := turn_is h hf
    simp only [Rim.step]
    split
    · rename_i k; exact shift_ok h (t.1 k)
    · split
      · rename_i k; exact shift_ok h (t.2 k)
      · exact h

theorem steps_ok : ∀ {fs : List Link} {R : Rim}, R.Says e → (∀ f ∈ fs, f.Says e) → (fs.foldl Rim.step R).Says e
  | [], _, h, _ => h
  | f :: fs, _, h, hf => steps_ok (fs := fs) (step_ok h (hf f (List.mem_cons_self ..))) fun g hg => hf g (List.mem_cons_of_mem _ hg)

theorem run_ok {fs : List Link} (hf : ∀ f ∈ fs, f.Says e) : ∀ {n : Nat} {R : Rim}, R.Says e → (Rim.run fs n R).Says e
  | 0, _, h => h
  | n + 1, _, h => run_ok hf (n := n) (steps_ok h hf)

def Sided (S : Vid → Option Box) (e : Env) : Prop := ∀ v b, S v = some b → min 0 b.1 ≤ (e.val v).toInt ∧ (e.val v).toInt ≤ max 0 b.2
def Bound (S : Vid → Option Box) (e : Env) (ps : List Nat) : Prop := ∀ p ∈ ps, p % 3 = 1 → ∀ b, S (p / 3) = some b → b.Holds (e.val (p / 3)).toInt

theorem begin_ok {S : Vid → Option Box} {firm : Bool} {R : Rim} (h : R.Says e) (p : Nat)
    (hS : p % 3 = 1 → ∀ b, S (p / 3) = some b → if firm then b.Holds (e.val (p / 3)).toInt else min 0 b.1 ≤ (e.val (p / 3)).toInt ∧ (e.val (p / 3)).toInt ≤ max 0 b.2) :
    (R.begin S firm p).Says e := by
  unfold Rim.begin
  split
  · rename_i c
    have e0 : readAt e p = (e.val (p / 3)).toInt := by unfold readAt; rw [ite_eq_left c]
    split
    · rename_i b hb
      have := hS c _ hb
      split
      · rename_i k
        rw [ite_eq_left k] at this
        exact lower_ok (raise_ok h fun z hz => by cases hz; rw [e0]; exact this.1) fun z hz => by cases hz; rw [e0]; exact this.2
      · rename_i k
        rw [ite_eq_right k] at this
        exact lower_ok (raise_ok h fun z hz => by cases hz; rw [e0]; exact this.1) fun z hz => by cases hz; rw [e0]; exact this.2
    · exact h
  · rename_i c1
    split
    · rename_i c
      have e0 : readAt e p = reading true (e.val (p / 3)) := by unfold readAt; rw [ite_eq_right c1, ite_eq_left c]
      have : 0 ≤ reading true (e.val (p / 3)) ∧ reading true (e.val (p / 3)) ≤ 2 ^ 64 - 1 := by
        unfold reading
        simp only [ite_true]
        split
        · rename_i a n _; have := n.isLt; omega
        · omega
      exact lower_ok (raise_ok h fun z hz => by cases hz; rw [e0]; exact this.1) fun z hz => by cases hz; rw [e0]; exact this.2
    · rename_i c
      have e0 : readAt e p = 0 := by unfold readAt; rw [ite_eq_right c1, ite_eq_right c]
      exact lower_ok (raise_ok h fun z hz => by cases hz; rw [e0]; exact Int.le_refl _) fun z hz => by cases hz; rw [e0]; exact Int.le_refl _

theorem rim_ok {S : Vid → Option Box} (hS : Sided S e) {fs : List Link} (hf : ∀ f ∈ fs, f.Says e) {ps : List Nat} (hp : Bound S e ps) (as : List Nat) : (rimOf S fs ps as).Says e := by
  refine run_ok hf ?_
  have soft_ : ∀ (l : List Nat) (R : Rim), R.Says e → (l.foldl (Rim.begin S false) R).Says e := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons p l ih => exact fun R h => ih _ (begin_ok h p fun _ b hb => hS _ b hb)
  have firm_ : ∀ (l : List Nat) (R : Rim), Bound S e l → R.Says e → (l.foldl (Rim.begin S true) R).Says e := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons p l ih => exact fun R hl h => ih _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (begin_ok h p fun c b hb => hl p (List.mem_cons_self ..) c b hb)
  exact soft_ _ _ (firm_ _ _ hp ⟨fun p z h => (by simp at h), fun p z h => (by simp at h)⟩)

theorem broken_ok {R : Rim} (h : R.Says e) (ps : List Nat) : R.broken ps = false := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp (by simpa using no : R.broken ps = true)
  split at hp
  · rename_i l u hl hu
    have h1 := h.lo p l hl
    have h2 := h.hi p u hu
    have := of_decide_eq_true hp
    omega
  · cases hp

theorem put_from {D : Ends} {a : Nat} (h : Leads D e a) {p : Nat} {z : Int} (k : readAt e a + z ≤ readAt e p) : Leads (D.insert p z) e a := by
  intro q y hq
  rw [ends_insert] at hq
  split at hq
  · rename_i e0; subst e0; cases hq; exact k
  · exact h q y hq

theorem grow_ok {D : Ends} {a : Nat} (h : Leads D e a) {p : Nat} {o : Option Int} (k : ∀ z, o = some z → readAt e a + z ≤ readAt e p) : Leads (grow D p o) e a := by
  unfold grow
  split
  · exact h
  · split
    · split
      · exact put_from h (k _ rfl)
      · exact h
    · exact put_from h (k _ rfl)

theorem slide_ok {D : Ends} {a : Nat} (h : Leads D e a) {r x : Nat} {c : Int} (k : readAt e r = readAt e x + c) : Leads (slide D r x c) e a := by
  unfold slide
  dsimp only
  have h1 : Leads (grow D r (D[x]?.map (· + c))) e a := grow_ok h fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
    have := h x y hy; omega
  generalize grow D r (D[x]?.map (· + c)) = D1 at h1 ⊢
  exact grow_ok h1 fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
    have := h1 r y hy; omega

theorem spread1_ok {R : Rim} (hR : R.Says e) {D : Ends} {a : Nat} (h : Leads D e a) {f : Link} (hf : f.Says e) : Leads (spread1 R a D f) e a := by
  cases f with
  | le u v k =>
    have hf : readAt e u + k ≤ readAt e v := hf
    refine grow_ok h fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
    have := h u y hy; omega
  | gap r x y c =>
    have hf : readAt e r = readAt e x - readAt e y + c := hf
    unfold spread1
    dsimp only
    have h1 : Leads (grow D x (plus D[r]? R.lo[y]? (-c))) e a := grow_ok h fun z hz => by
      obtain ⟨p, q, hp, hq, rfl⟩ := plus_eq hz
      have := h r p hp; have := hR.lo y q hq; omega
    generalize grow D x (plus D[r]? R.lo[y]? (-c)) = D1 at h1 ⊢
    have h2 : Leads (grow D1 r (minus D1[x]? R.hi[y]? c)) e a := grow_ok h1 fun z hz => by
      obtain ⟨p, q, hp, hq, rfl⟩ := minus_eq hz
      have := h1 x p hp; have := hR.hi y q hq; omega
    generalize grow D1 r (minus D1[x]? R.hi[y]? c) = D2 at h2 ⊢
    have h3 : Leads (grow D2 x (plus D2[y]? R.lo[r]? (-c))) e a := grow_ok h2 fun z hz => by
      obtain ⟨p, q, hp, hq, rfl⟩ := plus_eq hz
      have := h2 y p hp; have := hR.lo r q hq; omega
    generalize grow D2 x (plus D2[y]? R.lo[r]? (-c)) = D3 at h3 ⊢
    exact grow_ok h3 fun z hz => by
      obtain ⟨p, q, hp, hq, rfl⟩ := minus_eq hz
      have := h3 x p hp; have := hR.hi r q hq; omega
  | ne u v k =>
    have hf : readAt e u + k ≠ readAt e v := hf
    unfold spread1
    dsimp only
    split
    · rename_i e0; subst e0
      split
      · rename_i hd; have := h v k hd; exact put_from h (by omega)
      · exact h
    · split
      · rename_i e0; subst e0
        split
        · rename_i hd; have := h u _ hd; exact put_from h (by omega)
        · exact h
      · exact h
  | mul r x c => exact h
  | area r x y => exact h
  | turn r x c m =>
    have t := turn_is hR hf
    simp only [spread1]
    split
    · rename_i k; exact slide_ok h (t.1 k)
    · split
      · rename_i k; exact slide_ok h (t.2 k)
      · exact h

theorem reach_ok {R : Rim} (hR : R.Says e) {fs : List Link} (hf : ∀ f ∈ fs, f.Says e) {a : Nat} : ∀ {n : Nat} {D : Ends}, Leads D e a → Leads (reach R fs a n D) e a
  | 0, _, h => h
  | n + 1, D, h => by
    refine reach_ok hR hf (n := n) ?_
    have : ∀ (l : List Link) (D : Ends), (∀ f ∈ l, f.Says e) → Leads D e a → Leads (l.foldl (spread1 R a) D) e a := by
      intro l
      induction l with
      | nil => exact fun _ _ h => h
      | cons f l ih => exact fun D hl h => ih _ (fun g hg => hl g (List.mem_cons_of_mem _ hg)) (spread1_ok hR h (hl f (List.mem_cons_self ..)))
    exact this fs D hf h

structure Look.Says (L : Look) (e : Env) : Prop where
  rim : L.rim.Says e
  whole : L.broken = false
  from_ : ∀ q ∈ L.from_, Leads q.2 e q.1

theorem look_ok {S : Vid → Option Box} (hS : Sided S e) {fs : List Link} (hf : ∀ f ∈ fs, f.Says e) {ps : List Nat} (hp : Bound S e ps) (as : List Nat) :
    (look S fs ps as).Says e := by
  have all : ∀ q ∈ (as.map fun a => (a, reach (rimOf S fs ps as) fs a rounds ((∅ : Ends).insert a 0))), Leads q.2 e q.1 := fun q hq => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
    exact reach_ok (rim_ok hS hf hp as) hf (put_from (fun p k hp => by simp at hp) (by omega))
  refine ⟨rim_ok hS hf hp as, ?_, all⟩
  show (Rim.broken _ _ || _) = false
  rw [broken_ok (rim_ok hS hf hp as) _, Bool.false_or]
  refine Classical.byContradiction fun no => ?_
  have no := eq_true_of_ne_false no
  obtain ⟨q, m, h⟩ := List.any_eq_true.mp no
  split at h
  · rename_i d hd
    have := all q m _ d hd
    have := of_decide_eq_true h
    omega
  · cases h

theorem gives_ok {L : Look} (h : L.Says e) {a b : Nat} {k : Int} (g : L.gives a b k = true) : readAt e a + k ≤ readAt e b := by
  simp only [Look.gives, h.whole, Bool.false_or, Bool.or_eq_true] at g
  rcases g with g | g
  · split at g
    · rename_i u l hu hl
      have h1 := h.rim.hi a u hu
      have h2 := h.rim.lo b l hl
      have := of_decide_eq_true g
      omega
    · cases g
  · obtain ⟨q, hq, g'⟩ := List.any_eq_true.mp g
    clear g
    rw [Bool.and_eq_true, beq_iff_eq] at g'
    obtain ⟨rfl, g⟩ := g'
    split at g
    · rename_i d hd
      have := h.from_ q hq b d hd
      have := of_decide_eq_true g
      omega
    · cases g

theorem box_ok {L : Look} (h : L.Says e) {p : Nat} {b : Box} (g : L.box p = some b) : b.Holds (readAt e p) := by
  unfold Look.box at g
  split at g
  · rename_i l u hl hu
    cases g
    exact ⟨h.rim.lo p l hl, h.rim.hi p u hu⟩
  · cases g

end

end Ir.Late
