namespace Core.Node

inductive Bad where
  | trap
  | undefined
deriving DecidableEq, Repr

abbrev Run := Except Bad

def test (c : Prop) [Decidable c] : Run Unit := if c then .ok () else .error .trap

abbrev Arr (α : Type) := Nat → Option α

variable {α K V C : Type}

def Arr.set (a : Arr α) (i : Nat) (v : Option α) : Arr α := fun j => if j = i then v else a j

def out (a : Arr α) (i : Nat) : Run (α × Arr α) :=
  match a i with
  | some x => .ok (x, a.set i none)
  | none => .error .undefined

def into (room : Nat) (a : Arr α) (i : Nat) (x : α) : Run (Arr α) :=
  match a i with
  | some _ => .error .undefined
  | none => if i < room then .ok (a.set i (some x)) else .error .undefined

def shiftUp (room : Nat) (a : Arr α) (i : Nat) : Nat → Run (Arr α)
  | 0 => .ok a
  | k + 1 =>
    if k + 1 > i then do
      let (x, a) ← out a k
      let a ← into room a (k + 1) x
      shiftUp room a i k
    else .ok a

def shiftDown (room : Nat) (a : Arr α) (s d : Nat) : Nat → Run (Arr α)
  | 0 => .ok a
  | n + 1 => do
    let a ← shiftDown room a s d n
    let (x, a) ← out a (s + n)
    into room a (d + n) x

def moveOver (room : Nat) (a b : Arr α) (s d : Nat) : Nat → Run (Arr α × Arr α)
  | 0 => .ok (a, b)
  | n + 1 => do
    let (a, b) ← moveOver room a b s d n
    let (x, a) ← out a (s + n)
    let b ← into room b (d + n) x
    .ok (a, b)

theorem out_ok {a : Arr α} {i : Nat} {x : α} (h : a i = some x) : out a i = .ok (x, a.set i none) := by simp [out, h]

theorem into_ok {room : Nat} {a : Arr α} {i : Nat} (h : a i = none) (hi : i < room) (x : α) :
    into room a i x = .ok (a.set i (some x)) := by simp [into, h, hi]

theorem shiftUp_ok {room i : Nat} : ∀ (n : Nat) {a : Arr α}, i ≤ n → n < room → a n = none → (∀ j, i ≤ j → j < n → (a j).isSome) →
    shiftUp room a i n = .ok (fun j => if i < j ∧ j ≤ n then a (j - 1) else if j = i then none else a j)
  | 0, a, hi, _, h, _ => by
    simp only [shiftUp]; congr 1; funext j
    rw [ite_eq_right (by omega)]; split
    · rename_i e; rw [e, show i = 0 by omega, h]
    · rfl
  | n + 1, a, hi, hr, h, hf => by
    unfold shiftUp
    by_cases hc : n + 1 > i
    · rw [ite_eq_left hc]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hf n (by omega) (by omega))
      have h1 : (a.set n none) (n + 1) = none := by simp [Arr.set, h]
      have ih := shiftUp_ok (room := room) (i := i) n (a := (a.set n none).set (n + 1) (some x)) (by omega) (by omega)
        (by simp [Arr.set]) (fun j h2 h3 => by
          have := hf j h2 (by omega)
          simp only [Arr.set]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact this)
      simp only [out_ok hx, into_ok h1 hr, bind, Except.bind]
      rw [ih]
      congr 1; funext j
      simp only [Arr.set]
      by_cases e : j = n + 1
      · subst e; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]; exact hx.symm
      · by_cases e' : i < j ∧ j ≤ n
        · rw [ite_eq_left e', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right e', ite_eq_right (show ¬ (i < j ∧ j ≤ n + 1) by omega)]
          split
          · rfl
          · by_cases e'' : j = n
            · omega
            · rw [ite_eq_right e'']
    · rw [ite_eq_right hc]
      have : i = n + 1 := by omega
      congr 1; funext j
      rw [ite_eq_right (by omega)]; split
      · rename_i e; rw [e, this, h]
      · rfl

theorem shiftDown_ok {room s d : Nat} (hd : d < s) : ∀ (n : Nat) {a : Arr α}, d + n ≤ room → (∀ j, d ≤ j → j < s → j < d + n → a j = none) →
    (∀ j, s ≤ j → j < s + n → (a j).isSome) →
    shiftDown room a s d n = .ok (fun j => if d ≤ j ∧ j < d + n then a (s + (j - d)) else if s ≤ j ∧ j < s + n then none else a j)
  | 0, a, _, _, _ => by
    simp only [shiftDown]; congr 1; funext j
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | n + 1, a, hr, he, hf => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hf (s + n) (by omega) (by omega))
    unfold shiftDown
    rw [shiftDown_ok hd n (by omega) (fun j h1 h2 h3 => he j h1 h2 (by omega)) (fun j h1 h2 => hf j h1 (by omega))]
    simp only [bind, Except.bind]
    rw [out_ok (x := x) (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact hx)]
    simp only
    rw [into_ok (by
      simp only [Arr.set]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      split
      · rfl
      · exact he _ (by omega) (by omega) (by omega)) (by omega)]
    congr 1; funext j
    simp only [Arr.set]
    by_cases e : j = d + n
    · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), show s + (d + n - d) = s + n by omega, hx]
    · rw [ite_eq_right e]
      by_cases e' : j = s + n
      · subst e'; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right e']
        by_cases h1 : d ≤ j ∧ j < d + n
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (show ¬ (d ≤ j ∧ j < d + (n + 1)) by omega)]
          by_cases h2 : s ≤ j ∧ j < s + n
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]

theorem moveOver_ok {room s d : Nat} : ∀ (n : Nat) {a b : Arr α}, d + n ≤ room → (∀ j, d ≤ j → j < d + n → b j = none) →
    (∀ j, s ≤ j → j < s + n → (a j).isSome) →
    moveOver room a b s d n = .ok (fun j => if s ≤ j ∧ j < s + n then none else a j,
      fun j => if d ≤ j ∧ j < d + n then a (s + (j - d)) else b j)
  | 0, a, b, _, _, _ => by
    simp only [moveOver]; congr 1; congr 1 <;> funext j <;> rw [ite_eq_right (by omega)]
  | n + 1, a, b, hr, he, hf => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hf (s + n) (by omega) (by omega))
    unfold moveOver
    rw [moveOver_ok n (by omega) (fun j h1 h2 => he j h1 (by omega)) (fun j h1 h2 => hf j h1 (by omega))]
    simp only [bind, Except.bind]
    rw [out_ok (x := x) (by rw [ite_eq_right (by omega)]; exact hx)]
    simp only
    rw [into_ok (by rw [ite_eq_right (by omega)]; exact he _ (by omega) (by omega)) (by omega)]
    simp only
    congr 1; congr 1 <;> funext j <;> simp only [Arr.set]
    · by_cases e' : j = s + n
      · subst e'; rw [ite_eq_left rfl, ite_eq_left (by omega)]
      · rw [ite_eq_right e']
        by_cases h2 : s ≤ j ∧ j < s + n
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · by_cases e : j = d + n
      · subst e; rw [ite_eq_left rfl, ite_eq_left (by omega), show s + (d + n - d) = s + n by omega, hx]
      · rw [ite_eq_right e]
        by_cases h1 : d ≤ j ∧ j < d + n
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]

def slots (xs : List α) : Arr α := fun i => xs[i]?

def MAX : Nat := 11

structure Flat (K V C : Type) where
  len : Nat
  leaf : Bool
  own : Bool
  keys : Arr K
  vals : Arr V
  kids : Arr C

structure Flat.Is (n : Flat K V C) (es : List (K × V)) (cs : List C) : Prop where
  len : n.len = es.length
  most : es.length ≤ MAX
  keys : n.keys = slots (es.map (·.1))
  vals : n.vals = slots (es.map (·.2))
  kids : n.kids = slots cs
  tall : cs.length = if n.leaf then 0 else es.length + 1
  own : n.own = true ∨ es = [] ∧ n.leaf = true

theorem Flat.Is.own_of_entry {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (hi : 0 < es.length) : n.own = true :=
  h.own.resolve_right fun e => by rw [e.1] at hi; exact absurd hi (Nat.lt_irrefl 0)

theorem Flat.Is.own_of_inner {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (hl : n.leaf = false) : n.own = true :=
  h.own.resolve_right fun e => by rw [hl] at e; cases e.2

def touch (n : Flat K V C) : Run Unit := if n.own then .ok () else .error .undefined

def bare : Arr α := fun _ => none

theorem slots_nil : slots ([] : List α) = bare := by funext j; simp [slots, bare]

theorem slots_put {room : Nat} {xs : List α} {i : Nat} (hi : i ≤ xs.length) (hr : xs.length < room) (x : α) :
    ∃ a, shiftUp room (slots xs) i xs.length = .ok a ∧ into room a i x = .ok (slots (xs.insertIdx i x)) := by
  refine ⟨_, shiftUp_ok xs.length hi hr (List.getElem?_eq_none (Nat.le_refl _)) (fun j _ h => by simp [slots, h]), ?_⟩
  rw [into_ok (by simp) (by omega)]
  congr 1; funext j
  simp only [Arr.set, slots]
  grind

theorem slots_cut {room : Nat} {xs : List α} {i : Nat} (hi : i < xs.length) (hr : xs.length ≤ room) :
    ∃ a, out (slots xs) i = .ok (xs[i], a) ∧ shiftDown room a (i + 1) i (xs.length - i - 1) = .ok (slots (xs.eraseIdx i)) := by
  refine ⟨_, out_ok (by simp [slots, hi]), ?_⟩
  rw [shiftDown_ok (by omega) _ (by omega) (fun j h1 h2 _ => by simp [Arr.set, show j = i by omega])
    (fun j h1 h2 => by simp only [Arr.set, slots]; grind)]
  congr 1; funext j
  simp only [Arr.set, slots]
  grind

theorem slots_replace {room : Nat} {xs : List α} {i : Nat} (hi : i < xs.length) (hr : xs.length ≤ room) :
    ∃ a, out (slots xs) i = .ok (xs[i], a) ∧ ∀ y, into room a i y = .ok (slots (xs.set i y)) := by
  refine ⟨_, out_ok (by simp [slots, hi]), fun y => ?_⟩
  rw [into_ok (by simp [Arr.set]) (by omega)]
  congr 1; funext j
  simp only [Arr.set, slots]
  grind

theorem slots_last {xs : List α} {n : Nat} (hi : n + 1 = xs.length) :
    out (slots xs) n = .ok (xs[n], slots (xs.take n)) := by
  rw [out_ok (x := xs[n]) (by simp [slots, show n < xs.length by omega])]
  congr 2; funext j
  simp only [Arr.set, slots]
  grind

theorem slots_snoc {room : Nat} {xs : List α} (hr : xs.length < room) (x : α) :
    into room (slots xs) xs.length x = .ok (slots (xs ++ [x])) := by
  rw [into_ok (by simp [slots]) hr]
  congr 1; funext j
  simp only [Arr.set, slots]
  grind

theorem slots_over {room : Nat} {xs : List α} {s : Nat} (hs : s ≤ xs.length) (hr : xs.length ≤ room) :
    moveOver room (slots xs) bare s 0 (xs.length - s) = .ok (slots (xs.take s), slots (xs.drop s)) := by
  rw [moveOver_ok (b := bare) _ (by omega) (fun _ _ _ => rfl) (fun j _ h => by simp only [slots]; grind)]
  congr 2 <;> funext j <;> simp only [slots, bare] <;> grind

theorem slots_over_gap {room : Nat} {xs : List α} {s : Nat} (hs : s < xs.length) (hr : xs.length ≤ room) :
    ∃ a, out (slots xs) s = .ok (xs[s], a) ∧
      moveOver room a bare (s + 1) 0 (xs.length - s - 1) = .ok (slots (xs.take s), slots (xs.drop (s + 1))) := by
  refine ⟨_, out_ok (by simp [slots, hs]), ?_⟩
  rw [moveOver_ok (b := bare) _ (by omega) (fun _ _ _ => rfl) (fun j _ h => by simp only [slots, Arr.set]; grind)]
  congr 2 <;> funext j <;> simp only [slots, bare, Arr.set] <;> grind

theorem slots_append {room : Nat} {xs ys : List α} (hr : ys.length + xs.length ≤ room) :
    moveOver room (slots xs) (slots ys) 0 ys.length xs.length = .ok (bare, slots (ys ++ xs)) := by
  rw [moveOver_ok _ hr (fun j h _ => by simp only [slots]; grind) (fun j _ h => by simp only [slots]; grind)]
  congr 2 <;> funext j <;> simp only [slots, bare] <;> grind

theorem map_put {α β : Type} (f : α → β) (xs : List α) (i : Nat) (x : α) : (xs.insertIdx i x).map f = (xs.map f).insertIdx i (f x) := by
  apply List.ext_getElem?; intro j; grind

theorem map_cut {α β : Type} (f : α → β) (xs : List α) (i : Nat) : (xs.eraseIdx i).map f = (xs.map f).eraseIdx i := by
  apply List.ext_getElem?; intro j; grind

theorem bind_ok {α β : Type} {x : Run α} {a : α} (h : x = .ok a) (f : α → Run β) : (x >>= f) = f a := by subst h; rfl

macro "goes" "[" hs:term,* "]" : tactic => do
  let ts ← hs.getElems.mapM fun h => `(tactic| (rw [bind_ok $h]; try dsimp only))
  `(tactic| ($[$ts];*))

theorem test_yes {c : Prop} [Decidable c] (h : c) {β : Type} (f : Unit → Run β) : (test c >>= f) = f () := by simp [test, h, bind, Except.bind]

theorem test_no {c : Prop} [Decidable c] (h : ¬ c) {β : Type} (f : Unit → Run β) : (test c >>= f) = .error .trap := by
  simp [test, h, bind, Except.bind]

theorem touch_yes {n : Flat K V C} (h : n.own = true) {β : Type} (f : Unit → Run β) : (touch n >>= f) = f () := by
  simp [touch, h, bind, Except.bind]

def put (n : Flat K V C) (i : Nat) (k : K) (v : V) : Run (Flat K V C) := do
  test (n.leaf = true ∧ n.own = true ∧ i ≤ n.len ∧ n.len < MAX)
  touch n
  let keys ← shiftUp MAX n.keys i n.len
  let vals ← shiftUp MAX n.vals i n.len
  let keys ← into MAX keys i k
  let vals ← into MAX vals i v
  .ok { n with len := n.len + 1, keys, vals }

def cut (n : Flat K V C) (i : Nat) : Run ((K × V) × Flat K V C) := do
  test (n.leaf = true ∧ i < n.len)
  touch n
  let (k, keys) ← out n.keys i
  let (v, vals) ← out n.vals i
  let keys ← shiftDown MAX keys (i + 1) i (n.len - i - 1)
  let vals ← shiftDown MAX vals (i + 1) i (n.len - i - 1)
  .ok ((k, v), { n with len := n.len - 1, keys, vals })

def setVal (n : Flat K V C) (i : Nat) (v : V) : Run (V × Flat K V C) := do
  test (i < n.len)
  touch n
  let (old, vals) ← out n.vals i
  let vals ← into MAX vals i v
  .ok (old, { n with vals })

def pull (p : Flat K V C) (i : Nat) (m : Flat K V C) : Run ((K × V) × Flat K V C × Flat K V C) := do
  test (p.leaf = false ∧ i < p.len)
  test (0 < m.len)
  touch p
  touch m
  let (k, pk) ← out p.keys i
  let (v, pv) ← out p.vals i
  let (k', mk) ← out m.keys (m.len - 1)
  let pk ← into MAX pk i k'
  let (v', mv) ← out m.vals (m.len - 1)
  let pv ← into MAX pv i v'
  .ok ((k, v), { p with keys := pk, vals := pv }, { m with len := m.len - 1, keys := mk, vals := mv })

def fresh (leaf : Bool) : Flat K V C := ⟨0, leaf, true, bare, bare, bare⟩

def shared : Flat K V C := ⟨0, true, false, bare, bare, bare⟩

def kidsOver (leaf : Bool) (a b : Arr C) (s n : Nat) : Run (Arr C × Arr C) :=
  if leaf then .ok (a, b) else moveOver (MAX + 1) a b s 0 n

def lastKidUp (leaf : Bool) (a b : Arr C) (n m : Nat) : Run (Arr C × Arr C) :=
  if leaf then .ok (a, b) else do
    let b ← shiftUp (MAX + 1) b 0 (m + 1)
    let (c, a) ← out a n
    let b ← into (MAX + 1) b 0 c
    .ok (a, b)

def firstKidDown (leaf : Bool) (a b : Arr C) (n m : Nat) : Run (Arr C × Arr C) :=
  if leaf then .ok (a, b) else do
    let (c, b) ← out b 0
    let a ← into (MAX + 1) a (n + 1) c
    let b ← shiftDown (MAX + 1) b 1 0 m
    .ok (a, b)

def kidsJoin (leaf : Bool) (a b : Arr C) (n m : Nat) : Run (Arr C × Arr C) :=
  if leaf then .ok (b, a) else moveOver (MAX + 1) b a 0 (n + 1) (m + 1)

def splitKid (p l r : Flat K V C) (i cutAt : Nat) (rh : C) : Run (Flat K V C × Flat K V C × Flat K V C) := do
  test (p.leaf = false ∧ i ≤ p.len ∧ p.len < MAX)
  test (l.leaf = r.leaf ∧ cutAt < l.len ∧ r.own = true ∧ r.len = 0 ∧ (l.leaf = true ∨ (r.kids 0).isNone = true))
  touch p
  touch l
  touch r
  let pk ← shiftUp MAX p.keys i p.len
  let pv ← shiftUp MAX p.vals i p.len
  let pc ← shiftUp (MAX + 1) p.kids (i + 1) (p.len + 1)
  let (k, lk) ← out l.keys cutAt
  let pk ← into MAX pk i k
  let (v, lv) ← out l.vals cutAt
  let pv ← into MAX pv i v
  let (lk, rk) ← moveOver MAX lk r.keys (cutAt + 1) 0 (l.len - cutAt - 1)
  let (lv, rv) ← moveOver MAX lv r.vals (cutAt + 1) 0 (l.len - cutAt - 1)
  let (lc, rc) ← kidsOver l.leaf l.kids r.kids (cutAt + 1) (l.len - cutAt)
  let pc ← into (MAX + 1) pc (i + 1) rh
  .ok ({ p with len := p.len + 1, keys := pk, vals := pv, kids := pc }, { l with len := cutAt, keys := lk, vals := lv, kids := lc },
    { r with len := l.len - cutAt - 1, keys := rk, vals := rv, kids := rc })

def rollUp (p l r : Flat K V C) (i : Nat) : Run (Flat K V C × Flat K V C × Flat K V C) := do
  test (p.leaf = false ∧ i < p.len)
  test (l.leaf = r.leaf ∧ r.own = true ∧ 0 < l.len ∧ r.len < MAX)
  touch p
  touch l
  touch r
  let rk ← shiftUp MAX r.keys 0 r.len
  let rv ← shiftUp MAX r.vals 0 r.len
  let (k, pk) ← out p.keys i
  let rk ← into MAX rk 0 k
  let (v, pv) ← out p.vals i
  let rv ← into MAX rv 0 v
  let (k', lk) ← out l.keys (l.len - 1)
  let pk ← into MAX pk i k'
  let (v', lv) ← out l.vals (l.len - 1)
  let pv ← into MAX pv i v'
  let (lc, rc) ← lastKidUp l.leaf l.kids r.kids l.len r.len
  .ok ({ p with keys := pk, vals := pv }, { l with len := l.len - 1, keys := lk, vals := lv, kids := lc },
    { r with len := r.len + 1, keys := rk, vals := rv, kids := rc })

def rollDown (p l r : Flat K V C) (i : Nat) : Run (Flat K V C × Flat K V C × Flat K V C) := do
  test (p.leaf = false ∧ i < p.len)
  test (l.leaf = r.leaf ∧ l.own = true ∧ 0 < r.len ∧ l.len < MAX)
  touch p
  touch l
  touch r
  let (k, pk) ← out p.keys i
  let lk ← into MAX l.keys l.len k
  let (v, pv) ← out p.vals i
  let lv ← into MAX l.vals l.len v
  let (k', rk) ← out r.keys 0
  let pk ← into MAX pk i k'
  let (v', rv) ← out r.vals 0
  let pv ← into MAX pv i v'
  let rk ← shiftDown MAX rk 1 0 (r.len - 1)
  let rv ← shiftDown MAX rv 1 0 (r.len - 1)
  let (lc, rc) ← firstKidDown l.leaf l.kids r.kids l.len r.len
  .ok ({ p with keys := pk, vals := pv }, { l with len := l.len + 1, keys := lk, vals := lv, kids := lc },
    { r with len := r.len - 1, keys := rk, vals := rv, kids := rc })

def merge (p l r : Flat K V C) (i : Nat) : Run (C × Flat K V C × Flat K V C × Flat K V C) := do
  test (p.leaf = false ∧ i < p.len)
  test (l.leaf = r.leaf ∧ l.own = true ∧ r.own = true ∧ l.len + r.len < MAX)
  touch p
  touch l
  touch r
  let (k, pk) ← out p.keys i
  let lk ← into MAX l.keys l.len k
  let (v, pv) ← out p.vals i
  let lv ← into MAX l.vals l.len v
  let (rk, lk) ← moveOver MAX r.keys lk 0 (l.len + 1) r.len
  let (rv, lv) ← moveOver MAX r.vals lv 0 (l.len + 1) r.len
  let (rc, lc) ← kidsJoin l.leaf l.kids r.kids l.len r.len
  let (c, pc) ← out p.kids (i + 1)
  let pk ← shiftDown MAX pk (i + 1) i (p.len - i - 1)
  let pv ← shiftDown MAX pv (i + 1) i (p.len - i - 1)
  let pc ← shiftDown (MAX + 1) pc (i + 2) (i + 1) (p.len - i - 1)
  .ok (c, { p with len := p.len - 1, keys := pk, vals := pv, kids := pc },
    { l with len := l.len + r.len + 1, keys := lk, vals := lv, kids := lc }, { r with len := 0, keys := rk, vals := rv, kids := rc })

def raise (top : Flat K V C) (old : C) : Run (Flat K V C) := do
  test (top.leaf = false ∧ top.len = 0 ∧ (top.kids 0).isNone = true)
  touch top
  let kids ← into (MAX + 1) top.kids 0 old
  .ok { top with kids }

def sink (n : Flat K V C) : Run (Option (C × Flat K V C)) :=
  if n.len ≠ 0 ∨ n.leaf = true then .ok none else do
    touch n
    let (c, kids) ← out n.kids 0
    .ok (some (c, { n with kids }))

theorem put_ok {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (i : Nat) (k : K) (v : V) :
    if n.leaf = true ∧ n.own = true ∧ i ≤ es.length ∧ es.length < MAX then
      ∃ n', put n i k v = .ok n' ∧ n'.Is (es.insertIdx i (k, v)) cs ∧ n'.leaf = n.leaf
    else put n i k v = .error .trap := by
  unfold put
  split
  · rename_i hc
    rw [test_yes (by rw [h.len]; exact hc), touch_yes hc.2.1, h.keys, h.vals]
    obtain ⟨a, a1, a2⟩ := slots_put (room := MAX) (xs := es.map (·.1)) (i := i) (by simp; omega) (by simp; omega) k
    obtain ⟨b, b1, b2⟩ := slots_put (room := MAX) (xs := es.map (·.2)) (i := i) (by simp; omega) (by simp; omega) v
    simp only [List.length_map] at a1 b1
    rw [h.len, bind_ok a1, bind_ok b1, bind_ok a2, bind_ok b2]
    have hl : (es.insertIdx i (k, v)).length = es.length + 1 := by rw [List.length_insertIdx, ite_eq_left (by omega)]
    refine ⟨_, rfl, ⟨by simp only [hl], by omega, by simp only [map_put], by simp only [map_put], h.kids, ?_, .inl hc.2.1⟩, rfl⟩
    have := h.tall; simp only [hc.1, ite_true] at this ⊢; exact this
  · rename_i hc
    exact test_no (by rw [h.len]; exact hc) _

theorem setVal_ok {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (i : Nat) (v : V) :
    if hi : i < es.length then ∃ n', setVal n i v = .ok (es[i].2, n') ∧ n'.Is (es.set i (es[i].1, v)) cs ∧ n'.leaf = n.leaf
    else setVal n i v = .error .trap := by
  unfold setVal
  split
  · rename_i hi
    obtain ⟨a, a1, a2⟩ := slots_replace (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using hi) (by simpa using h.most)
    have hw := h.own_of_entry (by omega)
    rw [test_yes (by rw [h.len]; exact hi), touch_yes hw, h.vals]
    goes [a1, a2 v]
    refine ⟨_, congrArg Except.ok (Prod.ext (by simp) rfl), ⟨by simp [h.len], by simpa using h.most, ?_, by simp [List.map_set], h.kids, by simpa using h.tall, .inl hw⟩, rfl⟩
    rw [h.keys]; congr 1
    apply List.ext_getElem?; intro j; grind
  · rename_i hi
    exact test_no (by rw [h.len]; exact hi) _

theorem cut_ok {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (i : Nat) :
    if hi : n.leaf = true ∧ i < es.length then ∃ n', cut n i = .ok (es[i]'hi.2, n') ∧ n'.Is (es.eraseIdx i) cs ∧ n'.leaf = n.leaf
    else cut n i = .error .trap := by
  unfold cut
  split
  · rename_i hc
    obtain ⟨a, a1, a2⟩ := slots_cut (room := MAX) (xs := es.map (·.1)) (i := i) (by simpa using hc.2) (by simpa using h.most)
    obtain ⟨b, b1, b2⟩ := slots_cut (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using hc.2) (by simpa using h.most)
    simp only [List.length_map] at a2 b2
    have hw := h.own_of_entry (by omega)
    rw [test_yes (by rw [h.len]; exact hc), touch_yes hw, h.keys, h.vals, h.len]
    goes [a1, b1, a2, b2]
    have hl : (es.eraseIdx i).length = es.length - 1 := by rw [List.length_eraseIdx, ite_eq_left hc.2]
    refine ⟨_, congrArg Except.ok (Prod.ext (Prod.ext (by simp) (by simp)) rfl), ⟨by simp only [hl], by have := h.most; omega, by simp only [map_cut], by simp only [map_cut], h.kids, ?_, .inl hw⟩, rfl⟩
    have := h.tall; simp only [hc.1, ite_true] at this ⊢; exact this
  · rename_i hc
    exact test_no (by rw [h.len]; exact hc) _

theorem pull_ok {p m : Flat K V C} {es ms : List (K × V)} {cs ds : List C} (h : p.Is es cs) (g : m.Is ms ds) (hm : m.leaf = true)
    (i : Nat) :
    if hi : (p.leaf = false ∧ i < es.length) ∧ 0 < ms.length then
      ∃ p' m', pull p i m = .ok (es[i]'hi.1.2, p', m') ∧ p'.Is (es.set i (ms[ms.length - 1]'(by omega))) cs ∧
        m'.Is (ms.take (ms.length - 1)) ds ∧ p'.leaf = p.leaf ∧ m'.leaf = m.leaf
    else pull p i m = .error .trap := by
  unfold pull
  split
  · rename_i hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    obtain ⟨a, a1, a2⟩ := slots_replace (room := MAX) (xs := es.map (·.1)) (i := i) (by simpa using h2) (by simpa using h.most)
    obtain ⟨b, b1, b2⟩ := slots_replace (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using h2) (by simpa using h.most)
    have c1 := slots_last (xs := ms.map (·.1)) (n := ms.length - 1) (by simp; omega)
    have c2 := slots_last (xs := ms.map (·.2)) (n := ms.length - 1) (by simp; omega)
    rw [test_yes (by rw [h.len]; exact ⟨h1, h2⟩), test_yes (by rw [g.len]; exact h3), touch_yes (h.own_of_inner h1), touch_yes (g.own_of_entry h3), h.keys, h.vals, g.keys, g.vals, g.len]
    goes [a1, b1, c1, a2 _, c2, b2 _]
    have hl : (ms.take (ms.length - 1)).length = ms.length - 1 := by simp
    refine ⟨_, _, congrArg Except.ok (Prod.ext (Prod.ext (by simp) (by simp)) rfl), ⟨by simp [h.len], by simpa using h.most, by simp [List.map_set], by simp [List.map_set], h.kids,
      by simpa using h.tall, .inl (h.own_of_inner h1)⟩, ⟨by simp only [hl], by have := g.most; omega, by simp only [List.map_take], by simp only [List.map_take],
      g.kids, ?_, .inl (g.own_of_entry h3)⟩, rfl, rfl⟩
    have := g.tall; simp only [hm, ite_true] at this ⊢; exact this
  · rename_i hc
    by_cases h1 : p.leaf = false ∧ i < es.length
    · rw [test_yes (by rw [h.len]; exact h1)]; exact test_no (by rw [g.len]; exact fun h2 => hc ⟨h1, h2⟩) _
    · exact test_no (by rw [h.len]; exact h1) _

structure Flat.New (n : Flat K V C) : Prop where
  own : n.own = true
  len : n.len = 0
  keys : n.keys = bare
  vals : n.vals = bare
  kids : n.kids = bare

theorem tall_leaf {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (hl : n.leaf = true) : cs = [] := by
  have := h.tall; rw [hl] at this; exact List.eq_nil_of_length_eq_zero this

theorem tall_inner {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) (hl : n.leaf = false) :
    cs.length = es.length + 1 := by have := h.tall; rw [hl] at this; exact this

def Flat.Made (n : Flat K V C) : Prop := n.New ∨ ∃ es cs, n.Is es cs

theorem made_new {n : Flat K V C} (h : n.Made) (hw : n.own = true) (hn : n.len = 0) (hk : n.leaf = true ∨ (n.kids 0).isNone = true) : n.New := by
  rcases h with h | ⟨es, cs, h⟩
  · exact h
  · have he : es = [] := List.eq_nil_of_length_eq_zero (by rw [← h.len, hn])
    subst he
    have hc : cs = [] := by
      cases hl : n.leaf with
      | true => exact tall_leaf h hl
      | false =>
        have ht := tall_inner h hl
        rw [hl, h.kids] at hk
        match cs, ht with
        | [c], _ => simp [slots] at hk
    subst hc
    exact ⟨hw, hn, by rw [h.keys]; exact slots_nil, by rw [h.vals]; exact slots_nil, by rw [h.kids]; exact slots_nil⟩

theorem splitKid_ok {p l r : Flat K V C} {es ls : List (K × V)} {cs ks : List C} (h : p.Is es cs) (g : l.Is ls ks) (hr : r.Made)
    (i cutAt : Nat) (rh : C) :
    if hc : (p.leaf = false ∧ i ≤ es.length ∧ es.length < MAX) ∧ l.leaf = r.leaf ∧ cutAt < ls.length ∧ r.own = true ∧ r.len = 0 ∧
        (l.leaf = true ∨ (r.kids 0).isNone = true) then
      ∃ p' l' r', splitKid p l r i cutAt rh = .ok (p', l', r') ∧
        p'.Is (es.insertIdx i (ls[cutAt]'hc.2.2.1)) (cs.insertIdx (i + 1) rh) ∧
        l'.Is (ls.take cutAt) (ks.take (cutAt + 1)) ∧ r'.Is (ls.drop (cutAt + 1)) (ks.drop (cutAt + 1)) ∧
        p'.leaf = p.leaf ∧ l'.leaf = l.leaf ∧ r'.leaf = l.leaf
    else splitKid p l r i cutAt rh = .error .trap := by
  unfold splitKid
  split
  · rename_i hc
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := hc
    have hr := made_new hr h6 h7 (by rw [← h4]; exact h8)
    have hm := g.most
    have hcs := tall_inner h h1
    obtain ⟨a, a1, a2⟩ := slots_put (room := MAX) (xs := es.map (·.1)) (i := i) (by simpa using h2) (by simpa using h3) ls[cutAt].1
    obtain ⟨b, b1, b2⟩ := slots_put (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using h2) (by simpa using h3) ls[cutAt].2
    obtain ⟨c, c1, c2⟩ := slots_put (room := MAX + 1) (xs := cs) (i := i + 1) (by omega) (by omega) rh
    obtain ⟨d, d1, d2⟩ := slots_over_gap (room := MAX) (xs := ls.map (·.1)) (s := cutAt) (by simpa using h5) (by simpa using hm)
    obtain ⟨e, e1, e2⟩ := slots_over_gap (room := MAX) (xs := ls.map (·.2)) (s := cutAt) (by simpa using h5) (by simpa using hm)
    have hk : kidsOver l.leaf l.kids r.kids (cutAt + 1) (ls.length - cutAt) =
        .ok (slots (ks.take (cutAt + 1)), slots (ks.drop (cutAt + 1))) := by
      unfold kidsOver
      rw [g.kids, hr.kids]
      cases hl : l.leaf with
      | true => rw [tall_leaf g hl]; simp [slots_nil]
      | false =>
        have hks := tall_inner g hl
        have := slots_over (room := MAX + 1) (xs := ks) (s := cutAt + 1) (by omega) (by omega)
        rw [hks, show ls.length + 1 - (cutAt + 1) = ls.length - cutAt by omega] at this
        simpa using this
    simp only [List.length_map, List.getElem_map] at a1 b1 d1 d2 e1 e2
    rw [hcs] at c1
    rw [test_yes (by rw [h.len]; exact ⟨h1, h2, h3⟩), test_yes (by rw [g.len]; exact ⟨h4, h5, h6, h7, h8⟩), touch_yes (h.own_of_inner h1),
      touch_yes (g.own_of_entry (by omega)), touch_yes h6, h.keys, h.vals, h.kids,
      g.keys, g.vals, hr.keys, hr.vals, h.len, g.len]
    goes [a1, b1, c1, d1, a2, e1, b2, d2, e2, hk, c2]
    have hl1 : (es.insertIdx i ls[cutAt]).length = es.length + 1 := by rw [List.length_insertIdx, ite_eq_left h2]
    refine ⟨_, _, _, rfl, ⟨by simp only [hl1], by omega, by simp only [map_put], by simp only [map_put], rfl, ?_, .inl (h.own_of_inner h1)⟩,
      ⟨by simp; omega, by simp; omega, by simp only [List.map_take], by simp only [List.map_take], rfl, ?_, .inl (g.own_of_entry (by omega))⟩,
      ⟨by simp; omega, by simp; omega, by simp only [List.map_drop], by simp only [List.map_drop], rfl, ?_, .inl h6⟩, rfl, rfl, h4.symm⟩
    · simp only [h1, hl1]; rw [List.length_insertIdx, ite_eq_left (by omega), hcs]; simp
    · have := g.tall
      cases hl : l.leaf <;> simp only [hl] at this ⊢ <;> simp [this] <;> omega
    · have := g.tall
      simp only [← h4]
      cases hl : l.leaf <;> simp only [hl] at this ⊢ <;> simp [this] <;> omega
  · rename_i hc
    by_cases h1 : p.leaf = false ∧ i ≤ es.length ∧ es.length < MAX
    · rw [test_yes (by rw [h.len]; exact h1)]
      exact test_no (by rw [g.len]; exact fun h2 => hc ⟨h1, h2⟩) _
    · exact test_no (by rw [h.len]; exact h1) _

theorem rollUp_ok {p l r : Flat K V C} {es ls rs : List (K × V)} {cs ks js : List C} (h : p.Is es cs) (g : l.Is ls ks) (f : r.Is rs js)
    (i : Nat) :
    if hc : (p.leaf = false ∧ i < es.length) ∧ l.leaf = r.leaf ∧ r.own = true ∧ 0 < ls.length ∧ rs.length < MAX then
      ∃ p' l' r', rollUp p l r i = .ok (p', l', r') ∧ p'.Is (es.set i (ls[ls.length - 1]'(by omega))) cs ∧
        l'.Is (ls.take (ls.length - 1)) (ks.take ls.length) ∧ r'.Is (es[i]'hc.1.2 :: rs) (ks.drop ls.length ++ js) ∧
        p'.leaf = p.leaf ∧ l'.leaf = l.leaf ∧ r'.leaf = r.leaf
    else rollUp p l r i = .error .trap := by
  unfold rollUp
  split
  · rename_i hc
    obtain ⟨⟨h1, h2⟩, h3, h6, h4, h5⟩ := hc
    have hm := g.most
    obtain ⟨a, a1, a2⟩ := slots_put (room := MAX) (xs := rs.map (·.1)) (i := 0) (Nat.zero_le _) (by simpa using h5) es[i].1
    obtain ⟨b, b1, b2⟩ := slots_put (room := MAX) (xs := rs.map (·.2)) (i := 0) (Nat.zero_le _) (by simpa using h5) es[i].2
    obtain ⟨d, d1, d2⟩ := slots_replace (room := MAX) (xs := es.map (·.1)) (i := i) (by simpa using h2) (by simpa using h.most)
    obtain ⟨e, e1, e2⟩ := slots_replace (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using h2) (by simpa using h.most)
    have c1 := slots_last (xs := ls.map (·.1)) (n := ls.length - 1) (by simp; omega)
    have c2 := slots_last (xs := ls.map (·.2)) (n := ls.length - 1) (by simp; omega)
    have hk : lastKidUp l.leaf l.kids r.kids ls.length rs.length =
        .ok (slots (ks.take ls.length), slots (ks.drop ls.length ++ js)) := by
      unfold lastKidUp
      rw [g.kids, f.kids]
      cases hl : l.leaf with
      | true => rw [tall_leaf g hl, tall_leaf f (by rw [← h3, hl])]; simp
      | false =>
        have hks := tall_inner g hl
        have hjs := tall_inner f (by rw [← h3, hl])
        obtain ⟨u, u1, u2⟩ := slots_put (room := MAX + 1) (xs := js) (i := 0) (Nat.zero_le _) (by omega) (ks[ls.length]'(by omega))
        rw [hjs] at u1
        have u3 := slots_last (xs := ks) (n := ls.length) (by omega)
        simp only [Bool.false_eq_true, ite_false]
        goes [u1, u3, u2]
        have : ks.drop ls.length = [ks[ls.length]'(by omega)] := by
          rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
        rw [this]; rfl
    simp only [List.length_map, List.getElem_map] at a1 b1 d1 e1 c1 c2
    rw [test_yes (by rw [h.len]; exact ⟨h1, h2⟩), test_yes (by rw [g.len, f.len]; exact ⟨h3, h6, h4, h5⟩), touch_yes (h.own_of_inner h1),
      touch_yes (g.own_of_entry h4), touch_yes h6, h.keys, h.vals, g.keys, g.vals, f.keys, f.vals, g.len, f.len]
    goes [a1, b1, d1, a2, e1, b2, c1, d2 _, c2, e2 _, hk]
    refine ⟨_, _, _, rfl, ⟨by simp [h.len], by simpa using h.most, by simp [List.map_set], by simp [List.map_set], h.kids,
      by simpa using h.tall, .inl (h.own_of_inner h1)⟩, ⟨by simp, by simp; omega, by simp only [List.map_take], by simp only [List.map_take],
      rfl, ?_, .inl (g.own_of_entry h4)⟩, ⟨by simp, by simp; omega, by simp, by simp, rfl, ?_, .inl h6⟩, rfl, rfl, rfl⟩
    · have := g.tall
      cases hl : l.leaf <;> simp only [hl] at this ⊢ <;> simp [this]; omega
    · have hg := g.tall
      have hf := f.tall
      simp only [h3] at hg
      rcases Bool.eq_false_or_eq_true r.leaf with hl | hl <;> simp only [hl] at hg hf <;> simp [hl, hg, hf]; omega
  · rename_i hc
    by_cases h1 : p.leaf = false ∧ i < es.length
    · rw [test_yes (by rw [h.len]; exact h1)]
      exact test_no (by rw [g.len, f.len]; exact fun h2 => hc ⟨h1, h2⟩) _
    · exact test_no (by rw [h.len]; exact h1) _

theorem rollDown_ok {p l r : Flat K V C} {es ls rs : List (K × V)} {cs ks js : List C} (h : p.Is es cs) (g : l.Is ls ks) (f : r.Is rs js)
    (i : Nat) :
    if hc : (p.leaf = false ∧ i < es.length) ∧ l.leaf = r.leaf ∧ l.own = true ∧ 0 < rs.length ∧ ls.length < MAX then
      ∃ p' l' r', rollDown p l r i = .ok (p', l', r') ∧ p'.Is (es.set i (rs[0]'hc.2.2.2.1)) cs ∧
        l'.Is (ls ++ [es[i]'hc.1.2]) (ks ++ js.take 1) ∧ r'.Is (rs.drop 1) (js.drop 1) ∧
        p'.leaf = p.leaf ∧ l'.leaf = l.leaf ∧ r'.leaf = r.leaf
    else rollDown p l r i = .error .trap := by
  unfold rollDown
  split
  · rename_i hc
    obtain ⟨⟨h1, h2⟩, h3, h6, h4, h5⟩ := hc
    have hm := f.most
    have a1 := slots_snoc (room := MAX) (xs := ls.map (·.1)) (by simpa using h5) es[i].1
    have b1 := slots_snoc (room := MAX) (xs := ls.map (·.2)) (by simpa using h5) es[i].2
    obtain ⟨d, d1, d2⟩ := slots_replace (room := MAX) (xs := es.map (·.1)) (i := i) (by simpa using h2) (by simpa using h.most)
    obtain ⟨e, e1, e2⟩ := slots_replace (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using h2) (by simpa using h.most)
    obtain ⟨u, u1, u2⟩ := slots_cut (room := MAX) (xs := rs.map (·.1)) (i := 0) (by simpa using h4) (by simpa using hm)
    obtain ⟨v, v1, v2⟩ := slots_cut (room := MAX) (xs := rs.map (·.2)) (i := 0) (by simpa using h4) (by simpa using hm)
    have hk : firstKidDown l.leaf l.kids r.kids ls.length rs.length =
        .ok (slots (ks ++ js.take 1), slots (js.drop 1)) := by
      unfold firstKidDown
      rw [g.kids, f.kids]
      cases hl : l.leaf with
      | true => rw [tall_leaf g hl, tall_leaf f (by rw [← h3, hl])]; simp
      | false =>
        have hks := tall_inner g hl
        have hjs := tall_inner f (by rw [← h3, hl])
        obtain ⟨w, w1, w2⟩ := slots_cut (room := MAX + 1) (xs := js) (i := 0) (by omega) (by omega)
        have w3 := slots_snoc (room := MAX + 1) (xs := ks) (by omega) (js[0]'(by omega))
        rw [hks] at w3
        rw [hjs] at w2
        have w2 : shiftDown (MAX + 1) w 1 0 rs.length = _ := w2
        simp only [Bool.false_eq_true, ite_false]
        goes [w1, w3, w2]
        have : js.take 1 = [js[0]'(by omega)] := by
          cases js with
          | nil => simp at hjs
          | cons => simp
        rw [this, List.eraseIdx_zero, List.drop_one]
    simp only [List.length_map, List.getElem_map] at a1 b1 d1 e1 u1 u2 v1 v2
    rw [test_yes (by rw [h.len]; exact ⟨h1, h2⟩), test_yes (by rw [g.len, f.len]; exact ⟨h3, h6, h4, h5⟩), touch_yes (h.own_of_inner h1),
      touch_yes h6, touch_yes (f.own_of_entry h4), h.keys, h.vals, g.keys, g.vals, f.keys, f.vals, g.len, f.len]
    have u2 : shiftDown MAX u 1 0 (rs.length - 1) = _ := u2
    have v2 : shiftDown MAX v 1 0 (rs.length - 1) = _ := v2
    goes [d1, a1, e1, b1, u1, d2 _, v1, e2 _, u2, v2, hk]
    refine ⟨_, _, _, rfl, ⟨by simp [h.len], by simpa using h.most, by simp [List.map_set], by simp [List.map_set], h.kids,
      by simpa using h.tall, .inl (h.own_of_inner h1)⟩, ⟨by simp, by simp; omega, by simp, by simp, rfl, ?_, .inl h6⟩,
      ⟨by simp, by simp; omega, by simp, by simp, rfl, ?_, .inl (f.own_of_entry h4)⟩, rfl, rfl, rfl⟩
    · have hg := g.tall
      have hf := f.tall
      simp only [← h3] at hf
      rcases Bool.eq_false_or_eq_true l.leaf with hl | hl <;> simp only [hl] at hg hf <;> simp [hl, hg, hf]
    · have := f.tall
      cases hl : r.leaf <;> simp only [hl] at this ⊢ <;> simp [this]; omega
  · rename_i hc
    by_cases h1 : p.leaf = false ∧ i < es.length
    · rw [test_yes (by rw [h.len]; exact h1)]
      exact test_no (by rw [g.len, f.len]; exact fun h2 => hc ⟨h1, h2⟩) _
    · exact test_no (by rw [h.len]; exact h1) _

theorem merge_ok {p l r : Flat K V C} {es ls rs : List (K × V)} {cs ks js : List C} (h : p.Is es cs) (g : l.Is ls ks) (f : r.Is rs js)
    (i : Nat) :
    if hc : (p.leaf = false ∧ i < es.length) ∧ l.leaf = r.leaf ∧ l.own = true ∧ r.own = true ∧ ls.length + rs.length < MAX then
      ∃ c p' l' r', merge p l r i = .ok (c, p', l', r') ∧ cs[i + 1]? = some c ∧ p'.Is (es.eraseIdx i) (cs.eraseIdx (i + 1)) ∧
        l'.Is (ls ++ es[i]'hc.1.2 :: rs) (ks ++ js) ∧ r'.New ∧ p'.leaf = p.leaf ∧ l'.leaf = l.leaf
    else merge p l r i = .error .trap := by
  unfold merge
  split
  · rename_i hc
    obtain ⟨⟨h1, h2⟩, h3, h6, h7, h5⟩ := hc
    have hcs := tall_inner h h1
    have a1 := slots_snoc (room := MAX) (xs := ls.map (·.1)) (by simp; omega) es[i].1
    have b1 := slots_snoc (room := MAX) (xs := ls.map (·.2)) (by simp; omega) es[i].2
    have a2 := slots_append (room := MAX) (xs := rs.map (·.1)) (ys := ls.map (·.1) ++ [es[i].1]) (by simp; omega)
    have b2 := slots_append (room := MAX) (xs := rs.map (·.2)) (ys := ls.map (·.2) ++ [es[i].2]) (by simp; omega)
    obtain ⟨u, u1, u2⟩ := slots_cut (room := MAX) (xs := es.map (·.1)) (i := i) (by simpa using h2) (by simpa using h.most)
    obtain ⟨v, v1, v2⟩ := slots_cut (room := MAX) (xs := es.map (·.2)) (i := i) (by simpa using h2) (by simpa using h.most)
    obtain ⟨w, w1, w2⟩ := slots_cut (room := MAX + 1) (xs := cs) (i := i + 1) (by omega) (by have := h.most; omega)
    have hk : kidsJoin l.leaf l.kids r.kids ls.length rs.length = .ok (bare, slots (ks ++ js)) := by
      unfold kidsJoin
      rw [g.kids, f.kids]
      cases hl : l.leaf with
      | true => rw [tall_leaf g hl, tall_leaf f (by rw [← h3, hl])]; simp [slots_nil]
      | false =>
        have hks := tall_inner g hl
        have hjs := tall_inner f (by rw [← h3, hl])
        have := slots_append (room := MAX + 1) (xs := js) (ys := ks) (by omega)
        rw [hks, hjs] at this
        simpa using this
    simp only [List.length_map, List.getElem_map, List.length_append, List.length_singleton] at a1 b1 a2 b2 u1 u2 v1 v2
    rw [hcs, show es.length + 1 - (i + 1) - 1 = es.length - i - 1 by omega] at w2
    rw [test_yes (by rw [h.len]; exact ⟨h1, h2⟩), test_yes (by rw [g.len, f.len]; exact ⟨h3, h6, h7, h5⟩), touch_yes (h.own_of_inner h1),
      touch_yes h6, touch_yes h7, h.keys, h.vals, h.kids, g.keys, g.vals, f.keys, f.vals, g.len, f.len, h.len]
    goes [u1, a1, v1, b1, a2, b2, hk, w1, u2, v2, w2]
    have hl1 : (es.eraseIdx i).length = es.length - 1 := by rw [List.length_eraseIdx, ite_eq_left h2]
    refine ⟨_, _, _, _, rfl, List.getElem?_eq_getElem (by omega), ⟨by simp only [hl1], by have := h.most; omega, by simp only [map_cut],
      by simp only [map_cut], rfl, ?_, .inl (h.own_of_inner h1)⟩, ⟨by simp; omega, by simp; omega, by simp, by simp, rfl, ?_, .inl h6⟩,
      ⟨h7, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · simp only [h1, hl1]; rw [List.length_eraseIdx, ite_eq_left (by omega), hcs]; simp; omega
    · have hg := g.tall
      have hf := f.tall
      simp only [← h3] at hf
      rcases Bool.eq_false_or_eq_true l.leaf with hl | hl <;> simp only [hl] at hg hf <;> simp [hl, hg, hf]; omega
  · rename_i hc
    by_cases h1 : p.leaf = false ∧ i < es.length
    · rw [test_yes (by rw [h.len]; exact h1)]
      exact test_no (by rw [g.len, f.len]; exact fun h2 => hc ⟨h1, h2⟩) _
    · exact test_no (by rw [h.len]; exact h1) _

theorem raise_ok {top : Flat K V C} (h : top.Made) (old : C) :
    if top.leaf = false ∧ top.len = 0 ∧ (top.kids 0).isNone = true then ∃ n, raise top old = .ok n ∧ n.Is [] [old] ∧ n.leaf = false
    else raise top old = .error .trap := by
  unfold raise
  split
  · rename_i hc
    obtain ⟨hl, hn, hk⟩ := hc
    have hw : top.own = true := h.elim (·.own) fun ⟨_, _, h⟩ => h.own_of_inner hl
    have h := made_new h hw hn (.inr hk)
    have a : into (MAX + 1) top.kids 0 old = .ok (slots [old]) := by
      rw [h.kids, ← slots_nil]; exact slots_snoc (room := MAX + 1) (xs := []) (by simp) old
    rw [test_yes ⟨hl, hn, hk⟩, touch_yes hw]
    goes [a]
    exact ⟨_, rfl, ⟨h.len, Nat.zero_le _, by rw [h.keys, List.map_nil, slots_nil], by rw [h.vals, List.map_nil, slots_nil], rfl,
      by simp [hl], .inl hw⟩, hl⟩
  · rename_i hc
    exact test_no hc _

theorem sink_ok {n : Flat K V C} {es : List (K × V)} {cs : List C} (h : n.Is es cs) :
    if es = [] ∧ n.leaf = false then ∃ c n', cs = [c] ∧ sink n = .ok (some (c, n')) ∧ n'.New else sink n = .ok none := by
  unfold sink
  split
  · rename_i hc
    obtain ⟨rfl, hl⟩ := hc
    have hcs := tall_inner h hl
    match cs, hcs with
    | [c], _ =>
      have := slots_last (xs := [c]) (n := 0) rfl
      have h0 := h.len
      have hw := h.own_of_inner hl
      rw [ite_eq_right (by simp [h0, hl]), touch_yes hw, h.kids]
      goes [this]
      exact ⟨c, _, rfl, rfl, ⟨hw, h0, by rw [h.keys]; exact slots_nil, by rw [h.vals]; exact slots_nil, slots_nil⟩⟩
  · rename_i hc
    refine ite_eq_left ?_
    rw [h.len]
    by_cases he : es = []
    · exact .inr (by cases hl : n.leaf with | true => rfl | false => exact absurd ⟨he, hl⟩ hc)
    · exact .inl (fun e => he (List.eq_nil_of_length_eq_zero e))

end Core.Node
