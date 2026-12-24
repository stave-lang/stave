import Core.Node

namespace Core.Insert

open Core.Node (MAX)

variable {E : Type}

inductive Tree (E : Type) where
  | mk (at_ : Nat) (es : List E) (cs : List (Tree E))

def Tree.es : Tree E → List E | .mk _ es _ => es

def Tree.cs : Tree E → List (Tree E) | .mk _ _ cs => cs

def nodeAt : Tree E → List Nat → Option (Tree E)
  | t, [] => some t
  | .mk _ _ cs, i :: p => cs[i]?.bind (nodeAt · p)

def modAt (f : Tree E → Tree E) : Tree E → List Nat → Tree E
  | t, [] => f t
  | .mk a es cs, i :: p => .mk a es (cs.modify i (modAt f · p))

abbrev Carry (E : Type) := E × Option (Tree E)

def addKid (cs : List (Tree E)) (i : Nat) : Option (Tree E) → List (Tree E)
  | none => cs
  | some r => cs.insertIdx i r

def grow (i : Nat) (c : Carry E) : Tree E → Tree E
  | .mk a es cs => .mk a (es.insertIdx i c.1) (addKid cs (i + 1) c.2)

def splitNode (i : Nat) (c : Carry E) (id : Nat) : Tree E → Tree E × Carry E
  | .mk a es cs =>
    if i < 5 then
      (.mk a ((es.take 4).insertIdx i c.1) (addKid (cs.take 5) (i + 1) c.2), (es.getD 4 c.1, some (.mk id (es.drop 5) (cs.drop 5))))
    else if i = 5 then
      (.mk a (es.take 5) (cs.take 6), (c.1, some (.mk id (es.drop 5) (c.2.toList ++ cs.drop 6))))
    else
      (.mk a (es.take 5) (cs.take 6),
        (es.getD 5 c.1, some (.mk id ((es.drop 6).insertIdx (i - 6) c.1) (addKid (cs.drop 6) (i - 6 + 1) c.2))))

def climb (t : Tree E) (path : List Nat) : Nat → Carry E → List Nat → Tree E × Option (Carry E) × List Nat
  | 0, c, ids => (t, some c, ids)
  | d + 1, c, ids =>
    match nodeAt t (path.take d) with
    | none => (t, none, ids)
    | some n =>
      if n.es.length < MAX then (modAt (fun _ => grow (path.getD d 0) c n) t (path.take d), none, ids)
      else match ids with
        | [] => (t, none, [])
        | id :: ids =>
          let (l, c) := splitNode (path.getD d 0) c id n
          climb (modAt (fun _ => l) t (path.take d)) path d c ids

def bottomUp (t : Tree E) (path : List Nat) (e : E) (new : List Nat) : Tree E :=
  match climb t path path.length (e, none) new with
  | (t, none, _) => t
  | (t, some c, ids) => .mk (ids.headD 0) [c.1] (t :: c.2.toList)

def splitKid (i cutAt id : Nat) : Tree E → Tree E
  | .mk a es cs =>
    match cs[i]? with
    | some (.mk b es' cs') => match es'[cutAt]? with
      | some m => .mk a (es.insertIdx i m) ((cs.set i (.mk b (es'.take cutAt) (cs'.take (cutAt + 1)))).insertIdx (i + 1)
          (.mk id (es'.drop (cutAt + 1)) (cs'.drop (cutAt + 1))))
      | none => .mk a es cs
    | none => .mk a es cs

def rollUp (i : Nat) : Tree E → Tree E
  | .mk a es cs =>
    match cs[i]?, cs[i + 1]?, es[i]? with
    | some (.mk b₁ e₁ c₁), some (.mk b₂ e₂ c₂), some x => match e₁[e₁.length - 1]? with
      | some m => .mk a (es.set i m) ((cs.set i (.mk b₁ (e₁.take (e₁.length - 1)) (c₁.take e₁.length))).set (i + 1)
          (.mk b₂ (x :: e₂) (c₁.drop e₁.length ++ c₂)))
      | none => .mk a es cs
    | _, _, _ => .mk a es cs

structure Walk (E : Type) where
  root : Tree E
  path : List Nat
  turn : Nat → Bool
  j : Nat

def descend : List Nat → Walk E → Walk E
  | [], w => w
  | id :: ids, w =>
    let i := w.path.getD w.j 0
    let c := w.path.getD (w.j + 1) 0
    let root := modAt (splitKid i (if c < 5 then 4 else 5) id) w.root (w.path.take w.j)
    let turn := if c = 5 then fun k => k == w.j || w.turn k else w.turn
    let path := if c > 5 then (w.path.set w.j (i + 1)).set (w.j + 1) (c - 6) else w.path
    descend ids ⟨root, path, turn, w.j + 1⟩

def putLeaf (i : Nat) (e : E) : Tree E → Tree E
  | .mk a es cs => .mk a (es.insertIdx i e) cs

def unwind (path : List Nat) (turn : Nat → Bool) (t : Tree E) : Nat → Tree E
  | 0 => t
  | j + 1 => unwind path turn (if turn j then modAt (rollUp (path.getD j 0)) t (path.take j) else t) j

def finish (e : E) (w : Walk E) : Tree E :=
  unwind w.path w.turn (modAt (putLeaf (w.path.getD w.j 0) e) w.root (w.path.take w.j)) w.j

def topDown (t : Tree E) (path : List Nat) (full : Nat) (e : E) (new : List Nat) : Tree E :=
  let low := new.take 1
  let chain := (new.drop 1).reverse
  if full = path.length then finish e (descend (chain.drop 1 ++ low) ⟨.mk (chain.headD 0) [] [t], 0 :: path, fun _ => false, 0⟩)
  else finish e (descend (chain ++ low) ⟨t, path, fun _ => false, path.length - full - 1⟩)

def AllFull : Tree E → List Nat → Prop
  | _, [] => False
  | .mk _ es cs, [c] => es.length = MAX ∧ cs = [] ∧ c ≤ MAX
  | .mk _ es cs, c :: p => es.length = MAX ∧ cs.length = MAX + 1 ∧ ∃ k, cs[c]? = some k ∧ AllFull k p

def Ready (t : Tree E) : List Nat → Nat → List Nat → Prop
  | [], i, [] => t.es.length < MAX ∧ t.cs = [] ∧ i ≤ t.es.length
  | [], i, c :: p => t.es.length < MAX ∧ t.cs.length = t.es.length + 1 ∧ ∃ k, t.cs[i]? = some k ∧ AllFull k (c :: p)
  | a :: q, i, p => t.cs.length = t.es.length + 1 ∧ ∃ k, t.cs[a]? = some k ∧ Ready k q i p

def up : Tree E → List Nat → E → List Nat → Tree E × Carry E
  | t, [c], e, id :: _ => splitNode c (e, none) id t
  | .mk a es cs, c :: c' :: p, e, id :: ids => match cs[c]? with
    | none => (.mk a es cs, (e, none))
    | some k => splitNode c (up k (c' :: p) e ids).2 id (.mk a es (cs.set c (up k (c' :: p) e ids).1))
  | t, _, e, _ => (t, (e, none))

theorem set_same {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l.set i x = l := by
  apply List.ext_getElem?; intro j; grind

theorem modify_set {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) (f : α → α) : l.modify i f = l.set i (f x) := by
  apply List.ext_getElem?; intro j; grind

theorem set_get {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) (y : α) : (l.set i y)[i]? = some y := by grind

theorem climb_succ (t : Tree E) (path : List Nat) (d : Nat) (c : Carry E) (ids : List Nat) :
    climb t path (d + 1) c ids = match nodeAt t (path.take d) with
      | none => (t, none, ids)
      | some n =>
        if n.es.length < MAX then (modAt (fun _ => grow (path.getD d 0) c n) t (path.take d), none, ids)
        else match ids with
          | [] => (t, none, [])
          | id :: ids => climb (modAt (fun _ => (splitNode (path.getD d 0) c id n).1) t (path.take d)) path d
              (splitNode (path.getD d 0) c id n).2 ids := rfl

theorem climb_below {a : Nat} {es : List E} {i : Nat} {p : List Nat} : ∀ (d : Nat) {cs : List (Tree E)} {k : Tree E} (c : Carry E) (ids : List Nat),
    cs[i]? = some k → climb (.mk a es cs) (i :: p) (d + 1) c ids =
      match climb k p d c ids with
      | (k', none, ids') => (.mk a es (cs.set i k'), none, ids')
      | (k', some c', ids') => climb (.mk a es (cs.set i k')) (i :: p) 1 c' ids'
  | 0, cs, k, c, ids, h => by simp only [show climb k p 0 c ids = (k, some c, ids) from rfl, set_same h]
  | d + 1, cs, k, c, ids, h => by
    rw [climb_succ _ _ (d + 1), climb_succ k _ d]
    simp only [List.take_succ_cons, nodeAt, h, Option.bind_some, List.getD_cons_succ, modAt, modify_set h]
    cases nodeAt k (p.take d) with
    | none => simp only [set_same h]
    | some n =>
      simp only
      split
      · rfl
      · cases ids with
        | nil => simp only [set_same h]
        | cons id ids =>
          simp only
          rw [climb_below d _ ids (set_get h _)]
          simp only [List.set_set]

theorem climb_full : ∀ (p : List Nat) {t : Tree E} {ids rest : List Nat} (e : E), AllFull t p → ids.length = p.length →
    climb t p p.length (e, none) (ids.reverse ++ rest) = ((up t p e ids).1, some (up t p e ids).2, rest)
  | [], _, _, _, _, h, _ => by simp [AllFull] at h
  | [c], .mk a es cs, [id], rest, e, h, _ => by
    obtain ⟨h1, _, _⟩ := h
    show climb _ _ (0 + 1) _ _ = _
    rw [climb_succ]
    simp only [List.take_zero, nodeAt, Tree.es, h1, Nat.lt_irrefl, ite_false, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, modAt, List.getD_cons_zero, climb, up]
  | c :: c' :: p, .mk a es cs, id :: ids, rest, e, h, hl => by
    obtain ⟨h1, _, k, h3, h4⟩ := h
    have hl : ids.length = (c' :: p).length := by simpa using hl
    show climb _ _ ((c' :: p).length + 1) _ _ = _
    rw [climb_below _ _ _ h3, List.reverse_cons, List.append_assoc, climb_full (c' :: p) e h4 hl]
    simp only [List.singleton_append]
    rw [climb_succ]
    simp only [List.take_zero, nodeAt, Tree.es, h1, Nat.lt_irrefl, ite_false, modAt, List.getD_cons_zero, climb, up, h3]

def graft (i : Nat) (l : Tree E) (c : Carry E) : Tree E → Tree E
  | .mk a es cs => grow i c (.mk a es (cs.set i l))

def seat (i : Nat) (p : List Nat) (e : E) (ids : List Nat) (n : Tree E) : Tree E :=
  match p, n.cs[i]? with
  | [], _ => grow i (e, none) n
  | _ :: _, none => n
  | c :: p, some k => graft i (up k (c :: p) e ids).1 (up k (c :: p) e ids).2 n

theorem climb_room : ∀ (q : List Nat) {t : Tree E} {i : Nat} {p : List Nat} {ids rest : List Nat} (e : E), Ready t q i p → ids.length = p.length →
    climb t (q ++ i :: p) (q ++ i :: p).length (e, none) (ids.reverse ++ rest) =
      (modAt (seat i p e ids) t q, none, rest)
  | [], .mk a es cs, i, [], [], rest, e, h, _ => by
    obtain ⟨h1, _, _⟩ := h
    have h1 : es.length < MAX := h1
    show climb _ _ (0 + 1) _ _ = _
    rw [climb_succ]
    simp only [List.nil_append, List.take_zero, nodeAt, Tree.es, h1, ite_true, modAt, List.getD_cons_zero, seat, List.reverse_nil]
  | [], .mk a es cs, i, c :: p, ids, rest, e, h, hl => by
    obtain ⟨h1, _, k, h3, h4⟩ := h
    have h3 : cs[i]? = some k := h3
    have h1 : es.length < MAX := h1
    show climb _ _ ((c :: p).length + 1) _ _ = _
    rw [List.nil_append, climb_below _ _ _ h3, climb_full (c :: p) e h4 hl]
    simp only
    rw [climb_succ]
    simp only [List.take_zero, nodeAt, Tree.es, h1, ite_true, modAt, List.getD_cons_zero, seat, Tree.cs, h3, graft]
  | a :: q, .mk b es cs, i, p, ids, rest, e, h, hl => by
    obtain ⟨_, k, h1, h2⟩ := h
    have h1 : cs[a]? = some k := h1
    show climb _ _ ((q ++ i :: p).length + 1) _ _ = _
    rw [List.cons_append, climb_below _ _ _ h1, climb_room q e h2 hl]
    simp only [modAt, modify_set h1]

theorem bottomUp_room {t : Tree E} {q : List Nat} {i : Nat} {p : List Nat} {ids : List Nat} (e : E) (h : Ready t q i p)
    (hl : ids.length = p.length) : bottomUp t (q ++ i :: p) e ids.reverse =
      modAt (seat i p e ids) t q := by
  have := climb_room q (rest := []) e h hl
  unfold bottomUp
  rw [List.append_nil] at this
  rw [this]

theorem bottomUp_top {t : Tree E} {p : List Nat} {ids : List Nat} {id : Nat} (e : E) (h : AllFull t p) (hl : ids.length = p.length) :
    bottomUp t p e (ids.reverse ++ [id]) = .mk id [(up t p e ids).2.1] ((up t p e ids).1 :: (up t p e ids).2.2.toList) := by
  unfold bottomUp
  rw [climb_full p e h hl]
  rfl

def lift (b : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => b
  | k + 1 => f k

theorem descend_below {a : Nat} {es : List E} {i : Nat} : ∀ (ids : List Nat) {cs : List (Tree E)} {k : Tree E} {path : List Nat} {turn : Nat → Bool}
    {b : Bool} {j : Nat}, cs[i]? = some k →
    ∃ w, w = descend ids ⟨k, path, turn, j⟩ ∧
      descend ids ⟨.mk a es cs, i :: path, lift b turn, j + 1⟩ = ⟨.mk a es (cs.set i w.root), i :: w.path, lift b w.turn, w.j + 1⟩
  | [], cs, k, path, turn, b, j, h => ⟨_, rfl, by simp only [descend, set_same h]⟩
  | id :: ids, cs, k, path, turn, b, j, h => by
    refine ⟨_, rfl, ?_⟩
    simp only [descend, List.getD_cons_succ, List.take_succ_cons, modAt, modify_set h]
    have ht : (if path.getD (j + 1) 0 = 5 then fun x => x == j + 1 || lift b turn x else lift b turn) =
        lift b (if path.getD (j + 1) 0 = 5 then fun x => x == j || turn x else turn) := by
      funext x; cases x <;> split <;> simp [lift]
    have hp : (if path.getD (j + 1) 0 > 5 then ((i :: path).set (j + 1) (path.getD j 0 + 1)).set (j + 1 + 1) (path.getD (j + 1) 0 - 6) else i :: path) =
        i :: (if path.getD (j + 1) 0 > 5 then (path.set j (path.getD j 0 + 1)).set (j + 1) (path.getD (j + 1) 0 - 6) else path) := by
      split <;> simp
    rw [ht, hp]
    obtain ⟨w, rfl, h2⟩ := descend_below ids (a := a) (es := es) (path := if path.getD (j + 1) 0 > 5 then (path.set j (path.getD j 0 + 1)).set (j + 1) (path.getD (j + 1) 0 - 6) else path)
      (turn := if path.getD (j + 1) 0 = 5 then fun x => x == j || turn x else turn) (b := b) (j := j + 1)
      (set_get h (modAt (splitKid (path.getD j 0) (if path.getD (j + 1) 0 < 5 then 4 else 5) id) k (path.take j)))
    rw [h2]
    simp only [List.set_set]

theorem unwind_below {a : Nat} {es : List E} {i : Nat} {path : List Nat} {turn : Nat → Bool} {b : Bool} : ∀ (j : Nat) {cs : List (Tree E)} {k : Tree E},
    cs[i]? = some k → unwind (i :: path) (lift b turn) (.mk a es cs) (j + 1) =
      (if b then rollUp i (.mk a es (cs.set i (unwind path turn k j))) else .mk a es (cs.set i (unwind path turn k j)))
  | 0, cs, k, h => by simp only [unwind, lift, modAt, List.take_zero, List.getD_cons_zero, set_same h]
  | j + 1, cs, k, h => by
    rw [unwind]
    simp only [lift, List.getD_cons_succ, List.take_succ_cons, modAt, modify_set h]
    have : (if turn j = true then Tree.mk a es (cs.set i (modAt (rollUp (path.getD j 0)) k (path.take j))) else Tree.mk a es cs) =
        Tree.mk a es (cs.set i (if turn j = true then modAt (rollUp (path.getD j 0)) k (path.take j) else k)) := by
      split
      · rfl
      · rw [set_same h]
    rw [this, unwind_below j (set_get h _), List.set_set]
    simp only [unwind]

theorem finish_below {a : Nat} {es : List E} {i : Nat} {cs : List (Tree E)} {k : Tree E} (h : cs[i]? = some k) (ids path : List Nat)
    (turn : Nat → Bool) (b : Bool) (j : Nat) (e : E) :
    finish e (descend ids ⟨.mk a es cs, i :: path, lift b turn, j + 1⟩) =
      (if b then rollUp i (.mk a es (cs.set i (finish e (descend ids ⟨k, path, turn, j⟩))))
        else .mk a es (cs.set i (finish e (descend ids ⟨k, path, turn, j⟩)))) := by
  obtain ⟨w, hw, h2⟩ := descend_below ids (a := a) (es := es) (path := path) (turn := turn) (b := b) (j := j) h
  rw [h2, ← hw]
  unfold finish
  simp only [List.getD_cons_succ, List.take_succ_cons, modAt]
  rw [modify_set (set_get h w.root), List.set_set, unwind_below _ (set_get h _), List.set_set]

theorem set_insert {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x y z : α) :
    ((l.set i x).insertIdx (i + 1) y).set i z = (l.set i z).insertIdx (i + 1) y := by
  apply List.ext_getElem?; intro j; grind

theorem set_insert_next {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x y z : α) :
    ((l.set i x).insertIdx (i + 1) y).set (i + 1) z = (l.set i x).insertIdx (i + 1) z := by
  apply List.ext_getElem?; intro j; grind

theorem get_insert {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x y : α) :
    ((l.set i x).insertIdx (i + 1) y)[i]? = some x := by grind

theorem get_insert_next {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x y : α) :
    ((l.set i x).insertIdx (i + 1) y)[i + 1]? = some y := by grind

theorem insert_set {α : Type} {l : List α} {i : Nat} (h : i ≤ l.length) (x y : α) : (l.insertIdx i x).set i y = l.insertIdx i y := by
  apply List.ext_getElem?; intro j; grind

theorem take_set_low {α : Type} {l : List α} {c n : Nat} (x : α) : (l.take n).set c x = (l.set c x).take n := by
  apply List.ext_getElem?; intro j; grind

theorem drop_set_low {α : Type} {l : List α} {c n : Nat} (h : c < n) (x : α) : (l.set c x).drop n = l.drop n := by
  apply List.ext_getElem?; intro j; grind

theorem take_set_high {α : Type} {l : List α} {c n : Nat} (h : n ≤ c) (x : α) : (l.set c x).take n = l.take n := by
  apply List.ext_getElem?; intro j; grind

theorem drop_set_high {α : Type} {l : List α} {c n : Nat} (h : n ≤ c) (x : α) : (l.drop n).set (c - n) x = (l.set c x).drop n := by
  apply List.ext_getElem?; intro j; grind

theorem split_kid {a b : Nat} {es es' : List E} {cs cs' : List (Tree E)} {i cutAt : Nat} (h : cs[i]? = some (.mk b es' cs'))
    (hc : cutAt < es'.length) (id : Nat) : splitKid i cutAt id (.mk a es cs) = .mk a (es.insertIdx i es'[cutAt])
      ((cs.set i (.mk b (es'.take cutAt) (cs'.take (cutAt + 1)))).insertIdx (i + 1)
        (.mk id (es'.drop (cutAt + 1)) (cs'.drop (cutAt + 1)))) := by
  simp only [splitKid, h, List.getElem?_eq_getElem hc]

theorem insert_end {α : Type} {l : List α} {n : Nat} (h : n ≤ l.length) (x : α) : (l.take n).insertIdx n x = l.take n ++ [x] := by
  apply List.ext_getElem?; intro j; grind

theorem set_set_insert {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x y z u v : α) :
    ((((l.set i x).insertIdx (i + 1) y).set i z).set i u).set (i + 1) v = (l.set i u).insertIdx (i + 1) v := by
  apply List.ext_getElem?; intro j; grind

theorem roll_up {a b₁ b₂ : Nat} {es e₁ e₂ : List E} {cs c₁ c₂ : List (Tree E)} {i : Nat} {x m : E} (h₁ : cs[i]? = some (.mk b₁ (e₁ ++ [m]) c₁))
    (h₂ : cs[i + 1]? = some (.mk b₂ e₂ c₂)) (h₃ : es[i]? = some x) : rollUp i (.mk a es cs) =
      .mk a (es.set i m) ((cs.set i (.mk b₁ e₁ (c₁.take (e₁.length + 1)))).set (i + 1) (.mk b₂ (x :: e₂) (c₁.drop (e₁.length + 1) ++ c₂))) := by
  simp [rollUp, h₁, h₂, h₃]

structure Below (k : Tree E) (c : Nat) (p : List Nat) (e : E) (id : Nat) (ids : List Nat) (X : Tree E) (M : Carry E) : Prop where
  up : ∀ b es' cs', k = .mk b es' cs' → up k (c :: p) e (id :: ids) = splitNode c M id (.mk b es' (cs'.set c X))
  half : ∀ b es' cs' a₁ es₁ cs₁ c₁, k = .mk b es' cs' → c₁ ≤ es₁.length → (cs' = [] → cs₁ = []) → cs₁[c₁]? = cs'[c]? →
    finish e (descend ids ⟨.mk a₁ es₁ cs₁, c₁ :: p, fun _ => false, 0⟩) = grow c₁ M (.mk a₁ es₁ (cs₁.set c₁ X))
  kid : k.cs = [] → M.2 = none

theorem turn_lift : (fun k => k == 0 || false : Nat → Bool) = lift true (fun _ => false) ∧ ((fun _ => false) : Nat → Bool) = lift false (fun _ => false) := by
  constructor <;> funext k <;> cases k <;> simp [lift]

theorem step_same {a b : Nat} {es es' : List E} {cs cs' : List (Tree E)} {i c id : Nat} {p ids : List Nat} {e : E} {X : Tree E} {M : Carry E}
    (h : cs[i]? = some (.mk b es' cs')) (hi : i ≤ es.length) (hl : es'.length = MAX) (hk : cs' = [] ∨ cs'.length = MAX + 1) (hc : c ≤ MAX)
    (hb : Below (.mk b es' cs') c p e id ids X M) :
    finish e (descend (id :: ids) ⟨.mk a es cs, i :: c :: p, fun _ => false, 0⟩) =
      graft i (splitNode c M id (.mk b es' (cs'.set c X))).1 (splitNode c M id (.mk b es' (cs'.set c X))).2 (.mk a es cs) := by
  have hil : i < cs.length := (List.getElem?_eq_some_iff.mp h).1
  have hM : MAX = 11 := rfl
  rw [hM] at hl hk hc
  rw [descend]
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.take_zero, modAt, Nat.zero_add, List.set_cons_zero, List.set_cons_succ]
  by_cases h1 : c < 5
  · rw [ite_eq_left h1, ite_eq_right (show ¬ c = 5 by omega), ite_eq_right (show ¬ c > 5 by omega), split_kid h (by omega),
      turn_lift.2, finish_below (get_insert hil _ _)]
    simp only [Bool.false_eq_true, ite_false]
    rw [hb.half b es' cs' _ _ _ _ rfl (by simp; omega) (fun e => by simp [e]) (by rw [List.getElem?_take_of_lt (by omega)]), set_insert hil]
    simp only [splitNode, ite_eq_left h1, graft, grow, addKid, take_set_low, drop_set_low h1]
    simp [List.getD, show 4 < es'.length by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : c = 5
    · subst h2
      rw [ite_eq_left rfl, ite_eq_right (by omega), split_kid h (by omega), turn_lift.1, finish_below (get_insert hil _ _)]
      simp only [ite_true]
      rw [hb.half b es' cs' _ _ _ _ rfl (by simp; omega) (fun e => by simp [e]) (by rw [List.getElem?_take_of_lt (by omega)])]
      have hin : 5 ≤ es'.length := by omega
      have h5 : (es'.take 5).length = 5 := by simp; omega
      have hl1 := get_insert hil (.mk b (es'.take 5) (cs'.take 6) : Tree E) (.mk id (es'.drop 6) (cs'.drop 6))
      have hl2 := get_insert_next hil (.mk b (es'.take 5) (cs'.take 6) : Tree E) (.mk id (es'.drop 6) (cs'.drop 6))
      simp only [grow, insert_end hin]
      rw [roll_up (set_get hl1 _) (by rw [List.getElem?_set_ne (by omega)]; exact hl2) (by rw [List.getElem?_insertIdx_self, ite_eq_left hi]),
        insert_set hi, set_set_insert hil, h5]
      have hkids : (addKid ((cs'.take 6).set 5 X) 6 M.2).take 6 = (cs'.set 5 X).take 6 ∧
          (addKid ((cs'.take 6).set 5 X) 6 M.2).drop 6 ++ cs'.drop 6 = M.2.toList ++ (cs'.set 5 X).drop 6 := by
        rcases hk with hk | hk
        · subst hk; rw [hb.kid rfl]; simp [addKid]
        · have h6 : ((cs'.set 5 X).take 6).length = 6 := by simp; omega
          rw [take_set_low, drop_set_low (show 5 < 6 by omega)]
          cases M.2 with
          | none => simp [addKid, List.take_take]
          | some r =>
            have : ((cs'.set 5 X).take 6).insertIdx 6 r = (cs'.set 5 X).take 6 ++ [r] := insert_end (by simp; omega) r
            simp only [addKid, this]
            rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega), List.drop_append_of_le_length (by omega),
              List.drop_eq_nil_of_le (by omega)]
            simp
      rw [hkids.1, hkids.2]
      have he : es'[5] :: es'.drop 6 = es'.drop 5 := (List.drop_eq_getElem_cons (by omega)).symm
      rw [he]
      simp [splitNode, graft, grow, addKid]
    · rw [ite_eq_right h2, ite_eq_left (show c > 5 by omega), split_kid h (by omega), turn_lift.2, finish_below (get_insert_next hil _ _)]
      simp only [Bool.false_eq_true, ite_false]
      rw [hb.half b es' cs' _ _ _ _ rfl (by simp; omega) (fun e => by simp [e]) (by rw [List.getElem?_drop]; congr 1; omega), set_insert_next hil]
      simp only [splitNode, ite_eq_right h1, ite_eq_right h2, graft, grow, addKid, drop_set_high (show 6 ≤ c by omega), take_set_high (show 6 ≤ c by omega)]
      simp [List.getD, show 5 < es'.length by omega]

theorem graft_down {e : E} : ∀ (p : List Nat) {a : Nat} {es : List E} {cs : List (Tree E)} {i : Nat} {k : Tree E} {ids : List Nat},
    cs[i]? = some k → i ≤ es.length → AllFull k p → ids.length = p.length →
    finish e (descend ids ⟨.mk a es cs, i :: p, fun _ => false, 0⟩) = graft i (up k p e ids).1 (up k p e ids).2 (.mk a es cs)
  | [], _, _, _, _, _, _, _, _, h, _ => by simp [AllFull] at h
  | [c], a, es, cs, i, .mk b es' cs', [id], h, hi, hf, _ => by
    obtain ⟨h1, h2, h3⟩ := hf
    subst h2
    have hb : Below (.mk b es' []) c [] e id [] (.mk b es' []) (e, none) := by
      refine ⟨fun b' es₂ cs₂ e₂ => ?_, fun b' es₂ cs₂ a₁ es₁ cs₁ c₁ e₂ _ e₃ _ => ?_, fun _ => rfl⟩
      · cases e₂; rfl
      · cases e₂; rw [e₃ rfl]; rfl
    rw [step_same h hi h1 (.inl rfl) h3 hb, hb.up _ _ _ rfl]
  | c :: c' :: p, a, es, cs, i, .mk b es' cs', id :: ids, h, hi, hf, hl => by
    obtain ⟨h1, h2, k, h3, h4⟩ := hf
    have hl : ids.length = (c' :: p).length := by simpa using hl
    have hc : c ≤ MAX := by have := (List.getElem?_eq_some_iff.mp h3).1; omega
    have hb : Below (.mk b es' cs') c (c' :: p) e id ids (up k (c' :: p) e ids).1 (up k (c' :: p) e ids).2 := by
      refine ⟨fun b' es₂ cs₂ e₂ => ?_, fun b' es₂ cs₂ a₁ es₁ cs₁ c₁ e₂ g1 _ g2 => ?_, fun g => ?_⟩
      · cases e₂; simp only [up, h3]
      · cases e₂; rw [graft_down (c' :: p) (g2.trans h3) g1 h4 hl]; rfl
      · have g : cs' = [] := g
        rw [g] at h2; cases h2
    rw [step_same h hi h1 (.inr h2) hc hb, hb.up _ _ _ rfl]

theorem graft_deep {e : E} {i : Nat} {ids : List Nat} : ∀ {p : List Nat} (_ : ids.length = p.length) (q : List Nat) {t : Tree E}, Ready t q i p →
    finish e (descend ids ⟨t, q ++ i :: p, fun _ => false, q.length⟩) = modAt (seat i p e ids) t q
  | [], hl, [], .mk a es cs, h => by
    rw [List.eq_nil_of_length_eq_zero hl]; rfl
  | c :: p, hl, [], .mk a es cs, h => by
    obtain ⟨_, h2, k, h3, h4⟩ := h
    have h2 : cs.length = es.length + 1 := h2
    have h3 : cs[i]? = some k := h3
    have := (List.getElem?_eq_some_iff.mp h3).1
    show finish e (descend ids ⟨.mk a es cs, i :: c :: p, fun _ => false, 0⟩) = _
    rw [graft_down (c :: p) h3 (by omega) h4 hl]
    simp only [modAt, seat, Tree.cs, h3]
  | p, hl, b :: q, .mk a es cs, h => by
    obtain ⟨_, k, h1, h2⟩ := h
    have h1 : cs[b]? = some k := h1
    show finish e (descend ids ⟨.mk a es cs, b :: (q ++ i :: p), fun _ => false, q.length + 1⟩) = _
    rw [turn_lift.2, finish_below h1, graft_deep hl q h2]
    simp only [Bool.false_eq_true, ite_false, modAt, modify_set h1]

def Path (t : Tree E) (path : List Nat) (full : Nat) : Prop :=
  (full = path.length ∧ AllFull t path) ∨ ∃ q i p, path = q ++ i :: p ∧ full = p.length ∧ Ready t q i p

theorem spares_order (n : Nat) (l : List Nat) : ((n :: l).drop 1).reverse ++ (n :: l).take 1 = (n :: l).reverse := by simp

theorem topDown_is_bottomUp {t : Tree E} {path : List Nat} {full : Nat} (h : Path t path full) (e : E) {new : List Nat}
    (hn : new.length = if full = path.length then full + 1 else full) : topDown t path full e new = bottomUp t path e new := by
  rcases h with ⟨h1, h2⟩ | ⟨q, i, p, rfl, h2, h3⟩
  · rw [ite_eq_left h1] at hn
    obtain ⟨ids, id, rfl⟩ : ∃ ids id, new = List.reverse ids ++ [id] :=
      ⟨new.dropLast.reverse, new.getLast (fun e => by simp [e] at hn), by rw [List.reverse_reverse]; exact (List.dropLast_concat_getLast _).symm⟩
    have hl : ids.length = path.length := by simp at hn; omega
    obtain ⟨n, ns, hc⟩ : ∃ n ns, ids.reverse = n :: ns := by
      cases hr : ids.reverse with
      | nil =>
        have : ids = [] := by simpa using hr
        subst this
        cases path with
        | nil => simp [AllFull] at h2
        | cons => simp at hl
      | cons n ns => exact ⟨n, ns, rfl⟩
    rw [bottomUp_top e h2 hl]
    unfold topDown
    rw [ite_eq_left h1]
    have hids : ids = ns.reverse ++ [n] := by rw [← List.reverse_reverse (as := ids), hc]; simp
    have e1 : ((ids.reverse ++ [id]).drop 1).reverse.headD 0 = id := by rw [hc]; simp
    have e2 : ((ids.reverse ++ [id]).drop 1).reverse.drop 1 ++ (ids.reverse ++ [id]).take 1 = ids := by rw [hc, hids]; simp
    rw [e1, e2, graft_down path (a := id) (es := []) (cs := [t]) (i := 0) (k := t) rfl (Nat.le_refl _) h2 hl]
    cases hu : (up t path e ids).2 with
    | mk m r => cases r <;> simp [graft, grow, addKid]
  · have hne : full ≠ (q ++ i :: p).length := by simp; omega
    rw [ite_eq_right hne] at hn
    have hl : new.reverse.length = p.length := by simp; omega
    have := bottomUp_room e h3 hl
    rw [List.reverse_reverse] at this
    rw [this]
    unfold topDown
    rw [ite_eq_right hne]
    have e1 : (new.drop 1).reverse ++ new.take 1 = new.reverse := by
      cases new with
      | nil => rfl
      | cons n l => exact spares_order n l
    have e2 : (q ++ i :: p).length - full - 1 = q.length := by simp; omega
    rw [e1, e2, graft_deep hl q h3]

end Core.Insert
