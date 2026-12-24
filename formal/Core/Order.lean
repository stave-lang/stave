import Core.Insert

namespace Core.Insert

open Core.Node (MAX)

variable {E : Type}

def weave : List E → List (List E) → List E
  | [], cs => cs.flatten
  | e :: es, [] => e :: weave es []
  | e :: es, c :: cs => c ++ e :: weave es cs

mutual
def flat : Tree E → List E
  | .mk _ es cs => weave es (flats cs)
def flats : List (Tree E) → List (List E)
  | [] => []
  | t :: ts => flat t :: flats ts
end

theorem flats_map : ∀ (cs : List (Tree E)), flats cs = cs.map flat
  | [] => by simp [flats]
  | c :: cs => by simp [flats, flats_map cs]

theorem flat_mk (a : Nat) (es : List E) (cs : List (Tree E)) : flat (.mk a es cs) = weave es (cs.map flat) := by
  rw [flat, flats_map]

theorem weave_leaf : ∀ (es : List E), weave es [] = es
  | [] => rfl
  | e :: es => by simp [weave, weave_leaf es]

theorem weave_cut (m : E) (es₂ : List E) (cs₂ : List (List E)) : ∀ (es₁ : List E) (cs₁ : List (List E)), cs₁.length = es₁.length + 1 →
    weave (es₁ ++ m :: es₂) (cs₁ ++ cs₂) = weave es₁ cs₁ ++ m :: weave es₂ cs₂
  | [], [c], _ => by simp [weave]
  | e :: es, c :: cs, h => by
    simp only [List.cons_append, weave, weave_cut m es₂ cs₂ es cs (by simpa using h), List.append_assoc]

theorem weave_before (es₂ : List E) (cs₂ : List (List E)) : ∀ (es₁ : List E) (cs₁ : List (List E)), cs₁.length = es₁.length →
    weave (es₁ ++ es₂) (cs₁ ++ cs₂) = weave es₁ cs₁ ++ weave es₂ cs₂
  | [], [], _ => by simp [weave]
  | e :: es, c :: cs, h => by
    simp only [List.cons_append, weave, weave_before es₂ cs₂ es cs (by simpa using h), List.append_assoc]

theorem at_split {α : Type} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : ∃ a b, l = a ++ x :: b ∧ a.length = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨l.take i, l.drop (i + 1), by rw [← List.drop_eq_getElem_cons hi, List.take_append_drop], by simp; omega⟩

theorem insert_at {α : Type} {a b : List α} {i : Nat} {x : α} (h : a.length = i) : (a ++ b).insertIdx i x = a ++ x :: b := by
  subst h; induction a with
  | nil => simp
  | cons y a ih => simpa using ih

theorem set_at {α : Type} {a b : List α} {i : Nat} {x y : α} (h : a.length = i) : (a ++ x :: b).set i y = a ++ y :: b := by
  subst h; simp

theorem erase_at {α : Type} {a b : List α} {i : Nat} {x : α} (h : a.length = i) : (a ++ x :: b).eraseIdx i = a ++ b := by
  subst h; induction a with
  | nil => simp
  | cons y a ih => simpa using ih

theorem weave_open {es : List E} {cs : List (List E)} {i : Nat} {l r : List E} {m : E} (h : cs[i]? = some (l ++ m :: r)) (hc : cs.length = es.length + 1) :
    weave (es.insertIdx i m) ((cs.set i l).insertIdx (i + 1) r) = weave es cs := by
  obtain ⟨a, b, rfl, ha⟩ := at_split h
  have hi : i ≤ es.length := by simp at hc; omega
  have he : es = es.take i ++ es.drop i := (List.take_append_drop i es).symm
  have ht : (es.take i).length = i := by simp; omega
  rw [set_at ha, show a ++ l :: b = (a ++ [l]) ++ b by simp, insert_at (by simp [ha])]
  generalize es.take i = p at *
  generalize es.drop i = q at *
  subst he
  rw [insert_at ht, show (a ++ [l]) ++ r :: b = a ++ l :: r :: b by simp, weave_before _ _ _ _ (by omega), weave_before _ _ _ _ (by omega)]
  congr 1
  cases q <;> simp [weave]

theorem flat_split {t : Tree E} {i cutAt id : Nat} (hc : t.cs.length = t.es.length + 1)
    (hk : ∀ k, t.cs[i]? = some k → k.cs = [] ∨ k.cs.length = k.es.length + 1) : flat (splitKid i cutAt id t) = flat t := by
  cases t with
  | mk a es cs =>
    simp only [splitKid]
    split
    · rename_i b es' cs' h
      split
      · rename_i m hm
        obtain ⟨p, q, rfl, hp⟩ := at_split hm
        rw [flat_mk, flat_mk]
        have := weave_open (es := es) (cs := cs.map flat) (i := i) (m := m) (l := flat (.mk b p (cs'.take (cutAt + 1))))
          (r := flat (.mk id q (cs'.drop (cutAt + 1)))) (by
            rw [List.getElem?_map, h, Option.map_some, flat_mk, flat_mk, flat_mk]
            congr 1
            rcases hk _ h with h1 | h1
            · have h1 : cs' = [] := h1
              subst h1; simp [weave_leaf]
            · have h1 : cs'.length = (p ++ m :: q).length + 1 := h1
              simp at h1
              rw [← weave_cut _ _ _ _ _ (by simp; omega), ← List.map_append, List.take_append_drop]) (by rw [List.length_map]; exact hc)
        rw [← this]
        have h1 : (p ++ m :: q).take cutAt = p := by rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have h2 : (p ++ m :: q).drop (cutAt + 1) = q := by
          rw [show cutAt + 1 = p.length + 1 by omega, List.drop_length_add_append]; rfl
        rw [h1, h2, Core.Node.map_put, List.map_set]
      · rfl
    · rfl

theorem weave_pair {es : List E} {cs : List (List E)} {i : Nat} {l r : List E} {m : E} (h₁ : cs[i]? = some l) (h₂ : cs[i + 1]? = some r)
    (h₃ : es[i]? = some m) (hc : cs.length = es.length + 1) :
    ∃ p q, p.length = i ∧ ∃ a b, a.length = i ∧ es = p ++ m :: q ∧ cs = a ++ l :: r :: b ∧
      ∀ l' m' r', l' ++ m' :: r' = l ++ m :: r → weave (p ++ m' :: q) (a ++ l' :: r' :: b) = weave es cs := by
  obtain ⟨p, q, rfl, hp⟩ := at_split h₃
  obtain ⟨a, c, rfl, ha⟩ := at_split h₁
  have : c[0]? = some r := by
    rw [List.getElem?_append_right (by omega), show i + 1 - a.length = 1 by omega] at h₂
    simpa using h₂
  cases c with
  | nil => simp at this
  | cons x b =>
    simp at this; subst this
    refine ⟨p, q, hp, a, b, ha, rfl, rfl, fun l' m' r' e => ?_⟩
    rw [weave_before _ _ _ _ (by omega), weave_before _ _ _ _ (by omega)]
    congr 1
    have h : ∀ (l r : List E) (m : E), weave (m :: q) (l :: r :: b) = (l ++ m :: r) ++ weave q ([] :: b) := by
      intro l r m; cases q <;> simp [weave]
    rw [h, h, e]

theorem flat_roll {t : Tree E} {i : Nat} (hc : t.cs.length = t.es.length + 1)
    (hk : ∀ l r, t.cs[i]? = some l → t.cs[i + 1]? = some r → l.cs = [] ∧ r.cs = [] ∨ l.cs.length = l.es.length + 1) :
    flat (rollUp i t) = flat t := by
  cases t with
  | mk a es cs =>
    simp only [rollUp]
    split
    · rename_i b₁ e₁ c₁ b₂ e₂ c₂ x h₁ h₂ h₃
      split
      · rename_i m hm
        have hl : e₁.length = (e₁.length - 1) + 1 := by have := (List.getElem?_eq_some_iff.mp hm).1; omega
        obtain ⟨p, q, hp, hpl⟩ := at_split hm
        have hq : q = [] := by
          have := congrArg List.length hp; simp at this; exact List.eq_nil_of_length_eq_zero (by omega)
        subst hq
        subst hp
        have e1 : (p ++ [m]).take ((p ++ [m]).length - 1) = p := by simp
        rw [e1, flat_mk, flat_mk]
        obtain ⟨u, v, hu, s, w, hs, he, hcs, key⟩ := weave_pair (es := es) (cs := cs.map flat) (i := i) (m := x)
          (l := flat (.mk b₁ (p ++ [m]) c₁)) (r := flat (.mk b₂ e₂ c₂)) (by simp [h₁]) (by simp [h₂]) h₃ (by rw [List.length_map]; exact hc)
        rw [← key (flat (.mk b₁ p (c₁.take (p ++ [m]).length))) m (flat (.mk b₂ (x :: e₂) (c₁.drop (p ++ [m]).length ++ c₂))) ?_]
        · rw [List.map_set, List.map_set, hcs, set_at hs, show ∀ y, s ++ y :: flat (.mk b₂ e₂ c₂) :: w = (s ++ [y]) ++ flat (.mk b₂ e₂ c₂) :: w by simp,
            set_at (by simp [hs]), he, set_at hu]
          simp
        · rw [flat_mk, flat_mk, flat_mk, flat_mk]
          rcases (hk _ _ h₁ h₂).symm with g1 | ⟨g1, g2⟩
          · have g1 : c₁.length = (p ++ [m]).length + 1 := g1
            have hd : ∃ z, c₁.drop (p ++ [m]).length = [z] := by
              have : (c₁.drop (p ++ [m]).length).length = 1 := by simp at g1 ⊢; omega
              exact List.length_eq_one_iff.mp this
            obtain ⟨z, hz⟩ := hd
            have hc₁ : c₁ = c₁.take (p ++ [m]).length ++ [z] := by rw [← hz, List.take_append_drop]
            have ht : (c₁.take (p ++ [m]).length).length = p.length + 1 := by simp at g1 ⊢; omega
            rw [hz]
            conv => rhs; rw [hc₁]
            generalize c₁.take (p ++ [m]).length = c at *
            rw [List.map_append, List.map_append, weave_cut _ _ _ _ _ (by simpa using ht)]
            simp [weave]
          · have g1 : c₁ = [] := g1
            have g2 : c₂ = [] := g2
            subst g1; subst g2
            simp [weave_leaf]
      · rfl
    · rfl

def rollDown (i : Nat) : Tree E → Tree E
  | .mk a es cs =>
    match cs[i]?, cs[i + 1]?, es[i]? with
    | some (.mk b₁ e₁ c₁), some (.mk b₂ e₂ c₂), some x => match e₂[0]? with
      | some m => .mk a (es.set i m) ((cs.set i (.mk b₁ (e₁ ++ [x]) (c₁ ++ c₂.take 1))).set (i + 1) (.mk b₂ (e₂.drop 1) (c₂.drop 1)))
      | none => .mk a es cs
    | _, _, _ => .mk a es cs

def merge (i : Nat) : Tree E → Tree E
  | .mk a es cs =>
    match cs[i]?, cs[i + 1]?, es[i]? with
    | some (.mk b₁ e₁ c₁), some (.mk _ e₂ c₂), some x =>
      .mk a (es.eraseIdx i) ((cs.set i (.mk b₁ (e₁ ++ x :: e₂) (c₁ ++ c₂))).eraseIdx (i + 1))
    | _, _, _ => .mk a es cs

def sink : Tree E → Tree E
  | .mk a es cs => match es, cs with
    | [], [c] => c
    | es, cs => .mk a es cs

def Alike (l r : Tree E) : Prop := l.cs = [] ∧ r.cs = [] ∨ l.cs.length = l.es.length + 1 ∧ r.cs.length = r.es.length + 1

theorem flat_rollDown {t : Tree E} {i : Nat} (hc : t.cs.length = t.es.length + 1)
    (hk : ∀ l r, t.cs[i]? = some l → t.cs[i + 1]? = some r → Alike l r) : flat (rollDown i t) = flat t := by
  cases t with
  | mk a es cs =>
    simp only [rollDown]
    split
    · rename_i b₁ e₁ c₁ b₂ e₂ c₂ x h₁ h₂ h₃
      split
      · rename_i m hm
        cases e₂ with
        | nil => simp at hm
        | cons m' e =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
          subst hm
          rw [flat_mk, flat_mk]
          obtain ⟨u, v, hu, s, w, hs, he, hcs, key⟩ := weave_pair (es := es) (cs := cs.map flat) (i := i) (m := x)
            (l := flat (.mk b₁ e₁ c₁)) (r := flat (.mk b₂ (m' :: e) c₂)) (by simp [h₁]) (by simp [h₂]) h₃ (by rw [List.length_map]; exact hc)
          rw [← key (flat (.mk b₁ (e₁ ++ [x]) (c₁ ++ c₂.take 1))) m' (flat (.mk b₂ e (c₂.drop 1))) ?_]
          · rw [List.map_set, List.map_set, hcs, set_at hs, show ∀ y, s ++ y :: flat (.mk b₂ (m' :: e) c₂) :: w =
              (s ++ [y]) ++ flat (.mk b₂ (m' :: e) c₂) :: w by simp, set_at (by simp [hs]), he, set_at hu]
            simp
          · rw [flat_mk, flat_mk, flat_mk, flat_mk]
            rcases hk _ _ h₁ h₂ with ⟨g1, g2⟩ | ⟨g1, g2⟩
            · have g1 : c₁ = [] := g1
              have g2 : c₂ = [] := g2
              subst g1; subst g2
              simp [weave_leaf]
            · have g1 : c₁.length = e₁.length + 1 := g1
              cases c₂ with
              | nil => cases g2
              | cons z c =>
                rw [List.map_append, weave_cut _ _ _ _ _ (by simpa using g1)]
                simp [weave]
      · rfl
    · rfl

theorem flat_merge {t : Tree E} {i : Nat} (hc : t.cs.length = t.es.length + 1)
    (hk : ∀ l r, t.cs[i]? = some l → t.cs[i + 1]? = some r → Alike l r) : flat (merge i t) = flat t := by
  cases t with
  | mk a es cs =>
    simp only [merge]
    split
    · rename_i b₁ e₁ c₁ b₂ e₂ c₂ x h₁ h₂ h₃
      have hm : flat (.mk b₁ (e₁ ++ x :: e₂) (c₁ ++ c₂)) = flat (.mk b₁ e₁ c₁) ++ x :: flat (.mk b₂ e₂ c₂) := by
        rw [flat_mk, flat_mk, flat_mk]
        rcases hk _ _ h₁ h₂ with ⟨g1, g2⟩ | ⟨g1, g2⟩
        · have g1 : c₁ = [] := g1
          have g2 : c₂ = [] := g2
          subst g1; subst g2
          simp [weave_leaf]
        · have g1 : c₁.length = e₁.length + 1 := g1
          rw [List.map_append, weave_cut _ _ _ _ _ (by simpa using g1)]
      rw [flat_mk, flat_mk]
      obtain ⟨u, v, hu, s, w, hs, he, hcs, key⟩ := weave_pair (es := es) (cs := cs.map flat) (i := i) (m := x)
        (l := flat (.mk b₁ e₁ c₁)) (r := flat (.mk b₂ e₂ c₂)) (by simp [h₁]) (by simp [h₂]) h₃ (by rw [List.length_map]; exact hc)
      rw [← key _ _ _ rfl, Core.Node.map_cut, List.map_set, hcs, set_at hs, hm, he, erase_at hu, show ∀ y, s ++ y :: flat (.mk b₂ e₂ c₂) :: w =
        (s ++ [y]) ++ flat (.mk b₂ e₂ c₂) :: w by simp, erase_at (by simp [hs])]
      rw [List.append_assoc, weave_before _ _ _ _ (by omega), weave_before _ _ _ _ (by omega)]
      congr 1
      cases v <;> simp [weave]
    · rfl

theorem flat_raise (a : Nat) (t : Tree E) : flat (.mk a [] [t]) = flat t := by simp [flat_mk, weave]

theorem flat_sink (t : Tree E) : flat (sink t) = flat t := by
  cases t with
  | mk a es cs =>
    simp only [sink]
    split
    · exact (flat_raise a _).symm
    · rfl

inductive Shaped : Tree E → Prop
  | leaf (a : Nat) (es : List E) : Shaped (.mk a es [])
  | inner (a : Nat) (es : List E) (cs : List (Tree E)) (h : cs.length = es.length + 1) (hk : ∀ k ∈ cs, Shaped k) : Shaped (.mk a es cs)

def popLast : Nat → Tree E → Option (Tree E × E)
  | 0, _ => none
  | n + 1, .mk a es cs => match cs[es.length]? with
    | none => es.getLast?.map fun m => (.mk a es.dropLast cs, m)
    | some k => (popLast n k).map fun (k', m) => (.mk a es (cs.set es.length k'), m)

def pull (n i : Nat) : Tree E → Option (E × Tree E)
  | .mk a es cs => match es[i]?, cs[i]? with
    | some x, some k => (popLast n k).map fun (k', m) => (x, .mk a (es.set i m) (cs.set i k'))
    | _, _ => none

def around (i : Nat) (cs : List (Tree E)) (es : List E) : List E × List E :=
  match cs[i]? with
  | none => ([], [])
  | some _ => (weave (es.take i) ((cs.take i).map flat), weave (es.drop i) ([] :: (cs.drop (i + 1)).map flat))

theorem flat_around {a : Nat} {es : List E} {cs : List (Tree E)} {i : Nat} {k : Tree E} (h : cs[i]? = some k) (hc : cs.length = es.length + 1)
    (l : Tree E) : flat (.mk a es (cs.set i l)) = (around i cs es).1 ++ flat l ++ (around i cs es).2 := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  have hs : cs.set i l = cs.take i ++ l :: cs.drop (i + 1) := by rw [List.set_eq_take_append_cons_drop, ite_eq_left hi]
  simp only [around, h]
  rw [flat_mk, hs]
  conv => lhs; rw [← List.take_append_drop i es]
  rw [List.map_append, weave_before _ _ _ _ (by simp; omega), List.append_assoc]
  congr 1
  cases es.drop i <;> simp [weave]

theorem flat_graft {a : Nat} {es : List E} {cs : List (Tree E)} {i : Nat} {k : Tree E} (h : cs[i]? = some k) (hc : cs.length = es.length + 1)
    (l r : Tree E) (m : E) :
    flat (graft i l (m, some r) (.mk a es cs)) = (around i cs es).1 ++ (flat l ++ m :: flat r) ++ (around i cs es).2 := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  simp only [graft, grow, addKid]
  have hw := weave_open (es := es) (cs := (cs.map flat).set i (flat l ++ m :: flat r)) (i := i) (l := flat l) (r := flat r) (m := m)
    (by simp [hi]) (by simpa using hc)
  rw [flat_mk, Core.Node.map_put, List.map_set]
  rw [List.set_set] at hw
  rw [hw]
  have := flat_around (a := a) h hc (.mk 0 (flat l ++ m :: flat r) [])
  rw [flat_mk, List.map_set, flat_mk, List.map_nil, weave_leaf] at this
  exact this

theorem popLast_flat : ∀ (n : Nat) {t t' : Tree E} {m : E}, Shaped t → popLast n t = some (t', m) → flat t = flat t' ++ [m]
  | 0, _, _, _, _, h => by simp [popLast] at h
  | n + 1, .mk a es cs, t', m, hs, h => by
    simp only [popLast] at h
    cases hs with
    | leaf =>
      simp only [List.getElem?_nil, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, h1, rfl, rfl⟩ := h
      rw [flat_mk, flat_mk, List.map_nil, weave_leaf, weave_leaf]
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h1
      simp
    | inner _ _ _ hc hk =>
      have hi : es.length < cs.length := by omega
      rw [List.getElem?_eq_getElem hi] at h
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨k', x⟩, h1, rfl, rfl⟩ := h
      have hg := List.getElem?_eq_getElem hi
      have e1 := flat_around (a := a) hg hc cs[es.length]
      have e2 := flat_around (a := a) hg hc k'
      rw [set_same hg] at e1
      have e3 : (around es.length cs es).2 = [] := by
        simp only [around, hg]
        rw [List.drop_length, List.drop_eq_nil_of_le (by omega)]
        simp [weave]
      rw [e1, e2, e3, popLast_flat n (hk _ (List.getElem_mem hi)) h1]
      simp

theorem pull_flat {n i : Nat} {t t' : Tree E} {x : E} (hs : Shaped t) (h : pull n i t = some (x, t')) :
    ∃ a b, flat t = a ++ x :: b ∧ flat t' = a ++ b := by
  cases t with
  | mk a es cs =>
    simp only [pull] at h
    split at h
    · rename_i y k h1 h2
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨k', m⟩, h3, rfl, rfl⟩ := h
      cases hs with
      | leaf => simp at h2
      | inner _ _ _ hc hk =>
        have hkid := popLast_flat n (hk _ (List.mem_of_getElem? h2)) h3
        obtain ⟨p, q, rfl, hp⟩ := at_split h1
        obtain ⟨u, v, rfl, hu⟩ := at_split h2
        rw [flat_mk, flat_mk, set_at hp, set_at hu, List.map_append, List.map_append, List.map_cons, List.map_cons, hkid,
          weave_before _ _ _ _ (by simp; omega), weave_before _ _ _ _ (by simp; omega)]
        exact ⟨weave p (u.map flat) ++ flat k' ++ [m], weave q (v.map flat), by simp [weave], by simp [weave]⟩
    · simp at h

theorem flat_leaf (a : Nat) (es : List E) : flat (.mk a es []) = es := by rw [flat_mk, List.map_nil, weave_leaf]

theorem take_insert_low {α : Type} {l : List α} {i n : Nat} (h : i ≤ n) (hn : n ≤ l.length) (x : α) :
    (l.take n).insertIdx i x = (l.insertIdx i x).take (n + 1) := by
  apply List.ext_getElem?; intro j; grind

theorem drop_insert_low {α : Type} {l : List α} {i n : Nat} (h : i ≤ n) (hn : n ≤ l.length) (x : α) : l.drop n = (l.insertIdx i x).drop (n + 1) := by
  apply List.ext_getElem?; intro j; grind

theorem take_insert_high {α : Type} {l : List α} {i n : Nat} (h : n ≤ i) (x : α) : l.take n = (l.insertIdx i x).take n := by
  apply List.ext_getElem?; intro j; grind

theorem drop_insert_high {α : Type} {l : List α} {i n : Nat} (h : n ≤ i) (hi : i ≤ l.length) (x : α) :
    (l.drop n).insertIdx (i - n) x = (l.insertIdx i x).drop n := by
  apply List.ext_getElem?; intro j; grind

def halves (id : Nat) (d : E) : Tree E → Tree E × Carry E
  | .mk a es cs => (.mk a (es.take 5) (cs.take 6), (es.getD 5 d, some (.mk id (es.drop 6) (cs.drop 6))))

theorem splitNode_halves {a id i : Nat} {es : List E} {cs : List (Tree E)} (hl : es.length = MAX) (hi : i ≤ MAX) (c : Carry E)
    (hc : cs = [] ∧ c.2 = none ∨ cs.length = MAX + 1 ∧ ∃ r, c.2 = some r) :
    splitNode i c id (.mk a es cs) = halves id c.1 (grow i c (.mk a es cs)) := by
  have hM : MAX = 11 := rfl
  rw [hM] at hl hi hc
  obtain ⟨m, k⟩ := c
  simp only at hc
  simp only [splitNode, grow, halves]
  split
  · rename_i h
    rw [take_insert_low (n := 4) (by omega) (by omega), drop_insert_low (i := i) (n := 5) (by omega) (by omega) m]
    have hd : es.getD 4 m = (es.insertIdx i m).getD 5 m := by simp only [List.getD]; grind
    rw [hd]
    rcases hc with ⟨rfl, rfl⟩ | ⟨h1, r, rfl⟩
    · simp [addKid]
    · simp only [addKid]
      rw [take_insert_low (n := 5) (by omega) (by omega), drop_insert_low (i := i + 1) (n := 5) (by omega) (by omega) r]
  · split
    · rename_i h
      subst h
      have hd : m = (es.insertIdx 5 m).getD 5 m := by simp only [List.getD]; grind
      rw [take_insert_high (i := 5) (n := 5) (by omega) m, drop_insert_low (i := 5) (n := 5) (by omega) (by omega) m, ← hd]
      rcases hc with ⟨rfl, rfl⟩ | ⟨h1, r, rfl⟩
      · simp [addKid]
      · simp only [addKid]
        rw [take_insert_high (i := 5 + 1) (n := 6) (by omega) r, ← drop_insert_high (i := 5 + 1) (n := 6) (by omega) (by omega) r]
        simp
    · rename_i h h'
      have hd : es.getD 5 m = (es.insertIdx i m).getD 5 m := by simp only [List.getD]; grind
      rw [take_insert_high (i := i) (n := 5) (by omega) m, drop_insert_high (i := i) (n := 6) (by omega) (by omega) m, hd]
      rcases hc with ⟨rfl, rfl⟩ | ⟨h1, r, rfl⟩
      · simp [addKid]
      · simp only [addKid]
        rw [take_insert_high (i := i + 1) (n := 6) (by omega) r, show i - 6 + 1 = i + 1 - 6 by omega, drop_insert_high (i := i + 1) (n := 6) (by omega) (by omega) r]

theorem flat_halves {a id : Nat} {es : List E} {cs : List (Tree E)} (d : E) (hl : es.length = MAX + 1) (hc : cs = [] ∨ cs.length = MAX + 2) :
    ∃ r, (halves id d (.mk a es cs)).2.2 = some r ∧
      flat (halves id d (.mk a es cs)).1 ++ (halves id d (.mk a es cs)).2.1 :: flat r = flat (.mk a es cs) := by
  have hM : MAX = 11 := rfl
  rw [hM] at hl hc
  refine ⟨_, rfl, ?_⟩
  have hs : es = es.take 5 ++ es[5] :: es.drop 6 := by rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hd : es.getD 5 d = es[5] := by simp [List.getD, show 5 < es.length by omega]
  simp only [halves, hd]
  rcases hc with rfl | hc
  · simp only [List.take_nil, List.drop_nil, flat_leaf]; exact hs.symm
  · rw [flat_mk, flat_mk, flat_mk, ← weave_cut _ _ _ _ _ (by simp; omega), ← List.map_append, List.take_append_drop, ← hs]

theorem flat_splitNode {a id i : Nat} {es : List E} {cs : List (Tree E)} (hl : es.length = MAX) (hi : i ≤ MAX) (c : Carry E)
    (hc : cs = [] ∧ c.2 = none ∨ cs.length = MAX + 1 ∧ ∃ r, c.2 = some r) :
    ∃ r, (splitNode i c id (.mk a es cs)).2.2 = some r ∧
      flat (splitNode i c id (.mk a es cs)).1 ++ (splitNode i c id (.mk a es cs)).2.1 :: flat r = flat (grow i c (.mk a es cs)) := by
  rw [splitNode_halves hl hi c hc]
  refine flat_halves c.1 ?_ ?_
  · rw [List.length_insertIdx, ite_eq_left (by omega), hl]
  · rcases hc with ⟨h1, h2⟩ | ⟨h1, r, h2⟩
    · exact .inl (by rw [h1, h2]; rfl)
    · refine .inr ?_
      rw [h2]
      simp only [addKid]
      rw [List.length_insertIdx, ite_eq_left (by omega), h1]

def sides : Tree E → List Nat → List E × List E
  | t, [] => (flat t, [])
  | .mk _ es cs, i :: p => match cs[i]? with
    | none => (es.take i, es.drop i)
    | some k => ((around i cs es).1 ++ (sides k p).1, (sides k p).2 ++ (around i cs es).2)

theorem sides_flat : ∀ (p : List Nat) {t : Tree E}, AllFull t p → (sides t p).1 ++ (sides t p).2 = flat t
  | [], _, h => by simp [AllFull] at h
  | [c], .mk a es cs, h => by
    obtain ⟨_, rfl, _⟩ := h
    simp [sides, flat_leaf]
  | c :: c' :: p, .mk a es cs, h => by
    obtain ⟨h1, h2, k, h3, h4⟩ := h
    have := flat_around (a := a) h3 (es := es) (by omega) k
    rw [set_same h3] at this
    rw [this, ← sides_flat (c' :: p) h4]
    simp only [sides, h3, List.append_assoc]

theorem up_flat {e : E} : ∀ (p : List Nat) {t : Tree E} {ids : List Nat}, AllFull t p → ids.length = p.length →
    ∃ r, (up t p e ids).2.2 = some r ∧ flat (up t p e ids).1 ++ (up t p e ids).2.1 :: flat r = (sides t p).1 ++ e :: (sides t p).2
  | [], _, _, h, _ => by simp [AllFull] at h
  | [c], .mk a es cs, [id], h, _ => by
    obtain ⟨h1, rfl, h3⟩ := h
    obtain ⟨r, h4, h5⟩ := flat_splitNode (a := a) (id := id) (cs := []) h1 h3 (e, none) (.inl ⟨rfl, rfl⟩)
    refine ⟨r, h4, h5.trans ?_⟩
    simp only [grow, addKid, flat_leaf, sides, List.getElem?_nil]
    rw [← insert_at (a := es.take c) (b := es.drop c) (i := c) (by simp; omega), List.take_append_drop]
  | c :: c' :: p, .mk a es cs, id :: ids, h, hl => by
    obtain ⟨h1, h2, k, h3, h4⟩ := h
    obtain ⟨r, h5, h6⟩ := up_flat (c' :: p) (ids := ids) h4 (by simpa using hl)
    have hc := (List.getElem?_eq_some_iff.mp h3).1
    obtain ⟨r', h7, h8⟩ := flat_splitNode (a := a) (id := id) (cs := cs.set c (up k (c' :: p) e ids).1) h1 (show c ≤ MAX by omega) (up k (c' :: p) e ids).2
      (.inr ⟨by rw [List.length_set, h2], r, h5⟩)
    simp only [up, h3]
    refine ⟨r', h7, h8.trans ?_⟩
    have := flat_graft (a := a) (es := es) h3 (by omega) (up k (c' :: p) e ids).1 r (up k (c' :: p) e ids).2.1
    rw [← h5] at this
    refine this.trans ?_
    rw [h6]
    simp only [sides, h3, List.append_assoc, List.cons_append]

theorem ready_flat {e : E} {i : Nat} : ∀ (q : List Nat) {p : List Nat} {t : Tree E} {ids : List Nat}, Ready t q i p → ids.length = p.length →
    flat (modAt (seat i p e ids) t q) = (sides t (q ++ i :: p)).1 ++ e :: (sides t (q ++ i :: p)).2 ∧
      (sides t (q ++ i :: p)).1 ++ (sides t (q ++ i :: p)).2 = flat t
  | [], [], .mk a es cs, ids, h, _ => by
    obtain ⟨_, h2, h3⟩ := h
    have h2 : cs = [] := h2
    have h3 : i ≤ es.length := h3
    subst h2
    simp only [List.nil_append, modAt, seat, grow, addKid, flat_leaf, sides, List.getElem?_nil, List.take_append_drop, and_true]
    rw [← insert_at (a := es.take i) (b := es.drop i) (i := i) (by simp; omega), List.take_append_drop]
  | [], c :: p, .mk a es cs, ids, h, hl => by
    obtain ⟨_, h2, k, h3, h4⟩ := h
    have h2 : cs.length = es.length + 1 := h2
    have h3 : cs[i]? = some k := h3
    obtain ⟨r, h5, h6⟩ := up_flat (e := e) (c :: p) h4 hl
    simp only [List.nil_append, modAt, seat, Tree.cs, h3]
    constructor
    · have := flat_graft (a := a) h3 h2 (up k (c :: p) e ids).1 r (up k (c :: p) e ids).2.1
      rw [← h5] at this
      refine this.trans ?_
      rw [h6]
      simp only [sides, h3, List.append_assoc, List.cons_append]
    · have := flat_around (a := a) h3 h2 k
      rw [set_same h3] at this
      rw [this, ← sides_flat (c :: p) h4]
      simp only [sides, h3, List.append_assoc]
  | b :: q, p, .mk a es cs, ids, h, hl => by
    obtain ⟨h1, k, h2, h3⟩ := h
    have h1 : cs.length = es.length + 1 := h1
    have h2 : cs[b]? = some k := h2
    obtain ⟨g1, g2⟩ := ready_flat (e := e) q h3 hl
    simp only [List.cons_append, modAt, modify_set h2]
    constructor
    · rw [flat_around h2 h1, g1]
      simp only [sides, h2, List.append_assoc, List.cons_append]
    · have := flat_around (a := a) h2 h1 k
      rw [set_same h2] at this
      rw [this, ← g2]
      simp only [sides, h2, List.append_assoc]

theorem insert_keeps_the_order {t : Tree E} {path : List Nat} {full : Nat} (h : Path t path full) (e : E) {new : List Nat}
    (hn : new.length = if full = path.length then full + 1 else full) :
    (sides t path).1 ++ (sides t path).2 = flat t ∧
      flat (topDown t path full e new) = (sides t path).1 ++ e :: (sides t path).2 := by
  rw [topDown_is_bottomUp h e hn]
  rcases h with ⟨h1, h2⟩ | ⟨q, i, p, rfl, h2, h3⟩
  · rw [ite_eq_left h1] at hn
    have hs : new = (new.dropLast.reverse).reverse ++ [new.getLast (fun e => by simp [e] at hn)] := by
      rw [List.reverse_reverse]; exact (List.dropLast_concat_getLast _).symm
    have hl : new.dropLast.reverse.length = path.length := by simp; omega
    refine ⟨sides_flat path h2, ?_⟩
    rw [hs, bottomUp_top e h2 hl]
    obtain ⟨r, h5, h6⟩ := up_flat (e := e) path h2 hl
    rw [← h6, h5, flat_mk]
    simp [weave]
  · rw [ite_eq_right (by simp; omega)] at hn
    have hl : new.reverse.length = p.length := by simp; omega
    have hb := bottomUp_room e h3 hl
    rw [List.reverse_reverse] at hb
    rw [hb]
    obtain ⟨g1, g2⟩ := ready_flat (e := e) q h3 hl
    exact ⟨g2, g1⟩

end Core.Insert
