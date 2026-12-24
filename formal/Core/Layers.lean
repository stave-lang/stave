import Core.Order

namespace Core.Insert

open Core.Node (Flat MAX)

variable {K V : Type}

abbrev Kid (K V : Type) := Tree (K × V)

def Shows (n : Flat K V (Kid K V)) (t : Kid K V) : Prop := n.Is t.es t.cs

theorem put_shows {n : Flat K V (Kid K V)} {t : Kid K V} (h : Shows n t) (i : Nat) (k : K) (v : V)
    (hc : n.leaf = true ∧ n.own = true ∧ i ≤ t.es.length ∧ t.es.length < MAX) :
    ∃ n', Node.put n i k v = .ok n' ∧ Shows n' (putLeaf i (k, v) t) := by
  cases t with
  | mk a es cs =>
    have := Node.put_ok h i k v
    rw [ite_eq_left hc] at this
    obtain ⟨n', h1, h2, _⟩ := this
    exact ⟨n', h1, h2⟩

theorem split_shows {p l r : Flat K V (Kid K V)} {a b : Nat} {es ls : List (K × V)} {cs ks : List (Kid K V)} {i cutAt : Nat} (id : Nat)
    (h : Shows p (.mk a es cs)) (hk : cs[i]? = some (.mk b ls ks)) (g : Shows l (.mk b ls ks)) (hr : r.Made)
    (hc : (p.leaf = false ∧ i ≤ es.length ∧ es.length < MAX) ∧ l.leaf = r.leaf ∧ cutAt < ls.length ∧ r.own = true ∧ r.len = 0 ∧
      (l.leaf = true ∨ (r.kids 0).isNone = true)) :
    ∃ p' l' r' es' cs' l₁ r₁, Node.splitKid p l r i cutAt r₁ = .ok (p', l', r') ∧ p'.Is es' cs' ∧ Shows l' l₁ ∧ Shows r' r₁ ∧
      splitKid i cutAt id (.mk a es cs) = .mk a es' (cs'.set i l₁) := by
  have := Node.splitKid_ok (es := es) (cs := cs) (ls := ls) (ks := ks) h g hr i cutAt (.mk id (ls.drop (cutAt + 1)) (ks.drop (cutAt + 1)))
  rw [dite_eq_left hc] at this
  obtain ⟨p', l', r', h1, h2, h3, h4, _⟩ := this
  refine ⟨p', l', r', _, _, .mk b (ls.take cutAt) (ks.take (cutAt + 1)), _, h1, h2, h3, h4, ?_⟩
  have hi := (List.getElem?_eq_some_iff.mp hk).1
  rw [split_kid hk hc.2.2.1]
  congr 1
  apply List.ext_getElem?; intro j; grind

theorem roll_shows {p l r : Flat K V (Kid K V)} {a b₁ b₂ : Nat} {es ls rs : List (K × V)} {cs ks js : List (Kid K V)} {i : Nat}
    (h : Shows p (.mk a es cs)) (hl : cs[i]? = some (.mk b₁ ls ks)) (hr : cs[i + 1]? = some (.mk b₂ rs js))
    (g : Shows l (.mk b₁ ls ks)) (f : Shows r (.mk b₂ rs js))
    (hc : (p.leaf = false ∧ i < es.length) ∧ l.leaf = r.leaf ∧ r.own = true ∧ 0 < ls.length ∧ rs.length < MAX) :
    ∃ p' l' r' es' l₁ r₁, Node.rollUp p l r i = .ok (p', l', r') ∧ p'.Is es' cs ∧ Shows l' l₁ ∧ Shows r' r₁ ∧
      rollUp i (.mk a es cs) = .mk a es' ((cs.set i l₁).set (i + 1) r₁) := by
  have := Node.rollUp_ok (es := es) (cs := cs) (ls := ls) (ks := ks) (rs := rs) (js := js) h g f i
  rw [dite_eq_left hc] at this
  obtain ⟨p', l', r', h1, h2, h3, h4, _⟩ := this
  refine ⟨p', l', r', _, .mk b₁ (ls.take (ls.length - 1)) (ks.take ls.length), .mk b₂ (es[i]'hc.1.2 :: rs) (ks.drop ls.length ++ js),
    h1, h2, h3, h4, ?_⟩
  have e1 : ls[ls.length - 1]? = some (ls[ls.length - 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
  simp only [rollUp, hl, hr, List.getElem?_eq_getElem hc.1.2, e1]

end Core.Insert
