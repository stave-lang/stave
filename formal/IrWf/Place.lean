import IrKit.Stack
import IrWf.Site
set_option autoImplicit false

namespace Ir.Wf

theorem bind_cons (p : Vid × Ty) (ps : List (Vid × Ty)) (x : Val) (xs : List Val) (e : Env) :
    Ir.bind (p :: ps) (x :: xs) e = Ir.bind ps xs (e.insert p.1 x) := rfl

theorem bind_get {v : Vid} {x : Val} : ∀ {ps : List (Vid × Ty)} {xs : List Val} {e : Env}, (Ir.bind ps xs e)[v]? = some x →
    (∃ (i : Nat) (t : Ty), ps[i]? = some (v, t) ∧ xs[i]? = some x) ∨ e[v]? = some x
  | [], _, _, h => .inr h
  | _ :: _, [], _, h => .inr h
  | (w, t) :: ps, y :: xs, e, h => by
    rw [bind_cons] at h
    rcases bind_get h with ⟨i, u, h1, h2⟩ | _
    · exact .inl ⟨i + 1, u, h1, h2⟩
    · rename_i k
      rw [Env.get_insert] at k
      split at k
      · rename_i hw; cases hw; exact .inl ⟨0, t, rfl, k⟩
      · exact .inr k

theorem bind_keep {v : Vid} : ∀ {ps : List (Vid × Ty)} {xs : List Val} {e : Env}, (e[v]?).isSome = true →
    ((Ir.bind ps xs e)[v]?).isSome = true
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | (w, t) :: ps, y :: xs, e, h => by
    rw [bind_cons]
    refine bind_keep ?_
    rw [Env.get_insert]
    split
    · rfl
    · exact h

theorem bind_has {v : Vid} {t : Ty} : ∀ {ps : List (Vid × Ty)} {xs : List Val} {e : Env} {i : Nat}, ps[i]? = some (v, t) →
    ps.length ≤ xs.length → ((Ir.bind ps xs e)[v]?).isSome = true
  | (w, u) :: ps, [], _, _, _, hl => by simp at hl
  | (w, u) :: ps, y :: xs, e, i, h, hl => by
    rw [bind_cons]
    cases i with
    | zero => cases h; exact bind_keep (by rw [Env.get_insert]; simp)
    | succ i => exact bind_has (i := i) h (by simpa using hl)

variable {M : Module} {r : Array Nat} {f : FnId}

def Seen (H : Home M r f) (b n : Nat) (v : Vid) : Prop :=
  (H.N.ty v).isSome = true ∧ ((H.N.at_ v = b ∧ H.N.pos v < n) ∨ (H.N.at_ v ≠ b ∧ H.D.Anc (H.N.at_ v) b))

theorem seen_of {H : Home M r f} {b n : Nat} {v : Vid} (h : H.N.sees H.D b n v = true) : Seen H b n v := by
  unfold Names.sees at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have h := h.2
  split at h
  · rename_i e; exact .inl ⟨eq_of_beq e, of_decide_eq_true h⟩
  · rename_i e; exact .inr ⟨fun k => e (beq_iff_eq.mpr k), (Dom.le_anc H.dom h).2⟩

theorem Seen.next {H : Home M r f} {b p : Nat} {k : Block} {i : Inst} {v : Vid} (hk : H.bs[b]? = some k)
    (hi : k.insts[p]? = some i) (h : Seen H b (k.params.length + (p + 1)) v) :
    Seen H b (k.params.length + p) v ∨ i.res = some v := by
  obtain ⟨h1, ⟨h2, h3⟩ | h2⟩ := h
  · by_cases e : H.N.pos v < k.params.length + p
    · exact .inl ⟨h1, .inl ⟨h2, e⟩⟩
    · obtain ⟨k', hk', hs⟩ := H.made v h1
      rw [h2, hk] at hk'
      cases hk'
      rcases hs with ⟨t, ht⟩ | ⟨q, x, hq, hx, hv⟩
      · have := (List.getElem?_eq_some_iff.mp ht).1; omega
      · have : q = p := by omega
        subst this
        rw [hi] at hx
        cases hx
        exact .inr hv
  · exact .inl ⟨h1, .inr h2⟩

theorem Seen.first {H : Home M r f} {b : Nat} {k : Block} {v : Vid} (hk : H.bs[b]? = some k)
    (h : Seen H b (k.params.length + 0) v) : (∃ (i : Nat) (t : Ty), k.params[i]? = some (v, t)) ∨ (H.N.at_ v ≠ b ∧ H.D.Anc (H.N.at_ v) b) := by
  obtain ⟨h1, ⟨h2, h3⟩ | h2⟩ := h
  · obtain ⟨k', hk', hs⟩ := H.made v h1
    rw [h2, hk] at hk'
    cases hk'
    rcases hs with ⟨t, ht⟩ | ⟨q, x, hq, _⟩
    · exact .inl ⟨_, t, ht⟩
    · omega
  · exact .inr h2

theorem Seen.last {H : Home M r f} {b : Nat} {k : Block} {v : Vid} (hk : H.bs[b]? = some k) (h1 : (H.N.ty v).isSome = true)
    (h2 : H.D.Anc (H.N.at_ v) b) : Seen H b (k.params.length + k.insts.size) v := by
  refine ⟨h1, ?_⟩
  by_cases e : H.N.at_ v = b
  · refine .inl ⟨e, ?_⟩
    obtain ⟨k', hk', hs⟩ := H.made v h1
    rw [e, hk] at hk'
    cases hk'
    rcases hs with ⟨t, ht⟩ | ⟨q, x, hq, hx, _⟩
    · have := (List.getElem?_eq_some_iff.mp ht).1; omega
    · have := (Array.getElem?_eq_some_iff.mp hx).1; omega
  · exact .inr ⟨e, h2⟩

end Ir.Wf
