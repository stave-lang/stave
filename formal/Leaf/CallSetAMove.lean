import Leaf.CallSetSplit

set_option autoImplicit false

namespace Leaf.CallA

open Ir (World Module Mem Val FnId Ty Opnd Block Frame)
open A64Leaf (ValRep)
open Leaf.Split (Piece Same)

theorem rep_ok {T : Ir.Types} {t : Ir.Ty} {v : Val} {w : BitVec 64} (h : A64Leaf.ValRep T t v w) : T.ok t v := by
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has
  unfold A64Leaf.ValRep at h
  split at h <;> simp_all

theorem Same.move {F : Ir.Fixed} {T : Ir.Tables} {f : FnId} {n : Nat} {bs cs : Array Block} {src : Array Piece} {fr fr1 fr2 : Frame}
    (h : Same F T f n bs cs src fr fr1) (k : Leaf.Live.FrEq fr1 fr2) : Same F T f n bs cs src fr fr2 := by
  refine ⟨h.fn, k.fn.trans h.fn1, h.slots, k.slots.trans h.slots1, fun v hv => (k.env v).symm.trans (h.env v hv), ?_⟩
  obtain ⟨C, h1, h2⟩ := h.at_
  refine ⟨C, by rw [k.blk]; exact h1, ?_⟩
  rw [k.blk]
  cases hs : src[fr1.blk]? with
  | none => rw [hs] at h2; exact h2.elim
  | some q =>
    rw [hs] at h2
    cases q with
    | part b i => exact ⟨h2.1, by rw [k.pos]; exact h2.2.1, by rw [k.pos]; exact h2.2.2⟩
    | site b i =>
      obtain ⟨h3, h4, h5, B, I, h6, h7, h8⟩ := h2
      exact ⟨h3, h4, k.pos.trans h5, B, I, h6, h7, fun j p o h9 h10 => (k.env p.1).symm.trans (h8 j p o h9 h10)⟩

theorem frEq_of {φ : Frame} {m : Mem} {t : Ir.State} (h : Leaf.Live.StEq t ⟨[φ], m⟩) :
    ∃ ψ, t = ⟨[ψ], m⟩ ∧ Leaf.Live.FrEq ψ φ := by
  obtain ⟨fs, m'⟩ := t
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  subst h2
  cases h1 with
  | cons h3 h4 => cases h4; exact ⟨_, rfl, h3⟩

theorem head_same {M1 M' : Module} {xs : Leaf.Live.Extra} {cs : Array Block} {f : FnId} {G : Ir.Fn}
    (H : Leaf.Live.Mapped xs cs M1 M' f G) (k : FnId) : M'.head? k = M1.head? k := by
  unfold Ir.Module.head?
  rcases H.fnHead k with ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3, _⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact congrArg some h3

theorem runs_back {W : World} {M1 M' : Module} {xs : Leaf.Live.Extra} {cs : Array Block} {f : FnId} {G : Ir.Fn}
    (H : Leaf.Live.Mapped xs cs M1 M' f G) {s' t' : Ir.State} {tr : List Ir.Event} (h : Ir.Runs W M' s' tr t') :
    ∀ {s}, Leaf.Live.StEq s s' → tr = [] → ∃ t, Ir.Runs W M1 s [] t ∧ Leaf.Live.StEq t t' := by
  induction h with
  | here => exact fun h _ => ⟨_, .here _, h⟩
  | more h1 _ ih =>
    intro s hs ht
    obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp ht
    obtain ⟨t, h4, h5⟩ := H.prev hs h1 h2
    obtain ⟨u, h6, h7⟩ := ih h5 h3
    exact ⟨u, .more (tr := []) h4 h6, h7⟩

theorem plus_back {W : World} {M1 M' : Module} {xs : Leaf.Live.Extra} {cs : Array Block} {f : FnId} {G : Ir.Fn}
    (H : Leaf.Live.Mapped xs cs M1 M' f G) {s' t' : Ir.State} (h : Ir.Plus W M' s' t') :
    ∃ t, Ir.Plus W M1 s' t ∧ Leaf.Live.StEq t t' := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨t, h4, h5⟩ := H.prev (.refl _) h1 rfl
  obtain ⟨u, h6, h7⟩ := runs_back H h2 h5 rfl
  exact ⟨u, ⟨t, h4, h6⟩, h7⟩

theorem takes_of {T : Ir.Types} : ∀ {ts : List Ty} {vs : List Val},
    (∀ (j : Nat) (t : Ty), ts[j]? = some t → ∃ v, vs[j]? = some v ∧ T.ok t v) → Ir.takes T ts vs = true
  | [], _, _ => rfl
  | t :: ts, vs, h => by
    obtain ⟨v, h1, h2⟩ := h 0 t rfl
    cases vs with
    | nil => cases h1
    | cons w vs =>
      cases h1
      show (T.has T.depth t _ && Ir.takes T ts vs) = true
      rw [Bool.and_eq_true]
      exact ⟨h2, takes_of fun j u hj => h (j + 1) u hj⟩

end Leaf.CallA
