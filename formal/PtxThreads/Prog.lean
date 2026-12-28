import PtxThreads.Barrier

namespace PtxThreads

structure Reds (V : Type) where
  Op : Type
  run : Op → V → V → V
  swap : ∀ o x a b, run o (run o x a) b = run o (run o x b) a

inductive Prog (n : Nat) (Loc V Op Key W A : Type) where
  | ret
  | skip (k : Prog n Loc V Op Key W A)
  | load (x : Loc) (k : V → Prog n Loc V Op Key W A)
  | store (x : Loc) (v : V) (k : Prog n Loc V Op Key W A)
  | red (o : Op) (x : Loc) (v : V) (k : Prog n Loc V Op Key W A)
  | atom (f : V → V) (x : Loc) (k : V → Prog n Loc V Op Key W A)
  | ask (r : Req n Key W) (k : A → Prog n Loc V Op Key W A)

namespace Prog

variable {n : Nat} {Loc V Key W A : Type}

def view {Op : Type} : Prog n Loc V Op Key W A → View n Key W
  | .ret => .fin
  | .ask r _ => .ask r
  | _ => .go

def take {Op : Type} : Prog n Loc V Op Key W A → A → Option (Prog n Loc V Op Key W A)
  | .ask _ k, w => some (k w)
  | _, _ => none

def set [DecidableEq Loc] (m : Loc → Option V) (x : Loc) (v : V) : Loc → Option V :=
  fun y => if y = x then some v else m y

def step [DecidableEq Loc] (R : Reds V) :
    Prog n Loc V R.Op Key W A → (Loc → Option V) → Option (Prog n Loc V R.Op Key W A × (Loc → Option V))
  | .skip k, m => some (k, m)
  | .load x k, m => (m x).map fun v => (k v, m)
  | .store x v k, m => (m x).map fun _ => (k, set m x v)
  | .red o x v k, m => (m x).map fun u => (k, set m x (R.run o u v))
  | .atom f x k, m => (m x).map fun u => (k u, set m x (f u))
  | _, _ => none

def reads {Op : Type} : Prog n Loc V Op Key W A → Loc → Prop
  | .load x _, y | .red _ x _ _, y | .atom _ x _, y => y = x
  | _, _ => False

def writes {Op : Type} : Prog n Loc V Op Key W A → Loc → Prop
  | .store x _ _, y | .red _ x _ _, y | .atom _ x _, y => y = x
  | _, _ => False

def pals {Op : Type} : Prog n Loc V Op Key W A → Prog n Loc V Op Key W A → Prop
  | .red o _ _ _, .red o' _ _ _ => o = o'
  | _, _ => False

theorem set_same [DecidableEq Loc] (m : Loc → Option V) (x : Loc) (v : V) : set m x v x = some v := by simp [set]

theorem set_other [DecidableEq Loc] (m : Loc → Option V) {x y : Loc} (v : V) (h : y ≠ x) : set m x v y = m y := by
  simp [set, h]

theorem set_set [DecidableEq Loc] (m : Loc → Option V) (x : Loc) (v w : V) : set (set m x v) x w = set m x w := by
  funext y; by_cases h : y = x <;> simp [set, h]

theorem set_comm [DecidableEq Loc] (m : Loc → Option V) {x y : Loc} (v w : V) (h : x ≠ y) :
    set (set m x v) y w = set (set m y w) x v := by
  funext z
  by_cases h1 : z = x
  · subst h1; simp [set, h]
  · by_cases h2 : z = y
    · subst h2; simp [set, h1]
    · simp [set, h1, h2]

def core [DecidableEq Loc] (R : Reds V) (answer : Key → (Fin n → Option W) → Fin n → Option A) (exits : Key → Exits) :
    Core n Loc V Key W A where
  L := Prog n Loc V R.Op Key W A
  view := view
  step := step R
  take := take
  answer := answer
  exits := exits
  reads := reads
  writes := writes
  pals := pals
  still := by
    intro l l' m m' h x hx
    cases l <;> simp only [step, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · rw [← h.2]
    · obtain ⟨_, _, _, rfl⟩ := h; rfl
    · obtain ⟨_, _, _, rfl⟩ := h; exact set_other _ _ hx
    · obtain ⟨_, _, _, rfl⟩ := h; exact set_other _ _ hx
    · obtain ⟨_, _, _, rfl⟩ := h; exact set_other _ _ hx
  sees := by
    intro l l' m m' m1 h hs
    cases l <;> simp only [step, Option.map_eq_some_iff, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    · refine ⟨m', ?_, fun x hx => hx.elim⟩
      simp [step, h.1]
    · obtain ⟨u, hu, rfl, rfl⟩ := h
      refine ⟨m', ?_, fun x hx => hx.elim⟩
      simp [step, hs _ (.inl rfl), hu]
    · obtain ⟨u, hu, rfl, rfl⟩ := h
      refine ⟨_, by simp only [step, hs _ (.inr rfl), hu]; rfl, fun x hx => ?_⟩
      cases hx; rw [set_same, set_same]
    · obtain ⟨u, hu, rfl, rfl⟩ := h
      refine ⟨_, by simp only [step, hs _ (.inr rfl), hu]; rfl, fun x hx => ?_⟩
      cases hx; rw [set_same, set_same]
    · obtain ⟨u, hu, rfl, rfl⟩ := h
      refine ⟨_, by simp only [step, hs _ (.inr rfl), hu]; rfl, fun x hx => ?_⟩
      cases hx; rw [set_same, set_same]
  palsSymm := by
    intro a b h
    cases a <;> cases b <;> simp only [pals] at h ⊢
    exact h.symm
  palsComm := by
    intro a b a' b' m m1 m2 h ha hb
    cases a <;> cases b <;> simp only [pals] at h
    rename_i o x v k o' x' v' k'
    subst h
    simp only [step, Option.map_eq_some_iff, Prod.mk.injEq] at ha hb
    obtain ⟨u, hu, rfl, rfl⟩ := ha
    obtain ⟨u', hu', rfl, rfl⟩ := hb
    by_cases e : x = x'
    · subst e
      cases hu.symm.trans hu'
      refine ⟨_, by simp only [step, set_same, Option.map_some, set_set]; rfl, ?_⟩
      simp only [step, set_same, Option.map_some, set_set, R.swap o u v v']
    · refine ⟨_, by simp only [step, set_other _ _ (Ne.symm e), hu', Option.map_some]; rfl, ?_⟩
      simp only [step, set_other _ _ e, hu, Option.map_some, set_comm m _ _ e]

end Prog

end PtxThreads
