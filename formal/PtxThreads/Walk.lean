import PtxThreads.Alone
import PtxThreads.Kernel

namespace PtxThreads.Kernel

open Ptx

inductive Walk (e : Env) (size : Nat) : State → State → Prop where
  | here {s : State} : Walk e size s s
  | own {s u : State} {t : Thread} {c : Common} : act e s.toThread s.toCommon = some (t, c) → Walk e size (on t c) u →
      Walk e size s u
  | bar {s s1 s2 u : State} {id : BitVec 32} {k : Option (BitVec 32)} : step e s = .ask (.barSync id k) s1 →
      (∀ v, k = some v → v.toNat = size) → s1.answer (.barSync id k) .ok = some s2 → Walk e size s2 u → Walk e size s u

theorem Walk.trans {e : Env} {size : Nat} {a b c : State} (h : Walk e size a b) (k : Walk e size b c) : Walk e size a c := by
  induction h with
  | here => exact k
  | own h _ ih => exact .own h (ih k)
  | bar h hk h' _ ih => exact .bar h hk h' (ih k)

theorem neat_sees (b : Nat) (m : Bytes) : Neat (sees b m) := by
  have tidy : ∀ f, Tidy (spots f) := by
    intro f x hx
    have : (f x).isSome = false := hx
    show (f x).join = none
    cases h : f x with
    | none => rfl
    | some v => rw [h] at this; cases this
  exact ⟨tidy _, tidy _⟩

theorem spots_cell {m : Mem} (h : Tidy m) : spots (cell m) = m := by
  obtain ⟨p, b⟩ := m
  have h1 : ∀ a, p a = false → b a = none := h
  unfold spots cell
  congr 1 <;> funext a <;> dsimp only <;> rcases Bool.eq_false_or_eq_true (p a) with hp | hp
  · exact (congrArg Option.isSome (ite_eq_left hp)).trans hp.symm
  · exact (congrArg Option.isSome (ite_eq_right (by rw [hp]; decide))).trans hp.symm
  · exact congrArg Option.join (ite_eq_left hp)
  · exact (congrArg Option.join (ite_eq_right (by rw [hp]; decide))).trans (h1 a hp).symm

theorem sees_leaves {b : Nat} {m : Bytes} {c : Common} (h : Neat c) : sees b (leaves b m c) = c := by
  have h1 : (fun a => leaves b m c (.shared b a)) = cell c.shr := by
    funext a; show (if b = b then _ else _) = _; rw [ite_eq_left rfl]
  show (⟨spots (cell c.glob), spots fun a => leaves b m c (.shared b a)⟩ : Common) = c
  rw [h1, spots_cell h.1, spots_cell h.2]

def bars : Key → Option Ans
  | .bar _ _ _ | .warpBar _ => some .ok
  | _ => none

theorem ask_common {e : Env} {s s1 : State} {q : Ask} (h : step e s = .ask q s1) : s1.toCommon = s.toCommon := by
  have k := halt_same (e := e) (t := s.toThread) (c := s.toCommon) (by rw [show step e (on _ _) = _ from h]; rfl) s.toCommon
  rw [show step e (on s.toThread s.toCommon) = _ from h] at k
  injection k with _ k
  rw [k]; rfl

namespace Layout

variable {n : Nat} (Y : Layout n)

theorem walk_own {e : Env} {l : Fin n × Thread} {m : Bytes} {t : Thread} {c : Common}
    (h : act e l.2 (sees (Y.block l.1) m) = some (t, c)) :
    Y.view e l = .go ∧ Y.own e l m = some ((l.1, t), leaves (Y.block l.1) m c) := by
  refine ⟨?_, by unfold own; rw [h]; rfl⟩
  cases v : Y.view e l with
  | go => rfl
  | fin =>
    exfalso
    obtain ⟨s, hs | hs⟩ := (Y.view_fin (sees (Y.block l.1) m)).1 v <;> · unfold act at h; rw [hs] at h; cases h
  | ask r =>
    exfalso
    obtain ⟨q, s, hs, hr⟩ := (Y.view_ask (sees (Y.block l.1) m)).1 v
    unfold act at h
    rw [hs] at h
    replace h : serve q s = some (t, c) := h
    cases q <;> first | (cases h; done) | (cases hr; done)

theorem walk_bar {e : Env} {i : Fin n} {s s1 : State} {id : BitVec 32} {k : Option (BitVec 32)}
    (hs : step e s = .ask (.barSync id k) s1) (hk : ∀ v, k = some v → v.toNat = Y.size) :
    Y.view e (i, s.toThread) =
        .ask ⟨Y.blockOf i, true, .bar s.toThread.fn.head.name s.toThread.pc id, .barSync id k⟩ ∧
      take e (i, s.toThread) .ok = some (i, s1.advance.toThread) := by
  have hs' : step e (on s.toThread s.toCommon) = .ask (.barSync id k) s1 := hs
  have hr : Y.coop i s.toThread (.barSync id k) =
      some ⟨Y.blockOf i, true, .bar s.toThread.fn.head.name s.toThread.pc id, .barSync id k⟩ := by
    cases k with
    | none => rfl
    | some v => exact ite_eq_left (hk v rfl)
  have hd := halt_same (e := e) (t := s.toThread) (c := s.toCommon) (by rw [hs']; rfl) dummy
  rw [hs'] at hd
  refine ⟨(Y.view_ask (l := (i, s.toThread)) s.toCommon).2 ⟨_, _, hs', hr⟩, ?_⟩
  unfold take
  rw [hd]
  rfl

theorem walk_solo {e : Env} {i : Fin n} {s u : State} (h : Walk e Y.size s u) :
    ∀ {m : Bytes}, s.toCommon = sees (Y.block i) m →
      ∃ m', Core.Solo (Y.core e) bars (i, s.toThread) m (i, u.toThread) m' ∧ u.toCommon = sees (Y.block i) m' := by
  induction h with
  | here => intro m hm; exact ⟨m, .here, hm⟩
  | @own s u t c ha _ ih =>
    intro m hm
    rw [hm] at ha
    have neat := (act_spec ha).1.2.2.2 (neat_sees _ _)
    obtain ⟨m', h1, h2⟩ := ih (m := leaves (Y.block i) m c) (sees_leaves neat).symm
    obtain ⟨v, o⟩ := Y.walk_own (l := (i, s.toThread)) ha
    exact ⟨m', .own v o h1, h2⟩
  | @bar s s1 s2 u id k hs hk ha _ ih =>
    intro m hm
    have e2 : s2 = s1.advance := by cases ha; rfl
    subst e2
    obtain ⟨m', h1, h2⟩ := ih ((ask_common hs).trans hm)
    obtain ⟨v, tk⟩ := Y.walk_bar (i := i) hs hk
    exact ⟨m', .pass v rfl tk h1, h2⟩

theorem launch_alone (e : Env) (O : (Y.core e).Owned) (hf : Core.Fixed O bars) {b c : Block (Y.core e).machine}
    {ks : List (Lab n)} (h : Run (Y.core e).machine b ks c) (fc : Final c) (ho : O.All b) {i : Fin n} {t : Thread}
    {u : State} (ht : b.thr i = some (i, t)) (w : Walk e Y.size (on t (sees (Y.block i) b.mem)) u)
    (hu : ∃ s, step e u = .exit s ∨ step e u = .ret s) :
    (∀ a, (∀ j, j ≠ i → ¬ O.mine j (.glob a)) → c.mem (.glob a) = cell u.glob a) ∧
      ∀ a, (∀ j, j ≠ i → ¬ O.mine j (.shared (Y.block i) a)) → c.mem (.shared (Y.block i) a) = cell u.shr a := by
  obtain ⟨m', h1, h2⟩ := Y.walk_solo (i := i) w rfl
  have fin : Y.view e (i, u.toThread) = .fin := (Y.view_fin (l := (i, u.toThread)) u.toCommon).2 hu
  have all := Core.launch_alone O hf h fc ho ht h1 fin
  have g1 : ∀ a, cell u.glob a = m' (.glob a) := fun a => by
    rw [show u.glob = spots fun a => m' (.glob a) from congrArg Common.glob h2]
    exact cell_same rfl rfl
  have g2 : ∀ a, cell u.shr a = m' (.shared (Y.block i) a) := fun a => by
    rw [show u.shr = spots fun a => m' (.shared (Y.block i) a) from congrArg Common.shr h2]
    exact cell_same rfl rfl
  exact ⟨fun a ha => (all _ ha).trans (g1 a).symm, fun a ha => (all _ ha).trans (g2 a).symm⟩

end Layout

end PtxThreads.Kernel
