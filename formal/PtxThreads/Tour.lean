import PtxThreads.Total
import PtxThreads.Walk

namespace PtxThreads.Kernel

open Ptx

variable {n : Nat}

inductive Tour (e : Env) (Y : Layout n) (i : Fin n) : State → List (Stop n Key) → Nat → Prop where
  | done {s u : State} : step e s = .exit u ∨ step e s = .ret u → Tour e Y i s [] 0
  | own {s : State} {t : Thread} {c : Common} {ks : List (Stop n Key)} {k : Nat} :
      act e s.toThread s.toCommon = some (t, c) → Tour e Y i (on t c) ks k → Tour e Y i s ks (k + 1)
  | bar {s s1 : State} {id : BitVec 32} {count : Option (BitVec 32)} {ks : List (Stop n Key)} {k : Nat} :
      step e s = .ask (.barSync id count) s1 → (∀ v, count = some v → v.toNat = Y.size) → Tour e Y i s1.advance ks k →
      Tour e Y i s (⟨Y.blockOf i, true, .bar s.fn.head.name s.pc id⟩ :: ks) (k + 1)

theorem Tour.next {e : Env} {Y : Layout n} {i : Fin n} {s s' : State} {ks : List (Stop n Key)} {k : Nat}
    (h : step e s = .next s') (r : Tour e Y i s' ks k) : Tour e Y i s ks (k + 1) := by
  refine .own (t := s'.toThread) (c := s'.toCommon) ?_ r
  unfold act
  rw [show step e (on s.toThread s.toCommon) = _ from h]
  rfl

theorem Tour.who {e : Env} {Y : Layout n} {i : Fin n} {s : State} {ks : List (Stop n Key)} {k : Nat}
    (h : Tour e Y i s ks k) : ∀ q ∈ ks, q.who = Y.blockOf i := by
  induction h with
  | done _ => intro q hq; cases hq
  | own _ _ ih => exact ih
  | bar _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · exact ih q hq

namespace Layout

variable (Y : Layout n)

theorem tour_trip {e : Env} {i : Fin n} {s : State} {ks : List (Stop n Key)} {k : Nat} (h : Tour e Y i s ks k) :
    ∀ {m : Bytes}, s.toCommon = sees (Y.block i) m → Core.Trip (Y.core e) bars (i, s.toThread) m ks k := by
  induction h with
  | @done s u h =>
    intro m _
    exact .fin ((Y.view_fin (l := (i, s.toThread)) s.toCommon).2 ⟨u, h⟩)
  | @own s t c ks k ha _ ih =>
    intro m hm
    rw [hm] at ha
    have neat := (act_spec ha).1.2.2.2 (neat_sees _ _)
    obtain ⟨v, o⟩ := Y.walk_own (l := (i, s.toThread)) ha
    exact .own v o (ih (sees_leaves neat).symm)
  | @bar s s1 id count ks k hs hk _ ih =>
    intro m hm
    obtain ⟨v, tk⟩ := Y.walk_bar (i := i) hs hk
    exact .pass (said := bars) (w := .ok) v rfl tk (ih ((ask_common hs).trans hm))

theorem sure_bars (e : Env) : (Y.core e).Sure bars := by
  intro key a ws i h
  cases key <;> first | exact h | cases h

theorem launch_total (e : Env) (O : (Y.core e).Owned) {t : Fin n → Thread} {m : Bytes}
    (ho : ∀ i, O.ok i (i, t i)) {ks : Fin n → List (Stop n Key)} {k : Fin n → Nat}
    (tours : ∀ i, Tour e Y i (on (t i) (sees (Y.block i) m)) (ks i) (k i))
    (same : ∀ i j, Y.block i = Y.block j → ks i = ks j) :
    ∃ ls f, Run (Y.core e).machine ⟨fun i => some (i, t i), m⟩ ls f ∧ Final f ∧
      ∀ js c, Run (Y.core e).machine ⟨fun i => some (i, t i), m⟩ js c → js.length ≤ ls.length ∧
        (Final c ∨ ∃ a c', Step (Y.core e).machine c a c') ∧ (Final c → c.mem = f.mem) := by
  refine Core.launch_total (O := O) (said := bars) (rem := ks) (cost := fun i => k i + 1) (Y.sure_bars e) ⟨?_, ?_, ?_, ?_⟩
  · intro i l h; cases h; exact ho i
  · intro i l h; cases h; exact ⟨m, k i, fun _ _ => rfl, Y.tour_trip (tours i) rfl, rfl⟩
  · intro i h; cases h
  · intro i q hq
    have hw := (tours i).who q hq
    refine ⟨by rw [hw]; simp [blockOf], fun j hj => ?_⟩
    rw [hw] at hj
    exact same j i (by simpa [blockOf] using hj)

end Layout

end PtxThreads.Kernel
