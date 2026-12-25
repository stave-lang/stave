import IrGate.Judge
set_option autoImplicit false

namespace Ir.Gate

def mixed (on : List Nat) : Nat → List Stage → List Stage → List Stage
  | k, s :: ss, r :: rs => (if k ∈ on then r else s) :: mixed on (k + 1) ss rs
  | _, _, _ => []

def Assumed (on : List Nat) (rs : List Stage) (Ms : List Module) (Z : Starts) (W : World) : Prop :=
  ∀ k ∈ on, ∀ r A B, rs[k]? = some r → Ms[k]? = some A → Ms[k + 1]? = some B → r.under Z W A B

def Promised (on : List Nat) (rs : List Stage) (Ms : List Module) (f : FnId) : Prop :=
  ∀ k ∈ on, ∀ r A B, rs[k]? = some r → Ms[k]? = some A → Ms[k + 1]? = some B → r.inner A B f = false

theorem shifted (k j : Nat) : k + 1 + j = k + (j + 1) := by omega

theorem under_mixed {on : List Nat} {Z : Starts} {W : World} : ∀ {ss rs : List Stage} {k : Nat} {Ms : List Module}, (∀ s ∈ ss, s.Plain) →
    (∀ j r A B, k + j ∈ on → rs[j]? = some r → Ms[j]? = some A → Ms[j + 1]? = some B → r.under Z W A B) → Under Z W (mixed on k ss rs) Ms
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _ => trivial
  | _ :: _, _ :: _, _, [], _, _ => trivial
  | _ :: _, _ :: _, _, [_], _, _ => trivial
  | s :: ss, r :: rs, k, A :: B :: Ms, p, h => by
    refine ⟨?_, under_mixed (fun t ht => p t (by simp [ht])) fun j r' A' B' hj => h (j + 1) r' A' B' (shifted k j ▸ hj)⟩
    split
    · rename_i hk; exact h 0 r A B hk rfl rfl rfl
    · exact (p s (by simp)).under Z W A B

theorem inner_mixed {on : List Nat} {f : FnId} : ∀ {ss rs : List Stage} {k : Nat} {Ms : List Module},
    (∀ s ∈ ss, s.Plain) → Inner (mixed on k ss rs) Ms f →
    ∃ j r A B, k + j ∈ on ∧ rs[j]? = some r ∧ Ms[j]? = some A ∧ Ms[j + 1]? = some B ∧ r.inner A B f = true
  | [], _, _, _, _, h => by simp only [mixed, Inner] at h
  | _ :: _, [], _, _, _, h => by simp only [mixed, Inner] at h
  | _ :: _, _ :: _, _, [], _, h => by simp only [mixed, Inner] at h
  | _ :: _, _ :: _, _, [_], _, h => by simp only [mixed, Inner] at h
  | s :: ss, r :: rs, k, A :: B :: Ms, p, h => by
    simp only [mixed, Inner] at h
    rcases h with h | h
    · split at h
      · rename_i hk; exact ⟨0, r, A, B, hk, rfl, rfl, rfl, h⟩
      · rw [(p s (by simp)).inner A B f] at h; cases h
    · obtain ⟨j, r', A', B', h1, h2, h3, h4, h5⟩ := inner_mixed (fun t ht => p t (by simp [ht])) h
      exact ⟨j + 1, r', A', B', shifted k j ▸ h1, h2, h3, h4, h5⟩

theorem Holds.mixed {wf : Module → Except Why Unit} {ss rs : List Stage} {on : List Nat} (p : ∀ s ∈ ss, s.Plain)
    {r : Report} {I : Module} {Ms : List Module} (h : Holds wf (mixed on 0 ss rs) r I Ms) (hw : Sound wf) {Z : Starts} {W : World}
    (g : Assumed on rs (r.texts 0 I Ms) Z W) : RefinesFrom (fun f as m => Z f as m ∧ Promised on rs (r.texts 0 I Ms) f) W I (r.last I Ms) := by
  refine (h.sound hw W (under_mixed p fun j r A B hj => g j (Nat.zero_add j ▸ hj) r A B)).fewer fun f as m q => ⟨q.1, fun i => ?_⟩
  obtain ⟨j, r', A, B, h1, h2, h3, h4, h5⟩ := inner_mixed p i
  rw [q.2 j (Nat.zero_add j ▸ h1) r' A B h2 h3 h4] at h5
  cases h5

theorem mixed_sound {wf : Module → Except Why Unit} (hw : Sound wf) {ss : List Stage} (p : ∀ s ∈ ss, s.Plain) {rs : List Stage}
    {on : List Nat} {ts : List ByteArray} {r : Report} (h : run wf (Gate.mixed on 0 ss rs) ts = .ok r) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on rs (r.texts 0 I Ms) Z W →
      RefinesFrom (fun f as m => Z f as m ∧ Promised on rs (r.texts 0 I Ms) f) W I (r.last I Ms) := by
  obtain ⟨I, Ms, h1, h2⟩ := checked h
  exact ⟨I, Ms, h1, fun _ _ g => h2.mixed p hw g⟩

theorem mixed_whole {wf : Module → Except Why Unit} (hw : Sound wf) {ss : List Stage} (p : ∀ s ∈ ss, s.Plain) {rs : List Stage}
    {on : List Nat} {ts : List ByteArray} {r : Report} (h : run wf (Gate.mixed on 0 ss rs) ts = .ok r) (hr : r.refused = []) :
    ∃ I Ms, Read.texts ts = .ok (I :: Ms) ∧ ∀ Z W, Assumed on rs (I :: Ms) Z W →
      RefinesFrom (fun f as m => Z f as m ∧ Promised on rs (I :: Ms) f) W I ((I :: Ms).getLast (by simp)) := by
  obtain ⟨I, Ms, h1, h2⟩ := mixed_sound hw p h
  refine ⟨I, Ms, h1, fun Z W g => ?_⟩
  have := h2 Z W (Report.texts_none hr 0 I Ms ▸ g)
  rwa [Report.last_none hr, Report.texts_none hr] at this

def told (wf : Module → Except Why Unit) (ss : List Stage) : List Module → Except Why Found
  | [] => .error (.text 1 "no text")
  | I :: Ms => settle wf 63 limit ss I Ms

theorem run_told {wf : Module → Except Why Unit} {ss : List Stage} {ts : List ByteArray} {Ms : List Module} {x : Found}
    (h : Read.texts ts = .ok Ms) (k : told wf ss Ms = .ok x) : run wf ss ts = .ok x.report := by
  unfold run full
  rw [h]
  cases Ms with
  | nil => cases k
  | cons I Ms =>
    dsimp only [told] at k ⊢
    rw [k]

def helped (ss rs : List Stage) (on : List Nat) (x : Found) : List Nat :=
  (x.report.refused.filterMap fun r =>
    if r.stage ∈ on then none else match ss[r.stage]?, rs[r.stage]?, x.pairs[r.stage]? with
      | some p, some s, some (A, B) =>
        if (s.check A B r.fn).toOption.isSome && (p.check A B r.fn).toOption.isNone then some r.stage else none
      | _, _, _ => none).eraseDups

def widened (wf : Module → Except Why Unit) (ss rs : List Stage) (Ms : List Module) :
    Nat → List Nat → Except Why (List Nat × Found)
  | 0, _ => .error .limit
  | n + 1, on => match told wf (mixed on 0 ss rs) Ms with
    | .error w => .error w
    | .ok x => match helped ss rs on x with
      | [] => .ok (on, x)
      | more => widened wf ss rs Ms n (on ++ more)

theorem widened_told {wf : Module → Except Why Unit} {ss rs : List Stage} {Ms : List Module} :
    ∀ {n : Nat} {on on' : List Nat} {x : Found}, widened wf ss rs Ms n on = .ok (on', x) → told wf (mixed on' 0 ss rs) Ms = .ok x
  | 0, _, _, _, h => by cases h
  | n + 1, on, on', x, h => by
    unfold widened at h
    split at h
    · cases h
    · rename_i y hy
      split at h
      · cases h; exact hy
      · exact widened_told h

theorem widened_run {wf : Module → Except Why Unit} {ss rs : List Stage} {ts : List ByteArray} {Ms : List Module}
    (h : Read.texts ts = .ok Ms) {n : Nat} {on on' : List Nat} {x : Found} (k : widened wf ss rs Ms n on = .ok (on', x)) :
    run wf (mixed on' 0 ss rs) ts = .ok x.report := run_told h (widened_told k)

structure Leaning where
  fn : FnId
  on : List String
  own : Bool

def leansAt (r : Stage) (A B : Module) (f : FnId) : Option Leaning :=
  if (B.fn? f).isNone then none else
  let l : Leaning := ⟨f, (r.given A B f).map (·.name), r.inner A B f⟩
  if !l.on.isEmpty || l.own then some l else none

def leans (step : Nat) (r : Stage) (A B : Module) : List Leaning :=
  (((List.range (B.fns.size / (step + 1) + 1)).map fun k => Task.spawn fun _ =>
    (List.range (step + 1)).filterMap fun j => leansAt r A B (k * (step + 1) + j)).map Task.get).flatten

def leansOf (rs : List Stage) (on : List Nat) (x : Found) : List (Nat × Leaning) :=
  let Ms := (x.report.texts 0 (x.read.headD nothing) x.read.tail).toArray
  on.flatMap fun k => match rs[k]?, Ms[k]?, Ms[k + 1]? with
    | some r, some A, some B => (leans 63 r A B).map (k, ·)
    | _, _, _ => []

end Ir.Gate
