import PtxThreads.Grid
import PtxThreads.Check

namespace PtxThreads.Kernel

open Ptx

variable {n : Nat}

namespace Layout

variable (Y : Layout n)

def spot (b : Nat) (sp : Space) (a : BitVec 64) : Option Spot :=
  match sp with
  | .glob => some (.glob a)
  | .shared => some (.shared b a)
  | _ => none

def foot (e : Env) (l : Fin n × Thread) : List (Spot × Bool) :=
  match touch e l.2 with
  | none => []
  | some a => (List.range a.len).filterMap fun k =>
      (spot (Y.block l.1) a.sp (a.at_ + BitVec.ofNat 64 k)).map fun x => (x, decide (a.way ≠ .rd))

theorem foot_mem {e : Env} {l : Fin n × Thread} {a : Access} {sp : Space} {x : BitVec 64} {y : Spot}
    (ht : touch e l.2 = some a) (h : Hit a sp x) (hy : spot (Y.block l.1) sp x = some y) :
    (y, decide (a.way ≠ .rd)) ∈ Y.foot e l := by
  obtain ⟨rfl, k, hk, rfl⟩ := h
  unfold foot
  rw [ht]
  exact List.mem_filterMap.2 ⟨k, List.mem_range.2 hk, by rw [hy]; rfl⟩

def runs (e : Env) : (Y.core e).Runs where
  foot := Y.foot e
  reads := by
    rintro l x h
    cases x with
    | glob a => obtain ⟨c, h1, _, h3⟩ := h; exact ⟨_, Y.foot_mem h1 h3 rfl⟩
    | shared b a => obtain ⟨rfl, c, h1, _, h3⟩ := h; exact ⟨_, Y.foot_mem h1 h3 rfl⟩
  writes := by
    rintro l x h
    cases x with
    | glob a =>
      obtain ⟨c, h1, h2, h3⟩ := h
      have := Y.foot_mem h1 h3 (y := .glob a) rfl
      rwa [show decide (c.way ≠ .rd) = true from decide_eq_true h2] at this
    | shared b a =>
      obtain ⟨rfl, c, h1, h2, h3⟩ := h
      have := Y.foot_mem h1 h3 (y := .shared (Y.block l.1) a) rfl
      rwa [show decide (c.way ≠ .rd) = true from decide_eq_true h2] at this

def start (e : Env) (t : Fin n → Thread) (m : Bytes) : (Y.core e).St :=
  ⟨Vector.ofFn fun i => some (i, t i), m, [], []⟩

def race (e : Env) (m k : Nat) (s : (Y.core e).St) : (Y.core e).St × List (Lab n) :=
  let p := Core.rounds (Y.runs e) m k s []
  (p.1, p.2.reverse)

theorem all_schedules {e : Env} {t : Fin n → Thread} {m : Bytes} {ls : List (Lab n)} {f : (Y.core e).St}
    (h : Core.replay (Y.runs e) (Y.start e t m) ls = some f)
    (hf : (List.finRange n).all (fun i => f.thr[i].isNone) = true) {ks : List (Lab n)} {c : Block (Y.core e).machine}
    (hr : Run (Y.core e).machine ⟨fun i => some (i, t i), m⟩ ks c) :
    ks.length ≤ ls.length ∧ (Final c ∨ ∃ a c', Step (Y.core e).machine c a c') ∧ (Final c → c.mem = f.mem) := by
  refine Core.replay_all (Y.runs e) h hf ?_
  have : (Y.start e t m).block = ⟨fun i => some (i, t i), m⟩ := by
    refine ext (funext fun i => ?_) rfl
    simp [Core.St.block, start]
    rfl
  rw [this]; exact hr

end Layout

end PtxThreads.Kernel
