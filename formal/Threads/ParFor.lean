import Threads.Chunks
import Threads.Races

open Model

namespace Threads

section ParFor

inductive Worker (τ : Type) where
  | claim
  | loop (k stop : Nat)
  | body (k stop : Nat) (t : τ)
  | stopped

structure PState (τ σ : Type) where
  state : σ
  value : Nat
  workers : List (Worker τ)

variable {τ σ : Type} [Program τ σ]

inductive PStep (lo hi ch : Nat) (body : Nat → τ) : PState τ σ → PState τ σ → Prop
  | claim {s : PState τ σ} {i : Nat} : s.workers[i]? = some .claim → s.value < chunks (hi - lo) ch →
      PStep lo hi ch body s { s with value := s.value + 1, workers := s.workers.set i (.loop (chunkLo lo ch s.value) (chunkHi lo hi ch s.value)) }
  | stop {s : PState τ σ} {i : Nat} : s.workers[i]? = some .claim → ¬ s.value < chunks (hi - lo) ch →
      PStep lo hi ch body s { s with value := s.value + 1, workers := s.workers.set i .stopped }
  | enter {s : PState τ σ} {i k stop : Nat} : s.workers[i]? = some (.loop k stop) → k < stop →
      PStep lo hi ch body s { s with workers := s.workers.set i (.body k stop (body k)) }
  | again {s : PState τ σ} {i k stop : Nat} : s.workers[i]? = some (.loop k stop) → ¬ k < stop →
      PStep lo hi ch body s { s with workers := s.workers.set i .claim }
  | leave {s : PState τ σ} {i k stop : Nat} : s.workers[i]? = some (.body k stop Program.over) →
      PStep lo hi ch body s { s with workers := s.workers.set i (.loop (k + 1) stop) }
  | move {s : PState τ σ} {i k stop : Nat} {t t' : τ} {m' : σ} : s.workers[i]? = some (.body k stop t) →
      Program.move (k - lo) t s.state t' m' →
      PStep lo hi ch body s { s with state := m', workers := s.workers.set i (.body k stop t') }

inductive PSteps (lo hi ch : Nat) (body : Nat → τ) : PState τ σ → PState τ σ → Prop
  | refl {s} : PSteps lo hi ch body s s
  | step {s t u} : PSteps lo hi ch body s t → PStep lo hi ch body t u → PSteps lo hi ch body s u

def PState.start (m : σ) (workers : Nat) : PState τ σ := ⟨m, 0, List.replicate workers .claim⟩

def PState.over (s : PState τ σ) : Prop := ∀ w ∈ s.workers, w = .stopped

def wnext : Worker τ → Option (Ptr × Kind)
  | .body _ _ t => Program.next t
  | _ => none

def PRacy (ws : List (Worker τ)) : Prop := ∃ (i j : Nat) (t u : Worker τ) (p q : Ptr) (k l : Kind), i ≠ j ∧
  ws[i]? = some t ∧ ws[j]? = some u ∧ wnext t = some (p, k) ∧ wnext u = some (q, l) ∧
  p.block = q.block ∧ p.off = q.off ∧ (k = .write ∨ l = .write)

structure Bodies (m : Mem) (lo hi : Nat) (body : Nat → Thread) (lease : Nat → Lease) : Prop where
  stays : ∀ k, lo ≤ k → k < hi → Stays (lease k) (body k) m.valAt
  ready : ∀ k, lo ≤ k → k < hi → ∀ r ∈ (lease k).own, r.Ready m
  shown : ∀ k, lo ≤ k → k < hi → ∀ r ∈ (lease k).seen, r.Shown m
  within : ∀ k, lo ≤ k → k < hi → (lease k).own.Pairwise Region.apart
  apart : ∀ j k, lo ≤ j → j < k → k < hi → ∀ r ∈ (lease j).own, ∀ s ∈ (lease k).own, r.apart s
  aside : ∀ j k, lo ≤ j → j < hi → lo ≤ k → k < hi → ∀ r ∈ (lease j).own, ∀ s ∈ (lease k).seen, r.apart s

def indices (lo hi : Nat) : List Nat := List.range' lo (hi - lo)

theorem mem_indices {lo hi k : Nat} : k ∈ indices lo hi ↔ lo ≤ k ∧ k < hi := by
  unfold indices
  rw [List.mem_range'_1]
  omega

theorem indices_at {lo hi i : Nat} (h : i < hi - lo) : (indices lo hi)[i]? = some (lo + i) := by
  unfold indices
  rw [List.getElem?_range' h]
  simp

theorem indices_map_at {α : Type} {f : Nat → α} {lo hi k : Nat} (h1 : lo ≤ k) (h2 : k < hi) :
    ((indices lo hi).map f)[k - lo]? = some (f k) := by
  rw [List.getElem?_map, indices_at (by omega)]
  simp only [Option.map_some, Option.some.injEq]
  congr 1
  omega

theorem indices_length {lo hi : Nat} : (indices lo hi).length = hi - lo := by simp [indices]

theorem mem_owned_map {lo hi : Nat} {lease : Nat → Lease} {r : Region} (h : r ∈ owned ((indices lo hi).map lease)) :
    ∃ k, lo ≤ k ∧ k < hi ∧ r ∈ (lease k).own := by
  obtain ⟨_, hl, hr⟩ := mem_owned.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact ⟨k, (mem_indices.mp hk).1, (mem_indices.mp hk).2, hr⟩

theorem mem_viewed_map {lo hi : Nat} {lease : Nat → Lease} {r : Region} (h : r ∈ viewed ((indices lo hi).map lease)) :
    ∃ k, lo ≤ k ∧ k < hi ∧ r ∈ (lease k).seen := by
  obtain ⟨_, hl, hr⟩ := mem_viewed.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact ⟨k, (mem_indices.mp hk).1, (mem_indices.mp hk).2, hr⟩

theorem owned_map_apart {lo hi : Nat} {lease : Nat → Lease} (h : ∀ k, lo ≤ k → k < hi → (lease k).own.Pairwise Region.apart)
    (h' : ∀ j k, lo ≤ j → j < k → k < hi → ∀ r ∈ (lease j).own, ∀ s ∈ (lease k).own, r.apart s) :
    (owned ((indices lo hi).map lease)).Pairwise Region.apart := by
  unfold owned
  rw [List.pairwise_flatten, List.map_map, List.pairwise_map]
  refine ⟨fun P hP => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hP
    exact h k (mem_indices.mp hk).1 (mem_indices.mp hk).2
  · have hlt : (indices lo hi).Pairwise (· < ·) := List.pairwise_lt_range'
    refine hlt.imp_of_mem ?_
    intro j k hj hk hjk
    exact h' j k (mem_indices.mp hj).1 hjk (mem_indices.mp hk).2

theorem Bodies.split {m : Mem} {lo hi : Nat} {body : Nat → Thread} {lease : Nat → Lease} (h : Bodies m lo hi body lease) :
    Split m ((indices lo hi).map body) ((indices lo hi).map lease) := by
  refine ⟨by simp, ?_, ?_, ?_, owned_map_apart h.within h.apart, ?_⟩
  · intro i t l ht hl
    rw [List.getElem?_map] at ht hl
    cases hk : (indices lo hi)[i]? with
    | none => rw [hk] at ht; cases ht
    | some k =>
      rw [hk] at ht hl; cases ht; cases hl
      have := mem_indices.mp (mem_of_at hk)
      exact h.stays k this.1 this.2
  · intro r hr
    obtain ⟨k, h1, h2, h3⟩ := mem_owned_map hr
    exact h.ready k h1 h2 r h3
  · intro r hr
    obtain ⟨k, h1, h2, h3⟩ := mem_viewed_map hr
    exact h.shown k h1 h2 r h3
  · intro r hr s hs
    obtain ⟨j, h1, h2, h3⟩ := mem_owned_map hr
    obtain ⟨k, h4, h5, h6⟩ := mem_viewed_map hs
    exact h.aside j k h1 h2 h4 h5 r h3 s h6

def Worker.mine : Worker τ → Nat → Prop
  | .loop k stop, j => k ≤ j ∧ j < stop
  | .body k stop _, j => k ≤ j ∧ j < stop
  | _, _ => False

def Worker.stage (body : Nat → τ) : Worker τ → Nat → τ
  | .body k _ t, j => if j = k then t else body j
  | _, j => body j

structure Sim (lo hi ch : Nat) (body : Nat → τ) (s : PState τ σ) (ts : List τ) : Prop where
  len : ts.length = hi - lo
  inside : ∀ (i : Nat) (w : Worker τ) (j : Nat), s.workers[i]? = some w → w.mine j → lo ≤ j ∧ j < hi ∧ j < chunkLo lo ch s.value
  alone : ∀ (i i' : Nat) (w w' : Worker τ) (j : Nat), s.workers[i]? = some w → s.workers[i']? = some w' → w.mine j → w'.mine j → i = i'
  mine : ∀ (i : Nat) (w : Worker τ) (j : Nat), s.workers[i]? = some w → w.mine j → ts[j - lo]? = some (w.stage body j)
  later : ∀ j, chunkLo lo ch s.value ≤ j → j < hi → ts[j - lo]? = some (body j)
  gone : ∀ j, lo ≤ j → j < hi → j < chunkLo lo ch s.value →
    (∀ (i : Nat) (w : Worker τ), s.workers[i]? = some w → ¬ w.mine j) → ts[j - lo]? = some Program.over
  valid : ∀ (i k stop : Nat) (t : τ), s.workers[i]? = some (.body k stop t) → k < stop
  past : ∀ i : Nat, s.workers[i]? = some .stopped → hi ≤ chunkLo lo ch s.value

theorem Sim.start {lo hi ch : Nat} {body : Nat → τ} {m : σ} {workers : Nat} :
    Sim lo hi ch body (.start m workers) ((indices lo hi).map body) := by
  have hc : ∀ {i : Nat} {w : Worker τ}, (PState.start m workers : PState τ σ).workers[i]? = some w → w = .claim := by
    intro i w h
    exact List.eq_of_mem_replicate (mem_of_at h)
  refine ⟨by simp [indices_length], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i w j h hm; rw [hc h] at hm; exact hm.elim
  · intro i i' w w' j h _ hm; rw [hc h] at hm; exact hm.elim
  · intro i w j h hm; rw [hc h] at hm; exact hm.elim
  · intro j h1 h2
    simp only [PState.start, chunkLo] at h1
    exact indices_map_at (by omega) h2
  · intro j h1 _ h3
    simp only [PState.start, chunkLo] at h3
    omega
  · intro i k stop t h; cases hc h
  · intro i h; cases hc h

theorem Sim.swap {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts) {i : Nat}
    {w w' : Worker τ} (hw : s.workers[i]? = some w) (hsub : ∀ j, w'.mine j → w.mine j ∧ w'.stage body j = w.stage body j)
    (hout : ∀ j, w.mine j → ¬ w'.mine j → ts[j - lo]? = some Program.over) (hval : ∀ k stop t, w' = .body k stop t → k < stop)
    {value : Nat} (hv : s.value ≤ value) (hpast : value = s.value ∨ hi ≤ chunkLo lo ch s.value)
    (hstop : w' = .stopped → hi ≤ chunkLo lo ch s.value) :
    Sim lo hi ch body ⟨s.state, value, s.workers.set i w'⟩ ts := by
  have hle := chunkLo_mono (lo := lo) (ch := ch) hv
  refine ⟨h.len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u k hj hm
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · have := h.inside _ _ k hw (hsub k hm).1
      exact ⟨this.1, this.2.1, Nat.lt_of_lt_of_le this.2.2 hle⟩
    · have := h.inside _ _ k hj hm
      exact ⟨this.1, this.2.1, Nat.lt_of_lt_of_le this.2.2 hle⟩
  · intro j j' u u' k hj hj' hm hm'
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;> rcases set_at hw hj' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rfl
    · exact h.alone _ _ _ _ k hw h2 (hsub k hm).1 hm'
    · exact h.alone _ _ _ _ k h1 hw hm (hsub k hm').1
    · exact h.alone _ _ _ _ k h1 h2 hm hm'
  · intro j u k hj hm
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · rw [(hsub k hm).2]; exact h.mine _ _ k hw (hsub k hm).1
    · exact h.mine _ _ k hj hm
  · intro j h1 h2
    exact h.later j (Nat.le_trans hle h1) h2
  · intro j h1 h2 h3 h4
    have h3' : j < chunkLo lo ch s.value := by
      rcases hpast with e | e
      · rw [e] at h3; exact h3
      · omega
    by_cases hm : w.mine j
    · exact hout j hm (h4 i w' (set_at_self hw))
    · refine h.gone j h1 h2 h3' (fun i' u hu => ?_)
      by_cases e : i' = i
      · subst e; rw [hw] at hu; cases hu; exact hm
      · exact h4 i' u ((set_at_other e).trans hu)
  · intro j k stop t hj
    rcases set_at hw hj with ⟨_, e⟩ | ⟨_, hj⟩
    · exact hval k stop t e.symm
    · exact h.valid j k stop t hj
  · intro j hj
    rcases set_at hw hj with ⟨_, e⟩ | ⟨_, hj⟩
    · exact Nat.le_trans (hstop e.symm) hle
    · exact Nat.le_trans (h.past j hj) hle

theorem Sim.claim {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts) {i : Nat}
    (hlt : lo < hi) (hc : 0 < ch) (hw : s.workers[i]? = some .claim) (hv : s.value < chunks (hi - lo) ch) :
    Sim lo hi ch body ⟨s.state, s.value + 1, s.workers.set i (.loop (chunkLo lo ch s.value) (chunkHi lo hi ch s.value))⟩ ts := by
  have hlo : lo ≤ chunkLo lo ch s.value := Nat.le_add_right _ _
  have hhi := chunkHi_le hlt hc hv
  have hnext : chunkHi lo hi ch s.value ≤ chunkLo lo ch (s.value + 1) := chunkHi_succ
  have hstep : chunkLo lo ch (s.value + 1) = chunkLo lo ch s.value + ch := chunkLo_succ
  refine ⟨h.len, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u k hj hm
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · have hm' : chunkLo lo ch s.value ≤ k ∧ k < chunkHi lo hi ch s.value := hm
      show lo ≤ k ∧ k < hi ∧ k < chunkLo lo ch (s.value + 1)
      omega
    · have := h.inside _ _ k hj hm
      show lo ≤ k ∧ k < hi ∧ k < chunkLo lo ch (s.value + 1)
      omega
  · intro j j' u u' k hj hj' hm hm'
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;> rcases set_at hw hj' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rfl
    · have h3 := (h.inside _ _ k h2 hm').2.2
      have h4 : chunkLo lo ch s.value ≤ k := hm.1
      omega
    · have h3 := (h.inside _ _ k h1 hm).2.2
      have h4 : chunkLo lo ch s.value ≤ k := hm'.1
      omega
    · exact h.alone _ _ _ _ k h1 h2 hm hm'
  · intro j u k hj hm
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · exact h.later k hm.1 (Nat.lt_of_lt_of_le hm.2 hhi)
    · exact h.mine _ _ k hj hm
  · intro j h1 h2
    have h1' : chunkLo lo ch (s.value + 1) ≤ j := h1
    exact h.later j (by omega) h2
  · intro j h1 h2 h3 h4
    have h3' : j < chunkLo lo ch (s.value + 1) := h3
    have hnot := h4 i _ (set_at_self hw)
    by_cases hb : j < chunkLo lo ch s.value
    · refine h.gone j h1 h2 hb (fun i' u hu => ?_)
      by_cases e : i' = i
      · subst e; rw [hw] at hu; cases hu; exact id
      · exact h4 i' u ((set_at_other e).trans hu)
    · refine absurd (show chunkLo lo ch s.value ≤ j ∧ j < chunkHi lo hi ch s.value from ⟨by omega, ?_⟩) hnot
      unfold chunkHi
      split <;> omega
  · intro j k stop t hj
    rcases set_at hw hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
    · exact h.valid j k stop t hj
  · intro j hj
    rcases set_at hw hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
    · have := h.past j hj
      show hi ≤ chunkLo lo ch (s.value + 1)
      omega

theorem Sim.move {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts) {i k stop : Nat}
    {t t' : τ} {m' : σ} (hw : s.workers[i]? = some (.body k stop t)) :
    Sim lo hi ch body ⟨m', s.value, s.workers.set i (.body k stop t')⟩ (ts.set (k - lo) t') := by
  have hk : k ≤ k ∧ k < stop := ⟨Nat.le_refl _, h.valid i k stop t hw⟩
  have hin := h.inside i _ k hw hk
  have hat := h.mine i _ k hw hk
  refine ⟨by simp [h.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j u n hj hm
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
    · exact h.inside _ _ n hw hm
    · exact h.inside _ _ n hj hm
  · intro j j' u u' n hj hj' hm hm'
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨_, h1⟩ <;> rcases set_at hw hj' with ⟨rfl, rfl⟩ | ⟨_, h2⟩
    · rfl
    · exact h.alone _ _ _ _ n hw h2 hm hm'
    · exact h.alone _ _ _ _ n h1 hw hm hm'
    · exact h.alone _ _ _ _ n h1 h2 hm hm'
  · intro j u n hj hm
    rcases set_at hw hj with ⟨rfl, rfl⟩ | ⟨hne, h1⟩
    · by_cases e : n = k
      · subst e
        rw [set_at_self hat]
        simp [Worker.stage]
      · have := (h.inside _ _ n hw hm).1
        rw [set_at_other (by omega), h.mine _ _ n hw hm]
        simp [Worker.stage, e]
    · have e : n ≠ k := fun e => hne (h.alone _ _ _ _ k h1 hw (e ▸ hm) hk)
      have := (h.inside _ _ n h1 hm).1
      rw [set_at_other (by omega)]
      exact h.mine _ _ n h1 hm
  · intro j h1 h2
    have h1' : chunkLo lo ch s.value ≤ j := h1
    have : lo ≤ chunkLo lo ch s.value := Nat.le_add_right _ _
    rw [set_at_other (by omega)]
    exact h.later j h1 h2
  · intro j h1 h2 h3 h4
    have hnot := h4 i _ (set_at_self hw)
    have e : j ≠ k := fun e => hnot (by subst e; exact hk)
    rw [set_at_other (by omega)]
    refine h.gone j h1 h2 h3 (fun i' u hu => ?_)
    by_cases e : i' = i
    · subst e; rw [hw] at hu; cases hu; exact hnot
    · exact h4 i' u ((set_at_other e).trans hu)
  · intro j k' stop' t'' hj
    rcases set_at hw hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e; exact hk.2
    · exact h.valid j k' stop' t'' hj
  · intro j hj
    rcases set_at hw hj with ⟨_, e⟩ | ⟨_, hj⟩
    · cases e
    · exact h.past j hj

theorem Sim.step {lo hi ch : Nat} {body : Nat → τ} {s s' : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts)
    (hlt : lo < hi) (hc : 0 < ch) (hr : PStep lo hi ch body s s') :
    ∃ ts', Turns s.state ts s'.state ts' ∧ Sim lo hi ch body s' ts' := by
  cases hr with
  | claim hw hv => exact ⟨ts, .refl, h.claim hlt hc hw hv⟩
  | stop hw hv =>
    have hp : hi ≤ chunkLo lo ch s.value := Nat.le_trans (chunkLo_past hc) (chunkLo_mono (Nat.le_of_not_lt hv))
    exact ⟨ts, .refl, h.swap (w' := .stopped) hw (fun _ hm => False.elim hm) (fun _ hm => False.elim hm) (fun _ _ _ e => by cases e) (Nat.le_succ _)
      (.inr hp) (fun _ => hp)⟩
  | @enter _ k stop hw hk =>
    refine ⟨ts, .refl, h.swap (w' := .body k stop (body k)) hw (fun j hm => ⟨hm, ?_⟩) (fun _ hm hn => absurd hm hn) (fun _ _ _ e => by cases e; exact hk)
      (Nat.le_refl _) (.inl rfl) (fun e => by cases e)⟩
    unfold Worker.stage
    simp only
    split
    · rename_i e; rw [e]
    · rfl
  | again hw hk =>
    exact ⟨ts, .refl, h.swap (w' := .claim) hw (fun _ hm => False.elim hm) (fun j hm _ => absurd (Nat.lt_of_le_of_lt hm.1 hm.2) hk)
      (fun _ _ _ e => by cases e) (Nat.le_refl _) (.inl rfl) (fun e => by cases e)⟩
  | @leave _ k stop hw =>
    refine ⟨ts, .refl, h.swap (w' := .loop (k + 1) stop) hw (fun j hm => ?_) (fun j hm hn => ?_) (fun _ _ _ e => by cases e) (Nat.le_refl _) (.inl rfl)
      (fun e => by cases e)⟩
    · have hm' : k + 1 ≤ j ∧ j < stop := hm
      refine ⟨⟨by omega, hm'.2⟩, ?_⟩
      have : j ≠ k := by omega
      simp [Worker.stage, this]
    · have hm' : k ≤ j ∧ j < stop := hm
      have e : j = k := by
        rcases Nat.lt_or_ge k j with g | g
        · exact absurd ⟨g, hm'.2⟩ hn
        · omega
      rw [h.mine _ _ j hw hm]
      simp [Worker.stage, e]
  | move hw hm =>
    have hat := h.mine _ _ _ hw ⟨Nat.le_refl _, h.valid _ _ _ _ hw⟩
    simp only [Worker.stage, ite_true] at hat
    exact ⟨_, .step .refl (.go hat hm), h.move hw⟩

theorem par_for_simulated {lo hi ch workers : Nat} {body : Nat → τ} {m : σ} {s : PState τ σ} (hlt : lo < hi) (hc : 0 < ch)
    (hr : PSteps lo hi ch body (.start m workers) s) :
    ∃ ts, Turns m ((indices lo hi).map body) s.state ts ∧ Sim lo hi ch body s ts := by
  induction hr with
  | refl => exact ⟨_, .refl, .start⟩
  | step _ hs ih =>
    obtain ⟨ts, h1, h2⟩ := ih
    obtain ⟨ts', h3, h4⟩ := h2.step hlt hc hs
    exact ⟨ts', h1.trans h3, h4⟩

theorem Sim.races {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts)
    (hr : PRacy s.workers) : Racy ts := by
  obtain ⟨i, j, t, u, p, q, k, l, hne, hi', hj', hp, hq, hrest⟩ := hr
  have hat : ∀ {i : Nat} {w : Worker τ} {p : Ptr} {k : Kind}, s.workers[i]? = some w → wnext w = some (p, k) →
      ∃ n t, w.mine n ∧ ts[n - lo]? = some t ∧ Program.next t = some (p, k) ∧ lo ≤ n := by
    intro i w p k hw hn
    cases w with
    | body n stop t =>
      have hm : (Worker.body n stop t).mine n := ⟨Nat.le_refl _, h.valid _ _ _ _ hw⟩
      have := h.mine _ _ n hw hm
      simp only [Worker.stage, ite_true] at this
      exact ⟨n, t, hm, this, hn, (h.inside _ _ n hw hm).1⟩
    | _ => cases hn
  obtain ⟨n, t', hm, hn, hp', hl⟩ := hat hi' hp
  obtain ⟨n', u', hm', hn', hq', hl'⟩ := hat hj' hq
  refine ⟨n - lo, n' - lo, t', u', p, q, k, l, fun e => ?_, hn, hn', hp', hq', hrest⟩
  have : n = n' := by omega
  subst this
  exact hne (h.alone _ _ _ _ n hi' hj' hm hm')

theorem Sim.at_body {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts) {i k stop : Nat} {t : τ}
    (hw : s.workers[i]? = some (.body k stop t)) : ts[k - lo]? = some t := by
  have hat := h.mine _ _ _ hw ⟨Nat.le_refl _, h.valid _ _ _ _ hw⟩
  simpa only [Worker.stage, ite_true] using hat

theorem worker_goes {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {i : Nat} {w : Worker τ} (hw : s.workers[i]? = some w)
    (hn : w ≠ .stopped) (hgo : ∀ k stop t, w = .body k stop t → t = Program.over ∨ ∃ t' m', Program.move (k - lo) t s.state t' m') :
    ∃ s', PStep lo hi ch body s s' ∧ ∀ j, j ≠ i → s'.workers[j]? = s.workers[j]? := by
  cases w with
  | claim =>
    by_cases hv : s.value < chunks (hi - lo) ch
    · exact ⟨_, .claim hw hv, fun j hj => set_at_other hj⟩
    · exact ⟨_, .stop hw hv, fun j hj => set_at_other hj⟩
  | loop k stop =>
    by_cases hk : k < stop
    · exact ⟨_, .enter hw hk, fun j hj => set_at_other hj⟩
    · exact ⟨_, .again hw hk, fun j hj => set_at_other hj⟩
  | stopped => exact absurd rfl hn
  | body k stop t =>
    rcases hgo k stop t rfl with rfl | ⟨t', m', hm⟩
    · exact ⟨_, .leave hw, fun j hj => set_at_other hj⟩
    · exact ⟨_, .move hw hm, fun j hj => set_at_other hj⟩

theorem par_for_never_races {lo hi ch workers : Nat} {body : Nat → Thread} {lease : Nat → Lease} {m : Mem} {s : PState Thread Mem}
    (h : Bodies m lo hi body lease) (hlt : lo < hi) (hc : 0 < ch) (hr : PSteps lo hi ch body (.start m workers) s) : ¬ PRacy s.workers := by
  obtain ⟨ts, h1, h2⟩ := par_for_simulated hlt hc hr
  exact fun hp => split_never_races h.split h1 (h2.races hp)

theorem par_for_never_fails {lo hi ch workers : Nat} {body : Nat → Thread} {lease : Nat → Lease} {m : Mem} {s : PState Thread Mem}
    (h : Bodies m lo hi body lease) (hlt : lo < hi) (hc : 0 < ch) (hr : PSteps lo hi ch body (.start m workers) s) {i : Nat}
    {w : Worker Thread} (hw : s.workers[i]? = some w) (hn : w ≠ .stopped) :
    ∃ s', PStep lo hi ch body s s' ∧ ∀ j, j ≠ i → s'.workers[j]? = s.workers[j]? := by
  obtain ⟨ts, h1, h2⟩ := par_for_simulated hlt hc hr
  refine worker_goes hw hn (fun k stop t e => ?_)
  subst e
  by_cases hd : t = .done
  · exact .inl hd
  · exact .inr ((h.split.turns h1).goes (h2.at_body hw) hd)

theorem Sim.finished {lo hi ch : Nat} {body : Nat → τ} {s : PState τ σ} {ts : List τ} (h : Sim lo hi ch body s ts)
    (hw : 0 < s.workers.length) (ho : s.over) : Finished ts := by
  have hstop : ∀ {i : Nat} {w : Worker τ}, s.workers[i]? = some w → w = .stopped := fun hi => ho _ (mem_of_at hi)
  have hfirst : s.workers[0]? = some .stopped := by
    have := List.getElem?_eq_getElem hw
    rw [this, hstop this]
  have hp := h.past 0 hfirst
  intro t ht
  obtain ⟨i, hi'⟩ := at_of_mem ht
  have hl := (List.getElem?_eq_some_iff.mp hi').1
  rw [h.len] at hl
  have := h.gone (lo + i) (by omega) (by omega) (by omega) (fun i' w hw hm => by rw [hstop hw] at hm; exact hm)
  rw [show lo + i - lo = i by omega, hi'] at this
  exact Option.some.inj this

theorem workers_kept {lo hi ch : Nat} {body : Nat → τ} {s s' : PState τ σ} (hr : PSteps lo hi ch body s s') :
    s'.workers.length = s.workers.length := by
  induction hr with
  | refl => rfl
  | step _ hs ih => rw [← ih]; cases hs <;> simp

def sequential (body : Nat → Thread) (ks : List Nat) (f : Vals) : Vals := ks.foldl (fun f k => solo (body k) f) f

theorem sequential_at {body : Nat → Thread} {lease : Nat → Lease} {b o : Nat} : ∀ {ks : List Nat} {f : Vals},
    (∀ k ∈ ks, Stays (lease k) (body k) f) →
    ks.Pairwise (fun j k => ∀ b o, (lease j).own.holds b o → ¬ ((lease k).own.holds b o ∨ (lease k).seen.holds b o)) →
    ((∀ k ∈ ks, ¬ (lease k).own.holds b o) → sequential body ks f b o = f b o) ∧
      ∀ k ∈ ks, (∀ j ∈ ks, (lease j).own.holds b o → ¬ (lease k).seen.holds b o) → (lease k).own.holds b o → sequential body ks f b o = solo (body k) f b o
  | [], _, _, _ => ⟨fun _ => rfl, fun _ hk => by cases hk⟩
  | k₀ :: ks, f, hu, hp => by
    obtain ⟨hp₀, hp'⟩ := List.pairwise_cons.mp hp
    have h₀ := hu k₀ List.mem_cons_self
    have hsame : ∀ k ∈ ks, ∀ b o, (lease k).own.holds b o ∨ (lease k).seen.holds b o → f b o = solo (body k₀) f b o :=
      fun k hk b o hh => (solo_aside (fun h => hp₀ k hk b o h hh) h₀).symm
    have hu' : ∀ k ∈ ks, Stays (lease k) (body k) (solo (body k₀) f) :=
      fun k hk => stays_agree (hu k (List.mem_cons_of_mem _ hk)) (hsame k hk)
    obtain ⟨h1, h2⟩ := sequential_at (b := b) (o := o) hu' hp'
    refine ⟨fun hn => ?_, fun k hk hs hh => ?_⟩
    · exact (h1 (fun k hk => hn k (List.mem_cons_of_mem _ hk))).trans (solo_aside (hn k₀ List.mem_cons_self) h₀)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact h1 (fun j hj hj' => hp₀ j hj b o hh (.inl hj'))
      · refine (h2 k hk (fun j hj => hs j (List.mem_cons_of_mem _ hj)) hh).trans ?_
        exact (solo_agree (hu k (List.mem_cons_of_mem _ hk)) (hsame k hk) b o (.inl hh)).symm

theorem par_for_result {lo hi ch workers : Nat} {body : Nat → Thread} {lease : Nat → Lease} {m : Mem} {s : PState Thread Mem}
    (h : Bodies m lo hi body lease) (hlt : lo < hi) (hc : 0 < ch) (hw : 0 < workers)
    (hr : PSteps lo hi ch body (.start m workers) s) (ho : s.over) :
    (∀ k, lo ≤ k → k < hi → ∀ b o, (lease k).own.holds b o → s.state.valAt b o = solo (body k) m.valAt b o) ∧
      ∀ b o, (∀ k, lo ≤ k → k < hi → ¬ (lease k).own.holds b o) → s.state.valAt b o = m.valAt b o := by
  obtain ⟨ts, h1, h2⟩ := par_for_simulated hlt hc hr
  have hf := h2.finished (by rw [workers_kept hr]; simpa [PState.start] using hw) ho
  refine ⟨fun k h3 h4 b o hh => split_result h.split h1 hf (indices_map_at h3 h4) (indices_map_at h3 h4) hh, fun b o hn => ?_⟩
  refine turns_aside h.split h1 (fun l hl => ?_)
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  exact hn k (mem_indices.mp hk).1 (mem_indices.mp hk).2

theorem par_for_is_the_loop {lo hi ch workers : Nat} {body : Nat → Thread} {lease : Nat → Lease} {m : Mem} {s : PState Thread Mem}
    (h : Bodies m lo hi body lease) (hlt : lo < hi) (hc : 0 < ch) (hw : 0 < workers)
    (hr : PSteps lo hi ch body (.start m workers) s) (ho : s.over) :
    s.state.valAt = sequential body (indices lo hi) m.valAt := by
  obtain ⟨h1, h2⟩ := par_for_result h hlt hc hw hr ho
  have hin : ∀ {k}, k ∈ indices lo hi → lo ≤ k ∧ k < hi := mem_indices.mp
  have hside : ∀ {j k : Nat}, j ∈ indices lo hi → k ∈ indices lo hi → ∀ b o, (lease j).own.holds b o → ¬ (lease k).seen.holds b o := by
    intro j k hj hk b o ⟨r, hr, h3⟩ ⟨r', hr', h4⟩
    exact h.aside j k (hin hj).1 (hin hj).2 (hin hk).1 (hin hk).2 r hr r' hr' b o h3 h4
  have hlt' : (indices lo hi).Pairwise (· < ·) := List.pairwise_lt_range'
  funext b o
  obtain ⟨h3, h4⟩ := sequential_at (b := b) (o := o) (fun k hk => h.stays k (hin hk).1 (hin hk).2) (hlt'.imp_of_mem (by
    intro j k hj hk hjk b o h5 h6
    rcases h6 with h6 | h6
    · obtain ⟨r, hr, h5⟩ := h5
      obtain ⟨r', hr', h6⟩ := h6
      exact h.apart j k (hin hj).1 hjk (hin hk).2 r hr r' hr' b o h5 h6
    · exact hside hj hk b o h5 h6))
  by_cases hx : ∃ k ∈ indices lo hi, (lease k).own.holds b o
  · obtain ⟨k, hk, hh⟩ := hx
    rw [h1 k (hin hk).1 (hin hk).2 b o hh, h4 k hk (fun j hj => hside hj hk b o) hh]
  · rw [h3 (fun k hk hh => hx ⟨k, hk, hh⟩)]
    exact h2 b o (fun k h5 h6 hh => hx ⟨k, mem_indices.mpr ⟨h5, h6⟩, hh⟩)

theorem elements_apart {block base size j k : Nat} {t : Nat → Tag} (h : j < k) :
    (Region.mk block (base + j * size) size (t j)).apart ⟨block, base + k * size, size, t k⟩ := by
  have := Nat.mul_le_mul_right size h
  rw [Nat.succ_mul] at this
  exact apart_of (.inr (.inl (by show base + j * size + size ≤ base + k * size; omega)))

end ParFor

end Threads
