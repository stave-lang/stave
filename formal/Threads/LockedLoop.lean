import Threads.ParFor
import Threads.Share

open Model

namespace Threads

section LockedLoop

structure LockedBodies (m : Mem) (lo hi : Nat) (body : Nat → LThread) (lease : Nat → Lease) (data : Part) (inv : Vals → Prop) : Prop where
  shares : ∀ k, lo ≤ k → k < hi → Shares (lease k) data inv (body k) false m.valAt
  free : inv m.valAt
  about : About data inv
  stock : Stock m (data ++ owned ((indices lo hi).map lease)) (viewed ((indices lo hi).map lease))

theorem LockedBodies.mixed {m : Mem} {lo hi : Nat} {body : Nat → LThread} {lease : Nat → Lease} {data : Part} {inv : Vals → Prop}
    (h : LockedBodies m lo hi body lease data inv) :
    Mixed ⟨m, none, (indices lo hi).map body⟩ ((indices lo hi).map lease) data inv := by
  refine ⟨by simp, ?_, fun i hi => (by cases hi), fun _ => h.free, h.about, h.stock⟩
  intro i t l ht hl
  have ht' : ((indices lo hi).map body)[i]? = some t := ht
  rw [List.getElem?_map] at ht' hl
  cases hk : (indices lo hi)[i]? with
  | none => rw [hk] at ht'; cases ht'
  | some k =>
    rw [hk] at ht' hl; cases ht'; cases hl
    have := mem_indices.mp (mem_of_at hk)
    simpa using h.shares k this.1 this.2

def LoopState (lo hi ch : Nat) (body : Nat → LThread) (lease : Nat → Lease) (data : Part) (inv : Vals → Prop)
    (s : PState LThread Desk) (ts : List LThread) : Prop :=
  Sim lo hi ch body s ts ∧ Mixed ⟨s.state.mem, s.state.holder, ts⟩ ((indices lo hi).map lease) data inv

theorem loop_state {m : Mem} {lo hi ch workers : Nat} {body : Nat → LThread} {lease : Nat → Lease} {data : Part} {inv : Vals → Prop}
    {s : PState LThread Desk} (h : LockedBodies m lo hi body lease data inv) (hlt : lo < hi) (hc : 0 < ch)
    (hr : PSteps lo hi ch body (.start ⟨m, none⟩ workers) s) : ∃ ts, LoopState lo hi ch body lease data inv s ts := by
  obtain ⟨ts, h1, h2⟩ := par_for_simulated hlt hc hr
  exact ⟨ts, h2, h.mixed.turns (desk_turns h1)⟩

theorem locked_loop_never_races {m : Mem} {lo hi ch workers : Nat} {body : Nat → LThread} {lease : Nat → Lease} {data : Part}
    {inv : Vals → Prop} {s : PState LThread Desk} (h : LockedBodies m lo hi body lease data inv) (hlt : lo < hi) (hc : 0 < ch)
    (hr : PSteps lo hi ch body (.start ⟨m, none⟩ workers) s) : ¬ PRacy s.workers := by
  obtain ⟨ts, h1, h2⟩ := loop_state h hlt hc hr
  exact fun hp => mixed_never_races h2 .refl (h1.races hp)

def HolderWorks (lo : Nat) (s : PState LThread Desk) : Prop :=
  ∀ j, s.state.holder = some j → ∃ (i k stop : Nat) (t : LThread), s.workers[i]? = some (.body k stop t) ∧ k - lo = j

theorem HolderWorks.swap {lo : Nat} {s : PState LThread Desk} (h : HolderWorks lo s) {i value : Nat} {w w' : Worker LThread}
    (hw : s.workers[i]? = some w) (hn : ∀ k stop t, w = .body k stop t → s.state.holder ≠ some (k - lo)) :
    HolderWorks lo ⟨s.state, value, s.workers.set i w'⟩ := by
  intro j hj
  obtain ⟨i', k, stop, t, h1, h2⟩ := h j hj
  have hne : i' ≠ i := by
    rintro rfl
    rw [hw] at h1; cases h1
    exact hn _ _ _ rfl (by rw [h2]; exact hj)
  exact ⟨i', k, stop, t, (set_at_other hne).trans h1, h2⟩

theorem holder_works {m : Mem} {lo hi ch workers : Nat} {body : Nat → LThread} {lease : Nat → Lease} {data : Part} {inv : Vals → Prop}
    {s : PState LThread Desk} (h : LockedBodies m lo hi body lease data inv) (hlt : lo < hi) (hc : 0 < ch)
    (hr : PSteps lo hi ch body (.start ⟨m, none⟩ workers) s) : HolderWorks lo s := by
  induction hr with
  | refl => exact fun j hj => by cases hj
  | @step s₁ _ hr₁ hs ih =>
    obtain ⟨ts, h1, h2⟩ := loop_state h hlt hc hr₁
    cases hs with
    | claim hw _ => exact ih.swap hw (fun _ _ _ e => by cases e)
    | stop hw _ => exact ih.swap hw (fun _ _ _ e => by cases e)
    | enter hw _ => exact ih.swap hw (fun _ _ _ e => by cases e)
    | again hw _ => exact ih.swap hw (fun _ _ _ e => by cases e)
    | leave hw =>
      refine ih.swap hw (fun k stop t e hh => ?_)
      cases e
      exact (h2.holder_goes (h1.at_body hw) hh).1 rfl
    | @move i k stop t t' d' hw hm =>
      have hkept : d'.holder = s₁.state.holder → HolderWorks lo ⟨d', s₁.value, s₁.workers.set i (.body k stop t')⟩ := fun e j hj => by
        obtain ⟨i', k', stop', u, h3, h4⟩ := ih j (e.symm.trans hj)
        by_cases hi : i' = i
        · subst hi
          rw [hw] at h3; cases h3
          exact ⟨i', k, stop, t', set_at_self hw, h4⟩
        · exact ⟨i', k', stop', u, (set_at_other hi).trans h3, h4⟩
      cases hm with
      | lock _ => exact fun j hj => ⟨i, k, stop, t', set_at_self hw, Option.some.inj hj⟩
      | unlock _ => exact fun j hj => by cases hj
      | read _ => exact hkept rfl
      | write _ => exact hkept rfl

theorem locked_loop_never_stuck {m : Mem} {lo hi ch workers : Nat} {body : Nat → LThread} {lease : Nat → Lease} {data : Part}
    {inv : Vals → Prop} {s : PState LThread Desk} (h : LockedBodies m lo hi body lease data inv) (hlt : lo < hi) (hc : 0 < ch)
    (hr : PSteps lo hi ch body (.start ⟨m, none⟩ workers) s) (hn : ¬ s.over) : ∃ s', PStep lo hi ch body s s' := by
  obtain ⟨ts, h1, h2⟩ := loop_state h hlt hc hr
  cases hh : s.state.holder with
  | some j =>
    obtain ⟨i, k, stop, t, hw, rfl⟩ := holder_works h hlt hc hr j hh
    obtain ⟨t', d', hm⟩ := (h2.holder_goes (h1.at_body hw) hh).2
    exact ⟨_, .move hw hm⟩
  | none =>
    obtain ⟨w, hw⟩ := Classical.not_forall.mp hn
    obtain ⟨hw, hne⟩ := Classical.not_imp.mp hw
    obtain ⟨i, hat⟩ := at_of_mem hw
    obtain ⟨s', hs, _⟩ := worker_goes (lo := lo) (hi := hi) (ch := ch) (body := body) hat hne (fun k stop t e => by
      subst e
      by_cases hd : t = .done
      · exact .inl hd
      · exact .inr (h2.goes (h1.at_body hat) hd (fun _ => hh)))
    exact ⟨s', hs⟩

theorem locked_loop_invariant {m : Mem} {lo hi ch workers : Nat} {body : Nat → LThread} {lease : Nat → Lease} {data : Part}
    {inv : Vals → Prop} {s : PState LThread Desk} (h : LockedBodies m lo hi body lease data inv) (hlt : lo < hi) (hc : 0 < ch)
    (hr : PSteps lo hi ch body (.start ⟨m, none⟩ workers) s) (ho : s.over) : s.state.holder = none ∧ inv s.state.mem.valAt := by
  obtain ⟨ts, h1, h2⟩ := loop_state h hlt hc hr
  have hnone : s.state.holder = none := by
    cases hh : s.state.holder with
    | none => rfl
    | some j =>
      obtain ⟨i, k, stop, t, hw, _⟩ := holder_works h hlt hc hr j hh
      cases ho _ (mem_of_at hw)
  exact ⟨hnone, h2.free hnone⟩

end LockedLoop

end Threads
