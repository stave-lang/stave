import Threads.ParFor

open Model

namespace Threads

section Take

inductive TThread where
  | done
  | take (k : Nat) (t : TThread)
  | read (p : Ptr) (k : Nat → TThread)
  | write (p : Ptr) (v : Nat) (k : TThread)

structure Table where
  mem : Mem
  owner : Nat → Option Nat

def tnext : TThread → Option (Ptr × Kind)
  | .read p _ => some (p, .read)
  | .write p _ _ => some (p, .write)
  | _ => none

inductive TMove : Nat → TThread → Table → TThread → Table → Prop
  | take {i k t d} : d.owner k = none → TMove i (.take k t) d t ⟨d.mem, fun j => if j = k then some i else d.owner j⟩
  | read {i p k v m'} {d : Table} : d.mem.read p = some (v, m') → TMove i (.read p k) d (k v) ⟨m', d.owner⟩
  | write {i p v k m'} {d : Table} : d.mem.write p v = some m' → TMove i (.write p v k) d k ⟨m', d.owner⟩

instance : Program TThread Table := ⟨.done, tnext, TMove⟩

def Reach (parts : Part) (S : Nat → Prop) (p : Ptr) : Prop := ∃ k r, S k ∧ parts[k]? = some r ∧ r.has p

def Covers (parts : Part) (S : Nat → Prop) (b o : Nat) : Prop := ∃ k r, S k ∧ parts[k]? = some r ∧ r.holds b o

def Takes (parts seen : Part) : TThread → (Nat → Prop) → (Nat → Prop) → Vals → Prop
  | .done, _, _, _ => True
  | .take k t, mine, free, f => free k → Takes parts seen t (fun j => j = k ∨ mine j) (fun j => j ≠ k ∧ free j) f
  | .read p k, mine, free, f => (Reach parts mine p ∨ seen.has p) ∧ ∃ v, f p.block p.off = some v ∧ Takes parts seen (k v) mine free f
  | .write p v k, mine, free, f => Reach parts mine p ∧ Takes parts seen k mine free (put f p v)

structure Dealt (d : Table) (ts : List TThread) (parts seen : Part) : Prop where
  takes : ∀ (i : Nat) (t : TThread), ts[i]? = some t →
    Takes parts seen t (fun k => d.owner k = some i) (fun k => d.owner k = none) d.mem.valAt
  stock : Stock d.mem parts seen

theorem Reach.covers {parts : Part} {S : Nat → Prop} {p : Ptr} (h : Reach parts S p) : Covers parts S p.block p.off := by
  obtain ⟨k, r, h1, h2, h3⟩ := h
  exact ⟨k, r, h1, h2, h3.holds⟩

theorem Reach.has {parts : Part} {S : Nat → Prop} {p : Ptr} (h : Reach parts S p) : parts.has p := by
  obtain ⟨k, r, _, h2, h3⟩ := h
  exact ⟨r, mem_of_at h2, h3⟩

theorem takes_agree {parts seen : Part} {t : TThread} : ∀ {mine free mine' free' : Nat → Prop} {f g : Vals},
    Takes parts seen t mine free f → (∀ j, mine j → mine' j) → (∀ j, free' j → free j) →
    (∀ b o, Covers parts mine b o ∨ Covers parts free' b o ∨ seen.holds b o → f b o = g b o) → Takes parts seen t mine' free' g := by
  induction t with
  | done => exact fun _ _ _ _ => trivial
  | take k t ih =>
    intro mine free mine' free' f g h h1 h2 h3 hk
    refine ih (h (h2 k hk)) (fun j hj => hj.imp id (h1 j)) (fun j hj => ⟨hj.1, h2 j hj.2⟩) (fun b o hh => h3 b o ?_)
    rcases hh with ⟨j, r, hj | hj, hr⟩ | ⟨j, r, hj, hr⟩ | hh
    · subst hj; exact .inr (.inl ⟨j, r, hk, hr⟩)
    · exact .inl ⟨j, r, hj, hr⟩
    · exact .inr (.inl ⟨j, r, hj.2, hr⟩)
    · exact .inr (.inr hh)
  | read p k ih =>
    intro mine free mine' free' f g ⟨hp, v, hv, hk⟩ h1 h2 h3
    have hs := h3 p.block p.off (hp.imp Reach.covers (fun g => .inr g.holds))
    refine ⟨hp.imp (fun ⟨j, r, hj, hr⟩ => ⟨j, r, h1 j hj, hr⟩) id, v, hs.symm.trans hv, ih v hk h1 h2 h3⟩
  | write p v k ih =>
    intro mine free mine' free' f g ⟨⟨j, r, hj, hr⟩, hk⟩ h1 h2 h3
    exact ⟨⟨j, r, h1 j hj, hr⟩, ih hk h1 h2 (put_agree h3)⟩

theorem parts_index {parts : Part} (h : parts.Pairwise Region.apart) {i j : Nat} {r s : Region} (hi : parts[i]? = some r)
    (hj : parts[j]? = some s) {b o : Nat} (h1 : r.holds b o) (h2 : s.holds b o) : i = j := by
  refine apart_index (Ps := parts.map ([·])) (by simpa [List.flatten_eq_flatMap, List.flatMap_map] using h) (P := [r]) (Q := [s])
    (by rw [List.getElem?_map, hi]; rfl) (by rw [List.getElem?_map, hj]; rfl) ⟨r, List.mem_cons_self, h1⟩ ⟨s, List.mem_cons_self, h2⟩

theorem Dealt.elsewhere {d : Table} {ts : List TThread} {parts seen : Part} (h : Dealt d ts parts seen) {i j : Nat} (hne : j ≠ i) {p : Ptr}
    (hp : Reach parts (fun k => d.owner k = some i) p) {b o : Nat}
    (hh : Covers parts (fun k => d.owner k = some j) b o ∨ Covers parts (fun k => d.owner k = none) b o ∨ seen.holds b o) :
    ¬ (b = p.block ∧ o = p.off) := by
  rintro ⟨rfl, rfl⟩
  obtain ⟨k, r, h1, h2, h3⟩ := hp
  rcases hh with ⟨k', r', h4, h5, h6⟩ | ⟨k', r', h4, h5, h6⟩ | hh
  · have := parts_index h.stock.apart h2 h5 h3.holds h6
    subst this; rw [h1] at h4; exact hne (Option.some.inj h4).symm
  · have := parts_index h.stock.apart h2 h5 h3.holds h6
    subst this; rw [h1] at h4; cases h4
  · exact h.stock.aside_holds ⟨r, mem_of_at h2, h3.holds⟩ hh

theorem Dealt.turn {d d' : Table} {ts ts' : List TThread} {parts seen : Part} (h : Dealt d ts parts seen) (hr : Turn d ts d' ts') :
    Dealt d' ts' parts seen := by
  cases hr with
  | go ht hm =>
    have hs := h.takes _ _ ht
    cases hm with
    | @take k _ _ hf =>
      refine ⟨fun j u hj => ?_, h.stock⟩
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · refine takes_agree (hs hf) (fun x hx => ?_) (fun x hx => ?_) (fun _ _ _ => rfl)
        · rcases hx with e | hx
          · simp [e]
          · have e : x ≠ k := by rintro rfl; rw [hf] at hx; cases hx
            simpa [e] using hx
        · by_cases e : x = k
          · simp [e] at hx
          · exact ⟨e, by simpa [e] using hx⟩
      · refine takes_agree (h.takes j u hj) (fun x hx => ?_) (fun x hx => ?_) (fun _ _ _ => rfl)
        · have e : x ≠ k := by rintro rfl; rw [hf] at hx; cases hx
          simpa [e] using hx
        · by_cases e : x = k
          · simp [e] at hx
          · simpa [e] using hx
    | read hm =>
      obtain ⟨hp, v', hv, hk⟩ := hs
      rw [read_gives hm] at hv; cases hv
      refine ⟨fun j u hj => ?_, h.stock.read (hp.imp Reach.has id) hm⟩
      simp only [read_vals hm]
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨_, hj⟩
      · exact hk
      · exact h.takes j u hj
    | write hm =>
      obtain ⟨hp, hk⟩ := hs
      refine ⟨fun j u hj => ?_, h.stock.write hp.has hm⟩
      simp only [write_vals hm]
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · exact hk
      · exact takes_agree (h.takes j u hj) (fun _ hx => hx) (fun _ hx => hx) (fun b o hh => (put_other (h.elsewhere hne hp hh)).symm)

theorem Dealt.turns {d d' : Table} {ts ts' : List TThread} {parts seen : Part} (h : Dealt d ts parts seen) (hr : Turns d ts d' ts') :
    Dealt d' ts' parts seen := by
  induction hr with
  | refl => exact h
  | step _ hs ih => exact ih.turn hs

theorem Dealt.quiet {d : Table} {ts : List TThread} {parts seen : Part} (h : Dealt d ts parts seen) : ¬ Racy ts := by
  have hread : ∀ {i : Nat} {t : TThread} {p : Ptr} {k : Kind}, ts[i]? = some t → tnext t = some (p, k) →
      Reach parts (fun k => d.owner k = some i) p ∨ (seen.has p ∧ k = .read) := by
    intro i t p k ht hn
    have hs := h.takes i t ht
    cases t with
    | done => cases hn
    | take _ _ => cases hn
    | read _ _ => cases hn; exact hs.1.imp id (fun g => ⟨g, rfl⟩)
    | write _ _ _ => cases hn; exact .inl hs.1
  rintro ⟨i, j, t, u, p, q, k, l, hne, hi, hj, hp, hq, hb, ho, hw⟩
  rcases hread hi hp with h1 | ⟨h1, rfl⟩ <;> rcases hread hj hq with h2 | ⟨h2, rfl⟩
  · exact h.elsewhere hne.symm h1 (.inl h2.covers) ⟨hb.symm, ho.symm⟩
  · exact h.elsewhere hne.symm h1 (.inr (.inr h2.holds)) ⟨hb.symm, ho.symm⟩
  · exact h.elsewhere hne h2 (.inr (.inr h1.holds)) ⟨hb, ho⟩
  · rcases hw with hw | hw <;> cases hw

theorem taken_never_races {d d' : Table} {ts ts' : List TThread} {parts seen : Part} (h : Dealt d ts parts seen) (hr : Turns d ts d' ts') :
    ¬ Racy ts' := (h.turns hr).quiet

theorem taken_never_fails {d d' : Table} {ts ts' : List TThread} {parts seen : Part} (h : Dealt d ts parts seen) (hr : Turns d ts d' ts')
    {i : Nat} {t : TThread} (ht : ts'[i]? = some t) (hn : t ≠ .done) (hf : ∀ k u, t = .take k u → d'.owner k = none) :
    ∃ t' d'', TMove i t d' t' d'' := by
  have h' := h.turns hr
  have hs := h'.takes i t ht
  cases t with
  | done => exact absurd rfl hn
  | take k u => exact ⟨_, _, .take (hf k u rfl)⟩
  | read p k =>
    obtain ⟨hp, v, hv, _⟩ := hs
    obtain ⟨m', hm⟩ := h'.stock.reads (hp.imp Reach.has id) hv
    exact ⟨_, _, .read hm⟩
  | write p v k =>
    obtain ⟨m', hm⟩ := h'.stock.writes hs.1.has v
    exact ⟨_, _, .write hm⟩

theorem taken_loop_never_races {m : Mem} {lo hi ch workers : Nat} {body : Nat → TThread} {parts seen : Part} {s : PState TThread Table}
    (hst : Stock m parts seen) (hb : ∀ k, lo ≤ k → k < hi → Takes parts seen (body k) (fun _ => False) (fun _ => True) m.valAt)
    (hlt : lo < hi) (hc : 0 < ch) (hr : PSteps lo hi ch body (.start ⟨m, fun _ => none⟩ workers) s) : ¬ PRacy s.workers := by
  obtain ⟨ts, h1, h2⟩ := par_for_simulated hlt hc hr
  have h0 : Dealt ⟨m, fun _ => none⟩ ((indices lo hi).map body) parts seen := by
    refine ⟨fun i t ht => ?_, hst⟩
    rw [List.getElem?_map] at ht
    cases hk : (indices lo hi)[i]? with
    | none => rw [hk] at ht; cases ht
    | some k =>
      rw [hk] at ht; cases ht
      have := mem_indices.mp (mem_of_at hk)
      exact takes_agree (hb k this.1 this.2) (fun _ hx => hx.elim) (fun _ _ => trivial) (fun _ _ _ => rfl)
  exact fun hp => taken_never_races h0 h1 (h2.races hp)

def takeMem : Mem := ⟨[⟨true, [⟨none, [([0], .active)]⟩, ⟨none, [([0], .active)]⟩]⟩], 1⟩

def takeParts : Part := [⟨0, 0, 1, [0]⟩, ⟨0, 1, 1, [0]⟩]

def swapped (k : Nat) : TThread := .take (1 - k) (.write ⟨0, 1 - k, [0]⟩ k .done)

def greedy (_ : Nat) : TThread := .take 0 (.write ⟨0, 0, [0]⟩ 7 .done)

theorem take_reach {S : Nat → Prop} {j : Nat} (h : j < 2) (hs : S j) : Reach takeParts S ⟨0, j, [0]⟩ := by
  match j with
  | 0 => exact ⟨0, _, hs, rfl, rfl, rfl, by decide, by decide⟩
  | 1 => exact ⟨1, _, hs, rfl, rfl, rfl, by decide, by decide⟩

theorem swapped_never_race {ch workers : Nat} {s : PState TThread Table} (hc : 0 < ch)
    (hr : PSteps 0 2 ch swapped (.start ⟨takeMem, fun _ => none⟩ workers) s) : ¬ PRacy s.workers :=
  taken_loop_never_races (m := takeMem) (body := swapped) (parts := takeParts) (seen := []) (stock_of_check (by decide))
    (fun k _ _ _ => ⟨take_reach (by omega) (.inl rfl), trivial⟩) (by decide) hc hr

theorem greedy_never_race {ch workers : Nat} {s : PState TThread Table} (hc : 0 < ch)
    (hr : PSteps 0 2 ch greedy (.start ⟨takeMem, fun _ => none⟩ workers) s) : ¬ PRacy s.workers :=
  taken_loop_never_races (m := takeMem) (body := greedy) (parts := takeParts) (seen := []) (stock_of_check (by decide))
    (fun _ _ _ _ => ⟨take_reach (by decide) (.inl rfl), trivial⟩) (by decide) hc hr

end Take

end Threads
