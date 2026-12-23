import Threads.Races

open Model

namespace Threads

section Single

inductive Uses (own shared : Region) : Thread → Prop
  | done : Uses own shared .done
  | read {p k} : own.has p ∨ shared.has p → (∀ v, Uses own shared (k v)) → Uses own shared (.read p k)
  | write {p v k} : own.has p → Uses own shared k → Uses own shared (.write p v k)

structure Single (m : Mem) (ts : Pool) (owns : List Region) (shared : Region) : Prop where
  len : owns.length = ts.length
  uses : ∀ (i : Nat) (t : Thread) (r : Region), ts[i]? = some t → owns[i]? = some r → Uses r shared t
  ready : ∀ r ∈ owns, r.Ready m ∧ ∀ b o, r.holds b o → (m.valAt b o).isSome
  shown : shared.Shown m ∧ ∀ b o, shared.holds b o → (m.valAt b o).isSome
  apart : owns.Pairwise Region.apart
  aside : ∀ r ∈ owns, r.apart shared

def alone (shared r : Region) : Lease := ⟨[r], [shared]⟩

theorem uses_stays {r shared : Region} {t : Thread} (h : Uses r shared t) : ∀ {f : Vals},
    (∀ b o, r.holds b o ∨ shared.holds b o → (f b o).isSome) → Stays (alone shared r) t f := by
  induction h with
  | done => exact fun _ => trivial
  | @read p k hp _ ih =>
    intro f hf
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf p.block p.off (hp.imp Region.has.holds Region.has.holds))
    exact ⟨hp.imp (fun h => ⟨r, List.mem_cons_self, h⟩) (fun h => ⟨shared, List.mem_cons_self, h⟩), v, hv, ih v hf⟩
  | @write p v k hp _ ih =>
    intro f hf
    refine ⟨⟨r, List.mem_cons_self, hp⟩, ih fun b o hh => ?_⟩
    unfold put
    split
    · rfl
    · exact hf b o hh

theorem owned_alone {owns : List Region} {shared : Region} : owned (owns.map (alone shared)) = owns := by
  induction owns with
  | nil => rfl
  | cons r rs ih => exact congrArg (r :: ·) ih

theorem viewed_alone {owns : List Region} {shared s : Region} (h : s ∈ viewed (owns.map (alone shared))) : s = shared := by
  induction owns with
  | nil => cases h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with h | h
    · exact h
    · exact ih h

theorem Single.split {m : Mem} {ts : Pool} {owns : List Region} {shared : Region} (h : Single m ts owns shared) :
    Split m ts (owns.map (alone shared)) := by
  refine ⟨by rw [List.length_map]; exact h.len, fun i t l ht hl => ?_, ?_⟩
  · rw [List.getElem?_map] at hl
    cases hr : owns[i]? with
    | none => rw [hr] at hl; cases hl
    | some r =>
      rw [hr] at hl; cases hl
      exact uses_stays (h.uses i t r ht hr) fun b o hh => hh.elim ((h.ready r (mem_of_at hr)).2 b o) (h.shown.2 b o)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [owned_alone]; exact fun r hr => (h.ready r hr).1
    · intro s hs; rw [viewed_alone hs]; exact h.shown.1
    · rw [owned_alone]; exact h.apart
    · rw [owned_alone]; intro r hr s hs; rw [viewed_alone hs]; exact h.aside r hr

theorem single_never_races {m m' : Mem} {ts ts' : Pool} {owns : List Region} {shared : Region} (h : Single m ts owns shared)
    (hr : Turns m ts m' ts') : ¬ Racy ts' := split_never_races h.split hr

theorem single_never_fails {m m' : Mem} {ts ts' : Pool} {owns : List Region} {shared : Region} (h : Single m ts owns shared)
    (hr : Turns m ts m' ts') {i : Nat} {t : Thread} (ht : ts'[i]? = some t) (hn : t ≠ .done) :
    ∃ m'' ts'', Turn m' ts' m'' ts'' ∧ ∀ j, j ≠ i → ts''[j]? = ts'[j]? := by
  obtain ⟨t', m'', _, hgo⟩ := split_never_fails h.split hr ht hn
  exact ⟨m'', _, hgo, fun j hj => List.getElem?_set_ne (Ne.symm hj)⟩

theorem single_same_result {m m₁ m₂ : Mem} {ts ts₁ ts₂ : Pool} {owns : List Region} {shared : Region} (h : Single m ts owns shared)
    (h₁ : Turns m ts m₁ ts₁) (h₂ : Turns m ts m₂ ts₂) (f₁ : Finished ts₁) (f₂ : Finished ts₂) : ∀ b o, m₁.valAt b o = m₂.valAt b o :=
  split_same_result h.split h₁ h₂ f₁ f₂

theorem single_returns_parts {m m' : Mem} {ts ts' : Pool} {owns : List Region} {shared : Region} (h : Single m ts owns shared)
    (hr : Turns m ts m' ts') {b o : Nat} {t : Tag} (ho : m.Owns b o t) (ht : ∀ r ∈ shared :: owns, r.holds b o → Above t r.tag) :
    m'.Owns b o t := by
  refine split_returns_parts h.split hr ho fun l hl r hrl hh => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
  rcases List.mem_append.mp hrl with hm | hm
  · cases List.mem_singleton.mp hm; exact ht _ (List.mem_cons_of_mem _ hs) hh
  · cases List.mem_singleton.mp hm; exact ht _ List.mem_cons_self hh

end Single

end Threads
