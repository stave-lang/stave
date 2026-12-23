import Threads.Lock

open Model

namespace Threads

section Share

def About (data : Part) (inv : Vals → Prop) : Prop := ∀ f g : Vals, (∀ b o, data.holds b o → f b o = g b o) → inv f → inv g

def Shares (l : Lease) (data : Part) (inv : Vals → Prop) : LThread → Bool → Vals → Prop
  | .done, b, _ => b = false
  | .lock k, b, f => b = false ∧ ∀ g : Vals, (∀ b o, ¬ data.holds b o → g b o = f b o) → inv g → Shares l data inv k true g
  | .unlock k, b, f => b = true ∧ inv f ∧ Shares l data inv k false f
  | .read p k, b, f => (l.own.has p ∨ l.seen.has p ∨ (b = true ∧ data.has p)) ∧
      ∃ v, f p.block p.off = some v ∧ Shares l data inv (k v) b f
  | .write p v k, b, f => (l.own.has p ∨ (b = true ∧ data.has p)) ∧ Shares l data inv k b (put f p v)

structure Mixed (s : LState) (ls : List Lease) (data : Part) (inv : Vals → Prop) : Prop where
  len : ls.length = s.threads.length
  shares : ∀ (i : Nat) (t : LThread) (l : Lease), s.threads[i]? = some t → ls[i]? = some l →
    Shares l data inv t (decide (s.holder = some i)) s.mem.valAt
  present : ∀ i, s.holder = some i → ∃ t, s.threads[i]? = some t
  free : s.holder = none → inv s.mem.valAt
  about : About data inv
  stock : Stock s.mem (data ++ owned ls) (viewed ls)

theorem shares_agree {l : Lease} {data : Part} {inv : Vals → Prop} (ha : About data inv) {t : LThread} : ∀ {b : Bool} {f g : Vals},
    Shares l data inv t b f → (∀ x o, l.own.holds x o ∨ l.seen.holds x o ∨ (b = true ∧ data.holds x o) → f x o = g x o) →
    Shares l data inv t b g := by
  induction t with
  | done => exact fun h _ => h
  | lock k ih =>
    intro b f g ⟨hb, hk⟩ he
    refine ⟨hb, fun g' hg hi => ?_⟩
    have := hk (fun x o => open Classical in if data.holds x o then g' x o else f x o)
      (fun x o hn => ite_eq_right hn) (ha _ _ (fun x o hh => (ite_eq_left hh).symm) hi)
    refine ih this (fun x o hh => ?_)
    by_cases hd : data.holds x o
    · exact ite_eq_left hd
    · refine (ite_eq_right hd).trans ((he x o ?_).trans (hg x o hd).symm)
      rcases hh with hh | hh | hh
      · exact .inl hh
      · exact .inr (.inl hh)
      · exact absurd hh.2 hd
  | unlock k ih =>
    intro b f g ⟨hb, hi, hk⟩ he
    refine ⟨hb, ha _ _ (fun x o hh => he x o (.inr (.inr ⟨hb, hh⟩))) hi, ih hk (fun x o hh => he x o ?_)⟩
    rcases hh with hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · cases hh.1
  | read p k ih =>
    intro b f g ⟨hp, v, hv, hk⟩ he
    have := he p.block p.off (hp.imp Part.has.holds (Or.imp Part.has.holds (And.imp_right Part.has.holds)))
    exact ⟨hp, v, this.symm.trans hv, ih v hk he⟩
  | write p v k ih =>
    intro b f g ⟨hp, hk⟩ he
    exact ⟨hp, ih hk (put_agree he)⟩

theorem Mixed.lease_at {s : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) {i : Nat} {t : LThread}
    (ht : s.threads[i]? = some t) : ∃ l, ls[i]? = some l ∧ Shares l data inv t (decide (s.holder = some i)) s.mem.valAt := by
  obtain ⟨l, hl⟩ := partner h.len ht
  exact ⟨l, hl, h.shares i t l ht hl⟩

theorem Stock.owned_data {m : Mem} {ls : List Lease} {data : Part} (h : Stock m (data ++ owned ls) (viewed ls)) :
    Stock m (owned ls) (viewed ls) ∧ (∀ b o, data.holds b o → (owned ls).holds b o → False) ∧
      (∀ b o, data.holds b o → (viewed ls).holds b o → False) := by
  obtain ⟨_, h2, h3⟩ := List.pairwise_append.mp h.apart
  refine ⟨⟨fun r hr => h.ready r (List.mem_append_right _ hr), h.shown, h2, fun r hr => h.aside r (List.mem_append_right _ hr)⟩, ?_, ?_⟩
  · rintro b o ⟨r, hr, hh⟩ ⟨s, hs, hh'⟩
    exact h3 r hr s hs b o hh hh'
  · rintro b o ⟨r, hr, hh⟩ ⟨s, hs, hh'⟩
    exact h.aside r (List.mem_append_left _ hr) s hs b o hh hh'

theorem Mixed.elsewhere {s : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) {i j : Nat} {l k : Lease}
    (hl : ls[i]? = some l) (hk : ls[j]? = some k) (hne : j ≠ i) {p : Ptr} (hp : l.own.has p ∨ (s.holder = some i ∧ data.has p))
    {b o : Nat} (hh : k.own.holds b o ∨ k.seen.holds b o ∨ (s.holder = some j ∧ data.holds b o)) : ¬ (b = p.block ∧ o = p.off) := by
  obtain ⟨h1, h2, h3⟩ := h.stock.owned_data
  rintro ⟨rfl, rfl⟩
  rcases hp with hp | ⟨hi, hp⟩ <;> rcases hh with hh | hh | ⟨hj, hh⟩
  · exact hne (lease_index h1.apart hk hl hh hp.holds)
  · exact h1.aside_holds (owned_holds (mem_of_at hl) hp.holds) (viewed_holds (mem_of_at hk) hh)
  · exact h2 _ _ hh (owned_holds (mem_of_at hl) hp.holds)
  · exact h2 _ _ hp.holds (owned_holds (mem_of_at hk) hh)
  · exact h3 _ _ hp.holds (viewed_holds (mem_of_at hk) hh)
  · rw [hi] at hj; exact hne (Option.some.inj hj).symm

theorem Mixed.reach {ls : List Lease} {data : Part} {i : Nat} {l : Lease} (hl : ls[i]? = some l) {p : Ptr} {c : Prop}
    (hp : l.own.has p ∨ (c ∧ data.has p)) : Part.has (data ++ owned ls) p :=
  part_append.mpr (hp.symm.imp And.right (owned_has (mem_of_at hl)))

theorem Mixed.sees {ls : List Lease} {data : Part} {i : Nat} {l : Lease} (hl : ls[i]? = some l) {p : Ptr} {c : Prop}
    (hp : l.own.has p ∨ l.seen.has p ∨ (c ∧ data.has p)) : Part.has (data ++ owned ls) p ∨ (viewed ls).has p := by
  rcases hp with hp | hp | hp
  · exact .inl (Mixed.reach hl (c := c) (.inl hp))
  · exact .inr (viewed_has (mem_of_at hl) hp)
  · exact .inl (Mixed.reach hl (.inr hp))

theorem Mixed.turn {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) (hr : LTurn s s') :
    Mixed s' ls data inv := by
  cases hr with
  | @lock i k ht hf =>
    obtain ⟨l, hl, hs⟩ := h.lease_at ht
    refine ⟨by simp [h.len], fun j t l' hj hl' => ?_, fun j hj => by cases hj; exact ⟨k, set_at_self ht⟩, fun g => (by cases g),
      h.about, h.stock⟩
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · rw [hl] at hl'; cases hl'
      simpa using hs.2 _ (fun _ _ _ => rfl) (h.free hf)
    · have := h.shares j t l' hj hl'
      rw [hf] at this
      simpa [Ne.symm hne] using this
  | @unlock i k ht hf =>
    obtain ⟨l, hl, hs⟩ := h.lease_at ht
    refine ⟨by simp [h.len], fun j t l' hj hl' => ?_, fun j hj => (by cases hj), fun _ => hs.2.1, h.about, h.stock⟩
    rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
    · rw [hl] at hl'; cases hl'
      simpa using hs.2.2
    · have := h.shares j t l' hj hl'
      rw [hf] at this
      simpa [Ne.symm hne] using this
  | @read i p k v m' ht hm =>
    obtain ⟨l, hl, hp, v', hv, hk⟩ := h.lease_at ht
    rw [read_gives hm] at hv; cases hv
    refine ⟨by simp [h.len], fun j t l' hj hl' => ?_, fun j hj => present_set (h.present j hj), fun g => ?_, h.about,
      h.stock.read (Mixed.sees hl hp) hm⟩
    · show Shares l' data inv t _ m'.valAt
      rw [read_vals hm]
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · rw [hl] at hl'; cases hl'; exact hk
      · exact h.shares j t l' hj hl'
    · show inv m'.valAt
      rw [read_vals hm]; exact h.free g
  | @write i p v k m' ht hm =>
    obtain ⟨l, hl, hp, hk⟩ := h.lease_at ht
    have hp' : l.own.has p ∨ (s.holder = some i ∧ data.has p) := hp.imp id (And.imp_left of_decide_eq_true)
    refine ⟨by simp [h.len], fun j t l' hj hl' => ?_, fun j hj => present_set (h.present j hj), fun g => ?_, h.about,
      h.stock.write (Mixed.reach hl hp) hm⟩
    · show Shares l' data inv t _ m'.valAt
      rw [write_vals hm]
      rcases set_at ht hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · rw [hl] at hl'; cases hl'; exact hk
      · refine shares_agree h.about (h.shares j t l' hj hl') (fun b o hh => (put_other (h.elsewhere hl hl' hne hp' ?_)).symm)
        exact hh.imp id (Or.imp id (And.imp_left of_decide_eq_true))
    · show inv m'.valAt
      rw [write_vals hm]
      refine h.about _ _ (fun b o hh => (put_other ?_).symm) (h.free g)
      rintro ⟨rfl, rfl⟩
      rcases hp' with hp' | hp'
      · exact h.stock.owned_data.2.1 _ _ hh (owned_holds (mem_of_at hl) hp'.holds)
      · rw [show s.holder = none from g] at hp'; cases hp'.1

theorem Mixed.turns {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) (hr : LTurns s s') :
    Mixed s' ls data inv := by
  induction hr with
  | refl => exact h
  | step _ hs ih => exact ih.turn hs

theorem Mixed.next {s : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) {i : Nat} {t : LThread}
    {p : Ptr} {k : Kind} (ht : s.threads[i]? = some t) (hn : lnext t = some (p, k)) :
    ∃ l, ls[i]? = some l ∧ ((l.own.has p ∨ (s.holder = some i ∧ data.has p)) ∨ (l.seen.has p ∧ k = .read)) := by
  obtain ⟨l, hl, hs⟩ := h.lease_at ht
  refine ⟨l, hl, ?_⟩
  cases t with
  | done => cases hn
  | lock _ => cases hn
  | unlock _ => cases hn
  | read q f =>
    cases hn
    rcases hs.1 with g | g | g
    · exact .inl (.inl g)
    · exact .inr ⟨g, rfl⟩
    · exact .inl (.inr ⟨of_decide_eq_true g.1, g.2⟩)
  | write q v f =>
    cases hn
    exact .inl (hs.1.imp id (And.imp_left of_decide_eq_true))

theorem mixed_never_races {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv)
    (hr : LTurns s s') : ¬ LRacy s'.threads := by
  have h' := h.turns hr
  rintro ⟨i, j, t, u, p, q, k, l, hne, hi, hj, hp, hq, hb, ho, hw⟩
  obtain ⟨a, ha, h1⟩ := h'.next hi hp
  obtain ⟨c, hc, h2⟩ := h'.next hj hq
  rcases h1 with h1 | ⟨h1, rfl⟩ <;> rcases h2 with h2 | ⟨h2, rfl⟩
  · exact h'.elsewhere ha hc hne.symm h1 (h2.elim (fun g => .inl g.holds) (fun g => .inr (.inr ⟨g.1, g.2.holds⟩))) ⟨hb.symm, ho.symm⟩
  · exact h'.elsewhere ha hc hne.symm h1 (.inr (.inl h2.holds)) ⟨hb.symm, ho.symm⟩
  · exact h'.elsewhere hc ha hne h2 (.inr (.inl h1.holds)) ⟨hb, ho⟩
  · rcases hw with hw | hw <;> cases hw

theorem Mixed.goes {s : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) {i : Nat} {t : LThread}
    (ht : s.threads[i]? = some t) (hn : t ≠ .done) (hw : (∃ k, t = .lock k) → s.holder = none) :
    ∃ t' d', LMove i t ⟨s.mem, s.holder⟩ t' d' := by
  obtain ⟨l, hl, hs⟩ := h.lease_at ht
  cases t with
  | done => exact absurd rfl hn
  | lock k => exact ⟨_, _, .lock (hw ⟨k, rfl⟩)⟩
  | unlock k => exact ⟨_, _, .unlock (of_decide_eq_true hs.1)⟩
  | read p k =>
    obtain ⟨hp, v, hv, _⟩ := hs
    obtain ⟨m', hm⟩ := h.stock.reads (Mixed.sees hl hp) hv
    exact ⟨_, _, .read hm⟩
  | write p v k =>
    obtain ⟨m', hm⟩ := h.stock.writes (Mixed.reach hl hs.1) v
    exact ⟨_, _, .write hm⟩

theorem Mixed.holder_goes {s : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv) {i : Nat} {t : LThread}
    (ht : s.threads[i]? = some t) (hh : s.holder = some i) : t ≠ .done ∧ ∃ t' d', LMove i t ⟨s.mem, s.holder⟩ t' d' := by
  obtain ⟨l, hl, hs⟩ := h.lease_at ht
  rw [decide_eq_true hh] at hs
  have hd : t ≠ .done := fun e => by subst e; cases hs
  refine ⟨hd, h.goes ht hd (fun ⟨k, e⟩ => ?_)⟩
  subst e; cases hs.1

theorem mixed_never_stuck {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv)
    (hr : LTurns s s') (hn : ∃ t ∈ s'.threads, t ≠ .done) : ∃ s'', LTurn s' s'' := by
  have h' := h.turns hr
  have hgo : ∀ {i : Nat} {t : LThread}, s'.threads[i]? = some t → (∃ t' d', LMove i t ⟨s'.mem, s'.holder⟩ t' d') → ∃ s'', LTurn s' s'' := by
    intro i t ht ⟨t', d', hm⟩
    exact ⟨_, desk_turn (d := ⟨s'.mem, s'.holder⟩) (.go ht hm)⟩
  obtain ⟨t, ht, hne⟩ := hn
  obtain ⟨i, hi⟩ := at_of_mem ht
  cases hh : s'.holder with
  | none => exact hgo hi (h'.goes hi hne (fun _ => hh))
  | some j =>
    obtain ⟨u, hu⟩ := h'.present j hh
    exact hgo hu (h'.holder_goes hu hh).2

theorem mixed_never_fails {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv)
    (hr : LTurns s s') {i : Nat} {t : LThread} (ht : s'.threads[i]? = some t) (hn : t ≠ .done)
    (hw : (∃ k, t = .lock k) → s'.holder = none) : ∃ t' d', LMove i t ⟨s'.mem, s'.holder⟩ t' d' := (h.turns hr).goes ht hn hw

theorem mixed_invariant_when_free {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv)
    (hr : LTurns s s') (hf : s'.holder = none) : inv s'.mem.valAt := (h.turns hr).free hf

theorem held_data_stays {s s' : LState} {ls : List Lease} {data : Part} {inv : Vals → Prop} (h : Mixed s ls data inv)
    (hr : LTurn s s') : ∃ j, (∀ i, i ≠ j → s'.threads[i]? = s.threads[i]?) ∧
      ∀ (i : Nat) (l : Lease), i ≠ j → ls[i]? = some l → ∀ b o,
        l.own.holds b o ∨ l.seen.holds b o ∨ (s.holder = some i ∧ data.holds b o) → s'.mem.valAt b o = s.mem.valAt b o := by
  cases hr with
  | @lock j _ _ _ => exact ⟨j, fun i hi => set_at_other hi, fun _ _ _ _ _ _ _ => rfl⟩
  | @unlock j _ _ _ => exact ⟨j, fun i hi => set_at_other hi, fun _ _ _ _ _ _ _ => rfl⟩
  | @read j _ _ _ _ _ hm => exact ⟨j, fun i hi => set_at_other hi, fun _ _ _ _ b o _ => by simp only [read_vals hm]⟩
  | @write j p v k m' ht hm =>
    refine ⟨j, fun i hi => set_at_other hi, fun i l hne hl b o hh => ?_⟩
    obtain ⟨l', hl', hp, _⟩ := h.lease_at ht
    show m'.valAt b o = _
    rw [write_vals hm]
    exact put_other (h.elsewhere hl' hl hne (hp.imp id (And.imp_left of_decide_eq_true)) hh)

theorem unheld_data_moves : ∃ (s s' : LState) (ls : List Lease) (data : Part) (inv : Vals → Prop), Mixed s ls data inv ∧
    LTurn s s' ∧ (∀ i, i ≠ 0 → s'.threads[i]? = s.threads[i]?) ∧ data.holds 0 0 ∧ s'.mem.valAt 0 0 ≠ s.mem.valAt 0 0 := by
  refine ⟨⟨mutexMem, some 0, [.write ⟨0, 0, [0]⟩ 1 (.unlock .done), .done]⟩, _, [⟨[], []⟩, ⟨[], []⟩], [mutexData], fun _ => True,
    ⟨rfl, ?_, ?_, fun _ => trivial, fun _ _ _ _ => trivial, stock_of_check (by decide)⟩, .write (i := 0) rfl rfl,
    fun i hi => set_at_other hi, by decide, by decide⟩
  · intro i t l ht hl
    match i with
    | 0 => cases ht; exact ⟨.inr ⟨rfl, by decide⟩, rfl, trivial, rfl⟩
    | 1 => cases ht; exact rfl
    | i + 2 => cases ht
  · intro i hi; cases hi; exact ⟨_, rfl⟩

end Share

end Threads
