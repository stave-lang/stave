import Threads.Pool

open Model

namespace Threads

section Pool

def Region.readyIn (m : Mem) (r : Region) : Bool := (List.range r.len).all (fun i =>
  match m.slotAt r.block (r.off + i) with
  | some s => (permOf s.perms r.tag).isSome && s.perms.all (fun e => !decide (Above e.1 r.tag) || (e.2.child .write).isSome)
  | none => false)

def Region.shownIn (m : Mem) (r : Region) : Bool := (List.range r.len).all (fun i =>
  match m.slotAt r.block (r.off + i) with
  | some s => (permOf s.perms r.tag).isSome && s.perms.all (fun e => !decide (Above e.1 r.tag) || (e.2.child .read).isSome)
  | none => false)

theorem every_slot {r : Region} {c : Nat → Bool} (h : (List.range r.len).all (fun i => c (r.off + i)) = true) {b o : Nat}
    (hh : r.holds b o) : c o = true := by
  obtain ⟨_, h1, h2⟩ := hh
  have := List.all_eq_true.mp h (o - r.off) (List.mem_range.mpr (by omega))
  rwa [show r.off + (o - r.off) = o by omega] at this

theorem ready_of_check {m : Mem} {r : Region} (h : r.readyIn m = true) : r.Ready m := by
  intro b o hh
  have := every_slot (c := fun o => match m.slotAt r.block o with
    | some s => (permOf s.perms r.tag).isSome && s.perms.all (fun e => !decide (Above e.1 r.tag) || (e.2.child .write).isSome)
    | none => false) h hh
  obtain ⟨rfl, _⟩ := hh
  cases hs : m.slotAt r.block o with
  | none => simp only [hs] at this; cases this
  | some s =>
    simp only [hs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact ⟨s, hs, this.1, fun e he ha => (this.2 e he).resolve_left (fun g => g ha)⟩

theorem shown_of_check {m : Mem} {r : Region} (h : r.shownIn m = true) : r.Shown m := by
  intro b o hh
  have := every_slot (c := fun o => match m.slotAt r.block o with
    | some s => (permOf s.perms r.tag).isSome && s.perms.all (fun e => !decide (Above e.1 r.tag) || (e.2.child .read).isSome)
    | none => false) h hh
  obtain ⟨rfl, _⟩ := hh
  cases hs : m.slotAt r.block o with
  | none => simp only [hs] at this; cases this
  | some s =>
    simp only [hs, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact ⟨s, rfl, this.1, fun e he ha => (this.2 e he).resolve_left (fun g => g ha)⟩

theorem all_ready {m : Mem} {P : Part} (h : P.all (Region.readyIn m) = true) : ∀ r ∈ P, r.Ready m :=
  fun r hr => ready_of_check (List.all_eq_true.mp h r hr)

theorem all_shown {m : Mem} {P : Part} (h : P.all (Region.shownIn m) = true) : ∀ r ∈ P, r.Shown m :=
  fun r hr => shown_of_check (List.all_eq_true.mp h r hr)

def Region.separate (r s : Region) : Bool := decide (r.block ≠ s.block ∨ r.off + r.len ≤ s.off ∨ s.off + s.len ≤ r.off)

theorem separate_apart {r s : Region} (h : r.separate s = true) : r.apart s := apart_of (of_decide_eq_true h)

def spread : Part → Bool
  | [] => true
  | r :: P => P.all r.separate && spread P

theorem spread_apart : ∀ {P : Part}, spread P = true → P.Pairwise Region.apart
  | [], _ => .nil
  | r :: P, h => by
    simp only [spread, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.mpr ⟨fun s hs => separate_apart (h.1 s hs), spread_apart h.2⟩

theorem all_apart {P Q : Part} (h : P.all (fun r => Q.all r.separate) = true) : ∀ r ∈ P, ∀ s ∈ Q, r.apart s :=
  fun r hr s hs => separate_apart (List.all_eq_true.mp (List.all_eq_true.mp h r hr) s hs)

theorem stock_of_check {m : Mem} {mine shared : Part} (h : (mine.all (Region.readyIn m) && shared.all (Region.shownIn m) &&
    spread mine && mine.all (fun r => shared.all r.separate)) = true) : Stock m mine shared := by
  simp only [Bool.and_eq_true] at h
  exact ⟨all_ready h.1.1.1, all_shown h.1.1.2, spread_apart h.1.2, all_apart h.2⟩

instance (r : Region) (p : Ptr) : Decidable (r.has p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (r : Region) (b o : Nat) : Decidable (r.holds b o) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (P : Part) (p : Ptr) : Decidable (P.has p) := inferInstanceAs (Decidable (∃ r ∈ P, r.has p))

instance (P : Part) (b o : Nat) : Decidable (P.holds b o) := inferInstanceAs (Decidable (∃ r ∈ P, r.holds b o))

def Region.Filled (m : Mem) (r : Region) : Prop := ∀ b o, r.holds b o → (m.valAt b o).isSome

theorem filled_read {m m' : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Filled m) (hr : m.read p = some (v, m')) : r.Filled m' := by
  intro b o hh
  rw [read_vals hr]
  exact h b o hh

theorem filled_write {m m' : Mem} {r : Region} {p : Ptr} {v : Nat} (h : r.Filled m) (hr : m.write p v = some m') : r.Filled m' := by
  intro b o hh
  rw [write_vals hr]
  unfold put
  split
  · rfl
  · exact h b o hh

theorem filled_reads {m : Mem} {r : Region} {p : Ptr} (h : r.Ready m) (hf : r.Filled m) (hp : r.has p) : ∃ v m', m.read p = some (v, m') := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf _ _ hp.holds)
  exact ⟨v, ready_reads h hp hv⟩

def oneCell : Mem := ⟨[⟨true, [⟨some 0, [([2, 0], .cell), ([1, 0], .cell), ([0], .active)]⟩]⟩], 3⟩

def put1 : Thread := .write ⟨0, 0, [1, 0]⟩ 1 .done

def put2 : Thread := .write ⟨0, 0, [2, 0]⟩ 2 .done

theorem without_apart_races : ∃ (m : Mem) (ts : Pool) (ls : List Lease), ls.length = ts.length ∧
    (∀ (i : Nat) (t : Thread) (l : Lease), ts[i]? = some t → ls[i]? = some l → Stays l t m.valAt) ∧
    (∀ r ∈ owned ls, r.Ready m) ∧ Racy ts := by
  refine ⟨oneCell, [put1, put2], [⟨[⟨0, 0, 1, [1, 0]⟩], []⟩, ⟨[⟨0, 0, 1, [2, 0]⟩], []⟩], rfl, ?_, all_ready (by decide), ?_⟩
  · intro i t l ht hl
    match i with
    | 0 => cases ht; cases hl; exact ⟨by decide, trivial⟩
    | 1 => cases ht; cases hl; exact ⟨by decide, trivial⟩
    | i + 2 => cases ht
  · exact ⟨0, 1, put1, put2, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

def sharedCell : Mem := ⟨[⟨true, [⟨some 0, [([2, 0], .frozen), ([1, 0], .cell), ([0], .active)]⟩]⟩], 3⟩

theorem without_aside_races : ∃ (m : Mem) (ts : Pool) (ls : List Lease), ls.length = ts.length ∧
    (∀ (i : Nat) (t : Thread) (l : Lease), ts[i]? = some t → ls[i]? = some l → Stays l t m.valAt) ∧
    (∀ r ∈ owned ls, r.Ready m) ∧ (∀ r ∈ viewed ls, r.Shown m) ∧ (owned ls).Pairwise Region.apart ∧ Racy ts := by
  refine ⟨sharedCell, [put1, .read ⟨0, 0, [2, 0]⟩ fun _ => .done], [⟨[⟨0, 0, 1, [1, 0]⟩], []⟩, ⟨[], [⟨0, 0, 1, [2, 0]⟩]⟩], rfl, ?_,
    all_ready (by decide), all_shown (by decide), spread_apart (by decide), ?_⟩
  · intro i t l ht hl
    match i with
    | 0 => cases ht; cases hl; exact ⟨by decide, trivial⟩
    | 1 => cases ht; cases hl; exact ⟨by decide, 0, rfl, trivial⟩
    | i + 2 => cases ht
  · exact ⟨0, 1, _, _, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

def cellPerms : Perms := [([2, 0], .cell), ([1, 0], .cell), ([0], .active)]

theorem cell_write {m : Mem} {w : Option Nat} {t : Tag} (h : m.slotAt 0 0 = some ⟨w, cellPerms⟩)
    (ht : t = [1, 0] ∨ t = [2, 0]) (v : Nat) :
    ∃ m', m.write ⟨0, 0, t⟩ v = some m' ∧ m'.slotAt 0 0 = some ⟨some v, cellPerms⟩ := by
  have hj : Slot.touch ⟨w, cellPerms⟩ t .write = some cellPerms := by
    rcases ht with rfl | rfl <;> cases w <;> rfl
  exact ⟨m.putSlot 0 0 ⟨some v, cellPerms⟩, by simp [Mem.write, h, hj], Mem.slotAt_putSlot_same h⟩

theorem cell_kept {m m' : Mem} {w : Option Nat} {t : Tag} {v : Nat} (h : m.slotAt 0 0 = some ⟨w, cellPerms⟩)
    (ht : t = [1, 0] ∨ t = [2, 0]) (hm : m.write ⟨0, 0, t⟩ v = some m') : ∃ w, m'.slotAt 0 0 = some ⟨w, cellPerms⟩ := by
  obtain ⟨m₂, h1, h2⟩ := cell_write h ht v
  rw [h1] at hm; cases hm; exact ⟨_, h2⟩

theorem cell_race_passes_the_tags : ∃ (m : Mem) (ts : Pool), Racy ts ∧
    ∀ m' ts', Turns m ts m' ts' → (∃ t ∈ ts', t ≠ .done) → ∃ m'' ts'', Turn m' ts' m'' ts'' := by
  refine ⟨oneCell, [put1, put2], ⟨0, 1, put1, put2, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, ?_⟩
  intro m' ts' hr
  have hinv : (∃ w, m'.slotAt 0 0 = some ⟨w, cellPerms⟩) ∧ ∀ t ∈ ts', t = .done ∨ t = put1 ∨ t = put2 := by
    induction hr with
    | refl => exact ⟨⟨some 0, rfl⟩, by simp⟩
    | step _ hs ih =>
      obtain ⟨⟨w, hw⟩, ha⟩ := ih
      cases hs with
      | go hi hv =>
        have hi' := ha _ (mem_of_at hi)
        cases hv with
        | read _ => rcases hi' with h | h | h <;> cases h
        | write hv =>
          refine ⟨?_, ?_⟩
          · rcases hi' with h | h | h <;> cases h
            · exact cell_kept hw (.inl rfl) hv
            · exact cell_kept hw (.inr rfl) hv
          · intro t hm'
            rcases List.mem_or_eq_of_mem_set hm' with h | rfl
            · exact ha t h
            · rcases hi' with h | h | h <;> cases h <;> exact .inl rfl
  obtain ⟨⟨w, hw⟩, ha⟩ := hinv
  rintro ⟨t, ht, hn⟩
  obtain ⟨i, hi⟩ := at_of_mem ht
  rcases ha t ht with rfl | rfl | rfl
  · exact absurd rfl hn
  · obtain ⟨m'', h, _⟩ := cell_write hw (.inl rfl) 1
    exact ⟨m'', _, .go hi (.write h)⟩
  · obtain ⟨m'', h, _⟩ := cell_write hw (.inr rfl) 2
    exact ⟨m'', _, .go hi (.write h)⟩

def Within (r : Region) : Thread → Prop
  | .done => True
  | .read p k => r.has p ∧ ∀ v, Within r (k v)
  | .write p _ k => r.has p ∧ Within r k

theorem one_tag_never_fails {m m' : Mem} {ts ts' : Pool} {r : Region} (h : ∀ t ∈ ts, Within r t) (hd : r.Ready m) (hf : r.Filled m)
    (hr : Turns m ts m' ts') {i : Nat} {t : Thread} (ht : ts'[i]? = some t) (hn : t ≠ .done) : ∃ t' m'', Move i t m' t' m'' := by
  have hinv : (∀ t ∈ ts', Within r t) ∧ r.Ready m' ∧ r.Filled m' := by
    clear hn ht
    induction hr with
    | refl => exact ⟨h, hd, hf⟩
    | step _ hs ih =>
      obtain ⟨ha, hd', hf'⟩ := ih
      cases hs with
      | go hi hm =>
        have hw := ha _ (mem_of_at hi)
        cases hm with
        | read hm =>
          refine ⟨fun t ht => ?_, ready_read hd' hm (fun _ => by rw [hw.1.2.1]; exact Above.refl _), filled_read hf' hm⟩
          rcases List.mem_or_eq_of_mem_set ht with g | rfl
          · exact ha t g
          · exact hw.2 _
        | write hm =>
          refine ⟨fun t ht => ?_, ready_write hd' hm (fun _ => by rw [hw.1.2.1]; exact Above.refl _), filled_write hf' hm⟩
          rcases List.mem_or_eq_of_mem_set ht with g | rfl
          · exact ha t g
          · exact hw.2
  have hu := hinv.1 t (mem_of_at ht)
  cases t with
  | done => exact absurd rfl hn
  | read p k =>
    obtain ⟨v, m'', hm⟩ := filled_reads hinv.2.1 hinv.2.2 hu.1
    exact ⟨_, m'', .read hm⟩
  | write p v k =>
    obtain ⟨m'', hm⟩ := ready_writes hinv.2.1 hu.1 v
    exact ⟨_, m'', .write hm⟩

end Pool

end Threads
