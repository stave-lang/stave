import Threads.Lock

open Model Threads

namespace Core.Once

variable (T : Type)

inductive Call (T : Type) where
  | done
  | gave (v : T)
  | trapped
  | look
  | saw (n : Nat)
  | claim
  | run
  | fill (v : T)
  | ready
  | asleep
  | read

variable {T}

def cell : Ptr := ⟨0, 0, [0]⟩

def access : Call T → Option (Ptr × Kind)
  | .fill _ => some (cell, .write)
  | .read => some (cell, .read)
  | _ => none

structure Desk (T : Type) where
  word : Nat
  owner : Nat
  slot : Option T
  writes : Nat

inductive Go : Nat → Call T → Desk T → Call T → Desk T → Prop
  | look {i} {d : Desk T} : Go i .look d (.saw d.word) d
  | take {i} {d : Desk T} : d.word = 0 → Go i (.saw 0) d .claim { d with word := 1 }
  | late {i} {d : Desk T} : d.word ≠ 0 → Go i (.saw 0) d .look d
  | claim {i} {d : Desk T} : Go i .claim d .run { d with owner := i + 1 }
  | back {i v} {d : Desk T} : Go i .run d (.fill v) d
  | panic {i} {d : Desk T} : Go i .run d .trapped { d with word := 4 }
  | fill {i v} {d : Desk T} : Go i (.fill v) d .ready { d with slot := some v, writes := d.writes + 1 }
  | ready {i} {d : Desk T} : Go i .ready d .read { d with word := 3 }
  | see {i} {d : Desk T} : Go i (.saw 3) d .read d
  | poisoned {i} {d : Desk T} : Go i (.saw 4) d .trapped d
  | own {i n} {d : Desk T} : n = 1 ∨ n = 2 → d.owner = i + 1 → Go i (.saw n) d .trapped d
  | mark {i n} {d : Desk T} : n = 1 ∨ n = 2 → d.owner ≠ i + 1 → d.word = 1 → Go i (.saw n) d .asleep { d with word := 2 }
  | wait {i n} {d : Desk T} : n = 1 ∨ n = 2 → d.owner ≠ i + 1 → d.word = 2 → Go i (.saw n) d .asleep d
  | missed {i n} {d : Desk T} : n = 1 ∨ n = 2 → d.owner ≠ i + 1 → d.word ≠ 1 → d.word ≠ 2 → Go i (.saw n) d .look d
  | wake {i} {d : Desk T} : Go i .asleep d .look d
  | read {i v} {d : Desk T} : d.slot = some v → Go i .read d (.gave v) d
  | empty {i} {d : Desk T} : d.slot = none → Go i .read d .trapped d
  | again {i v} {d : Desk T} : Go i (.gave v) d .look d
  | after {i} {d : Desk T} : Go i .trapped d .look d

instance : Program (Call T) (Desk T) := ⟨.done, access, Go⟩

def new : Desk T := ⟨0, 0, none, 0⟩

def Call.first : Call T → Prop
  | .claim | .run | .fill _ | .ready => True
  | _ => False

def Fits (d : Desk T) (i : Nat) : Call T → Prop
  | .done | .look | .asleep | .trapped => d.owner ≠ i + 1 ∨ d.word = 3 ∨ d.word = 4
  | .saw n => (d.owner ≠ i + 1 ∨ n = 3 ∨ n = 4) ∧ (n = 3 → d.word = 3) ∧ (n = 4 → d.word = 4)
  | .claim => (d.word = 1 ∨ d.word = 2) ∧ d.slot = none ∧ d.owner ≠ i + 1
  | .run | .fill _ => (d.word = 1 ∨ d.word = 2) ∧ d.slot = none ∧ d.owner = i + 1
  | .ready => (d.word = 1 ∨ d.word = 2) ∧ d.slot ≠ none ∧ d.owner = i + 1
  | .read => d.word = 3
  | .gave v => d.word = 3 ∧ d.slot = some v

structure Whole (d : Desk T) : Prop where
  empty : d.word = 0 → d.slot = none
  shown : d.word = 3 → d.slot ≠ none
  clear : d.slot = none → d.writes = 0
  full : d.slot ≠ none → d.writes = 1

structure Good (d : Desk T) (ts : List (Call T)) : Prop where
  whole : Whole d
  one : ∀ (i j : Nat) (t u : Call T), ts[i]? = some t → ts[j]? = some u → t.first → u.first → i = j
  fits : ∀ (i : Nat) (t : Call T), ts[i]? = some t → Fits d i t

theorem good_start {ts : List (Call T)} (h : ∀ t ∈ ts, t = .look ∨ t = .done) : Good new ts where
  whole := ⟨fun _ => rfl, fun h => (by cases h), fun _ => rfl, fun h => absurd rfl h⟩
  one i _ t _ hi _ ht _ := by rcases h t (mem_of_at hi) with rfl | rfl <;> exact ht.elim
  fits i t hi := by rcases h t (mem_of_at hi) with rfl | rfl <;> simp [Fits, new]

theorem first_word {d : Desk T} {i : Nat} {t : Call T} (h : Fits d i t) (hf : t.first) : d.word = 1 ∨ d.word = 2 := by
  cases t <;> first | exact hf.elim | exact h.1

theorem go_whole {d d' : Desk T} {i : Nat} {t t' : Call T} (h : Whole d) (hf : Fits d i t) (hg : Go i t d t' d') : Whole d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases hg <;> simp only [Fits] at hf <;> constructor <;> simp_all <;> omega

theorem go_fits {d d' : Desk T} {i : Nat} {t t' : Call T} (h : Whole d) (hf : Fits d i t) (hg : Go i t d t' d') : Fits d' i t' := by
  have h1 := h.empty
  cases hg <;> simp only [Fits] at hf ⊢ <;> simp_all <;> omega

theorem go_first {d d' : Desk T} {i : Nat} {t t' : Call T} (hg : Go i t d t' d') (hf : t'.first) : t.first ∨ d.word = 0 := by
  cases hg <;> simp_all [Call.first]

theorem go_other {d d' : Desk T} {i j : Nat} {t t' u : Call T} (hne : j ≠ i) (hf : Fits d i t) (hu : Fits d j u)
    (h1 : t.first → ¬ u.first) (hg : Go i t d t' d') : Fits d' j u := by
  cases hg <;> try exact hu
  all_goals cases u <;> simp_all [Fits, Call.first] <;> omega

theorem good_turn {d d' : Desk T} {ts ts' : List (Call T)} (h : Good d ts) (ht : Turn d ts d' ts') : Good d' ts' := by
  cases ht with
  | @go _ _ i t t' hi hm =>
    have hm : Go i t d t' d' := hm
    have hf := h.fits i t hi
    have hother : ∀ j u, j ≠ i → ts[j]? = some u → t.first → ¬ u.first := fun j u hne hj h1 h2 => hne (h.one j i u t hj hi h2 h1)
    have hnew : ∀ j u, j ≠ i → ts[j]? = some u → t'.first → ¬ u.first := by
      intro j u hne hj h1 h2
      rcases go_first hm h1 with h3 | h3
      · exact hother j u hne hj h3 h2
      · have := first_word (h.fits j u hj) h2; omega
    refine ⟨go_whole h.whole hf hm, fun a b u v ha hb hu hv => ?_, fun j u hj => ?_⟩
    · rcases set_at hi ha with ⟨rfl, rfl⟩ | ⟨h1, ha'⟩ <;> rcases set_at hi hb with ⟨rfl, rfl⟩ | ⟨h2, hb'⟩
      · rfl
      · exact absurd hv (hnew b v h2 hb' hu)
      · exact absurd hu (hnew a u h1 ha' hv)
      · exact h.one a b u v ha' hb' hu hv
    · rcases set_at hi hj with ⟨rfl, rfl⟩ | ⟨hne, hj⟩
      · exact go_fits h.whole hf hm
      · exact go_other hne hf (h.fits j u hj) (hother j u hne hj) hm

theorem good_turns {d d' : Desk T} {ts ts' : List (Call T)} (h : Good d ts) (ht : Turns d ts d' ts') : Good d' ts' := by
  induction ht with
  | refl => exact h
  | step _ hs ih => exact good_turn ih hs

abbrev Calls (ts : List (Call T)) : Prop := ∀ t ∈ ts, t = .look ∨ t = .done

theorem written_at_most_once {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') : d.writes ≤ 1 := by
  have := (good_turns (good_start h) ht).whole
  by_cases hs : d.slot = none
  · rw [this.clear hs]; omega
  · rw [this.full hs]; omega

theorem read_only_when_ready {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') {i : Nat}
    (hr : ts'[i]? = some .read) : d.word = 3 ∧ ∃ v, d.slot = some v := by
  have g := good_turns (good_start h) ht
  have h3 : d.word = 3 := g.fits i _ hr
  exact ⟨h3, Option.ne_none_iff_exists'.mp (g.whole.shown h3)⟩

theorem all_get_the_one_value {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') {i j : Nat} {v w : T}
    (hi : ts'[i]? = some (.gave v)) (hj : ts'[j]? = some (.gave w)) : v = w := by
  have g := good_turns (good_start h) ht
  have h1 := (g.fits i _ hi).2
  have h2 := (g.fits j _ hj).2
  rw [h1] at h2; exact Option.some.inj h2

theorem slot_never_races {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') : ¬ Racy ts' := by
  have g := good_turns (good_start h) ht
  rintro ⟨i, j, t, u, p, q, k, l, hne, hi, hj, hp, hq, _, _, hw⟩
  have key : ∀ (i j : Nat) (t u : Call T) (l : Kind), i ≠ j → ts'[i]? = some t → ts'[j]? = some u → access t = some (p, .write) →
      access u = some (p, l) → False := by
    intro i j t u l hne hi hj hp hq
    cases t <;> simp only [access, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, and_false] at hp
    have h1 := g.fits i _ hi
    cases u <;> simp only [access, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
    · exact hne (g.one i j _ _ hi hj trivial trivial)
    · have h2 : d.word = 3 := g.fits j _ hj
      rcases h1.1 with h | h <;> omega
  rcases hw with rfl | rfl
  · have : p = q := by
      cases t <;> simp only [Program.next, access, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
      all_goals cases u <;> simp only [Program.next, access, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      all_goals exact hp.1.symm.trans hq.1
    subst this
    exact key i j t u l hne hi hj hp hq
  · have : p = q := by
      cases t <;> simp only [Program.next, access, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hp
      all_goals cases u <;> simp only [Program.next, access, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hq
      all_goals exact hp.1.symm.trans hq.1
    subst this
    exact key j i u t k (Ne.symm hne) hj hi hq hp

theorem the_caller_that_runs_finds_itself {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') {i : Nat}
    (hr : ts'[i]? = some .run) : (d.word = 1 ∨ d.word = 2) ∧ d.owner = i + 1 := by
  have := (good_turns (good_start h) ht).fits i _ hr
  exact ⟨this.1, this.2.2⟩

theorem no_other_caller_traps {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') {i n : Nat}
    (hr : ts'[i]? = some (.saw n)) (hn : n = 1 ∨ n = 2) : d.owner ≠ i + 1 :=
  ((good_turns (good_start h) ht).fits i _ hr).1.resolve_right (by omega)

theorem poison_stays {d d' : Desk T} {ts ts' : List (Call T)} (h : Good d ts) (hp : d.word = 4) (ht : Turns d ts d' ts') :
    d'.word = 4 ∧ d'.slot = d.slot := by
  have key : Good d' ts' ∧ d'.word = 4 ∧ d'.slot = d.slot := by
    induction ht with
    | refl => exact ⟨h, hp, rfl⟩
    | step _ hs ih =>
      obtain ⟨g, h1, h2⟩ := ih
      refine ⟨good_turn g hs, ?_⟩
      cases hs with
      | go hi hm =>
        have hf := g.fits _ _ hi
        cases hm <;> simp only [Fits] at hf <;> simp_all
  exact key.2

theorem the_value_stays {d d' : Desk T} {ts ts' : List (Call T)} {v : T} (h : Good d ts) (hv : d.slot = some v) (ht : Turns d ts d' ts') :
    d'.slot = some v := by
  have key : Good d' ts' ∧ d'.slot = some v := by
    induction ht with
    | refl => exact ⟨h, hv⟩
    | step _ hs ih =>
      obtain ⟨g, h1⟩ := ih
      refine ⟨good_turn g hs, ?_⟩
      cases hs with
      | go hi hm =>
        have hf := g.fits _ _ hi
        cases hm <;> simp only [Fits] at hf <;> simp_all
  exact key.2

theorem a_panic_leaves_no_value {ts ts' : List (Call T)} {d : Desk T} (h : Calls ts) (ht : Turns new ts d ts') (hp : d.word = 4)
    {i : Nat} : ts'[i]? ≠ some .read ∧ ∀ v, ts'[i]? ≠ some (.gave v) := by
  have g := good_turns (good_start h) ht
  refine ⟨fun e => ?_, fun v e => ?_⟩
  · have : d.word = 3 := g.fits i _ e
    omega
  · have : d.word = 3 := (g.fits i _ e).1
    omega

end Core.Once
