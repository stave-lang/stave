import Core.Once

open Model Threads

namespace Core.Once

abbrev Rule := Nat → Call Nat → Desk Nat → Call Nat → Desk Nat → Prop

inductive Goes (r : Rule) : Desk Nat → List (Call Nat) → Desk Nat → List (Call Nat) → Prop
  | rest {d ts} : Goes r d ts d ts
  | more {d d' d'' ts ts''} {t t' : Call Nat} (i : Nat) : ts[i]? = some t → r i t d t' d' → Goes r d' (ts.set i t') d'' ts'' →
      Goes r d ts d'' ts''

def two : List (Call Nat) := [.look, .look]

theorem two_calls : Calls two := by intro t ht; simp [two] at ht; exact .inl ht

inductive NoWait : Rule
  | go {i t d t' d'} : Go i t d t' d' → NoWait i t d t' d'
  | early {i d} : NoWait i (.saw 1) d .read d

theorem reading_before_the_last_state_races : ¬ ∀ d ts, Goes NoWait new two d ts → ¬ Racy ts := by
  intro h
  refine h ⟨1, 1, none, 0⟩ [.fill 7, .read] ?_ ⟨0, 1, _, _, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  exact .more 0 rfl (.go .look) (.more 0 rfl (.go (.take rfl)) (.more 0 rfl (.go .claim) (.more 1 rfl (.go .look)
    (.more 1 rfl .early (.more 0 rfl (.go .back) .rest)))))

inductive ReadyFirst : Rule
  | go {i t d t' d'} : Go i t d t' d' → ReadyFirst i t d t' d'
  | early {i v d} : ReadyFirst i .run d (.fill v) { d with word := 3 }

theorem the_last_state_before_the_write_races : ¬ ∀ d ts, Goes ReadyFirst new two d ts → ¬ Racy ts := by
  intro h
  refine h ⟨3, 1, none, 0⟩ [.fill 7, .read] ?_ ⟨0, 1, _, _, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  exact .more 0 rfl (.go .look) (.more 0 rfl (.go (.take rfl)) (.more 0 rfl (.go .claim) (.more 0 rfl .early
    (.more 1 rfl (.go .look) (.more 1 rfl (.go .see) .rest)))))

inductive LoadThenStore : Rule
  | go {i t d t' d'} : Go i t d t' d' → LoadThenStore i t d t' d'
  | store {i d} : LoadThenStore i (.saw 0) d .claim { d with word := 1 }

theorem a_load_and_a_store_let_two_callers_in : ¬ ∀ d ts, Goes LoadThenStore new two d ts → ¬ Racy ts := by
  intro h
  refine h ⟨1, 2, none, 0⟩ [.fill 7, .fill 8] ?_ ⟨0, 1, _, _, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩
  exact .more 0 rfl (.go .look) (.more 1 rfl (.go .look) (.more 0 rfl .store (.more 1 rfl .store (.more 0 rfl (.go .claim)
    (.more 1 rfl (.go .claim) (.more 0 rfl (.go .back) (.more 1 rfl (.go .back) .rest)))))))

theorem and_the_value_is_written_twice : ¬ ∀ d ts, Goes LoadThenStore new two d ts → d.writes ≤ 1 := by
  intro h
  refine absurd (h ⟨1, 2, some 8, 2⟩ [.ready, .ready] ?_) (by decide)
  exact .more 0 rfl (.go .look) (.more 1 rfl (.go .look) (.more 0 rfl .store (.more 1 rfl .store (.more 0 rfl (.go .claim)
    (.more 1 rfl (.go .claim) (.more 0 rfl (.go (.back (v := 7))) (.more 1 rfl (.go (.back (v := 8))) (.more 0 rfl (.go .fill) (.more 1 rfl (.go .fill) .rest)))))))))

inductive NoMark : Rule
  | go {i t d t' d'} : Go i t d t' d' → (t = .run → t' ≠ .trapped) → NoMark i t d t' d'
  | panic {i d} : NoMark i .run d .trapped d

structure Stuck (d : Desk Nat) (ts : List (Call Nat)) : Prop where
  word : d.word = 1 ∨ d.word = 2
  calls : ∀ t ∈ ts, t = .look ∨ t = .asleep ∨ t = .saw 1 ∨ t = .saw 2 ∨ t = .trapped ∨ t = .done

theorem stuck_stays {d d' : Desk Nat} {ts ts' : List (Call Nat)} (hg : Goes NoMark d ts d' ts') (h : Stuck d ts) : Stuck d' ts' := by
  induction hg with
  | rest => exact h
  | @more d d₁ _ ts _ t t' i hi hr _ ih =>
    obtain ⟨h1, h2⟩ := h
    refine ih ?_
    have ht := h2 t (mem_of_at hi)
    have key : (d₁.word = 1 ∨ d₁.word = 2) ∧ (t' = .look ∨ t' = .asleep ∨ t' = .saw 1 ∨ t' = .saw 2 ∨ t' = .trapped ∨ t' = .done) := by
      cases hr with
      | panic => simp at ht
      | go hr _ => cases hr <;> simp_all
    refine ⟨key.1, fun u hu => ?_⟩
    obtain ⟨j, hj⟩ := at_of_mem hu
    rcases set_at hi hj with ⟨_, rfl⟩ | ⟨_, hj⟩
    · exact key.2
    · exact h2 u (mem_of_at hj)

theorem without_the_mark_the_others_wait_for_ever : ∃ d ts, Goes NoMark new two d ts ∧
    ∀ d' ts', Goes NoMark d ts d' ts' → ∀ t ∈ ts', t ≠ .read ∧ ∀ v, t ≠ .gave v := by
  refine ⟨⟨2, 1, none, 0⟩, [.trapped, .asleep], ?_, fun d' ts' hg t ht => ?_⟩
  · exact .more 0 rfl (.go .look (by simp)) (.more 0 rfl (.go (.take rfl) (by simp)) (.more 0 rfl (.go .claim (by simp))
      (.more 1 rfl (.go .look (by simp)) (.more 1 rfl (.go (.mark (.inl rfl) (by decide) rfl) (by simp)) (.more 0 rfl .panic .rest)))))
  · have := (stuck_stays hg ⟨.inr rfl, by simp⟩).calls t ht
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end Core.Once
