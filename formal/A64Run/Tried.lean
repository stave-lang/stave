import A64Run.OutRule

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def Atom.tries : Atom → Bool
  | .stx .. => true
  | _ => false

def triesAt (w : BitVec 32) : Bool :=
  match decode w with
  | some i => (atomOf i).any Atom.tries
  | none => (relaxed w).any Atom.tries

theorem tries_word {w : BitVec 32} {i : Instr} {a : Atom} (h : decode w = some i) (ha : atomOf i = some a) (ht : a.tries = true) : triesAt w = true := by
  unfold triesAt
  rw [h]
  dsimp only
  rw [ha]
  exact ht

theorem tries_lax {w : BitVec 32} {a : Atom} (h : decode w = none) (ha : relaxed w = some a) (ht : a.tries = true) : triesAt w = true := by
  unfold triesAt
  rw [h]
  dsimp only
  rw [ha]
  exact ht

def Failed (t : State) : Prop := spare t = true ∧ ∃ w, t.readU32 t.pc = some w ∧ triesAt w = true

def Ahead (s : State) : Prop := ∃ i t, runN i s = some t ∧ Failed t

def LastBy (n : Nat) (s : State) : Prop := ∀ i t, runN i s = some t → Failed t → i < n

def ExclEnds (s : State) : Prop := ∃ n, LastBy n s

theorem ahead_late {i : Nat} {s t : State} (h : runN i s = some t) : Ahead t → Ahead s := by
  rintro ⟨j, v, h1, h2⟩
  exact ⟨i + j, v, by rw [runN_of h]; exact h1, h2⟩

theorem last_late {n i : Nat} {s t : State} (h : runN i s = some t) (hi : 1 ≤ i) (hn : LastBy n s) : LastBy (n - 1) t := by
  intro j v h1 h2
  have := hn (i + j) v (by rw [runN_of h]; exact h1) h2
  omega

theorem last_ahead {n : Nat} {s : State} (hn : LastBy n s) : Ahead s → 0 < n := by
  rintro ⟨i, t, h1, h2⟩
  exact Nat.zero_lt_of_lt (hn i t h1 h2)

def Move.mark : Move → Option Bool
  | .free (k := b) => some b
  | .ask .. | .deal .. => some false
  | _ => none

def Move.size : Move → Nat
  | .ask .. | .deal .. => 2
  | .store .. | .live .. => 0
  | _ => 1

def Fits (F : Prop) : List Move → List Answer → Prop
  | [], as => as = []
  | m :: l, as => as = [] ∨ match m.mark with
    | none => Fits F l as
    | some b => ∃ a t, as = a :: t ∧ (b = true → a.r = 0#64 ∨ F) ∧ Fits F l t

theorem fits_nil {F : Prop} {l : List Move} : Fits F l [] := by
  cases l with
  | nil => rfl
  | cons m l => exact .inl rfl

theorem fits_mono {F G : Prop} (h : F → G) : ∀ {l : List Move} {as : List Answer}, Fits F l as → Fits G l as
  | [], _, h1 => h1
  | m :: l, as, h1 => by
    rcases h1 with h1 | h1
    · exact .inl h1
    · refine .inr ?_
      cases hm : m.mark with
      | none =>
        rw [hm] at h1
        exact fits_mono h h1
      | some b =>
        rw [hm] at h1
        obtain ⟨a, t, h2, h3, h4⟩ := h1
        exact ⟨a, t, h2, fun hb => (h3 hb).imp_right h, fits_mono h h4⟩

theorem fits_left {F : Prop} {l' : List Move} : ∀ {l : List Move} {as : List Answer}, Fits F l as → Fits F (l ++ l') as
  | [], _, h1 => by
    cases h1
    exact fits_nil
  | m :: l, as, h1 => by
    rcases h1 with h1 | h1
    · exact .inl h1
    · refine .inr ?_
      cases hm : m.mark with
      | none =>
        rw [hm] at h1
        exact fits_left h1
      | some b =>
        rw [hm] at h1
        obtain ⟨a, t, h2, h3, h4⟩ := h1
        exact ⟨a, t, h2, h3, fits_left h4⟩

theorem run_mark {m : Move} {q q' : Now} (h : m.run q = .ok q') :
    q'.n = q.n + m.size ∧ ((m.mark = none ∧ q'.ans = q.ans) ∨ ∃ b a, m.mark = some b ∧ q.ans = a :: q'.ans ∧ (b = true → q'.ρ = q.ρ.set q.n (.x a.r))) := by
  cases m with
  | bind w r =>
    simp only [Move.run, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | load pc l a =>
    simp only [Move.run] at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · cases h
  | store pc mw a w v =>
    simp only [Move.run] at h
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · cases h
  | ask pc g =>
    simp only [Move.run] at h
    split at h
    · cases h
    · rename_i a t e
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, .inr ⟨false, a, rfl, e, nofun⟩⟩
  | deal pc g D up as =>
    simp only [Move.run] at h
    split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · rename_i a t e
              split at h
              · simp only [Except.ok.injEq] at h
                subst h
                exact ⟨rfl, .inr ⟨false, a, rfl, e, nofun⟩⟩
              · cases h
        · cases h
      · cases h
  | live pc a =>
    simp only [Move.run] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | fop w g as =>
    simp only [Move.run, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | free =>
    rename_i k
    simp only [Move.run] at h
    split at h
    · cases h
    · rename_i a t e
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, .inr ⟨k, a, rfl, e, fun _ => rfl⟩⟩

theorem fits_more {F G : Prop} (hG : G → F) {l' : List Move} {as1 : List Answer} (h1 : Fits G l' as1) :
    ∀ {l : List Move} {q q' : Now}, runs l q = .ok q' → q'.ans = [] → Fits F l q.ans → Fits F (l ++ l') (q.ans ++ as1)
  | [], q, q', h, h0, _ => by
    cases h
    rw [h0]
    exact fits_mono hG h1
  | m :: l, q, q', h, h0, hf => by
    unfold runs at h
    split at h
    · rename_i q1 hq
      refine .inr ?_
      rcases (run_mark hq).2 with ⟨h2, h3⟩ | ⟨b, a, h2, h3, _⟩
      · have h4 : Fits F l q1.ans := by
          rw [h3]
          rcases hf with hf | hf
          · rw [hf]
            exact fits_nil
          · rw [h2] at hf
            exact hf
        have h5 := fits_more hG h1 h h0 h4
        rw [h3] at h5
        rw [h2]
        exact h5
      · rw [h3] at hf ⊢
        rcases hf with hf | hf
        · cases hf
        · rw [h2] at hf ⊢
          obtain ⟨a', t, h4, h5, h6⟩ := hf
          cases h4
          exact ⟨a, q1.ans ++ as1, rfl, h5, fits_more hG h1 h h0 h6⟩
    · cases h

theorem fits_join {F G : Prop} (hG : G → F) {l l' : List Move} {as0 as1 : List Answer} {n : Nat} {ρ : Env} {M m : Mem} {hp : HeapB} {q' : Now}
    (h : runs l ⟨n, ρ, M, as0 ++ [], m, hp⟩ = .ok q') (h0 : Fits F l as0) (h1 : Fits G l' as1) (hq : q'.ans = [] := by rfl) : Fits F (l ++ l') (as0 ++ as1) := by
  rw [List.append_nil] at h
  exact fits_more hG h1 h hq h0

theorem fits_ask {F : Prop} {m : Move} {a : Answer} (h : m.mark = some false) : Fits F [m] [a] := by
  refine .inr ?_
  rw [h]
  exact ⟨a, [], rfl, nofun, rfl⟩

theorem fits_live {F : Prop} {pc : Nat} {e : E} {l : List Move} {as : List Answer} (h : Fits F l as) : Fits F (.live pc e :: l) as := .inr h

theorem fits_quiet {F : Prop} : ∀ {l : List Move} {as : List Answer}, Fits F l as → quiet l = true → as = []
  | [], _, h, _ => h
  | m :: l, as, h, hq => by
    have h1 : (!m.takes && quiet l) = true := hq
    rw [Bool.and_eq_true] at h1
    rcases h with h | h
    · exact h
    · cases m <;> first | exact fits_quiet h h1.2 | exact absurd h1.1 Bool.false_ne_true

def triedM : List Move → Nat → List Nat
  | [], _ => []
  | m :: l, n => (if m.mark = some true then [n] else []) ++ triedM l (n + m.size)

theorem run_agree {m : Move} {q q' : Now} (h : m.run q = .ok q') : Agree q.n q'.ρ q.ρ := by
  have two (x y : Val) : Agree q.n ((q.ρ.set q.n x).set (q.n + 1) y) q.ρ :=
    ((Agree.set (Agree.refl _ _)).1.le (Nat.le_succ _)).trans (Agree.set (Agree.refl _ _)).1
  cases m <;> simp only [Move.run] at h <;> (repeat' split at h) <;> (first | (cases h; done) | skip) <;>
    simp only [Except.ok.injEq] at h <;> subst h <;> first | exact Agree.refl _ _ | exact (Agree.set (Agree.refl _ _)).1 | exact two _ _

theorem run_keeps : ∀ {l : List Move} {q q' : Now}, runs l q = .ok q' → q.n ≤ q'.n ∧ Agree q.n q'.ρ q.ρ
  | [], _, _, h => by
    cases h
    exact ⟨Nat.le_refl _, Agree.refl _ _⟩
  | m :: l, q, q', h => by
    unfold runs at h
    split at h
    · rename_i q1 hq
      obtain ⟨h1, h2⟩ := run_keeps h
      have h3 := (run_mark hq).1
      exact ⟨by omega, (h2.le (by omega)).trans (run_agree hq)⟩
    · cases h

theorem fits_zero {F : Prop} (hF : ¬ F) : ∀ {l : List Move} {q q' : Now}, runs l q = .ok q' → q'.ans = [] → Fits F l q.ans → ∀ i, i ∈ triedM l q.n → q'.ρ i = .x 0#64
  | [], _, _, _, _, _, i, hi => by cases hi
  | m :: l, q, q', h, h0, hf, i, hi => by
    unfold runs at h
    split at h
    · rename_i q1 hq
      obtain ⟨hn, hm⟩ := run_mark hq
      unfold triedM at hi
      rw [List.mem_append] at hi
      rcases hm with ⟨h2, h3⟩ | ⟨b, a, h2, h3, hb⟩
      · rcases hi with hi | hi
        · rw [h2, ite_eq_right (by nofun)] at hi
          cases hi
        · refine fits_zero hF h h0 ?_ i (by rw [hn]; exact hi)
          rw [h3]
          rcases hf with hf | hf
          · rw [hf]
            exact fits_nil
          · rw [h2] at hf
            exact hf
      · rw [h3] at hf
        rcases hf with hf | hf
        · cases hf
        rw [h2] at hf
        obtain ⟨a', t, h4, h5, h6⟩ := hf
        cases h4
        rcases hi with hi | hi
        · cases b with
          | false =>
            rw [h2, ite_eq_right (by nofun)] at hi
            cases hi
          | true =>
            rw [h2, ite_eq_left rfl] at hi
            cases List.mem_singleton.1 hi
            have h7 : m.size = 1 := by
              cases m with
              | free => rfl
              | _ => cases h2
            rw [(run_keeps h).2 q.n (by omega), hb rfl, (Agree.set (Agree.refl _ _)).2]
            exact congrArg Val.x ((h5 rfl).resolve_right hF)
        · exact fits_zero hF h h0 h6 i (by rw [hn]; exact hi)
    · cases h

end A64Run
