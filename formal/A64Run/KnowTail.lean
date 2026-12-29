import A64Run.KnowCall

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def Valued (vs : List Got) : Prop := ∀ i n o, argAt vs i ≠ .own n o

section

variable {vs : List Got} (h : Valued vs) (M z z' : Mem)

include h

theorem str_z (i : Nat) : (argAt vs i).str M z = (argAt vs i).str M z' := by
  have h1 := h i
  generalize argAt vs i = g at h1
  cases g with
  | val v => cases v <;> rfl
  | own n o => exact absurd rfl (h1 n o)

theorem size_ok_z (s : Size) : s.ok M z vs = s.ok M z' vs := by
  induction s with
  | str i => simp only [Size.ok, str_z h M z z' i]
  | add a b ha hb => simp only [Size.ok, ha, hb]
  | mul a b ha hb => simp only [Size.ok, ha, hb]
  | sub a b ha hb => simp only [Size.ok, ha, hb]
  | min a b ha hb => simp only [Size.ok, ha, hb]
  | _ => rfl

theorem size_ev_z (r : BitVec 64) (s : Size) : s.ev M z vs r = s.ev M z' vs r := by
  induction s with
  | str i => simp only [Size.ev, str_z h M z z' i]
  | add a b ha hb => simp only [Size.ev, ha, hb]
  | mul a b ha hb => simp only [Size.ev, ha, hb]
  | sub a b ha hb => simp only [Size.ev, ha, hb]
  | min a b ha hb => simp only [Size.ev, ha, hb]
  | _ => rfl

theorem test_ok_z (t : Test) : t.ok M z vs = t.ok M z' vs := by
  induction t with
  | tt => rfl
  | eq a b => simp only [Test.ok, size_ok_z h M z z']
  | lt a b => simp only [Test.ok, size_ok_z h M z z']
  | not t ht => simp only [Test.ok, ht]
  | and a b ha hb => simp only [Test.ok, ha, hb]
  | or a b ha hb => simp only [Test.ok, ha, hb]

theorem test_ev_z (t : Test) : t.ev M z vs = t.ev M z' vs := by
  induction t with
  | tt => rfl
  | eq a b => simp only [Test.ev, size_ev_z h M z z']
  | lt a b => simp only [Test.ev, size_ev_z h M z z']
  | not t ht => simp only [Test.ev, ht]
  | and a b ha hb => simp only [Test.ev, ha, hb]
  | or a b ha hb => simp only [Test.ev, ha, hb]

theorem span_ok_z (p : Span) : p.ok M z vs = p.ok M z' vs := by
  simp only [Span.ok, size_ok_z h M z z', test_ok_z h M z z']

theorem asks_z (p : Span) : p.asks M z vs = p.asks M z' vs := by
  simp only [Span.asks, test_ev_z h M z z']

theorem from_z (p : Span) : p.from_ M z vs = p.from_ M z' vs := by
  simp only [Span.from_, size_ev_z h M z z']

theorem text_z (i : Nat) (d : BitVec 64) : (argAt vs i).text M z d = (argAt vs i).text M z' d := by
  have h1 := h i
  generalize argAt vs i = g at h1
  cases g with
  | val v => cases v <;> rfl
  | own n o => exact absurd rfl (h1 n o)

theorem len_z (p : Span) : p.len M z vs = p.len M z' vs := by
  unfold Span.len
  rw [size_ev_z h M z z', from_z h M z z', text_z h M z z']

theorem span_lent_z (p : Span) : p.lentOk M z vs = p.lentOk M z' vs := by
  simp only [Span.lentOk, asks_z h M z z', len_z h M z z', from_z h M z z']

theorem span_own_z (p : Span) : p.ownOk M z vs = p.ownOk M z' vs := by
  unfold Span.ownOk
  rw [asks_z h M z z']
  have h1 := h p.at_
  generalize argAt vs p.at_ = g at h1
  cases g with
  | val v => rfl
  | own n o => exact absurd rfl (h1 n o)

theorem pair_z (own : Bool) (p q : Span) : pairOk M z vs own p q = pairOk M z' vs own p q := by
  simp only [pairOk, asks_z h M z z', len_z h M z z', from_z h M z z']

theorem back_ok_z (b : Back) : b.ok M z vs = b.ok M z' vs := by
  cases b <;> simp only [Back.ok, size_ok_z h M z z']

theorem need_z (D : Deal) : D.needOk M z vs = D.needOk M z' vs := by
  simp only [Deal.needOk, back_ok_z h M z z', span_ok_z h M z z', span_lent_z h M z z']

theorem deal_lent_z (hp : HeapB) (D : Deal) : D.lentOk M z hp vs = D.lentOk M z' hp vs := by
  simp only [Deal.lentOk, need_z h M z z', pair_z h M z z']

theorem own_str_z : ownStr z vs = ownStr z' vs := by
  funext i
  unfold ownStr
  have h1 := h i
  generalize argAt vs i = g at h1
  cases g with
  | val v => rfl
  | own n o => exact absurd rfl (h1 n o)

theorem deal_own_z (D : Deal) : D.ownOk M z vs = D.ownOk M z' vs := by
  simp only [Deal.ownOk, span_own_z h M z z', own_str_z h z z', pair_z h M z z']

theorem said_z (r : BitVec 64) (b : Back) : b.said M z vs r = b.said M z' vs r := by
  cases b <;> first | rfl | simp only [Back.said, size_ev_z h M z z']

theorem given_z (D : Deal) (r : BitVec 64) : D.given M z vs r = D.given M z' vs r := by
  unfold Deal.given
  cases D.back <;> first | rfl | simp only [size_ev_z h M z z']

theorem write_z (r : BitVec 64) (p : Span) : p.write M z vs r = p.write M z' vs r := by
  simp only [Span.write, asks_z h M z z', len_z h M z z', from_z h M z z', size_ev_z h M z z']

theorem writes_z (D : Deal) (r : BitVec 64) : D.writes M z vs r = D.writes M z' vs r := by
  simp only [Deal.writes, write_z h M z z']

theorem lend_z (D : Deal) (hp : HeapB) (a : Answer) : D.lend M z hp vs a = D.lend M z' hp vs a := by
  funext x
  simp only [Deal.lend, given_z h M z z', writes_z h M z z']

theorem heap_z (D : Deal) (hp : HeapB) (a : Answer) : D.heap M z hp vs a = D.heap M z' hp vs a := by
  simp only [Deal.heap, given_z h M z z']

theorem cell_z (c : Nat × Nat × Width) : cellAt M z vs c = cellAt M z' vs c ∧ ∀ g, cellAt M z' vs c = some g → ∃ v, g = .val v := by
  unfold cellAt
  have h1 := h c.1
  generalize argAt vs c.1 = g at h1
  cases g with
  | val v =>
    refine ⟨by cases v <;> rfl, fun g hg => ?_⟩
    cases v with
    | w v => cases hg
    | x a =>
      obtain ⟨v, _, h2⟩ := Option.map_eq_some_iff.1 hg
      exact ⟨v, h2.symm⟩
  | own n o => exact absurd rfl (h1 n o)

theorem cells_z (cs : List (Nat × Nat × Width)) : cellsAt M z vs cs = cellsAt M z' vs cs ∧
    ∀ gs, cellsAt M z' vs cs = some gs → ∀ g, g ∈ gs → ∃ v, g = .val v := by
  induction cs with
  | nil => exact ⟨rfl, fun gs hg => by cases hg; exact fun g hg => by cases hg⟩
  | cons c t ih =>
    refine ⟨by simp only [cellsAt, (cell_z h M z z' c).1, ih.1], fun gs hg => ?_⟩
    simp only [cellsAt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hg
    obtain ⟨g, h1, gs', h2, rfl⟩ := hg
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (cell_z h M z z' c).2 _ h1
    · exact ih.2 gs' h2 x hx

theorem all_z (D : Deal) : D.all M z vs = D.all M z' vs := by
  simp only [Deal.all, (cells_z h M z z' D.cells).1]

theorem all_valued (D : Deal) {ws : List Got} (hw : D.all M z' vs = some ws) : Valued ws := by
  unfold Deal.all at hw
  obtain ⟨gs, h1, rfl⟩ := Option.map_eq_some_iff.1 hw
  have h2 := (cells_z h M z' z' D.cells).2 gs h1
  intro i n o hi
  unfold argAt at hi
  rw [List.getD_eq_getElem?_getD] at hi
  rcases Nat.lt_or_ge i vs.length with h3 | h3
  · rw [List.getElem?_append_left h3] at hi
    refine h i n o ?_
    unfold argAt
    rw [List.getD_eq_getElem?_getD]
    exact hi
  · rw [List.getElem?_append_right h3] at hi
    cases hx : gs[i - vs.length]? with
    | none => rw [hx] at hi; cases hi
    | some g =>
      rw [hx] at hi
      obtain ⟨v, rfl⟩ := h2 g (List.mem_of_getElem? hx)
      cases hi

end

theorem given_valued {ρ : Env} : ∀ {as : List Given}, (∀ a, a ∈ as → isOwn (some a) = false) → Valued (as.map (Given.ev ρ)) := by
  intro as ha i n o hi
  unfold argAt at hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hi
  cases hx : as[i]? with
  | none => rw [hx] at hi; cases hi
  | some g =>
    rw [hx] at hi
    have := ha g (List.mem_of_getElem? hx)
    cases g with
    | val w e => cases hi
    | own n e => cases this

theorem deal_run_z {n : Nat} {ρ : Env} {M : Mem} {hp : HeapB} (z z' : Mem) {pc g up : Nat} {D : Deal} {as : List Given}
    (ha : ∀ a, a ∈ as → isOwn (some a) = false) :
    (∀ l e, (Move.deal pc g D up as).run ⟨n, ρ, M, l, z', hp⟩ = .error e → (Move.deal pc g D up as).run ⟨n, ρ, M, l, z, hp⟩ = .error e) ∧
      ∀ a, ∃ y, ∀ l q, (Move.deal pc g D up as).run ⟨n, ρ, M, a :: l, z', hp⟩ = .ok q →
        (Move.deal pc g D up as).run ⟨n, ρ, M, a :: l, z, hp⟩ = .ok { q with z := y } := by
  have hv := given_valued (ρ := ρ) ha
  have hall := all_z hv M z z' D
  cases h1 : D.all M z' (as.map (Given.ev ρ)) with
  | none =>
    rw [h1] at hall
    refine ⟨fun l e he => ?_, fun a => ⟨z, fun l q hq => ?_⟩⟩
    · simp only [Move.run, h1] at he
      simp only [Move.run, hall]
      exact he
    · simp only [Move.run, h1] at hq
      cases hq
  | some vs =>
    rw [h1] at hall
    have hs := all_valued hv M z' D h1
    refine ⟨fun l e he => ?_, fun a => ⟨D.own M z vs up a, fun l q hq => ?_⟩⟩
    · simp only [Move.run, h1] at he
      simp only [Move.run, hall, deal_own_z hs M z z', deal_lent_z hs M z z', said_z hs M z z']
      split at he
      · rename_i k1
        rw [ite_eq_left k1]
        split at he
        · rename_i k2
          rw [ite_eq_left k2]
          split at he
          · rename_i k3
            rw [ite_eq_left k3]
            exact he
          · rename_i k3
            rw [ite_eq_right k3]
            cases l with
            | nil => exact he
            | cons a t =>
              dsimp only at he ⊢
              split at he
              · cases he
              · rename_i k4
                rw [ite_eq_right k4]
                exact he
        · rename_i k2
          rw [ite_eq_right k2]
          exact he
      · rename_i k1
        rw [ite_eq_right k1]
        exact he
    · simp only [Move.run, h1] at hq
      simp only [Move.run, hall, deal_own_z hs M z z', deal_lent_z hs M z z', said_z hs M z z', lend_z hs M z z', heap_z hs M z z']
      split at hq
      · rename_i k1
        rw [ite_eq_left k1]
        split at hq
        · rename_i k2
          rw [ite_eq_left k2]
          split at hq
          · cases hq
          · rename_i k3
            rw [ite_eq_right k3]
            split at hq
            · rename_i k4
              rw [ite_eq_left k4]
              cases hq
              rfl
            · cases hq
        · cases hq
      · cases hq

def Fn.bare (u : Fn) : Fn := { u with lo := 0, size := 0 }

theorem rel_bare {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (h : Rel u s0 ρ st m s) : Rel u.bare s0 ρ st noMem s := by
  refine ⟨fun ρ' hρ => ?_, fun o b h => by cases h⟩
  have c := h.core ρ' hρ
  refine ⟨c.regs, c.fl, c.vec, c.sp, c.spLe, fun d hd => ?_, c.out, c.mapped⟩
  obtain ⟨h1, h2, _⟩ := c.cells d hd
  refine ⟨h1, h2, ?_⟩
  show (decide (_ ≤ 0) || decide (0 + 0 ≤ d.off)) = true
  rw [decide_eq_true (by omega : 0 + 0 ≤ d.off), Bool.or_true]

theorem world_bare {u : Fn} {s0 : State} (h : World u s0) : World u.bare s0 :=
  ⟨h.spAl, h.stack, h.depthLt, h.depthAl, Nat.zero_le _, fun _ => rfl⟩

theorem giveE_bare {u : Fn} {st : St} {i : Nat} {w : Width} {g : Given} (h : giveE u.zone st i w = some g) (hg : isOwn (some g) = false) :
    giveE u.bare.zone st i w = some g := by
  cases w with
  | w => exact h
  | x =>
    unfold giveE at h ⊢
    dsimp only at h ⊢
    generalize getR st.regs i = r at h
    cases r
    case frame k =>
      dsimp only at h
      split at h
      · cases h
        cases hg
      · cases h
    case ptr k s e =>
      dsimp only at h
      split at h
      · cases h
        cases hg
      · cases h
    all_goals exact h

theorem giveAll_bare {u : Fn} {st : St} : ∀ (ws : List Width) (i : Nat) (as : List Given), giveAll u.zone st i ws = some as →
    (∀ a, a ∈ as → isOwn (some a) = false) → giveAll u.bare.zone st i ws = some as := by
  intro ws
  induction ws with
  | nil => exact fun _ _ h _ => h
  | cons w ws ih =>
    intro i as h ha
    simp only [giveAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
    obtain ⟨g, h1, gs, h2, rfl⟩ := h
    exact ⟨g, giveE_bare h1 (ha g (List.mem_cons_self ..)), gs, ih _ _ h2 (fun a h => ha a (List.mem_cons_of_mem _ h)), rfl⟩

end A64Run
