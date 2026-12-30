import A64Safe.HeapDeal

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Heap

open A64 A64Run A64Safe

theorem rests_of {e : Halt} {pc : Nat} {q : Prop} (h : e = .inner ∨ e = .asked ∨ (e = .gone pc ∧ q)) : Halt.rests e = true := by
  rcases h with rfl | rfl | ⟨rfl, _⟩ <;> rfl

theorem moves_h {P : Plan} (hf : Fixed P.E1) {Z : List (BitVec 64)} {K : Nat → Env → Nat → Nat → Blocks1 → Prop} (l : List Move) :
    ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {H : HeapB} {L A : Nat} {N : Blocks1} {hs : List (Note × Keep)},
    Good P.E1 L A N M H → MovesH P Z K l n ρ L A N hs →
    ((∃ q L' A' N', runs l ⟨n, ρ, M, ans, z, H⟩ = .ok q ∧ K q.n q.ρ L' A' N' ∧ Good P.E1 L' A' N' q.M q.hp) ∨
      ∃ e, runs l ⟨n, ρ, M, ans, z, H⟩ = .error e ∧ Halt.rests e = true) ∧
      (P.strict = true → calmMoves l ⟨n, ρ, M, ans, z, H⟩) := by
  induction l with
  | nil => exact fun hg h => ⟨.inl ⟨_, _, _, _, rfl, h, hg⟩, fun _ => trivial⟩
  | cons s t ih =>
    intro n ρ M ans z H L A N hs hg h
    cases s with
    | bind w r =>
      obtain ⟨h1, h2⟩ := asked_use (trapR_and ρ w r _) h
      obtain ⟨h3, h4⟩ := ih (ans := ans) (z := z) hg (rhs_use (h2 (r.ev ρ w)))
      exact ⟨h3, fun hs => ⟨h1 hs, h4 hs⟩⟩
    | load pc l a =>
      cases hs with
      | nil => exact h.elim
      | cons nt hs =>
        obtain ⟨nt, how⟩ := nt
        obtain ⟨h1, h2, h3⟩ := asked_use (trapE_and ρ a .x _) h
        obtain ⟨x, h4, h5⟩ := raw_some l (s := { State.empty with mem := M }) (at_mapped hg h2)
        have h6 : l.get M (a.ev ρ .x) = some (of64 l.wd x) := by
          show (l.raw _ _).map _ = _
          rw [h4]
          rfl
        have h7 := got_use hg h2 h6 (h3 (of64 l.wd x))
        have h8 := fits_use h7 fun hs => Nat.lt_of_le_of_lt (of64_le l.wd x) (h5 hs)
        obtain ⟨h9, h10⟩ := ih (ans := ans) (z := z) hg h8
        simp only [runs, Move.run, h6, calmMoves]
        exact ⟨h9, fun hs => ⟨h1 hs, h10 hs⟩⟩
    | store pc mw a w v =>
      cases hs with
      | nil => exact h.elim
      | cons nt hs =>
        obtain ⟨nt, how⟩ := nt
        obtain ⟨h1, h2, h3⟩ := asked_use (trapEE_and ρ a v .x w _) h
        obtain ⟨L', h4, h5, h6⟩ := store_ok hf hg h2 h3
        obtain ⟨h9, h10⟩ := ih (ans := ans) (z := z) h5 h6
        simp only [runs, Move.run, h4, calmMoves]
        exact ⟨h9, fun hs => ⟨h1 hs, h10 hs⟩⟩
    | ask pc g =>
      cases ans with
      | nil => exact ⟨.inr ⟨_, rfl, rfl⟩, fun _ => ⟨trivial, trivial⟩⟩
      | cons a u =>
        obtain ⟨h9, h10⟩ := ih (ans := u) (z := z) (good_ask hg a) (by
          have h' := h a.r a.d N
          split at h'
          · exact h'
          · exact h' _ (Nat.le_refl _))
        exact ⟨h9, fun hs => ⟨trivial, h10 hs⟩⟩
    | deal pc g D up as =>
      obtain ⟨h1, h2⟩ := asked_use (trapG_and ρ as _) h
      rcases deal_h (pc := pc) (g := g) (up := up) (ans := ans) (z := z) (n := n) hf hg h2 with ⟨e, h3, h4⟩ | ⟨v, d, M', u, z', H', L', A', N', hs', h3, h4, h5⟩
      · simp only [runs, h3, calmMoves]
        exact ⟨.inr ⟨e, rfl, rests_of h4⟩, fun hs => ⟨h1 hs, trivial⟩⟩
      · obtain ⟨h9, h10⟩ := ih (ans := u) (z := z') h5 h4
        simp only [runs, h3, calmMoves]
        exact ⟨h9, fun hs => ⟨h1 hs, h10 hs⟩⟩
    | live pc a =>
      obtain ⟨h1, h2, h3⟩ := asked_use (trapE_and ρ a .x _) h
      have h4 : (Move.live pc a).run ⟨n, ρ, M, ans, z, H⟩ = .ok ⟨n, ρ, M, ans, z, H⟩ := ite_eq_right fun hh => h2 (beq_iff_eq.1 hh)
      obtain ⟨h9, h10⟩ := ih (ans := ans) (z := z) hg h3
      simp only [runs, h4, calmMoves]
      exact ⟨h9, fun hs => ⟨h1 hs, h10 hs⟩⟩
    | fop w g as =>
      obtain ⟨h1, h2⟩ := asked_use (trapL_and ρ as _) h
      obtain ⟨h3, h4⟩ := ih (ans := ans) (z := z) hg (h2 (fopT w g (argVals ρ as)))
      exact ⟨h3, fun hs => ⟨h1 hs, h4 hs⟩⟩
    | free =>
      cases ans with
      | nil => exact ⟨.inr ⟨_, rfl, rfl⟩, fun _ => ⟨trivial, trivial⟩⟩
      | cons a u =>
        obtain ⟨h9, h10⟩ := ih (ans := u) (z := z) hg (h a.r)
        exact ⟨h9, fun hs => ⟨trivial, h10 hs⟩⟩

def LessP (P : Plan) (cur : List Nat) (h : Nat) (as : List Val) (zs : List (BitVec 64)) : Prop :=
  P.d ≠ 0 → Lx P.d (P.mes h as zs) cur ∧ (P.many = true → Small P.cap P.d (P.mes h as zs))

theorem lands_use {P : Plan} {cur : List Nat} {h : Nat} {as : List Val} {zs : List (BitVec 64)} {k : Prop} (hl : lands P cur h as zs k) :
    k ∧ LessP P cur h as zs := by
  unfold lands at hl
  unfold LessP
  split at hl
  · rename_i h0
    exact ⟨hl, fun h => absurd h0 h⟩
  · rename_i d h0
    refine ⟨hl.1, fun _ => ⟨h0 ▸ hl.2.1, fun hm => ?_⟩⟩
    have h1 := hl.2.2
    rw [hm] at h1
    exact h0 ▸ h1

theorem body_h {P : Plan} {rw : Width} (hrw : rw = P.ret) {C : Calls} {M : Mem} {L A : Nat} {N : Blocks1} {Z : List (BitVec 64)} {cur : List Nat} {H : HeapB} (hg : Good P.E1 L A N M H) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem} {h : Tree}, BodyH P Z cur p n ρ L A N h →
    ((∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨
      (∃ h as m' zs, p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ P.I h as zs L A N ∧ LessP P cur h as zs) ∨
      (plain p = false ∧ p.go (rw := rw) (C.on M) n ρ m = .error .inner)) ∧
      (P.strict = true → calmBody rw (C.on M) p n ρ m) := by
  subst hrw
  induction p with
  | ret e =>
    intro n ρ m h hb
    obtain ⟨h1, _⟩ := asked_use (trapE_and ρ e P.ret _) hb
    exact ⟨.inl ⟨_, rfl⟩, h1⟩
  | bind w r k ih =>
    intro n ρ m h hb
    obtain ⟨h1, h2⟩ := asked_use (trapR_and ρ w r _) hb
    obtain ⟨h3, h4⟩ := ih (m := m) (rhs_use (h2 (r.ev ρ w)))
    exact ⟨h3, fun hs => ⟨h1 hs, h4 hs⟩⟩
  | ite c t f iht ihf =>
    intro n ρ m h hb
    cases h with
    | nil => exact hb.elim
    | land _ => exact hb.elim
    | one _ _ _ => exact hb.elim
    | two ht hf =>
      obtain ⟨h1, h2, h3⟩ := asked_use (trapC_and ρ c _) hb
      unfold Prog.go calmBody plain
      cases hc : c.ev ρ with
      | true =>
        obtain ⟨h4, h5⟩ := iht (m := m) (h2 ((cnd_iff ρ c).2 hc))
        refine ⟨?_, fun hs => ⟨h1 hs, h5 hs⟩⟩
        rcases h4 with h4 | h4 | ⟨h4, h6⟩
        · exact .inl h4
        · exact .inr (.inl h4)
        · exact .inr (.inr ⟨by rw [h4]; rfl, h6⟩)
      | false =>
        obtain ⟨h4, h5⟩ := ihf (m := m) (h3 (cnd_not ρ c hc))
        refine ⟨?_, fun hs => ⟨h1 hs, h5 hs⟩⟩
        rcases h4 with h4 | h4 | ⟨h4, h6⟩
        · exact .inl h4
        · exact .inr (.inl h4)
        · exact .inr (.inr ⟨by rw [h4, Bool.and_false], h6⟩)
  | jump h as =>
    intro n ρ m ht hb
    cases ht with
    | nil => exact hb.elim
    | one _ _ _ => exact hb.elim
    | two _ _ => exact hb.elim
    | land zs =>
      obtain ⟨h1, h2⟩ := asked_use (trapL_and ρ as _) hb
      obtain ⟨h3, h4⟩ := lands_use h2
      exact ⟨.inr (.inl ⟨_, _, _, _, rfl, h3, h4⟩), h1⟩
  | callT w g as k ih =>
    intro n ρ m h hb
    obtain ⟨h1, h2⟩ := asked_use (trapL_and ρ as _) hb
    obtain ⟨h3, h4⟩ := ih (m := m) (h2 _)
    exact ⟨h3, fun hs => ⟨h1 hs, h4 hs⟩⟩
  | callP w g as k ih =>
    intro n ρ m h hb
    unfold BodyH at hb
    split at hb
    · rename_i a u nt how h' hgo
      have hgo : ¬ g < outBase := fun hh => by
        have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
        rw [this] at hgo
        exact Bool.noConfusion hgo
      generalize hl : pullOf w (g - outBase) = l at hb
      obtain ⟨h1, h2, h3⟩ := asked_use (trapE_and ρ a .x _) hb
      obtain ⟨x, h4, h5⟩ := raw_some l (s := { State.empty with mem := M }) (at_mapped hg h2)
      have h6 : (l.raw { State.empty with mem := M } (a.ev ρ .x)).map (of64 w) = some (of64 w x) := by
        rw [h4]
        rfl
      have h7 := got_use hg h2 h6 (h3 (of64 w x))
      have h8 := fits_use h7 fun hs => Nat.lt_of_le_of_lt (of64_le w x) (h5 hs)
      have h9 : (C.on M).p w g (argVals ρ ((.x, a) :: u)) = some (of64 w x) := by
        show (if g < outBase then _ else _) = _
        rw [ite_eq_right hgo]
        show ((pullOf w (g - outBase)).raw _ _).map _ = _
        rw [hl]
        exact h6
      obtain ⟨h10, h11⟩ := ih (m := m) h8
      have h12 : plain (.callP w g ((.x, a) :: u) k) = plain k := by
        show (!decide (g < outBase) && plain k) = plain k
        rw [decide_eq_false hgo]
        rfl
      unfold Prog.go calmBody
      rw [h9, h12]
      exact ⟨h10, fun hs => ⟨h1 hs, h11 hs⟩⟩
    · exact hb.elim
  | load w off k ih =>
    intro n ρ m h hb
    unfold Prog.go calmBody
    cases ldW m (off.ev ρ .x) w with
    | none => exact ⟨.inr (.inr ⟨rfl, rfl⟩), fun _ => trivial⟩
    | some v =>
      obtain ⟨h3, h4⟩ := ih (m := m) (hb v)
      refine ⟨?_, h4⟩
      rcases h3 with h3 | h3 | ⟨_, h3⟩
      · exact .inl h3
      · exact .inr (.inl h3)
      · exact .inr (.inr ⟨rfl, h3⟩)
  | store w size off v k ih =>
    intro n ρ m h hb
    unfold Prog.go calmBody
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact ⟨.inr (.inr ⟨rfl, rfl⟩), fun _ => trivial⟩
    | some m' =>
      obtain ⟨h3, h4⟩ := ih (m := m') hb
      refine ⟨?_, h4⟩
      rcases h3 with h3 | h3 | ⟨_, h3⟩
      · exact .inl h3
      · exact .inr (.inl h3)
      · exact .inr (.inr ⟨rfl, h3⟩)
  | loadN hf off k ih =>
    intro n ρ m h hb
    unfold Prog.go calmBody
    cases hv : ldN m (off.ev ρ .x) hf with
    | none => exact ⟨.inr (.inr ⟨rfl, rfl⟩), fun _ => trivial⟩
    | some v =>
      obtain ⟨h3, h4⟩ := ih (m := m) (hb v (ldN_lt hv))
      refine ⟨?_, h4⟩
      rcases h3 with h3 | h3 | ⟨_, h3⟩
      · exact .inl h3
      · exact .inr (.inl h3)
      · exact .inr (.inr ⟨rfl, h3⟩)
  | storeN hf size off v k ih =>
    intro n ρ m h hb
    unfold Prog.go calmBody
    cases stN size m (off.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact ⟨.inr (.inr ⟨rfl, rfl⟩), fun _ => trivial⟩
    | some m' =>
      obtain ⟨h3, h4⟩ := ih (m := m') hb
      refine ⟨?_, h4⟩
      rcases h3 with h3 | h3 | ⟨_, h3⟩
      · exact .inl h3
      · exact .inr (.inl h3)
      · exact .inr (.inr ⟨rfl, h3⟩)

theorem lx_wf (d : Nat) : ∀ xs, Acc (Lx d) xs := by
  induction d with
  | zero => exact fun xs => ⟨_, fun y h => h.elim⟩
  | succ d ih =>
    have key (n : Nat) : ∀ tl : List Nat, Acc (Lx d) tl → ∀ xs, xs.headD 0 = n → xs.tail = tl → Acc (Lx (d + 1)) xs := by
      induction n using Nat.strongRecOn with
      | _ n hn =>
        intro tl ht
        induction ht with
        | intro tl _ h2 =>
          intro xs h3 h4
          refine ⟨_, fun ys hy => ?_⟩
          rcases hy with hy | ⟨hy, hz⟩
          · exact hn _ (h3 ▸ hy) _ (ih _) ys rfl rfl
          · exact h2 _ (h4 ▸ hz) ys (hy.trans h3) rfl
    exact fun xs => key _ _ (ih _) xs rfl rfl

abbrev Hints := List (List (Note × Keep) × Tree)

def hintAt (H : Hints) (h : Nat) : List (Note × Keep) × Tree := H.getD h ([], .nil)

section

variable {P : Plan} {rw : Width} {C : Calls} {bs : List Blk} {T : Hints}

theorem stays_h (hf : Fixed P.E1) (hrw : rw = P.ret) (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {H : HeapB} {Z : List (BitVec 64)} {L A : Nat} {N : Blocks1}, P.I h as Z L A N → Good P.E1 L A N M H →
      (∀ pc, outer rw C bs k h as m M ans H ≠ .error (.outside pc)) ∧ (P.strict = true → Calm rw C bs k h as m M ans H) := by
  induction k with
  | zero => exact fun _ _ => ⟨fun pc h => (by cases h), fun _ => trivial⟩
  | succ k ih =>
    intro h as m M ans H Z L A N hi hg
    obtain ⟨h1, h2⟩ := moves_h hf (ans := ans) (z := m) (blockAt bs h).moves hg (hb h as Z L A N hi)
    rcases h1 with ⟨q, L', A', N', h3, h4, h5⟩ | ⟨e, h3, he⟩
    · obtain ⟨h6, h7⟩ := body_h hrw (C := C) h5 (blockAt bs h).body (m := q.z) h4
      rcases h6 with ⟨r, h8⟩ | ⟨h', as', m', zs, h8, h9, _⟩ | ⟨_, h8⟩
      · unfold outer Calm
        rw [h3]
        dsimp only
        rw [h8]
        exact ⟨fun pc h => (by cases h), fun hs => ⟨h2 hs, h7 hs, trivial⟩⟩
      · obtain ⟨h10, h11⟩ := ih (m := m') (ans := q.ans) h9 h5
        unfold outer Calm
        rw [h3]
        dsimp only
        rw [h8]
        exact ⟨h10, fun hs => ⟨h2 hs, h7 hs, h11 hs⟩⟩
      · unfold outer Calm
        rw [h3]
        dsimp only
        rw [h8]
        exact ⟨fun pc h => (by cases h), fun hs => ⟨h2 hs, h7 hs, trivial⟩⟩
    · unfold outer Calm
      rw [h3]
      exact ⟨fun pc h => (by cases h; cases he), fun hs => ⟨h2 hs, trivial⟩⟩

def lexN (cap : Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | d + 1, xs => xs.headD 0 * cap ^ d + lexN cap d xs.tail

theorem lexN_top {cap : Nat} : ∀ {d : Nat} {xs : List Nat}, Small cap d xs → lexN cap d xs < cap ^ d
  | 0, _, _ => Nat.one_pos
  | d + 1, xs, h => by
    have h1 := lexN_top h.2
    have h2 : (xs.headD 0 + 1) * cap ^ d ≤ cap * cap ^ d := Nat.mul_le_mul_right _ h.1
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [Nat.pow_succ, Nat.mul_comm (cap ^ d) cap]
    unfold lexN
    omega

theorem lexN_less {cap : Nat} : ∀ {d : Nat} {xs ys : List Nat}, Small cap d xs → Lx d xs ys → lexN cap d xs < lexN cap d ys
  | 0, _, _, _, h => h.elim
  | d + 1, xs, ys, h, h1 => by
    unfold lexN
    rcases h1 with h1 | ⟨h1, h2⟩
    · have h3 := lexN_top h.2
      have h4 : (xs.headD 0 + 1) * cap ^ d ≤ ys.headD 0 * cap ^ d := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    · have := lexN_less h.2 h2
      rw [h1]
      omega

theorem ends_many (hf : Fixed P.E1) (hrw : rw = P.ret) (hd : P.d ≠ 0) (hm : P.many = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {H : HeapB} {Z : List (BitVec 64)} {L A : Nat} {N : Blocks1}, P.I h as Z L A N → Good P.E1 L A N M H →
      lexN P.cap P.d (P.mes h as Z) < k → outer rw C bs k h as m M ans H ≠ .error .fuel := by
  induction k with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro h as m M ans H Z L A N hi hg hk he
    obtain ⟨h1, _⟩ := moves_h hf (ans := ans) (z := m) (blockAt bs h).moves hg (hb h as Z L A N hi)
    unfold outer at he
    rcases h1 with ⟨q, L', A', N', h3, h4, h5⟩ | ⟨e, h3, h6⟩
    · obtain ⟨h6, _⟩ := body_h hrw (C := C) h5 (blockAt bs h).body (m := q.z) h4
      rw [h3] at he
      dsimp only at he
      rcases h6 with ⟨r, h8⟩ | ⟨h', as', m', zs, h8, h9, h10⟩ | ⟨_, h8⟩
      · rw [h8] at he; cases he
      · rw [h8] at he
        obtain ⟨h11, h12⟩ := h10 hd
        exact ih h9 h5 (Nat.lt_of_lt_of_le (lexN_less (h12 hm) h11) (Nat.le_of_lt_succ hk)) he
      · rw [h8] at he; cases he
    · rw [h3] at he
      cases he
      cases h6

theorem ends_first (hf : Fixed P.E1) (hrw : rw = P.ret) (hd : P.d ≠ 0) (hm : P.many = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N)
    {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {H : HeapB} {Z : List (BitVec 64)} {L A : Nat} {N : Blocks1} (hi : P.I h as Z L A N) (hg : Good P.E1 L A N M H) :
    outer rw C bs (lexN P.cap P.d (P.mes h as Z) + 1) h as m M ans H ≠ .error .fuel :=
  ends_many hf hrw hd hm hb _ hi hg (Nat.lt_succ_self _)

def lone : Move → Bool
  | .ask _ _ | .deal _ _ _ _ _ | .free => false
  | .bind .. | .load .. | .store .. | .live .. | .fop .. => true

def quietBlk (b : Blk) : Bool := plain b.body && b.moves.all lone

theorem lone_runs (l : List Move) (hl : l.all lone = true) : ∀ q : Now, (∀ e, runs l q = .error e → Halt.rests e = false) ∧ ∀ q', runs l q = .ok q' → q'.ans = q.ans := by
  induction l with
  | nil => exact fun q => ⟨fun e h => (by cases h), fun q' h => by cases h; rfl⟩
  | cons s l ihl =>
    intro q
    rw [List.all_cons, Bool.and_eq_true] at hl
    unfold runs
    cases hr : s.run q with
    | ok q1 =>
      obtain ⟨h1, h2⟩ := ihl hl.2 q1
      refine ⟨h1, fun q' h => (h2 q' h).trans ?_⟩
      cases s with
      | bind w r => cases hr; rfl
      | fop w g as => cases hr; rfl
      | load pc l a => simp only [Move.run] at hr; split at hr <;> cases hr; rfl
      | store pc mw a w v => simp only [Move.run] at hr; split at hr <;> cases hr; rfl
      | live pc a => simp only [Move.run] at hr; split at hr <;> cases hr; rfl
      | ask pc g => exact Bool.noConfusion hl.1
      | deal pc g D up as => exact Bool.noConfusion hl.1
      | free => exact Bool.noConfusion hl.1
    | error e =>
      refine ⟨fun e' h => ?_, fun q' h => by cases h⟩
      cases h
      cases s with
      | bind w r => cases hr
      | fop w g as => cases hr
      | load pc l a => simp only [Move.run] at hr; split at hr <;> cases hr; rfl
      | store pc mw a w v => simp only [Move.run] at hr; split at hr <;> cases hr; rfl
      | live pc a => simp only [Move.run] at hr; split at hr <;> cases hr; rfl
      | ask pc g => exact Bool.noConfusion hl.1
      | deal pc g D up as => exact Bool.noConfusion hl.1
      | free => exact Bool.noConfusion hl.1

theorem ends_h (hf : Fixed P.E1) (hrw : rw = P.ret) (hd : P.d ≠ 0) (hq : bs.all quietBlk = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N) :
    ∀ (x : List Nat) (h : Nat) (as : List Val) (m M : Mem) (H : HeapB) (Z : List (BitVec 64)) (L A : Nat) (N : Blocks1), P.mes h as Z = x → P.I h as Z L A N → Good P.E1 L A N M H →
      ∃ k r M', outer rw C bs k h as m M [] H = .ok (r, M') := by
  intro x
  induction lx_wf P.d x with
  | intro x _ ih =>
    intro h as m M H Z L A N hx hi hg
    have hh : plain (blockAt bs h).body = true ∧ (blockAt bs h).moves.all lone = true := by
      unfold blockAt
      rw [List.getD_eq_getElem?_getD]
      cases hg : bs[h]? with
      | none => exact ⟨rfl, rfl⟩
      | some b => exact Bool.and_eq_true_iff.1 (List.all_eq_true.1 hq b (List.mem_of_getElem? hg))
    obtain ⟨h1, _⟩ := moves_h hf (ans := []) (z := m) (blockAt bs h).moves hg (hb h as Z L A N hi)
    obtain ⟨n1, n2⟩ := lone_runs _ hh.2 ⟨as.length, envOf as, M, [], m, H⟩
    rcases h1 with ⟨q, L', A', N', h3, h4, h5⟩ | ⟨e, h3, h6⟩
    · obtain ⟨h6, _⟩ := body_h hrw (C := C) h5 (blockAt bs h).body (m := q.z) h4
      have ha := n2 _ h3
      rcases h6 with ⟨r, h8⟩ | ⟨h', as', m', zs, h8, h9, h10⟩ | ⟨h9, h8⟩
      · refine ⟨1, r, q.M, ?_⟩
        unfold outer
        rw [h3]
        dsimp only
        rw [h8]
      · obtain ⟨k, r, M', h11⟩ := ih _ (hx ▸ (h10 hd).1) h' as' m' q.M q.hp zs L' A' N' rfl h9 h5
        refine ⟨k + 1, r, M', ?_⟩
        unfold outer
        rw [h3]
        dsimp only
        rw [h8]
        dsimp only
        rw [ha]
        exact h11
      · rw [hh.1] at h9
        cases h9
    · rw [n1 e h3] at h6
      cases h6

end

end A64Safe.Heap
