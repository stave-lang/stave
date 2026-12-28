import PtxThreads.Prog
import PtxThreads.Write

namespace PtxThreads.Record

inductive Cell where
  | code
  | launch
  | block (b : Nat)
deriving DecidableEq

abbrev P (n : Nat) : Type := Prog n Cell Nat PEmpty Unit Unit Unit

def reds : Reds Nat := ⟨PEmpty, fun o => o.elim, fun o => o.elim⟩

def core (n : Nat) : Core n Cell Nat Unit Unit Unit := Prog.core reds (fun _ _ _ => none) (fun _ => .free)

inductive Pos where
  | look | mark | least | flag | leave | gone
deriving DecidableEq

structure Setup (n : Nat) where
  code : Fin n → Option Nat
  seq : Nat
  block : Fin n → Nat
  first : Nat
  init : Cell → Option Nat
  hcode : init .code = some first
  hlaunch : init .launch ≠ none
  hblock : ∀ b, init (.block b) ≠ none

variable {n : Nat} (S : Setup n)

namespace Setup

def tail (i : Fin n) : P n := .atom (fun _ => 1) (.block (S.block i)) fun _ => .ret

def lower (i : Fin n) (c : Nat) : P n := .atom (fun u => min u c) .code fun _ => S.tail i

def write (i : Fin n) (c : Nat) : P n := .store .launch S.seq (S.lower i c)

def handler (i : Fin n) (c : Nat) : P n := .load .code fun old => if old < c then S.tail i else S.write i c

def prog (i : Fin n) (c : Nat) : Pos → Option (P n)
  | .look => some (S.handler i c)
  | .mark => some (S.write i c)
  | .least => some (S.lower i c)
  | .flag => some (S.tail i)
  | .leave => some .ret
  | .gone => none

def past : Pos → Bool
  | .flag | .leave | .gone => true
  | _ => false

def start : Block (core n).machine :=
  ⟨fun i => match S.code i with
    | some c => some (S.handler i c)
    | none => some .ret, S.init⟩

structure Inv (b : Block (core n).machine) (r : Nat) : Prop where
  quiet : ∀ i, S.code i = none → b.thr i = some .ret ∨ b.thr i = none
  at_ : ∀ i c, S.code i = some c → ∃ p, b.thr i = S.prog i c p ∧ (past p = true → r ≤ c) ∧
    (p = .least → b.mem .launch = some S.seq)
  code : b.mem .code = some r
  low : r ≤ S.first
  from_ : r = S.first ∨ ∃ i, S.code i = some r
  launch : b.mem .launch ≠ none
  told : r ≠ S.first → b.mem .launch = some S.seq
  blocks : ∀ k, b.mem (.block k) ≠ none

theorem inv_start : S.Inv S.start S.first where
  quiet i h := .inl (by simp [start, h])
  at_ i c h := ⟨.look, by simp [start, h, prog]; rfl, (fun h => by cases h), (fun h => by cases h)⟩
  code := S.hcode
  low := Nat.le_refl _
  from_ := .inl rfl
  launch := S.hlaunch
  told h := absurd rfl h
  blocks := S.hblock

theorem own_inv {b b' : Block (core n).machine} {i : Fin n} (s : Step (core n).machine b (.own i) b') :
    ∃ l l' m', b.thr i = some l ∧ Prog.step reds l b.mem = some (l', m') ∧
      b' = ⟨over (one i) (fun _ => some l') b.thr, m'⟩ := by
  cases s with
  | own t _ o => exact ⟨_, _, _, t, o, rfl⟩

theorem moved_same {b : Block (core n).machine} {i : Fin n} {x : Option (P n)} {m' : Cell → Option Nat} :
    (⟨over (one i) (fun _ => x) b.thr, m'⟩ : Block (core n).machine).thr i = x :=
  over_same (g := fun _ => x) one_self

theorem moved_other {b : Block (core n).machine} {i j : Fin n} (h : j ≠ i) {x : Option (P n)} {m' : Cell → Option Nat} :
    (⟨over (one i) (fun _ => x) b.thr, m'⟩ : Block (core n).machine).thr j = b.thr j :=
  over_other (g := fun _ => x) (one_not h)

theorem inv_move {b : Block (core n).machine} {r r' : Nat} (h : S.Inv b r) {i : Fin n} {c : Nat} (hc : S.code i = some c)
    {l' : P n} {p : Pos} (hp : some l' = S.prog i c p) {m' : Cell → Option Nat} (hr : r' ≤ r)
    (hpast : past p = true → r' ≤ c) (hleast : p = .least → m' .launch = some S.seq)
    (hcode : m' .code = some r') (hfrom : r' = r ∨ r' = c) (hl : m' .launch = b.mem .launch ∨ m' .launch = some S.seq)
    (hb : ∀ k, m' (.block k) ≠ none) (ht : r' ≠ r → m' .launch = some S.seq) :
    S.Inv ⟨over (one i) (fun _ => some l') b.thr, m'⟩ r' where
  quiet j hj := by
    have ne : j ≠ i := fun e => by rw [e, hc] at hj; cases hj
    exact (h.quiet j hj).imp (moved_other ne).trans (moved_other ne).trans
  at_ j d hd := by
    by_cases e : j = i
    · subst e
      cases hc.symm.trans hd
      exact ⟨p, moved_same.trans hp, hpast, hleast⟩
    · obtain ⟨q, h1, h2, h3⟩ := h.at_ j d hd
      refine ⟨q, (moved_other e).trans h1, fun hq => Nat.le_trans hr (h2 hq), fun hq => ?_⟩
      rcases hl with hl | hl
      · exact hl.trans (h3 hq)
      · exact hl
  code := hcode
  low := Nat.le_trans hr h.low
  from_ := by
    rcases hfrom with rfl | rfl
    · exact h.from_
    · exact .inr ⟨i, hc⟩
  launch := by
    rcases hl with hl | hl
    · show m' .launch ≠ none
      rw [hl]; exact h.launch
    · show m' .launch ≠ none
      rw [hl]; exact fun h => by cases h
  told hne := by
    by_cases e : r' = r
    · subst e
      rcases hl with hl | hl
      · exact hl.trans (h.told hne)
      · exact hl
    · exact ht e
  blocks := hb

theorem inv_step {b b' : Block (core n).machine} {r : Nat} (h : S.Inv b r) {a : Lab n}
    (s : Step (core n).machine b a b') : ∃ r', S.Inv b' r' := by
  cases a with
  | meet i =>
    exfalso
    cases s with
    | @meet _ l who c g t st w hr hg =>
      obtain ⟨q, v, _⟩ := Core.stand_meet.1 st
      cases hc : S.code i with
      | none =>
        rcases h.quiet i hc with e | e
        · cases t.symm.trans e; cases v
        · cases t.symm.trans e
      | some d =>
        obtain ⟨p, e, _⟩ := h.at_ i d hc
        have e := t.symm.trans e
        cases p <;> cases e <;> cases v
  | fin i =>
    cases s with
    | fin t st =>
      have v := Core.stand_fin.1 st
      refine ⟨r, { h with
        quiet := fun j hj => ?_
        at_ := fun j d hd => ?_ }⟩
      · by_cases ej : j = i
        · subst ej; exact .inr moved_same
        · exact (h.quiet j hj).imp (moved_other ej).trans (moved_other ej).trans
      · obtain ⟨p, e, h2, h3⟩ := h.at_ j d hd
        by_cases ej : j = i
        · subst ej
          have e := t.symm.trans e
          have : p = .leave := by
            cases p <;> cases e <;> first | rfl | cases v
          subst this
          exact ⟨.gone, moved_same, fun _ => h2 rfl, fun h => by cases h⟩
        · exact ⟨p, (moved_other ej).trans e, h2, h3⟩
  | own i =>
    obtain ⟨l, l', m', t, o, rfl⟩ := own_inv s
    cases hc : S.code i with
    | none =>
      rcases h.quiet i hc with e | e
      · cases t.symm.trans e; cases o
      · cases t.symm.trans e
    | some c =>
      obtain ⟨p, e, h2, h3⟩ := h.at_ i c hc
      have e := t.symm.trans e
      cases p <;> cases e
      · simp only [handler, Prog.step, h.code, Option.map_some, Option.some.injEq] at o
        obtain ⟨rfl, rfl⟩ := o
        by_cases hlt : r < c
        · rw [ite_eq_left hlt]
          exact ⟨r, S.inv_move h hc (p := .flag) rfl (Nat.le_refl _) (fun _ => Nat.le_of_lt hlt) (fun h => by cases h)
            h.code (.inl rfl) (.inl rfl) h.blocks (fun h => absurd rfl h)⟩
        · rw [ite_eq_right hlt]
          exact ⟨r, S.inv_move h hc (p := .mark) rfl (Nat.le_refl _) (fun h => by cases h) (fun h => by cases h)
            h.code (.inl rfl) (.inl rfl) h.blocks (fun h => absurd rfl h)⟩
      · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h.launch
        simp only [write, Prog.step, hu, Option.map_some, Option.some.injEq] at o
        obtain ⟨rfl, rfl⟩ := o
        exact ⟨r, S.inv_move h hc (p := .least) rfl (Nat.le_refl _) (fun h => by cases h) (fun _ => Prog.set_same _ _ _)
          ((Prog.set_other _ _ (by decide)).trans h.code) (.inl rfl) (.inr (Prog.set_same _ _ _))
          (fun k h' => h.blocks k ((Prog.set_other _ _ (by simp)).symm.trans h')) (fun _ => Prog.set_same _ _ _)⟩
      · simp only [lower, Prog.step, h.code, Option.map_some, Option.some.injEq] at o
        obtain ⟨rfl, rfl⟩ := o
        have hl : Prog.set b.mem .code (min r c) .launch = b.mem .launch := Prog.set_other _ _ (by decide)
        exact ⟨min r c, S.inv_move h hc (p := .flag) rfl (Nat.min_le_left _ _) (fun _ => Nat.min_le_right _ _)
          (fun h => by cases h) (Prog.set_same _ _ _) (by omega) (.inl hl)
          (fun k h' => h.blocks k ((Prog.set_other _ _ (by simp)).symm.trans h')) (fun _ => hl.trans (h3 rfl))⟩
      · obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (h.blocks (S.block i))
        simp only [tail, Prog.step, hu, Option.map_some, Option.some.injEq] at o
        obtain ⟨rfl, rfl⟩ := o
        have hl : Prog.set b.mem (.block (S.block i)) 1 .launch = b.mem .launch := Prog.set_other _ _ (by simp)
        refine ⟨r, S.inv_move h hc (p := .leave) rfl (Nat.le_refl _) (fun _ => h2 rfl) (fun h => by cases h)
          ((Prog.set_other _ _ (by simp)).trans h.code) (.inl rfl) (.inl hl) (fun k => ?_) (fun h => absurd rfl h)⟩
        by_cases ek : k = S.block i
        · subst ek; exact fun h' => by cases (Prog.set_same _ _ _).symm.trans h'
        · exact fun h' => h.blocks k ((Prog.set_other _ _ (by simpa using ek)).symm.trans h')
      · cases o

theorem record {ks : List (Lab n)} {c : Block (core n).machine} (hr : Run (core n).machine S.start ks c) (hf : Final c) :
    ∃ r, c.mem .code = some r ∧ r ≤ S.first ∧ (∀ i d, S.code i = some d → r ≤ d) ∧
      (r = S.first ∨ ∃ i, S.code i = some r) ∧ (r ≠ S.first → c.mem .launch = some S.seq) := by
  have go : ∀ {b : Block (core n).machine} {ks : List (Lab n)} {c : Block (core n).machine} {r : Nat},
      Run (core n).machine b ks c → S.Inv b r → ∃ r', S.Inv c r' := by
    intro b ks c r hr
    induction hr generalizing r with
    | nil => intro h; exact ⟨r, h⟩
    | cons s _ ih => intro h; obtain ⟨r', h'⟩ := S.inv_step h s; exact ih h'
  obtain ⟨r, h⟩ := go hr S.inv_start
  refine ⟨r, h.code, h.low, fun i d hd => ?_, h.from_, h.told⟩
  obtain ⟨p, e, h2, _⟩ := h.at_ i d hd
  have e := (hf i).symm.trans e
  cases p <;> first | exact h2 rfl | cases e

theorem record_same {ks ls : List (Lab n)} {c d : Block (core n).machine} (h1 : Run (core n).machine S.start ks c)
    (f1 : Final c) (h2 : Run (core n).machine S.start ls d) (f2 : Final d) : c.mem .code = d.mem .code := by
  obtain ⟨r, a1, a2, a3, a4, _⟩ := S.record h1 f1
  obtain ⟨u, b1, b2, b3, b4, _⟩ := S.record h2 f2
  have x : r ≤ u := by
    rcases b4 with rfl | ⟨i, hi⟩
    · exact a2
    · exact a3 i u hi
  have y : u ≤ r := by
    rcases a4 with rfl | ⟨i, hi⟩
    · exact b2
    · exact b3 i r hi
  rw [a1, b1, Nat.le_antisymm x y]

end Setup

theorem code_order {t t' k k' : Nat} (hk : k < 2 ^ 24) (h : t < t') : t * 2 ^ 24 + k < t' * 2 ^ 24 + k' := by omega

end PtxThreads.Record
