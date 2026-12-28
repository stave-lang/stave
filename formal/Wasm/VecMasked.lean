import Wasm.VecTree

set_option autoImplicit false

namespace Wasm

theorem Halts.more {most : Nat} {ts : List Tree} {c : Cfg} {is : List Instr} (h : Halts most ts c is) (us : List Tree) : Halts most (ts ++ us) c is := by
  obtain ⟨pre, t, post, c', rfl, h2, h3⟩ := h
  exact ⟨pre, t, post ++ us, c', by simp, h2, h3⟩

theorem Halts.after {most : Nat} {ts us : List Tree} {c d : Cfg} {is : List Instr} (h : goTrees most us c = some d) (k : Halts most ts d is) : Halts most (us ++ ts) c is := by
  obtain ⟨pre, t, post, c', rfl, h2, h3⟩ := k
  exact ⟨us ++ pre, t, post, c', by simp, by rw [walk_append, h]; exact h2, h3⟩

theorem walk_flat {most : Nat} {ps : List Part} {c c' : Cfg} (h : run most ps c = some c') (ts : List Tree) : goTrees most (.flat_ ps :: ts) c = goTrees most ts c' := by
  rw [goTrees]; show (run most ps c).bind _ = _; rw [h]; rfl

theorem walk_in {most : Nat} {ps : List Part} (ha : ps.all Part.closed = true) {ls st : List Value} {m : Memory} {v : BitVec 32} (hv : v ≠ 0) (ts : List Tree) :
    goTrees most (.within ps :: ts) ⟨ls, .i32 v :: st, m⟩ = (run most ps ⟨ls, st, m⟩).bind (goTrees most ts) := by
  rw [goTrees]; show (if ps.all Part.closed then _ else none : Option Cfg).bind _ = _
  rw [ite_eq_left ha, ite_eq_left hv]

theorem walk_out {most : Nat} {ps : List Part} (ha : ps.all Part.closed = true) {ls st : List Value} {m : Memory} (ts : List Tree) :
    goTrees most (.within ps :: ts) ⟨ls, .i32 0 :: st, m⟩ = goTrees most ts ⟨ls, st, m⟩ := by
  rw [goTrees]; show (if ps.all Part.closed then _ else none : Option Cfg).bind _ = _
  rw [ite_eq_left ha, ite_eq_right (fun h => h rfl)]; rfl

namespace VecIr

open Ir (TrapKind)

theorem lead_take : ∀ r : List Bool, (∀ i, i < (r.takeWhile (!·)).length → r.getD i false = false) ∧
    ((r.takeWhile (!·)).length < r.length → r.getD (r.takeWhile (!·)).length false = true)
  | [] => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | true :: r => ⟨fun _ h => absurd h (by simp), fun _ => by simp⟩
  | false :: r => by
    obtain ⟨h1, h2⟩ := lead_take r
    have e : (List.takeWhile (!·) (false :: r)).length = (List.takeWhile (!·) r).length + 1 := by simp
    rw [e]
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · cases i with
      | zero => rfl
      | succ i => exact h1 i (by omega)
    · exact h2 (by simpa using h)

theorem rev_bit (w x i : Nat) (hi : i < w) : (Ir.bitsOf w x).reverse.getD i false = x.testBit (w - 1 - i) := by
  have h := bits_get w x (w - 1 - i)
  rw [decide_eq_true (by omega : w - 1 - i < w), Bool.true_and] at h
  rw [← h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [bits_len]; exact hi), bits_len]

theorem lead_top {w x : Nat} (hx : x < 2 ^ w) (h0 : x ≠ 0) : lead w x < w ∧ x.testBit (w - 1 - lead w x) = true ∧ ∀ i, w - 1 - lead w x < i → i < w → x.testBit i = false := by
  obtain ⟨h1, h2⟩ := lead_take (Ir.bitsOf w x).reverse
  change ∀ i, i < lead w x → (Ir.bitsOf w x).reverse.getD i false = false at h1
  change lead w x < (Ir.bitsOf w x).reverse.length → (Ir.bitsOf w x).reverse.getD (lead w x) false = true at h2
  rw [List.length_reverse, bits_len] at h2
  have hlt : lead w x < w := by
    rcases Nat.lt_or_ge (lead w x) w with h | h
    · exact h
    · exfalso
      apply h0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi : i < w
      · have := h1 (w - 1 - i) (by omega)
        rw [rev_bit w x _ (by omega), show w - 1 - (w - 1 - i) = i by omega] at this
        exact this
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hi)))
  refine ⟨hlt, ?_, fun i h3 h4 => ?_⟩
  · have := h2 hlt
    rwa [rev_bit w x _ hlt] at this
  · have := h1 (w - 1 - i) (by omega)
    rwa [rev_bit w x _ (by omega), show w - 1 - (w - 1 - i) = i by omega] at this

theorem gather_zero (p : Nat → Bool) {u n : Nat} (hn : n ≤ u) : gather p u n = 0 ↔ ∀ k, k < n → p k = false := by
  constructor
  · intro h k hk
    have := gather_bit p u k n hn
    rw [h, decide_eq_true hk, Bool.true_and] at this
    rw [← this]; simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [gather_bit p u i n hn]
    by_cases hi : i < n
    · rw [h i hi]; simp
    · simp [hi]

theorem gather_top (p : Nat → Bool) {u n : Nat} (hn : n ≤ u) (h0 : gather p u n ≠ 0) :
    ∃ h, h < n ∧ p h = true ∧ (∀ k, k < n → h < k → p k = false) ∧ lead u (gather p u n).toNat < u ∧ u - 1 - lead u (gather p u n).toNat = h := by
  have hx : (gather p u n).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨a, b, c⟩ := lead_top (gather p u n).isLt hx
  have bit : ∀ i, (gather p u n).toNat.testBit i = (decide (i < n) && p i) := fun i => gather_bit p u i n hn
  rw [bit, Bool.and_eq_true, decide_eq_true_eq] at b
  refine ⟨_, b.1, b.2, fun k hk hlt => ?_, a, rfl⟩
  have := c k hlt (by omega)
  rwa [bit, decide_eq_true hk, Bool.true_and] at this

section

variable {most n : Nat} {ls st : List Value} {m : Memory} {long : Bool} {p : Nat → Bool}

def busyCode (bits : Nat) (long : Bool) : List Instr := .localGet bits :: if long then [.i64Const 0, .intRel .i64 .ne] else []

theorem busy_line {bits : Nat} (hb : ls[bits]? = some (packed long p n)) (hn : n ≤ if long then 64 else 32) :
    ∃ v : BitVec 32, (v = 0 ↔ ∀ k, k < n → p k = false) ∧ line most (busyCode bits long) ⟨ls, st, m⟩ = some ⟨ls, .i32 v :: st, m⟩ := by
  unfold busyCode
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hb)]
  cases long
  · exact ⟨gather p 32 n, gather_zero p hn, rfl⟩
  · refine ⟨if gather p 64 n = 0 then 0 else 1, ?_, ?_⟩
    · rw [← gather_zero p hn]
      by_cases h : gather p 64 n = 0
      · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [ite_eq_right h]; exact ⟨fun k => absurd k (by decide), fun k => absurd k h⟩
    · show some (Cfg.mk ls (bool (gather p 64 n != 0) :: st) m) = _
      by_cases h : gather p 64 n = 0
      · rw [ite_eq_left h, h]; rfl
      · rw [ite_eq_right h, show (gather p 64 n != 0) = true by simpa using h]; rfl

def highCode (bits : Nat) (long : Bool) : List Instr :=
  if long then [.i64Const 63, .localGet bits, .intUn .i64 .clz, .intBin .i64 .sub] else [.i32Const 31, .localGet bits, .intUn .i32 .clz, .intBin .i32 .sub, .cvt .extendU]

theorem sub_lead (w l : Nat) (hw : 0 < w) (hl : l < w) : (BitVec.ofNat w (w - 1) - BitVec.ofNat w l).toNat = w - 1 - l := by
  have hp : w - 1 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_two_pow_self
  have hq : l < 2 ^ w := Nat.lt_trans hl Nat.lt_two_pow_self
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq,
    show 2 ^ w - l + (w - 1) = 2 ^ w + (w - 1 - l) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem high_line {bits : Nat} (hb : ls[bits]? = some (packed long p n)) (hn : n ≤ if long then 64 else 32) (hp : ∃ k, k < n ∧ p k = true) :
    ∃ v : BitVec 64, v.toNat < n ∧ p v.toNat = true ∧ (∀ k, k < n → v.toNat < k → p k = false) ∧ line most (highCode bits long) ⟨ls, st, m⟩ = some ⟨ls, .i64 v :: st, m⟩ := by
  obtain ⟨k, hk, hpk⟩ := hp
  have h0 : ∀ u, n ≤ u → gather p u n ≠ 0 := fun u hu h => by
    have := (gather_zero p hu).mp h k hk
    rw [hpk] at this; cases this
  cases long
  · obtain ⟨h, h1, h2, h3, h4, h5⟩ := gather_top p (u := 32) hn (h0 32 hn)
    have e := sub_lead 32 _ (by decide) h4
    rw [show (32 - 1 - lead 32 (gather p 32 n).toNat) = h from h5] at e
    have e2 : ((BitVec.ofNat 32 31 - BitVec.ofNat 32 (lead 32 (gather p 32 n).toNat)).setWidth 64).toNat = h := by
      rw [BitVec.toNat_setWidth, e, Nat.mod_eq_of_lt]
      have := (show n ≤ 32 from hn)
      omega
    refine ⟨(BitVec.ofNat 32 31 - BitVec.ofNat 32 (lead 32 (gather p 32 n).toNat)).setWidth 64, by rw [e2]; exact h1, by rw [e2]; exact h2, by rw [e2]; exact h3, ?_⟩
    show line most [.i32Const 31, .localGet bits, .intUn .i32 .clz, .intBin .i32 .sub, .cvt .extendU] _ = _
    rw [line_cons (c' := ⟨ls, .i32 31 :: st, m⟩) rfl, line_cons (line_get (c := ⟨ls, _, m⟩) hb)]
    rfl
  · obtain ⟨h, h1, h2, h3, h4, h5⟩ := gather_top p (u := 64) hn (h0 64 hn)
    have e := sub_lead 64 _ (by decide) h4
    rw [show (64 - 1 - lead 64 (gather p 64 n).toNat) = h from h5] at e
    refine ⟨BitVec.ofNat 64 63 - BitVec.ofNat 64 (lead 64 (gather p 64 n).toNat), by rw [show (64 - 1) = 63 from rfl] at e; rw [e]; exact h1,
      by rw [show (64 - 1) = 63 from rfl] at e; rw [e]; exact h2, by rw [show (64 - 1) = 63 from rfl] at e; rw [e]; exact h3, ?_⟩
    show line most [.i64Const 63, .localGet bits, .intUn .i64 .clz, .intBin .i64 .sub] _ = _
    rw [line_cons (c' := ⟨ls, .i64 63 :: st, m⟩) rfl, line_cons (line_get (c := ⟨ls, _, m⟩) hb)]
    rfl

theorem geU_nat (a b : BitVec 64) : IntRel.geU.eval a b = decide (b.toNat ≤ a.toNat) := by
  rw [rel_num false (o := .ge) (r := .geU) rfl]
  exact decide_eq_decide.mpr Int.ofNat_le

def reachParts (bits idx len : Nat) (long : Bool) (trap : List Instr) : List Part :=
  [.do_ [.localGet idx, .localGet len, .intRel .i64 .geU], .when_ trap,
    .do_ (highCode bits long ++ [.localGet len, .localGet idx, .intBin .i64 .sub, .intRel .i64 .geU]), .when_ trap]

def reachTree (bits idx len : Nat) (long : Bool) (trap : List Instr) : List Tree :=
  [.flat_ [.do_ (busyCode bits long)], .within (reachParts bits idx len long trap)]

theorem open_busy (bits : Nat) (long : Bool) : (busyCode bits long).all Instr.open_ = true := by cases long <;> rfl

theorem closed_reach {bits idx len : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true) : (reachParts bits idx len long trap).all Part.closed = true := by
  cases long <;> simp [reachParts, Part.closed, highCode, Instr.open_, ht]

theorem reach_walk {bits idx len : Nat} {i l : BitVec 64} {trap : List Instr} (ht : trap.all Instr.open_ = true) (hb : ls[bits]? = some (packed long p n))
    (hn : n ≤ if long then 64 else 32) (hi : ls[idx]? = some (.i64 i)) (hl : ls[len]? = some (.i64 l)) :
    ((∀ k, k < n → p k = true → i.toNat + k < l.toNat) ∧ goTrees most (reachTree bits idx len long trap) ⟨ls, st, m⟩ = some ⟨ls, st, m⟩) ∨
    ((∃ k, k < n ∧ p k = true ∧ l.toNat ≤ i.toNat + k) ∧ Halts most (reachTree bits idx len long trap) ⟨ls, st, m⟩ trap) := by
  obtain ⟨v, hv, e⟩ := busy_line (most := most) (st := st) (m := m) hb hn
  have start : ∀ ts, goTrees most (.flat_ [.do_ (busyCode bits long)] :: ts) ⟨ls, st, m⟩ = goTrees most ts ⟨ls, .i32 v :: st, m⟩ := fun ts => walk_flat (by rw [run_one]; exact e) ts
  by_cases h0 : v = 0
  · refine .inl ⟨fun k hk hp => (by rw [hv.mp h0 k hk] at hp; cases hp), ?_⟩
    unfold reachTree
    rw [start, h0, walk_out (closed_reach ht)]; rfl
  · have some_ : ∃ k, k < n ∧ p k = true := by
      apply Classical.byContradiction
      intro h
      exact h0 (hv.mpr fun k hk => by
        cases hp : p k with
        | false => rfl
        | true => exact absurd ⟨k, hk, hp⟩ h)
    obtain ⟨t, t1, t2, t3, e2⟩ := high_line (most := most) (st := st) (m := m) hb hn some_
    have halt : Stops most (reachParts bits idx len long trap) ⟨ls, st, m⟩ trap → Halts most (reachTree bits idx len long trap) ⟨ls, st, m⟩ trap := fun h =>
      ⟨[.flat_ [.do_ (busyCode bits long)]], _, [], ⟨ls, .i32 v :: st, m⟩, rfl, by rw [start]; rfl, closed_reach ht, v, st, rfl, h0, h⟩
    have first : line most [.localGet idx, .localGet len, .intRel .i64 .geU] ⟨ls, st, m⟩ = some ⟨ls, bool (decide (l.toNat ≤ i.toNat)) :: st, m⟩ := by
      rw [line_cons (line_get (c := ⟨ls, st, m⟩) hi), line_cons (line_get (c := ⟨ls, _, m⟩) hl), ← geU_nat]; rfl
    by_cases h1 : l.toNat ≤ i.toNat
    · obtain ⟨k, hk, hp⟩ := some_
      refine .inr ⟨⟨k, hk, hp, by omega⟩, halt ?_⟩
      obtain ⟨u, q1, q2⟩ := bool_true (p := decide (l.toNat ≤ i.toNat)) (decide_eq_true h1)
      rw [q1] at first
      exact Stops.at_ _ first rfl q2
    · rw [decide_eq_false h1] at first
      have hsub : (l - i).toNat = l.toNat - i.toNat := by
        have := l.isLt; have := i.isLt
        rw [BitVec.toNat_sub, show 2 ^ 64 - i.toNat + l.toNat = 2 ^ 64 + (l.toNat - i.toNat) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have second : line most (highCode bits long ++ [.localGet len, .localGet idx, .intBin .i64 .sub, .intRel .i64 .geU]) ⟨ls, st, m⟩ =
          some ⟨ls, bool (decide (l.toNat - i.toNat ≤ t.toNat)) :: st, m⟩ := by
        rw [line_append, e2, Option.bind_some, line_cons (line_get (c := ⟨ls, _, m⟩) hl), line_cons (line_get (c := ⟨ls, _, m⟩) hi), ← hsub, ← geU_nat]; rfl
      by_cases h2 : l.toNat - i.toNat ≤ t.toNat
      · refine .inr ⟨⟨t.toNat, t1, t2, by omega⟩, halt ?_⟩
        obtain ⟨u, q1, q2⟩ := bool_true (p := decide (l.toNat - i.toNat ≤ t.toNat)) (decide_eq_true h2)
        rw [q1] at second
        exact Stops.after (xs := [.do_ [.localGet idx, .localGet len, .intRel .i64 .geU], .when_ trap]) (by rw [run_pass first ht]; rfl) (Stops.at_ [] second rfl q2)
      · rw [decide_eq_false h2] at second
        refine .inl ⟨fun k hk hp => ?_, ?_⟩
        · rcases Nat.lt_or_ge t.toNat k with q | q
          · rw [t3 k hk q] at hp; cases hp
          · omega
        · unfold reachTree
          rw [start, walk_in (closed_reach ht) h0]
          unfold reachParts
          rw [run_pass first ht, run_pass second ht]; rfl

end

end VecIr

end Wasm
