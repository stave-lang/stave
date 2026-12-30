import A64Safe.NeedRec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Need

open A64 A64Run A64Safe

theorem parts_cover (c : Ctx) (l : List Part) (t : List Part) : ∀ (bs : List (BitVec 64)) (zs : List Nat), partsHold c l t bs zs →
    Covers (reads c t bs) c.M ∧ Covers (writes c t bs) c.M := by
  induction t with
  | nil => exact fun _ _ _ => ⟨(fun b hb => by cases hb), (fun b hb => by cases hb)⟩
  | cons p t ih =>
    intro bs zs h
    obtain ⟨⟨_, _, _, h1, h2⟩, h3⟩ := h
    obtain ⟨h4, h5⟩ := ih _ _ h3
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h1 _ List.mem_cons_self
      · exact h4 b hb
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h2 _ List.mem_cons_self
      · exact h5 b hb

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {I : Nat → List Val → Mem → Prop}
  {s : State} {as : List Val} {M : Mem}

def Meets (c : Contract) (o : OFn) (bs : List Blk) (as : List Val) (gs : List (BitVec 64)) (M : Mem) (k : Nat) : Prop :=
  ∀ r M', outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M [] = .ok (r, M') →
    ∃ ps zs, c.HoldsAt ⟨as, ps, zs, gs, M⟩ ∧ c.Gives ⟨as, ps, zs, gs, M⟩ (zx o.u.sig.ret r) M'

def Model (c : Contract) (o : OFn) (bs : List Blk) (x : Ctx) (ans : List Answer) (k : Nat) : Prop :=
  (∀ pc, outer o.u.sig.ret noCalls bs k 0 (x.as ++ x.gs.map Val.x) noMem x.M ans ≠ .error (.outside pc)) ∧
    ∀ r M', outer o.u.sig.ret noCalls bs k 0 (x.as ++ x.gs.map Val.x) noMem x.M ans = .ok (r, M') → c.Gives x (zx o.u.sig.ret r) M'

theorem model_of {c : Contract} {x : Ctx}
    (hb : ∀ h vs N, I h vs N → BlkN (reads x c.parts x.ps) (writes x c.parts x.ps) I (fun r _ => c.ret.P x r) o.u.sig.ret (blockAt bs h) vs N)
    (h0 : I 0 (x.as ++ x.gs.map Val.x) x.M) (hH : c.HoldsAt x) (ans : List Answer) (k : Nat) : Model c o bs x ans k := by
  obtain ⟨hB, hW⟩ := parts_cover _ _ _ _ _ hH.1
  exact stays_need (C := noCalls) (m := noMem) (ans := ans) hb k h0 hB hW (Keeps.refl _ _)

theorem need_plain {c : Contract} {ps : List (BitVec 64)} {zs : List Nat}
    (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hm : ∀ ans k, Model c o bs ⟨as, ps, zs, [], M⟩ ans k) (hH : c.HoldsAt ⟨as, ps, zs, [], M⟩) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] ∧ Meets c o bs as [] M k := by
  have e : as ++ ([] : List (BitVec 64)).map Val.x = as := List.append_nil as
  obtain ⟨h1, h2⟩ := hm [] k
  refine ⟨⟨?_, ?_⟩, fun r M' h => ⟨ps, zs, hH, h2 r M' h⟩⟩
  · have h1' := h1
    show ∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M [] ≠ .error (.outside pc)
    dsimp only at h1'
    rw [e] at h1'
    exact h1'
  · rw [loose_plain hf]
    exact calls_plain hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k

theorem need_globs {c : Contract} {gs ps : List (BitVec 64)} {zs : List Nat}
    (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hm : ∀ ans k, Model c o bs ⟨as, ps, zs, gs, M⟩ ans k) (hH : c.HoldsAt ⟨as, ps, zs, gs, M⟩) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) :
    FineG o bs s as gs M k [] ∧ Meets c o bs as gs M k := by
  obtain ⟨h1, h2⟩ := hm [] k
  refine ⟨⟨h1, ?_⟩, fun r M' h => ⟨ps, zs, hH, h2 r M' h⟩⟩
  rw [loose_plain hf]
  exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k

end

theorem ite_g {P : Prop} [Decidable P] {a b : Nat} : (P → (if P then a else b) = a) ∧ (¬ P → (if P then a else b) = b) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩

theorem min_g {a b : Nat} : Nat.min a b ≤ a ∧ Nat.min a b ≤ b ∧ (Nat.min a b = a ∨ Nat.min a b = b) :=
  ⟨Nat.min_le_left a b, Nat.min_le_right a b, by rcases Nat.le_total a b with h | h; exact .inl (Nat.min_eq_left h); exact .inr (Nat.min_eq_right h)⟩

theorem max_g {a b : Nat} : a ≤ Nat.max a b ∧ b ≤ Nat.max a b ∧ (Nat.max a b = a ∨ Nat.max a b = b) :=
  ⟨Nat.le_max_left a b, Nat.le_max_right a b, by rcases Nat.le_total a b with h | h; exact .inr (Nat.max_eq_right h); exact .inl (Nat.max_eq_left h)⟩

theorem cellN_of {M : Mem} {mw : MemWidth} {a v : BitVec 64} (h : Cell M mw.bytes a v) (hv : v.toNat < 2 ^ (8 * mw.bytes)) :
    cellN M mw a = v.toNat := by
  unfold cellN
  rw [raw_cell h]
  show (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt v.isLt]

theorem num_at {M : Mem} (mw : MemWidth) (a : BitVec 64) :
    ∃ c : BitVec 64, c.toNat = cellN M mw a ∧ ∀ B : Bufs, Covers B M → InBufs mw.bytes a B → Cell M mw.bytes a c ∧ c.toNat < 2 ^ (8 * mw.bytes) := by
  by_cases h : ∃ t, Cell M mw.bytes a t ∧ t.toNat < 2 ^ (8 * mw.bytes)
  · obtain ⟨t, h1, h2⟩ := h
    exact ⟨t, (cellN_of h1 h2).symm, fun _ _ _ => ⟨h1, h2⟩⟩
  · refine ⟨BitVec.ofNat 64 (cellN M mw a), ?_, fun B hc hi => absurd (cell_exists hc mw hi) h⟩
    unfold cellN
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]

end A64Safe.Need

macro "nd_norm" : tactic => `(tactic|
  try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc, BitVec.add_zero, BitVec.zero_add] at *)

macro "nd_core" : tactic => `(tactic| first
  | assumption
  | bv_omega
  | (subst_vars; bv_omega)
  | (nd_norm; bv_omega)
  | out_core
  | (subst_vars
     simp -implicitDefEqProofs +decide only [A64Safe.Need.bit_zero, bitvec_to_nat, A64Safe.Need.xor_one, Nat.reducePow, Nat.reduceMod] at *
     omega))

namespace A64Safe.Need

open A64 A64Run A64Safe

def CellN (M : Mem) (mw : MemWidth) (a : BitVec 64) (n : Nat) : Prop :=
  n < 2 ^ (8 * mw.bytes) ∧ Cell M mw.bytes a (BitVec.ofNat 64 n)

theorem small_mw (mw : MemWidth) {n : Nat} (h : n < 2 ^ (8 * mw.bytes)) : n < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by cases mw <;> decide))

theorem got_num {M : Mem} {mw : MemWidth} {wd w : Width} {a p : BitVec 64} {v : BitVec w.bits} {n : Nat} (hg : Got M ⟨mw, false, wd⟩ a v)
    (hc : CellN M mw p n) (he : a = p) (hw : 8 * mw.bytes ≤ w.bits) : v.toNat = n := by
  rw [got_cell hg hc.2 he hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (small_mw mw hc.1), Nat.mod_eq_of_lt hc.1]

theorem got_zero {M : Mem} {mw : MemWidth} {wd w : Width} {a p : BitVec 64} {v : BitVec w.bits} (hg : Got M ⟨mw, false, wd⟩ a v)
    (hc : Cell M mw.bytes p 0#64) (he : a = p) (hw : 8 * mw.bytes ≤ w.bits) : v.toNat = 0 := by
  rw [got_cell hg hc he hw]
  exact Nat.zero_mod _

theorem num_keep {M : Mem} {mw : MemWidth} {n k : Nat} {a p v : BitVec 64} (hc : CellN M mw p k) (h1 : mw.bytes ≤ (a - p).toNat) (h2 : n ≤ (p - a).toNat) :
    CellN (wr M a n v) mw p k :=
  ⟨hc.1, cell_keep hc.2 (by cases mw <;> decide) h1 h2⟩

theorem cellN_lt (M : Mem) (mw : MemWidth) (a : BitVec 64) : cellN M mw a < 2 ^ (8 * mw.bytes) := by
  unfold cellN
  cases h : readMem { State.empty with mem := M } mw a with
  | none => exact Nat.two_pow_pos _
  | some v =>
    refine got_fits (l := ⟨mw, false, .x⟩) (w := .x) (a := a) (M := M) (v := v) ?_ rfl
    unfold Got
    simp only [Pull.raw, Bool.false_eq_true, ite_false, h, Option.map_some]
    rfl

theorem num_here {M : Mem} {B : Bufs} (hc : Covers B M) (mw : MemWidth) {a : BitVec 64} (h : InBufs mw.bytes a B) : CellN M mw a (cellN M mw a) := by
  obtain ⟨t, h1, h2⟩ := cell_exists hc mw h
  refine ⟨cellN_lt M mw a, ?_⟩
  rw [cellN_of h1 h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact h1

theorem num_part {M : Mem} {b : BitVec 64} {n off : Nat} (hc : Covers [(b, n)] M) (mw : MemWidth) (h : off + mw.bytes ≤ n) (ho : off < 2 ^ 64) :
    CellN M mw (at_ b off) (cellN M mw (at_ b off)) := by
  refine num_here hc mw (.inl ?_)
  have e : at_ b off = b + BitVec.ofNat 64 off := by
    cases off with
    | zero => exact (BitVec.add_zero b).symm
    | succ k => rfl
  rw [e]
  show (b + BitVec.ofNat 64 off - b).toNat + mw.bytes ≤ n
  rw [off_back, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  exact h

theorem pos_w (v : BitVec 32) : (v.toNat < 2147483648 → posV (.w v) = v.toNat) ∧ (2147483648 ≤ v.toNat → posV (.w v) = 0) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right (Nat.not_lt.2 h)⟩

theorem pos_x (v : BitVec 64) : (v.toNat < 9223372036854775808 → posV (.x v) = v.toNat) ∧ (9223372036854775808 ≤ v.toNat → posV (.x v) = 0) :=
  ⟨fun h => ite_eq_left h, fun h => ite_eq_right (Nat.not_lt.2 h)⟩

theorem eq_of_off {a p : BitVec 64} {n : Nat} (h : (a - p).toNat = n) : a = p + BitVec.ofNat 64 n := by
  rw [← h]
  exact add_of_sub a p

theorem bit_zero {n : Nat} (x : BitVec n) : (x.getLsbD 0 = true) = (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]
  exact decide_eq_true_eq

theorem and_mask {n : Nat} {v a b : BitVec n} (k : Nat) (h : v = a &&& b) (hb : b.toNat = 2 ^ k - 1) : v.toNat = a.toNat % 2 ^ k := by
  rw [h, BitVec.toNat_and, hb, Nat.and_two_pow_sub_one_eq_mod]

theorem and_low {n : Nat} {v a b : BitVec n} (h : v = a &&& b) : v.toNat ≤ a.toNat ∧ v.toNat ≤ b.toNat := by
  rw [h, BitVec.toNat_and]
  exact ⟨Nat.and_le_left, Nat.and_le_right⟩

theorem xor_one (n : Nat) : n ^^^ 1 = n + 1 - 2 * (n % 2) := by
  have h0 : (n ^^^ 1) / 2 = n / 2 := by
    rw [Nat.xor_div_two]
    exact Nat.xor_zero _
  have h1 := @Nat.xor_mod_two_eq_one n 1
  omega

end A64Safe.Need

macro "nd_leaf" : tactic => `(tactic| first
  | with_reducible assumption
  | (subst_vars
     try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc, BitVec.add_right_inj] at *
     first | done | bv_omega)
  | (subst_vars
     try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc]
     bv_omega)
  | (try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc]
     bv_omega)
  | (nd_norm; bv_omega)
  | out_core
  | (subst_vars
     simp -implicitDefEqProofs +decide only [A64Safe.Need.bit_zero, bitvec_to_nat, A64Safe.Need.xor_one, Nat.reducePow, Nat.reduceMod] at *
     omega))

macro "nd_sym" : tactic => `(tactic| first | (subst_vars; with_reducible rfl) | nd_leaf)

syntax "nd_or" : tactic
macro_rules
  | `(tactic| nd_or) => `(tactic| first | (apply Or.inl; nd_leaf) | (apply Or.inr; nd_or))

namespace A64Safe.Need

open A64 A64Run A64Safe

theorem start_val (c : Ctx) (p : Part) (b : BitVec 64) :
    p.start c b = b - BitVec.ofNat 64 (p.back.val c) + BitVec.ofNat 64 (p.off.val c) := by
  unfold Part.start
  split
  · rename_i h1 h2
    rw [h1, h2]
    simp [Tm.val]
  · rename_i h2 _
    rw [h2]
    simp [Tm.val]
  · rename_i h1 _
    rw [h1]
    simp [Tm.val]
  · rfl

theorem base_mapped {x : Ctx} {l : List Part} (t : List Part) : ∀ (bs : List (BitVec 64)) (zs : List Nat) (k : Nat), partsHold x l t bs zs → k < t.length →
    (nthP t k).mapped x (nthB bs k) := by
  induction t with
  | nil => exact fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim
  | cons p t ih =>
    intro bs zs k h hk
    cases k with
    | zero =>
      cases bs with
      | nil => exact h.1.2.2.2
      | cons b bs => exact h.1.2.2.2
    | succ k =>
      have := ih _ _ k h.2 (Nat.lt_of_succ_lt_succ hk)
      cases bs with
      | nil => exact this
      | cons b bs => exact this

theorem real_at {x : Ctx} (t : List Part) : ∀ (bs : List (BitVec 64)) (k : Nat), realHold x t bs → k < t.length → (nthP t k).real x (nthB bs k) := by
  induction t with
  | nil => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | cons p t ih =>
    intro bs k h hk
    cases k with
    | zero =>
      cases bs with
      | nil => exact h.1
      | cons b bs => exact h.1
    | succ k =>
      have := ih _ k h.2 (Nat.lt_of_succ_lt_succ hk)
      cases bs with
      | nil => exact this
      | cons b bs => exact this

theorem not_null {c : Contract} {x : Ctx} (h : c.HoldsAt x) {k : Nat} (hk : k < c.parts.length) (hg : ∀ g, (nthP c.parts k).base ≠ .glob g)
    (hn : 0 < (nthP c.parts k).rd.val x ∨ 0 < (nthP c.parts k).wr.val x) : nthB x.ps k ≠ 0#64 := by
  have hr := real_at c.parts x.ps k h.2.2.2 hk
  unfold Part.real at hr
  cases hb : (nthP c.parts k).base with
  | glob g => exact absurd hb (hg g)
  | arg i => rw [hb] at hr; exact hr hn
  | «at» p off => rw [hb] at hr; exact hr hn

theorem real_low {x : Ctx} {l : List Part} (h0 : ∀ a : BitVec 64, a.toNat < 4096 → x.M a = none) (t : List Part) :
    ∀ (bs : List (BitVec 64)) (zs : List Nat), partsHold x l t bs zs → (∀ p, p ∈ t → (∃ g, p.base = .glob g) ∨ (p.back = .lit 0 ∧ p.off.val x < 4096)) →
    realHold x t bs := by
  induction t with
  | nil => exact fun _ _ _ _ => True.intro
  | cons p t ih =>
    intro bs zs h hs
    refine ⟨?_, ih bs.tail zs.tail h.2 fun q hq => hs q (List.mem_cons_of_mem _ hq)⟩
    rcases hs p List.mem_cons_self with ⟨g, hg⟩ | ⟨hb, ho⟩
    · unfold Part.real
      rw [hg]
      exact True.intro
    · have key : 0 < p.rd.val x ∨ 0 < p.wr.val x → nthB bs 0 ≠ 0#64 := by
        intro hn e
        have hst : p.start x (nthB bs 0) = BitVec.ofNat 64 (p.off.val x) := by
          rw [start_val, hb, e]
          simp [Tm.val]
        have hz : x.M (p.start x (nthB bs 0)) = none := by
          refine h0 _ ?_
          rw [hst, BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ho
        have hit : ∀ {n : Nat}, 0 < n → Covers [(p.start x (nthB bs 0), n)] x.M → False := by
          intro n h1 h2
          have := h2 _ List.mem_cons_self (p.start x (nthB bs 0)) (by rw [BitVec.sub_self]; exact h1)
          rw [hz] at this
          exact absurd this (by decide)
        rcases hn with h1 | h1
        · exact hit h1 h.1.2.2.2.1
        · exact hit h1 h.1.2.2.2.2
      unfold Part.real
      cases hb : p.base with
      | glob g => exact True.intro
      | arg i => exact key
      | «at» q off => exact key

end A64Safe.Need
