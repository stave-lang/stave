import A64Safe.OutSign
import A64Safe.OutVcOk
import A64Safe.OutArith
import A64Run.Check

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def Fine (o : OFn) (bs : List Blk) (s : State) (as : List Val) (M : Mem) (k : Nat) (ans : List Answer) : Prop :=
  (∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error (.outside pc)) ∧
  outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error .asked ∧
  (outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
  (∀ r M', outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') →
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
  ∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc

theorem noCalls_float : FloatOk noCalls := floatOk_of (by kernel_exact fop_refl .w) (by kernel_exact fop_refl .x)

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {B : Bufs} {I : Nat → List Val → Prop}
  {s : State} {as : List Val} {M : Mem}

theorem loose_plain (h : o.free = false) : o.loose = ⟨false, false⟩ := by unfold OFn.loose; rw [h]; rfl

theorem none_ok (h : o.u.callees = []) : CalleesOk img callee o.u noCalls := fun g c hg => by
  rw [h] at hg
  cases hg

theorem fine_ask (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 as) (hB : Covers B M) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, stays_in hb k h0 hB, h⟩

theorem fine_plain (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 as) (hB : Covers B M) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] :=
  ⟨stays_in hb k h0 hB, by
    rw [loose_plain hf]
    exact calls_plain hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem fine_plain_fields {F : Fields} (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] :=
  ⟨stays_in_fields hb k h0 hB hF, by
    rw [loose_plain hf]
    exact calls_plain hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem no_calls (h : o.free = false) : Strange img base callee o M s :=
  .plain (fun g hg hn => absurd (free_of hg hn) (by rw [h]; exact Bool.false_ne_true))
    fun pc w i rn h1 h2 h3 => absurd (free_reg h1 h2 h3) (by rw [h]; exact Bool.false_ne_true)

theorem fine_free (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 as) (hB : Covers B M) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans :=
  fine_ask hc hn hpl hp hw ha hM hb h0 hB (no_calls hf) k

theorem fine_free_fields {F : Fields} (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out hc hpl (none_ok hn) noCalls_float hp hw ha hM (no_calls hf) k
  exact ⟨ans, ha, stays_in_fields hb k h0 hB hF, h⟩

def FineG (o : OFn) (bs : List Blk) (s : State) (as : List Val) (gs : List (BitVec 64)) (M : Mem) (k : Nat) (ans : List Answer) : Prop :=
  (∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans ≠ .error (.outside pc)) ∧
  outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans ≠ .error .asked ∧
  (outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
  (∀ r M', outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans = .ok (r, M') →
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
  ∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc

theorem fine_ask_g {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, stays_in hb k h0 hB, h⟩

theorem fine_plain_g {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨stays_in hb k h0 hB, by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem fine_plain_fields_g {gs : List (BitVec 64)} {F : Fields} (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨stays_in_fields hb k h0 hB hF, by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem fine_free_g {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans :=
  fine_ask_g hc hn hpl hp hw ha hM hb h0 hB (no_calls hf) k

theorem fine_free_fields_g {gs : List (BitVec 64)} {F : Fields} (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM (no_calls hf) k
  exact ⟨ans, ha, stays_in_fields hb k h0 hB hF, h⟩

theorem Fine.ends {k : Nat} {ans : List Answer} (h : Fine o bs s as M k ans) (hk : runN k s = none) :
    outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error .inner ∨ (∃ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error (.gone pc) ∧ Leaves o.u s.pc s pc) ∨
      ∃ r M' j t, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') ∧ runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧
        OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := h
  generalize outer o.u.sig.ret noCalls bs k 0 as noMem M ans = x at h1 h2 h3 h4 h6
  match x with
  | .ok (r, M') =>
    obtain ⟨j, t, h5⟩ := h4 r M' rfl
    exact .inr (.inr ⟨r, M', j, t, rfl, h5⟩)
  | .error .inner => exact .inl rfl
  | .error (.gone pc) => exact .inr (.inl ⟨pc, rfl, h6 pc rfl⟩)
  | .error .fuel =>
    have := h3 rfl
    rw [hk] at this
    cases this
  | .error .asked => exact absurd rfl h2
  | .error (.outside pc) => exact absurd rfl (h1 pc)

def plain : Prog → Bool
  | .ret _ | .jump _ _ => true
  | .bind _ _ k | .callT _ _ _ k => plain k
  | .ite _ t f => plain t && plain f
  | .callP _ g _ k => !decide (g < outBase) && plain k
  | .load _ _ _ | .store _ _ _ _ _ | .loadN _ _ _ | .storeN _ _ _ _ _ => false

theorem plain_go {rw : Width} (C : Calls) (p : Prog) : plain p = true → ∀ (n : Nat) (ρ : Env) (m : Mem),
    p.go (rw := rw) C n ρ m ≠ .error .inner := by
  induction p with
  | ret _ => exact fun _ n ρ m h => by cases h
  | jump _ _ => exact fun _ n ρ m h => by cases h
  | bind w r k ih => exact fun h n ρ m => ih h _ _ _
  | callT w g as k ih => exact fun h n ρ m => ih h _ _ _
  | ite c t f iht ihf =>
    intro h n ρ m
    have h := Bool.and_eq_true_iff.1 h
    simp only [Prog.go]
    cases c.ev ρ
    · exact ihf h.2 n ρ m
    · exact iht h.1 n ρ m
  | callP w g as k ih =>
    intro h n ρ m
    have h := Bool.and_eq_true_iff.1 h
    have hg : ¬ g < outBase := fun c => by rw [decide_eq_true c] at h; exact Bool.noConfusion h.1
    simp only [Prog.go]
    split
    · exact ih h.2 _ _ _
    · rw [ite_eq_right hg]
      exact fun h => by cases h
  | load _ _ _ _ => exact fun h => by cases h
  | store _ _ _ _ _ _ => exact fun h => by cases h
  | loadN _ _ _ _ => exact fun h => by cases h
  | storeN _ _ _ _ _ _ => exact fun h => by cases h

def lentOnly : Move → Bool
  | .deal _ _ D _ as => D.cells.isEmpty && as.all fun a => match a with | .own _ _ => false | .val _ _ => true
  | _ => true

def plainB (b : Blk) : Bool := plain b.body && b.moves.all lentOnly

theorem ownOk_lent {M z : Mem} {D : Deal} {vs : List Got} (h : ∀ i n o, argAt vs i ≠ .own n o) : D.ownOk M z vs = true := by
  unfold Deal.ownOk
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨⟨fun p _ => ?_, fun i _ => ?_⟩, fun x _ => ?_⟩
  · unfold Span.ownOk
    rw [Bool.or_eq_true]
    right
    split
    · rename_i hc
      exact absurd hc (h _ _ _)
    · rfl
  · unfold ownStr
    split
    · rename_i hc
      exact absurd hc (h _ _ _)
    · rfl
  · dsimp only
    split
    · unfold pairOk
      rw [Bool.or_eq_true]
      right
      split
      · rfl
      · rename_i hc _
        exact absurd hc (h _ _ _)
      · rfl
    · rfl

theorem argAt_lent {as : List Given} {ρ : Env} (h : (as.all fun a => match a with | .own _ _ => false | .val _ _ => true) = true) (i n : Nat) (o : BitVec 64) :
    argAt (as.map (Given.ev ρ)) i ≠ .own n o := by
  intro hc
  unfold argAt at hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map] at hc
  cases ha : as[i]? with
  | none => rw [ha] at hc; cases hc
  | some a =>
    rw [ha] at hc
    have h1 := List.all_eq_true.1 h a (List.mem_of_getElem? ha)
    cases a with
    | val w e => cases hc
    | own n e => cases h1

theorem plain_runs (l : List Move) (hl : l.all lentOnly = true) : ∀ q : Now, runs l q ≠ .error .inner := by
  induction l with
  | nil => exact fun q h => by cases h
  | cons a l ih =>
    rw [List.all_cons, Bool.and_eq_true] at hl
    have ih := ih hl.2
    have hl := hl.1
    intro q
    unfold runs
    cases h : a.run q with
    | ok q' => exact ih q'
    | error e =>
      intro h2
      cases h2
      cases a with
      | live pc a => simp only [Move.run] at h; split at h <;> cases h
      | deal pc g D up as =>
        simp only [lentOnly, Bool.and_eq_true, List.isEmpty_iff] at hl
        have h3 : D.all q.M q.z (as.map (Given.ev q.ρ)) = some (as.map (Given.ev q.ρ)) := by
          unfold Deal.all
          rw [hl.1]
          exact congrArg some (List.append_nil _)
        simp only [Move.run, h3, ownOk_lent (argAt_lent hl.2), ite_true] at h
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h <;> cases h
        · cases h
      | bind w r => cases h
      | fop w g as => cases h
      | load pc l a => simp only [Move.run] at h; split at h <;> cases h
      | store pc mw a w v => simp only [Move.run] at h; split at h <;> cases h
      | ask pc g => simp only [Move.run] at h; split at h <;> cases h
      | free => simp only [Move.run] at h; split at h <;> cases h

theorem plain_outer {rw : Width} {C : Calls} (hp : bs.all plainB = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), outer rw C bs k h as m M ans hp ≠ .error .inner := by
  have hb (h : Nat) : plainB (blockAt bs h) = true := by
    unfold blockAt
    rw [List.getD_eq_getElem?_getD]
    cases hg : bs[h]? with
    | none => rfl
    | some b => exact List.all_eq_true.1 hp b (List.mem_of_getElem? hg)
  induction k with
  | zero => exact fun _ _ _ _ _ _ h => by cases h
  | succ k ih =>
    intro h as m M ans hp he
    have hbh := Bool.and_eq_true_iff.1 (hb h)
    unfold outer at he
    split at he
    · rename_i e hr
      cases he
      exact plain_runs _ hbh.2 _ hr
    · split at he
      · rename_i e hr
        cases he
        exact plain_go _ _ hbh.1 _ _ _ hr
      · cases he
      · exact ih _ _ _ _ _ _ he

theorem Fine.whole {k : Nat} {ans : List Answer} (h : Fine o bs s as M k ans) (hp : bs.all plainB = true)
    (hk : runN k s = none) :
    (∃ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error (.gone pc) ∧ Leaves o.u s.pc s pc) ∨ ∃ r M' j t, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') ∧ runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧
      OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t :=
  (h.ends hk).resolve_left (plain_outer hp k _ _ _ _ _ _)

end

theorem low_bit {w : Nat} (x : BitVec w) : (x.getLsbD 0 = true) = (x.toNat % 2 = 1) := by
  rw [← BitVec.testBit_toNat, Nat.testBit_zero, decide_eq_true_eq]

theorem and_low {w : Nat} (x m : BitVec w) (h : m.toNat + 1 = 2 ^ (m.toNat + 1).log2) : (x &&& m).toNat = x.toNat % (m.toNat + 1) := by
  rw [BitVec.toNat_and, h, ← Nat.and_two_pow_sub_one_eq_mod, ← h, Nat.add_sub_cancel]

theorem and_parts {w : Nat} (x m : BitVec w) : (x &&& m) + (x &&& ~~~m) = x := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
    cases x[i] <;> cases m[i] <;> rfl
  · ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases x[i] <;> cases m[i] <;> rfl

theorem and_high {w : Nat} (x m : BitVec w) (h : 2 ^ w - m.toNat = 2 ^ (2 ^ w - m.toNat).log2) :
    (x &&& m).toNat = x.toNat - x.toNat % (2 ^ w - m.toNat) := by
  have h1 := congrArg BitVec.toNat (and_parts x m)
  have hm := m.isLt
  have h2 : (~~~m).toNat + 1 = 2 ^ w - m.toNat := by rw [BitVec.toNat_not]; omega
  have h3 : (x &&& ~~~m).toNat = x.toNat % (2 ^ w - m.toNat) := by
    rw [← h2]
    exact and_low x (~~~m) (by rw [h2]; exact h)
  have h4 := Nat.mod_le x.toNat (2 ^ w - m.toNat)
  rw [BitVec.toNat_add, h3] at h1
  have h5 := (x &&& m).isLt
  have h6 : (x &&& m).toNat ≤ x.toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_left
  have h7 := x.isLt
  have h8 : (x &&& m).toNat + (x &&& ~~~m).toNat ≤ x.toNat := by
    have h9 : ((x &&& m) &&& (x &&& ~~~m)) = 0#w := by
      ext i hi
      simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases x[i] <;> cases m[i] <;> rfl
    have h10 := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ h9)
    have h11 : BitVec.uaddOverflow (x &&& m) (x &&& ~~~m) = false := by
      rw [BitVec.uaddOverflow]
      rw [decide_eq_false_iff_not]
      intro hh
      have h12 : ((x &&& m) ||| (x &&& ~~~m)).toNat = x.toNat := by rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h9, and_parts]
      have h13 : (x &&& m).toNat ≤ ((x &&& m) ||| (x &&& ~~~m)).toNat := by rw [BitVec.toNat_or]; exact Nat.left_le_or
      rw [h12] at h13
      rw [h3] at hh
      have h14 : (x &&& m).toNat + x.toNat % (2 ^ w - m.toNat) - 2 ^ w = x.toNat := by
        rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega)] at h1
        exact h1
      omega
    have h12 : ¬ 2 ^ w ≤ (x &&& m).toNat + (x &&& ~~~m).toNat := by
      intro hh
      rw [BitVec.uaddOverflow, decide_eq_false_iff_not] at h11
      exact h11 hh
    rw [h3] at h12 ⊢
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  rw [h3] at h8
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  omega

theorem unwrap {x a : BitVec 64} (h : a.toNat + (x - a).toNat < 2 ^ 64) : x.toNat = a.toNat + (x - a).toNat := by
  have := x.isLt
  have := a.isLt
  rw [BitVec.toNat_sub] at h ⊢
  omega

theorem same_of {x a : BitVec 64} (h : (x - a).toNat = 0) : a = x := by
  have := x.isLt
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub] at h
  omega

theorem off_of (x a : BitVec 64) : ∃ o, x = a + o :=
  ⟨x - a, by rw [BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem off_back (a o : BitVec 64) : a + o - a = o := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

theorem off_less (a o y : BitVec 64) : a + o - y = a + (o - y) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem off_none (a : BitVec 64) : a - a = 0#64 := BitVec.sub_self a

theorem fieldEq_at {F : Fields} {a p t v : BitVec 64} (h : FieldEq F a v) (hm : (p, t) ∈ F) (he : a = p) : v = t :=
  fieldEq_iff.1 h (p, t) hm he

theorem word_here {a p v q : BitVec 64} {R k : Prop} (ha : a = p) (h : v = q → k) : ((a = p → v = q) ∧ R) → k := fun h0 => h (h0.1 ha)

theorem word_next {a p v q : BitVec 64} {R k : Prop} (h : R → k) : ((a = p → v = q) ∧ R) → k := fun h0 => h h0.2

end A64Safe

macro "out_core" : tactic => `(tactic| first
  | with_reducible assumption
  | bv_omega
  | (apply A64Safe.apart_of_diff <;> bv_omega)
  | ((simp (disch := omega) only [A64Safe.sign_small] at *) <;> bv_omega)
  | assumption
  | (simp -implicitDefEqProofs +decide only [A64Safe.and_low, A64Safe.and_high, bitvec_to_nat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd] at * <;> omega)
  | ((simp -implicitDefEqProofs +decide only [A64Safe.and_low, A64Safe.and_high, bitvec_to_nat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd] at *)
     (simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)
  | out_arith)

macro "out_word" : tactic => `(tactic| first
  | (refine A64Safe.word_here (by first | rfl | assumption | exact (BitVec.add_zero _).symm) ?_; first | (intro h; subst h) | intro _)
  | refine A64Safe.word_next ?_)

syntax "out_or" : tactic
macro_rules
  | `(tactic| out_or) => `(tactic| first | (apply Or.inl; out_core) | (apply Or.inr; out_or) | out_core)

macro "out_vc" : tactic => `(tactic| (
  repeat' (first | exact True.intro | apply And.intro | out_word | intro _)
  all_goals (try simp only [A64Safe.low_bit] at *)
  all_goals (first
    | assumption
    | bv_omega
    | ((try simp only [A64Safe.ApartFields, List.mem_cons, List.not_mem_nil, or_false] at *)
       out_or))))

macro "out_same" h:ident : tactic => `(tactic| try (have same := A64Safe.same_of $h; subst same))

macro "out_ptr" x:ident a:ident : tactic => `(tactic| try (refine (fun near => ?_) (A64Safe.unwrap (x := $x) (a := $a) ?_); rotate_left; focus bv_omega))

macro "out_off" x:ident a:ident : tactic => `(tactic| try (obtain ⟨o, ho⟩ := A64Safe.off_of $x $a; subst ho))

macro "out_vo" : tactic => `(tactic| (
  (repeat' (first | exact True.intro | apply And.intro | out_word | (intro h; subst h) | intro _))
  all_goals (try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc, A64Safe.ApartFields, List.mem_cons, List.not_mem_nil, or_false] at *)
  all_goals out_or))
