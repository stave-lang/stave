import IrLate.Keep
set_option autoImplicit false

namespace Ir.Late

open Elide

abbrev Pole := Bool × Vid

structure Tie where
  lo : Pole
  hi : Pole
  k : Int
deriving DecidableEq, Repr

def reading (l : Bool) (v : Val) : Int := if l then (match v with | .fat _ n => (n.toNat : Int) | _ => 0) else v.toInt
def Pole.read (p : Pole) (e : Env) : Int := reading p.1 (e.val p.2)
def Tie.Says (t : Tie) (e : Env) : Prop := t.lo.read e + t.k ≤ t.hi.read e

def below (ts : List Tie) : Nat → Pole → Pole → Int → Bool
  | 0, a, b, k => a == b && decide (k ≤ 0)
  | n + 1, a, b, k => (a == b && decide (k ≤ 0)) || (ts.any fun t => t.lo == a && t.hi == b && decide (k ≤ t.k)) || ts.any fun t => t.lo == a && below ts n t.hi b (k - t.k)

theorem below_ok {ts : List Tie} {e : Env} (h : ∀ t ∈ ts, t.Says e) : ∀ {n : Nat} {a b : Pole} {k : Int}, below ts n a b k = true → a.read e + k ≤ b.read e
  | 0, a, b, k, hb => by
    simp only [below, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
    rw [hb.1]; have := hb.2; omega
  | n + 1, a, b, k, hb => by
    simp only [below, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at hb
    rcases hb with (hb | ⟨t, ht, ⟨rfl, rfl⟩, hb⟩) | ⟨t, ht, rfl, hb⟩
    · rw [hb.1]; have := hb.2; omega
    · have h1 := h t ht
      unfold Tie.Says at h1
      omega
    · have h1 := h t ht
      have h2 := below_ok h hb
      unfold Tie.Says at h1
      omega

def tieSub (S : Opnd → Option Box) (r : Vid) (p q : Opnd) : List Tie :=
  match p, S q with
  | .val x, some b => [⟨(false, r), (false, x), b.1⟩, ⟨(false, x), (false, r), -b.2⟩]
  | _, _ => []

def tieAdd (S : Opnd → Option Box) (r : Vid) (p q : Opnd) : List Tie :=
  match p, S q with
  | .val x, some b => [⟨(false, x), (false, r), b.1⟩, ⟨(false, r), (false, x), -b.2⟩]
  | _, _ => []

def tieAnd (S : Opnd → Option Box) (t : IT) (r : Vid) (q : Opnd) : List Tie :=
  match q, S q with
  | .val y, some b => if 0 ≤ b.1 ∧ b.2 ≤ t.hi then [⟨(false, r), (false, y), 0⟩] else []
  | _, _ => []

def tieMake (S : Opnd → Option Box) (r : Vid) (q : Opnd) : List Tie :=
  match q, S q with
  | .val y, some b => if 0 ≤ b.1 ∧ b.2 < 2 ^ 64 then [⟨(false, y), (true, r), 0⟩, ⟨(true, r), (false, y), 0⟩] else []
  | _, _ => []

def tieLen (r : Vid) : Opnd → List Tie
  | .val s => [⟨(true, s), (false, r), 0⟩, ⟨(false, r), (true, s), 0⟩]
  | _ => []

def tieWrap (S : Opnd → Option Box) (t : IT) (o : Total) (p q : Opnd) : Bool :=
  match S p, S q with
  | some a, some b => (spread t (.total o) a b).isSome
  | _, _ => false

def ties (T : Elide.Tab) (S : Opnd → Option Box) (i : Inst) (r : Vid) : List Tie :=
  if i.args.any fun o => o.uses.contains r then [] else
  match i.op, i.args with
  | .sliceLen, [a] => tieLen r a
  | .sliceMake, [_, n] => tieMake S r n
  | .arith .add, [p, q] => if num then tieAdd S r p q ++ tieAdd S r q p else []
  | .arith .sub, [p, q] => if num then tieSub S r p q else []
  | .total .addWrap, [p, q] => if num && tieWrap S it .addWrap p q then tieAdd S r p q ++ tieAdd S r q p else []
  | .total .subWrap, [p, q] => if num && tieWrap S it .subWrap p q then tieSub S r p q else []
  | .total .and, [p, q] => if num then tieAnd S it r p ++ tieAnd S it r q else []
  | _, _ => []
where
  num : Bool := T.calm i.tys && match T.B.types.key (i.ty.getD 0) with | .int _ _ => true | _ => false
  it : IT := (T.B.types.key (i.ty.getD 0)).it

theorem val_insert (e : Env) (r v : Vid) (x : Val) : Env.val (e.insert r x) v = if r = v then x else e.val v := by
  simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, Env.get_insert]
  split <;> rfl

theorem word_read (v : Val) (h : 0 ≤ v.toInt) (k : v.toInt < 2 ^ 64) : (v.word.toNat : Int) = v.toInt := by
  have gen : ∀ z : Int, 0 ≤ z → z < 2 ^ 64 → ((BitVec.ofInt 64 z).toNat : Int) = z := by
    intro z h k
    rw [BitVec.toNat_ofInt]
    have : (z % ((2 ^ 64 : Nat) : Int)) = z := Int.emod_eq_of_lt h (by exact_mod_cast k)
    rw [this]; omega
  cases v <;> first | rfl | exact gen _ h k

section
variable {F : Fixed} {A : Module} {e : Env} {r : Vid} {x : Val}

theorem sub_says {S : Opnd → Option Box} {p q : Opnd} (hq : ∀ b, S q = some b → b.Holds (opnd F A.tab e q).toInt)
    (np : p.uses.contains r = false) (hz : x.toInt = (opnd F A.tab e p).toInt - (opnd F A.tab e q).toInt) : ∀ t ∈ tieSub S r p q, t.Says (e.insert r x) := by
  intro t ht
  unfold tieSub at ht
  split at ht
  · rename_i y b hb
    have ne : ¬ r = y := by simpa [Opnd.uses, eq_comm] using np
    obtain ⟨h1, h2⟩ := hq b hb
    have hz : x.toInt = (e.val y).toInt - (opnd F A.tab e q).toInt := hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [Tie.Says, Pole.read, reading, val_insert, ite_true, ite_eq_right ne, Bool.false_eq_true, ite_false] <;> omega
  · cases ht

theorem add_says {S : Opnd → Option Box} {p q : Opnd} (hq : ∀ b, S q = some b → b.Holds (opnd F A.tab e q).toInt)
    (np : p.uses.contains r = false) (hz : x.toInt = (opnd F A.tab e p).toInt + (opnd F A.tab e q).toInt) : ∀ t ∈ tieAdd S r p q, t.Says (e.insert r x) := by
  intro t ht
  unfold tieAdd at ht
  split at ht
  · rename_i y b hb
    have ne : ¬ r = y := by simpa [Opnd.uses, eq_comm] using np
    obtain ⟨h1, h2⟩ := hq b hb
    have hz : x.toInt = (e.val y).toInt + (opnd F A.tab e q).toInt := hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [Tie.Says, Pole.read, reading, val_insert, ite_true, ite_eq_right ne, Bool.false_eq_true, ite_false] <;> omega
  · cases ht

theorem and_says {S : Opnd → Option Box} {t0 : IT} {q : Opnd} (hq : ∀ b, S q = some b → b.Holds (opnd F A.tab e q).toInt)
    (nq : q.uses.contains r = false) (hz : 0 ≤ (opnd F A.tab e q).toInt → (opnd F A.tab e q).toInt ≤ t0.hi → x.toInt ≤ (opnd F A.tab e q).toInt) :
    ∀ t ∈ tieAnd S t0 r q, t.Says (e.insert r x) := by
  intro t ht
  unfold tieAnd at ht
  split at ht
  · rename_i y b hb
    split at ht
    · rename_i c
      have ne : ¬ r = y := by simpa [Opnd.uses, eq_comm] using nq
      obtain ⟨h1, h2⟩ := hq b hb
      have hz : x.toInt ≤ (e.val y).toInt := hz (Int.le_trans c.1 h1) (Int.le_trans h2 c.2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      simp only [Tie.Says, Pole.read, reading, val_insert, ite_true, ite_eq_right ne, Bool.false_eq_true, ite_false]; omega
    · cases ht
  · cases ht

theorem make_says {S : Opnd → Option Box} {q : Opnd} {a : Word} (hq : ∀ b, S q = some b → b.Holds (opnd F A.tab e q).toInt)
    (nq : q.uses.contains r = false) : ∀ t ∈ tieMake S r q, t.Says (e.insert r (.fat a (opnd F A.tab e q).word)) := by
  intro t ht
  unfold tieMake at ht
  split at ht
  · rename_i y b hb
    split at ht
    · rename_i c
      have ne : ¬ r = y := by simpa [Opnd.uses, eq_comm] using nq
      obtain ⟨h1, h2⟩ := hq b hb
      have hz : (((opnd F A.tab e (.val y)).word.toNat : Nat) : Int) = (e.val y).toInt := word_read (e.val y) (Int.le_trans c.1 h1) (Int.lt_of_le_of_lt h2 c.2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp only [Tie.Says, Pole.read, reading, val_insert, ite_true, ite_eq_right ne, Bool.false_eq_true, ite_false] <;> omega
    · cases ht
  · cases ht

theorem len_says {q : Opnd} {a n : Word} (hq : opnd F A.tab e q = .fat a n) (nq : q.uses.contains r = false) :
    ∀ t ∈ tieLen r q, t.Says (e.insert r (.int n.toNat)) := by
  intro t ht
  unfold tieLen at ht
  split at ht
  · rename_i y
    have ne : ¬ r = y := by simpa [Opnd.uses, eq_comm] using nq
    have hz : e.val y = .fat a n := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp only [Tie.Says, Pole.read, reading, val_insert, ite_true, ite_eq_right ne, Bool.false_eq_true, ite_false, hz, Val.toInt] <;> omega
  · cases ht

theorem ties_ok {sg : Sight} {S : Opnd → Option Box} {i : Inst} {m m' : Mem} {fill : Raw}
    (sides : ∀ o ∈ i.args, ∀ b, S o = some b → b.Holds (opnd F A.tab e o).toInt)
    (ha : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab e)) = .val (some x) m') : ∀ t ∈ ties (tabOf A sg) S i r, t.Says (e.insert r x) := by
  intro t ht
  unfold ties at ht
  split at ht
  · cases ht
  rename_i fresh
  have fresh : ∀ o ∈ i.args, o.uses.contains r = false := by
    intro o ho
    refine Classical.byContradiction fun no => fresh (List.any_eq_true.mpr ⟨o, ho, by simpa using no⟩)
  have number : ∀ {b : Bool}, (ties.num (tabOf A sg) i && b) = true → (∃ g w, A.tab.types.key (i.ty.getD 0) = .int g w) ∧ (keysOf A.tab.types i.tys).any Key.opaque = false ∧ b = true := by
    intro b h
    simp only [ties.num, Bool.and_eq_true] at h
    refine ⟨?_, calm_keys (B := tabOf A sg) h.1.1, h.2⟩
    have := h.1.2
    split at this
    · exact ⟨_, _, by assumption⟩
    · cases this
  have number' : ties.num (tabOf A sg) i = true → (∃ g w, A.tab.types.key (i.ty.getD 0) = .int g w) ∧ (keysOf A.tab.types i.tys).any Key.opaque = false :=
    fun h => have := number (b := true) (by rw [h]; rfl); ⟨this.1, this.2.1⟩
  have arith : ∀ {o : Arith} {p q : Opnd}, i.op = .arith o → i.args = [p, q] → ∀ {g w}, A.tab.types.key (i.ty.getD 0) = .int g w →
      (keysOf A.tab.types i.tys).any Key.opaque = false →
        ∃ z, x = .int z ∧ o.run ⟨g, w.bits⟩ (opnd F A.tab e p).toInt (opnd F A.tab e q).toInt = .ok z := by
    intro o p q ho hargs g w hk calm
    have e0 := act_arith (B := tabOf A sg) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab e)) (param_calm (B := tabOf A sg) (op := .arith o) (t := i.ty.getD 0) rfl (by simp) (by simp)
      (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
    rw [← ho] at e0
    have e0 := ha.symm.trans e0
    rw [hargs, show (tabOf A sg).B = A.tab from rfl, hk] at e0
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at e0
    split at e0
    · rename_i z hz; cases e0; exact ⟨z, rfl, hz⟩
    · cases e0
  have total : ∀ {o : Total} {p q : Opnd} {a b s : Box}, i.op = .total o → i.args = [p, q] → ∀ {g w}, A.tab.types.key (i.ty.getD 0) = .int g w →
      (keysOf A.tab.types i.tys).any Key.opaque = false → (o = .addWrap ∨ o = .subWrap ∨ o = .and) →
        x.toInt = o.int ⟨g, w.bits⟩ (opnd F A.tab e p).toInt (opnd F A.tab e q).toInt := by
    intro o p q _ _ _ ho hargs g w hk calm hc
    have e0 := act_total (B := tabOf A sg) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab e)) (param_calm (B := tabOf A sg) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
      (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
    rw [← ho] at e0
    have e0 := ha.symm.trans e0
    rw [hargs, show (tabOf A sg).B = A.tab from rfl] at e0
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ] at e0
    cases e0
    rcases hc with rfl | rfl | rfl <;> simp only [Total.run, hk, Key.val, Key.it, Val.toInt]
  split at ht
  · rename_i a ho hargs
    have fa := fresh a (by simp [hargs])
    rw [ho, hargs] at ha
    have ha : (match opnd F A.tab e a with | .fat _ n => Act.val (some (Val.int n.toNat)) m | _ => .wrong .stuck) = .val (some x) m' := ha
    split at ha
    · rename_i w n hn; cases ha; exact len_says (A := A) (F := F) hn fa t ht
    · cases ha
  · rename_i p n ho hargs
    have fa := fresh n (by simp [hargs])
    rw [ho, hargs] at ha
    have ha : Act.val (some (Val.fat (opnd F A.tab e p).word (opnd F A.tab e n).word)) m = .val (some x) m' := ha
    cases ha
    exact make_says (A := A) (F := F) (sides n (by simp [hargs])) fa t ht
  · rename_i p q ho hargs
    split at ht
    · rename_i c
      obtain ⟨⟨g, w, hk⟩, calm⟩ := number' c
      obtain ⟨z, rfl, hz⟩ := arith ho hargs hk calm
      obtain ⟨rfl, _⟩ := keep_ok hz
      rcases List.mem_append.mp ht with ht | ht
      · exact add_says (A := A) (F := F) (sides q (by simp [hargs])) (fresh p (by simp [hargs])) rfl t ht
      · exact add_says (A := A) (F := F) (sides p (by simp [hargs])) (fresh q (by simp [hargs])) (Int.add_comm _ _) t ht
    · cases ht
  · rename_i p q ho hargs
    split at ht
    · rename_i c
      obtain ⟨⟨g, w, hk⟩, calm⟩ := number' c
      obtain ⟨z, rfl, hz⟩ := arith ho hargs hk calm
      obtain ⟨rfl, _⟩ := keep_ok hz
      exact sub_says (A := A) (F := F) (sides q (by simp [hargs])) (fresh p (by simp [hargs])) rfl t ht
    · cases ht
  · rename_i p q ho hargs
    split at ht
    · rename_i c
      obtain ⟨⟨g, w, hk⟩, calm, c⟩ := number c
      have e0 := total (a := (0, 0)) (b := (0, 0)) (s := (0, 0)) ho hargs hk calm (.inl rfl)
      unfold tieWrap at c
      split at c
      · rename_i a b ha' hb'
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp c
        have ia := sides p (by simp [hargs]) a ha'
        have ib := sides q (by simp [hargs]) b hb'
        rw [show ties.it (tabOf A sg) i = ⟨g, w.bits⟩ by simp only [ties.it, show (tabOf A sg).B = A.tab from rfl, hk, Key.it]] at hs
        obtain ⟨_, k2⟩ := inside_ok (z := (opnd F A.tab e p).toInt + (opnd F A.tab e q).toInt) hs ⟨Int.add_le_add ia.1 ib.1, Int.add_le_add ia.2 ib.2⟩
        simp only [Total.int] at e0
        rw [wrap_fit k2] at e0
        rcases List.mem_append.mp ht with ht | ht
        · exact add_says (A := A) (F := F) (sides q (by simp [hargs])) (fresh p (by simp [hargs])) e0 t ht
        · exact add_says (A := A) (F := F) (sides p (by simp [hargs])) (fresh q (by simp [hargs])) (e0.trans (Int.add_comm _ _)) t ht
      · cases c
    · cases ht
  · rename_i p q ho hargs
    split at ht
    · rename_i c
      obtain ⟨⟨g, w, hk⟩, calm, c⟩ := number c
      have e0 := total (a := (0, 0)) (b := (0, 0)) (s := (0, 0)) ho hargs hk calm (.inr (.inl rfl))
      unfold tieWrap at c
      split at c
      · rename_i a b ha' hb'
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp c
        have ia := sides p (by simp [hargs]) a ha'
        have ib := sides q (by simp [hargs]) b hb'
        rw [show ties.it (tabOf A sg) i = ⟨g, w.bits⟩ by simp only [ties.it, show (tabOf A sg).B = A.tab from rfl, hk, Key.it]] at hs
        obtain ⟨_, k2⟩ := inside_ok (z := (opnd F A.tab e p).toInt - (opnd F A.tab e q).toInt) hs ⟨Int.sub_le_sub ia.1 ib.2, Int.sub_le_sub ia.2 ib.1⟩
        simp only [Total.int] at e0
        rw [wrap_fit k2] at e0
        exact sub_says (A := A) (F := F) (sides q (by simp [hargs])) (fresh p (by simp [hargs])) e0 t ht
      · cases c
    · cases ht
  · rename_i p q ho hargs
    split at ht
    · rename_i c
      obtain ⟨⟨g, w, hk⟩, calm⟩ := number' c
      have e0 := total (a := (0, 0)) (b := (0, 0)) (s := (0, 0)) ho hargs hk calm (.inr (.inr rfl))
      have hi : (ties.it (tabOf A sg) i) = ⟨g, w.bits⟩ := by simp only [ties.it, show (tabOf A sg).B = A.tab from rfl, hk, Key.it]
      rw [hi] at ht
      rcases List.mem_append.mp ht with ht | ht
      · refine and_says (A := A) (F := F) (sides p (by simp [hargs])) (fresh p (by simp [hargs])) (fun h0 h1 => ?_) t ht
        rw [e0]
        refine (and_ok ?_ h1).2
        rw [rep_id h0 h1]
        have : Nat.land (opnd F A.tab e p).toInt.toNat ((IT.mk g w.bits).rep (opnd F A.tab e q).toInt) ≤ (opnd F A.tab e p).toInt.toNat := Nat.and_le_left
        omega
      · refine and_says (A := A) (F := F) (sides q (by simp [hargs])) (fresh q (by simp [hargs])) (fun h0 h1 => ?_) t ht
        rw [e0]
        refine (and_ok ?_ h1).2
        rw [rep_id h0 h1]
        have : Nat.land ((IT.mk g w.bits).rep (opnd F A.tab e p).toInt) (opnd F A.tab e q).toInt.toNat ≤ (opnd F A.tab e q).toInt.toNat := Nat.and_le_right
        omega
    · cases ht
  · cases ht

end

end Ir.Late
