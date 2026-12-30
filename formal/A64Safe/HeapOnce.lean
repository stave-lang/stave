import A64Safe.HeapEnd
import A64Safe.ChkOnce

set_option autoImplicit false

namespace A64Safe.Chk

open A64 A64Run A64Safe.Heap

theorem trapE_same {n : Nat} {ρ ρ' : Env} (h : Agree n ρ' ρ) (e : E) : ∀ (w : Width) (k : Prop), ebelow n e = true → trapE ρ' e w k = trapE ρ e w k := by
  induction e with
  | lit _ => exact fun _ _ _ => rfl
  | var _ _ => exact fun _ _ _ => rfl
  | bin o a b iha ihb =>
    intro w k hb
    have hb := Bool.and_eq_true_iff.1 hb
    unfold trapE
    rw [ev_agree h a hb.1, ev_agree h b hb.2, ihb w _ hb.2, iha w _ hb.1]
  | mulh s a b iha ihb =>
    intro w k hb
    have hb := Bool.and_eq_true_iff.1 hb
    unfold trapE
    rw [ihb .x _ hb.2, iha .x _ hb.1]
  | shi o a i ih => exact fun w k hb => ih w k hb
  | not a ih => exact fun w k hb => ih w k hb
  | bit o a ih => exact fun w k hb => ih w k hb
  | low a ih => exact fun _ k hb => ih .w k hb
  | sx a ih => exact fun _ k hb => ih .w k hb

def Still (S : List Read) (n : Nat) (ρ : Env) : Prop := ∀ x ∈ S, ebelow n x.a = true ∧ trapE ρ x.a .x True

theorem Still.set {S : List Read} {n : Nat} {ρ : Env} (h : Still S n ρ) (v : Val) : Still S (n + 1) (ρ.set n v) := fun x hx => by
  have ha : Agree n (ρ.set n v) ρ := (Agree.set (fun _ _ => rfl)).1
  exact ⟨ebelow_up (Nat.le_succ n) _ (h x hx).1, by rw [trapE_same ha x.a .x True (h x hx).1]; exact (h x hx).2⟩

theorem known_at {S : List Read} {w : Width} {g : Nat} {as : List (Width × E)} {x : Read} (e : known S w g as = some x) :
    ∃ t, as = (.x, x.a) :: t ∧ x ∈ S := by
  unfold known at e
  split at e
  · rename_i a t
    split at e
    · have h1 := List.find?_some e
      have h2 := of_decide_eq_true h1
      exact ⟨t, by rw [h2.2.2], List.mem_of_find?_eq_some e⟩
    · cases e
  · cases e

theorem still_noted {S : List Read} {n : Nat} {ρ : Env} (h : Still S n ρ) (w wa : Width) (g : Nat) (a : E) (t : List (Width × E)) (v : Val)
    (ha : trapE ρ a .x True) : Still (noted S n w g ((wa, a) :: t)) (n + 1) (ρ.set n v) := by
  unfold noted
  split
  · rename_i a' t' e
    cases e
    split
    · rename_i hg
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · have hs : Agree n (ρ.set n v) ρ := (Agree.set (fun _ _ => rfl)).1
        exact ⟨ebelow_up (Nat.le_succ n) _ hg.2, by rw [trapE_same hs _ .x True hg.2]; exact ha⟩
      · exact h.set v x hx
    · exact h.set v
  · exact h.set v

theorem once_calm {rw : Width} {C : Calls} (hC : Plain C) (b : Prog) : ∀ (S : List Read) (n : Nat) (keep : Bool) (ρ : Env) (m : Mem), Known S C n ρ → Still S n ρ →
    calmBody rw C (once S n keep b) n ρ m → calmBody rw C b n ρ m := by
  induction b with
  | ret e => exact fun _ _ _ _ _ _ _ x => x
  | bind w r k ih => exact fun S n _ ρ m h q x => ⟨x.1, ih _ _ _ _ _ (h.set _) (q.set _) x.2⟩
  | ite c t e iht ihe =>
    intro S n _ ρ m h q x
    refine ⟨x.1, ?_⟩
    have x2 := x.2
    by_cases hc : c.ev ρ = true
    · rw [if_pos hc] at x2 ⊢
      exact iht _ _ _ _ _ h q x2
    · rw [if_neg hc] at x2 ⊢
      exact ihe _ _ _ _ _ h q x2
  | jump h as => exact fun _ _ _ _ _ _ _ x => x
  | callT w g as k ih => exact fun S n _ ρ m h q x => ⟨x.1, ih _ _ _ _ _ (h.set _) (q.set _) x.2⟩
  | callP w g as k ih =>
    intro S n keep ρ m h q x
    unfold once at x
    split at x
    · rename_i y e
      have h2 := (known_ok h e).2
      obtain ⟨t, rfl, hy⟩ := known_at e
      refine ⟨(q y hy).2, ?_⟩
      rw [h2]
      exact ih _ _ _ _ _ (h.set _) (q.set _) x.2
    · cases as with
      | nil => exact trivial
      | cons p t =>
        obtain ⟨wa, a⟩ := p
        refine ⟨x.1, ?_⟩
        have x2 := x.2
        cases e : C.p w g (argVals ρ ((wa, a) :: t)) with
        | none => exact trivial
        | some v =>
          rw [e] at x2
          exact ih _ _ _ _ _ (noted_ok hC h e) (still_noted q w wa g a t _ x.1) x2
  | load w o k ih =>
    intro S n _ ρ m h q x
    simp only [once, calmBody] at x ⊢
    cases e : ldW m (o.ev ρ .x) w with
    | none => trivial
    | some v => rw [e] at x; exact ih _ _ _ _ _ (h.set _) (q.set _) x
  | store w z o v k ih =>
    intro S n _ ρ m h q x
    simp only [once, calmBody] at x ⊢
    cases e : stW z m (o.ev ρ .x) w (v.ev ρ w) with
    | none => trivial
    | some m' => rw [e] at x; exact ih _ _ _ _ _ h q x
  | loadN hf o k ih =>
    intro S n _ ρ m h q x
    simp only [once, calmBody] at x ⊢
    cases e : ldN m (o.ev ρ .x) hf with
    | none => trivial
    | some v => rw [e] at x; exact ih _ _ _ _ _ (h.set _) (q.set _) x
  | storeN hf z o v k ih =>
    intro S n _ ρ m h q x
    simp only [once, calmBody] at x ⊢
    cases e : stN z m (o.ev ρ .x) hf (v.ev ρ .w) with
    | none => trivial
    | some m' => rw [e] at x; exact ih _ _ _ _ _ h q x

theorem onces_calm {rw : Width} {ns : List Nat} {bs : List Blk} (hf : fitting ns bs = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), ns[h]? = some as.length →
      Calm rw noCalls (onces ns bs) k h as m M ans hp → Calm rw noCalls bs k h as m M ans hp := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ x => x
  | succ k ih =>
    intro h as m M ans hp hn x
    unfold Calm at x ⊢
    rw [onces_at] at x
    dsimp only at x
    refine ⟨x.1, ?_⟩
    have x2 := x.2
    cases hr : runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | error e => trivial
    | ok q =>
      rw [hr] at x2
      have e1 := runs_grow _ hr
      have e2 : ns.getD h 0 + grow (blockAt bs h).moves = q.n := by
        rw [List.getD_eq_getElem?_getD, hn, e1]
        rfl
      have hk : Known [] (noCalls.on q.M) q.n q.ρ := fun _ hx => by cases hx
      have hpl := on_plain noCalls q.M
      dsimp only at x2 ⊢
      rw [e2, once_go hpl _ _ _ _ _ _ hk] at x2
      refine ⟨once_calm hpl _ _ _ _ _ _ hk (fun _ hx => by cases hx) x2.1, ?_⟩
      have x3 := x2.2
      have hl : ∀ (h' : Nat) (as' : List Val) (m' : Mem), (blockAt bs h).body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') → ns[h']? = some as'.length :=
        fun _ _ _ e => lands_go _ _ _ _ (fitting_at hf h) e
      generalize (blockAt bs h).body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = r at hl x3 ⊢
      revert hl x3
      match r with
      | .error _ => exact fun _ _ => trivial
      | .ok (.ret _) => exact fun _ _ => trivial
      | .ok (.jump h' as' m') => exact fun hl x3 => ih _ _ _ _ _ _ (hl _ _ _ rfl) x3

end A64Safe.Chk

namespace A64Safe.Heap

open A64 A64Run A64Safe
open A64Safe.Chk (onces fitting onces_same onces_calm)

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {P : Plan} {T : Hints} {ns : List Nat}
  {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem} {N : Blocks1} {H : HeapB}

theorem outside_once_h (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt (onces ns bs) h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M []) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) (hns : fitting ns bs = true := by kernel_rfl) (hl : ns[0]? = some (as ++ gs.map Val.x).length := by rfl) : FineG o bs s as gs M k [] :=
  ⟨fun pc => by
    rw [← (onces_same (L := []) hns k 0 (as ++ gs.map Val.x) noMem M [] [] hl).1]
    exact (stays_h hS.fixed hr hb k h0 hS.good).1 pc, by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem outside_ask_once_h (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt (onces ns bs) h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M H) (hs : Strange img base callee o M s H) (k : Nat)
    (hns : fitting ns bs = true := by kernel_rfl) (hl : ns[0]? = some (as ++ gs.map Val.x).length := by rfl) :
    ∃ ans, Heard o.u base s ans ∧ FineH o bs s as gs M H k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_h hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  refine ⟨ans, ha, fun pc => ?_, h⟩
  rw [← (onces_same (L := []) hns k 0 (as ++ gs.map Val.x) noMem M ans H hl).1]
  exact (stays_h hS.fixed hr hb k h0 hS.good).1 pc

theorem whole_once_h (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hd : P.d ≠ 0) (hs : P.strict = true) (hq : bs.all quietBlk = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt (onces ns bs) h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M [])
    (hq' : (onces ns bs).all quietBlk = true := by kernel_rfl) (hns : fitting ns bs = true := by kernel_rfl)
    (hl : ns[0]? = some (as ++ gs.map Val.x).length := by rfl) : Whole o bs s as gs M where
  ends := by
    obtain ⟨k, r, M', h1⟩ := ends_h (C := noCalls) hS.fixed hr hd hq' hb _ 0 (as ++ gs.map Val.x) noMem M [] [] _ _ N rfl h0 hS.good
    rw [(onces_same (L := []) hns k 0 (as ++ gs.map Val.x) noMem M [] [] hl).1] at h1
    obtain ⟨j, t, h2, h3, h4⟩ := (calls_plain_g hc hf (dry_quiet hq) hpl (none_ok hn) noCalls_float hp hw ha hM k).2.2.1 r M' h1
    exact ⟨k, r, M', j, t, h1, h2, h3, h4⟩
  calm := fun k => onces_calm hns k 0 _ _ _ _ _ hl ((stays_h hS.fixed hr hb k h0 hS.good).2 hs)

theorem whole_ask_once_h (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hd : P.d ≠ 0) (hs : P.strict = true) (hm : P.many = true) (hq : bs.all plainB = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt (onces ns bs) h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M H) (hst : Strange img base callee o M s H)
    (hns : fitting ns bs = true := by kernel_rfl) (hl : ns[0]? = some (as ++ gs.map Val.x).length := by rfl) : WholeAsk base o bs s as gs M H where
  ends := by
    have hsame (k : Nat) (ans : List Answer) := (onces_same (rw := o.u.sig.ret) (L := []) hns k 0 (as ++ gs.map Val.x) noMem M ans H hl).1
    have h1 (ans : List Answer) := ends_first (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hd hm hb h0 hS.good
    obtain ⟨ans, _, h2, h3, _, h4, h9⟩ := calls_out_h hc hpl (none_ok hn) noCalls_float hp hw ha hM hst (lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1)
    have h5 := (stays_h (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hb (lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1) h0 hS.good).1
    generalize lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1 = k at h1 h3 h4 h5 h9
    simp only [hsame] at h1 h5
    refine ⟨k, ans, h2, ?_⟩
    cases hx : outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H with
    | ok x =>
      obtain ⟨r, M'⟩ := x
      obtain ⟨j, t, h6, h7, h8⟩ := h4 r M' hx
      exact .inr ⟨r, M', j, t, rfl, h6, h7, h8⟩
    | error e =>
      cases e with
      | fuel => exact absurd hx (h1 ans)
      | asked => exact absurd hx h3
      | outside pc => exact absurd hx (h5 pc)
      | inner => exact absurd hx (plain_outer hq k _ _ _ _ _ _)
      | gone pc => exact .inl ⟨pc, rfl, h9 pc hx⟩
  calm := fun k ans => onces_calm hns k 0 _ _ _ _ _ hl ((stays_h hS.fixed hr hb k h0 hS.good).2 hs)

end

end A64Safe.Heap

#print axioms A64Safe.Heap.outside_once_h
#print axioms A64Safe.Heap.outside_ask_once_h
#print axioms A64Safe.Heap.whole_once_h
#print axioms A64Safe.Heap.whole_ask_once_h
