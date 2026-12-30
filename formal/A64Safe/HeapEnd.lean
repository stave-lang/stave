import A64Safe.HeapRun

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Heap

open A64 A64Run A64Safe

structure Shaped (E1 : Env1) (N : Blocks1) (M : Mem) (H : HeapB) : Prop where
  fixed : Fixed E1
  good : Good E1 E1.top E1.top N M H

theorem Shaped.val_lt {E1 : Env1} {N : Blocks1} {M : Mem} {H : HeapB} (h : Shaped E1 N M H) (t o j : Nat) (mw : MemWidth)
    (hc : (shapeAt E1.S t).cells.contains (o, .val mw j) = true) (a : BitVec 64) (ha : E1.T t a) : (E1.g j a).toNat < 2 ^ (8 * mw.bytes) :=
  read_lt (h.good.cells t a ha (h.fixed.rank t a ha) (o, .val mw j) (List.contains_iff_mem.mp hc))

def FineH (o : OFn) (bs : List Blk) (s : State) (as : List Val) (gs : List (BitVec 64)) (M : Mem) (H : HeapB) (k : Nat) (ans : List Answer) : Prop :=
  (∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error (.outside pc)) ∧
  outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
  (outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
  (∀ r M', outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (A64Run.Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H) ∧
  ∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) → A64Run.Leaves o.u s.pc s pc

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {P : Plan} {T : Hints}
  {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem} {N : Blocks1} {H : HeapB}

theorem outside_h (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M []) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨(stays_h hS.fixed hr hb k h0 hS.good).1, by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem outside_ask_h (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M H) (hs : Strange img base callee o M s H) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineH o bs s as gs M H k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_h hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, (stays_h hS.fixed hr hb k h0 hS.good).1, h⟩

theorem dry_quiet {bs : List Blk} (h : bs.all quietBlk = true) : dry bs = true :=
  List.all_eq_true.2 fun b hb => List.all_eq_true.2 fun m hm => by
    have := List.all_eq_true.1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h b hb)).2 m hm
    cases m <;> first | rfl | exact this

structure Whole (o : OFn) (bs : List Blk) (s : State) (as : List Val) (gs : List (BitVec 64)) (M : Mem) : Prop where
  ends : ∃ k r M' j t, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M [] = .ok (r, M') ∧ runN j s = some t ∧
    ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (A64Run.Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep ⟨false, false⟩ M M' s t
  calm : ∀ k, Calm o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M [] []

theorem whole_h (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hd : P.d ≠ 0) (hs : P.strict = true) (hq : bs.all quietBlk = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M []) : Whole o bs s as gs M where
  ends := by
    obtain ⟨k, r, M', h1⟩ := ends_h (C := noCalls) hS.fixed hr hd hq hb _ 0 (as ++ gs.map Val.x) noMem M [] [] _ _ N rfl h0 hS.good
    obtain ⟨j, t, h2, h3, h4⟩ := (calls_plain_g hc hf (dry_quiet hq) hpl (none_ok hn) noCalls_float hp hw ha hM k).2.2.1 r M' h1
    exact ⟨k, r, M', j, t, h1, h2, h3, h4⟩
  calm := fun k => (stays_h hS.fixed hr hb k h0 hS.good).2 hs

structure WholeAsk (base : BitVec 64) (o : OFn) (bs : List Blk) (s : State) (as : List Val) (gs : List (BitVec 64)) (M : Mem) (H : HeapB) : Prop where
  ends : ∃ k ans, Heard o.u base s ans ∧ ((∃ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) ∧ A64Run.Leaves o.u s.pc s pc) ∨
    ∃ r M' j t, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') ∧ runN j s = some t ∧
      ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (A64Run.Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H)
  calm : ∀ k ans, Calm o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H

theorem whole_ask_h (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hd : P.d ≠ 0) (hs : P.strict = true) (hm : P.many = true) (hq : bs.all plainB = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M H) (hst : Strange img base callee o M s H) : WholeAsk base o bs s as gs M H where
  ends := by
    have h1 (ans : List Answer) := ends_first (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hd hm hb h0 hS.good
    obtain ⟨ans, _, h2, h3, _, h4, h9⟩ := calls_out_h hc hpl (none_ok hn) noCalls_float hp hw ha hM hst (lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1)
    have h5 := (stays_h (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hb (lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1) h0 hS.good).1
    generalize lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1 = k at h1 h3 h4 h5 h9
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
  calm := fun k ans => (stays_h hS.fixed hr hb k h0 hS.good).2 hs

theorem no_globs {data : Nat → BitVec 64} (h1 : o.globs = []) (h2 : o.gmap = []) : GMapOk o [] data :=
  ⟨by simp [h1], fun _ _ _ hm => by rw [h2] at hm; cases hm⟩

end

end A64Safe.Heap

#print axioms A64Safe.Heap.outside_h
#print axioms A64Safe.Heap.outside_ask_h
#print axioms A64Safe.Heap.whole_h
#print axioms A64Safe.Heap.whole_ask_h
