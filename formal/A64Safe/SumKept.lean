import A64Safe.SumTac
import A64Safe.OutAll

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.All

open A64 A64Run

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List SBlk} {a : Asm} {B : Bufs} {P : Plan} {F : Fields}
  {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem}

theorem kept_or (hc : o.checkG (bs.map SBlk.strip) = true) (hm : marksOk o bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt (bs.map (fenced a)) h) h as F) (h0 : P.I 0 (as ++ gs.map Val.x)) (hj : P.J 0 (as ++ gs.map Val.x) = [])
    (hB : Covers B M) (hF : FieldsHold F M) (hs : Strange img base callee o M s) :
    ∃ ans, ((dry (bs.map SBlk.strip) = true → ans = []) ∧ Heard o.u base s ans) ∧ SafeOr o bs s (as ++ gs.map Val.x) M ans ∧ KeptOr o bs a (as ++ gs.map Val.x) M ans := by
  obtain ⟨ans, hz, hh, h1, _, h2, h5⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs (lexNat (P.R 0 (as ++ gs.map Val.x)) + 1)
  have hz0 : Written (P.J 0 (as ++ gs.map Val.x)) noMem := by rw [hj]; exact fun _ h => h.elim
  refine ⟨ans, ⟨hz, hh⟩, ?_⟩
  rcases ends_ok (rw := o.u.sig.ret) (C := noCalls) (m := noMem) (ans := ans) hb (lexNat (P.R 0 (as ++ gs.map Val.x)) + 1) h0 hz0 hB hF (Nat.lt_succ_self _) with ⟨x, hx⟩ | hx
  · obtain ⟨r, M'⟩ := x
    have h3 := fenced_run a _ hx
    exact ⟨⟨hm, _, .inl ⟨r, M', h3, h2 r M' (outerS_strip _ h3)⟩⟩, _, .inl ⟨_, hx⟩⟩
  · obtain ⟨e, he, h3, h4⟩ := hx
    rw [fenced_strip] at h4
    rcases he with rfl | ⟨pc, rfl⟩
    · exact absurd h4 h1
    · exact ⟨⟨hm, _, .inr ⟨pc, fenced_gone a _ h3, h5 pc h4⟩⟩, _, .inr ⟨pc, h3⟩⟩

theorem kept_ask (hc : o.checkG (bs.map SBlk.strip) = true) (hm : marksOk o bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt (bs.map (fenced a)) h) h as F) (h0 : P.I 0 (as ++ gs.map Val.x)) (hj : P.J 0 (as ++ gs.map Val.x) = [])
    (hB : Covers B M) (hF : FieldsHold F M) (hs : Strange img base callee o M s) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, ((dry (bs.map SBlk.strip) = true → ans = []) ∧ Heard o.u base s ans) ∧ Safe o bs s (as ++ gs.map Val.x) M ans ∧ Kept o bs a (as ++ gs.map Val.x) M ans := by
  obtain ⟨ans, h1, h2, k, ⟨x, h3⟩ | ⟨pc, h3⟩⟩ := kept_or hc hm hn hpl hp hw ha hM hb h0 hj hB hF hs
  · exact ⟨ans, h1, h2.back hg, k, x, h3⟩
  · exact absurd h3 (outerS_back (fenced_backs a hg) k)

theorem kept_plain (hc : o.checkG (bs.map SBlk.strip) = true) (hm : marksOk o bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, P.I h as → SBlkP B P (sblkAt (bs.map (fenced a)) h) h as F) (h0 : P.I 0 (as ++ gs.map Val.x)) (hj : P.J 0 (as ++ gs.map Val.x) = [])
    (hB : Covers B M) (hF : FieldsHold F M) (hq : dry (bs.map SBlk.strip) = true := by kernel_rfl) (hg : backs bs = true := by kernel_rfl) :
    Safe o bs s (as ++ gs.map Val.x) M [] ∧ Kept o bs a (as ++ gs.map Val.x) M [] := by
  obtain ⟨ans, ⟨hz, _⟩, h⟩ := kept_ask hc hm hn hpl hp hw ha hM hb h0 hj hB hF (no_calls hf) hg
  rw [hz hq] at h
  exact h

end A64Safe.All

#print axioms A64Safe.All.kept_or
#print axioms A64Safe.All.kept_ask
#print axioms A64Safe.All.kept_plain
