import A64Safe.KnowEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {B : Bufs} {F : Fields} {Z : Zeros}
  {I : Nat → List Val → Prop} {s : State} {as : List Val} {M : Mem}

theorem fine_deal_t {gs : List (BitVec 64)} (hc : o.checkT bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M)
    (hZ : ZerosHold Z M) (hs : Strange img base callee o M s) (htl : TlsAt o.u gs o.gmap s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, _, h1, h2, h3, h4, h8⟩ := calls_full_t hc hpl (none_ok hn) noCalls_float hp hw ha hM hs htl k
  refine ⟨ans, h1, stays_in_all hb k h0 hB hF hZ, h2, h3, fun r M' hr => ?_, h8⟩
  obtain ⟨j, t, h5, h6, h7, _⟩ := h4 r M' hr
  exact ⟨j, t, h5, h6, h7⟩

theorem fine_zeros_t {gs : List (BitVec 64)} (hc : o.checkT bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M)
    (hZ : ZerosHold Z M) (htl : TlsAt o.u gs o.gmap s) (k : Nat) (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] := by
  obtain ⟨ans, h0', _, h2, h3, h4, h8⟩ := calls_full_t hc hpl (none_ok hn) noCalls_float hp hw ha hM (no_calls hf) htl k
  rw [h0' hq] at h2 h3 h4 h8
  refine ⟨stays_in_all hb k h0 hB hF hZ, h2, h3, fun r M' hr => ?_, h8⟩
  obtain ⟨j, t, h5, h6, h7, _⟩ := h4 r M' hr
  exact ⟨j, t, h5, h6, h7⟩

end

end A64Safe
