import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {B : Bufs} {F : Fields} {Z : Zeros}
  {I : Nat → List Val → Prop} {s : State} {as : List Val} {M : Mem}

theorem fine_deal (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M)
    (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, stays_in_all hb k h0 hB hF hZ, h⟩

theorem fine_deal_g {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M)
    (hZ : ZerosHold Z M) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, stays_in_all hb k h0 hB hF hZ, h⟩

theorem fine_zeros (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M)
    (k : Nat) (hq : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] :=
  ⟨stays_in_all hb k h0 hB hF hZ, by
    rw [loose_plain hf]
    exact calls_plain hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem fine_zeros_g {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M)
    (hZ : ZerosHold Z M) (k : Nat) (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨stays_in_all hb k h0 hB hF hZ, by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem no_fields {M : Mem} : FieldsHold [] M := fun _ hp => nomatch hp

theorem no_zeros {M : Mem} : ZerosHold [] M := fun _ hp => nomatch hp

end

end A64Safe
