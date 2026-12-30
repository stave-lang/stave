import A64Safe.Final
import A64Run.LoopRo

set_option autoImplicit false

namespace A64Safe

open A64 A64Run

theorem ro_returns {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s : State} {as : List Val} {sk : List Nat} {a : Asm}
    (hc : u.checkRo ps = true) (hq : (quests u ps a).map Q.strip = ps) (h : Strict u ps C sk as a)
    (hpl : ∃ data, Placed img base u.code callee data ∧ A64Run.Holds img u.data data ∧ RMapOk u.blobs img rbase u.rmap data)
    (hcal : CalleesOk img callee u C) (hf : FloatOk C) (hb : RoOk u.blobs C) (hp : Pre img base u.sig.depth s)
    (hw : as.map Val.wd = u.sig.args) (ha : ArgsAt s as u.sig.locs) :
    ∃ r, Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret := by
  obtain ⟨k, r, h⟩ := h
  exact ⟨r, run_ok_ro hc hpl hcal hf hb hp hw ha (iter_ok hq k 0 as noMem r h)⟩

end A64Safe

#print axioms A64Safe.ro_returns
