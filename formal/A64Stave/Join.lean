import A64Stave.Statement

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64Run (Prog Calls ArgList Pre Returns Forever)
open Ir (Module FnId World)
open Ir.Code (Spec)

variable {W : World} {M : Module} {f : FnId} {u : A64Run.Fn} {ps : List Prog} {C : Calls} {img : A64Run.Mem} {entry : BitVec 64}
  {den : List A64Run.Val → Option (BitVec u.sig.ret.bits)} {s : A64.State}

theorem joined_of (h : Same W M f u ps C img entry den) (as : List A64Run.Val) (hp : Pre img entry u.sig.depth s)
    (hw : as.map A64Run.Val.wd = u.sig.args) (ha : ArgList s 0 as u.sig.locs) :
    (∀ r, den as = some r → Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret ∧
      ∀ m, Spec W M f (as.map encV) m fun v n => v = some (U r) ∧ n = m) ∧
    (u.sig.exact = true → den as = none → Forever s ∧ ∀ m, Endless W M f (as.map encV) m) :=
  have k := h.2.2 s as hp hw (A64Run.args_of ha)
  ⟨k.1, fun hx hn => k.2 hn hx⟩

theorem bytes_ir_of (h : Same W M f u ps C img entry den) (as : List A64Run.Val) (hp : Pre img entry u.sig.depth s)
    (hw : as.map A64Run.Val.wd = u.sig.args) (ha : ArgList s 0 as u.sig.locs) (hx : u.sig.exact = true) :
    (∃ r, Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret ∧ ∀ m, Spec W M f (as.map encV) m fun v n => v = some (U r) ∧ n = m) ∨
    (Forever s ∧ ∀ m, Endless W M f (as.map encV) m) := by
  have k := joined_of h as hp hw ha
  cases hd : den as with
  | some r => exact .inl ⟨r, k.1 r hd⟩
  | none => exact .inr (k.2 hx hd)

end A64Stave

#print axioms A64Stave.joined_of
#print axioms A64Stave.bytes_ir_of
#print axioms A64Stave.Endless.forever
#print axioms A64Stave.Endless.no_end
#print axioms A64Stave.Endless.not_spec
