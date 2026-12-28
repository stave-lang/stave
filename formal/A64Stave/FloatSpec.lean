import A64Stave.Statement

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (fopT fbase argX argW fadd64 fsub64 fmul64 fdiv64 fnmul64 fmadd64 fcmp64 f64_of_i32 f64_of_u32 f64_of_i64 f64_of_u64
  f64_to_i32 f64_to_u32 f64_to_i64 f64_to_u64)
open Ir (Val Key Fixed Types Ty World Module FnId)
open Ir.Code (Spec)

def encF (g : A64Run.Sig) (as : List A64Run.Val) : List Val := encL (sigCls g) as

def GivesF (W : World) (M : Module) (f : FnId) (g : A64Run.Sig) (as : List A64Run.Val) (r : BitVec g.ret.bits) : Prop :=
  ∀ m, Spec W M f (encF g as) m fun v n => (∃ q, v = some (outC (resCls g) g.ret q) ∧ NearR (resCls g) g.ret r q) ∧ n = m

def IrMeetsF (W : World) (M : Module) (f : FnId) (g : A64Run.Sig) (loose : List Bool)
    (den : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop :=
  ∀ as bs, as.map A64Run.Val.wd = g.args → NearAll loose as bs →
    (∀ r, den as = some r → GivesF W M f g bs r) ∧
    (g.exact = true → den as = none → ∀ m, Endless W M f (encF g bs) m)

def TypedF (M : Module) (f : FnId) (g : A64Run.Sig) : Prop :=
  ∃ x b, M.fn? f = some x ∧ M.block? f 0 = some b ∧
    x.head.params.map M.tab.types.key = List.zipWith clsKey (sigCls g) g.args ∧
    x.head.ret.map M.tab.types.key = some (clsKey (resCls g) g.ret) ∧ b.params.map (·.2) = x.head.params

def SameF (W : World) (M : Module) (f : FnId) (g : A64Run.Sig) (loose : List Bool) (img : A64Run.Mem) (entry : BitVec 64)
    (den : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop :=
  TypedF M f g ∧ A64Run.Meets img entry g den ∧ IrMeetsF W M f g loose den

theorem joinedF_of {W : World} {M : Module} {f : FnId} {g : A64Run.Sig} {loose : List Bool} {img : A64Run.Mem} {entry : BitVec 64}
    {den : List A64Run.Val → Option (BitVec g.ret.bits)} {s : A64.State} (h : SameF W M f g loose img entry den)
    (as : List A64Run.Val) (hp : A64Run.Pre img entry g.depth s) (hw : as.map A64Run.Val.wd = g.args) (ha : A64Run.ArgsAt s as g.locs) :
    (∀ r, den as = some r → A64Run.Returns g.depth g.keep g.ret s r g.fret ∧ GivesF W M f g as r) ∧
    (g.exact = true → den as = none → A64Run.Forever s ∧ ∀ m, Endless W M f (encF g as) m) := by
  have h1 := h.2.1 s as hp hw ha
  have h2 := h.2.2 as as hw (NearAll.refl loose as)
  exact ⟨fun r hr => ⟨h1.1 r hr, h2.1 r hr⟩, fun hx hn => ⟨h1.2 hx hn, h2.2 hx hn⟩⟩

end A64Stave
