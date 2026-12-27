import A64Stave.Join
import A64Stave.Cmd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (Sig Meets Pre ArgList Returns Forever AllArgs)
open Ir (Module FnId World)
open Ir.Code (Spec)

inductive View where
  | u32 | u64 | usize | i32 | i64
  deriving DecidableEq, Repr

namespace View

def width : View → Width
  | .u32 | .i32 => .w
  | .u64 | .usize | .i64 => .x

def key : View → Ir.Key
  | .u32 => .int false .w32
  | .u64 => .int false .w64
  | .usize => .int false .size
  | .i32 => .int true .w32
  | .i64 => .int true .w64

def enc : View → A64Run.Val → Ir.Val
  | .u32, v => U v.at32
  | .u64, v | .usize, v => U v.at64
  | .i32, v => I v.at32
  | .i64, v => I v.at64

def res {n : Nat} : View → BitVec n → Ir.Val
  | .u32, r | .u64, r | .usize, r => U r
  | .i32, r | .i64, r => I r

end View

def encs : List View → List A64Run.Val → List Ir.Val
  | v :: vs, a :: as => v.enc a :: encs vs as
  | _, _ => []

def shaped (M : Module) (f : FnId) (vs : List View) (rv : View) (g : Sig) : Bool :=
  decide (vs.map View.width = g.args) && decide (rv.width = g.ret) && match M.fn? f, M.block? f 0 with
    | some x, some b => decide (x.head.params.map M.tab.types.key = vs.map View.key) &&
        decide (x.head.ret.map M.tab.types.key = some rv.key) && decide (b.params.map (·.2) = x.head.params)
    | _, _ => false

structure Shaped (M : Module) (f : FnId) (vs : List View) (rv : View) (g : Sig) : Prop where
  args : vs.map View.width = g.args
  ret : rv.width = g.ret
  typed : ∃ x b, M.fn? f = some x ∧ M.block? f 0 = some b ∧ x.head.params.map M.tab.types.key = vs.map View.key ∧
    x.head.ret.map M.tab.types.key = some rv.key ∧ b.params.map (·.2) = x.head.params

theorem Shaped.of {M : Module} {f : FnId} {vs : List View} {rv : View} {g : Sig} (h : shaped M f vs rv g = true) : Shaped M f vs rv g := by
  unfold shaped at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i x b hx hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact ⟨x, b, hx, hb, h3.1.1, h3.1.2, h3.2⟩
  · cases h3

def Follows (W : World) (M : Module) (f : FnId) (xs : List Ir.Val) (exact : Bool) {n : Nat} (out : BitVec n → Ir.Val) (o : Option (BitVec n)) : Prop :=
  ∀ m, (∀ r, o = some r → Spec W M f xs m fun v k => v = some (out r) ∧ k = m) ∧ (exact = true → o = none → Endless W M f xs m)

theorem Follows.total {W : World} {M : Module} {f : FnId} {xs : List Ir.Val} {exact : Bool} {n : Nat} {out : BitVec n → Ir.Val} {r : BitVec n}
    (h : ∀ m, Spec W M f xs m fun v k => v = some (out r) ∧ k = m) : Follows W M f xs exact out (some r) :=
  fun m => ⟨fun _ e => by cases e; exact h m, fun _ e => by cases e⟩

theorem Follows.ends {W : World} {M : Module} {f : FnId} {xs : List Ir.Val} {exact : Bool} {n : Nat} {out : BitVec n → Ir.Val} {o : Option (BitVec n)}
    (h : ∃ r, o = some r ∧ ∀ m, Spec W M f xs m fun v k => v = some (out r) ∧ k = m) : Follows W M f xs exact out o := by
  obtain ⟨r, rfl, h⟩ := h
  exact .total h

structure Refined (W : World) (M : Module) (f : FnId) (vs : List View) (rv : View) (g : Sig)
    (den : List A64Run.Val → Option (BitVec g.ret.bits)) : Prop where
  shape : Shaped M f vs rv g
  follows : ∀ as, as.map A64Run.Val.wd = g.args → Follows W M f (encs vs as) g.exact rv.res (den as)

section
variable {W : World} {M : Module} {f : FnId} {vs : List View} {rv : View} {g : Sig} {den : List A64Run.Val → Option (BitVec g.ret.bits)}

theorem refined_of (hs : shaped M f vs rv g = true) (h : AllArgs g.args fun as => Follows W M f (encs vs as) g.exact rv.res (den as)) :
    Refined W M f vs rv g den :=
  ⟨.of hs, fun _ hw => h.use hw⟩

variable {img : A64Run.Mem} {entry : BitVec 64} {s : A64.State}

theorem refined_joined (h : Refined W M f vs rv g den) (hm : Meets img entry g den) (as : List A64Run.Val) (hp : Pre img entry g.depth s)
    (hw : as.map A64Run.Val.wd = g.args) (ha : ArgList s 0 as g.locs) :
    (∀ r, den as = some r → Returns g.depth g.keep g.ret s r g.fret ∧ ∀ m, Spec W M f (encs vs as) m fun v n => v = some (rv.res r) ∧ n = m) ∧
    (g.exact = true → den as = none → Forever s ∧ ∀ m, Endless W M f (encs vs as) m) :=
  have k := hm s as hp hw (A64Run.args_of ha)
  ⟨fun r hr => ⟨k.1 r hr, fun m => (h.follows as hw m).1 r hr⟩, fun hx hn => ⟨k.2 hx hn, fun m => (h.follows as hw m).2 hx hn⟩⟩

theorem refined_bytes (h : Refined W M f vs rv g den) (hm : Meets img entry g den) (as : List A64Run.Val) (hp : Pre img entry g.depth s)
    (hw : as.map A64Run.Val.wd = g.args) (ha : ArgList s 0 as g.locs) (hx : g.exact = true) :
    (∃ r, Returns g.depth g.keep g.ret s r g.fret ∧ ∀ m, Spec W M f (encs vs as) m fun v n => v = some (rv.res r) ∧ n = m) ∨
    (Forever s ∧ ∀ m, Endless W M f (encs vs as) m) := by
  have k := refined_joined h hm as hp hw ha
  cases hd : den as with
  | some r => exact .inl ⟨r, k.1 r hd⟩
  | none => exact .inr (k.2 hx hd)

theorem IrMeets.follows (h : IrMeets W M f g den) {as : List A64Run.Val} (hw : as.map A64Run.Val.wd = g.args) :
    Follows W M f (as.map encV) g.exact U (den as) :=
  fun m => ⟨(h as m hw).1, (h as m hw).2⟩

end

theorem follows_same {W : World} {M N : Module} {f k : FnId} {xs ys : List Ir.Val} {n : Nat} {out put : BitVec n → Ir.Val} {o : Option (BitVec n)}
    (h : Follows W M f xs true out o) (h' : Follows W N k ys true put o) :
    (∃ r, (∀ m, Spec W M f xs m fun v i => v = some (out r) ∧ i = m) ∧ ∀ m, Spec W N k ys m fun v i => v = some (put r) ∧ i = m) ∨
    ((∀ m, Endless W M f xs m) ∧ ∀ m, Endless W N k ys m) := by
  cases o with
  | some r => exact .inl ⟨r, fun m => (h m).1 r rfl, fun m => (h' m).1 r rfl⟩
  | none => exact .inr ⟨fun m => (h m).2 rfl rfl, fun m => (h' m).2 rfl rfl⟩

end A64Stave
