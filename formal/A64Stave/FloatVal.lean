import A64Stave.Words

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (fopT fbase argX argW fadd64 fsub64 fmul64 fdiv64 fnmul64 fmadd64 fcmp64 f64_of_i32 f64_of_u32 f64_of_i64 f64_of_u64
  f64_to_i32 f64_to_u32 f64_to_i64 f64_to_u64)
open Ir (Val Key Fixed Types Ty)

def F64 (v : BitVec 64) : Val := Ir.bytesF .f64 v.toNat

def quiet64 (v : BitVec 64) : Bool := (v &&& 0x7ff8000000000000#64) == 0x7ff8000000000000#64

def Near64 (x y : BitVec 64) : Prop := x = y ∨ (quiet64 x = true ∧ quiet64 y = true)

theorem Near64.refl (x : BitVec 64) : Near64 x x := .inl rfl

theorem Near64.symm {x y : BitVec 64} (h : Near64 x y) : Near64 y x :=
  h.elim (fun e => .inl e.symm) fun e => .inr ⟨e.2, e.1⟩

theorem Near64.trans {x y z : BitVec 64} (h : Near64 x y) (k : Near64 y z) : Near64 x z := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact k
  · rcases k with rfl | ⟨_, h4⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inr ⟨h1, h4⟩

def FI.raw (F : Fixed) (i : FI) (as : List Val) : Ir.Raw := F.pure i.op i.keys as

def dOut (r : Ir.Raw) : BitVec 64 := BitVec.ofNat 64 (r.nat 0 8)
def wOut (r : Ir.Raw) : BitVec 32 := BitVec.ofNat 32 (r.nat 0 4)
def bOut (r : Ir.Raw) : Bool := r 0 != 0

def iD1 (F : Fixed) (i : FI) (a : BitVec 64) : BitVec 64 := dOut (FI.raw F i [F64 a])
def iD2 (F : Fixed) (i : FI) (a b : BitVec 64) : BitVec 64 := dOut (FI.raw F i [F64 a, F64 b])
def iFma (F : Fixed) (a b c : BitVec 64) : BitVec 64 := dOut (FI.raw F .fma [F64 a, F64 b, F64 c])
def iB (F : Fixed) (i : FI) (a b : BitVec 64) : Bool := bOut (FI.raw F i [F64 a, F64 b])
def iOf (F : Fixed) (i : FI) (z : Int) : BitVec 64 := dOut (FI.raw F i [.int z])

def toBits (F : Fixed) (tf tu : Ty) (a : BitVec 64) : BitVec 64 :=
  let s := (F.pure (.lane .vecSplat) [.vec tf 2, kF] [F64 a]).at 0 16
  let b := (F.pure (.lane .vecBitcast) [.vec tu 2, .vec tf 2] [.bits s]).at 0 16
  dOut (F.pure (.lane .vecExtract) [.int false .w64, .vec tu 2, kI] [.bits b, .int 0])

def ofBits (F : Fixed) (tf tu : Ty) (a : BitVec 64) : BitVec 64 :=
  let s := (F.pure (.lane .vecSplat) [.vec tu 2, kI] [U a]).at 0 16
  let b := (F.pure (.lane .vecBitcast) [.vec tf 2, .vec tu 2] [.bits s]).at 0 16
  dOut (F.pure (.lane .vecExtract) [kF, .vec tf 2, kI] [.bits b, .int 0])

structure FloatsOk (T : Types) (F : Fixed) : Prop where
  add : ∀ a b, Near64 (fadd64 a b) (iD2 F .add a b)
  sub : ∀ a b, Near64 (fsub64 a b) (iD2 F .sub a b)
  mul : ∀ a b, Near64 (fmul64 a b) (iD2 F .mul a b)
  div : ∀ a b, Near64 (fdiv64 a b) (iD2 F .div a b)
  fma : ∀ a b c, Near64 (fmadd64 c a b) (iFma F a b c)
  neg : ∀ a, iD1 F .neg a = a ^^^ 0x8000000000000000#64
  abs : ∀ a, iD1 F .abs a = a &&& 0x7fffffffffffffff#64
  lt : ∀ a b, iB F .lt a b = (fcmp64 a b == 0#32)
  eq : ∀ a b, iB F .eq a b = (fcmp64 a b == 1#32)
  gt : ∀ a b, iB F .gt a b = (fcmp64 a b == 2#32)
  le : ∀ a b, iB F .le a b = (fcmp64 a b == 0#32 || fcmp64 a b == 1#32)
  ge : ∀ a b, iB F .ge a b = (fcmp64 a b == 2#32 || fcmp64 a b == 1#32)
  ne : ∀ a b, iB F .ne a b = (fcmp64 a b != 1#32)
  ofI32 : ∀ a : BitVec 32, iOf F .exact a.toInt = f64_of_i32 a
  ofU32 : ∀ a : BitVec 32, iOf F .exact (a.toNat : Int) = f64_of_u32 a
  ofI64 : ∀ a : BitVec 64, iOf F .round a.toInt = f64_of_i64 a
  ofU64 : ∀ a : BitVec 64, iOf F .round (a.toNat : Int) = f64_of_u64 a
  toI32 : ∀ a, wOut (FI.raw F (.sat true .w) [F64 a]) = f64_to_i32 a
  toU32 : ∀ a, wOut (FI.raw F (.sat false .w) [F64 a]) = f64_to_u32 a
  toI64 : ∀ a, dOut (FI.raw F (.sat true .x) [F64 a]) = f64_to_i64 a
  toU64 : ∀ a, dOut (FI.raw F (.sat false .x) [F64 a]) = f64_to_u64 a
  bitsTo : ∀ tf tu, T.key tf = kF → T.key tu = .int false .w64 → ∀ a, toBits F tf tu a = a
  bitsOf : ∀ tf tu, T.key tf = kF → T.key tu = .int false .w64 → ∀ a, ofBits F tf tu a = a

def irCmp (F : Fixed) (a b : BitVec 64) : BitVec 32 :=
  if iB F .lt a b then 0#32 else if iB F .eq a b then 1#32 else if iB F .gt a b then 2#32 else 3#32

def irX (F : Fixed) (g : Nat) (as : List A64Run.Val) : BitVec 64 :=
  match g with
  | 0 => iD2 F .add (argX as 0) (argX as 1)
  | 1 => iD2 F .sub (argX as 0) (argX as 1)
  | 2 => iD2 F .mul (argX as 0) (argX as 1)
  | 3 => iD2 F .div (argX as 0) (argX as 1)
  | 4 => iD1 F .neg (iD2 F .mul (argX as 0) (argX as 1))
  | 5 => iFma F (argX as 1) (argX as 2) (argX as 0)
  | 6 => iOf F .exact (argW as 0).toInt
  | 7 => iOf F .exact ((argW as 0).toNat : Int)
  | 8 => iOf F .round (argX as 0).toInt
  | 9 => iOf F .round ((argX as 0).toNat : Int)
  | 10 => dOut (FI.raw F (.sat true .x) [F64 (argX as 0)])
  | 11 => dOut (FI.raw F (.sat false .x) [F64 (argX as 0)])
  | _ => 0#64

def irW (F : Fixed) (g : Nat) (as : List A64Run.Val) : BitVec 32 :=
  match g with
  | 0 => wOut (FI.raw F (.sat true .w) [F64 (argX as 0)])
  | 1 => wOut (FI.raw F (.sat false .w) [F64 (argX as 0)])
  | 2 => irCmp F (argX as 0) (argX as 1)
  | _ => 0#32

def irFop (F : Fixed) : (w : Width) → Nat → List A64Run.Val → BitVec w.bits
  | .w, g, as => irW F (g - fbase) as
  | .x, g, as => irX F (g - fbase) as

def irK (F : Fixed) (w : Width) (k : Nat) (as : List A64Run.Val) : BitVec w.bits :=
  match w with
  | .w => irW F k as
  | .x => irX F k as

theorem irFop_eq (F : Fixed) (w : Width) (g : Nat) (as : List A64Run.Val) : irFop F w g as = irK F w (g - fbase) as := by cases w <;> rfl

def outC : Cls → (w : Width) → BitVec w.bits → Val
  | .dbl, .x, r => F64 r
  | _, _, r => U r

def NearR : Cls → (w : Width) → BitVec w.bits → BitVec w.bits → Prop
  | .dbl, .x, r, q => Near64 r q
  | _, _, r, q => r = q

def NearV : Bool → A64Run.Val → A64Run.Val → Prop
  | true, .x a, .x b => Near64 a b
  | _, a, b => a = b

def NearAll : List Bool → List A64Run.Val → List A64Run.Val → Prop
  | _, [], [] => True
  | l, a :: as, b :: bs => NearV (l.headD false) a b ∧ NearAll l.tail as bs
  | _, _, _ => False

theorem NearV.refl (b : Bool) (a : A64Run.Val) : NearV b a a := by
  cases b <;> cases a <;> first | exact rfl | exact Near64.refl _

theorem NearAll.refl : ∀ (l : List Bool) (as : List A64Run.Val), NearAll l as as
  | _, [] => trivial
  | l, a :: as => And.intro (NearV.refl _ a) (NearAll.refl l.tail as)

theorem fcmp64_four (a b : BitVec 64) :
    fcmp64 a b = 0#32 ∨ fcmp64 a b = 1#32 ∨ fcmp64 a b = 2#32 ∨ fcmp64 a b = 3#32 := by
  have e : fcmp64 a b = A64Run.cmpCode (Arm64.fpCompare .f64 false a b false).1 := rfl
  rw [e]
  unfold A64Run.cmpCode
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inr (.inl rfl))

theorem irCmp_ok {T : Types} {F : Fixed} (h : FloatsOk T F) (a b : BitVec 64) : irCmp F a b = fcmp64 a b := by
  unfold irCmp
  rw [h.lt, h.eq, h.gt]
  rcases fcmp64_four a b with e | e | e | e <;> rw [e] <;> rfl

end A64Stave
