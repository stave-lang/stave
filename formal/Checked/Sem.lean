import Checked.IR
import Checked.Util
import StaveCore.Ops

/-!
# Semantics of one function body

A small-step relation over one frame. Everything the fragment does not model is answered by
any value of the result's type or any trap: ops outside the fragment, `switch` (any listed
target), and calls, which follow a call relation `C` (any result `C` allows, or any trap).
Theorems quantify over every `C`, so no fact may rest on a callee.

Where the IR's typing excludes a case (a `bool` `not` of an int value, a `cbr` on an int value,
a `shr` of a non-int, a `sub.sat` operand outside the result type, `addr.field` on a slice, a
value bound to an SSA name of another type), the relation has no step. Integers are the mathematical values of their
typed bit patterns; a `check.bounds` on a negative operand (a signed index, outside the IR's
typing) is `any`. The IR writes a `bool` constant as the int `0` or `1`: a jump that passes one
to a `bool` param binds the `bool`.

A type constrains its values only where the checker reads them: an int's range, a `bool`, a
slice's length (`[T]`, `str`, and every reference to one: `&[T]` and `&str` are fat pointers, and
`s<S>` is the `&str` of its bytes). Every other value, references included, is unconstrained, so
no constraint can cut off a run the IR has.

The memory-model rule of shared references is the one further constraint, and only on the
entry arguments: an entry param of type `&T`, `T` neither `UnsafeCell` nor a slice, is an
`sref` whose int fields are fixed for the whole call (`Frozen`).
-/

namespace Checked

open StaveCore (Trap)

inductive Val where
  | int (z : Int)
  | bool (b : Bool)
  | slice (len : Nat)
  | sref (fld : Nat → Int)
  | fptr (fld : Nat → Int) (k : Nat)
  | fn (f : Nat)
  | other

abbrev Env := Nat → Option Val

/-- `(signed, bits)` of an int type. -/
def tyInt (M : Module) (t : Nat) : Option (Bool × Nat) :=
  match M.types[t]? with
  | some r => if r.tag = TK_INT then some (decide (r.a = 1), W128.intWidth r.b) else none
  | none => none

def inR (sb : Bool × Nat) (z : Int) : Prop := W128.loZ sb.1 sb.2 ≤ z ∧ z ≤ W128.hiZ sb.1 sb.2

instance (sb : Bool × Nat) (z : Int) : Decidable (inR sb z) := by unfold inR; infer_instance

def clamp (sb : Bool × Nat) (z : Int) : Int := max (W128.loZ sb.1 sb.2) (min z (W128.hiZ sb.1 sb.2))

/-- A shared reference whose pointee is not `UnsafeCell`; needs the module's `cell` decl. -/
def sharedNonCell (M : Module) (inner : Nat) : Prop :=
  match M.cell with
  | none => False
  | some c =>
    match M.types[inner]? with
    | some ri => ¬ (ri.tag = TK_ADT ∧ ri.a = c)
    | none => False

instance (M : Module) (inner : Nat) : Decidable (sharedNonCell M inner) := by
  unfold sharedNonCell
  split
  · infer_instance
  · split <;> infer_instance

/-- A slice or `str` type: the pointee of a fat pointer. -/
def sliceLike (M : Module) (t : Nat) : Prop :=
  match M.types[t]? with
  | some r => r.tag = TK_SLICE ∨ r.tag = TK_STR
  | none => False

instance (M : Module) (t : Nat) : Decidable (sliceLike M t) := by
  unfold sliceLike; split <;> infer_instance

/-- The values of a type. -/
def ValOk (M : Module) (t : Nat) (x : Val) : Prop :=
  match M.types[t]? with
  | none => False
  | some r =>
    if r.tag = TK_INT then ∃ z, x = .int z ∧ inR (decide (r.a = 1), W128.intWidth r.b) z
    else if r.tag = TK_BOOL then ∃ b, x = .bool b
    else if r.tag = TK_SLICE ∨ r.tag = TK_STR ∨ (r.tag = TK_REF ∧ sliceLike M r.b) then ∃ n, x = .slice n
    else True

/-- `&T` with `T` neither `UnsafeCell` nor a slice, in a module that declares `UnsafeCell`
(wcheck's `shared_param` type test, less the fat pointers). -/
def FrozenRef (M : Module) (t : Nat) : Prop :=
  match M.types[t]? with
  | some r => r.tag = TK_REF ∧ r.a = 0 ∧ sharedNonCell M r.b ∧ ¬ sliceLike M r.b
  | none => False

instance (M : Module) (t : Nat) : Decidable (FrozenRef M t) := by
  unfold FrozenRef; split <;> infer_instance

def lenOf : Val → Nat
  | .slice n => n
  | _ => 0

def evalO (fn : Fn) (σ : Env) : Opnd → Option Val
  | .val v => σ v
  | .const c =>
    match fn.consts[c]? with
    | some (.int w) => some (.int w.toInt)
    | some .float => some .other
    | none => none
  | .func g => some (.fn g)
  | .str n => some (.slice n)
  | .type => some .other

def evalArgs (fn : Fn) (σ : Env) (os : List Opnd) : Option (List Val) := os.mapM (evalO fn σ)

/-- A `cbr` condition: a `bool` value, or the constant `0` / `1`. -/
def condVal (fn : Fn) (σ : Env) (c : Opnd) : Option Bool :=
  match c with
  | .val v =>
    match σ v with
    | some (.bool b) => some b
    | _ => none
  | .const _ =>
    match evalO fn σ c with
    | some (.int 0) => some false
    | some (.int 1) => some true
    | _ => none
  | _ => none

/-- What one instruction does with its operand values. `any`: any value of the result type
(or no result), or any trap. `call`: what the call relation allows, or any trap. -/
inductive R where
  | val (x : Val)
  | unit
  | trap (k : Trap)
  | any
  | call (g : Nat) (args : List Val)
  | stuck

def resTy (fn : Fn) (I : Inst) : Option Nat := I.res.bind (fun r => fn.valTy[r]?)

/-- `(signed, bits)` of the result, when it is an int. -/
def resInt (M : Module) (fn : Fn) (I : Inst) : Option (Bool × Nat) := (resTy fn I).bind (tyInt M)

def resBool (M : Module) (fn : Fn) (I : Inst) : Bool :=
  match resTy fn I with
  | some t => ((M.types[t]?).map (·.tag)) == some TK_BOOL
  | none => false

def instSem (M : Module) (fn : Fn) (I : Inst) (xs : List Val) : R :=
  let rt := resInt M fn I
  let rtBool := resBool M fn I
  match I.op, xs with
  | .add, [.int a, .int b] =>
    match rt with
    | some t => if inR t (a + b) then .val (.int (a + b)) else .trap .overflow
    | none => .any
  | .sub, [.int a, .int b] =>
    match rt with
    | some t => if inR t (a - b) then .val (.int (a - b)) else .trap .overflow
    | none => .any
  | .subSat, [.int a, .int b] =>
    match rt with
    | some t => if inR t a ∧ inR t b then .val (.int (clamp t (a - b))) else .stuck
    | none => .any
  | .and, [.int a, .int b] =>
    match rt with
    | some (false, _) => if 0 ≤ a ∧ 0 ≤ b then .val (.int ((a.toNat &&& b.toNat : Nat) : Int)) else .any
    | _ => .any
  | .rem, [.int a, .int b] =>
    if b = 0 then .trap .divByZero else
    match rt with
    | some (false, _) => if 0 ≤ a ∧ 0 < b then .val (.int (a % b)) else .any
    | _ => .any
  | .shr, [.int a, .int k] =>
    match rt with
    | some (false, bits) =>
      if 0 ≤ k ∧ k < bits then (if 0 ≤ a then .val (.int (a / 2 ^ k.toNat)) else .any) else .trap .overflow
    | _ => .any
  | .shr, _ => .stuck
  | .cast, [.int a] | .castWrap, [.int a] | .castSat, [.int a] =>
    match rt with
    | some t => if inR t a then .val (.int a) else .any
    | none => .any
  | .lt, [.int a, .int b] => .val (.bool (decide (a < b)))
  | .ge, [.int a, .int b] => .val (.bool (decide (a ≥ b)))
  | .le, [.int a, .int b] => .val (.bool (decide (a ≤ b)))
  | .gt, [.int a, .int b] => .val (.bool (decide (a > b)))
  | .eq, [.int a, .int b] => .val (.bool (decide (a = b)))
  | .ne, [.int a, .int b] => .val (.bool (decide (a ≠ b)))
  | .not, [.bool b] => .val (.bool !b)
  | .not, [.int z] =>
    if rt.isSome then .any
    else if !rtBool then .stuck else
    match I.args with
    | [.const _] => if z = 0 then .val (.bool true) else if z = 1 then .val (.bool false) else .stuck
    | _ => .stuck
  | .not, [_] => .stuck
  | .checkBounds, [.int i, .int n] =>
    if 0 ≤ i ∧ i < n then .unit else if 0 ≤ i ∧ 0 ≤ n then .trap .bounds else .any
  | .sliceLen, [x] => .val (.int (lenOf x))
  | .sliceMake, [_, .int n] => if 0 ≤ n then .val (.slice n.toNat) else .any
  | .addrField, [.sref fld, .int k] => if 0 ≤ k then .val (.fptr fld k.toNat) else .any
  | .addrField, [.slice _, _] => .stuck
  | .load, [.fptr fld k] => if rt.isSome then .val (.int (fld k)) else .any
  | .nop, _ => .unit
  | .call, .fn g :: rest =>
    match M.fns[g]? with
    | some gf => if gf.known.contractFailed then .trap .contract else .call g rest
    | none => .any
  | _, _ => .any

/-- The function being run. -/
structure Prog where
  M : Module
  fn : Fn
  bs : List Block

/-- What a call may return: `C g args r` (`r = none` for no result). -/
abbrev CallRel := Nat → List Val → Option Val → Prop

inductive St where
  | run (b i : Nat) (σ : Env)
  | ret (v : Option Val)
  | trap (k : Trap)

def BindOk (P : Prog) (v : Nat) (x : Val) : Prop := ∃ t, P.fn.valTy[v]? = some t ∧ ValOk P.M t x

def bindAll : List Nat → List Val → Env → Env
  | p :: ps, x :: xs, σ => bindAll ps xs (upd σ p (some x))
  | _, _, σ => σ

def ParamsOk (P : Prog) (ps : List Nat) (xs : List Val) : Prop :=
  ps.length = xs.length ∧ ∀ (i p : Nat) (x : Val), ps[i]? = some p → xs[i]? = some x → BindOk P p x

def isBoolTy (M : Module) (fn : Fn) (v : Nat) : Bool :=
  match fn.valTy[v]? with
  | some t => ((M.types[t]?).map (·.tag)) == some TK_BOOL
  | none => false

/-- The value a jump binds to param `p` for operand `o`. -/
def jumpArg (M : Module) (fn : Fn) (σ : Env) (p : Nat) (o : Opnd) : Option Val :=
  match o with
  | .const _ => if isBoolTy M fn p then (condVal fn σ o).map .bool else evalO fn σ o
  | _ => evalO fn σ o

def jumpArgs (M : Module) (fn : Fn) (σ : Env) : List Nat → List Opnd → Option (List Val)
  | p :: ps, o :: os =>
    match jumpArg M fn σ p o, jumpArgs M fn σ ps os with
    | some x, some xs => some (x :: xs)
    | _, _ => none
  | [], [] => some []
  | _, _ => none

/-- Entering block `t` with arguments `as`. -/
def Jump (P : Prog) (σ : Env) (t : Nat) (as : List Opnd) (s' : St) : Prop :=
  ∃ B xs, P.bs[t]? = some B ∧ jumpArgs P.M P.fn σ B.params as = some xs ∧ ParamsOk P B.params xs ∧
    s' = .run t 0 (bindAll B.params xs σ)

inductive IStep (P : Prog) (C : CallRel) (b i : Nat) (σ : Env) (I : Inst) (xs : List Val) : St → Prop
  | val {x r} : instSem P.M P.fn I xs = .val x → I.res = some r → BindOk P r x →
      IStep P C b i σ I xs (.run b (i + 1) (upd σ r (some x)))
  | unit : instSem P.M P.fn I xs = .unit → I.res = none → IStep P C b i σ I xs (.run b (i + 1) σ)
  | trap {k} : instSem P.M P.fn I xs = .trap k → IStep P C b i σ I xs (.trap k)
  | anyVal {x r} : instSem P.M P.fn I xs = .any → I.res = some r → BindOk P r x →
      IStep P C b i σ I xs (.run b (i + 1) (upd σ r (some x)))
  | anyUnit : instSem P.M P.fn I xs = .any → I.res = none → IStep P C b i σ I xs (.run b (i + 1) σ)
  | anyTrap {k} : instSem P.M P.fn I xs = .any → IStep P C b i σ I xs (.trap k)
  | callVal {g ys x r} : instSem P.M P.fn I xs = .call g ys → C g ys (some x) → I.res = some r → BindOk P r x →
      IStep P C b i σ I xs (.run b (i + 1) (upd σ r (some x)))
  | callUnit {g ys o} : instSem P.M P.fn I xs = .call g ys → C g ys o → I.res = none →
      IStep P C b i σ I xs (.run b (i + 1) σ)
  | callTrap {g ys k} : instSem P.M P.fn I xs = .call g ys → IStep P C b i σ I xs (.trap k)

def evalRet (fn : Fn) (σ : Env) : Option Opnd → Option (Option Val)
  | none => some none
  | some o => (evalO fn σ o).map some

inductive Step (P : Prog) (C : CallRel) : St → St → Prop
  | inst {b i σ B I xs s'} : P.bs[b]? = some B → B.insts[i]? = some I → evalArgs P.fn σ I.args = some xs →
      IStep P C b i σ I xs s' → Step P C (.run b i σ) s'
  | br {b σ B t as s'} : P.bs[b]? = some B → B.term = .br t as → Jump P σ t as s' →
      Step P C (.run b B.insts.length σ) s'
  | cbrT {b σ B c t ta f fa s'} : P.bs[b]? = some B → B.term = .cbr c t ta f fa → condVal P.fn σ c = some true →
      Jump P σ t ta s' → Step P C (.run b B.insts.length σ) s'
  | cbrF {b σ B c t ta f fa s'} : P.bs[b]? = some B → B.term = .cbr c t ta f fa → condVal P.fn σ c = some false →
      Jump P σ f fa s' → Step P C (.run b B.insts.length σ) s'
  | sw {b σ B s ts t as s'} : P.bs[b]? = some B → B.term = .switch s ts → (t, as) ∈ ts → Jump P σ t as s' →
      Step P C (.run b B.insts.length σ) s'
  | ret {b σ B o v} : P.bs[b]? = some B → B.term = .ret o → evalRet P.fn σ o = some v →
      Step P C (.run b B.insts.length σ) (.ret v)

/-- An entry argument for param `p` of a `FrozenRef` type is an `sref`. -/
def Frozen (P : Prog) (p : Nat) (x : Val) : Prop :=
  ∀ t, P.fn.valTy[p]? = some t → FrozenRef P.M t → ∃ fld, x = .sref fld

/-- The entry state for arguments `args`. -/
def Init (P : Prog) (args : List Val) (σ0 : Env) : Prop :=
  ∃ B0, P.bs[0]? = some B0 ∧ ParamsOk P B0.params args ∧
    (∀ (i p : Nat) (x : Val), B0.params[i]? = some p → args[i]? = some x → Frozen P p x) ∧
    σ0 = bindAll B0.params args (fun _ => none)

/-- States reachable from the entry state `σ0`. -/
inductive Reach (P : Prog) (C : CallRel) (σ0 : Env) : St → Prop
  | init : Reach P C σ0 (.run 0 0 σ0)
  | step {s s'} : Reach P C σ0 s → Step P C s s' → Reach P C σ0 s'

/-- The program of function `f` of `M`. -/
def progOf (M : Module) (fn : Fn) (bs : List Block) : Prog := ⟨M, fn, bs⟩

end Checked
