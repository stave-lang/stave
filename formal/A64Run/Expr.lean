import A64Run.FloatOps
import A64Leaf.Sym
import A64Run.Tac

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

abbrev Env := Nat → Val

def Env.set (ρ : Env) (n : Nat) (v : Val) : Env :=
  fun i => bif Nat.beq i n then v else ρ i

def envOf (as : List Val) : Env :=
  fun i => as.getD i (.x 0#64)

def of32 : (w : Width) → BitVec 32 → BitVec w.bits
  | .w, v => v
  | .x, v => v.setWidth 64

def Val.mk : (w : Width) → BitVec w.bits → Val
  | .w, v => .w v
  | .x, v => .x v

def umulh (a b : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)

def smulh (a b : BitVec 64) : BitVec 64 :=
  (BitVec.ofInt 128 (a.toInt * b.toInt)).extractLsb' 64 64

def sdiv {n : Nat} (a b : BitVec n) : BitVec n :=
  if b.toInt == 0 then 0#n else BitVec.ofInt n (Int.tdiv a.toInt b.toInt)

def ror {n : Nat} (a : BitVec n) (k : Nat) : BitVec n :=
  (a >>> k) ||| (a <<< (n - k))

def evBit (op : BitOp) (w : Width) (v : BitVec w.bits) : BitVec w.bits :=
  match w with
  | .w => (evalBitOp op .w (v.setWidth 64)).setWidth 32
  | .x => evalBitOp op .x v

inductive Bin where
  | add | sub | mul | and | or | xor | udiv | sdiv | shl | shr | sar | ror
  deriving DecidableEq, Repr

inductive E where
  | lit (n : Nat)
  | var (k : Width) (i : Nat)
  | bin (o : Bin) (a b : E)
  | shi (o : ShiftKind) (a : E) (k : Nat)
  | not (a : E)
  | low (a : E)
  | sx (a : E)
  | mulh (signed : Bool) (a b : E)
  | bit (op : BitOp) (a : E)
  deriving DecidableEq, Repr

def evBin {n : Nat} (o : Bin) (a b : BitVec n) : BitVec n :=
  match o with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .udiv => a / b
  | .sdiv => sdiv a b
  | .shl => a <<< (b.toNat % n)
  | .shr => a >>> (b.toNat % n)
  | .sar => a.sshiftRight (b.toNat % n)
  | .ror => if b.toNat % n = 0 then a else ror a (b.toNat % n)

def evShi {n : Nat} (o : ShiftKind) (a : BitVec n) (k : Nat) : BitVec n :=
  match o with
  | .lsl => a <<< k
  | .lsr => a >>> k
  | .asr => a.sshiftRight k
  | .ror => ror a k

def E.ev (ρ : Env) : E → (w : Width) → BitVec w.bits
  | .lit n, w => BitVec.ofNat w.bits n
  | .var .w i, w => of32 w (ρ i).at32
  | .var .x i, w => of64 w (ρ i).at64
  | .bin o a b, w => evBin o (a.ev ρ w) (b.ev ρ w)
  | .shi o a k, w => evShi o (a.ev ρ w) k
  | .not a, w => ~~~(a.ev ρ w)
  | .low a, w => of32 w (a.ev ρ .w)
  | .sx a, w => (a.ev ρ .w).signExtend w.bits
  | .mulh false a b, w => of64 w (umulh (a.ev ρ .x) (b.ev ρ .x))
  | .mulh true a b, w => of64 w (smulh (a.ev ρ .x) (b.ev ρ .x))
  | .bit op a, w => evBit op w (a.ev ρ w)

inductive Cmp where
  | eq | ne | ult | ule | slt | sle
  deriving DecidableEq, Repr

inductive Cnd where
  | tt
  | ff
  | cmp (o : Cmp) (w : Width) (a b : E)
  | bit (w : Width) (a : E) (k : Nat)
  | carry (w : Width) (a b : E)
  | addOv (w : Width) (a b : E)
  | subOv (w : Width) (a b : E)
  | not (c : Cnd)
  | and (a b : Cnd)
  | or (a b : Cnd)
  deriving DecidableEq, Repr

def evCmp {n : Nat} (o : Cmp) (a b : BitVec n) : Bool :=
  match o with
  | .eq => a == b
  | .ne => a != b
  | .ult => a.ult b
  | .ule => a.ule b
  | .slt => a.slt b
  | .sle => a.sle b

def Cnd.ev (ρ : Env) : Cnd → Bool
  | .tt => true
  | .ff => false
  | .cmp o w a b => evCmp o (a.ev ρ w) (b.ev ρ w)
  | .bit w a k => (a.ev ρ w).getLsbD k
  | .carry w a b => BitVec.uaddOverflow (a.ev ρ w) (b.ev ρ w)
  | .addOv w a b => BitVec.saddOverflow (a.ev ρ w) (b.ev ρ w)
  | .subOv w a b => BitVec.ssubOverflow (a.ev ρ w) (b.ev ρ w)
  | .not c => !c.ev ρ
  | .and a b => a.ev ρ && b.ev ρ
  | .or a b => a.ev ρ || b.ev ρ

inductive Rhs where
  | val (e : E)
  | sel (c : Cnd) (a b : E)
  deriving DecidableEq, Repr

def Rhs.ev (ρ : Env) : Rhs → (w : Width) → BitVec w.bits
  | .val e, w => e.ev ρ w
  | .sel c a b, w => if c.ev ρ then a.ev ρ w else b.ev ρ w

inductive Prog where
  | ret (e : E)
  | bind (w : Width) (r : Rhs) (k : Prog)
  | ite (c : Cnd) (t f : Prog)
  | jump (h : Nat) (as : List (Width × E))
  | callT (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
  | callP (w : Width) (g : Nat) (as : List (Width × E)) (k : Prog)
  | load (w : Width) (off : E) (k : Prog)
  | store (w : Width) (size : Nat) (off v : E) (k : Prog)
  | loadN (h : Bool) (off : E) (k : Prog)
  | storeN (h : Bool) (size : Nat) (off v : E) (k : Prog)
  deriving DecidableEq, Repr

def ld32 (m : Mem) (o : BitVec 64) : Option (BitVec 32) :=
  State.readU32 { State.empty with mem := m } o

def ld64 (m : Mem) (o : BitVec 64) : Option (BitVec 64) :=
  State.readU64 { State.empty with mem := m } o

def st32 (size : Nat) (m : Mem) (o : BitVec 64) (v : BitVec 32) : Option Mem :=
  if o.toNat + 4 ≤ size then some (State.writeU32 { State.empty with mem := m } o v).mem else none

def st64 (size : Nat) (m : Mem) (o : BitVec 64) (v : BitVec 64) : Option Mem :=
  if o.toNat + 8 ≤ size then some (State.writeU64 { State.empty with mem := m } o v).mem else none

def ldW (m : Mem) (o : BitVec 64) : (w : Width) → Option (BitVec w.bits)
  | .w => ld32 m o
  | .x => ld64 m o

def stW (size : Nat) (m : Mem) (o : BitVec 64) : (w : Width) → BitVec w.bits → Option Mem
  | .w, v => st32 size m o v
  | .x, v => st64 size m o v

def nBytes (h : Bool) : Nat := if h then 2 else 1

def ldN (m : Mem) (o : BitVec 64) : Bool → Option (BitVec 32)
  | false => (State.readU8 { State.empty with mem := m } o).map (·.setWidth 32)
  | true => (State.readU16 { State.empty with mem := m } o).map (·.setWidth 32)

def stN (size : Nat) (m : Mem) (o : BitVec 64) (h : Bool) (v : BitVec 32) : Option Mem :=
  if o.toNat + nBytes h ≤ size then
    some (match h with
      | false => State.writeU8 { State.empty with mem := m } o (v.setWidth 8)
      | true => State.writeU16 { State.empty with mem := m } o (v.setWidth 16)).mem
  else none

def noMem : Mem := fun _ => none

structure Calls where
  t : (w : Width) → Nat → List Val → BitVec w.bits
  p : (w : Width) → Nat → List Val → Option (BitVec w.bits)

def noCalls : Calls where
  t := fopT
  p := fun _ _ _ => none

abbrev Blocks (rw : Width) := Nat → List Val → Mem → Option (BitVec rw.bits)

def argVals (ρ : Env) (as : List (Width × E)) : List Val :=
  as.map fun p => Val.mk p.1 (p.2.ev ρ p.1)

def Prog.run {rw : Width} (C : Calls) (F : Blocks rw) : Prog → Nat → Env → Mem → Option (BitVec rw.bits)
  | .ret e, _, ρ, _ => some (e.ev ρ rw)
  | .bind w r k, n, ρ, m => k.run C F (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then t.run C F n ρ m else f.run C F n ρ m
  | .jump h as, _, ρ, m => onTop (F h (argVals ρ as) m)
  | .callT w g as k, n, ρ, m => k.run C F (n + 1) (ρ.set n (Val.mk w (onTop (C.t w g (argVals ρ as))))) m
  | .callP w g as k, n, ρ, m =>
    (onTop (C.p w g (argVals ρ as))).bind fun v => k.run C F (n + 1) (ρ.set n (Val.mk w v)) m
  | .load w off k, n, ρ, m =>
    (ldW m (off.ev ρ .x) w).bind fun v => k.run C F (n + 1) (ρ.set n (Val.mk w v)) m
  | .store w size off v k, n, ρ, m =>
    (stW size m (off.ev ρ .x) w (v.ev ρ w)).bind fun m' => k.run C F n ρ m'
  | .loadN h off k, n, ρ, m =>
    (ldN m (off.ev ρ .x) h).bind fun v => k.run C F (n + 1) (ρ.set n (Val.mk .w v)) m
  | .storeN h size off v k, n, ρ, m =>
    (stN size m (off.ev ρ .x) h (v.ev ρ .w)).bind fun m' => k.run C F n ρ m'

def Prog.runT {rw : Width} (C : Calls) (T : Nat → List Val → BitVec rw.bits) : Prog → Nat → Env → BitVec rw.bits
  | .ret e, _, ρ => e.ev ρ rw
  | .bind w r k, n, ρ => k.runT C T (n + 1) (ρ.set n (Val.mk w (r.ev ρ w)))
  | .ite c t f, n, ρ => if c.ev ρ then t.runT C T n ρ else f.runT C T n ρ
  | .jump h as, _, ρ => onTop (T h (argVals ρ as))
  | .callT w g as k, n, ρ => k.runT C T (n + 1) (ρ.set n (Val.mk w (onTop (C.t w g (argVals ρ as)))))
  | _, _, _ => 0

def Prog.total : Prog → Bool
  | .ret _ => true
  | .bind _ _ k => k.total
  | .ite _ t f => t.total && f.total
  | .jump _ _ => true
  | .callT _ _ _ k => k.total
  | _ => false

theorem Prog.run_total {rw : Width} (C : Calls) (T : Nat → List Val → BitVec rw.bits) (p : Prog)
    (h : p.total = true) (n : Nat) (ρ : Env) (m : Mem) :
    p.run C (fun h as _ => some (T h as)) n ρ m = some (p.runT C T n ρ) := by
  induction p generalizing n ρ m with
  | ret e => rfl
  | bind w r k ih => exact ih h _ _ _
  | ite c t f iht ihf =>
    simp only [total, Bool.and_eq_true] at h
    simp only [run, runT, iht h.1, ihf h.2]
    split <;> rfl
  | jump h as => rfl
  | callT w g as k ih => exact ih h _ _ _
  | callP w g as k ih => cases h
  | load w off k ih => cases h
  | store w size off v k ih => cases h
  | loadN h' off k ih => cases h
  | storeN h' size off v k ih => cases h

end A64Run
