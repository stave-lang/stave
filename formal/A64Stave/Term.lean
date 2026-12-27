import A64Run.Loop
import IrCode.Rules
import IrCode.Words

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width ShiftKind)
open A64Run (E Cnd Rhs Prog Bin Cmp)

inductive K where
  | u32 | u64 | i32 | i64 | bool
  deriving Repr

def K.id : K → Nat
  | .u32 => 0 | .u64 => 1 | .i32 => 2 | .i64 => 3 | .bool => 4

def K.key : K → Ir.Key
  | .u32 => .int false .w32
  | .u64 => .int false .w64
  | .i32 => .int true .w32
  | .i64 => .int true .w64
  | .bool => .bool

def K.of : Ir.Key → Option K
  | .int false .w32 => some .u32
  | .int false .w64 => some .u64
  | .int true .w32 => some .i32
  | .int true .w64 => some .i64
  | .bool => some .bool
  | _ => none

def un : Width → K
  | .w => .u32
  | .x => .u64

def sg : Width → K
  | .w => .i32
  | .x => .i64

inductive O where
  | add | sub | mul | shl | shr | and | or | xor | not | eq | ne | lt | le
  deriving Repr

def O.id : O → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .shl => 3 | .shr => 4 | .and => 5 | .or => 6 | .xor => 7 | .not => 8
  | .eq => 9 | .ne => 10 | .lt => 11 | .le => 12

def O.tot : O → Ir.Total
  | .add => .addWrap | .sub => .subWrap | .mul => .mulWrap | .shl => .shlWrap | .shr => .shrWrap
  | .and => .and | .or => .or | .xor => .xor | .not => .not | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le

def O.of : Ir.Total → Option O
  | .addWrap => some .add | .subWrap => some .sub | .mulWrap => some .mul | .shlWrap => some .shl
  | .shrWrap => some .shr | .and => some .and | .or => some .or | .xor => some .xor | .not => some .not
  | .eq => some .eq | .ne => some .ne | .lt => some .lt | .le => some .le
  | _ => none

inductive T where
  | lit (k : K) (z : Int)
  | var (w : Width) (i : Nat)
  | tot (o : O) (k : K) (a b : T)
  | cast (k : K) (a : T)
  | div (k : K) (a b : T)
  | sel (c a b : T)
  | wide (k l : K) (a b : T)
  | hi (k : K) (a b : T)
  deriving Repr

def wid : Width → Nat
  | .w => 0
  | .x => 1

def intBeq : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.beq a b
  | .negSucc a, .negSucc b => Nat.beq a b
  | _, _ => false

def T.beq : T → T → Bool
  | .lit k z, .lit k' z' => Nat.beq k.id k'.id && intBeq z z'
  | .var w i, .var w' i' => Nat.beq i i' && Nat.beq (wid w) (wid w')
  | .tot o k a b, .tot o' k' a' b' => Nat.beq o.id o'.id && (Nat.beq k.id k'.id && (T.beq a a' && T.beq b b'))
  | .cast k a, .cast k' a' => Nat.beq k.id k'.id && T.beq a a'
  | .div k a b, .div k' a' b' => Nat.beq k.id k'.id && (T.beq a a' && T.beq b b')
  | .sel c a b, .sel c' a' b' => T.beq c c' && (T.beq a a' && T.beq b b')
  | .wide k l a b, .wide k' l' a' b' => Nat.beq k.id k'.id && (Nat.beq l.id l'.id && (T.beq a a' && T.beq b b'))
  | .hi k a b, .hi k' a' b' => Nat.beq k.id k'.id && (T.beq a a' && T.beq b b')
  | _, _ => false

inductive Tr (α : Type) where
  | nil
  | leaf (l : List α)
  | node (l r : Tr α)

def Tr.at {α : Type} : Nat → Tr α → Nat → List α
  | 0, .leaf l, _ => l
  | d + 1, .node l r, i => bif Nat.beq (i % 2) 0 then Tr.at d l (i / 2) else Tr.at d r (i / 2)
  | _, _, _ => []

def Tr.push {α : Type} : Nat → Tr α → Nat → α → Tr α
  | 0, .leaf l, _, x => .leaf (x :: l)
  | 0, _, _, x => .leaf [x]
  | d + 1, .node l r, i, x => bif Nat.beq (i % 2) 0 then .node (Tr.push d l (i / 2) x) r else .node l (Tr.push d r (i / 2) x)
  | d + 1, _, i, x => bif Nat.beq (i % 2) 0 then .node (Tr.push d .nil (i / 2) x) .nil else .node .nil (Tr.push d .nil (i / 2) x)

def T.hash : Nat → T → Nat
  | _, .lit k z => z.natAbs * 5 + k.id
  | _, .var w i => i * 2 + wid w
  | 0, _ => 1
  | n + 1, .tot o k a b => (T.hash n a * 7 + T.hash n b * 3 + o.id) * 5 + k.id
  | n + 1, .cast k a => T.hash n a * 11 + k.id
  | n + 1, .div k a b => T.hash n a * 13 + T.hash n b * 3 + k.id
  | n + 1, .sel c a b => T.hash n c * 17 + T.hash n a * 5 + T.hash n b
  | n + 1, .wide k _ a b => T.hash n a * 19 + T.hash n b * 3 + k.id
  | n + 1, .hi k a b => T.hash n a * 23 + T.hash n b * 3 + k.id

abbrev Defs := Tr (T × T)
abbrev IEnv := Tr (Nat × Option T)

structure Slot where
  i : Nat
  w : Width
  t : T
  z : Nat
  deriving Repr

abbrev Cells := List (Option T)

def base : Nat := 64

def mv (w : Width) (i : Nat) : T := .var w (Nat.add i 64)

abbrev MEnv := Tr Slot

def K.norm : K → K
  | .bool => .bool
  | _ => .u64

def lit (k : K) (z : Int) : T := .lit k.norm z

def depth : Nat := 8

def foldL : List (T × T) → T → T
  | [], t => t
  | (d, v) :: D, t => bif T.beq d t then v else foldL D t

def fold (D : Defs) (t : T) : T := foldL (Tr.at depth D (t.hash 3)) t

def Defs.put (D : Defs) (t v : T) : Defs := Tr.push depth D (t.hash 3) (t, v)

def IEnv.look : List (Nat × Option T) → Nat → Option T
  | [], _ => none
  | (j, t) :: I, i => bif Nat.beq j i then t else IEnv.look I i

def IEnv.get (I : IEnv) (i : Nat) : Option T := IEnv.look (Tr.at depth I i) i

def IEnv.put (I : IEnv) (i : Nat) (t : Option T) : IEnv := Tr.push depth I i (i, t)

def MEnv.look : List Slot → Nat → Option Slot
  | [], _ => none
  | s :: S, i => bif Nat.beq s.i i then some s else MEnv.look S i

def MEnv.get (S : MEnv) (i : Nat) : Option Slot := MEnv.look (Tr.at depth S i) i

def MEnv.put (S : MEnv) (s : Slot) : MEnv := Tr.push depth S s.i s

def T.atom : T → Bool
  | .lit _ _ => true
  | .var _ _ => true
  | _ => false

def foldEq : T → T
  | .tot .eq .bool (.lit .u64 (.ofNat a)) (.lit .u64 (.ofNat b)) => .lit .bool (bif Nat.beq a b then 1 else 0)
  | t => t

def bin (D : Defs) (o : O) (k : K) (a b : T) : T := fold D (foldEq (.tot o k a b))
def zero (k : K) : T := lit k 0
def one (k : K) : T := lit k 1

def conv (D : Defs) (k w : Width) (t : T) : T :=
  bif Nat.beq (wid k) (wid w) then t else fold D (.cast (un w) t)

def signed (D : Defs) (w : Width) (t : T) : T := fold D (.cast (sg w) t)

def isZ (D : Defs) (w : Width) (b : T) : T := bin D .eq .bool b (zero (un w))
def isM (D : Defs) (w : Width) (b : T) : T := bin D .eq .bool b (lit (un w) (Int.ofNat (2 ^ w.bits - 1)))

def udivT (D : Defs) (w : Width) (a b : T) : T :=
  match b with
  | .lit _ (.ofNat (_ + 1)) => fold D (.div (un w) a b)
  | .lit _ (.ofNat 0) => zero (un w)
  | _ =>
    let z := isZ D w b
    fold D (.sel z (zero (un w)) (fold D (.div (un w) a (fold D (.sel z (one (un w)) b)))))

def lt (a b : Nat) : Bool := Nat.ble (a + 1) b

def small (w : Width) : T → Option T
  | .lit _ (.ofNat (j + 1)) =>
    bif lt (j + 1) (2 ^ (w.bits - 1)) then some (lit (sg w) (Int.ofNat (j + 1)))
    else bif lt (j + 1) (2 ^ w.bits - 1) then some (lit (sg w) (Int.negSucc (2 ^ w.bits - (j + 1) - 1)))
    else none
  | _ => none

inductive Den where
  | zero | ones | other
  deriving Repr

def litDen (w : Width) : T → Den
  | .lit _ (.ofNat j) => bif Nat.beq j 0 then .zero else bif Nat.beq j (2 ^ w.bits - 1) then .ones else .other
  | _ => .other

def sdivV (D : Defs) (w : Width) (a b : T) : T :=
  match small w b with
  | some c => fold D (.cast (un w) (fold D (.div (sg w) (signed D w a) c)))
  | none =>
    let z := isZ D w b
    let n := isM D w b
    let d := fold D (.sel (bin D .or .bool z n) (one (sg w)) (signed D w b))
    let q := fold D (.cast (un w) (fold D (.div (sg w) (signed D w a) d)))
    fold D (.sel z (zero (un w)) (fold D (.sel n (bin D .sub (un w) (zero (un w)) a) q)))

def sdivT (D : Defs) (w : Width) (a b : T) : T :=
  match litDen w b with
  | .zero => zero (un w)
  | .ones => bin D .sub (un w) (zero (un w)) a
  | .other => sdivV D w a b

def binT (D : Defs) (w : Width) (a b : T) : Bin → T
  | .add => bin D .add (un w) a b
  | .sub => bin D .sub (un w) a b
  | .mul => bin D .mul (un w) a b
  | .and => bin D .and (un w) a b
  | .or => bin D .or (un w) a b
  | .xor => bin D .xor (un w) a b
  | .shl => bin D .shl (un w) a b
  | .shr => bin D .shr (un w) a b
  | .sar => fold D (.cast (un w) (bin D .shr (sg w) (signed D w a) (signed D w b)))
  | .udiv => udivT D w a b
  | .sdiv => sdivT D w a b

def shiT (D : Defs) (w : Width) (a : T) (k : Nat) : ShiftKind → Option T
  | .lsl => bif lt k w.bits then some (bin D .shl (un w) a (lit (un w) (Int.ofNat k))) else none
  | .lsr => bif lt k w.bits then some (bin D .shr (un w) a (lit (un w) (Int.ofNat k))) else none
  | .asr => bif lt k w.bits then
      some (fold D (.cast (un w) (bin D .shr (sg w) (signed D w a) (lit (sg w) (Int.ofNat k))))) else none
  | .ror => bif lt k w.bits && lt 0 k then
      some (bin D .or (un w) (bin D .shr (un w) a (lit (un w) (Int.ofNat k)))
        (bin D .shl (un w) a (lit (un w) (Int.ofNat (w.bits - k))))) else none

def xE (S : MEnv) (D : Defs) : E → Width → Option T
  | .lit n, w => some (lit (un w) (Int.ofNat (n % 2 ^ w.bits)))
  | .var k i, w => (MEnv.get S i).bind fun s => bif Nat.beq (wid s.w) (wid k) then some (conv D k w s.t) else none
  | .bin o a b, w => (xE S D a w).bind fun a => (xE S D b w).map fun b => binT D w a b o
  | .shi o a k, w => (xE S D a w).bind fun a => shiT D w a k o
  | .not a, w => (xE S D a w).map fun a => bin D .not (un w) a (zero .u64)
  | .low a, w => (xE S D a .w).map fun a => conv D .w w a
  | .sx a, .w => xE S D a .w
  | .sx a, .x => (xE S D a .w).map fun a => fold D (.cast .u64 (fold D (.cast .i64 (signed D .w a))))
  | .mulh false a b, w => (xE S D a .x).bind fun a => (xE S D b .x).map fun b => conv D .x w (fold D (.hi .u64 a b))
  | .mulh true a b, w => (xE S D a .x).bind fun a => (xE S D b .x).map fun b =>
      conv D .x w (fold D (.cast .u64 (fold D (.hi .i64 (signed D .x a) (signed D .x b)))))

def cmpT (D : Defs) (w : Width) (a b : T) : Cmp → T
  | .eq => bin D .eq .bool a b
  | .ne => bin D .ne .bool a b
  | .ult => bin D .lt .bool a b
  | .ule => bin D .le .bool a b
  | .slt => bin D .lt .bool (signed D w a) (signed D w b)
  | .sle => bin D .le .bool (signed D w a) (signed D w b)

def neg (D : Defs) (w : Width) (a : T) : T := bin D .lt .bool (signed D w a) (zero (sg w))

def xC (S : MEnv) (D : Defs) : Cnd → Option T
  | .tt => some (one .bool)
  | .ff => some (zero .bool)
  | .cmp o w a b => (xE S D a w).bind fun a => (xE S D b w).map fun b => cmpT D w a b o
  | .bit w a k => (xE S D a w).bind fun a => bif lt k w.bits then
      some (bin D .ne .bool (bin D .and (un w) (bin D .shr (un w) a (lit (un w) (Int.ofNat k))) (one (un w))) (zero (un w)))
      else none
  | .carry w a b => (xE S D a w).bind fun a => (xE S D b w).map fun b => bin D .lt .bool (bin D .add (un w) a b) a
  | .addOv w a b => (xE S D a w).bind fun a => (xE S D b w).map fun b =>
      let r := bin D .add (un w) a b
      neg D w (bin D .and (un w) (bin D .xor (un w) a r) (bin D .xor (un w) b r))
  | .subOv w a b => (xE S D a w).bind fun a => (xE S D b w).map fun b =>
      let r := bin D .sub (un w) a b
      neg D w (bin D .and (un w) (bin D .xor (un w) a b) (bin D .xor (un w) a r))
  | .not c => (xC S D c).map fun c => bin D .not .bool c (zero .u64)
  | .and a b => (xC S D a).bind fun a => (xC S D b).map fun b => bin D .and .bool a b
  | .or a b => (xC S D a).bind fun a => (xC S D b).map fun b => bin D .or .bool a b

def xR (S : MEnv) (D : Defs) : Rhs → Width → Option T
  | .val e, w => xE S D e w
  | .sel c a b, w => (xC S D c).bind fun c => (xE S D a w).bind fun a => (xE S D b w).map fun b => fold D (.sel c a b)

def litZ (n : Nat) : Nat := bif Nat.beq (n % 4) 0 then 2 else bif Nat.beq (n % 2) 0 then 1 else 0

def least (a b : Nat) : Nat := bif Nat.ble a b then a else b
def most (a b : Nat) : Nat := bif Nat.ble a b then b else a

def zE (S : MEnv) : E → Nat
  | .lit n => litZ n
  | .var _ i => match MEnv.get S i with
    | some s => s.z
    | none => 0
  | .bin .and a b => most (zE S a) (zE S b)
  | .bin .add a b => least (zE S a) (zE S b)
  | .bin .sub a b => least (zE S a) (zE S b)
  | .bin .or a b => least (zE S a) (zE S b)
  | .bin .xor a b => least (zE S a) (zE S b)
  | .shi .lsl a k => least 2 (zE S a + k)
  | .low a => zE S a
  | _ => 0

def zR (S : MEnv) : Rhs → Nat
  | .val e => zE S e
  | .sel _ a b => least (zE S a) (zE S b)

def Cells.at : Cells → Nat → Option T
  | [], _ => none
  | z :: Z, k => bif Nat.beq k 0 then z else Cells.at Z (k - 1)

def Cells.put : Cells → Nat → T → Cells
  | [], _, _ => []
  | z :: Z, k, t => bif Nat.beq k 0 then some t :: Z else z :: Cells.put Z (k - 1) t

def lo (D : Defs) (t : T) : T := fold D (.cast .u32 t)
def hi (D : Defs) (t : T) : T := fold D (.cast .u32 (bin D .shr .u64 t (lit .u64 32)))
def pair (D : Defs) (a b : T) : T := bin D .or .u64 (fold D (.cast .u64 a)) (bin D .shl .u64 (fold D (.cast .u64 b)) (lit .u64 32))

def isIdx (D : Defs) (i : T) (k : Nat) : T := bin D .eq .bool i (lit .u64 (Int.ofNat k))

def pick (D : Defs) (i : T) : Nat → Cells → Option T
  | _, [] => none
  | k, z :: Z => match Z with
    | [] => z
    | _ :: _ => z.bind fun t => (pick D i (k + 1) Z).map fun r => fold D (.sel (isIdx D i k) t r)

def set1 (D : Defs) (i x : T) : Nat → Cells → Cells
  | _, [] => []
  | k, z :: Z => (z.map fun t => fold D (.sel (isIdx D i k) x t)) :: set1 D i x (k + 1) Z

def set2 (D : Defs) (i j x y : T) : Nat → Cells → Cells
  | _, [] => []
  | k, z :: Z => (z.map fun t => fold D (.sel (isIdx D i k) x (fold D (.sel (isIdx D j k) y t)))) :: set2 D i j x y (k + 1) Z

inductive Spot where
  | at (k : Nat)
  | dyn (i : T)

def bytes : Width → Nat
  | .w => 4
  | .x => 8

def spot (S : MEnv) (D : Defs) (size : Nat) (w : Width) (off : E) : Option Spot :=
  match off with
  | .lit o => bif Nat.beq (o % 4) 0 && Nat.ble (o + bytes w) size then some (.at (o / 4)) else none
  | e => bif Nat.ble 2 (zE S e) then (xE S D e .x).map fun t => .dyn (bin D .shr .u64 t (lit .u64 2)) else none

def after (D : Defs) (i : T) : T := bin D .add .u64 i (one .u64)

def ldT (S : MEnv) (D : Defs) (Z : Cells) (size : Nat) (w : Width) (off : E) : Option T :=
  match spot S D size w off with
  | some (.at k) => match w with
    | .w => Cells.at Z k
    | .x => (Cells.at Z k).bind fun a => (Cells.at Z (k + 1)).map fun b => pair D a b
  | some (.dyn i) => match w with
    | .w => pick D i 0 Z
    | .x => (pick D i 0 Z).bind fun a => (pick D (after D i) 0 Z).map fun b => pair D a b
  | none => none

def stT (S : MEnv) (D : Defs) (Z : Cells) (size : Nat) (w : Width) (off v : E) : Option Cells :=
  match spot S D size w off, xE S D v w with
  | some (.at k), some t => match w with
    | .w => some (Cells.put Z k t)
    | .x => some (Cells.put (Cells.put Z k (lo D t)) (k + 1) (hi D t))
  | some (.dyn i), some t => match w with
    | .w => some (set1 D i t 0 Z)
    | .x => some (set2 D i (after D i) (lo D t) (hi D t) 0 Z)
  | _, _ => none

end A64Stave
